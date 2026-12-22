/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Stability
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.UnitalComparison
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Exact
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Exact
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit
public import TauCeti.Analysis.CStarAlgebra.Unitization

/-!
# Split exactness and matrix stability of the operator `K₀`-group

For a split extension `0 → J → A → Q → 0` of C⋆-algebras, the homomorphism `K₀(J) → K₀(A)` is
injective (`TauCeti.UnitizationKZero.map_injective_of_comp_eq_id`): `K₁(A) → K₁(Q)` is surjective,
so the index map `K₁(Q) → K₀(J)` vanishes.

It follows that a morphism of split extensions which is an isomorphism on `K₀` of the middle terms
and of the quotients is one on `K₀` of the ideals
(`TauCeti.UnitizationKZero.map_bijective_of_comp_eq_id`).

Applied to the unitization extensions `0 → A → A⁺ → ℂ → 0` and
`0 → M_n(A) → M_n(A⁺) → M_n(ℂ) → 0`, this carries the matrix stability of the projection
`K₀`-group of a unital algebra (`TauCeti.ProjectionKZero.cornerEquiv`) over to nonunital
C⋆-algebras: for every index `i`, the corner embedding `a ↦ a eᵢᵢ` induces an isomorphism
`K₀(A) ≃ K₀(M_n(A))` (`TauCeti.UnitizationKZero.cornerEquiv`), and so does the corner embedding
into the C⋆-matrices
(`TauCeti.UnitizationKZero.map_cstarMatrix_singleNonUnitalStarAlgHom_bijective`).

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  8.1.5 and Corollary 8.3.7.
-/

public section

noncomputable section

open Matrix Algebra
open scoped ComplexOrder

namespace TauCeti

namespace UnitizationKZero

section Split

variable {J A Q : Type*} [NonUnitalRing J] [StarRing J] [Module ℂ J] [IsScalarTower ℂ J J]
  [SMulCommClass ℂ J J] [StarModule ℂ J] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra Q]

/-- **Split exactness of `K₀`, injectivity.** If the quotient map `π : A → Q` of an extension
`0 → J → A → Q → 0` has a star homomorphism `s` as a section, `K₀(J) → K₀(A)` is injective. -/
theorem map_injective_of_comp_eq_id {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] A}
    (hι : Function.Injective ι) (h : Function.Exact ι π)
    (hs : π.comp s = NonUnitalStarAlgHom.id ℂ Q) : Function.Injective (map ι) := by
  have hπ : Function.Surjective π := fun q ↦ ⟨s q, DFunLike.congr_fun hs q⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  rw [← AddMonoidHom.mem_ker, ← UnitizationKOne.range_indexMap_eq_ker_map hι hπ h] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [← AddMonoidHom.mem_ker, ← UnitizationKOne.range_map_eq_ker_indexMap hι hπ h]
  refine ⟨Additive.ofMul (UnitizationKOne.map s y.toMul), ?_⟩
  have := DFunLike.congr_fun (UnitizationKOne.map_comp π s) y.toMul
  rw [hs, UnitizationKOne.map_id] at this
  exact congrArg Additive.ofMul this.symm

/-- **Comparison of split extensions.** A morphism of extensions of C⋆-algebras with split
quotient maps that induces a bijection on `K₀` of the middle terms and an injection on `K₀` of the
quotients induces a bijection on `K₀` of the ideals. -/
theorem map_bijective_of_comp_eq_id {J' A' Q' : Type*} [NonUnitalRing J'] [StarRing J']
    [Module ℂ J'] [IsScalarTower ℂ J' J'] [SMulCommClass ℂ J' J'] [StarModule ℂ J']
    [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra Q']
    {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] A}
    {ι' : J' →⋆ₙₐ[ℂ] A'} {π' : A' →⋆ₙₐ[ℂ] Q'} {s' : Q' →⋆ₙₐ[ℂ] A'}
    (hι : Function.Injective ι) (h : Function.Exact ι π) (hs : π.comp s = .id ℂ Q)
    (hι' : Function.Injective ι') (h' : Function.Exact ι' π') (hs' : π'.comp s' = .id ℂ Q')
    {α : J →⋆ₙₐ[ℂ] J'} {β : A →⋆ₙₐ[ℂ] A'} {γ : Q →⋆ₙₐ[ℂ] Q'}
    (hαβ : ι'.comp α = β.comp ι) (hβγ : π'.comp β = γ.comp π)
    (hβ : Function.Bijective (map β)) (hγ : Function.Injective (map γ)) :
    Function.Bijective (map α) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    refine (injective_iff_map_eq_zero _).1 (map_injective_of_comp_eq_id hι h hs) x ?_
    refine (injective_iff_map_eq_zero _).1 hβ.1 _ ?_
    rw [map_map, ← hαβ, ← map_map, hx, _root_.map_zero]
  · intro y
    obtain ⟨z, hz⟩ := hβ.2 (map ι' y)
    have hz' : z ∈ (map π).ker := by
      refine (injective_iff_map_eq_zero _).1 hγ _ ?_
      have h₀ : π'.comp ι' = 0 := NonUnitalStarAlgHom.ext h'.apply_apply_eq_zero
      rw [map_map, ← hβγ, ← map_map, hz, map_map, h₀, map_zero, zero_apply]
    rw [← range_map_eq_ker_map hι (fun q ↦ ⟨s q, DFunLike.congr_fun hs q⟩) h] at hz'
    obtain ⟨x, rfl⟩ := hz'
    refine ⟨x, map_injective_of_comp_eq_id hι' h' hs' ?_⟩
    rw [map_map, hαβ, ← map_map, hz]

end Split

section Corner

variable {A n : Type*} [NonUnitalCStarAlgebra A] [Fintype n] [DecidableEq n]

/-- Matrix stability of `K₀` for unital algebras, for the corner embedding as a star
homomorphism. -/
private theorem map_single_bijective_of_unital {B : Type*} [CStarAlgebra B] (i : n) :
    Function.Bijective (map (singleNonUnitalStarAlgHom ℂ B i)) := by
  have h : map (singleNonUnitalStarAlgHom ℂ B i) ∘ ofProjectionKZero ℂ B =
      ofProjectionKZero ℂ (Matrix n n B) ∘ ProjectionKZero.cornerEquiv i := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, map_ofProjectionKZero,
      ProjectionKZero.cornerEquiv_apply]
    congr 3
    ext1 b
    simp
  exact (Function.Bijective.of_comp_iff _ ofProjectionKZero_bijective).1
    (h ▸ ofProjectionKZero_bijective.comp (ProjectionKZero.cornerEquiv i).bijective)

private theorem map_cornerHom_bijective (B : Type*) [CStarAlgebra B] (i : n) :
    Function.Bijective (map (CStarMatrix.singleNonUnitalStarAlgHom B i)) := by
  rw [CStarMatrix.singleNonUnitalStarAlgHom_eq_comp, map_comp]
  exact (map_starAlgEquiv_bijective _).comp (map_single_bijective_of_unital i)

/-- **Matrix stability of `K₀`.** The corner embedding `a ↦ a eᵢᵢ` of a C⋆-algebra into its
matrices induces a bijection on `K₀`. -/
theorem map_singleNonUnitalStarAlgHom_bijective (i : n) :
    Function.Bijective (map (singleNonUnitalStarAlgHom ℂ A i)) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  -- the rows `0 → A → A⁺ → ℂ → 0` and `0 → M_n(A) → M_n(A⁺) → M_n(ℂ) → 0`
  let ι := Unitization.inrNonUnitalStarAlgHom ℂ A
  let ε := (Unitization.fstStarAlgHom ℂ A).toNonUnitalStarAlgHom
  let s := (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom
  let ιₙ : Matrix n n A →⋆ₙₐ[ℂ] CStarMatrix n n (Unitization ℂ A) :=
    (CStarMatrix.mapₙₐ ι).comp CStarMatrix.ofMatrixStarAlgEquiv.toNonUnitalStarAlgHom
  let εₙ : CStarMatrix n n (Unitization ℂ A) →⋆ₙₐ[ℂ] CStarMatrix n n ℂ := CStarMatrix.mapₙₐ ε
  let sₙ : CStarMatrix n n ℂ →⋆ₙₐ[ℂ] CStarMatrix n n (Unitization ℂ A) := CStarMatrix.mapₙₐ s
  have hι : Function.Injective ι := Unitization.inr_injective
  have hε : ε.comp s = NonUnitalStarAlgHom.id ℂ ℂ := by ext; simp [ε, s]
  have hex : Function.Exact ι ε := Unitization.exact_inrNonUnitalStarAlgHom_fstStarAlgHom
  have hιₙ (M : Matrix n n A) (j k : n) : ιₙ M j k = ι (M j k) := by
    simp [ιₙ, ← CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv, CStarMatrix.map_apply,
      CStarMatrix.ofMatrix_apply, ι]
  have hεₙ (M : CStarMatrix n n (Unitization ℂ A)) (j k : n) : εₙ M j k = ε (M j k) := by
    simp [εₙ, CStarMatrix.map_apply, ε]
  have hex' : Function.Exact ιₙ εₙ := fun M ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · choose N hN using fun j k ↦ (hex (M j k)).1 (by rw [← hεₙ, h, CStarMatrix.zero_apply])
      exact ⟨Matrix.of N, CStarMatrix.ext fun j k ↦ (hιₙ _ j k).trans (hN j k)⟩
    · rintro ⟨N, rfl⟩
      refine CStarMatrix.ext fun j k ↦ ?_
      rw [hεₙ, hιₙ, CStarMatrix.zero_apply]
      exact hex.apply_apply_eq_zero _
  have hsₙ' : εₙ.comp sₙ = NonUnitalStarAlgHom.id ℂ _ :=
    NonUnitalStarAlgHom.ext fun M ↦ CStarMatrix.ext fun j k ↦ DFunLike.congr_fun hε (M j k)
  -- the corner embeddings of the three columns commute with the rows
  have h₁ : ιₙ.comp (singleNonUnitalStarAlgHom ℂ A i) =
      (CStarMatrix.singleNonUnitalStarAlgHom _ i).comp ι := by
    refine NonUnitalStarAlgHom.ext fun a ↦ CStarMatrix.ext fun j k ↦
      (hιₙ (singleNonUnitalStarAlgHom ℂ A i a) j k).trans <|
        Eq.trans ?_ (CStarMatrix.singleNonUnitalStarAlgHom_apply_apply i (ι a) j k).symm
    rw [singleNonUnitalStarAlgHom_apply, Matrix.single_apply, apply_ite ι, _root_.map_zero]
  have h₂ : εₙ.comp (CStarMatrix.singleNonUnitalStarAlgHom _ i) =
      (CStarMatrix.singleNonUnitalStarAlgHom ℂ i).comp ε := by
    refine NonUnitalStarAlgHom.ext fun a ↦ CStarMatrix.ext fun j k ↦
      (hεₙ (CStarMatrix.singleNonUnitalStarAlgHom _ i a) j k).trans <|
        Eq.trans ?_ (CStarMatrix.singleNonUnitalStarAlgHom_apply_apply i (ε a) j k).symm
    rw [CStarMatrix.singleNonUnitalStarAlgHom_apply_apply, apply_ite ε, _root_.map_zero]
  have hιₙ' : Function.Injective ιₙ := fun M N h ↦ Matrix.ext fun j k ↦ hι (congr_fun₂ h j k)
  have hβ := map_cornerHom_bijective (Unitization ℂ A) i
  have hγ := (map_cornerHom_bijective ℂ i).1
  exact map_bijective_of_comp_eq_id (ι := ι) (π := ε) (s := s) (ι' := ιₙ) (π' := εₙ) (s' := sₙ)
    hι hex hε hιₙ' hex' hsₙ' h₁ h₂ hβ hγ

/-- **Matrix stability of `K₀`.** For a C⋆-algebra `A`, unital or not, and an index `i`, the
corner embedding `a ↦ a eᵢᵢ` induces an isomorphism `K₀(A) ≃+ K₀(M_n(A))`. -/
def cornerEquiv (i : n) : UnitizationKZero ℂ A ≃+ UnitizationKZero ℂ (Matrix n n A) :=
  AddEquiv.ofBijective _ (map_singleNonUnitalStarAlgHom_bijective i)

@[simp]
theorem cornerEquiv_apply (i : n) (x : UnitizationKZero ℂ A) :
    cornerEquiv i x = map (singleNonUnitalStarAlgHom ℂ A i) x :=
  (rfl)

/-- **Matrix stability of `K₀`, for C⋆-matrices.** The corner embedding `a ↦ a eᵢᵢ` of a
C⋆-algebra into its C⋆-matrices induces a bijection on `K₀`. -/
theorem map_cstarMatrix_singleNonUnitalStarAlgHom_bijective [PartialOrder A] [StarOrderedRing A]
    (i : n) :
    Function.Bijective (map (CStarMatrix.singleNonUnitalStarAlgHom A i)) := by
  rw [CStarMatrix.singleNonUnitalStarAlgHom_eq_comp, map_comp]
  exact (map_starAlgEquiv_bijective _).comp (map_singleNonUnitalStarAlgHom_bijective i)

end Corner

end UnitizationKZero

end TauCeti
