/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.ProjectionClass
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Stability
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.UnitalComparison
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Split
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Basic
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Algebra.Algebra.Unitization

/-!
# Matrix stability of the operator `K₀`-group

The comparison of split extensions
(`TauCeti.UnitizationKZero.map_bijective_of_bijective_of_injective_of_split_exact`, in
`TauCeti.Analysis.CStarAlgebra.Projection.KZero.Split`), applied to the unitization extensions
`0 → A → A⁺ → ℂ → 0` and `0 → M_n(A) → M_n(A⁺) → M_n(ℂ) → 0`, carries the matrix stability of the
projection `K₀`-group of a unital algebra (`TauCeti.ProjectionKZero.cornerEquiv`) over to nonunital
C⋆-algebras: for every index `i`, the corner embedding `a ↦ a eᵢᵢ` induces an isomorphism
`K₀(A) ≃ K₀(M_n(A))` (`TauCeti.UnitizationKZero.cornerEquiv`), and so does the corner embedding
into the C⋆-matrices
(`TauCeti.UnitizationKZero.map_cstarMatrix_singleNonUnitalStarAlgHom_bijective`).

As a consequence, every element of `K₀(A)` becomes a difference of classes of projections of a
C⋆-algebra under a star homomorphism that is injective on `K₀`
(`TauCeti.UnitizationKZero.exists_map_eq_projectionClass_sub`). This reduces an identity between
additive maps on `K₀`, natural in `A`, to classes of projections.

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
  have hε : ε.comp s = NonUnitalStarAlgHom.id ℂ ℂ := Unitization.fstStarAlgHom_comp_ofId ℂ A
  have hex : Function.Exact ι ε := Unitization.exact_inrNonUnitalStarAlgHom_fstStarAlgHom ℂ A
  have hexₙ : Function.Exact (CStarMatrix.mapₙₐ (n := n) ι) εₙ := CStarMatrix.exact_mapₙₐ hex
  have hex' : Function.Exact ιₙ εₙ := fun M ↦ (hexₙ M).trans <| by
    rw [NonUnitalStarAlgHom.coe_comp, Function.Surjective.range_comp]
    exact CStarMatrix.ofMatrixStarAlgEquiv.surjective
  have hsₙ' : εₙ.comp sₙ = NonUnitalStarAlgHom.id ℂ _ :=
    NonUnitalStarAlgHom.ext fun M ↦ CStarMatrix.ext fun j k ↦ by
      simpa [εₙ, sₙ, CStarMatrix.map_apply] using DFunLike.congr_fun hε (M j k)
  -- the corner embeddings of the three columns commute with the rows
  have h₁ : ιₙ.comp (singleNonUnitalStarAlgHom ℂ A i) =
      (CStarMatrix.singleNonUnitalStarAlgHom _ i).comp ι := by
    rw [NonUnitalStarAlgHom.comp_assoc, ← CStarMatrix.singleNonUnitalStarAlgHom_eq_comp,
      CStarMatrix.mapₙₐ_comp_singleNonUnitalStarAlgHom]
  have h₂ : εₙ.comp (CStarMatrix.singleNonUnitalStarAlgHom _ i) =
      (CStarMatrix.singleNonUnitalStarAlgHom ℂ i).comp ε :=
    CStarMatrix.mapₙₐ_comp_singleNonUnitalStarAlgHom ε i
  have hιₙ' : Function.Injective ιₙ :=
    (CStarMatrix.map_injective hι).comp CStarMatrix.ofMatrixStarAlgEquiv.injective
  have hβ := map_cornerHom_bijective (Unitization ℂ A) i
  have hγ := (map_cornerHom_bijective ℂ i).1
  exact map_bijective_of_bijective_of_injective_of_split_exact
    (ι := ι) (π := ε) (s := s) (ι' := ιₙ) (π' := εₙ) (s' := sₙ)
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
theorem map_cstarMatrix_singleNonUnitalStarAlgHom_bijective (i : n) :
    Function.Bijective (map (CStarMatrix.singleNonUnitalStarAlgHom A i)) := by
  rw [CStarMatrix.singleNonUnitalStarAlgHom_eq_comp, map_comp]
  exact (map_starAlgEquiv_bijective _).comp (map_singleNonUnitalStarAlgHom_bijective i)

end Corner

section ProjectionClass

universe u

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- **Reduction to classes of projections.** Every element of `K₀(A)` becomes a difference of
classes of projections in a C⋆-algebra `D` under a star homomorphism `A → D` which is injective on
`K₀`. One can take for `D` a matrix algebra over the unitization `A⁺`. An element of `K₀(A)` itself
need not be such a difference, even after passing to matrices over `A`. -/
theorem exists_map_eq_projectionClass_sub (x : UnitizationKZero ℂ A) :
    ∃ (D : Type u) (_ : NonUnitalCStarAlgebra D) (φ : A →⋆ₙₐ[ℂ] D) (p q : D)
      (hp : IsStarProjection p) (hq : IsStarProjection q),
      Function.Injective (map φ) ∧ map φ x = projectionClass ℂ hp - projectionClass ℂ hq := by
  obtain ⟨k, l, p, hp, q, hq, hx⟩ := ProjectionKZero.exists_eq_sub
    (x : ProjectionKZero (Unitization ℂ A))
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  let n := (Fin k ⊕ Fin l) ⊕ Fin 1
  let e : Matrix n n (Unitization ℂ A) ≃⋆ₐ[ℂ] CStarMatrix n n (Unitization ℂ A) :=
    CStarMatrix.ofMatrixStarAlgEquiv
  let i : n := .inr 0
  have hp' := (hp.fromBlocks_zero₁₂_zero₂₁
    (.zero (Matrix (Fin l) (Fin l) _))).fromBlocks_zero₁₂_zero₂₁ (.zero (Matrix (Fin 1) (Fin 1) _))
  have hq' := ((IsStarProjection.zero (Matrix (Fin k) (Fin k) _)).fromBlocks_zero₁₂_zero₂₁
    hq).fromBlocks_zero₁₂_zero₂₁ (.zero (Matrix (Fin 1) (Fin 1) _))
  refine ⟨CStarMatrix n n (Unitization ℂ A), inferInstance,
    (CStarMatrix.singleNonUnitalStarAlgHom _ i).comp (Unitization.inrNonUnitalStarAlgHom ℂ A),
    e.toNonUnitalStarAlgHom _, e.toNonUnitalStarAlgHom _, hp'.map e.toNonUnitalStarAlgHom,
    hq'.map e.toNonUnitalStarAlgHom, ?_, ?_⟩
  · rw [map_comp]
    refine (map_cstarMatrix_singleNonUnitalStarAlgHom_bijective i).1.comp ?_
    rw [funext (map_inr (R := ℂ) (A := A))]
    exact ofProjectionKZero_bijective.1.comp Subtype.val_injective
  · have hi : NonUnitalStarRingHom.ofClass (singleNonUnitalStarAlgHom ℂ (Unitization ℂ A) i) =
        singleNonUnitalStarRingHom _ i := NonUnitalStarRingHom.ext fun _ ↦ by simp
    -- the corner embedding sends the class of a projection in `M_n(A⁺)` to its class as an element
    have h {r : Matrix n n (Unitization ℂ A)} (hr : IsStarProjection r) :
        map (CStarMatrix.singleNonUnitalStarAlgHom _ i)
            (ofProjectionKZero ℂ _ (GrothendieckAddGroup.of (.mk r hr))) =
          projectionClass ℂ (hr.map e.toNonUnitalStarAlgHom) := by
      rw [CStarMatrix.singleNonUnitalStarAlgHom_eq_comp, map_comp, AddMonoidHom.comp_apply,
        map_ofProjectionKZero, hi, ProjectionKZero.map_of,
        ProjectionMonoid.map_singleNonUnitalStarRingHom_mk i hr, ← projectionClass_def ℂ hr,
        map_projectionClass]
    rw [← h hp', ← h hq',
      ProjectionMonoid.mk_fromBlocks_zero (hp.fromBlocks_zero₁₂_zero₂₁ (.zero _)),
      ProjectionMonoid.mk_fromBlocks_zero hp,
      ProjectionMonoid.mk_fromBlocks_zero ((IsStarProjection.zero _).fromBlocks_zero₁₂_zero₂₁ hq),
      ProjectionMonoid.mk_zero_fromBlocks hq, map_comp, AddMonoidHom.comp_apply, map_inr, hx,
      map_sub, map_sub]

end ProjectionClass

end UnitizationKZero

end TauCeti
