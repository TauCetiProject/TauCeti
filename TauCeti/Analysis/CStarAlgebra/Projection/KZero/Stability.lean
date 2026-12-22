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
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Sum
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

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
`K₀(A) ≃ K₀(M_n(A))` (`TauCeti.UnitizationKZero.cornerEquiv`).

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  8.1.5 and Corollary 8.3.7.
-/

public section

noncomputable section

open Matrix Algebra
open scoped ComplexOrder

namespace Matrix

variable (R A : Type*) {n : Type*} [Semiring R] [NonUnitalSemiring A] [StarRing A] [Module R A]
  [Fintype n] [DecidableEq n]

/-- The corner embedding `a ↦ a eᵢᵢ` of a star algebra into its matrices, as a star
homomorphism. -/
def singleNonUnitalStarAlgHom (i : n) : A →⋆ₙₐ[R] Matrix n n A where
  __ := singleNonUnitalAlgHom R i
  map_star' a := by
    simpa using map_star (singleNonUnitalStarRingHom A i) a

@[simp]
theorem singleNonUnitalStarAlgHom_apply (i : n) (a : A) :
    singleNonUnitalStarAlgHom R A i a = single i i a :=
  singleNonUnitalAlgHom_apply R i a

end Matrix

namespace CStarMatrix

variable (A : Type*) {n : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A]
  [Fintype n] [DecidableEq n]

/-- The corner embedding `a ↦ a eᵢᵢ` of a complex star algebra into its C⋆-matrices, as a star
homomorphism. -/
def singleNonUnitalStarAlgHom (i : n) : A →⋆ₙₐ[ℂ] CStarMatrix n n A :=
  ofMatrixStarAlgEquiv.toNonUnitalStarAlgHom.comp (Matrix.singleNonUnitalStarAlgHom ℂ A i)

@[simp]
theorem singleNonUnitalStarAlgHom_apply (i : n) (a : A) :
    singleNonUnitalStarAlgHom A i a = ofMatrix (single i i a) :=
  congrArg ofMatrix (Matrix.singleNonUnitalStarAlgHom_apply ℂ A i a)

end CStarMatrix

namespace TauCeti

namespace UnitizationKZero

section Unital

variable {R A B : Type*} [CommRing R] [StarRing R]
  [NonUnitalRing A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [StarModule R A] [NonUnitalRing B] [StarRing B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B] [StarModule R B]

/-- A star isomorphism induces an isomorphism of `K₀`-groups. -/
def mapEquiv (e : A ≃⋆ₐ[R] B) : UnitizationKZero R A ≃+ UnitizationKZero R B :=
  AddMonoidHom.toAddEquiv (map e.toNonUnitalStarAlgHom) (map e.symm.toNonUnitalStarAlgHom)
    (by rw [← map_comp, ← map_id]; congr 1; ext; simp)
    (by rw [← map_comp, ← map_id]; congr 1; ext; simp)

@[simp]
theorem mapEquiv_apply (e : A ≃⋆ₐ[R] B) (x : UnitizationKZero R A) :
    mapEquiv e x = map e.toNonUnitalStarAlgHom x :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (e : A ≃⋆ₐ[R] B) (x : UnitizationKZero R B) :
    (mapEquiv e).symm x = map e.symm.toNonUnitalStarAlgHom x :=
  (rfl)

/-- The homomorphism of `K₀`-groups induced by a star isomorphism is bijective. -/
theorem map_starAlgEquiv_bijective (e : A ≃⋆ₐ[R] B) :
    Function.Bijective (map e.toNonUnitalStarAlgHom) :=
  (mapEquiv e).bijective

end Unital

section Class

variable {R A B : Type*} [CommRing R] [StarRing R]
  [NonUnitalRing A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [StarModule R A] [NonUnitalRing B] [StarRing B] [Module R B] [IsScalarTower R B B]
  [SMulCommClass R B B] [StarModule R B]

variable (R A) in
/-- The homomorphism from the projection `K₀`-group of `A`, the Grothendieck group of the classes
of matrix projections over `A` itself, to `K₀(A)`, induced by the inclusion `A → A⁺`. For unital
`A` it is an isomorphism (`TauCeti.UnitizationKZero.ofProjectionKZero_bijective`). -/
def ofProjectionKZero : ProjectionKZero A →+ UnitizationKZero R A :=
  (ProjectionKZero.map
    (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R A))).codRestrict _
    fun x ↦ by
      rw [mem_iff, augmentation_def, ProjectionKZero.map_map,
        ProjectionKZero.map_eq_zero_of_forall_eq_zero, zero_apply]
      intro a
      simp

theorem coe_ofProjectionKZero (x : ProjectionKZero A) :
    (ofProjectionKZero R A x : ProjectionKZero (Unitization R A)) =
      ProjectionKZero.map
        (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R A)) x :=
  (rfl)

/-- `TauCeti.UnitizationKZero.ofProjectionKZero` is natural for star homomorphisms, unital or
not. -/
@[simp]
theorem map_ofProjectionKZero (φ : A →⋆ₙₐ[R] B) (x : ProjectionKZero A) :
    map φ (ofProjectionKZero R A x) =
      ofProjectionKZero R B (ProjectionKZero.map (NonUnitalStarRingHom.ofClass φ) x) := by
  refine Subtype.ext ?_
  rw [coe_map, coe_ofProjectionKZero, coe_ofProjectionKZero, ProjectionKZero.map_map,
    ProjectionKZero.map_map]
  congr 2
  ext a <;> simp

/-- For unital `A`, `TauCeti.UnitizationKZero.ofProjectionKZero` is inverse to
`TauCeti.UnitizationKZero.unitalEquiv`. -/
theorem unitalEquiv_ofProjectionKZero {A : Type*} [Ring A] [StarRing A] [Algebra R A]
    [StarModule R A] (x : ProjectionKZero A) :
    unitalEquiv R A (ofProjectionKZero R A x) = x := by
  have h : (NonUnitalStarRingHom.ofClass
      (Unitization.starLift (NonUnitalStarAlgHom.id R A))).comp
        (NonUnitalStarRingHom.ofClass (Unitization.inrNonUnitalStarAlgHom R A)) =
      NonUnitalStarRingHom.id A := by
    ext a
    simp
  rw [unitalEquiv_apply_eq_map, coe_ofProjectionKZero, ProjectionKZero.map_map, h,
    ProjectionKZero.map_id, AddMonoidHom.id_apply]

/-- For unital `A`, the `K₀`-group is the Grothendieck group of matrix projections over `A`. -/
theorem ofProjectionKZero_bijective {A : Type*} [Ring A] [StarRing A] [Algebra R A]
    [StarModule R A] : Function.Bijective (ofProjectionKZero R A) := by
  convert (unitalEquiv R A).symm.bijective
  ext1 x
  rw [AddEquiv.eq_symm_apply, unitalEquiv_ofProjectionKZero]

end Class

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

private theorem cornerHom_apply {B : Type*} [CStarAlgebra B] (i : n) (b : B) (j k : n) :
    CStarMatrix.singleNonUnitalStarAlgHom B i b j k = if i = j ∧ i = k then b else 0 := by
  rw [CStarMatrix.singleNonUnitalStarAlgHom_apply]
  exact Matrix.single_apply ..

private theorem map_cornerHom_bijective (B : Type*) [CStarAlgebra B] (i : n) :
    Function.Bijective (map (CStarMatrix.singleNonUnitalStarAlgHom B i)) := by
  rw [CStarMatrix.singleNonUnitalStarAlgHom, map_comp]
  exact (map_starAlgEquiv_bijective _).comp (map_single_bijective_of_unital i)

/-- The unitization extension `0 → A → A⁺ → ℂ → 0` is exact in the middle. -/
private theorem exact_inr_fst : Function.Exact (Unitization.inrNonUnitalStarAlgHom ℂ A)
    (Unitization.fstStarAlgHom ℂ A).toNonUnitalStarAlgHom := fun x ↦ by
  refine ⟨fun h ↦ ⟨x.snd, Unitization.ext ?_ ?_⟩, ?_⟩
  · simpa using h.symm
  · simp
  · rintro ⟨a, rfl⟩
    simp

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
  have hex : Function.Exact ι ε := exact_inr_fst
  have hιₙ (M : Matrix n n A) (j k : n) : ιₙ M j k = ι (M j k) := by rfl
  have hεₙ (M : CStarMatrix n n (Unitization ℂ A)) (j k : n) : εₙ M j k = ε (M j k) := by rfl
  have hex' : Function.Exact ιₙ εₙ := fun M ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · choose N hN using fun j k ↦ (hex (M j k)).1 (by rw [← hεₙ, h]; rfl)
      exact ⟨Matrix.of N, CStarMatrix.ext fun j k ↦ hN j k⟩
    · rintro ⟨N, rfl⟩
      exact CStarMatrix.ext fun j k ↦ hex.apply_apply_eq_zero _
  have hsₙ' : εₙ.comp sₙ = NonUnitalStarAlgHom.id ℂ _ :=
    NonUnitalStarAlgHom.ext fun M ↦ CStarMatrix.ext fun j k ↦ DFunLike.congr_fun hε (M j k)
  -- the corner embeddings of the three columns commute with the rows
  have h₁ : ιₙ.comp (singleNonUnitalStarAlgHom ℂ A i) =
      (CStarMatrix.singleNonUnitalStarAlgHom _ i).comp ι := by
    refine NonUnitalStarAlgHom.ext fun a ↦ CStarMatrix.ext fun j k ↦
      (hιₙ (singleNonUnitalStarAlgHom ℂ A i a) j k).trans <|
        Eq.trans ?_ (cornerHom_apply i (ι a) j k).symm
    rw [singleNonUnitalStarAlgHom_apply, Matrix.single_apply, apply_ite ι, _root_.map_zero]
  have h₂ : εₙ.comp (CStarMatrix.singleNonUnitalStarAlgHom _ i) =
      (CStarMatrix.singleNonUnitalStarAlgHom ℂ i).comp ε := by
    refine NonUnitalStarAlgHom.ext fun a ↦ CStarMatrix.ext fun j k ↦
      (hεₙ (CStarMatrix.singleNonUnitalStarAlgHom _ i a) j k).trans <|
        Eq.trans ?_ (cornerHom_apply i (ε a) j k).symm
    rw [cornerHom_apply, apply_ite ε, _root_.map_zero]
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
  rw [CStarMatrix.singleNonUnitalStarAlgHom, map_comp]
  exact (map_starAlgEquiv_bijective _).comp (map_singleNonUnitalStarAlgHom_bijective i)

end Corner

/-! ### Classes of projections -/

section ProjectionClass

variable {K : Type*} [NonUnitalCStarAlgebra K] {p q : K}

/-- The star homomorphism `ℂ → K`, `z ↦ z p`, of a projection `p` of a C⋆-algebra `K`. -/
def _root_.TauCeti.smulProjection (hp : IsStarProjection p) : ℂ →⋆ₙₐ[ℂ] K where
  toFun z := z • p
  map_smul' := by simp [smul_smul]
  map_zero' := zero_smul ..
  map_add' z w := add_smul ..
  map_mul' z w := by rw [smul_mul_smul_comm, hp.isIdempotentElem.eq]
  map_star' z := by rw [star_smul, hp.isSelfAdjoint.star_eq]

@[simp]
theorem _root_.TauCeti.smulProjection_apply (hp : IsStarProjection p) (z : ℂ) :
    smulProjection hp z = z • p :=
  (rfl)

private theorem map_smulProjection_matrix_one (hp : IsStarProjection p) :
    (1 : Matrix (Fin 1) (Fin 1) ℂ).map (smulProjection hp) = Matrix.of fun _ _ ↦ p := by
  ext i j
  simp [Subsingleton.elim i j]

/-- The class in `K₀(K)` of a projection of a C⋆-algebra `K`: the class of the `1 × 1` matrix with
entry `p`. -/
def projectionClass (hp : IsStarProjection p) : UnitizationKZero ℂ K :=
  ofProjectionKZero ℂ K <| GrothendieckAddGroup.of <| ProjectionMonoid.mk
    (Matrix.of fun _ _ : Fin 1 ↦ p) <| map_smulProjection_matrix_one hp ▸
      (IsStarProjection.one _).matrix_map (NonUnitalStarRingHom.ofClass (smulProjection hp))

/-- The homomorphism `z ↦ z p` sends the generator `[1]` of `K₀(ℂ)` to the class of `p`. -/
theorem map_smulProjection_one (hp : IsStarProjection p) :
    map (smulProjection hp) (ofProjectionKZero ℂ ℂ (GrothendieckAddGroup.of
      (ProjectionMonoid.mk (1 : Matrix (Fin 1) (Fin 1) ℂ) (.one _)))) = projectionClass hp := by
  rw [map_ofProjectionKZero, ProjectionKZero.map_of_mk, projectionClass]
  congr 3
  exact map_smulProjection_matrix_one hp

/-- Star homomorphisms send classes of projections to classes of projections. -/
theorem map_projectionClass {L : Type*} [NonUnitalCStarAlgebra L] (φ : K →⋆ₙₐ[ℂ] L)
    (hp : IsStarProjection p) : map φ (projectionClass hp) = projectionClass (hp.map φ) := by
  rw [← map_smulProjection_one, map_map, ← map_smulProjection_one]
  congr 2
  ext z
  simp

/-- The class of a sum of orthogonal projections is the sum of their classes. -/
theorem projectionClass_add (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : IsStarProjection (p + q)) (h : p * q = 0) :
    projectionClass hpq = projectionClass hp + projectionClass hq := by
  rw [← map_smulProjection_one, map_eq_add_of_orthogonal (φ := smulProjection hp)
    (ψ := smulProjection hq) (by simp) (by simp [smul_mul_smul_comm, h]), add_apply,
    map_smulProjection_one, map_smulProjection_one]

end ProjectionClass

end UnitizationKZero

end TauCeti
