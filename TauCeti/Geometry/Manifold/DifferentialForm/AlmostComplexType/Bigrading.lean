/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Algebra
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType

/-!
# The bigrading of the smooth forms of an almost complex manifold

Let `J` be a smooth almost complex structure on `M`. The space `⨁ k, Ωᵏ(M, ℂ)` of the
complex-valued smooth forms of all degrees is the direct sum of the subspaces of forms of type
`(p,q)` for `J`. This file constructs this decomposition as an internal grading by `ℤ × ℤ`, the
pieces of types with a negative entry being zero. The wedge product adds the types, so that the
algebra of complex-valued smooth forms is bigraded.

The grading is indexed by `ℤ × ℤ`, rather than by `ℕ × ℕ`, because the bigraded complexes of Hodge
theory (`TauCeti.Hodge.DolbeaultComplex`) are.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.typePiece`: the forms of type `(r,s)`, for integers `r` and
  `s`, inside the direct sum of the smooth forms of all degrees.
* `TauCeti.SmoothAlmostComplexStructure.typePieceDecomposition`: the direct sum of the smooth forms
  of all degrees is the internal direct sum of the `typePiece`s.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.mem_typePiece_iff`: the nonzero elements of a `typePiece`
  are the forms of that type.
* `TauCeti.SmoothAlmostComplexStructure.coe_decompose_of`: the components of a form are its type
  projections.
* `TauCeti.SmoothAlmostComplexStructure.typePiece_gradedMonoid`: the wedge product adds types.
* `TauCeti.SmoothAlmostComplexStructure.typePieceGradedAlgebra`: the smooth forms of all degrees
  are an algebra graded by the types.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.3 and 2.6.
-/

public section

noncomputable section

open scoped ContDiff Manifold DirectSum

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M) {k p q : ℕ}

/-- The smooth forms of type `(r,s)`, as a subspace of the direct sum of the smooth forms of all
degrees. It is zero if `r` or `s` is negative. -/
def typePiece : ℤ × ℤ → Submodule ℂ (⨁ k, SmoothForm I M ℂ k)
  | (.ofNat p, .ofNat q) =>
    (J.typeForms p q).map (DirectSum.lof ℂ ℕ (fun k ↦ SmoothForm I M ℂ k) (p + q))
  | _ => ⊥

/-- For natural numbers `p` and `q`, the piece of type `(p,q)` is the space of `(p+q)`-forms of type
`(p,q)`. -/
theorem typePiece_natCast (p q : ℕ) : J.typePiece (↑p, ↑q) =
    (J.typeForms p q).map (DirectSum.lof ℂ ℕ (fun k ↦ SmoothForm I M ℂ k) (p + q)) :=
  (rfl)

/-- The piece of type `(r,s)` vanishes if `r` or `s` is negative. -/
theorem typePiece_eq_bot_of_neg {i : ℤ × ℤ} (hi : i.1 < 0 ∨ i.2 < 0) : J.typePiece i = ⊥ := by
  rcases i with ⟨p | p, q | q⟩
  · simp only [Int.ofNat_eq_natCast] at hi
    omega
  all_goals simp only [typePiece]

/-- The nonzero elements of the piece of type `i` are the forms of type `(p,q)` for natural numbers
`p` and `q` with `i = (p,q)`. -/
theorem mem_typePiece_iff {i : ℤ × ℤ} {x : ⨁ k, SmoothForm I M ℂ k} :
    x ∈ J.typePiece i ↔ x = 0 ∨ ∃ (p q k : ℕ) (φ : SmoothForm I M ℂ k),
      φ.IsOfType J p q ∧ i = (↑p, ↑q) ∧ x = DirectSum.of _ k φ := by
  constructor
  · intro hx
    by_cases hi : i.1 < 0 ∨ i.2 < 0
    · rw [J.typePiece_eq_bot_of_neg hi, Submodule.mem_bot] at hx
      exact .inl hx
    · obtain ⟨i, j⟩ := i
      simp only [not_or, not_lt] at hi
      lift i to ℕ using hi.1
      lift j to ℕ using hi.2
      rw [typePiece_natCast, Submodule.mem_map] at hx
      obtain ⟨φ, hφ, rfl⟩ := hx
      exact .inr ⟨i, j, _, φ, (J.mem_typeForms i j φ).1 hφ, rfl, DirectSum.lof_eq_of ..⟩
  · rintro (rfl | ⟨p, q, k, φ, hφ, rfl, rfl⟩)
    · exact zero_mem _
    · obtain rfl := hφ.add_eq
      rw [typePiece_natCast, ← DirectSum.lof_eq_of ℂ]
      exact Submodule.mem_map_of_mem ((J.mem_typeForms p q φ).2 hφ)

variable {J} in
/-- A form of type `(p,q)` lies in the piece of type `(p,q)`. -/
theorem _root_.TauCeti.SmoothForm.IsOfType.mem_typePiece {φ : SmoothForm I M ℂ k}
    (hφ : φ.IsOfType J p q) :
    DirectSum.of (fun k ↦ SmoothForm I M ℂ k) k φ ∈ J.typePiece (↑p, ↑q) :=
  J.mem_typePiece_iff.2 <| .inr ⟨p, q, k, φ, hφ, rfl, rfl⟩

/-- A `k`-form lies in the piece of type `(p,q)`, where `p + q = k`, exactly when it has type
`(p,q)`. -/
theorem of_mem_typePiece_iff (hpq : p + q = k) {φ : SmoothForm I M ℂ k} :
    DirectSum.of (fun k ↦ SmoothForm I M ℂ k) k φ ∈ J.typePiece (↑p, ↑q) ↔
      φ.IsOfType J p q := by
  refine ⟨fun h ↦ ?_, SmoothForm.IsOfType.mem_typePiece⟩
  subst hpq
  rw [typePiece_natCast, Submodule.mem_map] at h
  obtain ⟨ψ, hψ, h⟩ := h
  rw [DirectSum.lof_eq_of] at h
  exact DirectSum.of_injective _ h ▸ (J.mem_typeForms p q ψ).1 hψ

/-- A map from the forms of all degrees sends the piece of type `i` into the submodule `N i` if it
sends every form of type `(p,q)` into `N (p,q)`. -/
theorem map_mem_of_mem_typePiece {A F : Type*} [AddCommMonoid A] [Module ℂ A]
    [FunLike F (⨁ k, SmoothForm I M ℂ k) A] [ZeroHomClass F (⨁ k, SmoothForm I M ℂ k) A] (f : F)
    (N : ℤ × ℤ → Submodule ℂ A)
    (h : ∀ {p q k : ℕ} {φ : SmoothForm I M ℂ k}, φ.IsOfType J p q →
      f (DirectSum.of _ k φ) ∈ N (↑p, ↑q))
    {i : ℤ × ℤ} {x : ⨁ k, SmoothForm I M ℂ k} (hx : x ∈ J.typePiece i) : f x ∈ N i := by
  rcases J.mem_typePiece_iff.1 hx with rfl | ⟨p, q, k, φ, hφ, rfl, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · exact h hφ

/-- The type-`(p,q)` component of a form lies in the piece of type `(p,q)`. -/
theorem of_typeProjection_mem_typePiece (p q : ℕ) (φ : SmoothForm I M ℂ k) :
    DirectSum.of (fun k ↦ SmoothForm I M ℂ k) k (J.typeProjection p q φ) ∈
      J.typePiece (↑p, ↑q) := by
  by_cases hpq : p + q = k
  · exact (J.isOfType_typeProjection hpq φ).mem_typePiece
  · simp [hpq]

/-- The type-`(p,q)` component of the forms of degree `k`, with values in the piece of type
`(p,q)`. -/
private def toTypePiece (k : ℕ) (pq : ℕ × ℕ) :
    SmoothForm I M ℂ k →ₗ[ℂ] J.typePiece (↑pq.1, ↑pq.2) :=
  (DirectSum.lof ℂ ℕ (fun k ↦ SmoothForm I M ℂ k) k ∘ₗ J.typeProjection pq.1 pq.2).codRestrict _
    (J.of_typeProjection_mem_typePiece pq.1 pq.2)

/-- The decomposition of the smooth forms of all degrees into their types. -/
private def decomposeType : (⨁ k, SmoothForm I M ℂ k) →ₗ[ℂ] ⨁ i, J.typePiece i :=
  DirectSum.toModule ℂ ℕ _ fun k ↦ ∑ pq ∈ Finset.antidiagonal k,
    DirectSum.lof ℂ (ℤ × ℤ) (fun i ↦ J.typePiece i) (↑pq.1, ↑pq.2) ∘ₗ J.toTypePiece k pq

private theorem decomposeType_lof (φ : SmoothForm I M ℂ k) :
    J.decomposeType (DirectSum.lof ℂ ℕ _ k φ) = ∑ pq ∈ Finset.antidiagonal k,
      DirectSum.lof ℂ (ℤ × ℤ) (fun i ↦ J.typePiece i) (↑pq.1, ↑pq.2) (J.toTypePiece k pq φ) :=
  (DirectSum.toModule_lof ℂ k φ).trans (LinearMap.sum_apply _ _ _)

-- The proofs below use that `DirectSum.lof ℂ ℕ _ k` is `DirectSum.of _ k` by definition
-- (`DirectSum.lof_eq_of`).
/-- A form of type `(p,q)` is its own decomposition. -/
private theorem decomposeType_lof_of_isOfType {φ : SmoothForm I M ℂ k} (hφ : φ.IsOfType J p q) :
    J.decomposeType (DirectSum.lof ℂ ℕ _ k φ) =
      DirectSum.lof ℂ (ℤ × ℤ) (fun i ↦ J.typePiece i) (↑p, ↑q) ⟨_, hφ.mem_typePiece⟩ := by
  rw [decomposeType_lof, Finset.sum_eq_single (p, q)]
  · exact congrArg _ (Subtype.ext (congrArg (DirectSum.lof ℂ ℕ _ k) hφ.typeProjection_self))
  · intro pq _ hne
    have h : J.toTypePiece k pq φ = 0 := Subtype.ext <|
      (congrArg (DirectSum.lof ℂ ℕ _ k) (hφ.typeProjection_of_ne hne)).trans (LinearMap.map_zero _)
    rw [h, LinearMap.map_zero]
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.2 hφ.add_eq) h

private theorem coeLinearMap_comp_decomposeType :
    DirectSum.coeLinearMap J.typePiece ∘ₗ J.decomposeType = .id := by
  refine DirectSum.linearMap_ext ℂ fun k ↦ LinearMap.ext <| J.map_eq_of_forall_isOfType
    fun p q _ φ hφ ↦ ?_
  simp only [LinearMap.comp_apply, J.decomposeType_lof_of_isOfType hφ]
  exact DirectSum.coeLinearMap_lof _ _ _

private theorem decomposeType_comp_coeLinearMap :
    J.decomposeType ∘ₗ DirectSum.coeLinearMap J.typePiece = .id := by
  refine DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
  refine (congrArg J.decomposeType (DirectSum.coeLinearMap_lof _ _ _)).trans ?_
  rcases J.mem_typePiece_iff.1 hx with rfl | ⟨p, q, k, φ, hφ, rfl, rfl⟩
  · exact (LinearMap.map_zero _).trans (LinearMap.map_zero _).symm
  · exact J.decomposeType_lof_of_isOfType hφ

/-- The direct sum of the smooth forms of all degrees is the internal direct sum of the forms of
type `(r,s)`, over all `r` and `s`. -/
@[no_expose]
instance typePieceDecomposition : DirectSum.Decomposition J.typePiece :=
  DirectSum.Decomposition.ofLinearMap _ J.decomposeType J.coeLinearMap_comp_decomposeType
    J.decomposeType_comp_coeLinearMap

/-- The component of type `(p,q)` of a form is its type projection. -/
@[simp]
theorem coe_decompose_of (p q : ℕ) (φ : SmoothForm I M ℂ k) :
    (DirectSum.decompose J.typePiece (DirectSum.of _ k φ) (↑p, ↑q) :
      ⨁ k, SmoothForm I M ℂ k) = DirectSum.of _ k (J.typeProjection p q φ) := by
  refine J.map_eq_of_forall_isOfType
    (f := (J.typePiece (↑p, ↑q)).subtype ∘ₗ
      DirectSum.component ℂ (ℤ × ℤ) (fun i ↦ J.typePiece i) (↑p, ↑q) ∘ₗ
      (DirectSum.decomposeLinearEquiv J.typePiece).toLinearMap ∘ₗ DirectSum.lof ℂ ℕ _ k)
    (g := DirectSum.lof ℂ ℕ _ k ∘ₗ J.typeProjection p q) (fun p' q' _ ψ hψ ↦ ?_) φ
  by_cases h : (p, q) = (p', q')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact (DirectSum.decompose_of_mem_same _ hψ.mem_typePiece).trans
      (congrArg (DirectSum.lof ℂ ℕ _ k) hψ.typeProjection_self.symm)
  · refine (DirectSum.decompose_of_mem_ne _ hψ.mem_typePiece fun h' ↦ h ?_).trans
      ((congrArg (DirectSum.lof ℂ ℕ _ k) (hψ.typeProjection_of_ne h)).trans
        (LinearMap.map_zero _)).symm
    simpa [eq_comm] using h'

/-- The constant function `1` has type `(0,0)`, and the wedge product adds types. -/
instance typePiece_gradedMonoid : SetLike.GradedMonoid J.typePiece where
  one_mem := by
    rw [DirectSum.one_def]
    exact (SmoothForm.isOfType_zero_zero _ J).mem_typePiece
  mul_mem i j x y hx hy := by
    rcases J.mem_typePiece_iff.1 hx with rfl | ⟨p, q, k, φ, hφ, rfl, rfl⟩
    · simp
    rcases J.mem_typePiece_iff.1 hy with rfl | ⟨r, s, l, ψ, hψ, rfl, rfl⟩
    · simp
    rw [SmoothForm.of_mul_of]
    simpa using (hφ.wedgeWith (by simp [mul_assoc]) (by simp [mul_left_comm]) hψ).mem_typePiece

/-- The complex-valued smooth forms of all degrees are an algebra graded by the types. -/
instance typePieceGradedAlgebra : GradedAlgebra J.typePiece where
  __ := J.typePiece_gradedMonoid
  __ := J.typePieceDecomposition

end SmoothAlmostComplexStructure

end TauCeti
