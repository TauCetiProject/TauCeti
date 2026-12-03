/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Piecewise
public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.ShortSegment
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.BoundaryValue
public import TauCeti.LinearAlgebra.BilinearForm.NegativeIndex
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Smoothness
import Mathlib.LinearAlgebra.Projection
import TauCeti.Data.Fin.Basic

/-!
# Broken Jacobi fields

Let `γ` be a geodesic on `[a, b]` and `a = τ₀ < τ₁ < ⋯ < τ_{k+1} = b` a subdivision in which
consecutive points are not conjugate along `γ` (`TauCeti.Manifold.IsNonconjugateSubdivision`).
Given values `v₀, …, v_{k+1}` at the subdivision points, the two-point boundary value problem for
Jacobi fields gives, for each piece `[τᵢ, τᵢ₊₁]`, the unique Jacobi field on `[a, b]` with values
`vᵢ` at `τᵢ` and `vᵢ₊₁` at `τᵢ₊₁`. These agree at shared subdivision points, and gluing them gives
the broken Jacobi field `TauCeti.Manifold.brokenJacobiField`: it takes the values `vⱼ` at the
subdivision points and is a Jacobi field on each piece, and by non-conjugacy it is the only such
field with these node values. It depends linearly on the node values, and bundles into a
continuous piecewise smooth section along `γ` (`TauCeti.Manifold.brokenJacobiSection`).

Integration by parts on each piece expresses the index form of a broken Jacobi field against any
continuous piecewise `C¹` field `W` through the values of `W` at the subdivision points. In
particular broken Jacobi fields are index-orthogonal to the fields vanishing at every subdivision
point, and every field splits uniquely as a broken Jacobi field plus such a field. This is the
finite-dimensional reduction behind the Morse index theorem: whenever the index form is
nonnegative on the fixed-endpoint fields vanishing at the subdivision points, the negative index
of the fixed-endpoint index form is attained on the finite-dimensional space of fixed-endpoint
broken Jacobi fields. Along a geodesic, the uniform subdivisions of small mesh have no conjugate
pair of consecutive points, and by the Poincaré inequality along a curve the index form is
nonnegative on the fields vanishing at their points. So the reduction applies, and the index of
every geodesic segment is finite.

## Main definitions and results

* `TauCeti.Manifold.IsNonconjugateSubdivision`: a subdivision of `[a, b]` with no conjugate pair
  of consecutive points.
* `TauCeti.Manifold.exists_isNonconjugateSubdivision_mesh_lt`: along a geodesic such
  subdivisions exist with arbitrarily small mesh.
* `TauCeti.Manifold.brokenJacobiField`, `TauCeti.Manifold.brokenJacobiSection`: the broken Jacobi
  field with prescribed node values, as a linear map into fields and into bundled piecewise smooth
  sections.
* `TauCeti.Manifold.brokenJacobiField_apply_node`,
  `TauCeti.Manifold.isJacobiFieldOn_brokenJacobiField`: it takes the prescribed values and is a
  Jacobi field on each piece.
* `TauCeti.Manifold.brokenJacobiField_eq_of_isJacobiFieldOn` and
  `TauCeti.Manifold.mem_range_brokenJacobiSection_iff`: conversely, a field that is a Jacobi field
  on each piece is the broken Jacobi field with its node values.
* `TauCeti.Manifold.piecewiseIndexForm_brokenJacobiSection`: the index form against a broken
  Jacobi field as a sum of boundary pairings at the subdivision points.
* `TauCeti.Manifold.isCompl_range_brokenJacobiSection_ker_nodeValues` and
  `TauCeti.Manifold.piecewiseIndexForm_brokenJacobiSection_eq_zero`: the index-orthogonal splitting
  into broken Jacobi fields and fields vanishing at the subdivision points.
* `TauCeti.Manifold.negativeIndex_endpointZeroIndexForm_eq_negativeIndexOn` and
  `TauCeti.Manifold.exists_pos_forall_negativeIndex_endpointZeroIndexForm_eq_negativeIndexOn`:
  reduction of the fixed-endpoint index to broken Jacobi fields, under the nonnegativity
  hypothesis and on every sufficiently fine subdivision.
* `TauCeti.Manifold.negativeIndex_endpointZeroIndexForm_lt_top`: the fixed-endpoint index of a
  geodesic segment is finite.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press (1963),
  §15: the space of broken Jacobi fields and the reduction of the index to it.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Chapter 11.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {a b : ℝ} {k : ℕ} {τ : Fin (k + 2) → ℝ}

variable (I γ a b) in
/-- A subdivision `a = τ₀ < τ₁ < ⋯ < τ_{k+1} = b` of `[a, b]` in which no two consecutive points
are conjugate along `γ` on `[a, b]`. -/
structure IsNonconjugateSubdivision (τ : Fin (k + 2) → ℝ) : Prop where
  /-- The subdivision points are strictly increasing. -/
  strictMono : StrictMono τ
  /-- The first subdivision point is `a`. -/
  zero : τ 0 = a
  /-- The last subdivision point is `b`. -/
  last : τ (Fin.last (k + 1)) = b
  /-- Consecutive subdivision points are not conjugate along `γ` on `[a, b]`. -/
  not_isConjugateOn (i : Fin (k + 1)) : ¬ IsConjugateOn I γ (Icc a b) (τ i.castSucc) (τ i.succ)

namespace IsNonconjugateSubdivision

variable (hτ : IsNonconjugateSubdivision I γ a b τ)
include hτ

/-- Every subdivision point lies in `[a, b]`. -/
theorem mem_Icc (j : Fin (k + 2)) : τ j ∈ Icc a b :=
  ⟨hτ.zero ▸ hτ.strictMono.monotone (Fin.zero_le j),
    hτ.last ▸ hτ.strictMono.monotone (Fin.le_last j)⟩

/-- Each piece of the subdivision is nondegenerate. -/
theorem lt (i : Fin (k + 1)) : τ i.castSucc < τ i.succ :=
  hτ.strictMono (Fin.castSucc_lt_succ : i.castSucc < i.succ)

/-- Each piece of the subdivision lies in `[a, b]`. -/
theorem Icc_subset (i : Fin (k + 1)) : Icc (τ i.castSucc) (τ i.succ) ⊆ Icc a b :=
  Icc_subset_Icc (hτ.mem_Icc _).1 (hτ.mem_Icc _).2

end IsNonconjugateSubdivision

/-- Under nonpositive sectional curvature along `γ` on `[a, b]`, every strictly increasing
subdivision of `[a, b]` has no conjugate pair of consecutive points. -/
theorem isNonconjugateSubdivision_of_sectionalCurvature_nonpos (hτ : StrictMono τ)
    (hτa : τ 0 = a) (hτb : τ (Fin.last (k + 1)) = b)
    (hK : ∀ r ∈ Icc a b, ∀ u v : TangentSpace I (γ r), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (γ r) u v ≤ 0) :
    IsNonconjugateSubdivision I γ a b τ :=
  ⟨hτ, hτa, hτb, fun _ ↦ not_isConjugateOn_of_sectionalCurvature_nonpos isPreconnected_Icc hK⟩

/-- Along a geodesic on `[a, b]` with `a < b`, there are subdivisions of `[a, b]` of arbitrarily
small mesh with no conjugate pair of consecutive points. -/
theorem exists_isNonconjugateSubdivision_mesh_lt (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hab : a < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (τ : Fin (k + 2) → ℝ), IsNonconjugateSubdivision I γ a b τ ∧
      ∀ i : Fin (k + 1), τ i.succ - τ i.castSucc < δ := by
  obtain ⟨δ', hδ', hconj⟩ := exists_pos_forall_not_isConjugateOn hγ isPreconnected_Icc subset_rfl
  -- The uniform subdivision with `k + 1` pieces of length `h = (b - a) / (k + 1) < min δ δ'`.
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / min δ δ')
  have hk' : (0 : ℝ) < k + 1 := by positivity
  set h := (b - a) / (k + 1) with h_def
  have hh : 0 < h := div_pos (sub_pos.2 hab) hk'
  have hhδ : h < min δ δ' := by
    rw [h_def, div_lt_iff₀ hk', mul_comm, ← div_lt_iff₀ (lt_min hδ hδ')]
    linarith
  let τ : Fin (k + 2) → ℝ := fun j ↦ a + j * h
  have hτ : StrictMono τ := fun i j hij ↦ by
    have : (i : ℝ) < j := by exact_mod_cast hij
    simp only [τ]
    gcongr
  have hτa : τ 0 = a := by simp [τ]
  have hτb : τ (Fin.last (k + 1)) = b := by
    simp only [τ, Fin.val_last, Nat.cast_add, Nat.cast_one, h_def]
    field_simp
    ring
  have hstep (i : Fin (k + 1)) : τ i.succ - τ i.castSucc = h := by
    simp only [τ, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have hmem (j : Fin (k + 2)) : τ j ∈ Icc a b :=
    ⟨hτa ▸ hτ.monotone (Fin.zero_le j), hτb ▸ hτ.monotone (Fin.le_last j)⟩
  refine ⟨k, τ, ⟨hτ, hτa, hτb, fun i ↦ hconj _ (hmem _) _ (hmem _) ?_⟩, fun i ↦ ?_⟩
  · rw [hstep, abs_of_pos hh]
    exact hhδ.trans_le (min_le_right δ δ')
  · rw [hstep]
    exact hhδ.trans_le (min_le_left δ δ')

variable [I.Boundaryless] (hγ : IsGeodesicCurveOn I γ (Icc a b))
  (hτ : IsNonconjugateSubdivision I γ a b τ)

/-! ### The Jacobi field on one piece -/

/-- The Jacobi field on `[a, b]` taking the prescribed node values at the two ends of the `i`-th
piece `[τᵢ, τᵢ₊₁]`, as a linear function of the node values. -/
def brokenJacobiPiece (i : Fin (k + 1)) :
    (∀ j, TangentSpace I (γ (τ j))) →ₗ[ℝ] jacobiFieldSpace hγ :=
  (jacobiEndpointValuesEquiv hγ isPreconnected_Icc (hτ.mem_Icc _) (hτ.mem_Icc _) (hτ.lt i).ne
      (hτ.not_isConjugateOn i)).symm.toLinearMap ∘ₗ
    (LinearMap.proj i.castSucc).prod (LinearMap.proj i.succ)

/-- The `i`-th piece takes the prescribed value at the left end `τᵢ`. -/
@[simp]
theorem brokenJacobiPiece_apply_left (i : Fin (k + 1)) (v : ∀ j, TangentSpace I (γ (τ j))) :
    (brokenJacobiPiece hγ hτ i v).val (τ i.castSucc) = v i.castSucc := by
  simp [brokenJacobiPiece]

/-- The `i`-th piece takes the prescribed value at the right end `τᵢ₊₁`. -/
@[simp]
theorem brokenJacobiPiece_apply_right (i : Fin (k + 1)) (v : ∀ j, TangentSpace I (γ (τ j))) :
    (brokenJacobiPiece hγ hτ i v).val (τ i.succ) = v i.succ := by
  simp [brokenJacobiPiece]

/-- Two pieces agree on the intersection of their subintervals `[τᵢ, τᵢ₊₁]` and `[τⱼ, τⱼ₊₁]`,
which is empty or a single shared subdivision point. -/
theorem brokenJacobiPiece_apply_eq {i j : Fin (k + 1)} {t : ℝ}
    (hi : t ∈ Icc (τ i.castSucc) (τ i.succ)) (hj : t ∈ Icc (τ j.castSucc) (τ j.succ))
    (v : ∀ j, TangentSpace I (γ (τ j))) :
    (brokenJacobiPiece hγ hτ i v).val t = (brokenJacobiPiece hγ hτ j v).val t := by
  wlog hij : i < j generalizing i j
  · rcases (not_lt.1 hij).eq_or_lt with rfl | hji
    · rfl
    · exact (this hj hi hji).symm
  have hle : τ i.succ ≤ τ j.castSucc := hτ.strictMono.monotone (Fin.succ_le_castSucc_iff.2 hij)
  have hnode : i.succ = j.castSucc := hτ.strictMono.injective (hle.antisymm (hj.1.trans hi.2))
  obtain rfl : t = τ i.succ := hi.2.antisymm (hle.trans hj.1)
  rw [brokenJacobiPiece_apply_right, hnode, brokenJacobiPiece_apply_left]

/-! ### The broken Jacobi field -/

/-- **The broken Jacobi field** with prescribed values at the subdivision points: on each piece
`[τᵢ, τᵢ₊₁]` it is the Jacobi field with the prescribed values at `τᵢ` and `τᵢ₊₁`, and it vanishes
outside `[a, b]`. -/
def brokenJacobiField : (∀ j, TangentSpace I (γ (τ j))) →ₗ[ℝ] ∀ t, TangentSpace I (γ t) :=
  LinearMap.pi fun t ↦ open Classical in
    if h : ∃ i : Fin (k + 1), t ∈ Icc (τ i.castSucc) (τ i.succ) then
      (LinearMap.proj t).comp
        ((jacobiFieldSpace hγ).subtype.comp (brokenJacobiPiece hγ hτ h.choose))
    else 0

/-- On each piece, the broken Jacobi field is the Jacobi field of that piece. -/
theorem brokenJacobiField_eq_brokenJacobiPiece {i : Fin (k + 1)} {t : ℝ}
    (ht : t ∈ Icc (τ i.castSucc) (τ i.succ)) (v : ∀ j, TangentSpace I (γ (τ j))) :
    brokenJacobiField hγ hτ v t = (brokenJacobiPiece hγ hτ i v).val t := by
  have h : ∃ i : Fin (k + 1), t ∈ Icc (τ i.castSucc) (τ i.succ) := ⟨i, ht⟩
  rw [brokenJacobiField, LinearMap.pi_apply, dite_eq_left_of_eq_true (eq_true h)]
  exact brokenJacobiPiece_apply_eq hγ hτ h.choose_spec ht v

/-- The broken Jacobi field vanishes outside `[a, b]`. -/
theorem brokenJacobiField_apply_of_notMem {t : ℝ} (ht : t ∉ Icc a b)
    (v : ∀ j, TangentSpace I (γ (τ j))) : brokenJacobiField hγ hτ v t = 0 := by
  have h : ¬ ∃ i : Fin (k + 1), t ∈ Icc (τ i.castSucc) (τ i.succ) :=
    fun ⟨i, hi⟩ ↦ ht (hτ.Icc_subset i hi)
  rw [brokenJacobiField, LinearMap.pi_apply, dite_eq_right_of_eq_false (eq_false h)]
  exact LinearMap.zero_apply v

/-- The broken Jacobi field takes the prescribed value at each subdivision point. -/
@[simp]
theorem brokenJacobiField_apply_node (v : ∀ j, TangentSpace I (γ (τ j))) (j : Fin (k + 2)) :
    brokenJacobiField hγ hτ v (τ j) = v j := by
  induction j using Fin.lastCases with
  | last =>
    rw [← Fin.succ_last, brokenJacobiField_eq_brokenJacobiPiece hγ hτ
      (right_mem_Icc.2 (hτ.lt (Fin.last k)).le), brokenJacobiPiece_apply_right]
  | cast i =>
    rw [brokenJacobiField_eq_brokenJacobiPiece hγ hτ (left_mem_Icc.2 (hτ.lt i).le),
      brokenJacobiPiece_apply_left]

/-- The broken Jacobi field is a Jacobi field on each piece of the subdivision. -/
theorem isJacobiFieldOn_brokenJacobiField (v : ∀ j, TangentSpace I (γ (τ j))) (i : Fin (k + 1)) :
    IsJacobiFieldOn I γ (brokenJacobiField hγ hτ v) (Icc (τ i.castSucc) (τ i.succ)) :=
  ((isJacobiFieldOn_of_mem_jacobiFieldSpace (brokenJacobiPiece hγ hτ i v)).mono
    (uniqueDiffOn_Icc (hτ.lt i)) (hτ.Icc_subset i)).congr
      fun _ ht ↦ brokenJacobiField_eq_brokenJacobiPiece hγ hτ ht v

/-- A Jacobi field on the `i`-th piece agrees there with the Jacobi field of that piece having
its node values. -/
theorem eq_brokenJacobiPiece_of_isJacobiFieldOn {X : ∀ t, TangentSpace I (γ t)} {i : Fin (k + 1)}
    (hX : IsJacobiFieldOn I γ X (Icc (τ i.castSucc) (τ i.succ))) {t : ℝ}
    (ht : t ∈ Icc (τ i.castSucc) (τ i.succ)) :
    X t = (brokenJacobiPiece hγ hτ i fun j ↦ X (τ j)).val t := by
  have hl : τ i.castSucc ∈ Icc (τ i.castSucc) (τ i.succ) := left_mem_Icc.2 (hτ.lt i).le
  have hr : τ i.succ ∈ Icc (τ i.castSucc) (τ i.succ) := right_mem_Icc.2 (hτ.lt i).le
  -- Extend `X` from the piece to a Jacobi field `Y` on `[a, b]` with the same initial data.
  obtain ⟨Y, hY, hY₀, hY₁⟩ := hγ.exists_isJacobiFieldOn isPreconnected_Icc
    (hτ.mem_Icc i.castSucc) (X (τ i.castSucc))
    (alongCurveWithin (leviCivitaConnection I M) γ X (Icc (τ i.castSucc) (τ i.succ))
      (τ i.castSucc))
  have hXY {t : ℝ} (ht : t ∈ Icc (τ i.castSucc) (τ i.succ)) : X t = Y t :=
    hX.eq_of_eq_of_alongCurveWithin_eq_inter hY
      (by rw [inter_eq_left.2 (hτ.Icc_subset i)]; exact isPreconnected_Icc)
      ⟨hl, hτ.Icc_subset i hl⟩ hY₀.symm hY₁.symm ⟨ht, hτ.Icc_subset i ht⟩
  -- Non-conjugacy of the ends of the piece identifies `Y` with the piece.
  have hYP : hY.toJacobiFieldSpace = brokenJacobiPiece hγ hτ i fun j ↦ X (τ j) := by
    refine (jacobiEndpointValues_injective_iff hγ (hτ.mem_Icc _) (hτ.mem_Icc _) (hτ.lt i).ne).2
      (hτ.not_isConjugateOn i) ?_
    rw [jacobiEndpointValues_apply, jacobiEndpointValues_apply, brokenJacobiPiece_apply_left,
      brokenJacobiPiece_apply_right, hY.toJacobiFieldSpace_apply (hτ.mem_Icc _),
      hY.toJacobiFieldSpace_apply (hτ.mem_Icc _), ← hXY hl, ← hXY hr]
  rw [hXY ht, ← hYP, hY.toJacobiFieldSpace_apply (hτ.Icc_subset i ht)]

/-- **Uniqueness of broken Jacobi fields.** A field that is a Jacobi field on each piece of the
subdivision agrees on `[a, b]` with the broken Jacobi field having its node values. -/
theorem brokenJacobiField_eq_of_isJacobiFieldOn {X : ∀ t, TangentSpace I (γ t)}
    (hX : ∀ i : Fin (k + 1), IsJacobiFieldOn I γ X (Icc (τ i.castSucc) (τ i.succ))) {t : ℝ}
    (ht : t ∈ Icc a b) : brokenJacobiField hγ hτ (fun j ↦ X (τ j)) t = X t := by
  obtain ⟨i, hi⟩ := TauCeti.exists_mem_Icc_castSucc_succ τ (Nat.succ_ne_zero k)
    (by rwa [hτ.zero, hτ.last])
  rw [brokenJacobiField_eq_brokenJacobiPiece hγ hτ hi,
    ← eq_brokenJacobiPiece_of_isJacobiFieldOn hγ hτ (hX i) hi]

/-- The tangent-bundle lift of a broken Jacobi field is piecewise `C^n` on `[a, b]`, for every
`n ≤ ∞`, with the subdivision as witnessing partition. -/
theorem isPiecewiseContMDiffOn_brokenJacobiField {n : ℕ∞ω} [ENat.LEInfty n]
    (v : ∀ j, TangentSpace I (γ (τ j))) :
    IsPiecewiseContMDiffOn I.tangent n
      (fun t ↦ TotalSpace.mk' E (γ t) (brokenJacobiField hγ hτ v t)) a b :=
  .of_partition τ hτ.zero hτ.last hτ.lt fun i ↦
    (isJacobiFieldOn_brokenJacobiField hγ hτ v i).contMDiffOn_infty.of_le ENat.LEInfty.out

/-! ### Broken Jacobi fields as piecewise smooth sections -/

section Section

variable {n : ℕ∞ω} [ENat.LEInfty n] (hγp : IsPiecewiseContMDiffOn I n γ a b)

/-- The broken Jacobi field with prescribed node values, as a bundled continuous piecewise `C^n`
section along `γ` on `[a, b]`. -/
def brokenJacobiSection :
    (∀ j, TangentSpace I (γ (τ j))) →ₗ[ℝ]
      PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγp where
  toFun v :=
    .ofPiecewise (brokenJacobiField hγ hτ v) (isPiecewiseContMDiffOn_brokenJacobiField hγ hτ v)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The bundled broken Jacobi section has the values of the broken Jacobi field. -/
@[simp]
theorem brokenJacobiSection_apply (v : ∀ j, TangentSpace I (γ (τ j))) (t : Icc a b) :
    (brokenJacobiSection hγ hτ hγp v).val t = brokenJacobiField hγ hτ v t :=
  PiecewiseContMDiffSectionAlong.ofPiecewise_apply _ _ t

/-- The zero extension of the bundled broken Jacobi section is the broken Jacobi field. -/
@[simp]
theorem extendByZero_brokenJacobiSection (v : ∀ j, TangentSpace I (γ (τ j))) :
    (brokenJacobiSection hγ hτ hγp v).extendByZero = brokenJacobiField hγ hτ v := by
  ext t
  by_cases ht : t ∈ Icc a b
  · simp [ht]
  · simp [ht, brokenJacobiField_apply_of_notMem hγ hτ ht]

/-- The node values of the broken Jacobi section are the prescribed ones. -/
@[simp]
theorem nodeValues_brokenJacobiSection (v : ∀ j, TangentSpace I (γ (τ j))) :
    PiecewiseContMDiffSectionAlong.nodeValues τ hτ.mem_Icc (brokenJacobiSection hγ hτ hγp v) =
      v :=
  funext fun j ↦ by simp

/-- The bundled broken Jacobi section is determined by its node values. -/
theorem brokenJacobiSection_injective : Function.Injective (brokenJacobiSection hγ hτ hγp) :=
  Function.LeftInverse.injective (nodeValues_brokenJacobiSection hγ hτ hγp)

/-- A section is a broken Jacobi section exactly when its zero extension is a Jacobi field on
each piece of the subdivision. -/
theorem mem_range_brokenJacobiSection_iff
    {W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγp} :
    W ∈ LinearMap.range (brokenJacobiSection hγ hτ hγp) ↔
      ∀ i : Fin (k + 1), IsJacobiFieldOn I γ W.extendByZero (Icc (τ i.castSucc) (τ i.succ)) := by
  refine ⟨?_, fun hW ↦ ⟨PiecewiseContMDiffSectionAlong.nodeValues τ hτ.mem_Icc W, ?_⟩⟩
  · rintro ⟨v, rfl⟩ i
    rw [extendByZero_brokenJacobiSection]
    exact isJacobiFieldOn_brokenJacobiField hγ hτ v i
  · have hv : PiecewiseContMDiffSectionAlong.nodeValues τ hτ.mem_Icc W =
        fun j ↦ W.extendByZero (τ j) :=
      funext fun j ↦ by
        rw [PiecewiseContMDiffSectionAlong.nodeValues_apply,
          W.extendByZero_apply_of_mem (hτ.mem_Icc j)]
    ext t
    rw [brokenJacobiSection_apply, hv, brokenJacobiField_eq_of_isJacobiFieldOn hγ hτ hW t.property,
      W.extendByZero_coe]

/-- A broken Jacobi section vanishes at both ends of `[a, b]` exactly when the first and last
node values vanish. -/
theorem brokenJacobiSection_mem_endpointZero_iff (v : ∀ j, TangentSpace I (γ (τ j))) :
    brokenJacobiSection hγ hτ hγp v ∈ PiecewiseContMDiffSectionAlong.endpointZero ↔
      v 0 = 0 ∧ v (Fin.last (k + 1)) = 0 := by
  rw [PiecewiseContMDiffSectionAlong.mem_endpointZero_iff_nodeValues τ hτ.mem_Icc hτ.zero hτ.last,
    nodeValues_brokenJacobiSection]

/-! ### The index form against broken Jacobi fields -/

/-- **The index form against a broken Jacobi field.** For a broken Jacobi field `J` with pieces
`Jᵢ` and any continuous piecewise `C¹` section `W`,
`I(J, W) = ∑ᵢ (⟪D_t Jᵢ(τᵢ₊₁), W(τᵢ₊₁)⟫ - ⟪D_t Jᵢ(τᵢ), W(τᵢ)⟫)`. -/
theorem piecewiseIndexForm_brokenJacobiSection (hn : 1 ≤ n) (v : ∀ j, TangentSpace I (γ (τ j)))
    (W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγp) :
    piecewiseIndexForm hγp hn (brokenJacobiSection hγ hτ hγp v) W =
      ∑ i : Fin (k + 1),
        (inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ (brokenJacobiPiece hγ hτ i v).val
            (Icc a b) (τ i.succ)) (W.extendByZero (τ i.succ)) -
          inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ (brokenJacobiPiece hγ hτ i v).val
            (Icc a b) (τ i.castSucc)) (W.extendByZero (τ i.castSucc))) := by
  have hJ := (isPiecewiseContMDiffOn_brokenJacobiField (n := 1) hγ hτ v)
  have hW := W.isPiecewiseContMDiffOn_extendByZero.of_le hn
  have hsum := sum_indexForm_adjacent_intervals (I := I) (γ := γ) (V := brokenJacobiField hγ hτ v)
    (W := W.extendByZero) τ fun i ↦
      (hJ.mono (hτ.mem_Icc _).1 (hτ.lt i) (hτ.mem_Icc _).2).intervalIntegrable_indexFormIntegrand
        (hW.mono (hτ.mem_Icc _).1 (hτ.lt i) (hτ.mem_Icc _).2)
  rw [hτ.zero, hτ.last] at hsum
  rw [piecewiseIndexForm_apply, extendByZero_brokenJacobiSection, ← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [indexForm_congr (V := brokenJacobiField hγ hτ v) (P := (brokenJacobiPiece hγ hτ i v).val)
      (fun _ _ ↦ rfl) (fun t ht ↦ heq_of_eq (brokenJacobiField_eq_brokenJacobiPiece hγ hτ
        (Ioo_subset_Icc_self (uIoo_of_lt (hτ.lt i) ▸ ht)) v)) fun _ _ ↦ HEq.rfl]
  exact IsJacobiFieldOn.indexForm_eq_inner_sub_inner_of_isPiecewiseContMDiffOn
    (isJacobiFieldOn_of_mem_jacobiFieldSpace _)
    (hW.mono (hτ.mem_Icc _).1 (hτ.lt i) (hτ.mem_Icc _).2) (hτ.Icc_subset i)

/-- **Index orthogonality.** A broken Jacobi section is index-orthogonal to every continuous
piecewise smooth section vanishing at all subdivision points. -/
theorem piecewiseIndexForm_brokenJacobiSection_eq_zero (hn : 1 ≤ n)
    (v : ∀ j, TangentSpace I (γ (τ j)))
    {W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγp}
    (hW : PiecewiseContMDiffSectionAlong.nodeValues τ hτ.mem_Icc W = 0) :
    piecewiseIndexForm hγp hn (brokenJacobiSection hγ hτ hγp v) W = 0 := by
  have h (j : Fin (k + 2)) : W.extendByZero (τ j) = 0 := by
    rw [W.extendByZero_apply_of_mem (hτ.mem_Icc j)]
    simpa using congrFun hW j
  rw [piecewiseIndexForm_brokenJacobiSection]
  simp [h]

/-- **Splitting off the broken Jacobi fields.** Every continuous piecewise smooth section along
`γ` is uniquely the sum of a broken Jacobi section and a section vanishing at all subdivision
points. -/
theorem isCompl_range_brokenJacobiSection_ker_nodeValues :
    IsCompl (LinearMap.range (brokenJacobiSection hγ hτ hγp))
      (LinearMap.ker (PiecewiseContMDiffSectionAlong.nodeValues (hγ := hγp) τ hτ.mem_Icc)) := by
  have hker : LinearMap.ker (brokenJacobiSection hγ hτ hγp).rangeRestrict = ⊥ := by
    rw [LinearMap.ker_rangeRestrict, LinearMap.ker_eq_bot]
    exact brokenJacobiSection_injective hγ hτ hγp
  rw [← LinearMap.ker_comp_of_ker_eq_bot _ hker]
  refine LinearMap.isCompl_of_proj fun X ↦ ?_
  obtain ⟨v, hv⟩ := LinearMap.mem_range.1 X.property
  ext1
  simp [← hv]

/-! ### Reduction of the fixed-endpoint index -/

/-- **Splitting of the fixed-endpoint fields.** Every fixed-endpoint section is the sum of a
fixed-endpoint broken Jacobi section and a section vanishing at all subdivision points. -/
theorem comap_range_brokenJacobiSection_sup_comap_ker_nodeValues_eq_top :
    (LinearMap.range (brokenJacobiSection hγ hτ hγp)).comap
        (PiecewiseContMDiffSectionAlong.endpointZero (hγ := hγp)).subtype ⊔
      (LinearMap.ker (PiecewiseContMDiffSectionAlong.nodeValues (hγ := hγp) τ hτ.mem_Icc)).comap
        (PiecewiseContMDiffSectionAlong.endpointZero (hγ := hγp)).subtype = ⊤ := by
  refine eq_top_iff.2 fun X _ ↦ Submodule.mem_sup.2 ?_
  let v := PiecewiseContMDiffSectionAlong.nodeValues (hγ := hγp) τ hτ.mem_Icc X.val
  have hv : brokenJacobiSection hγ hτ hγp v ∈ PiecewiseContMDiffSectionAlong.endpointZero :=
    (brokenJacobiSection_mem_endpointZero_iff hγ hτ hγp v).2
      ((PiecewiseContMDiffSectionAlong.mem_endpointZero_iff_nodeValues τ hτ.mem_Icc hτ.zero
        hτ.last X.val).1 X.property)
  refine ⟨⟨_, hv⟩, Submodule.mem_comap.2 ⟨v, rfl⟩, X - ⟨_, hv⟩, ?_, add_sub_cancel _ _⟩
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  simp [v]

/-- **Reduction of the index to broken Jacobi fields.** If the fixed-endpoint index form is
nonnegative on the fixed-endpoint sections vanishing at all subdivision points, then its negative
index equals its negative index on the fixed-endpoint broken Jacobi sections. -/
theorem negativeIndex_endpointZeroIndexForm_eq_negativeIndexOn (hn : 1 ≤ n)
    (hpos : ∀ X : PiecewiseContMDiffSectionAlong.endpointZero (F := E) (V := TangentSpace I)
        (hγ := hγp), PiecewiseContMDiffSectionAlong.nodeValues τ hτ.mem_Icc X.val = 0 →
      0 ≤ endpointZeroIndexForm hγp hn X X) :
    (endpointZeroIndexForm hγp hn).negativeIndex =
      (endpointZeroIndexForm hγp hn).negativeIndexOn
        ((LinearMap.range (brokenJacobiSection hγ hτ hγp)).comap
          (PiecewiseContMDiffSectionAlong.endpointZero (hγ := hγp)).subtype) := by
  let Z := PiecewiseContMDiffSectionAlong.endpointZero (F := E) (V := TangentSpace I) (hγ := hγp)
  let A := (LinearMap.range (brokenJacobiSection hγ hτ hγp)).comap Z.subtype
  let C := (LinearMap.ker (PiecewiseContMDiffSectionAlong.nodeValues (hγ := hγp) τ
    hτ.mem_Icc)).comap Z.subtype
  have hAC : ∀ X ∈ A, ∀ Y ∈ C, endpointZeroIndexForm hγp hn X Y = 0 := by
    intro X hX Y hY
    obtain ⟨v, hv⟩ := Submodule.mem_comap.1 hX
    rw [endpointZeroIndexForm_apply, ← Submodule.subtype_apply, ← hv]
    exact piecewiseIndexForm_brokenJacobiSection_eq_zero hγ hτ hγp hn v
      (LinearMap.mem_ker.1 (Submodule.mem_comap.1 hY))
  have hCA : ∀ Y ∈ C, ∀ X ∈ A, endpointZeroIndexForm hγp hn Y X = 0 :=
    fun Y hY X hX ↦ (endpointZeroIndexForm_comm hγp hn Y X).trans (hAC X hX Y hY)
  have hC : ∀ Y ∈ C, 0 ≤ endpointZeroIndexForm hγp hn Y Y :=
    fun Y hY ↦ hpos Y (LinearMap.mem_ker.1 (Submodule.mem_comap.1 hY))
  rw [LinearMap.BilinForm.negativeIndex_def,
    ← comap_range_brokenJacobiSection_sup_comap_ker_nodeValues_eq_top hγ hτ hγp]
  exact (endpointZeroIndexForm hγp hn).negativeIndexOn_sup_eq_left hAC hCA hC

/-- The fixed-endpoint broken Jacobi sections form a finite-dimensional space. -/
theorem finiteDimensional_comap_range_brokenJacobiSection :
    FiniteDimensional ℝ ((LinearMap.range (brokenJacobiSection hγ hτ hγp)).comap
      (PiecewiseContMDiffSectionAlong.endpointZero (hγ := hγp)).subtype) := by
  have : FiniteDimensional ℝ (LinearMap.ker (PiecewiseContMDiffSectionAlong.endpointZero
      (F := E) (V := TangentSpace I) (hγ := hγp)).subtype) := by
    rw [Submodule.ker_subtype]
    infer_instance
  infer_instance

/-- **Reduction of the index to broken Jacobi fields on fine subdivisions.** Along a geodesic on
`[a, b]` there is `δ > 0` such that, for every subdivision of mesh less than `δ` with no conjugate
pair of consecutive points, the negative index of the fixed-endpoint index form equals its
negative index on the fixed-endpoint broken Jacobi sections. -/
theorem exists_pos_forall_negativeIndex_endpointZeroIndexForm_eq_negativeIndexOn (hn : 1 ≤ n) :
    ∃ δ > 0, ∀ (k : ℕ) (τ : Fin (k + 2) → ℝ) (hτ : IsNonconjugateSubdivision I γ a b τ),
      (∀ i : Fin (k + 1), τ i.succ - τ i.castSucc < δ) →
      (endpointZeroIndexForm hγp hn).negativeIndex =
        (endpointZeroIndexForm hγp hn).negativeIndexOn
          ((LinearMap.range (brokenJacobiSection hγ hτ hγp)).comap
            (PiecewiseContMDiffSectionAlong.endpointZero (hγ := hγp)).subtype) := by
  obtain ⟨δ, hδ, hnonneg⟩ :=
    exists_pos_forall_indexForm_self_nonneg_of_forall_eq_zero (hγ.contMDiffOn.of_le one_le_two)
  refine ⟨δ, hδ, fun k τ hτ hmesh ↦ ?_⟩
  refine negativeIndex_endpointZeroIndexForm_eq_negativeIndexOn hγ hτ hγp hn fun X hX ↦ ?_
  rw [endpointZeroIndexForm_apply, piecewiseIndexForm_apply]
  refine hnonneg k τ hτ.strictMono hτ.zero hτ.last hmesh _
    (X.val.isPiecewiseContMDiffOn_extendByZero.of_le hn) fun j ↦ ?_
  rw [X.val.extendByZero_apply_of_mem (hτ.mem_Icc j)]
  simpa using congrFun hX j

include hγ in
/-- **Finiteness of the index.** Along a geodesic on `[a, b]`, the negative index of the
fixed-endpoint index form on continuous piecewise smooth sections is finite. -/
theorem negativeIndex_endpointZeroIndexForm_lt_top (hn : 1 ≤ n) :
    (endpointZeroIndexForm hγp hn).negativeIndex < ⊤ := by
  obtain ⟨δ, hδ, hred⟩ :=
    exists_pos_forall_negativeIndex_endpointZeroIndexForm_eq_negativeIndexOn hγ hγp hn
  obtain ⟨k, τ, hτ, hmesh⟩ := exists_isNonconjugateSubdivision_mesh_lt hγ hγp.lt hδ
  rw [hred k τ hτ hmesh]
  have := finiteDimensional_comap_range_brokenJacobiSection hγ hτ hγp
  exact (endpointZeroIndexForm hγp hn).negativeIndexOn_le_finrank.trans_lt (ENat.natCast_lt_top _)

end Section

end TauCeti.Manifold
