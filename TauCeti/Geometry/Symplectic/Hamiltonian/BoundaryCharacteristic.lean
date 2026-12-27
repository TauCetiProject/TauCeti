/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.TangentSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# The oriented characteristic direction of a boundary

Let `σ` be a two-form on a manifold with boundary `M`, modelled on the Euclidean half-space
`𝓡∂ (n + 1)`, and let `ι : ∂M → M` be the inclusion of the boundary. The **characteristic
direction** at `q ∈ ∂M` is the kernel of `σ` restricted to `T_q∂M`. When `σ` is nondegenerate it is
a line, since `T_q∂M` is a hyperplane, and the lines form the characteristic foliation of `∂M`. It
is oriented by the side of `M`: a characteristic vector `C` is **positive** when `σ(N, C) > 0` for
the vectors `N` pointing into `M` (`TauCeti.SmoothTwoForm.IsPositiveCharacteristic`).

Everything follows from one description
(`TauCeti.SmoothTwoForm.isPositiveCharacteristic_iff_exists_eval₂_eq`): the vector `u ∈ T_q(∂M)` is
a positive characteristic vector exactly when `σ(v, dι u) = c v⁰` for some `c > 0` and all
`v ∈ T_qM`, where `v⁰` is the normal coordinate of `v`, positive for the inward vectors. For
nondegenerate `σ` this gives existence and uniqueness up to positive multiples. If `X_F` is the
Hamiltonian vector field of `F : M → ℝ`, in the convention `σ(X_F, ·) = dF`, then
`dF(dι u) = σ(X_F, dι u) = c X_F⁰`, so `F` increases along the oriented characteristic direction
exactly where `X_F` points into `M`
(`TauCeti.SmoothTwoForm.IsPositiveCharacteristic.mvfderiv_comp_subtypeVal_pos_iff`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsPositiveCharacteristic`: positive characteristic vectors of `∂M`.

## Main results

* `TauCeti.SmoothTwoForm.isPositiveCharacteristic_iff_exists_eval₂_eq`: the description by the
  normal coordinate.
* `TauCeti.SmoothTwoForm.isPositiveCharacteristic_iff_of_isOutwardPointing_neg`: positivity can be
  tested on a single inward vector.
* `TauCeti.SmoothTwoForm.exists_isPositiveCharacteristic`,
  `TauCeti.SmoothTwoForm.isPositiveCharacteristic_iff_exists_eq_smul`: existence, and uniqueness
  up to positive multiples, at a point where the form is nondegenerate.
* `TauCeti.SmoothTwoForm.IsPositiveCharacteristic.mvfderiv_comp_subtypeVal_pos_iff`: a function
  increases along the oriented characteristic direction exactly where its Hamiltonian vector field
  points inwards.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.4.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {σ : SmoothTwoForm (𝓡∂ (n + 1)) M}
  {q : (𝓡∂ (n + 1)).boundary M} {u u' : TangentSpace (𝓡 n) q}

/-- A tangent vector `u` of `∂M` at `q` is a **positive characteristic vector** of the two-form `σ`
when its image `C = dι u` in `T_qM` pairs to zero with every vector tangent to `∂M`, and
`σ(N, C) > 0` for every vector `N` pointing into `M`. Inward vectors are those whose negative is
outward (`TauCeti.IsOutwardPointing`). -/
def IsPositiveCharacteristic (σ : SmoothTwoForm (𝓡∂ (n + 1)) M) (q : (𝓡∂ (n + 1)).boundary M)
    (u : TangentSpace (𝓡 n) q) : Prop :=
  (∀ w : TangentSpace (𝓡 n) q, σ.eval₂ (q : M) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q u)
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q w) = 0) ∧
    ∀ N : TangentSpace (𝓡∂ (n + 1)) (q : M), IsOutwardPointing (q : M) (-N) →
      0 < σ.eval₂ (q : M) N (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q u)

/-- The defining property of positive characteristic vectors. -/
theorem isPositiveCharacteristic_def :
    σ.IsPositiveCharacteristic q u ↔
      (∀ w : TangentSpace (𝓡 n) q, σ.eval₂ (q : M) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q u)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q w) = 0) ∧
      ∀ N : TangentSpace (𝓡∂ (n + 1)) (q : M), IsOutwardPointing (q : M) (-N) →
        0 < σ.eval₂ (q : M) N (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q u) :=
  Iff.rfl

/-- If `C` pairs to zero with `T_q∂M`, then `σ(v, C)` is proportional to the normal coordinate `v⁰`
of `v`: `N⁰ σ(v, C) = v⁰ σ(N, C)`, since `N⁰ v - v⁰ N` is tangent to the boundary. -/
private theorem proj_mul_eval₂_eq {C : TangentSpace (𝓡∂ (n + 1)) (q : M)}
    (hC : ∀ w : TangentSpace (𝓡 n) q,
      σ.eval₂ (q : M) C (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q w) = 0)
    (N v : TangentSpace (𝓡∂ (n + 1)) (q : M)) :
    EuclideanSpace.proj (0 : Fin (n + 1)) N * σ.eval₂ (q : M) v C =
      EuclideanSpace.proj (0 : Fin (n + 1)) v * σ.eval₂ (q : M) N C := by
  set π : TangentSpace (𝓡∂ (n + 1)) (q : M) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  have hmem : π N • v - π v • N ∈ boundaryTangentSpace q := mem_boundaryTangentSpace_iff_proj.2 (by
    -- `EuclideanSpace.proj 0`, read on the tangent space, is `π` by definition.
    change π (π N • v - π v • N) = 0
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  rw [boundaryTangentSpace_def] at hmem
  obtain ⟨w, hw⟩ := hmem
  have h := (congrArg (σ.eval₂ (q : M) C) hw).symm.trans (hC w)
  rw [SmoothBundleForm.eval₂_swap, SmoothBundleForm.eval₂_sub_left,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_left, neg_eq_zero,
    sub_eq_zero] at h
  exact h

/-- **Positive characteristic vectors in terms of the normal coordinate.** A tangent vector `u` of
the boundary is a positive characteristic vector exactly when `σ(v, dι u)` is a fixed positive
multiple of the normal coordinate `v⁰` of `v`. -/
theorem isPositiveCharacteristic_iff_exists_eval₂_eq :
    σ.IsPositiveCharacteristic q u ↔ ∃ c : ℝ, 0 < c ∧ ∀ v : TangentSpace (𝓡∂ (n + 1)) (q : M),
      σ.eval₂ (q : M) v (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q u) =
        c * EuclideanSpace.proj (0 : Fin (n + 1)) v := by
  constructor
  · rintro ⟨hker, hpos⟩
    let N : TangentSpace (𝓡∂ (n + 1)) (q : M) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    have hN : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)) N = 1 := by simp [N]
    refine ⟨_, hpos N ((isOutwardPointing_neg_iff_proj q.property).2 (hN ▸ one_pos)), fun v ↦ ?_⟩
    have h := proj_mul_eval₂_eq (σ := σ) (q := q) hker N v
    rwa [hN, one_mul, mul_comm] at h
  · rintro ⟨c, hc, h⟩
    refine ⟨fun w ↦ ?_, fun N hN ↦ ?_⟩
    · rw [SmoothBundleForm.eval₂_swap, h,
        mem_boundaryTangentSpace_iff_proj.1 (mfderiv_subtypeVal_mem_boundaryTangentSpace q w),
        mul_zero, neg_zero]
    · rw [h]
      exact mul_pos hc ((isOutwardPointing_neg_iff_proj q.property).1 hN)

/-- Positivity of a characteristic vector can be tested on a single inward vector `N`. -/
theorem isPositiveCharacteristic_iff_of_isOutwardPointing_neg
    {N : TangentSpace (𝓡∂ (n + 1)) (q : M)} (hN : IsOutwardPointing (q : M) (-N)) :
    σ.IsPositiveCharacteristic q u ↔
      (∀ w : TangentSpace (𝓡 n) q, σ.eval₂ (q : M) (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q u)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q w) = 0) ∧
      0 < σ.eval₂ (q : M) N (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q u) := by
  refine ⟨fun h ↦ ⟨h.1, h.2 N hN⟩, fun h ↦ ⟨h.1, fun N' hN' ↦ ?_⟩⟩
  rw [isOutwardPointing_neg_iff_proj q.property] at hN hN'
  have hNN' := proj_mul_eval₂_eq (σ := σ) (q := q) h.1 N N'
  exact pos_of_mul_pos_right (hNN' ▸ mul_pos hN' h.2) hN.le

namespace IsPositiveCharacteristic

/-- A positive multiple of a positive characteristic vector is one. -/
theorem smul_pos (hu : σ.IsPositiveCharacteristic q u) {c : ℝ} (hc : 0 < c) :
    σ.IsPositiveCharacteristic q (c • u) := by
  refine ⟨fun w ↦ ?_, fun N hN ↦ ?_⟩
  · rw [map_smul, SmoothBundleForm.eval₂_smul_left, hu.1 w, smul_zero]
  · rw [map_smul, SmoothBundleForm.eval₂_smul_right]
    exact _root_.smul_pos hc (hu.2 N hN)

/-- **Increasing along the characteristic direction means that the Hamiltonian vector field points
inwards.** Let `F` be a function on `M` differentiable at the boundary point `q`, and let `σ` be
nondegenerate at `q`, that is, its flat map is invertible, so that `ι_{X_F} σ = dF` there. For a
positive characteristic vector `u`, the restriction of `F` to `∂M` increases along `u` exactly when
`X_F` points into `M` at `q`. -/
theorem mvfderiv_comp_subtypeVal_pos_iff (hu : σ.IsPositiveCharacteristic q u) {F : M → ℝ}
    (hF : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) F (q : M))
    (hσ : (σ.flat (q : M)).IsInvertible) :
    0 < mvfderiv (𝓡 n) (F ∘ Subtype.val) q u ↔
      IsOutwardPointing (q : M) (-σ.hamiltonianVectorField F (q : M)) := by
  obtain ⟨c, hc, h⟩ := isPositiveCharacteristic_iff_exists_eval₂_eq.1 hu
  have hι : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q :=
    (contMDiff_subtypeVal_boundary (k := 1)).mdifferentiableAt one_ne_zero
  rw [mvfderiv_comp_apply q hF hι, ← eval₂_hamiltonianVectorField_of_isInvertible hσ, h,
    mul_pos_iff_of_pos_left hc, isOutwardPointing_neg_iff_proj q.property]

end IsPositiveCharacteristic

/-- **The oriented characteristic direction exists**: a boundary point at which the form is
nondegenerate, that is, its flat map is invertible, carries a positive characteristic vector. -/
theorem exists_isPositiveCharacteristic (hσ : (σ.flat (q : M)).IsInvertible) :
    ∃ u : TangentSpace (𝓡 n) q, σ.IsPositiveCharacteristic q u := by
  let π : TangentSpace (𝓡∂ (n + 1)) (q : M) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  -- The vector `C` with `σ(C, ·) = -π` has `π C = -σ(C, C) = 0`, so it is tangent to the boundary.
  obtain ⟨C, hC⟩ := hσ.surjective (-π)
  have hCv (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) : σ.eval₂ (q : M) v C = π v := by
    rw [SmoothBundleForm.eval₂_swap, ← flat_apply, hC, _root_.neg_apply, neg_neg]
  have hmem : C ∈ boundaryTangentSpace q :=
    mem_boundaryTangentSpace_iff_proj.2 ((hCv C).symm.trans (SmoothBundleForm.eval₂_self _ _ _))
  rw [boundaryTangentSpace_def] at hmem
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, isPositiveCharacteristic_iff_exists_eval₂_eq.2 ⟨1, one_pos, fun v ↦ ?_⟩⟩
  rw [one_mul]
  exact (congrArg (σ.eval₂ (q : M) v) hu).trans (hCv v)

/-- **The oriented characteristic direction is unique**: at a boundary point where the form is
nondegenerate, that is, its flat map is invertible, the positive characteristic vectors are the
positive multiples of any one of them. -/
theorem isPositiveCharacteristic_iff_exists_eq_smul (hσ : (σ.flat (q : M)).IsInvertible)
    (hu : σ.IsPositiveCharacteristic q u) :
    σ.IsPositiveCharacteristic q u' ↔ ∃ c : ℝ, 0 < c ∧ u' = c • u := by
  refine ⟨fun hu' ↦ ?_, fun ⟨c, hc, h⟩ ↦ h ▸ hu.smul_pos hc⟩
  obtain ⟨a, ha, h⟩ := isPositiveCharacteristic_iff_exists_eval₂_eq.1 hu
  obtain ⟨b, hb, h'⟩ := isPositiveCharacteristic_iff_exists_eval₂_eq.1 hu'
  refine ⟨b / a, div_pos hb ha, injective_mfderiv_subtypeVal_boundary q ?_⟩
  refine hσ.injective (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [flat_apply, flat_apply, map_smul, SmoothBundleForm.eval₂_swap, h',
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_swap, h, smul_eq_mul]
  field_simp

end SmoothTwoForm

end TauCeti
