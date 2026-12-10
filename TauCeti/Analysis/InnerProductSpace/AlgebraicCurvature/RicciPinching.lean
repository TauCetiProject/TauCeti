/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Cone
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Decomposition
import TauCeti.Analysis.InnerProductSpace.Trace.Positive

/-!
# The Ricci pinching cones

For a real number `s`, the *Ricci pinching cone* `C(s)` on an `n`-dimensional real inner product
space `V` consists of the algebraic curvature tensors whose Ricci contraction is bounded below by
`s / n` times the scalar contraction:

`Ric(u, u) ≥ (s / n) Scal ‖u‖²` for all `u`.

In dimension three this is Hamilton's family `{Ric ≥ (s / 3) Scal Id}`, `0 ≤ s < 1`, which
runs from the cone of nonnegative Ricci curvature at `s = 0` towards the tensors of constant
curvature at `s = 1`, as used in Hamilton's convergence theorem for closed three-manifolds with
positive Ricci curvature. At the endpoint, `C(1)` consists of the tensors
with vanishing trace-free Ricci contraction; in dimension at most three these are all multiples of
the constant-curvature tensor, of either sign, and the round ray is the part with nonnegative
scalar contraction.

Each `C(s)` is a closed convex cone, an intersection of closed half-spaces. For `s < 1` its
members have nonnegative scalar contraction, by taking the trace of the defining inequality, so
the family decreases with `s` on `s < 1`, and for `0 ≤ s < 1` it lies in the nonnegative-Ricci
cone. The nonnegative multiples of the constant-curvature tensor lie in `C(s)` for every `s ≤ 1`,
and the cones are invariant under linear isometric equivalences.

## Main definitions

* `TauCeti.FourTensor.ricciPinchingForm V s`: the form `(1 - s) Ric + s Ric₀`, equal to
  `Ric - (s / n) Scal ⟪·, ·⟫`; it is `ricci` at `s = 0` and `tracelessRicci` at `s = 1`.
* `TauCeti.FourTensor.ricciPinchingCone V s`: the cone `C(s)`, where the pinching form is
  nonnegative on the diagonal (`TauCeti.FourTensor.ricciPinchingCone_def`).

## Main results

* `TauCeti.FourTensor.ricciPinchingCone_zero`: `C(0)` is the nonnegative-Ricci cone.
* `TauCeti.FourTensor.scalar_nonneg_of_mem_ricciPinchingCone`: members of `C(s)`, `s < 1`, have
  nonnegative scalar contraction.
* `TauCeti.FourTensor.ricciPinchingCone_anti`: `C(t) ≤ C(s)` for `s ≤ t < 1`.
* `TauCeti.FourTensor.ricciPinchingCone_le_nonnegRicciCone`: `C(s)` lies in the nonnegative-Ricci
  cone for `0 ≤ s < 1`.
* `TauCeti.FourTensor.smul_constantCurvature_mem_ricciPinchingCone`: the round ray lies in `C(s)`
  for `s ≤ 1`.
* `TauCeti.FourTensor.mem_ricciPinchingCone_one_iff`: `C(1)` consists of the tensors with
  vanishing trace-free Ricci contraction.
* `TauCeti.FourTensor.eq_scalarPart_of_mem_ricciPinchingCone_one`: in dimension at most three,
  `r ∈ C(1)` implies `r = scalarPart r`, a multiple of the constant-curvature tensor.
* `TauCeti.FourTensor.forall_mem_ricciPinchingCone_iff`: in dimension at most three, the tensors
  in every `C(s)`, `0 ≤ s < 1`, are the nonnegative multiples of the constant-curvature tensor.
* `TauCeti.FourTensor.mem_interior_ricciPinchingCone`: for `s < 1` and in dimension at least two,
  the interior of `C(s)` is where the pinching inequality is strict at every nonzero vector.
* `TauCeti.FourTensor.smul_constantCurvature_mem_interior_ricciPinchingCone`: for `s < 1` the
  positive multiples of the constant-curvature tensor are interior points, so `C(s)` has
  nonempty interior.
* `TauCeti.FourTensor.le_ricciPinchingCone_iff`: a cone lies in `C(s)` exactly when its members
  satisfy the pinching inequality.
* `TauCeti.FourTensor.comap_algebraicCurvaturePullback_ricciPinchingCone`: orthogonal invariance.

## References

* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential Geom. 17
  (1982), 255–306, §§9–10.
* P. Topping, *Lectures on the Ricci flow*, LMS Lecture Note Series 325 (2006), §9.7.
-/

public section

open Module
open scoped RealInnerProductSpace

namespace TauCeti.FourTensor

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {s t : ℝ}

variable (V) in
/-- The pinching form `(1 - s) Ric + s Ric₀ = Ric - (s / n) Scal ⟪·, ·⟫`, where `Ric₀` is the
trace-free Ricci contraction and `n` is the dimension of `V`. The pinching cone `C(s)` consists of
the tensors on which it is nonnegative on the diagonal. -/
noncomputable def ricciPinchingForm (s : ℝ) : FourTensor V →ₗ[ℝ] LinearMap.BilinForm ℝ V :=
  (1 - s) • ricci (V := V) + s • tracelessRicci (V := V)

variable (V) in
/-- At `s = 0` the pinching form is the Ricci contraction. -/
@[simp]
theorem ricciPinchingForm_zero : ricciPinchingForm V 0 = ricci := by
  simp [ricciPinchingForm]

variable (V) in
/-- At `s = 1` the pinching form is the trace-free Ricci contraction. -/
@[simp]
theorem ricciPinchingForm_one : ricciPinchingForm V 1 = tracelessRicci := by
  simp [ricciPinchingForm]

/-- The pinching form evaluated on an arbitrary pair of vectors, not only on the diagonal:
`Ric(u, v) - (s / n) Scal ⟪u, v⟫`. -/
theorem ricciPinchingForm_apply (s : ℝ) (r : FourTensor V) (u v : V) :
    ricciPinchingForm V s r u v = ricci r u v - s / finrank ℝ V * scalar r * ⟪u, v⟫ := by
  simp only [ricciPinchingForm, LinearMap.add_apply, LinearMap.smul_apply,
    tracelessRicci_apply_apply, smul_eq_mul]
  ring

/-- The metric trace of the pinching form is `(1 - s) Scal`: the trace-free part has zero
trace. -/
theorem metricTrace_ricciPinchingForm (s : ℝ) (r : FourTensor V) :
    LinearMap.BilinMap.metricTrace (ricciPinchingForm V s r) = (1 - s) * scalar r := by
  simp [ricciPinchingForm, scalar_apply]

variable (V) in
/-- The Ricci pinching cone `C(s)`: the algebraic curvature tensors with
`Ric(u, u) ≥ (s / n) Scal ‖u‖²` for all `u`, where `n` is the dimension of `V`. -/
noncomputable def ricciPinchingCone (s : ℝ) : ProperCone ℝ (algebraicCurvatureSubmodule V) :=
  nonnegDiagonalCone (ricciPinchingForm V s)

variable (V) in
/-- The pinching cone is the cone on which the pinching form is nonnegative on the diagonal;
`le_ricciPinchingCone_iff` characterizes the cones lying in it. -/
theorem ricciPinchingCone_def (s : ℝ) :
    ricciPinchingCone V s = nonnegDiagonalCone (ricciPinchingForm V s) :=
  (rfl)

/-- A cone lies in the pinching cone `C(s)` exactly when each of its members satisfies the
pinching inequality at every vector. -/
theorem le_ricciPinchingCone_iff {C : ProperCone ℝ (algebraicCurvatureSubmodule V)} :
    C ≤ ricciPinchingCone V s ↔
      ∀ r ∈ C, ∀ u, s / finrank ℝ V * scalar r.val * ‖u‖ ^ 2 ≤ ricci r.val u u := by
  simp [ricciPinchingCone_def, le_nonnegDiagonalCone_iff, ricciPinchingForm_apply]

/-- Membership in the pinching cone `C(s)` is the pointwise lower bound
`(s / n) Scal ‖u‖² ≤ Ric(u, u)` on the Ricci quadratic form. This is not a `simp` lemma: at
`s = 1` the `simp` normal form of membership is `mem_ricciPinchingCone_one_iff`. -/
theorem mem_ricciPinchingCone {r : algebraicCurvatureSubmodule V} :
    r ∈ ricciPinchingCone V s ↔
      ∀ u, s / finrank ℝ V * scalar r.val * ‖u‖ ^ 2 ≤ ricci r.val u u := by
  simp [ricciPinchingCone_def, ricciPinchingForm_apply]

variable (V) in
/-- At `s = 0` the pinching cone is the nonnegative-Ricci cone. -/
@[simp]
theorem ricciPinchingCone_zero : ricciPinchingCone V 0 = nonnegRicciCone V := by
  ext r
  simp [mem_ricciPinchingCone]

/-- Taking the metric trace of the pinching inequality: a member of `C(s)` has
`s Scal ≤ Scal`. -/
theorem mul_scalar_le_scalar_of_mem_ricciPinchingCone {r : algebraicCurvatureSubmodule V}
    (hr : r ∈ ricciPinchingCone V s) : s * scalar r.val ≤ scalar r.val := by
  rw [ricciPinchingCone_def, mem_nonnegDiagonalCone] at hr
  have h := LinearMap.BilinMap.metricTrace_nonneg hr
  rw [metricTrace_ricciPinchingForm] at h
  linarith

/-- A member of the pinching cone `C(s)` with `s < 1` has nonnegative scalar contraction. -/
theorem scalar_nonneg_of_mem_ricciPinchingCone (hs : s < 1) {r : algebraicCurvatureSubmodule V}
    (hr : r ∈ ricciPinchingCone V s) : 0 ≤ scalar r.val := by
  rw [ricciPinchingCone_def, mem_nonnegDiagonalCone] at hr
  have h := LinearMap.BilinMap.metricTrace_nonneg hr
  rw [metricTrace_ricciPinchingForm] at h
  exact nonneg_of_mul_nonneg_right h (sub_pos.mpr hs)

/-- The pinching cones decrease with the pinching constant below `1`: `C(t) ≤ C(s)` for
`s ≤ t < 1`. -/
theorem ricciPinchingCone_anti (hst : s ≤ t) (ht : t < 1) :
    ricciPinchingCone V t ≤ ricciPinchingCone V s := fun r hr =>
  mem_ricciPinchingCone.mpr fun u => by
    have hS := scalar_nonneg_of_mem_ricciPinchingCone ht hr
    refine le_trans ?_ (mem_ricciPinchingCone.mp hr u)
    gcongr

/-- For `0 ≤ s < 1` the pinching cone `C(s)` lies in the nonnegative-Ricci cone. -/
theorem ricciPinchingCone_le_nonnegRicciCone (hs : 0 ≤ s) (hs' : s < 1) :
    ricciPinchingCone V s ≤ nonnegRicciCone V :=
  (ricciPinchingCone_anti hs hs').trans_eq (ricciPinchingCone_zero V)

variable (V) in
/-- On the constant-curvature tensor the pinching form is `(1 - s)` times the Ricci contraction:
the trace-free Ricci contraction of that tensor vanishes. -/
theorem ricciPinchingForm_constantCurvature (s : ℝ) :
    ricciPinchingForm V s (constantCurvature V) = (1 - s) • ricci (constantCurvature V) := by
  simp [ricciPinchingForm]

/-- For `s < 1` and in dimension at least two, the pinching form of the constant-curvature tensor
is positive at every nonzero vector. -/
private theorem ricciPinchingForm_constantCurvature_apply_self_pos (hV : 2 ≤ finrank ℝ V)
    (hs : s < 1) {u : V} (hu : u ≠ 0) : 0 < ricciPinchingForm V s (constantCurvature V) u u := by
  have h := (mem_interior_nonnegRicciCone (V := V) (by omega)).mp
    (smul_constantCurvature_mem_interior_nonnegRicciCone one_pos) u hu
  simp only [one_smul] at h
  rw [ricciPinchingForm_constantCurvature, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul]
  exact mul_pos (sub_pos.mpr hs) h

/-- The round ray lies in every pinching cone `C(s)` with `s ≤ 1`: a nonnegative multiple of the
constant-curvature tensor has `Ric = (Scal / n) ⟪·, ·⟫`. -/
theorem smul_constantCurvature_mem_ricciPinchingCone {κ : ℝ} (hκ : 0 ≤ κ) (hs : s ≤ 1) :
    (⟨κ • constantCurvature V, Submodule.smul_mem _ κ (mem_algebraicCurvatureSubmodule.mpr
      isAlgebraicCurvature_constantCurvature)⟩ : algebraicCurvatureSubmodule V) ∈
      ricciPinchingCone V s := by
  rw [ricciPinchingCone_def, mem_nonnegDiagonalCone]
  intro u
  -- The trace-free Ricci contraction of the round tensor vanishes, so its pinching form is
  -- `(1 - s)` times its Ricci contraction, which is nonnegative.
  have hric : 0 ≤ ricci (constantCurvature V) u u := mem_nonnegRicciCone.mp
    (nonnegSectionalCurvatureCone_le_nonnegRicciCone
      (nonnegCurvatureOperatorCone_le_nonnegSectionalCurvatureCone
        constantCurvature_mem_nonnegCurvatureOperatorCone)) u
  simp only [map_smul, ricciPinchingForm_constantCurvature, LinearMap.smul_apply, smul_eq_mul]
  positivity

/-- **The endpoint of the pinching family.** A tensor lies in `C(1)` exactly when its trace-free
Ricci contraction vanishes, that is, when `Ric = (Scal / n) ⟪·, ·⟫`: the trace-free Ricci
contraction is then a symmetric form that is nonnegative on the diagonal with zero trace. -/
@[simp]
theorem mem_ricciPinchingCone_one_iff {r : algebraicCurvatureSubmodule V} :
    r ∈ ricciPinchingCone V 1 ↔ tracelessRicci r.val = 0 := by
  rw [ricciPinchingCone_def, mem_nonnegDiagonalCone, ricciPinchingForm_one]
  refine ⟨fun h => LinearMap.BilinMap.eq_zero_of_isSymm_of_metricTrace_eq_zero
    (mem_algebraicCurvatureSubmodule.mp r.property).isSymm_tracelessRicci h
    (metricTrace_tracelessRicci _), fun h u => ?_⟩
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **The constant-curvature endpoint.** In dimension at most three, a tensor `r` of `C(1)`
satisfies `r = scalarPart r`, so it is a multiple of the constant-curvature tensor, of either
sign: an algebraic curvature tensor is there the sum of its trace-free Ricci part and its scalar
part, and the first vanishes on `C(1)`. -/
theorem eq_scalarPart_of_mem_ricciPinchingCone_one (hV : finrank ℝ V ≤ 3)
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ ricciPinchingCone V 1) :
    r.val = scalarPart r.val := by
  simpa [tracelessRicciPart_apply, mem_ricciPinchingCone_one_iff.mp hr] using
    (mem_algebraicCurvatureSubmodule.mp
      r.property).eq_tracelessRicciPart_add_scalarPart_of_finrank_le_three hV

/-- A tensor lying in every pinching cone `C(s)` with `0 ≤ s < 1` lies in `C(1)`: let `s`
increase to `1` in the defining inequality. -/
theorem mem_ricciPinchingCone_one_of_forall_mem {r : algebraicCurvatureSubmodule V}
    (h : ∀ s, 0 ≤ s → s < 1 → r ∈ ricciPinchingCone V s) : r ∈ ricciPinchingCone V 1 := by
  refine mem_ricciPinchingCone.mpr fun u => ?_
  -- The parameters `s` at which the inequality holds at `u` form a closed set containing
  -- `[0, 1)`, hence its closure `[0, 1]`.
  have hcl : IsClosed {s : ℝ | s / finrank ℝ V * scalar r.val * ‖u‖ ^ 2 ≤ ricci r.val u u} :=
    isClosed_le (by fun_prop) continuous_const
  have hsub := hcl.closure_subset_iff.mpr
    fun s (hs : s ∈ Set.Ico (0 : ℝ) 1) => mem_ricciPinchingCone.mp (h s hs.1 hs.2) u
  rw [closure_Ico zero_ne_one] at hsub
  exact hsub (Set.right_mem_Icc.mpr zero_le_one)

/-- **The round-ray limit.** In dimension at most three, the tensors lying in every pinching cone
`C(s)` with `0 ≤ s < 1` are exactly the nonnegative multiples of the constant-curvature tensor:
such a tensor lies in `C(1)`, so it is a multiple of the constant-curvature tensor, and its scalar
contraction is nonnegative. -/
theorem forall_mem_ricciPinchingCone_iff (hV : finrank ℝ V ≤ 3)
    {r : algebraicCurvatureSubmodule V} :
    (∀ s, 0 ≤ s → s < 1 → r ∈ ricciPinchingCone V s) ↔
      ∃ κ : ℝ, 0 ≤ κ ∧ r.val = κ • constantCurvature V := by
  refine ⟨fun h => ?_, ?_⟩
  · refine ⟨scalar r.val / (finrank ℝ V * ((finrank ℝ V : ℝ) - 1)), ?_, ?_⟩
    · refine div_nonneg (scalar_nonneg_of_mem_ricciPinchingCone zero_lt_one
        (h 0 le_rfl one_pos)) ?_
      rcases Nat.eq_zero_or_pos (finrank ℝ V) with hn | hn
      · simp [hn]
      · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hn))
    · rw [← scalarPart_apply]
      exact eq_scalarPart_of_mem_ricciPinchingCone_one hV
        (mem_ricciPinchingCone_one_of_forall_mem h)
  · rintro ⟨κ, hκ, hr⟩ s - hs
    have hr' : (⟨κ • constantCurvature V, Submodule.smul_mem _ κ
        (mem_algebraicCurvatureSubmodule.mpr isAlgebraicCurvature_constantCurvature)⟩ :
        algebraicCurvatureSubmodule V) = r := Subtype.ext hr.symm
    rw [← hr']
    exact smul_constantCurvature_mem_ricciPinchingCone hκ hs.le

/-- For `s < 1` and in dimension at least two, a tensor lies in the interior of the pinching cone
`C(s)` exactly when the pinching inequality is strict at every nonzero vector. In dimension at
most one the only algebraic curvature tensor is zero, and for `s = 1` the pinching form vanishes
on the round tensor. -/
theorem mem_interior_ricciPinchingCone (hV : 2 ≤ finrank ℝ V) (hs : s < 1)
    {r : algebraicCurvatureSubmodule V} :
    r ∈ interior (ricciPinchingCone V s : Set (algebraicCurvatureSubmodule V)) ↔
      ∀ u, u ≠ 0 → s / finrank ℝ V * scalar r.val * ‖u‖ ^ 2 < ricci r.val u u := by
  rw [ricciPinchingCone_def, mem_interior_nonnegDiagonalCone]
  · simp [ricciPinchingForm_apply]
  · exact fun u hu => ⟨⟨constantCurvature V, mem_algebraicCurvatureSubmodule.mpr
      isAlgebraicCurvature_constantCurvature⟩,
      (ricciPinchingForm_constantCurvature_apply_self_pos hV hs hu).ne'⟩

/-- For `s < 1`, every positive multiple of the constant-curvature tensor lies in the interior of
the pinching cone `C(s)`, in every dimension. In particular `C(s)` has nonempty interior. -/
theorem smul_constantCurvature_mem_interior_ricciPinchingCone (hs : s < 1) {κ : ℝ} (hκ : 0 < κ) :
    (⟨κ • constantCurvature V, Submodule.smul_mem _ κ (mem_algebraicCurvatureSubmodule.mpr
      isAlgebraicCurvature_constantCurvature)⟩ : algebraicCurvatureSubmodule V) ∈
      interior (ricciPinchingCone V s : Set (algebraicCurvatureSubmodule V)) := by
  rcases Nat.lt_or_ge (finrank ℝ V) 2 with hV | hV
  · -- In dimension at most one the only algebraic curvature tensor is zero.
    have : Subsingleton (algebraicCurvatureSubmodule V) :=
      subsingleton_of_forall_eq 0 fun r => Subtype.ext
        ((mem_algebraicCurvatureSubmodule.mp r.property).eq_zero_of_finrank_le_one (by omega))
    rw [Subsingleton.eq_univ_of_nonempty
      ⟨_, smul_constantCurvature_mem_ricciPinchingCone (V := V) hκ.le hs.le⟩, interior_univ]
    exact Set.mem_univ _
  rw [ricciPinchingCone_def, mem_interior_nonnegDiagonalCone fun u hu =>
    ⟨⟨constantCurvature V, mem_algebraicCurvatureSubmodule.mpr
      isAlgebraicCurvature_constantCurvature⟩,
      (ricciPinchingForm_constantCurvature_apply_self_pos hV hs hu).ne'⟩]
  intro u hu
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos hκ (ricciPinchingForm_constantCurvature_apply_self_pos hV hs hu)

/-- The pinching cones are invariant under linear isometric equivalences. -/
theorem comap_algebraicCurvaturePullback_ricciPinchingCone (e : W ≃ₗᵢ[ℝ] V) :
    (ricciPinchingCone W s).comap
        (algebraicCurvaturePullback e.toLinearIsometry.toContinuousLinearMap) =
      ricciPinchingCone V s := by
  ext r
  simp only [ProperCone.mem_comap, mem_ricciPinchingCone, coe_algebraicCurvaturePullback,
    ricci_compContinuousLinearMap_linearIsometryEquiv,
    scalar_compContinuousLinearMap_linearIsometryEquiv, e.toLinearEquiv.finrank_eq]
  simp only [← e.norm_map]
  exact (e.surjective.forall
    (p := fun u => s / finrank ℝ V * scalar r.val * ‖u‖ ^ 2 ≤ ricci r.val u u)).symm

end TauCeti.FourTensor
