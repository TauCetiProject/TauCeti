/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.FlowExistence
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Dynamics.Flow.Stable
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Stable
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Dynamics.Flow.Variational

/-!
# Perturbations of a function by functions vanishing near its critical points

Let `f` be a `C²` function with globally Lipschitz gradient on a finite-dimensional real inner
product space `E`, and `h : ι → E → ℝ` a finite family of `C²` functions with compact support, each
vanishing on a neighbourhood of the critical set of `f`. The perturbed function is
`perturb f h s = f + ∑ᵢ sᵢ hᵢ` for a parameter `s : EuclideanSpace ℝ ι`.

To study the dependence on `s` of the negative-gradient flow of `perturb f h s`, the parameter is
made a state variable: the flow of a cut-off augmented field on `E × EuclideanSpace ℝ ι` is `C¹`
jointly in time, space and parameter, and agrees with the negative-gradient flow of `perturb f h s`
for parameters in the closed unit ball.

## Main declarations

* `TauCeti.IsAdmissiblePerturbation f h`: `h` is `C²`, compactly supported, and its support avoids
  the critical points of `f`; `ContDiffBump.isAdmissiblePerturbation_mul`: a bump times a
  `C²` function is admissible when the bump's support avoids the critical points.
* `TauCeti.perturb f h s`: the perturbed function, with `TauCeti.fderiv_perturb`,
  `TauCeti.gradient_perturb`, `TauCeti.hessianOperator_perturb` and `TauCeti.contDiff_perturb`;
  `TauCeti.perturb_perturb`: perturbing by the same family adds the parameters, and
  `TauCeti.perturb_perturb_sumElim`: perturbing by a second family is perturbing once by the two
  families together; `TauCeti.perturb_perturb_comm`: perturbations by two families commute.
* `TauCeti.perturb_apply_of_forall_notMem_tsupport`: a perturbation agrees with `f` outside the
  supports of the family, in particular at the critical points of `f` for an admissible family
  (`TauCeti.perturb_apply_of_fderiv_eq_zero`) and where `c ≤ f` for a family supported where `f < c`
  (`TauCeti.perturb_apply_of_tsupport_subset_preimage_Iio`,
  `TauCeti.preimage_subset_preimage_perturb`).
* `TauCeti.perturb_eventuallyEq_of_fderiv_eq_zero`: near each critical point of `f` the
  perturbation agrees with `f`.
* `TauCeti.exists_pos_forall_fderiv_perturb_eq_zero_iff`: for small parameters the critical
  points of `perturb f h s` are those of `f`; consequently
  `TauCeti.exists_pos_forall_isAdmissiblePerturbation_perturb`: an admissible family for `f` stays
  admissible for `perturb f h s` for small `s`.
* `TauCeti.exists_pos_forall_isNondegenerateCriticalPoint_perturb_iff`: small perturbations keep
  the nondegenerate critical points; `TauCeti.exists_forall_abs_perturb_sub_le` bounds
  `perturb f h s - f` by a multiple of `‖s‖` (so it is uniformly small for small `s`,
  `TauCeti.exists_pos_forall_abs_perturb_sub_le`), and `TauCeti.isCompact_sublevel_perturb`: for a
  lower semicontinuous `f`, a compact sublevel of `f` stays compact under perturbation.
* `TauCeti.perturbedFlow f h hf hh hc`: the flow of the field
  `(x, s) ↦ (-∇ f x - ∑ᵢ a(s)ᵢ ∇ hᵢ x, 0)` on `E × EuclideanSpace ℝ ι`, where `a` is the cutoff of
  the parameter. `TauCeti.contDiff_perturbedFlow` says it is `C¹` jointly in time, space and
  parameter (`TauCeti.contDiff_perturbedFlow_of_contDiff`: `C^{n+1}` for `C^{n+2}` data), and
  `TauCeti.perturbedFlow_apply_of_norm_le` that, for `‖s‖ ≤ 1`, it is the
  negative-gradient flow of `perturb f h s`, with the parameter carried along
  (`TauCeti.snd_perturbedFlow_apply`); `TauCeti.perturbedFlow_congr`: it does not depend on the
  Lipschitz witness for `∇ f`. `TauCeti.exists_lipschitzWith_gradient_perturb` supplies
  the Lipschitz hypothesis needed to speak of that flow.
* `TauCeti.hasDerivAt_fst_fderiv_perturbedFlow_apply`: at the parameter `0`, the derivative of the
  perturbed flow along a tangent vector `(v, e)` solves the inhomogeneous variational equation
  `u' = -D(∇f)(φₜ x) u - ∑ᵢ eᵢ ∇hᵢ(φₜ x)` along the negative-gradient orbit of `x`, with
  `TauCeti.perturbedFlow_apply_zero` and `TauCeti.snd_fderiv_perturbedFlow_apply`.
* `TauCeti.fst_fderiv_perturbedFlow_apply_eq_neg_integral`: Duhamel's formula for the derivative
  of the perturbed flow in a parameter direction at the parameter `0`, and
  `TauCeti.fst_fderiv_perturbedFlow_apply_eq_neg_integral_of_norm_lt` at any parameter of norm
  less than `1`, with the flow of the perturbation in place of the flow of `f`.
  `TauCeti.fst_fderiv_perturbedFlow_add_apply`: once the orbit has left the supports of the
  members that a direction moves, the derivative in that direction is carried along by the flow;
  so is spanning with the flow direction
  (`TauCeti.range_fderiv_perturbedFlow_add_comp_sup_span_eq_top`).
* `TauCeti.mem_unstableSet_perturb_iff_of_forall_negativeGradientFlow_perturb_notMem` and
  `TauCeti.mem_stableSet_perturb_iff_of_forall_negativeGradientFlow_perturb_notMem`: membership in
  unstable (resp. stable) sets is that for `f` when the backward (resp. forward) orbit of the
  perturbed flow avoids the closed supports (`tsupport`). `TauCeti.unstableSet_perturb_eq`: for a
  family with closed supports where `f > c` and a rest point with `f p ≤ c`, every perturbation
  keeps the whole unstable set of `p`; dually `TauCeti.stableSet_perturb_eq` for closed supports
  where `f < c` and `c ≤ f q`.
  `TauCeti.exists_pos_forall_negativeGradientFlow_perturb_mem`: if the flow of `f` carries a
  compact set of pairs of a time and a point into an open set, so do small perturbations; in
  particular (`TauCeti.exists_pos_forall_mapsTo_negativeGradientFlow_perturb`) for a compact set
  of points at one time `T` (for instance into a strict sublevel `{y | f y < c}` of `f`).
* `TauCeti.exists_pos_forall_value_negativeGradientFlow_perturb_lt`: if the flow of `f` carries a
  compact set below the level `c₁` at the time `T`, the flows of small perturbations keep it below
  `c₁` at every later time.
* `TauCeti.range_fst_fderiv_perturbedFlow_inr_le`: at the parameter `0`, a family whose members
  all belong to a second family moves the perturbed flow in no more directions than the second;
  `TauCeti.fst_fderiv_perturbedFlow_inr_eq` gives the corresponding direction of the second family.
* `TauCeti.negativeGradientFlow_perturb_apply_eq`, `TauCeti.mem_stableSet_perturb_iff`,
  `TauCeti.mem_unstableSet_perturb_iff`: away from the supports of the family, the perturbed flow,
  and membership in stable and unstable sets, are those of `f`.
* `TauCeti.stableSet_perturb_inter_preimage_Iic`, `TauCeti.unstableSet_perturb_inter_preimage_Ici`:
  for a family supported where `f > c` (resp. `f < c`), the stable sets where `f ≤ c` (resp. the
  unstable sets where `c ≤ f`) are those of `f`; so are their tangent cones at points where
  `f < c` (resp. `c < f`) (`TauCeti.tangentConeAt_stableSet_perturb`,
  `TauCeti.tangentConeAt_unstableSet_perturb`).
* `TauCeti.stableSet_perturb_inter_preimage_Iio_of_abs_sub_le`,
  `TauCeti.unstableSet_perturb_inter_preimage_Ioi_of_abs_sub_le`: for a family whose supports avoid
  a band `a < f < b` and a perturbation within `η` of `f`, the stable set of a point `q` with
  `a + η < f q < b` is that of `f` where `f < b - 2 η`, and the unstable set of a point `p` with
  `a < f p < b - η` is that of `f` where `a + 2 η < f`.
* `TauCeti.mem_unstableSet_inter_stableSet_of_perturb`,
  `TauCeti.span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb`: for a family
  supported where `f > c₁` and a source `p` with `f p < c₁`, the connecting trajectories from `p`
  for the perturbation are connecting trajectories for `f`, with the same span of tangent cones.
* `TauCeti.fderiv_negativeGradientFlow_perturb`: for a parameter of norm at most `1`, the
  derivative of the flow of `perturb f h s` is the derivative in the initial condition of the
  perturbed flow.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014
  (transversality of the unstable and stable manifolds of a Morse function by perturbation).
* S. Smale, *On gradient dynamical systems*, Ann. of Math. **74** (1961), 199--206.
-/

public section

open Set Topology Filter
open scoped Gradient NNReal ContDiff

namespace TauCeti

variable {E : Type*} {ι : Type*}

section Perturb

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {f : E → ℝ}

/-- A function `h` is an **admissible perturbation** of `f` when it is twice continuously
differentiable, has compact support, and its support does not meet the critical points of `f`. -/
structure IsAdmissiblePerturbation (f h : E → ℝ) : Prop where
  /-- `h` is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 h
  /-- `h` has compact support. -/
  hasCompactSupport : HasCompactSupport h
  /-- The support of `h` avoids the critical points of `f`. -/
  disjoint : Disjoint (tsupport h) {x | fderiv ℝ f x = 0}

/-- The perturbation `f + ∑ᵢ sᵢ hᵢ` of `f` by the family `h` with coefficients `s`. -/
def perturb (f : E → ℝ) (h : ι → E → ℝ) (s : EuclideanSpace ℝ ι) : E → ℝ :=
  fun x ↦ f x + ∑ i, s i * h i x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem perturb_apply (f : E → ℝ) (h : ι → E → ℝ) (s : EuclideanSpace ℝ ι) (x : E) :
    perturb f h s x = f x + ∑ i, s i * h i x :=
  (rfl)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem perturb_zero (f : E → ℝ) (h : ι → E → ℝ) : perturb f h 0 = f := by
  ext x
  simp [perturb_apply]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Perturbing a perturbation by the same family adds the parameters: `f_{s₀}` perturbed by `s` is
`f_{s₀ + s}`. -/
@[simp]
theorem perturb_perturb (f : E → ℝ) (h : ι → E → ℝ) (s₀ s : EuclideanSpace ℝ ι) :
    perturb (perturb f h s₀) h s = perturb f h (s₀ + s) := by
  ext x
  simp only [perturb_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Perturbing a perturbation by a second family is perturbing once by the two families together:
`f_s` perturbed by `h'` with parameter `s'` is `f` perturbed by `Sum.elim h h'` with the
concatenated parameter. -/
theorem perturb_perturb_sumElim {κ : Type*} [Fintype κ] (f : E → ℝ) (h : ι → E → ℝ)
    (h' : κ → E → ℝ) (s : EuclideanSpace ℝ ι) (s' : EuclideanSpace ℝ κ) :
    perturb (perturb f h s) h' s' =
      perturb f (Sum.elim h h')
        ((PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 fun _ ↦ ℝ).symm (WithLp.toLp 2 (s, s'))) := by
  ext x
  simp [perturb_apply, Fintype.sum_sum_type, add_assoc]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Perturbations by two families commute. -/
theorem perturb_perturb_comm {κ : Type*} [Fintype κ] (f : E → ℝ) (h : ι → E → ℝ)
    (k : κ → E → ℝ) (s : EuclideanSpace ℝ ι) (s' : EuclideanSpace ℝ κ) :
    perturb (perturb f h s) k s' = perturb (perturb f k s') h s := by
  ext x
  simp only [perturb_apply]
  ring

end Perturb

section Topological

variable [TopologicalSpace E] [Fintype ι] {f : E → ℝ} {h : ι → E → ℝ}

/-- **A uniform bound on a perturbation.** For a family of continuous compactly supported
functions, `perturb f h s` differs from `f` by at most a constant multiple of `‖s‖`. -/
theorem exists_forall_abs_perturb_sub_le (hcont : ∀ i, Continuous (h i))
    (hc : ∀ i, HasCompactSupport (h i)) :
    ∃ M, 0 ≤ M ∧ ∀ (s : EuclideanSpace ℝ ι) x, |perturb f h s x - f x| ≤ M * ‖s‖ := by
  choose B hB using fun i ↦ (hc i).exists_bound_of_continuous (hcont i)
  refine ⟨∑ i, max (B i) 0, Finset.sum_nonneg fun i _ ↦ le_max_right _ _, fun s x ↦ ?_⟩
  rw [perturb_apply, add_sub_cancel_left, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul (((Real.norm_eq_abs _).symm.trans_le (hB i x)).trans (le_max_left _ _))
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le s i)) (abs_nonneg _)
    (le_max_right _ _)

/-- **Small parameters give uniformly small perturbations.** For a family of continuous compactly
supported functions and `η > 0`, all sufficiently small parameters `s` give `|f_s - f| ≤ η`
everywhere. -/
theorem exists_pos_forall_abs_perturb_sub_le (hcont : ∀ i, Continuous (h i))
    (hc : ∀ i, HasCompactSupport (h i)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ x, |perturb f h s x - f x| ≤ η := by
  obtain ⟨M, hM0, hM⟩ := exists_forall_abs_perturb_sub_le (f := f) hcont hc
  refine ⟨η / (M + 1), by positivity, fun s hs x ↦ (hM s x).trans ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hs
  nlinarith [norm_nonneg s]

/-- **Compact sublevels persist under perturbation.** If `f` is lower semicontinuous and its
sublevel at `c` is compact, then so is the sublevel at `c` of its perturbation by continuous
compactly supported functions: it lies in the union of the sublevel of `f` at `c` and the closed
supports. -/
theorem isCompact_sublevel_perturb (hfc : LowerSemicontinuous f) (hcont : ∀ i, Continuous (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (s : EuclideanSpace ℝ ι) {c : ℝ}
    (hcompact : IsCompact {x | f x ≤ c}) : IsCompact {x | perturb f h s x ≤ c} := by
  have hpc : LowerSemicontinuous (perturb f h s) := by
    rw [funext (perturb_apply f h s)]
    exact hfc.add (by fun_prop : Continuous fun x ↦ ∑ i, s i * h i x).lowerSemicontinuous
  refine hcompact.setOf_le_of_eqOn_compl (isCompact_iUnion fun i ↦ hc i) (fun x hx ↦ ?_)
    (hpc.isClosed_preimage c)
  rw [mem_compl_iff, mem_iUnion, not_exists] at hx
  simp [perturb_apply, fun i ↦ image_eq_zero_of_notMem_tsupport (hx i)]

end Topological

section Differential

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {f : E → ℝ} {h : ι → E → ℝ}

/-- The differential of a perturbation is the perturbed differential. -/
@[simp]
theorem fderiv_perturb {x : E} (hf : DifferentiableAt ℝ f x)
    (hh : ∀ i, DifferentiableAt ℝ (h i) x) (s : EuclideanSpace ℝ ι) :
    fderiv ℝ (perturb f h s) x = fderiv ℝ f x + ∑ i, s i • fderiv ℝ (h i) x := by
  have hs : HasFDerivAt (fun y ↦ ∑ i, s i • h i y) (∑ i, s i • fderiv ℝ (h i) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hh i).hasFDerivAt.const_smul (s i)
  have e : perturb f h s = fun y ↦ f y + ∑ i, s i • h i y :=
    funext fun y ↦ by simp [perturb_apply, smul_eq_mul]
  rw [e]
  exact (hf.hasFDerivAt.add hs).fderiv

/-- The perturbation of a `Cⁿ` function by `Cⁿ` functions is `Cⁿ`. -/
theorem contDiff_perturb {n : WithTop ℕ∞} (hfs : ContDiff ℝ n f) (hh : ∀ i, ContDiff ℝ n (h i))
    (s : EuclideanSpace ℝ ι) :
    ContDiff ℝ n (perturb f h s) :=
  hfs.add (ContDiff.sum fun i _ ↦ contDiff_const.mul (hh i))

omit [NormedSpace ℝ E] in
/-- A perturbation agrees with `f` near each point outside the supports of the family. -/
theorem perturb_eventuallyEq_of_forall_notMem_tsupport {x : E} (s : EuclideanSpace ℝ ι)
    (hx : ∀ i, x ∉ tsupport (h i)) : perturb f h s =ᶠ[𝓝 x] f := by
  have hi : ∀ i, ∀ᶠ y in 𝓝 x, h i y = 0 := fun i ↦ notMem_tsupport_iff_eventuallyEq.1 (hx i)
  filter_upwards [eventually_all.2 hi] with y hy
  simp [perturb_apply, hy]

omit [NormedSpace ℝ E] in
/-- A perturbation agrees with `f` at each point outside the supports of the family. -/
theorem perturb_apply_of_forall_notMem_tsupport {x : E} (s : EuclideanSpace ℝ ι)
    (hx : ∀ i, x ∉ tsupport (h i)) : perturb f h s x = f x :=
  (perturb_eventuallyEq_of_forall_notMem_tsupport s hx).eq_of_nhds

omit [NormedSpace ℝ E] in
/-- A perturbation by a family supported where `f < c` agrees with `f` where `c ≤ f`. -/
theorem perturb_apply_of_tsupport_subset_preimage_Iio {c : ℝ}
    (hh : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) (s : EuclideanSpace ℝ ι) {x : E} (hx : c ≤ f x) :
    perturb f h s x = f x :=
  perturb_apply_of_forall_notMem_tsupport s fun i hmem ↦ not_lt.2 hx (hh i hmem)

omit [NormedSpace ℝ E] in
/-- For a family supported where `f < c`, the preimage under `f` of a set of values at least `c`
is contained in its preimage under each perturbation. -/
theorem preimage_subset_preimage_perturb {c : ℝ} (hh : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c)
    (s : EuclideanSpace ℝ ι) {A : Set ℝ} (hA : A ⊆ Ici c) :
    f ⁻¹' A ⊆ perturb f h s ⁻¹' A := fun x hx ↦ by
  rw [mem_preimage, perturb_apply_of_tsupport_subset_preimage_Iio hh s (hA hx)]
  exact hx

/-- **Near a critical point of `f`, a perturbation agrees with `f`.** The functions of an admissible
family vanish on a neighbourhood of each critical point. -/
theorem perturb_eventuallyEq_of_fderiv_eq_zero (hh : ∀ i, IsAdmissiblePerturbation f (h i))
    (s : EuclideanSpace ℝ ι) {x : E} (hx : fderiv ℝ f x = 0) : perturb f h s =ᶠ[𝓝 x] f :=
  perturb_eventuallyEq_of_forall_notMem_tsupport s fun i hmem ↦
    Set.disjoint_left.1 (hh i).disjoint hmem hx

/-- A perturbation of any function `F` by a family admissible for `f` agrees with `F` at the
critical points of `f`. -/
theorem perturb_apply_of_fderiv_eq_zero {F : E → ℝ} (hh : ∀ i, IsAdmissiblePerturbation f (h i))
    (s : EuclideanSpace ℝ ι) {x : E} (hx : fderiv ℝ f x = 0) : perturb F h s x = F x :=
  perturb_apply_of_forall_notMem_tsupport s fun i hmem ↦
    Set.disjoint_left.1 (hh i).disjoint hmem hx

/-- **Small perturbations keep the critical points.** For a family of compactly supported `C¹`
functions whose supports avoid the critical points of `f` (for instance an admissible family), for
all sufficiently small parameters the critical points of `perturb f h s` are those of `f`. -/
theorem exists_pos_forall_fderiv_perturb_eq_zero_iff (hfs : ContDiff ℝ 1 f)
    (hh : ∀ i, ContDiff ℝ 1 (h i)) (hc : ∀ i, HasCompactSupport (h i))
    (hdisj : ∀ i, Disjoint (tsupport (h i)) {x | fderiv ℝ f x = 0}) :
    ∃ δ > 0, ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ x,
      (fderiv ℝ (perturb f h s) x = 0 ↔ fderiv ℝ f x = 0) := by
  have hfd : Differentiable ℝ f := hfs.differentiable (by norm_num)
  have hhd : ∀ i, Differentiable ℝ (h i) := fun i ↦ (hh i).differentiable (by norm_num)
  -- A bound on the differentials of the perturbing functions.
  have hB : ∀ i, ∃ C : ℝ, ∀ x, ‖fderiv ℝ (h i) x‖ ≤ C := fun i ↦
    ((hc i).fderiv ℝ).exists_bound_of_continuous ((hh i).continuous_fderiv (by norm_num))
  choose B hB using hB
  obtain ⟨C, hC⟩ := Finite.exists_le B
  -- A lower bound for the differential of `f` on the supports.
  set A : Set E := ⋃ i, tsupport (h i)
  have hA : IsCompact A := isCompact_iUnion hc
  have hAcrit : ∀ x ∈ A, fderiv ℝ f x ≠ 0 := fun x hx hx0 ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact Set.disjoint_left.1 (hdisj i) hi hx0
  obtain ⟨m, hm, hmA⟩ : ∃ m > 0, ∀ x ∈ A, m ≤ ‖fderiv ℝ f x‖ := by
    rcases A.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, by simp [h0]⟩
    · have hc : Continuous fun x ↦ ‖fderiv ℝ f x‖ :=
        (hfs.continuous_fderiv (by norm_num)).norm
      obtain ⟨x₀, hx₀, hmin⟩ := hA.exists_isMinOn hne hc.continuousOn
      exact ⟨‖fderiv ℝ f x₀‖, norm_pos_iff.2 (hAcrit x₀ hx₀), fun x hx ↦ hmin hx⟩
  refine ⟨m / (Fintype.card ι * max C 0 + 1), by positivity, fun s hs x ↦ ?_⟩
  by_cases hx : x ∈ A
  · -- On the supports both differentials are nonzero.
    have hne : fderiv ℝ f x ≠ 0 := hAcrit x hx
    refine iff_of_false ?_ hne
    rw [fderiv_perturb (hfd x) fun i ↦ hhd i x]
    intro h0
    have h1 : ‖∑ i, s i • fderiv ℝ (h i) x‖ ≤ ‖s‖ * (Fintype.card ι * max C 0) := by
      refine (PiLp.norm_sum_smul_le s _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg s))
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _
        fun i _ ↦ (hB i x).trans ((hC i).trans (le_max_left _ _))
    have h2 : ‖fderiv ℝ f x‖ ≤ ‖∑ i, s i • fderiv ℝ (h i) x‖ := by
      have : fderiv ℝ f x = -∑ i, s i • fderiv ℝ (h i) x := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    have hcard : (0 : ℝ) < Fintype.card ι * max C 0 + 1 := by positivity
    have h3 : ‖s‖ * (Fintype.card ι * max C 0 + 1) < m := by
      rwa [lt_div_iff₀ hcard] at hs
    nlinarith [hmA x hx, norm_nonneg s]
  · -- Off the supports the perturbation agrees with `f` near `x`.
    have hev : perturb f h s =ᶠ[𝓝 x] f :=
      perturb_eventuallyEq_of_forall_notMem_tsupport s fun i hmem ↦ hx (mem_iUnion.2 ⟨i, hmem⟩)
    rw [hev.fderiv_eq]

/-- **Admissibility persists under small perturbations.** A family admissible for `f` stays
admissible for `perturb f h s` for all sufficiently small `s`, since the critical points do not
change. -/
theorem exists_pos_forall_isAdmissiblePerturbation_perturb (hfs : ContDiff ℝ 1 f)
    (hadm : ∀ i, IsAdmissiblePerturbation f (h i)) :
    ∃ δ > 0, ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ →
      ∀ i, IsAdmissiblePerturbation (perturb f h s) (h i) := by
  obtain ⟨δ, hδ, hcrit⟩ := exists_pos_forall_fderiv_perturb_eq_zero_iff hfs
    (fun i ↦ (hadm i).contDiff.of_le (by norm_num)) (fun i ↦ (hadm i).hasCompactSupport)
    fun i ↦ (hadm i).disjoint
  refine ⟨δ, hδ, fun s hs i ↦ ⟨(hadm i).contDiff, (hadm i).hasCompactSupport, ?_⟩⟩
  rw [show {x | fderiv ℝ (perturb f h s) x = 0} = {x | fderiv ℝ f x = 0} from
    Set.ext fun x ↦ hcrit s hs x]
  exact (hadm i).disjoint

/-- **Small perturbations keep the nondegenerate critical points.** For a family of compactly
supported `C¹` functions whose closed supports (`tsupport`) avoid the critical points of `f`, for
all sufficiently
small parameters the nondegenerate critical points of `perturb f h s` are those of `f`. -/
theorem exists_pos_forall_isNondegenerateCriticalPoint_perturb_iff (hfs : ContDiff ℝ 1 f)
    (hh : ∀ i, ContDiff ℝ 1 (h i)) (hc : ∀ i, HasCompactSupport (h i))
    (hdisj : ∀ i, Disjoint (tsupport (h i)) {x | fderiv ℝ f x = 0}) :
    ∃ δ > 0, ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ x,
      (IsNondegenerateCriticalPoint (perturb f h s) x ↔ IsNondegenerateCriticalPoint f x) := by
  obtain ⟨δ, hδ, hcrit⟩ := exists_pos_forall_fderiv_perturb_eq_zero_iff hfs hh hc hdisj
  refine ⟨δ, hδ, fun s hs x ↦ ?_⟩
  by_cases hx : fderiv ℝ f x = 0
  · have hev : perturb f h s =ᶠ[𝓝 x] f :=
      perturb_eventuallyEq_of_forall_notMem_tsupport s fun i hmem ↦
        Set.disjoint_left.1 (hdisj i) hmem hx
    exact hev.isNondegenerateCriticalPoint_iff
  · exact iff_of_false (fun hp ↦ hx ((hcrit s hs x).1 hp.fderiv_eq_zero))
      fun hp ↦ hx hp.fderiv_eq_zero

end Differential

section Witness

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E]
  {f : E → ℝ}

/-- **Bumps away from the critical points give admissible perturbations.** If the closed support of
a smooth bump `θ` contains no critical point of `f`, then `θ g` is an admissible perturbation of
`f` for every `C²` function `g`; for instance `x ↦ θ x * ⟪v, x - z⟫`. -/
theorem _root_.ContDiffBump.isAdmissiblePerturbation_mul {z : E} (θ : ContDiffBump z)
    (hθ : ∀ x ∈ Metric.closedBall z θ.rOut, fderiv ℝ f x ≠ 0) {g : E → ℝ} (hg : ContDiff ℝ 2 g) :
    IsAdmissiblePerturbation f fun x ↦ θ x * g x where
  contDiff := θ.contDiff.mul hg
  hasCompactSupport := θ.hasCompactSupport.mul_right
  disjoint := Set.disjoint_left.2 fun x hx hx0 ↦ by
    have hxθ : x ∈ tsupport (θ : E → ℝ) := tsupport_mul_subset_left hx
    rw [θ.tsupport_eq] at hxθ
    exact hθ x hxθ hx0

end Witness

section Gradient

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  {f : E → ℝ} {h : ι → E → ℝ}

/-- The gradient of a perturbation is the perturbed gradient. -/
@[simp]
theorem gradient_perturb {x : E} (hf : DifferentiableAt ℝ f x)
    (hh : ∀ i, DifferentiableAt ℝ (h i) x) (s : EuclideanSpace ℝ ι) :
    ∇ (perturb f h s) x = ∇ f x + ∑ i, s i • ∇ (h i) x := by
  simp only [gradient, fderiv_perturb hf hh, map_add, map_sum, map_smul]

/-- The Hessian of a perturbation of `C²` functions is the perturbed Hessian. -/
theorem hessianOperator_perturb {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hh : ∀ i, ContDiffAt ℝ 2 (h i) x) (s : EuclideanSpace ℝ ι) :
    hessianOperator (perturb f h s) x =
      hessianOperator f x + ∑ i, s i • hessianOperator (h i) x := by
  -- Near `x` the gradient of the perturbation is the perturbed gradient.
  have he : ∇ (perturb f h s) =ᶠ[𝓝 x] fun y ↦ ∇ f y + ∑ i, s i • ∇ (h i) y := by
    filter_upwards [hf.eventually (by simp), eventually_all.2 fun i ↦ (hh i).eventually (by simp)]
      with y hfy hhy
    exact gradient_perturb (hfy.differentiableAt (by simp))
      (fun i ↦ (hhy i).differentiableAt (by simp)) s
  rw [← fderiv_gradient, he.fderiv_eq]
  exact (hf.hasFDerivAt_gradient.add
    (HasFDerivAt.fun_sum fun i _ ↦ (hh i).hasFDerivAt_gradient.const_smul (s i))).fderiv

end Gradient

section AwayFromSupport

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  {f : E → ℝ} {h : ι → E → ℝ} {K : ℝ≥0}

/-- Outside the supports of the family, the gradient of a perturbation is the gradient of `f`. -/
theorem gradient_perturb_of_forall_notMem_tsupport (s : EuclideanSpace ℝ ι) {x : E}
    (hx : ∀ i, x ∉ tsupport (h i)) : ∇ (perturb f h s) x = ∇ f x := by
  rw [gradient, (perturb_eventuallyEq_of_forall_notMem_tsupport s hx).fderiv_eq, gradient]

/-- **Away from the perturbation, the perturbed flow is the flow of `f`.** If the orbit segment
`{φ_τ y | τ ∈ [[0, t]]}` of the negative-gradient flow of `f` avoids the supports of the family,
then the negative-gradient flow of `perturb f h s` sends `y` at time `t` to `φ_t y`. -/
theorem negativeGradientFlow_perturb_apply_eq (hf : LipschitzWith K (∇ f))
    {s : EuclideanSpace ℝ ι} {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) {y : E}
    {t : ℝ} (hy : ∀ τ ∈ uIcc 0 t, ∀ i, negativeGradientFlow f hf τ y ∉ tsupport (h i)) :
    negativeGradientFlow (perturb f h s) hf' t y = negativeGradientFlow f hf t y :=
  negativeGradientFlow_apply_eq_of_gradient_eq hf' hf fun τ hτ ↦
    gradient_perturb_of_forall_notMem_tsupport s (hy τ hτ)

/-- **Stable sets away from the perturbation.** If the forward orbit of `y` under the
negative-gradient flow of `f` avoids the supports of the family, then `y` lies in the stable set
of a point `q` for the perturbed flow if and only if it does for the flow of `f`. -/
theorem mem_stableSet_perturb_iff (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι}
    {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) {y q : E}
    (hy : ∀ τ, 0 ≤ τ → ∀ i, negativeGradientFlow f hf τ y ∉ tsupport (h i)) :
    y ∈ Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q ↔
      y ∈ Flow.stableSet (negativeGradientFlow f hf) q :=
  mem_stableSet_negativeGradientFlow_iff_of_gradient_eq hf' hf fun τ hτ ↦
    gradient_perturb_of_forall_notMem_tsupport s (hy τ hτ)

/-- **Unstable sets away from the perturbation.** If the backward orbit of `y` under the
negative-gradient flow of `f` avoids the supports of the family, then `y` lies in the unstable set
of a point `p` for the perturbed flow if and only if it does for the flow of `f`. -/
theorem mem_unstableSet_perturb_iff (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι}
    {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) {y p : E}
    (hy : ∀ τ, τ ≤ 0 → ∀ i, negativeGradientFlow f hf τ y ∉ tsupport (h i)) :
    y ∈ Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ↔
      y ∈ Flow.unstableSet (negativeGradientFlow f hf) p :=
  mem_unstableSet_negativeGradientFlow_iff_of_gradient_eq hf' hf fun τ hτ ↦
    gradient_perturb_of_forall_notMem_tsupport s (hy τ hτ)

/-- **Stable sets away from the perturbation, along the perturbed orbit.** If the forward orbit of
`y` under the negative-gradient flow of `perturb f h s` avoids the closed supports (`tsupport`) of
the family, then `y` lies in the stable set of a point `q` for the perturbed flow if and only if it
does for the flow of `f`. -/
theorem mem_stableSet_perturb_iff_of_forall_negativeGradientFlow_perturb_notMem
    (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι} {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s))) {y q : E}
    (hy : ∀ τ, 0 ≤ τ → ∀ i, negativeGradientFlow (perturb f h s) hf' τ y ∉ tsupport (h i)) :
    y ∈ Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q ↔
      y ∈ Flow.stableSet (negativeGradientFlow f hf) q :=
  (mem_stableSet_negativeGradientFlow_iff_of_gradient_eq hf hf' fun τ hτ ↦
    (gradient_perturb_of_forall_notMem_tsupport s (hy τ hτ)).symm).symm

/-- **Unstable sets away from the perturbation, along the perturbed orbit.** If the backward orbit
of `y` under the negative-gradient flow of `perturb f h s` avoids the closed supports (`tsupport`)
of the family, then `y` lies in the unstable set of a point `p` for the perturbed flow if and only
if it does for the flow of `f`. -/
theorem mem_unstableSet_perturb_iff_of_forall_negativeGradientFlow_perturb_notMem
    (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι} {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s))) {y p : E}
    (hy : ∀ τ, τ ≤ 0 → ∀ i, negativeGradientFlow (perturb f h s) hf' τ y ∉ tsupport (h i)) :
    y ∈ Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ↔
      y ∈ Flow.unstableSet (negativeGradientFlow f hf) p :=
  (mem_unstableSet_negativeGradientFlow_iff_of_gradient_eq hf hf' fun τ hτ ↦
    (gradient_perturb_of_forall_notMem_tsupport s (hy τ hτ)).symm).symm

/-- **Unstable sets of low rest points are unchanged.** If the closed supports (`tsupport`) of
the family lie where `f > c` and `f p ≤ c`, with `f` continuous at `p`, then for every parameter
the unstable set of `p` for the perturbed flow is that for the flow of `f`. -/
theorem unstableSet_perturb_eq (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι}
    {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) {c : ℝ}
    (hsupp : ∀ i, tsupport (h i) ⊆ f ⁻¹' Ioi c) {p : E} (hfp : ContinuousAt f p) (hp : f p ≤ c) :
    Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p =
      Flow.unstableSet (negativeGradientFlow f hf) p := by
  refine Flow.unstableSet_eq_of_forall_notMem (A := ⋃ i, tsupport (h i))
    ((isClosed_iUnion_of_finite fun i ↦ isClosed_tsupport (h i)).isOpen_compl.mem_nhds
      (mem_iUnion.not.2 fun ⟨i, hi⟩ ↦ (hp.trans_lt (hsupp i hi)).false)) (fun y hy t ht ↦ ?_)
    (fun y hy t ↦ ?_) fun y hy t ht ↦ ?_
  · -- Along the orbit of a point of the unstable set of `p` for `f`, `f` is at most `f p ≤ c`.
    obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    exact (hp.trans_lt (hsupp i hi)).not_ge <| Flow.le_of_mem_unstableSet_of_antitone
      (Flow.isInvariant_unstableSet _ p t hy) hfp (negativeGradientFlow_orbit_antitone f hf _)
  · exact negativeGradientFlow_perturb_apply_eq hf hf' fun τ _ i hi ↦ hy τ (mem_iUnion.2 ⟨i, hi⟩)
  · exact negativeGradientFlow_apply_eq_of_forall_nonpos_gradient_eq hf hf' (fun τ hτ ↦
      (gradient_perturb_of_forall_notMem_tsupport s fun i hi ↦ hy τ hτ (mem_iUnion.2 ⟨i, hi⟩)).symm)
      ht

/-- **Stable sets of high rest points are unchanged.** If the closed supports (`tsupport`) of the
family lie where `f < c` and `c ≤ f q`, with `f` continuous at `q`, then for every parameter the
stable set of `q` for the perturbed flow is that for the flow of `f`. -/
theorem stableSet_perturb_eq (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι}
    {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) {c : ℝ}
    (hsupp : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) {q : E} (hfq : ContinuousAt f q) (hq : c ≤ f q) :
    Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q =
      Flow.stableSet (negativeGradientFlow f hf) q := by
  refine Flow.stableSet_eq_of_forall_notMem (A := ⋃ i, tsupport (h i))
    ((isClosed_iUnion_of_finite fun i ↦ isClosed_tsupport (h i)).isOpen_compl.mem_nhds
      (mem_iUnion.not.2 fun ⟨i, hi⟩ ↦ ((hsupp i hi).trans_le hq).false)) (fun y hy t ht ↦ ?_)
    (fun y hy t ↦ ?_) fun y hy t ht ↦ ?_
  · -- Along the orbit of a point of the stable set of `q` for `f`, `f` is at least `f q ≥ c`.
    obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    exact ((hsupp i hi).trans_le hq).not_ge <| Flow.le_of_mem_stableSet_of_antitone
      (Flow.isInvariant_stableSet _ q t hy) hfq (negativeGradientFlow_orbit_antitone f hf _)
  · exact negativeGradientFlow_perturb_apply_eq hf hf' fun τ _ i hi ↦ hy τ (mem_iUnion.2 ⟨i, hi⟩)
  · exact negativeGradientFlow_apply_eq_of_forall_nonneg_gradient_eq hf hf' (fun τ hτ ↦
      (gradient_perturb_of_forall_notMem_tsupport s fun i hi ↦ hy τ hτ (mem_iUnion.2 ⟨i, hi⟩)).symm)
      ht

/-- **Stable sets below a level are unchanged.** If the family is supported where `f > c`, then
at points where `f ≤ c` the stable set of `q` for the perturbed flow is that for the flow of `f`:
the forward orbits of these points stay below `c`. -/
theorem stableSet_perturb_inter_preimage_Iic
    (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι} {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s))) {c : ℝ} (hc : ∀ i, tsupport (h i) ⊆ f ⁻¹' Ioi c)
    (q : E) :
    Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q ∩ f ⁻¹' Iic c =
      Flow.stableSet (negativeGradientFlow f hf) q ∩ f ⁻¹' Iic c := by
  ext y
  refine and_congr_left fun hy ↦ mem_stableSet_perturb_iff hf hf' fun τ hτ i hmem ↦ ?_
  have hle : f (negativeGradientFlow f hf τ y) ≤ f y := by
    simpa using negativeGradientFlow_orbit_antitone f hf y hτ
  exact (hc i hmem).not_ge (hle.trans hy)

/-- **Unstable sets above a level are unchanged.** If the family is supported where `f < c`, then
at points where `c ≤ f` the unstable set of `p` for the perturbed flow is that for the flow of `f`:
the backward orbits of these points stay above `c`. -/
theorem unstableSet_perturb_inter_preimage_Ici
    (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι} {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s))) {c : ℝ} (hc : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c)
    (p : E) :
    Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ∩ f ⁻¹' Ici c =
      Flow.unstableSet (negativeGradientFlow f hf) p ∩ f ⁻¹' Ici c := by
  ext y
  refine and_congr_left fun hy ↦ mem_unstableSet_perturb_iff hf hf' fun τ hτ i hmem ↦ ?_
  have hle : f y ≤ f (negativeGradientFlow f hf τ y) := by
    simpa using negativeGradientFlow_orbit_antitone f hf y hτ
  exact (hc i hmem).not_ge (hy.trans hle)

/-- **Stable sets on a band free of the perturbation.** Let the closed supports of the family
avoid the band `a < f < b`, let `perturb f h s` differ from `f` by at most `η`, and let `q` be a
point of the band with `a + η < f q`. Then on `{f < b - 2 η}` the stable set of `q` for the
perturbed flow is that for the flow of `f`: forward orbits of these points that tend to `q`, for
either flow, stay in the band. -/
theorem stableSet_perturb_inter_preimage_Iio_of_abs_sub_le (hd : Differentiable ℝ f)
    (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι} (hds : Differentiable ℝ (perturb f h s))
    {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) {a b η : ℝ}
    (hsupp : ∀ i, Disjoint (tsupport (h i)) (f ⁻¹' Ioo a b))
    (hη : ∀ x, |perturb f h s x - f x| ≤ η) {q : E} (hqa : a + η < f q) (hqb : f q < b) :
    Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q ∩ f ⁻¹' Iio (b - 2 * η) =
      Flow.stableSet (negativeGradientFlow f hf) q ∩ f ⁻¹' Iio (b - 2 * η) := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη q)
  have hnot : ∀ z, a < f z → f z < b → ∀ i, z ∉ tsupport (h i) := fun z h1 h2 i hz ↦
    disjoint_left.1 (hsupp i) hz ⟨h1, h2⟩
  have hfq : perturb f h s q = f q :=
    perturb_apply_of_forall_notMem_tsupport s (hnot q (by linarith) hqb)
  ext y
  refine and_congr_left fun hyb ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · -- Along the perturbed orbit, the value of `f` stays between `f q - η` and `f y + 2 η`.
    refine (mem_stableSet_perturb_iff_of_forall_negativeGradientFlow_perturb_notMem hf hf'
      fun τ hτ ↦ hnot _ ?_ ?_).1 hy
    · have h1 := (isNegativeGradient_negativeGradientFlow _ hf').value_le_of_mem_stableSet
        (Flow.isInvariant_stableSet _ q τ hy) (fun _ ↦ hds _) hds.continuous.continuousAt
      have h2 := hη (negativeGradientFlow (perturb f h s) hf' τ y)
      rw [abs_le] at h2
      linarith
    · have h1 : perturb f h s (negativeGradientFlow (perturb f h s) hf' τ y) ≤
          perturb f h s y := by
        simpa using negativeGradientFlow_orbit_antitone _ hf' y hτ
      have h2 := hη (negativeGradientFlow (perturb f h s) hf' τ y)
      have h3 := hη y
      rw [abs_le] at h2 h3
      have : f y < b - 2 * η := hyb
      linarith
  · -- Along the orbit of `f`, the value of `f` stays between `f q` and `f y`.
    refine (mem_stableSet_perturb_iff hf hf' fun τ hτ ↦ hnot _ ?_ ?_).2 hy
    · have h1 := (isNegativeGradient_negativeGradientFlow _ hf).value_le_of_mem_stableSet
        (Flow.isInvariant_stableSet _ q τ hy) (fun _ ↦ hd _) hd.continuous.continuousAt
      linarith
    · have h1 : f (negativeGradientFlow f hf τ y) ≤ f y := by
        simpa using negativeGradientFlow_orbit_antitone f hf y hτ
      have : f y < b - 2 * η := hyb
      linarith

/-- **Unstable sets on a band free of the perturbation.** Let the closed supports of the family
avoid the band `a < f < b`, let `perturb f h s` differ from `f` by at most `η`, and let `p` be a
point of the band with `f p < b - η`. Then on `{a + 2 η < f}` the unstable set of `p` for the
perturbed flow is that for the flow of `f`: backward orbits of these points that tend to `p`, for
either flow, stay in the band. -/
theorem unstableSet_perturb_inter_preimage_Ioi_of_abs_sub_le (hd : Differentiable ℝ f)
    (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι} (hds : Differentiable ℝ (perturb f h s))
    {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) {a b η : ℝ}
    (hsupp : ∀ i, Disjoint (tsupport (h i)) (f ⁻¹' Ioo a b))
    (hη : ∀ x, |perturb f h s x - f x| ≤ η) {p : E} (hpa : a < f p) (hpb : f p < b - η) :
    Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ∩ f ⁻¹' Ioi (a + 2 * η) =
      Flow.unstableSet (negativeGradientFlow f hf) p ∩ f ⁻¹' Ioi (a + 2 * η) := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη p)
  have hnot : ∀ z, a < f z → f z < b → ∀ i, z ∉ tsupport (h i) := fun z h1 h2 i hz ↦
    disjoint_left.1 (hsupp i) hz ⟨h1, h2⟩
  have hfp : perturb f h s p = f p :=
    perturb_apply_of_forall_notMem_tsupport s (hnot p hpa (by linarith))
  ext y
  refine and_congr_left fun hya ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · -- Along the perturbed orbit, the value of `f` stays between `f y - 2 η` and `f p + η`.
    refine (mem_unstableSet_perturb_iff_of_forall_negativeGradientFlow_perturb_notMem hf hf'
      fun τ hτ ↦ hnot _ ?_ ?_).1 hy
    · have h1 : perturb f h s y ≤
          perturb f h s (negativeGradientFlow (perturb f h s) hf' τ y) := by
        simpa using negativeGradientFlow_orbit_antitone _ hf' y hτ
      have h2 := hη (negativeGradientFlow (perturb f h s) hf' τ y)
      have h3 := hη y
      rw [abs_le] at h2 h3
      have : a + 2 * η < f y := hya
      linarith
    · have h1 := (isNegativeGradient_negativeGradientFlow _ hf').value_ge_of_mem_unstableSet
        (Flow.isInvariant_unstableSet _ p τ hy) (fun _ ↦ hds _) hds.continuous.continuousAt
      have h2 := hη (negativeGradientFlow (perturb f h s) hf' τ y)
      rw [abs_le] at h2
      linarith
  · -- Along the orbit of `f`, the value of `f` stays between `f y` and `f p`.
    refine (mem_unstableSet_perturb_iff hf hf' fun τ hτ ↦ hnot _ ?_ ?_).2 hy
    · have h1 : f y ≤ f (negativeGradientFlow f hf τ y) := by
        simpa using negativeGradientFlow_orbit_antitone f hf y hτ
      have : a + 2 * η < f y := hya
      linarith
    · have h1 := (isNegativeGradient_negativeGradientFlow _ hf).value_ge_of_mem_unstableSet
        (Flow.isInvariant_unstableSet _ p τ hy) (fun _ ↦ hd _) hd.continuous.continuousAt
      linarith

/-- **Tangent cones of stable sets below a level are unchanged.** If the family is supported where
`f > c`, then at a point `y` with `f y < c` where `f` is continuous, the tangent cone of the stable
set of `q` for the perturbed flow is that for the flow of `f`. -/
theorem tangentConeAt_stableSet_perturb (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι}
    {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) {c : ℝ}
    (hc : ∀ i, tsupport (h i) ⊆ f ⁻¹' Ioi c) (q : E) {y : E} (hy : f y < c)
    (hfy : ContinuousAt f y) :
    tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q) y =
      tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y :=
  tangentConeAt_congr (nhdsWithin_eq_nhdsWithin' (hfy.preimage_mem_nhds (Iic_mem_nhds hy))
    (stableSet_perturb_inter_preimage_Iic hf hf' hc q))

/-- **Tangent cones of unstable sets above a level are unchanged.** If the family is supported
where `f < c`, then at a point `y` with `c < f y` where `f` is continuous, the tangent cone of the
unstable set of `p` for the perturbed flow is that for the flow of `f`. -/
theorem tangentConeAt_unstableSet_perturb (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι}
    {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) {c : ℝ}
    (hc : ∀ i, tsupport (h i) ⊆ f ⁻¹' Iio c) (p : E) {y : E} (hy : c < f y)
    (hfy : ContinuousAt f y) :
    tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p) y =
      tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y :=
  tangentConeAt_congr (nhdsWithin_eq_nhdsWithin' (hfy.preimage_mem_nhds (Ici_mem_nhds hy))
    (unstableSet_perturb_inter_preimage_Ici hf hf' hc p))

/-- **A perturbation above a source keeps its connecting trajectories.** If the supports of the
family lie above the level `c₁` of `f` and `f p < c₁`, then a point of the unstable set of `p` and
of the stable set of `q` for `perturb f h s` belongs to those of `f`, and lies below `c₁`. -/
theorem mem_unstableSet_inter_stableSet_of_perturb (hd : Differentiable ℝ f)
    (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι} {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s))) {c₁ : ℝ}
    (hc : ∀ i, tsupport (h i) ⊆ f ⁻¹' Ioi c₁) {p q y : E} (hp : f p < c₁)
    (hy : y ∈ Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ∩
      Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q) :
    y ∈ Flow.unstableSet (negativeGradientFlow f hf) p ∩
      Flow.stableSet (negativeGradientFlow f hf) q ∧ f y < c₁ := by
  have hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p := by
    rw [← unstableSet_perturb_eq hf hf' hc hd.continuous.continuousAt hp.le]
    exact hy.1
  have hylt : f y < c₁ :=
    ((isNegativeGradient_negativeGradientFlow f hf).value_ge_of_mem_unstableSet hyu
      (fun _ ↦ hd _) hd.continuous.continuousAt).trans_lt hp
  exact ⟨⟨hyu, ((stableSet_perturb_inter_preimage_Iic hf hf' hc q).subset ⟨hy.2, hylt.le⟩).1⟩,
    hylt⟩

/-- **A perturbation above a source keeps the transversality of its connecting trajectories.** If
the supports of the family lie above the level `c₁` of `f` and `f p < c₁`, then at a point of the
unstable set of `p` and of the stable set of `q` for `perturb f h s`, the tangent cones of these
two sets span the same subspace as those of the unstable set of `p` and the stable set of `q` for
`f`. -/
theorem span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb
    (hd : Differentiable ℝ f) (hf : LipschitzWith K (∇ f)) {s : EuclideanSpace ℝ ι} {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s))) {c₁ : ℝ}
    (hc : ∀ i, tsupport (h i) ⊆ f ⁻¹' Ioi c₁) {p q y : E} (hp : f p < c₁)
    (hy : y ∈ Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p ∩
      Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q) :
    Submodule.span ℝ (tangentConeAt ℝ
        (Flow.unstableSet (negativeGradientFlow (perturb f h s) hf') p) y) ⊔
      Submodule.span ℝ (tangentConeAt ℝ
        (Flow.stableSet (negativeGradientFlow (perturb f h s) hf') q) y) =
    Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊔
      Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) := by
  rw [unstableSet_perturb_eq hf hf' hc hd.continuous.continuousAt hp.le,
    tangentConeAt_stableSet_perturb hf hf' hc q
      (mem_unstableSet_inter_stableSet_of_perturb hd hf hf' hc hp hy).2
      hd.continuous.continuousAt]

end AwayFromSupport

section Flow

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
  {f : E → ℝ} {h : ι → E → ℝ} {K : ℝ≥0}

/-- A smooth cutoff of the parameter, equal to `1` on the closed unit ball and supported in the
closed ball of radius `2`. -/
private noncomputable def perturbationBump : ContDiffBump (0 : EuclideanSpace ℝ ι) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The cut-off parameter `s ↦ φ(s) • s`, with `φ` a smooth bump equal to `1` on the closed unit
ball: it is the identity on the closed unit ball and has compact support. -/
private noncomputable def perturbationCutoff (s : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  perturbationBump.toFun s • s

private theorem contDiff_perturbationCutoff {m : ℕ∞} :
    ContDiff ℝ m (perturbationCutoff (ι := ι)) :=
  perturbationBump.contDiff.smul contDiff_id

private theorem hasCompactSupport_perturbationCutoff :
    HasCompactSupport (perturbationCutoff (ι := ι)) :=
  perturbationBump.hasCompactSupport.smul_right

@[simp]
private theorem perturbationCutoff_eq_self_of_norm_le {s : EuclideanSpace ℝ ι} (hs : ‖s‖ ≤ 1) :
    perturbationCutoff s = s := by
  have hr : (perturbationBump (ι := ι)).rIn = 1 := (rfl)
  have hb : perturbationBump.toFun s = 1 :=
    perturbationBump.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, hr]; exact hs)
  rw [perturbationCutoff, hb, one_smul]

/-- The part of the augmented field that couples the state to the parameter. -/
private noncomputable def coupling (h : ι → E → ℝ) (p : E × EuclideanSpace ℝ ι) : E :=
  ∑ i, perturbationCutoff p.2 i • ∇ (h i) p.1

private theorem contDiff_coupling_of {m : ℕ∞} (hh : ∀ i, ContDiff ℝ ((m : WithTop ℕ∞) + 1) (h i)) :
    ContDiff ℝ m (coupling h) := by
  refine ContDiff.sum fun i _ ↦ ?_
  have h1 : ContDiff ℝ m fun p : E × EuclideanSpace ℝ ι ↦ perturbationCutoff p.2 i :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.comp
      contDiff_perturbationCutoff).comp contDiff_snd
  have h2 : ContDiff ℝ m fun p : E × EuclideanSpace ℝ ι ↦ ∇ (h i) p.1 :=
    ((hh i).gradient_right le_rfl).comp contDiff_fst
  exact h1.smul h2

private theorem contDiff_coupling (hh : ∀ i, ContDiff ℝ 2 (h i)) :
    ContDiff ℝ 1 (coupling h) :=
  contDiff_coupling_of fun i ↦ by simpa [one_add_one_eq_two] using hh i

private theorem hasCompactSupport_coupling (hc : ∀ i, HasCompactSupport (h i)) :
    HasCompactSupport (coupling h) := by
  have hA : IsCompact (⋃ i, tsupport (h i)) := isCompact_iUnion hc
  refine HasCompactSupport.intro (hA.prod perturbationBump.hasCompactSupport) fun p hp ↦ ?_
  rw [mem_prod, not_and_or] at hp
  rcases hp with hp | hp
  · exact Finset.sum_eq_zero fun i _ ↦ by
      rw [gradient_of_notMem_tsupport fun hmem ↦ hp (mem_iUnion.2 ⟨i, hmem⟩), smul_zero]
  · have : perturbationBump.toFun p.2 = 0 := image_eq_zero_of_notMem_tsupport hp
    simp [coupling, perturbationCutoff, this]

/-- **The augmented field.** The vector field on `E × EuclideanSpace ℝ ι` whose first component
is `-∇ f x - ∑ᵢ a(s)ᵢ ∇ hᵢ x`, with `a` the cutoff of the parameter, and whose second component is
zero: the parameter is constant along its orbits. -/
private noncomputable def perturbedField (f : E → ℝ) (h : ι → E → ℝ)
    (p : E × EuclideanSpace ℝ ι) : E × EuclideanSpace ℝ ι :=
  (-∇ f p.1 - coupling h p, 0)

@[simp]
private theorem perturbedField_apply (x : E) (s : EuclideanSpace ℝ ι) :
    perturbedField f h (x, s) = (-∇ f x - ∑ i, perturbationCutoff s i • ∇ (h i) x, 0) :=
  (rfl)

/-- For a parameter of norm at most `1`, the augmented field is the negative gradient of the
perturbation, with zero parameter component. -/
private theorem perturbedField_apply_of_norm_le (hf : Differentiable ℝ f)
    (hh : ∀ i, Differentiable ℝ (h i)) {s : EuclideanSpace ℝ ι} (hs : ‖s‖ ≤ 1)
    (x : E) : perturbedField f h (x, s) = (-∇ (perturb f h s) x, 0) := by
  rw [perturbedField_apply, perturbationCutoff_eq_self_of_norm_le hs,
    gradient_perturb (hf x) (fun i ↦ hh i x), neg_add', sub_eq_add_neg]

/-- The gradient of a perturbation of `f` by compactly supported `C²` functions is Lipschitz if
the gradient of `f` is, so its negative-gradient flow is defined. -/
theorem exists_lipschitzWith_gradient_perturb (hf : Differentiable ℝ f)
    (hK : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (s : EuclideanSpace ℝ ι) :
    ∃ K' : ℝ≥0, LipschitzWith K' (∇ (perturb f h s)) := by
  have hg : ∀ i, HasCompactSupport (∇ (h i)) := fun i ↦
    ((hc i).fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _)
  have hcs : HasCompactSupport fun x ↦ ∑ i, s i • ∇ (h i) x := by
    convert HasCompactSupport.finset_sum (s := Finset.univ)
      fun i _ ↦ (hg i).smul_left (f := fun _ ↦ s i) using 1
    ext x
    simp
  have hd : ContDiff ℝ 1 fun x ↦ ∑ i, s i • ∇ (h i) x :=
    ContDiff.sum fun i _ ↦
      contDiff_const.smul ((hh i).gradient_right (m := 1) (by norm_num))
  obtain ⟨C, hC⟩ := hd.lipschitzWith_of_hasCompactSupport hcs one_ne_zero
  have e : ∇ (perturb f h s) = fun x ↦ ∇ f x + ∑ i, s i • ∇ (h i) x :=
    funext fun x ↦
      gradient_perturb (hf x) (fun i ↦ (hh i).differentiable (by norm_num) x) s
  exact ⟨_, e ▸ hK.add hC⟩

private theorem exists_lipschitzWith_perturbedField (hf : LipschitzWith K (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hc : ∀ i, HasCompactSupport (h i)) :
    ∃ K' : ℝ≥0, LipschitzWith K' (perturbedField f h) := by
  obtain ⟨C, hC⟩ := (contDiff_coupling hh).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_coupling hc) one_ne_zero
  unfold perturbedField
  exact ⟨_, ((hf.comp LipschitzWith.prod_fst).neg.sub hC).prodMk (LipschitzWith.const 0)⟩

private theorem contDiff_perturbedField_of {m : ℕ∞} (hfs : ContDiff ℝ ((m : WithTop ℕ∞) + 1) f)
    (hh : ∀ i, ContDiff ℝ ((m : WithTop ℕ∞) + 1) (h i)) : ContDiff ℝ m (perturbedField f h) := by
  unfold perturbedField
  exact (((hfs.gradient_right le_rfl).comp contDiff_fst).neg.sub
    (contDiff_coupling_of hh)).prodMk contDiff_const

private theorem contDiff_perturbedField (hfs : ContDiff ℝ 2 f) (hh : ∀ i, ContDiff ℝ 2 (h i)) :
    ContDiff ℝ 1 (perturbedField f h) :=
  contDiff_perturbedField_of (by simpa [one_add_one_eq_two] using hfs)
    fun i ↦ by simpa [one_add_one_eq_two] using hh i

/-- **The flow of the cut-off augmented field** on `E × EuclideanSpace ℝ ι`: the field is
`(x, s) ↦ (-∇ f x - ∑ᵢ a(s)ᵢ ∇ hᵢ x, 0)`, with `a` a smooth cutoff of the parameter equal to the
identity on the closed unit ball. The parameter is constant along its orbits, and for `‖s‖ ≤ 1` the
first component is the negative-gradient flow of `perturb f h s`
(`perturbedFlow_apply_of_norm_le`); outside the unit ball it is the flow of the cut-off field,
not of `perturb f h s`. -/
noncomputable def perturbedFlow (f : E → ℝ) (h : ι → E → ℝ) (hf : LipschitzWith K (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hc : ∀ i, HasCompactSupport (h i)) :
    Flow ℝ (E × EuclideanSpace ℝ ι) :=
  flowOfLipschitz (perturbedField f h) (exists_lipschitzWith_perturbedField hf hh hc).choose_spec

/-- The perturbed flow is, by its definition, the flow of the augmented field with the chosen
Lipschitz witness. -/
private theorem perturbedFlow_eq_flowOfLipschitz (hf : LipschitzWith K (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) :
    perturbedFlow f h hf hh hc = flowOfLipschitz (perturbedField f h)
      (exists_lipschitzWith_perturbedField hf hh hc).choose_spec :=
  (rfl)

/-- **Independence of the Lipschitz witness.** The perturbed flow does not depend on the Lipschitz
bound for `∇ f` used to construct it: both are flows of the same augmented field, which do not
depend on the Lipschitz constant (`flowOfLipschitz_congr`). -/
theorem perturbedFlow_congr {K' : ℝ≥0} (hf : LipschitzWith K (∇ f)) (hf' : LipschitzWith K' (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hc : ∀ i, HasCompactSupport (h i)) :
    perturbedFlow f h hf hh hc = perturbedFlow f h hf' hh hc :=
  (perturbedFlow_eq_flowOfLipschitz hf hh hc).trans
    ((flowOfLipschitz_congr _ _).trans (perturbedFlow_eq_flowOfLipschitz hf' hh hc).symm)

/-- **Higher regularity of the perturbed flow**: if `f` and the perturbing functions are
`C^{n+2}`, the perturbed flow is `C^{n+1}` jointly in time, the initial condition and the
parameter. -/
theorem contDiff_perturbedFlow_of_contDiff (n : ℕ) (hfs : ContDiff ℝ (n + 2) f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (hhs : ∀ i, ContDiff ℝ (n + 2) (h i)) :
    ContDiff ℝ (n + 1) (Function.uncurry (perturbedFlow f h hf hh hc)) := by
  have e : (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 = n + 2 := by
    push_cast
    rw [add_assoc, one_add_one_eq_two]
  have hF : ContDiff ℝ (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (perturbedField f h) :=
    contDiff_perturbedField_of (by rw [e]; exact hfs) fun i ↦ by rw [e]; exact hhs i
  rw [perturbedFlow_eq_flowOfLipschitz]
  exact contDiff_flowOfLipschitz n _ _ (by exact_mod_cast hF)

/-- **The perturbed flow is `C¹`**, jointly in time, the initial condition and the parameter. -/
theorem contDiff_perturbedFlow (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hc : ∀ i, HasCompactSupport (h i)) :
    ContDiff ℝ 1 (Function.uncurry (perturbedFlow f h hf hh hc)) := by
  simpa using contDiff_perturbedFlow_of_contDiff 0 (by simpa using hfs) hf hh hc
    fun i ↦ by simpa using hh i

/-- **The parameter is constant along the perturbed flow.** -/
@[simp]
theorem snd_perturbedFlow_apply (hf : LipschitzWith K (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (t : ℝ) (p : E × EuclideanSpace ℝ ι) :
    (perturbedFlow f h hf hh hc t p).2 = p.2 := by
  have hd : ∀ u, HasDerivAt (fun u ↦ (perturbedFlow f h hf hh hc u p).2) 0 u := fun u ↦ by
    have h0 :=
      hasDerivAt_flowOfLipschitz (exists_lipschitzWith_perturbedField hf hh hc).choose_spec p u
    exact (hasFDerivAt_snd.comp_hasDerivAt u h0).congr_deriv (by simp [perturbedField])
  have := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) t 0
  simpa using this

/-- **The perturbed flow is the negative-gradient flow of the perturbation.** For a parameter `s`
of norm at most `1`, the perturbed flow sends `(x, s)` at time `t` to the pair of the time-`t`
image of `x` under the negative-gradient flow of `perturb f h s`, and `s`. -/
theorem perturbedFlow_apply_of_norm_le (hd : Differentiable ℝ f) (hf : LipschitzWith K (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) {s : EuclideanSpace ℝ ι} (hs : ‖s‖ ≤ 1)
    {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s))) (t : ℝ) (x : E) :
    perturbedFlow f h hf hh hc t (x, s) = (negativeGradientFlow (perturb f h s) hf' t x, s) := by
  set φ := negativeGradientFlow (perturb f h s) hf'
  have hγ : ∀ t, HasDerivAt (fun t ↦ (φ t x, s)) (perturbedField f h (φ t x, s)) t := by
    intro t
    have h1 : HasDerivAt (fun t ↦ φ t x) (-∇ (perturb f h s) (φ t x)) t :=
      (isNegativeGradient_negativeGradientFlow (perturb f h s) hf').isIntegralCurve x t
    rw [perturbedField_apply_of_norm_le hd
      (fun i ↦ (hh i).differentiable (by norm_num)) hs]
    exact h1.prodMk (hasDerivAt_const t s)
  have := eq_flowOfLipschitz (exists_lipschitzWith_perturbedField hf hh hc).choose_spec hγ t
  rw [perturbedFlow_eq_flowOfLipschitz]
  simpa using this.symm

end Flow

section ParameterDerivative

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
  {f : E → ℝ} {h : ι → E → ℝ} {K : ℝ≥0}

/-- At the parameter `0` the perturbed flow is the negative-gradient flow of `f`. -/
@[simp]
theorem perturbedFlow_apply_zero (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (t : ℝ) (x : E) :
    perturbedFlow f h hf hh hc t (x, 0) = (negativeGradientFlow f hf t x, 0) := by
  set φ := negativeGradientFlow f hf
  -- On the zero-parameter slice the augmented field is `(-∇ f, 0)`.
  have hγ : ∀ t, HasDerivAt (fun t ↦ (φ t x, (0 : EuclideanSpace ℝ ι)))
      (perturbedField f h (φ t x, 0)) t := fun t ↦ by
    have hF : perturbedField f h (φ t x, 0) = (-∇ f (φ t x), 0) := by
      simp [perturbationCutoff]
    rw [hF]
    exact ((isNegativeGradient_negativeGradientFlow f hf).isIntegralCurve x t).prodMk
      (hasDerivAt_const t 0)
  have := eq_flowOfLipschitz (exists_lipschitzWith_perturbedField hf hh hc).choose_spec hγ t
  rw [perturbedFlow_eq_flowOfLipschitz]
  simpa using this.symm

private theorem differentiableAt_perturbedFlow (hfs : ContDiff ℝ 2 f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (t : ℝ)
    (p : E × EuclideanSpace ℝ ι) : DifferentiableAt ℝ (perturbedFlow f h hf hh hc t) p := by
  rw [perturbedFlow_eq_flowOfLipschitz]
  exact differentiable_flowOfLipschitz_apply _ (contDiff_perturbedField hfs hh) t p

/-- **The derivative of the perturbed gradient flow.** For a parameter `s` of norm at most `1`,
the derivative of the time-`t` map of the negative-gradient flow of `perturb f h s` at `x` is the
derivative in the initial condition of the perturbed flow at `(x, s)`. -/
theorem fderiv_negativeGradientFlow_perturb (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hc : ∀ i, HasCompactSupport (h i))
    {s : EuclideanSpace ℝ ι} (hs : ‖s‖ ≤ 1) {K' : ℝ≥0} (hf' : LipschitzWith K' (∇ (perturb f h s)))
    (t : ℝ) (x : E) :
    fderiv ℝ (negativeGradientFlow (perturb f h s) hf' t) x =
      (ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
        ((fderiv ℝ (perturbedFlow f h hf hh hc t) (x, s)).comp
          (ContinuousLinearMap.inl ℝ E (EuclideanSpace ℝ ι))) := by
  have heq : (fun x' ↦ (perturbedFlow f h hf hh hc t (x', s)).1) =
      negativeGradientFlow (perturb f h s) hf' t := funext fun x' ↦ by
    rw [perturbedFlow_apply_of_norm_le (hfs.differentiable two_ne_zero) hf hh hc hs hf']
  rw [← heq]
  exact ((differentiableAt_perturbedFlow hfs hf hh hc t (x, s)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left x s)).fst.fderiv

/-- **The parameter component of a variation is constant**: the derivative of the time-`t` map
of the perturbed flow does not change the parameter component of a tangent vector. -/
@[simp]
theorem snd_fderiv_perturbedFlow_apply (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (t : ℝ) (p q : E × EuclideanSpace ℝ ι) :
    (fderiv ℝ (perturbedFlow f h hf hh hc t) p q).2 = q.2 := by
  have h1 := hasFDerivAt_snd.comp p (differentiableAt_perturbedFlow hfs hf hh hc t p).hasFDerivAt
  have hsnd : (fun p ↦ (perturbedFlow f h hf hh hc t p).2) = Prod.snd :=
    funext fun p ↦ snd_perturbedFlow_apply hf hh hc t p
  have h2 : HasFDerivAt (fun p ↦ (perturbedFlow f h hf hh hc t p).2)
      (ContinuousLinearMap.snd ℝ E (EuclideanSpace ℝ ι)) p := by
    rw [hsnd]
    exact hasFDerivAt_snd
  simpa using congrArg (· q) (h1.unique h2)

/-- The cut-off parameter is the identity near `0`. -/
private theorem hasFDerivAt_perturbationCutoff_zero :
    HasFDerivAt (perturbationCutoff (ι := ι)) (ContinuousLinearMap.id ℝ _) 0 := by
  have hev : perturbationCutoff (ι := ι) =ᶠ[𝓝 0] id := by
    filter_upwards [perturbationBump.eventuallyEq_one] with s hs
    simp [perturbationCutoff, hs]
  exact (hasFDerivAt_id 0).congr_of_eventuallyEq hev

/-- The derivative of the augmented field at a point of parameter `0`. -/
private theorem fderiv_perturbedField_apply_zero (hfs : ContDiff ℝ 2 f)
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (y u : E) (e : EuclideanSpace ℝ ι) :
    fderiv ℝ (perturbedField f h) (y, 0) (u, e) =
      (-(fderiv ℝ (∇ f) y) u - ∑ i, e i • ∇ (h i) y, 0) := by
  have hG := ((hfs.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
    y).hasFDerivAt.comp (y, (0 : EuclideanSpace ℝ ι)) (hasFDerivAt_fst (𝕜 := ℝ))
  have hC := fun i ↦
    ((((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp 0
      hasFDerivAt_perturbationCutoff_zero).comp (y, (0 : EuclideanSpace ℝ ι))
        (hasFDerivAt_snd (𝕜 := ℝ))).smul
      ((((hh i).gradient_right (m := 1) (by norm_num)).differentiable
        one_ne_zero y).hasFDerivAt.comp (y, (0 : EuclideanSpace ℝ ι)) (hasFDerivAt_fst (𝕜 := ℝ))))
  have hV : HasFDerivAt (perturbedField f h) _ (y, (0 : EuclideanSpace ℝ ι)) :=
    (hG.neg.sub (HasFDerivAt.fun_sum fun i _ ↦ hC i)).prodMk (hasFDerivAt_const _ _)
  rw [hV.fderiv]
  simp

/-- **The variation of the perturbed flow.** At the parameter `0`, the derivative
`u t = (Dφₜ(x, 0) q).1` of the perturbed flow along a tangent vector `q = (v, e)` solves the
inhomogeneous variational equation along the negative-gradient orbit `φₜ x` of `f`:
`u' = -D(∇f)(φₜ x) u - ∑ᵢ eᵢ ∇hᵢ(φₜ x)`. For `q = (0, e)` this is the derivative of
`s ↦ φ^{f + ∑ sᵢ hᵢ}_t x` at `s = 0` in the direction `e`; for `q = (v, 0)` it is the variational
equation of the negative-gradient flow of `f`. -/
theorem hasDerivAt_fst_fderiv_perturbedFlow_apply (hfs : ContDiff ℝ 2 f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (x : E)
    (q : E × EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun τ ↦ (fderiv ℝ (perturbedFlow f h hf hh hc τ) (x, 0) q).1)
      (-(fderiv ℝ (∇ f) (negativeGradientFlow f hf t x))
          (fderiv ℝ (perturbedFlow f h hf hh hc t) (x, 0) q).1 -
        ∑ i, q.2 i • ∇ (h i) (negativeGradientFlow f hf t x)) t := by
  have h0 := hasDerivAt_fderiv_flowOfLipschitz_apply
    (exists_lipschitzWith_perturbedField hf hh hc).choose_spec (contDiff_perturbedField hfs hh)
    (x, 0) q t
  rw [← perturbedFlow_eq_flowOfLipschitz hf hh hc, perturbedFlow_apply_zero hf hh hc] at h0
  set w := fderiv ℝ (perturbedFlow f h hf hh hc t) (x, 0) q with hw
  have hw2 : w = (w.1, q.2) := Prod.ext rfl (snd_fderiv_perturbedFlow_apply hfs hf hh hc t _ _)
  rw [hw2, fderiv_perturbedField_apply_zero hfs hh] at h0
  exact hasFDerivAt_fst.comp_hasDerivAt t h0

/-- **Duhamel's formula for the parameter variation.** At the parameter `0`, the derivative of the
perturbed flow in a parameter direction `e` is
`-Dφ_T(x) ∫₀ᵀ Dφ_{-σ}(φ_σ x) (∑ᵢ eᵢ ∇hᵢ(φ_σ x)) dσ`, where `φ` is the negative-gradient flow of
`f`: the perturbation `∑ᵢ eᵢ ∇hᵢ` met along the orbit is transported back to time `0`,
integrated, and carried forward to time `T`. -/
theorem fst_fderiv_perturbedFlow_apply_eq_neg_integral (hfs : ContDiff ℝ 2 f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (x : E)
    (e : EuclideanSpace ℝ ι) (T : ℝ) :
    (fderiv ℝ (perturbedFlow f h hf hh hc T) (x, 0) (0, e)).1 =
      -fderiv ℝ (negativeGradientFlow f hf T) x
        (∫ σ in (0 : ℝ)..T, fderiv ℝ (negativeGradientFlow f hf (-σ))
          (negativeGradientFlow f hf σ x)
          (∑ i, e i • ∇ (h i) (negativeGradientFlow f hf σ x))) := by
  set φ := negativeGradientFlow f hf
  have hφd : ∀ t, Differentiable ℝ (φ t) := differentiable_negativeGradientFlow_apply f hf hfs
  set M : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (φ t) x
  set N : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (φ (-t)) (φ t x)
  set u : ℝ → E := fun t ↦ (fderiv ℝ (perturbedFlow f h hf hh hc t) (x, 0) (0, e)).1
  set b : ℝ → E := fun t ↦ ∑ i, e i • ∇ (h i) (φ t x)
  have hs : ∀ t, DifferentiableAt ℝ (φ (-t)) (φ t x) := fun t ↦ hφd (-t) _
  have hinv : ∀ t, Ring.inverse (M t) = N t := fun t ↦ Flow.ringInverse_fderiv (hφd t x)
  have hMN : ∀ t v, M t (N t v) = v := fun t v ↦
    congrArg (· v) (Flow.fderiv_comp_neg (hs t) (hφd t x))
  have hM : ∀ t, HasDerivAt M (-(fderiv ℝ (∇ f) (φ t x)).comp (M t)) t :=
    hasDerivAt_fderiv_negativeGradientFlow f hf hfs x
  have hu : ∀ t, HasDerivAt u (-(fderiv ℝ (∇ f) (φ t x)) (u t) - b t) t := fun t ↦ by
    simpa using hasDerivAt_fst_fderiv_perturbedFlow_apply hfs hf hh hc x (0, e) t
  -- The inverse of `Dφₜ(x)` moves with derivative `Dφ_{-t}(φₜ x) ∘ D(∇f)(φₜ x)`.
  have hN : ∀ t, HasDerivAt (fun τ ↦ Ring.inverse (M τ))
      (N t * (fderiv ℝ (∇ f) (φ t x)).comp (M t) * N t) t := fun t ↦ by
    have hU := hasFDerivAt_ringInverse (𝕜 := ℝ) (Flow.fderivUnit (hs t) (hφd t x))
    rw [Flow.coe_fderivUnit] at hU
    refine (hU.comp_hasDerivAt t (hM t)).congr_deriv ?_
    simp [N]
  have hW : ∀ t, HasDerivAt (fun τ ↦ Ring.inverse (M τ) (u τ)) (-(N t (b t))) t := fun t ↦ by
    refine ((hN t).clm_apply (hu t)).congr_deriv ?_
    rw [hinv, mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply, hMN, map_sub, map_neg]
    abel
  have hcont : Continuous fun σ ↦ -(N σ (b σ)) := by
    have hN' : Continuous fun σ ↦ N σ := continuous_fderiv_negativeGradientFlow_neg f hf hfs x
    have horb : Continuous fun σ ↦ φ σ x :=
      (contDiff_negativeGradientFlow f hf hfs).continuous.comp
        (continuous_id.prodMk continuous_const)
    have hb : Continuous b := continuous_finsetSum _ fun i _ ↦ continuous_const.smul
      ((((hh i).gradient_right (m := 1) (by norm_num)).continuous).comp horb)
    exact (hN'.clm_apply hb).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hW t)
    (hcont.intervalIntegrable 0 T)
  have hu0 : u 0 = 0 := by simp [u, Flow.map_zero]
  rw [hu0, map_zero, sub_zero, intervalIntegral.integral_neg, hinv] at hFTC
  calc u T = M T (N T (u T)) := (hMN T _).symm
    _ = -M T (∫ σ in (0 : ℝ)..T, N σ (b σ)) := by rw [← hFTC, map_neg]

/-- **The parameter derivative only sees the functions of the family.** If `h' k = h (e k)` for
every `k`, then at the parameter `0` the derivative of the perturbed flow for `h'` in a parameter
direction `d` is that for `h` in the direction `c` that collects the coefficients of `d` on the
members equal to `h i`: `c i = ∑_{e k = i} d k`. -/
theorem fst_fderiv_perturbedFlow_inr_eq {κ : Type*} [Fintype κ] [DecidableEq ι] {h' : κ → E → ℝ}
    (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (hh' : ∀ k, ContDiff ℝ 2 (h' k))
    (hc' : ∀ k, HasCompactSupport (h' k)) (e : κ → ι) (he : ∀ k, h' k = h (e k)) (x : E)
    (T : ℝ) {c : EuclideanSpace ℝ ι} {d : EuclideanSpace ℝ κ}
    (hcd : ∀ i, c i = ∑ k with e k = i, d k) :
    (fderiv ℝ (perturbedFlow f h hf hh hc T) (x, 0) (0, c)).1 =
      (fderiv ℝ (perturbedFlow f h' hf hh' hc' T) (x, 0) (0, d)).1 := by
  have hsum : ∀ y, ∑ i, c i • ∇ (h i) y = ∑ k, d k • ∇ (h' k) y := fun y ↦ by
    simp_rw [hcd, Finset.sum_smul, he]
    rw [← Finset.sum_fiberwise Finset.univ e]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ by
      rw [(Finset.mem_filter.1 hk).2]
  rw [fst_fderiv_perturbedFlow_apply_eq_neg_integral hfs hf hh hc,
    fst_fderiv_perturbedFlow_apply_eq_neg_integral hfs hf hh' hc']
  simp only [hsum]

/-- **The parameter derivative only sees the functions of the family.** If `h' k = h (e k)` for
every `k`, then at the parameter `0` the range of the parameter derivative of the perturbed flow
for `h'` is contained in that for `h`. -/
theorem range_fst_fderiv_perturbedFlow_inr_le {κ : Type*} [Fintype κ] {h' : κ → E → ℝ}
    (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) (hh' : ∀ k, ContDiff ℝ 2 (h' k))
    (hc' : ∀ k, HasCompactSupport (h' k)) (e : κ → ι) (he : ∀ k, h' k = h (e k)) (x : E)
    (T : ℝ) :
    LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ κ)).comp
        ((fderiv ℝ (perturbedFlow f h' hf hh' hc' T) (x, 0)).comp
          (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ κ)))) : EuclideanSpace ℝ κ →ₗ[ℝ] E) ≤
      LinearMap.range (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
        ((fderiv ℝ (perturbedFlow f h hf hh hc T) (x, 0)).comp
          (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))) : EuclideanSpace ℝ ι →ₗ[ℝ] E) := by
  classical
  rintro _ ⟨d, rfl⟩
  refine ⟨WithLp.toLp 2 fun i ↦ ∑ k with e k = i, d k, ?_⟩
  simpa using fst_fderiv_perturbedFlow_inr_eq hfs hf hh hc hh' hc' e he x T (d := d)
    (c := WithLp.toLp 2 fun i ↦ ∑ k with e k = i, d k) fun i ↦ rfl

/-- **The re-centred perturbed flow.** For a parameter `s₀` of norm less than `1`, the first
component of the perturbed flow of `f` near `(x, s₀)` is the first component of the perturbed flow
of `f_{s₀}` near `(x, 0)`, shifted by `s₀` in the parameter. -/
private theorem fst_perturbedFlow_apply_eventuallyEq (hfs : ContDiff ℝ 2 f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) {s₀ : EuclideanSpace ℝ ι} (hs₀ : ‖s₀‖ < 1) {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s₀))) (t : ℝ) (x : E) :
    (fun p : E × EuclideanSpace ℝ ι ↦ (perturbedFlow f h hf hh hc t (((0 : E), s₀) + p)).1)
      =ᶠ[𝓝 (x, 0)] fun p ↦ (perturbedFlow (perturb f h s₀) h hf' hh hc t p).1 := by
  have hnear : ∀ᶠ p : E × EuclideanSpace ℝ ι in 𝓝 (x, 0), ‖p.2‖ < 1 - ‖s₀‖ :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (by simpa using sub_pos.2 hs₀)
  filter_upwards [hnear] with p hp
  have hshift : ((0 : E), s₀) + p = (p.1, s₀ + p.2) := Prod.ext (zero_add p.1) (Prod.snd_add _ _)
  have hn : ‖s₀ + p.2‖ ≤ 1 := by linarith [norm_add_le s₀ p.2]
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_gradient_perturb
    (hfs.differentiable (by norm_num)) hf hh hc (s₀ + p.2)
  obtain ⟨K₂, hK₂⟩ := exists_lipschitzWith_gradient_perturb
    ((contDiff_perturb hfs hh s₀).differentiable (by norm_num)) hf' hh hc p.2
  rw [hshift, perturbedFlow_apply_of_norm_le (hfs.differentiable (by norm_num)) hf hh hc hn hK₁,
    perturbedFlow_apply_of_norm_le ((contDiff_perturb hfs hh s₀).differentiable (by norm_num)) hf'
      hh hc (by linarith [norm_nonneg s₀]) hK₂]
  dsimp only
  have hrec := perturb_perturb f h s₀ p.2
  -- The Lipschitz witness `hK₂` depends on the function, so the function is generalized together
  -- with it before the equation `hrec` is substituted.
  generalize perturb (perturb f h s₀) h p.2 = g at hrec hK₂ ⊢
  subst hrec
  rw [negativeGradientFlow_congr _ hK₂ hK₁]

/-- **Duhamel's formula at a small parameter.** For a parameter `s₀` of norm less than `1`, the
derivative of the perturbed flow of `f` at `(x, s₀)` in a parameter direction `e` is
`-Dφ_T(x) ∫₀ᵀ Dφ_{-σ}(φ_σ x) (∑ᵢ eᵢ ∇hᵢ(φ_σ x)) dσ`, where `φ` is now the negative-gradient flow
of the perturbation `f_{s₀}`. -/
theorem fst_fderiv_perturbedFlow_apply_eq_neg_integral_of_norm_lt (hfs : ContDiff ℝ 2 f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) {s₀ : EuclideanSpace ℝ ι} (hs₀ : ‖s₀‖ < 1) {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s₀))) (x : E) (e : EuclideanSpace ℝ ι) (T : ℝ) :
    (fderiv ℝ (perturbedFlow f h hf hh hc T) (x, s₀) (0, e)).1 =
      -fderiv ℝ (negativeGradientFlow (perturb f h s₀) hf' T) x
        (∫ σ in (0 : ℝ)..T, fderiv ℝ (negativeGradientFlow (perturb f h s₀) hf' (-σ))
          (negativeGradientFlow (perturb f h s₀) hf' σ x)
          (∑ i, e i • ∇ (h i) (negativeGradientFlow (perturb f h s₀) hf' σ x))) := by
  rw [← fst_fderiv_perturbedFlow_apply_eq_neg_integral (contDiff_perturb hfs hh s₀) hf' hh hc x e T]
  set Φ := perturbedFlow f h hf hh hc T
  set Ψ := perturbedFlow (perturb f h s₀) h hf' hh hc T
  have hΦ : DifferentiableAt ℝ Φ (x, s₀) := differentiableAt_perturbedFlow hfs hf hh hc T _
  have hΨ : DifferentiableAt ℝ Ψ (x, 0) :=
    differentiableAt_perturbedFlow (contDiff_perturb hfs hh s₀) hf' hh hc T _
  have hpt : ((0 : E), s₀) + (x, 0) = (x, s₀) := by simp
  have hshift := fderiv_comp_add_left (𝕜 := ℝ) (f := fun p : E × EuclideanSpace ℝ ι ↦ (Φ p).1)
    (x := (x, 0)) ((0 : E), s₀)
  rw [hpt, fderiv.fst hΦ] at hshift
  rw [(fst_perturbedFlow_apply_eventuallyEq hfs hf hh hc hs₀ hf' T x).fderiv_eq,
    fderiv.fst hΨ] at hshift
  exact (congrArg (· (0, e)) hshift).symm

/-- **The parameter derivative once the orbit has left the supports.** For a parameter `s₀` of
norm less than `1`, if after the time `T` and up to the time `T + t` the orbit of `x` under the
flow of `f_{s₀}` avoids the supports of the members `hᵢ` with `eᵢ ≠ 0`, then the derivative of the
time-`(T + t)` perturbed flow in the parameter direction `e` is the image under `Dφ_t(φ_T x)` of
the derivative of the time-`T` perturbed flow in that direction. -/
theorem fst_fderiv_perturbedFlow_add_apply (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hc : ∀ i, HasCompactSupport (h i))
    {s₀ : EuclideanSpace ℝ ι} (hs₀ : ‖s₀‖ < 1) {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s₀))) (x : E) (e : EuclideanSpace ℝ ι) {T t : ℝ}
    (ht : 0 ≤ t) (he : ∀ σ ∈ Icc T (T + t), ∀ i, e i ≠ 0 →
      negativeGradientFlow (perturb f h s₀) hf' σ x ∉ tsupport (h i)) :
    (fderiv ℝ (perturbedFlow f h hf hh hc (T + t)) (x, s₀) (0, e)).1 =
      fderiv ℝ (negativeGradientFlow (perturb f h s₀) hf' t)
        (negativeGradientFlow (perturb f h s₀) hf' T x)
        (fderiv ℝ (perturbedFlow f h hf hh hc T) (x, s₀) (0, e)).1 := by
  have hgs : ContDiff ℝ 2 (perturb f h s₀) := contDiff_perturb hfs hh s₀
  rw [fst_fderiv_perturbedFlow_apply_eq_neg_integral_of_norm_lt hfs hf hh hc hs₀ hf',
    fst_fderiv_perturbedFlow_apply_eq_neg_integral_of_norm_lt hfs hf hh hc hs₀ hf']
  set φ := negativeGradientFlow (perturb f h s₀) hf'
  set g : ℝ → E := fun σ ↦ fderiv ℝ (φ (-σ)) (φ σ x) (∑ i, e i • ∇ (h i) (φ σ x))
  have hg : Continuous g :=
    (continuous_fderiv_negativeGradientFlow_neg _ hf' hgs x).clm_apply
      (continuous_finsetSum _ fun i _ ↦ continuous_const.smul
        (((hh i).gradient_right (m := 1) (by norm_num)).continuous.comp
          (φ.continuous continuous_id continuous_const)))
  -- After the time `T` the integrand vanishes.
  have hzero : ∀ σ ∈ uIcc T (T + t), g σ = 0 := fun σ hσ ↦ by
    rw [uIcc_of_le (by linarith)] at hσ
    have hsum : ∑ i, e i • ∇ (h i) (φ σ x) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      by_cases hei : e i = 0
      · simp [hei]
      · simp [gradient, fderiv_of_notMem_tsupport ℝ (he σ hσ i hei)]
    simp only [g, hsum, map_zero]
  have hsplit : ∫ σ in (0 : ℝ)..T + t, g σ = ∫ σ in (0 : ℝ)..T, g σ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 T)
      (hg.intervalIntegrable T (T + t)), intervalIntegral.integral_congr hzero,
      intervalIntegral.integral_zero, add_zero]
  have hcomp : fderiv ℝ (φ (T + t)) x = (fderiv ℝ (φ t) (φ T x)).comp (fderiv ℝ (φ T) x) := by
    have hφ : φ (T + t) = φ t ∘ φ T := funext fun y ↦ by rw [add_comm, Flow.map_add]; rfl
    rw [hφ, fderiv_comp x (differentiable_negativeGradientFlow_apply _ hf' hgs t _)
      (differentiable_negativeGradientFlow_apply _ hf' hgs T x)]
  rw [hsplit, hcomp, ContinuousLinearMap.comp_apply, map_neg]

/-- **Spanning persists once the orbit has left the supports.** For a parameter `s₀` of norm less
than `1` and a continuous linear map `L` of directions into the parameter space, if the parameter
derivative of the time-`T` perturbed flow at `(x, s₀)` in the directions `L v` spans `E` together
with the flow direction, and from the time `T` to the time `T + t` the orbit of `x` under the flow
of `f_{s₀}` avoids the supports of the members `hᵢ` that these directions move, then the same holds
at the time `T + t`: the derivative of the flow carries the one span onto the other. -/
theorem range_fderiv_perturbedFlow_add_comp_sup_span_eq_top {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hh : ∀ i, ContDiff ℝ 2 (h i)) (hc : ∀ i, HasCompactSupport (h i))
    (L : V →L[ℝ] EuclideanSpace ℝ ι) {s₀ : EuclideanSpace ℝ ι} (hs₀ : ‖s₀‖ < 1) {K' : ℝ≥0}
    (hf' : LipschitzWith K' (∇ (perturb f h s₀))) (x : E) {T t : ℝ} (ht : 0 ≤ t)
    (he : ∀ σ ∈ Icc T (T + t), ∀ v i, L v i ≠ 0 →
      negativeGradientFlow (perturb f h s₀) hf' σ x ∉ tsupport (h i))
    (hspan : LinearMap.range ((((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf hh hc T) (x, s₀)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))).comp L) : V →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s₀) (perturbedFlow f h hf hh hc T (x, s₀)).1) = ⊤) :
    LinearMap.range ((((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
          ((fderiv ℝ (perturbedFlow f h hf hh hc (T + t)) (x, s₀)).comp
            (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))).comp L) : V →ₗ[ℝ] E) ⊔
        (ℝ ∙ ∇ (perturb f h s₀) (perturbedFlow f h hf hh hc (T + t) (x, s₀)).1) = ⊤ := by
  have hgs : ContDiff ℝ 2 (perturb f h s₀) := contDiff_perturb hfs hh s₀
  have hd : Differentiable ℝ f := hfs.differentiable (by norm_num)
  have hΦ : ∀ τ, (perturbedFlow f h hf hh hc τ (x, s₀)).1 =
      negativeGradientFlow (perturb f h s₀) hf' τ x := fun τ ↦ by
    rw [perturbedFlow_apply_of_norm_le hd hf hh hc hs₀.le hf']
  rw [hΦ] at hspan ⊢
  set φ := negativeGradientFlow (perturb f h s₀) hf'
  obtain ⟨A, hA⟩ := φ.isInvertible_fderiv (t := t) (x := φ T x)
    (differentiable_negativeGradientFlow_apply _ hf' hgs _ _)
    (differentiable_negativeGradientFlow_apply _ hf' hgs _ _)
  -- The parameter derivative at `T + t` is that at `T` followed by `Dφ_t(φ_T x)`.
  have hX : (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
        ((fderiv ℝ (perturbedFlow f h hf hh hc (T + t)) (x, s₀)).comp
          (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))).comp L) =
      (fderiv ℝ (φ t) (φ T x)).comp (((ContinuousLinearMap.fst ℝ E (EuclideanSpace ℝ ι)).comp
        ((fderiv ℝ (perturbedFlow f h hf hh hc T) (x, s₀)).comp
          (ContinuousLinearMap.inr ℝ E (EuclideanSpace ℝ ι)))).comp L) := by
    ext v
    simpa using fst_fderiv_perturbedFlow_add_apply hfs hf hh hc hs₀ hf' x (L v) ht
      fun σ hσ i hi ↦ he σ hσ v i hi
  have hgrad : φ (T + t) x = φ t (φ T x) := by rw [add_comm, Flow.map_add]
  have hv : (ℝ ∙ ∇ (perturb f h s₀) (φ (T + t) x)) =
      (ℝ ∙ ∇ (perturb f h s₀) (φ T x)).map (fderiv ℝ (φ t) (φ T x) : E →ₗ[ℝ] E) := by
    rw [Submodule.map_span, Set.image_singleton, ContinuousLinearMap.coe_coe, hgrad,
      fderiv_negativeGradientFlow_apply_gradient _ hf' hgs]
  rw [hX, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hv, ← Submodule.map_sup,
    hspan, Submodule.map_top, LinearMap.range_eq_top, ContinuousLinearMap.coe_coe, ← hA]
  exact A.surjective

/-- **Orbits stay in an open set under small perturbations, uniformly on compact sets.** If the
negative-gradient flow of `f` carries every pair `(t, x)` of a compact set `S` of times and points
into an open set `U`, then for all sufficiently small `s` so does the negative-gradient flow of
`perturb f h s`. -/
theorem exists_pos_forall_negativeGradientFlow_perturb_mem (hd : Differentiable ℝ f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) {S : Set (ℝ × E)} (hS : IsCompact S) {U : Set E}
    (hU : IsOpen U) (hSU : ∀ z ∈ S, negativeGradientFlow f hf z.1 z.2 ∈ U) :
    ∃ δ > 0, ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      ∀ z ∈ S, negativeGradientFlow (perturb f h s) hf' z.1 z.2 ∈ U := by
  set Φ := perturbedFlow f h hf hh hc
  have hcont : Continuous fun w : EuclideanSpace ℝ ι × (ℝ × E) ↦ (Φ w.2.1 (w.2.2, w.1)).1 :=
    continuous_fst.comp (Φ.continuous (continuous_fst.comp continuous_snd)
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst))
  have hev : ∀ᶠ s in 𝓝 (0 : EuclideanSpace ℝ ι), ∀ z ∈ S, (Φ z.1 (z.2, s)).1 ∈ U :=
    hS.eventually_forall_of_forall_eventually fun z hz ↦
      hcont.continuousAt.eventually (hU.mem_nhds (by
        simp only [Φ, perturbedFlow_apply_zero]
        exact hSU z hz))
  obtain ⟨ε, hε, hεS⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε 1, lt_min hε one_pos, fun s hs K' hf' z hz ↦ ?_⟩
  have hsε : dist s 0 < ε := by
    simpa only [dist_zero_right] using hs.trans_le (min_le_left _ _)
  have h1 := hεS hsε z hz
  rwa [perturbedFlow_apply_of_norm_le hd hf hh hc
    (hs.le.trans (min_le_right _ _)) hf'] at h1

/-- **Time-`T` images stay in an open set under small perturbations.** If the negative-gradient
flow of `f` maps a compact set `C` at time `T` into an open set `U`, then for all sufficiently small
`s` so does the negative-gradient flow of `perturb f h s`. -/
theorem exists_pos_forall_mapsTo_negativeGradientFlow_perturb (hd : Differentiable ℝ f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) {C U : Set E} (hC : IsCompact C) (hU : IsOpen U) {T : ℝ}
    (hT : MapsTo (negativeGradientFlow f hf T) C U) :
    ∃ δ > 0, ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))),
      MapsTo (negativeGradientFlow (perturb f h s) hf' T) C U := by
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_forall_negativeGradientFlow_perturb_mem hd hf hh hc
    (isCompact_singleton.prod hC) hU (S := {T} ×ˢ C) fun z hz ↦ by
      rw [mem_singleton_iff.1 (mem_prod.1 hz).1]
      exact hT (mem_prod.1 hz).2
  exact ⟨δ, hδ, fun s hs K' hf' x hx ↦
    hmem s hs hf' (T, x) (mk_mem_prod (mem_singleton T) hx)⟩

/-- **Orbits stay below a level after the time `T`, for small parameters.** If the flow of `f`
carries a compact set `C` at the time `T` below the level `c₁`, then for small parameters the flow
of the perturbation keeps the points of `C` below `c₁` (for `f`) at every time after `T`. -/
theorem exists_pos_forall_value_negativeGradientFlow_perturb_lt (hd : Differentiable ℝ f)
    (hf : LipschitzWith K (∇ f)) (hh : ∀ i, ContDiff ℝ 2 (h i))
    (hc : ∀ i, HasCompactSupport (h i)) {C : Set E} (hC : IsCompact C) {T c₁ : ℝ}
    (hT : ∀ x ∈ C, f (negativeGradientFlow f hf T x) < c₁) :
    ∃ δ > 0, ∀ s : EuclideanSpace ℝ ι, ‖s‖ < δ → ∀ ⦃K' : ℝ≥0⦄
      (hf' : LipschitzWith K' (∇ (perturb f h s))), ∀ x ∈ C, ∀ σ, T ≤ σ →
        f (negativeGradientFlow (perturb f h s) hf' σ x) < c₁ := by
  obtain rfl | hne := C.eq_empty_or_nonempty
  · exact ⟨1, one_pos, fun s _ K' hf' x hx ↦ absurd hx (notMem_empty x)⟩
  -- The largest value `m < c₁` of `f` on the time-`T` image of `C`, and a margin `η`.
  have hK : IsCompact (negativeGradientFlow f hf T '' C) :=
    hC.image ((negativeGradientFlow f hf).continuous_toFun T)
  obtain ⟨_, ⟨y, hyC, rfl⟩, hmax⟩ := hK.exists_isMaxOn (hne.image _) hd.continuous.continuousOn
  set m := f (negativeGradientFlow f hf T y)
  set η := (c₁ - m) / 4
  have hmc : m < c₁ := hT y hyC
  have hηd : c₁ - m = 4 * η := by simp only [η]; ring
  have hη : 0 < η := by linarith
  obtain ⟨δ', hδ', hM⟩ := exists_pos_forall_abs_perturb_sub_le (f := f)
    (fun i ↦ (hh i).continuous) hc hη
  obtain ⟨δ, hδ, hmaps⟩ := exists_pos_forall_mapsTo_negativeGradientFlow_perturb hd hf hh hc hC
    (hd.continuous.isOpen_preimage _ isOpen_Iio) (U := f ⁻¹' Iio (m + η)) (T := T)
    fun x hx ↦ by
      have h1 : f (negativeGradientFlow f hf T x) ≤ m := hmax (mem_image_of_mem _ hx)
      simp only [mem_preimage, mem_Iio]
      linarith
  refine ⟨min δ δ', lt_min hδ hδ', fun s hs K' hf' x hx σ hσ ↦ ?_⟩
  have h1 := hmaps s (hs.trans_le (min_le_left _ _)) hf' hx
  have h2 : perturb f h s (negativeGradientFlow (perturb f h s) hf' σ x) ≤
      perturb f h s (negativeGradientFlow (perturb f h s) hf' T x) :=
    negativeGradientFlow_orbit_antitone _ hf' x hσ
  have hs' : ‖s‖ < δ' := hs.trans_le (min_le_right _ _)
  have h3 := hM s hs' (negativeGradientFlow (perturb f h s) hf' σ x)
  have h4 := hM s hs' (negativeGradientFlow (perturb f h s) hf' T x)
  rw [abs_le] at h3 h4
  simp only [mem_preimage, mem_Iio] at h1
  linarith


end ParameterDerivative

end TauCeti
