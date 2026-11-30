/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.Mixed
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Changes of tube chart in the mixed semiclassical Sobolev norms

Let `E` be a finite-dimensional real inner product space, `V` a subspace of `E`, playing the role
of the normal directions of a tube, and `h > 0` a length scale. The mixed semiclassical Sobolev
norm `‖f‖_{j,h,V}` (`Submodule.mixedSemiclassicalSobolevNorm`) weights each normal derivative by
`h`, leaves the horizontal derivatives unweighted and normalizes the volume by `h^(dim V)`. This
file proves that it is stable under changes of tube chart **with constants independent of `h`**,
provided the chart is controlled in the rescaled normal coordinate.

The normal dilation `N_h = Submodule.normalDilation V h` reads a field in the rescaled normal
coordinate `w = y / h`, and the mixed norm at scale `h` is the unscaled mixed norm of `f ∘ N_h`
(`Submodule.mixedSemiclassicalSobolevNorm_eq_comp_normalDilation`). A chart `Φ : E → E` read in
that coordinate is a map `Φ'` with `Φ ∘ N_h = N_h ∘ Φ'`, that is `Φ' = N_h⁻¹ ∘ Φ ∘ N_h`. If on an
open set `U` the map `Φ'` is a change of variables of order `j` with derivatives of orders `1`
through `j` bounded by `L` and Jacobian determinant at least `c > 0`
(`TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ' L c`; the Jacobian determinant of `Φ'` at `x` is that
of `Φ` at `N_h x`), and if `f ∘ Φ` is supported in `N_h '' U`, then `f ∘ Φ` is of class `Cʲ`
(`Submodule.contDiff_comp_of_tsupport_subset_normalDilation_image`), its mixed derivatives through
total order `j` are square integrable, and

`‖f ∘ Φ‖_{j,h,V} ≤ (j + 1) K 2ʲ ‖f‖_{j,h,V}`,

where `K = TauCeti.Wkp.compLBound 2 j L c` depends only on `j`, `L` and `c`
(`Submodule.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le`). When the
hypotheses hold on all of `E`, no support condition is needed
(`Submodule.mixedSemiclassicalSobolevNorm_comp_le`), and if `Φ` has a right inverse controlled in
the same way, the two norms are equivalent
(`Submodule.mixedSemiclassicalSobolevNorm_le_mul_mixedSemiclassicalSobolevNorm_comp`).

**Tube charts.** The fields of Taubes's tube norms live on the inner disc bundle `|w| ≤ 2R` in
the rescaled coordinate, that is in the tube `‖P_V x‖ ≤ 2Rh`. A change of tube chart that
reparametrizes the base and changes the linear frame of the normal fibres,
`x ↦ φ (P_{Vᗮ} x) + A (P_{Vᗮ} x) (P_V x)` with `φ` valued in `Vᗮ` and each `A p` preserving `V`,
commutes with every normal dilation (`Submodule.normalDilation_add_apply_starProjection`), so it is
its own chart in the rescaled coordinate, `Φ' = Φ`. Its derivatives are bounded on each tube
`‖P_V x‖ < R'` when those of `φ` and `A` are, though not on all of `E`, since the derivative of
`A (P_{Vᗮ} x) (P_V x)` along the base grows with `P_V x`. With `U` such a tube, the local estimate
compares the mixed norms of fields supported in the tube `‖P_V x‖ < R' h`, uniformly in `h`
(`memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le_of_fiberwise_linear`).

The proof reduces to the change of variables at scale one. In the rescaled coordinate the field
`(f ∘ Φ) ∘ N_h` agrees on `U` with `(f ∘ N_h) ∘ Φ'` and vanishes near every point outside `U`,
so each of its derivatives is the derivative of `(f ∘ N_h) ∘ Φ'` on `U` and zero elsewhere. The
weighted Faà di Bruno estimate in `L²(U)`
(`TauCeti.Wkp.IsChangeOfVariables.ofReal_pow_mul_eLpNorm_iteratedFDeriv_comp_le_of_le`) bounds
these by the Sobolev norm of `f ∘ N_h` at scale one, which is at most `2ʲ ‖f‖_{j,h,V}`
(`Submodule.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le`), and the
Sobolev norm of `(f ∘ Φ) ∘ N_h` controls `‖f ∘ Φ‖_{j,h,V}` with the factor `j + 1`
(`Submodule.memLp_mixedIteratedFDeriv_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation`).

## Main results

* `Submodule.contDiff_comp_of_tsupport_subset_normalDilation_image`: the pulled-back field is of
  class `Cʲ`.
* `Submodule.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le`: the change
  of tube chart for fields supported in the dilated image of the chart domain, uniformly in `h`.
* `memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le_of_fiberwise_linear`:
  the change of a fibrewise linear tube chart, for fields supported in the dilated image of the
  chart domain.
* `Submodule.mixedSemiclassicalSobolevNorm_comp_le`: the change of tube chart for a chart
  controlled in the rescaled coordinate on all of `E`.
* `Submodule.mixedSemiclassicalSobolevNorm_le_mul_mixedSemiclassicalSobolevNorm_comp`: the
  equivalence of the mixed norms under a change of tube chart with a controlled right inverse.

## References

* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
* C. H. Taubes, *Seiberg–Witten and Gromov invariants for symplectic 4-manifolds*, First
  International Press Lecture Series 2 (2000).
-/

public section

open MeasureTheory Module Function TopologicalSpace Filter Topology
open scoped ENNReal

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (V : Submodule ℝ E)
  [V.HasOrthogonalProjection]
  {j : ℕ} {h L c : ℝ} {f : E → F} {Φ Φ' : E → E} {U : Opens E}

omit [NormedSpace ℝ F] in
/-- If `f ∘ Φ` is supported in `N_h '' U`, its normally dilated field is supported in `U`. -/
private theorem tsupport_comp_normalDilation_subset (hh : h ≠ 0)
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U) :
    tsupport ((f ∘ Φ) ∘ V.normalDilation h) ⊆ U := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ :=
    hsupp (tsupport_comp_subset_preimage _ (V.normalDilation h).continuous hx)
  have hxy : y = x := (V.normalDilationEquiv hh).injective (by
    rwa [V.coeFn_normalDilationEquiv hh])
  exact hxy ▸ hy

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- On `U`, the normally dilated field of `f ∘ Φ` is `f ∘ N_h` read through the chart `Φ'`. -/
private theorem comp_normalDilation_eventuallyEq
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x)) {x : E}
    (hx : x ∈ U) :
    (f ∘ Φ) ∘ V.normalDilation h =ᶠ[𝓝 x] (f ∘ V.normalDilation h) ∘ Φ' := by
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  simp only [comp_apply, hconj y hy]

/-- The normally dilated field of `f ∘ Φ` is of class `Cʲ`: on `U` it is `(f ∘ N_h) ∘ Φ'`, and
it vanishes near every point outside `U`. -/
private theorem contDiff_comp_comp_normalDilation (hf : ContDiff ℝ j f) (hh : h ≠ 0)
    (hΦ' : ContDiffOn ℝ j Φ' U)
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U) :
    ContDiff ℝ j ((f ∘ Φ) ∘ V.normalDilation h) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ U
  · exact (((hf.comp (V.normalDilation h).contDiff).comp_contDiffOn hΦ').contDiffAt
      (U.isOpen.mem_nhds hx)).congr_of_eventuallyEq (V.comp_normalDilation_eventuallyEq hconj hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1
      fun hx' ↦ hx (V.tsupport_comp_normalDilation_subset hh hsupp hx'))

/-- **Pullbacks along tube charts of supported fields are `Cʲ`.** Let `h ≠ 0`, let `f` be of
class `Cʲ`, and let `Φ'` be of class `Cʲ` on an open set `U` with `Φ (N_h x) = N_h (Φ' x)` for
`x ∈ U`, where `N_h = normalDilation V h`. If `f ∘ Φ` is supported in `N_h '' U`, then `f ∘ Φ` is
of class `Cʲ`. -/
theorem contDiff_comp_of_tsupport_subset_normalDilation_image (hf : ContDiff ℝ j f) (hh : h ≠ 0)
    (hΦ' : ContDiffOn ℝ j Φ' U)
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U) :
    ContDiff ℝ j (f ∘ Φ) :=
  (V.normalDilationEquiv hh).contDiff_comp_iff.1 (by
    rw [V.coeFn_normalDilationEquiv hh]
    exact V.contDiff_comp_comp_normalDilation hf hh hΦ' hconj hsupp)

/-- The dilated image of the whole space is the whole space. -/
theorem normalDilation_image_top (hh : h ≠ 0) :
    V.normalDilation h '' (⊤ : Opens E) = Set.univ :=
  Set.eq_univ_of_forall fun y ↦
    ⟨V.normalDilation h⁻¹ y, by simp, V.normalDilation_normalDilation_inv hh y⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Each derivative of order `n ≤ j` of the dilated field `(f ∘ Φ) ∘ N_h` is square integrable,
with `‖Dⁿ ((f ∘ Φ) ∘ N_h)‖₂ ≤ max 1 L ^ n #{ordered partitions of n} c^(-1/2) ‖f ∘ N_h‖_{j,1}`: the
derivative vanishes off `U` and agrees on `U` with that of `(f ∘ N_h) ∘ Φ'`, which the change of
variables along `Φ'` bounds. -/
private theorem memLp_iteratedFDeriv_comp_comp_normalDilation_and_lpNorm_le
    (hf : ContDiff ℝ j f) (hgm : ∀ n ≤ j, MemLp (iteratedFDeriv ℝ n (f ∘ V.normalDilation h)) 2)
    (hh : h ≠ 0) (hΦ' : TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ' L c)
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U) {n : ℕ} (hn : n ≤ j) :
    MemLp (iteratedFDeriv ℝ n ((f ∘ Φ) ∘ V.normalDilation h)) 2 ∧
      lpNorm (iteratedFDeriv ℝ n ((f ∘ Φ) ∘ V.normalDilation h)) 2 volume ≤
        max 1 L ^ n * Fintype.card (OrderedFinpartition n) * c⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal *
          TauCeti.semiclassicalSobolevNorm j 1 (f ∘ V.normalDilation h) := by
  have hc := hΦ'.pos
  set g := f ∘ V.normalDilation h
  set M := TauCeti.semiclassicalSobolevNorm j 1 g with hM
  have hM0 : 0 ≤ M := TauCeti.semiclassicalSobolevNorm_nonneg j zero_le_one g
  have hu := V.contDiff_comp_comp_normalDilation hf hh hΦ'.contDiffOn hconj hsupp
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ n ((f ∘ Φ) ∘ V.normalDilation h)) volume :=
    (hu.continuous_iteratedFDeriv (by exact_mod_cast hn)).aestronglyMeasurable
  -- The derivative vanishes off `U` and agrees on `U` with that of `g ∘ Φ'`.
  have heq : eLpNorm (iteratedFDeriv ℝ n ((f ∘ Φ) ∘ V.normalDilation h)) 2 volume =
      eLpNorm (iteratedFDeriv ℝ n (g ∘ Φ')) 2 (volume.restrict U) := by
    rw [← eLpNorm_restrict_eq_of_support_subset hmeas
      ((support_iteratedFDeriv_subset n).trans (V.tsupport_comp_normalDilation_subset hh hsupp))]
    refine eLpNorm_congr_ae ((ae_restrict_iff' U.isOpen.measurableSet).2
      (.of_forall fun x hx ↦ ?_))
    exact ((V.comp_normalDilation_eventuallyEq hconj hx).iteratedFDeriv ℝ n).eq_of_nhds
  have hle := (hΦ'.mono (Nat.zero_le j)).ofReal_pow_mul_eLpNorm_iteratedFDeriv_comp_le_of_le
    (mu := volume) (p := 2) (M := M) hΦ'.contDiffOn zero_le_one
    (fun i hi1 hij x hx ↦ by simpa using hΦ'.norm_iteratedFDeriv_le i hi1 hij x hx)
    (hf.comp (V.normalDilation h).contDiff).contDiffOn hn
    (fun i hi ↦ by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact hgm i (hi.trans hn))
    (fun i hi ↦ by
      rw [Opens.coe_top, Measure.restrict_univ, one_pow, one_mul, hM,
        TauCeti.semiclassicalSobolevNorm_one]
      exact Finset.single_le_sum (f := fun i ↦ lpNorm (iteratedFDeriv ℝ i g) 2 volume)
        (fun i _ ↦ lpNorm_nonneg) (Finset.mem_range.2 (Nat.lt_succ_of_le (hi.trans hn))))
  rw [one_pow, ENNReal.ofReal_one, one_mul, ← heq] at hle
  have hmem : MemLp (iteratedFDeriv ℝ n ((f ∘ Φ) ∘ V.normalDilation h)) 2 :=
    memLp_iff.2 (hle.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hmem, ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hM0) hle⟩

/-- **Change of tube chart in the mixed norm, for fields supported in the chart domain.** Let
`h > 0` and `N_h = normalDilation V h`. Let `Φ'`, the chart `Φ` read in the rescaled normal
coordinate (`Φ (N_h x) = N_h (Φ' x)` for `x ∈ U`), be a change of variables of order `j` on the
open set `U`, with derivatives of orders `1` through `j` bounded by `L` and Jacobian determinant
at least `c > 0`. For `f` of class `Cʲ` whose mixed derivatives through total order `j` are square
integrable, if `f ∘ Φ` is supported in `N_h '' U`, then the mixed derivatives of `f ∘ Φ` through
total order `j` are square integrable and `‖f ∘ Φ‖_{j,h,V} ≤ (j + 1) K 2ʲ ‖f‖_{j,h,V}` with
`K = TauCeti.Wkp.compLBound 2 j L c`, a constant depending only on `j`, `L` and `c`, not on
`h`. -/
theorem memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le
    (hf : ContDiff ℝ j f) (hfm : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2)
    (hh : 0 < h) (hΦ' : TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ' L c)
    (hconj : ∀ x ∈ U, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U) :
    (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a (f ∘ Φ)) 2) ∧
      V.mixedSemiclassicalSobolevNorm j h (f ∘ Φ) ≤
        (j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j *
          V.mixedSemiclassicalSobolevNorm j h f := by
  obtain ⟨hgm, hgle⟩ :=
    V.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le hf hfm hh
  have key (n : ℕ) (hn : n ≤ j) :=
    V.memLp_iteratedFDeriv_comp_comp_normalDilation_and_lpNorm_le hf hgm hh.ne' hΦ' hconj hsupp hn
  -- Summing over the orders gives the constant `compLBound 2 j L c`.
  have hsum : TauCeti.semiclassicalSobolevNorm j 1 ((f ∘ Φ) ∘ V.normalDilation h) ≤
      TauCeti.Wkp.compLBound 2 j L c *
        TauCeti.semiclassicalSobolevNorm j 1 (f ∘ V.normalDilation h) := by
    rw [TauCeti.semiclassicalSobolevNorm_one j ((f ∘ Φ) ∘ V.normalDilation h),
      TauCeti.Wkp.compLBound_def, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun n hn ↦
      (key n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).2.trans_eq (by ring)
  obtain ⟨hmixed, hnorm⟩ :=
    V.memLp_mixedIteratedFDeriv_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation hh
      fun n hn ↦ (key n hn).1
  refine ⟨hmixed, hnorm.trans ?_⟩
  calc ((j : ℝ) + 1) * TauCeti.semiclassicalSobolevNorm j 1 ((f ∘ Φ) ∘ V.normalDilation h)
      ≤ (j + 1) * (TauCeti.Wkp.compLBound 2 j L c * (2 ^ j * V.mixedSemiclassicalSobolevNorm j h f))
        := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left hgle
          (TauCeti.Wkp.compLBound_nonneg 2 j L hΦ'.pos))
    _ = _ := by ring

/-- **Change of a fibrewise linear tube chart in the mixed norm.** Let `φ` take values in `Vᗮ`,
let each `A p` be a linear map preserving `V`, and let `Φ x = φ (P_{Vᗮ} x) + A (P_{Vᗮ} x) (P_V x)`,
a change of tube chart that reparametrizes the base and changes the linear frame of the normal
fibres. Such a chart commutes with the normal dilations, so it is its own chart in the rescaled
normal coordinate. If `Φ` is a change of variables of order `j` on the open set `U`, with
derivatives of orders `1` through `j` bounded by `L` and Jacobian determinant at least `c > 0`,
then for `h > 0` and `f` of class `Cʲ` whose mixed derivatives through total order `j` are square
integrable, with `f ∘ Φ` supported in `N_h '' U`,
`‖f ∘ Φ‖_{j,h,V} ≤ (j + 1) K 2ʲ ‖f‖_{j,h,V}` with `K = TauCeti.Wkp.compLBound 2 j L c`. For `U`
the tube `‖P_V x‖ < R`, the constant does not depend on `h`, while the fields are supported in the
thin tube `‖P_V x‖ < R h`, and the mixed derivatives of `f ∘ Φ` through total order `j` are
square integrable. -/
theorem memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le_of_fiberwise_linear
    {φ : E → E}
    {A : E → E →L[ℝ] E} (hφ : ∀ p, φ p ∈ Vᗮ) (hA : ∀ p, ∀ q ∈ V, A p q ∈ V)
    (hΦ : ∀ x, Φ x = φ (Vᗮ.starProjection x) + A (Vᗮ.starProjection x) (V.starProjection x))
    (hf : ContDiff ℝ j f) (hfm : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2)
    (hh : 0 < h) (hΦU : TauCeti.Wkp.IsChangeOfVariables j U ⊤ Φ L c)
    (hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' U) :
    (∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a (f ∘ Φ)) 2) ∧
      V.mixedSemiclassicalSobolevNorm j h (f ∘ Φ) ≤
        (j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j *
          V.mixedSemiclassicalSobolevNorm j h f :=
  V.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le hf hfm hh hΦU
    (fun x _ ↦ by rw [hΦ, hΦ, V.normalDilation_add_apply_starProjection hφ hA]) hsupp

/-- **Change of tube chart in the mixed norm.** Let `h > 0` and `N_h = normalDilation V h`, and
let `Φ'`, the chart `Φ` read in the rescaled normal coordinate (`Φ ∘ N_h = N_h ∘ Φ'`), be a
change of variables of order `j` of the whole space, with derivatives of orders `1` through `j`
bounded by `L` and Jacobian determinant at least `c > 0`. For `f` of class `Cʲ` whose mixed
derivatives through total order `j` are square integrable,
`‖f ∘ Φ‖_{j,h,V} ≤ (j + 1) K 2ʲ ‖f‖_{j,h,V}` with `K = TauCeti.Wkp.compLBound 2 j L c`,
uniformly in `h`. -/
theorem mixedSemiclassicalSobolevNorm_comp_le (hf : ContDiff ℝ j f)
    (hfm : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2) (hh : 0 < h)
    (hΦ' : TauCeti.Wkp.IsChangeOfVariables j ⊤ ⊤ Φ' L c)
    (hconj : ∀ x, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x)) :
    V.mixedSemiclassicalSobolevNorm j h (f ∘ Φ) ≤
      (j + 1) * TauCeti.Wkp.compLBound 2 j L c * 2 ^ j * V.mixedSemiclassicalSobolevNorm j h f :=
  (V.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le hf hfm hh hΦ'
    (fun x _ ↦ hconj x) ((Set.subset_univ _).trans (V.normalDilation_image_top hh.ne').superset)).2

/-- **Equivalence of the mixed norms under a change of tube chart.** If `Φ` is a chart as in
`Submodule.mixedSemiclassicalSobolevNorm_comp_le`, read in the rescaled normal coordinate as
`Φ'`, and `Ψ` is a right inverse of `Φ` (`Φ (Ψ y) = y`) read in that coordinate as a change of
variables `Ψ'` of the whole space with constants `L'` and `c'`, then
`‖f‖_{j,h,V} ≤ (j + 1) K' 2ʲ ‖f ∘ Φ‖_{j,h,V}` with `K' = TauCeti.Wkp.compLBound 2 j L' c'`.
Together with `Submodule.mixedSemiclassicalSobolevNorm_comp_le`, the mixed norms of `f` and
`f ∘ Φ` are equivalent with constants independent of `h`. -/
theorem mixedSemiclassicalSobolevNorm_le_mul_mixedSemiclassicalSobolevNorm_comp {Ψ Ψ' : E → E}
    {L' c' : ℝ} (hf : ContDiff ℝ j f)
    (hfm : ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a f) 2) (hh : 0 < h)
    (hΦ' : TauCeti.Wkp.IsChangeOfVariables j ⊤ ⊤ Φ' L c)
    (hconj : ∀ x, Φ (V.normalDilation h x) = V.normalDilation h (Φ' x))
    (hΨ' : TauCeti.Wkp.IsChangeOfVariables j ⊤ ⊤ Ψ' L' c')
    (hconj' : ∀ x, Ψ (V.normalDilation h x) = V.normalDilation h (Ψ' x))
    (hΦΨ : RightInverse Ψ Φ) :
    V.mixedSemiclassicalSobolevNorm j h f ≤
      (j + 1) * TauCeti.Wkp.compLBound 2 j L' c' * 2 ^ j *
        V.mixedSemiclassicalSobolevNorm j h (f ∘ Φ) := by
  have hfΦ : (f ∘ Φ) ∘ Ψ = f := funext fun y ↦ congrArg f (hΦΨ y)
  have hsupp : tsupport (f ∘ Φ) ⊆ V.normalDilation h '' (⊤ : Opens E) :=
    (Set.subset_univ _).trans (V.normalDilation_image_top hh.ne').superset
  have hle := V.mixedSemiclassicalSobolevNorm_comp_le
    (V.contDiff_comp_of_tsupport_subset_normalDilation_image hf hh.ne' hΦ'.contDiffOn
      (fun x _ ↦ hconj x) hsupp)
    (V.memLp_mixedIteratedFDeriv_comp_and_mixedSemiclassicalSobolevNorm_comp_le hf hfm hh hΦ'
      (fun x _ ↦ hconj x) hsupp).1 hh hΨ' hconj'
  rwa [hfΦ] at hle

end Submodule
