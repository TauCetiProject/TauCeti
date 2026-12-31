/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StrongType
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.ChangeOfVariables
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Doubling
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Commutator
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Hormander

/-!
# Calderón–Zygmund operators on a finite-dimensional inner product space

The Calderón–Zygmund theorems
(`ContinuousLinearMap.mul_volume_lt_enorm_le_of_setLIntegral_compl_closedBall_le`,
`TauCeti.exists_eLpNorm_le_of_setLIntegral_compl_closedBall_le`) are stated on
`ℝⁿ = ι → ℝ` with the sup distance, because the Calderón–Zygmund decomposition runs on dyadic
cubes. The singular integral kernels of analysis, such as the second derivatives `D²Gₙ (x - y)` of
the Newtonian kernel, are instead estimated in the Euclidean distance. This file states the
theorems on a finite-dimensional real inner product space `V` of dimension `n`, with its
Lebesgue measure `volume`.

Let `T` be a bounded linear operator on `L²(V)` given off the support of its argument by a kernel
`K`: if `b ∈ L²` vanishes off a compact set `s`, then `T b x = ∫ K x y (b y) dy` for almost every
`x ∉ s`. Let `K` be a **standard kernel**: for some `δ > 0` it satisfies the size estimate and the
smoothness estimate

`‖K x y‖ ≤ C₀ ‖x - y‖ ^ (-n)` for `x ≠ y`, and
`‖K x y - K x y'‖ ≤ C ‖y - y'‖ ^ δ ‖x - y'‖ ^ (-(n + δ))` whenever `‖x - y'‖ > 2 ‖y - y'‖`.

Then `T` is of weak type `(1, 1)`
(`ContinuousLinearMap.exists_mul_volume_lt_enorm_le_of_norm_sub_le_mul_rpow`). If moreover the
adjoint `T†` has a standard kernel, then for every `1 < p < ∞` there is a constant `C` with
`‖T f‖_p ≤ C ‖f‖_p` for every `f ∈ L²`
(`ContinuousLinearMap.exists_eLpNorm_le_of_norm_sub_le_mul_rpow`).

An orthonormal basis `b` identifies `ι → ℝ` with `V` through `x ↦ ∑ xᵢ bᵢ`, preserving Lebesgue
measure, and precomposition with it conjugates `T` to an operator on `L²(ι → ℝ)` whose kernel is
`K` in coordinates. Since `‖x‖_∞ ≤ ‖∑ xᵢ bᵢ‖ ≤ √n ‖x‖_∞`, the coordinate kernel satisfies the
smoothness estimate for the sup distance only when `dist x y' > 2 √n dist y y'`, and the size
estimate extends it to `dist x y' > 2 dist y y'`
(`TauCeti.norm_sub_le_mul_rpow_of_norm_le_mul_rpow`). The kernel representation is assumed off
compact sets, rather than off balls of `V`, because a sup-distance ball of `ι → ℝ` is a cube of `V`.

Kernels that are not standard, such as the kernels of the Fourier multipliers of the
Mihlin–Hörmander theorem, often satisfy only **Hörmander's condition**

`∫_{‖x - y'‖ > 2 ‖y - y'‖} ‖K x y - K x y'‖ dx ≤ B` for all `y`, `y'`.

Without a size estimate, the region `‖x - y'‖ > 2 ‖y - y'‖` cannot be enlarged, so this is used
with the cancellation condition in coordinates for the dilation factor `2 √n`: the complement of
the sup-distance ball of radius `2 √n r` around the centre of a cube of `V` lies in the region of
Hörmander's condition for every point of the cube. The resulting weak type `(1, 1)` and strong
type `(p, p)` bounds (`TauCeti.exists_mul_volume_lt_enorm_le_of_hormander`,
`TauCeti.exists_eLpNorm_le_of_hormander`) have constants depending only on `n`, `p`,
`B` and a bound for `‖T‖`, so they hold uniformly over families of operators.

The same change of coordinates carries the **Coifman–Rochberg–Weiss theorem**
(`TauCeti.exists_eLpNorm_smul_sub_le_of_norm_sub_le_mul_rpow`) to `V`. Let `T` be given by a kernel
`K` on every ball on which its argument vanishes, let `K` satisfy the size estimate and the
smoothness estimate in its first variable, and let `T` be bounded in the `Lˢ` and `Lᵖ` norms for
some `1 ≤ s < p`. For `b : V → ℝ` with `‖b‖_{BMO} ≤ M`, the BMO seminorm being taken over Euclidean
balls, the commutator `[b, T] f = b T f - T (b f)` then satisfies `‖[b, T] f‖_p ≤ C M ‖f‖_p`
(`TauCeti.exists_eLpNorm_smul_sub_le_of_norm_le_mul_rpow`), extends to a bounded operator on `Lᵖ` of
norm at most `C M` (`TauCeti.exists_continuousLinearMap_apply_ae_eq_smul_sub_of_norm_le_mul_rpow`),
and on a ball `B(x₀, r)` it is controlled by the VMO modulus of `b` at the scale `r`
(`TauCeti.exists_eLpNorm_restrict_ball_smul_sub_le_of_norm_le_mul_rpow_of_vmoModulus_le`). The
constant `C` depends only on `n`, `s`, `p`, `δ` and the constants of the hypotheses, so these bounds
hold uniformly over families of operators. In coordinates the multiplier becomes `b ∘ e`, whose BMO
seminorm and VMO modulus over cubes are at most `2 √nⁿ` times those of `b` over Euclidean balls of
`√n` times the radius (`LipschitzWith.bmoSeminorm_comp_le_of_map_le`), and a cube of `V` on which
the argument of `T` vanishes is a countable union of Euclidean balls, on each of which `K`
represents `T`.

## Main declarations

* `ContinuousLinearMap.exists_mul_volume_lt_enorm_le_of_norm_sub_le_mul_rpow`: an operator on
  `L²(V)` with a standard kernel is of weak type `(1, 1)`.
* `ContinuousLinearMap.exists_eLpNorm_le_of_norm_sub_le_mul_rpow`: an operator on `L²(V)` such that
  both it and its adjoint have standard kernels is bounded in the `Lᵖ` norm for `1 < p < ∞`.
* `TauCeti.exists_mul_volume_lt_enorm_le_of_hormander`: operators on `L²(V)` with
  kernels satisfying Hörmander's condition are of weak type `(1, 1)`, uniformly.
* `TauCeti.exists_eLpNorm_le_of_hormander`: operators on `L²(V)` such that both they
  and their adjoints have kernels satisfying Hörmander's condition are bounded in the `Lᵖ` norm
  for `1 < p < ∞`, uniformly.
* `TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le`: a kernel dominated by the differences of a
  translation-invariant kernel `K (x - y)` inherits Hörmander's condition from `K`.
* `TauCeti.exists_eLpNorm_smul_sub_le_of_norm_le_mul_rpow`: the
  Coifman–Rochberg–Weiss theorem `‖[b, T] f‖_p ≤ C ‖b‖_{BMO} ‖f‖_p` on `V`, uniformly.
* `TauCeti.exists_continuousLinearMap_apply_ae_eq_smul_sub_of_norm_le_mul_rpow`:
  `[b, T]` extends uniquely to a bounded operator on `Lᵖ(V)` of norm `O(‖b‖_{BMO})`.
* `TauCeti.exists_eLpNorm_restrict_ball_smul_sub_le_of_norm_le_mul_rpow_of_vmoModulus_le`: the
  small-radius commutator estimate on `V`.

## References

* E. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter II, §2.
* L. Grafakos, *Classical Fourier Analysis*, Sections 5.3 and 5.4.
* L. Hörmander, *Estimates for translation invariant operators in Lᵖ spaces*, Acta Math. **104**
  (1960), 93–140.
* R. R. Coifman, R. Rochberg, G. Weiss, *Factorization theorems for Hardy spaces in several
  variables*, Ann. of Math. **103** (1976), 611–635.
-/

public section

namespace ContinuousLinearMap

open MeasureTheory Metric Set TauCeti WithLp
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V]

section Coordinates

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)

/-- The coordinate map `x ↦ ∑ xᵢ bᵢ` of an orthonormal basis, as a measurable equivalence. -/
private noncomputable def coord : (ι → ℝ) ≃ᵐ V :=
  (MeasurableEquiv.toLp 2 (ι → ℝ)).trans b.measurableEquiv.symm

private theorem coord_apply (x : ι → ℝ) : coord b x = b.repr.symm (toLp 2 x) := rfl

private theorem continuous_coord : Continuous (coord b) :=
  b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 _)

/-- The coordinate map does not decrease distances, measured in the sup distance on `ι → ℝ`. -/
private theorem dist_le_dist_coord (x x' : ι → ℝ) : dist x x' ≤ dist (coord b x) (coord b x') := by
  rw [coord_apply, coord_apply, LinearIsometryEquiv.dist_map]
  simpa using (PiLp.lipschitzWith_ofLp 2 (fun _ : ι => ℝ)).dist_le_mul (toLp 2 x) (toLp 2 x')

/-- The coordinate map increases distances by at most the factor `√n`. -/
private theorem dist_coord_le (x x' : ι → ℝ) :
    dist (coord b x) (coord b x') ≤ NNReal.sqrt (Fintype.card ι) * dist x x' := by
  rw [coord_apply, coord_apply, LinearIsometryEquiv.dist_map]
  have h := (PiLp.lipschitzWith_toLp 2 (fun _ : ι => ℝ)).dist_le_mul x x'
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
  rwa [NNReal.sqrt_eq_rpow]

/-- The square root `√n` of the dimension of a nonzero coordinate space is at least `1`. -/
private theorem one_le_sqrt_card [Nonempty ι] : 1 ≤ NNReal.sqrt (Fintype.card ι) :=
  NNReal.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)

/-- **A standard kernel in coordinates.** If `k` satisfies the size and smoothness estimates on
`V`, then `k` in coordinates satisfies the smoothness estimate for the sup distance on `ι → ℝ`,
with the constant `C √n ^ δ + 2 C₀ (2 √n) ^ (n + δ)`. -/
private theorem norm_coord_sub_le [Nonempty ι] {G : Type*} [SeminormedAddGroup G]
    {k : V → V → G} {C₀ C : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : ∀ x y, x ≠ y → ‖k x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ)))
    (hk : ∀ x y y', 2 * dist y y' < dist x y' →
      ‖k x y - k x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(Fintype.card ι + δ))))
    {x y y' : ι → ℝ} (h : 2 * dist y y' < dist x y') :
    ‖k (coord b x) (coord b y) - k (coord b x) (coord b y')‖ ≤
      (C * NNReal.sqrt (Fintype.card ι) ^ δ +
          2 * C₀ * (2 * NNReal.sqrt (Fintype.card ι)) ^ (Fintype.card ι + δ) : ℝ≥0) *
        (dist y y' ^ δ * dist x y' ^ (-(Fintype.card ι + δ))) := by
  set e := coord b
  set n : ℝ := (Fintype.card ι : ℝ)
  set L := NNReal.sqrt (Fintype.card ι)
  have hL : 1 ≤ L := one_le_sqrt_card
  -- Euclidean distances dominate sup distances, so the size estimate holds in coordinates.
  have hsize' : ∀ x y, 0 < dist x y → ‖k (e x) (e y)‖ ≤ C₀ * dist x y ^ (-n) := fun x y hxy => by
    have h := dist_le_dist_coord b x y
    refine (hsize _ _ (dist_pos.1 (hxy.trans_le h))).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hxy h (by simp [n]))
      C₀.coe_nonneg
  -- Euclidean distances are at most `√n` times sup distances, so the smoothness estimate holds
  -- in coordinates for the factor `2 √n`.
  have hsmooth : ∀ x y y', (2 * L : ℝ≥0) * dist y y' < dist x y' →
      ‖k (e x) (e y) - k (e x) (e y')‖ ≤
        (C * L ^ δ : ℝ≥0) * (dist y y' ^ δ * dist x y' ^ (-(n + δ))) := by
    intro x y y' h
    have h₁ : dist (e y) (e y') ≤ L * dist y y' := dist_coord_le b y y'
    have h₂ : dist x y' ≤ dist (e x) (e y') := dist_le_dist_coord b x y'
    have hxy' : 0 < dist x y' := lt_of_le_of_lt (by positivity) h
    push_cast at h ⊢
    refine (hk _ _ _ (by linarith)).trans ?_
    have h₃ : dist (e y) (e y') ^ δ ≤ (L : ℝ) ^ δ * dist y y' ^ δ := by
      rw [← Real.mul_rpow L.coe_nonneg dist_nonneg]
      exact Real.rpow_le_rpow dist_nonneg h₁ hδ
    have h₄ : dist (e x) (e y') ^ (-(n + δ)) ≤ dist x y' ^ (-(n + δ)) :=
      Real.rpow_le_rpow_of_nonpos hxy' h₂ (by simp only [n]; linarith)
    calc (C : ℝ) * (dist (e y) (e y') ^ δ * dist (e x) (e y') ^ (-(n + δ)))
        ≤ C * ((L ^ δ * dist y y' ^ δ) * dist x y' ^ (-(n + δ))) := by gcongr
      _ = C * L ^ δ * (dist y y' ^ δ * dist x y' ^ (-(n + δ))) := by ring
  exact norm_sub_le_mul_rpow_of_norm_le_mul_rpow (K := fun x y => k (e x) (e y))
    (by positivity) (by positivity) (le_mul_of_one_le_right zero_le_two hL) hsize' hsmooth h

/-- **The smoothness estimate in the first variable, in coordinates.** If `k` satisfies the size
estimate and the smoothness estimate in its first variable on `V`, then `k` in coordinates
satisfies the smoothness estimate in its first variable for the sup distance on `ι → ℝ`, with the
constant of `norm_coord_sub_le`. -/
private theorem norm_coord_sub_coord_le [Nonempty ι] {G : Type*} [SeminormedAddGroup G]
    {k : V → V → G} {C₀ C : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : ∀ x y, x ≠ y → ‖k x y‖ ≤ C₀ * dist x y ^ (-(Fintype.card ι : ℝ)))
    (hk : ∀ x x' y, 2 * dist x x' < dist y x' →
      ‖k x y - k x' y‖ ≤ C * (dist x x' ^ δ * dist y x' ^ (-(Fintype.card ι + δ))))
    {x x' y : ι → ℝ} (h : 2 * dist x x' < dist y x') :
    ‖k (coord b x) (coord b y) - k (coord b x') (coord b y)‖ ≤
      (C * NNReal.sqrt (Fintype.card ι) ^ δ +
          2 * C₀ * (2 * NNReal.sqrt (Fintype.card ι)) ^ (Fintype.card ι + δ) : ℝ≥0) *
        (dist x x' ^ δ * dist y x' ^ (-(Fintype.card ι + δ))) :=
  norm_coord_sub_le b (k := fun x y => k y x) hδ
    (fun x y hxy => by simpa only [dist_comm] using hsize y x hxy.symm)
    (fun x y y' h => hk y y' x h) h

private theorem lipschitzWith_coord :
    LipschitzWith (NNReal.sqrt (Fintype.card ι)) (coord b) :=
  LipschitzWith.of_dist_le_mul (dist_coord_le b)

/-- The coordinate map carries the sup-distance ball `B(e⁻¹ x₀, r)` onto a set containing the
Euclidean ball `B(x₀, r)`. -/
private theorem preimage_ball_subset_ball_coord_symm (x₀ : V) (r : ℝ) :
    coord b ⁻¹' ball x₀ r ⊆ ball ((coord b).symm x₀) r := fun z hz => by
  have h := dist_le_dist_coord b z ((coord b).symm x₀)
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact mem_ball.2 (h.trans_lt hz)

variable [FiniteDimensional ℝ V]

private theorem measurePreserving_coord : MeasurePreserving (coord b) :=
  b.measurePreserving_measurableEquiv.symm.comp (PiLp.volume_preserving_toLp ι)

/-- Precomposition with the coordinate map, as an isometric equivalence of `L²` spaces. -/
private noncomputable def lpCoord (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E 2 (volume : Measure V) ≃ₗᵢ[ℝ] Lp E 2 (volume : Measure (ι → ℝ)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_coord b)
    (measurePreserving_coord b).symm (.of_forall fun v => (coord b).apply_symm_apply v)

private theorem coeFn_lpCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Lp E 2 (volume : Measure V)) : lpCoord b E f =ᵐ[volume] f ∘ coord b :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ..

private theorem coeFn_lpCoord_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Lp E 2 (volume : Measure (ι → ℝ))) :
    (lpCoord b E).symm f =ᵐ[volume] f ∘ (coord b).symm :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ..

private theorem eLpNorm_lpCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Lp E 2 (volume : Measure V)) (p : ℝ≥0∞) :
    eLpNorm (lpCoord b E f) p volume = eLpNorm f p volume :=
  (eLpNorm_congr_ae (coeFn_lpCoord b f)).trans
    (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) (measurePreserving_coord b))

/-- The Euclidean ball `B(e c, √n s)` has measure at most `√nⁿ` times that of the sup-distance
ball `B(c, s)`, since its preimage under the coordinate map lies in the sup-distance ball
`B(c, √n s)`. -/
private theorem volume_ball_coord_le [Nonempty ι] (c : ι → ℝ) (s : ℝ) :
    volume (ball (coord b c) (NNReal.sqrt (Fintype.card ι) * s)) ≤
      ((NNReal.sqrt (Fintype.card ι) ^ Fintype.card ι : ℝ≥0) : ℝ≥0∞) * volume (ball c s) := by
  have hL : 0 < (NNReal.sqrt (Fintype.card ι) : ℝ) :=
    NNReal.coe_pos.2 (zero_lt_one.trans_le one_le_sqrt_card)
  rw [← (measurePreserving_coord b).measure_preimage measurableSet_ball.nullMeasurableSet]
  calc volume (coord b ⁻¹' ball (coord b c) (NNReal.sqrt (Fintype.card ι) * s))
      ≤ volume (ball c (NNReal.sqrt (Fintype.card ι) * s)) :=
        measure_mono fun z hz => (dist_le_dist_coord b z c).trans_lt hz
    _ = _ := by
        rw [Measure.addHaar_ball_mul_of_pos _ _ hL, Measure.addHaar_ball_center volume c,
          Module.finrank_fintype_fun_eq_card, ENNReal.ofReal_pow NNReal.zero_le_coe,
          ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]

/-- Mean oscillation in coordinates: `η_{f ∘ e}(r) ≤ 2 √nⁿ η_f(√n r)`. -/
private theorem vmoModulus_comp_coord_le [Nonempty ι] {f : V → ℝ}
    (hf : AEStronglyMeasurable f volume) (r : ℝ) :
    vmoModulus (f ∘ coord b) volume r ≤
      2 * ((NNReal.sqrt (Fintype.card ι) ^ Fintype.card ι : ℝ≥0) : ℝ≥0∞) *
        vmoModulus f volume (NNReal.sqrt (Fintype.card ι) * r) := by
  have hL : NNReal.sqrt (Fintype.card ι) ≠ 0 := (zero_lt_one.trans_le one_le_sqrt_card).ne'
  simpa using (lipschitzWith_coord b).vmoModulus_comp_le_of_map_le (K := 1) hL
    (by rw [(measurePreserving_coord b).map_eq, one_smul])
    (fun c s _ => volume_ball_coord_le b c s) hf r

/-- The BMO seminorm in coordinates: `‖f ∘ e‖_{BMO} ≤ 2 √nⁿ ‖f‖_{BMO}`. -/
private theorem bmoSeminorm_comp_coord_le [Nonempty ι] {f : V → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    bmoSeminorm (f ∘ coord b) volume ≤
      2 * ((NNReal.sqrt (Fintype.card ι) ^ Fintype.card ι : ℝ≥0) : ℝ≥0∞) *
        bmoSeminorm f volume := by
  have hL : NNReal.sqrt (Fintype.card ι) ≠ 0 := (zero_lt_one.trans_le one_le_sqrt_card).ne'
  simpa using (lipschitzWith_coord b).bmoSeminorm_comp_le_of_map_le (K := 1) hL
    (by rw [(measurePreserving_coord b).map_eq, one_smul])
    (fun c s _ => volume_ball_coord_le b c s) hf

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An operator on `L²(V)` in coordinates, as an operator on `L²(ι → ℝ)`. -/
private noncomputable def coordConj
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) :
    Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] Lp F 2 (volume : Measure (ι → ℝ)) :=
  (lpCoord b F : Lp F 2 (volume : Measure V) →L[ℝ] _) ∘L T ∘L
    ((lpCoord b E).symm : Lp E 2 (volume : Measure (ι → ℝ)) →L[ℝ] _)

private theorem coordConj_apply
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
    (f : Lp E 2 (volume : Measure (ι → ℝ))) :
    coordConj b T f = lpCoord b F (T ((lpCoord b E).symm f)) := rfl

private theorem coordConj_lpCoord
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
    (f : Lp E 2 (volume : Measure V)) :
    coordConj b T (lpCoord b E f) = lpCoord b F (T f) := by
  rw [coordConj_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem adjoint_coordConj {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp K 2 (volume : Measure V)) :
    adjoint (coordConj b T) = coordConj b (adjoint T) := by
  simp only [coordConj, adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, comp_assoc]

/-- **The kernel representation on a set in coordinates.** If `T` is given by the kernel `k`
almost everywhere on `W` for the argument `f ∘ e⁻¹`, then `T` in coordinates is given by `k` in
coordinates almost everywhere on `e⁻¹ W`. -/
private theorem coordConj_ae_eq_integral_of_mem
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) {k : V → V → E →L[ℝ] F}
    (f : Lp E 2 (volume : Measure (ι → ℝ))) {W : Set V}
    (hW : ∀ᵐ v, v ∈ W → T ((lpCoord b E).symm f) v = ∫ z, k v z ((lpCoord b E).symm f z)) :
    ∀ᵐ x, coord b x ∈ W → coordConj b T f x = ∫ z, k (coord b x) (coord b z) (f z) := by
  set e := coord b
  have he := measurePreserving_coord b
  set g := (lpCoord b E).symm f
  have hge : g ∘ e =ᵐ[volume] f := by
    filter_upwards [he.quasiMeasurePreserving.ae_eq_comp (coeFn_lpCoord_symm b f)] with x hx
    simpa using hx
  filter_upwards [coeFn_lpCoord b (T g), he.quasiMeasurePreserving.ae hW] with x hx hrepx hxW
  rw [coordConj_apply, hx, Function.comp_apply, hrepx hxW,
    ← he.integral_comp' (fun z => k (e x) z (g z))]
  exact integral_congr_ae (hge.mono fun z hz => congrArg (k (e x) (e z)) hz)

/-- **The kernel representation in coordinates.** If `T` is given by the kernel `k` off compact
sets, then `T` in coordinates is given by `k` in coordinates off sup-distance balls. -/
private theorem coordConj_ae_eq_integral
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) {k : V → V → E →L[ℝ] F}
    (hrep : ∀ (f : Lp E 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, k x z (f z))
    (f : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (r : ℝ)
    (hf : ∀ᵐ x, x ∉ closedBall y r → f x = 0) :
    ∀ᵐ x, x ∉ closedBall y r → coordConj b T f x = ∫ z, k (coord b x) (coord b z) (f z) := by
  set e := coord b
  have he := measurePreserving_coord b
  set g := (lpCoord b E).symm f
  -- `g = f ∘ e⁻¹` vanishes off the compact image of the ball.
  have hs : IsCompact (e '' closedBall y r) :=
    (isCompact_closedBall y r).image (continuous_coord b)
  have hgs : ∀ᵐ v, v ∉ e '' closedBall y r → g v = 0 := by
    filter_upwards [coeFn_lpCoord_symm b f, he.symm.quasiMeasurePreserving.ae hf] with v hv hv' hvs
    rw [hv]
    exact hv' fun hmem => hvs ⟨e.symm v, hmem, e.apply_symm_apply v⟩
  filter_upwards [coordConj_ae_eq_integral_of_mem b T f (W := (e '' closedBall y r)ᶜ)
    (hrep g _ hs hgs)] with x hx hxr
  exact hx fun ⟨z, hz, hzx⟩ => hxr (e.injective hzx ▸ hz)

/-- Conjugating by the coordinate map preserves the operator norm. -/
private theorem enorm_coordConj
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) :
    ‖coordConj b T‖ₑ = ‖T‖ₑ := by
  simp only [coordConj, eNorm_eq_nnNorm, opNNNorm_linearIsometryEquiv_comp]
  exact congrArg _ (opNNNorm_comp_linearIsometryEquiv T (lpCoord b E).symm)

/-- A weak type `(1, 1)` bound for `T` in coordinates is a weak type `(1, 1)` bound for `T`, with
the same constant. -/
private theorem mul_volume_lt_enorm_le_of_coordConj
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) {A : ℝ≥0∞}
    (hA : ∀ (f : Lp E 2 (volume : Measure (ι → ℝ))) (t : ℝ≥0∞),
      t * volume {x | t < ‖coordConj b T f x‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ)
    (f : Lp E 2 (volume : Measure V)) (t : ℝ≥0∞) :
    t * volume {x | t < ‖T f x‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ := by
  have he := measurePreserving_coord b
  have h := hA (lpCoord b E f) t
  -- Transfer the level set of `T' (f ∘ e) = (T f) ∘ e` and the `L¹` norm of `f ∘ e` back to `V`.
  have hS : MeasurableSet {v | t < ‖T f v‖ₑ} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (T f)).eNorm
  have hlevel : volume {x | t < ‖coordConj b T (lpCoord b E f) x‖ₑ} =
      volume {v | t < ‖T f v‖ₑ} := by
    rw [← he.measure_preimage hS.nullMeasurableSet]
    refine measure_congr ?_
    filter_upwards [coeFn_lpCoord b (T f)] with x hx
    simp only [coordConj_lpCoord, hx, Function.comp_apply, mem_ofPred_eq, mem_preimage]
  have hnorm : ∫⁻ x, ‖lpCoord b E f x‖ₑ = ∫⁻ v, ‖f v‖ₑ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), eLpNorm_lpCoord]
  rwa [hlevel, hnorm] at h

/-- **The kernel representation on balls in coordinates.** If `T` is given by the kernel `k` on
every ball on which its argument vanishes, then `T` in coordinates is given by `k` in coordinates
on every sup-distance ball on which its argument vanishes. The image `U` of such a ball is the
union of the Euclidean balls contained in it. -/
private theorem coordConj_ae_eq_integral_of_ball
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) {k : V → V → E →L[ℝ] F}
    (hrep : ∀ (f : Lp E 2 (volume : Measure V)) (y : V) (ρ : ℝ),
      (∀ᵐ z, z ∈ ball y ρ → f z = 0) → ∀ᵐ x, x ∈ ball y ρ → T f x = ∫ z, k x z (f z))
    (f : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (ρ : ℝ)
    (hf : ∀ᵐ z, z ∈ ball y ρ → f z = 0) :
    ∀ᵐ x, x ∈ ball y ρ → coordConj b T f x = ∫ z, k (coord b x) (coord b z) (f z) := by
  set e := coord b
  have he := measurePreserving_coord b
  set g := (lpCoord b E).symm f
  set U : Set V := e.symm ⁻¹' ball y ρ
  -- Every point of `U` is the centre of a Euclidean ball contained in `U`.
  have hball : ∀ v ∈ U, ∃ r, 0 < r ∧ ball v r ⊆ U := fun v hv => by
    refine ⟨ρ - dist (e.symm v) y, sub_pos.2 (mem_ball.1 (mem_preimage.1 hv)), fun w hw => ?_⟩
    have h₁ := dist_le_dist_coord b (e.symm w) (e.symm v)
    simp only [e, MeasurableEquiv.apply_symm_apply] at h₁
    refine mem_preimage.2 (mem_ball.2 ?_)
    linarith [dist_triangle (e.symm w) (e.symm v) y, mem_ball.1 hw]
  -- `g = f ∘ e⁻¹` vanishes on `U`, so `T g` is given by `k` on each of these balls, and hence on
  -- their union `U`.
  have hgU : ∀ᵐ v, v ∈ U → g v = 0 := by
    filter_upwards [coeFn_lpCoord_symm b f, he.symm.quasiMeasurePreserving.ae hf] with v hv hv' hvU
    rw [hv]
    exact hv' hvU
  have hTU : ∀ᵐ v, v ∈ U → T g v = ∫ z, k v z (g z) := by
    rw [← ae_restrict_iff' (e.symm.measurable measurableSet_ball)]
    refine ae_restrict_of_subset_iUnion_isOpen
      (t := fun c : {c : V × ℝ // ball c.1 c.2 ⊆ U} => ball c.val.1 c.val.2)
      (fun _ => isOpen_ball) (fun v hv => ?_) fun c => (ae_restrict_iff' measurableSet_ball).2
        (hrep g c.val.1 c.val.2 (hgU.mono fun v hv hvc => hv (c.property hvc)))
    obtain ⟨r, hr, hrU⟩ := hball v hv
    exact mem_iUnion.2 ⟨⟨(v, r), hrU⟩, mem_ball_self hr⟩
  filter_upwards [coordConj_ae_eq_integral_of_mem b T f hTU] with x hx hxr
  exact hx (mem_preimage.2 (by simpa only [e, MeasurableEquiv.symm_apply_apply] using hxr))

/-- A bound `‖T h‖_q ≤ B ‖h‖_q` for `T` on `L²(V)` holds for `T` in coordinates, with the same
constant. -/
private theorem eLpNorm_coordConj_le
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) {q B : ℝ≥0∞}
    (hT : ∀ h : Lp E 2 (volume : Measure V), eLpNorm (T h) q volume ≤ B * eLpNorm h q volume)
    (h : Lp E 2 (volume : Measure (ι → ℝ))) :
    eLpNorm (coordConj b T h) q volume ≤ B * eLpNorm h q volume := by
  have := hT ((lpCoord b E).symm h)
  rwa [← eLpNorm_lpCoord b (T _), ← eLpNorm_lpCoord b ((lpCoord b E).symm h),
    LinearIsometryEquiv.apply_symm_apply] at this

/-- **The hypotheses of the commutator theorems in coordinates.** Let `T` be given on balls by a
kernel `k` with the size estimate and the smoothness estimate in its first variable, and bounded in
the `Lˢ` and `Lᵖ` norms. Then `T` in coordinates is given on sup-distance balls by `k` in
coordinates, which is measurable in its second variable and satisfies the smoothness estimate in its
first variable for the sup distance, and `T` in coordinates has the same `Lˢ` and `Lᵖ` bounds. -/
private theorem coordConj_commutator_hyps [Nonempty ι]
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) {k : V → V → E →L[ℝ] F}
    (hkm : ∀ x, AEStronglyMeasurable (k x) volume) {C₀ C : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : ∀ x y, x ≠ y → ‖k x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ)))
    (hk : ∀ x x' y, 2 * dist x x' < dist y x' →
      ‖k x y - k x' y‖ ≤ C * (dist x x' ^ δ * dist y x' ^ (-(Module.finrank ℝ V + δ))))
    (hrep : ∀ (h : Lp E 2 (volume : Measure V)) (y : V) (ρ : ℝ),
      (∀ᵐ z, z ∈ ball y ρ → h z = 0) → ∀ᵐ x, x ∈ ball y ρ → T h x = ∫ z, k x z (h z))
    {s p : ℝ≥0∞} {A Aₚ : ℝ≥0}
    (hTs : ∀ h : Lp E 2 (volume : Measure V), eLpNorm (T h) s volume ≤ A * eLpNorm h s volume)
    (hTp : ∀ h : Lp E 2 (volume : Measure V), eLpNorm (T h) p volume ≤ Aₚ * eLpNorm h p volume) :
    (∀ x, AEStronglyMeasurable (fun y => k (coord b x) (coord b y)) volume) ∧
    (∀ x x' y, 2 * dist x x' < dist y x' →
      ‖k (coord b x) (coord b y) - k (coord b x') (coord b y)‖ ≤
        (C * NNReal.sqrt (Fintype.card ι) ^ δ +
            2 * C₀ * (2 * NNReal.sqrt (Fintype.card ι)) ^ (Fintype.card ι + δ) : ℝ≥0) *
          (dist x x' ^ δ * dist y x' ^ (-(Fintype.card ι + δ)))) ∧
    (∀ (h : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (ρ : ℝ),
      (∀ᵐ z, z ∈ ball y ρ → h z = 0) →
        ∀ᵐ x, x ∈ ball y ρ → coordConj b T h x = ∫ z, k (coord b x) (coord b z) (h z)) ∧
    (∀ h, eLpNorm (coordConj b T h) s volume ≤ A * eLpNorm h s volume) ∧
    (∀ h, eLpNorm (coordConj b T h) p volume ≤ Aₚ * eLpNorm h p volume) := by
  rw [Module.finrank_eq_card_basis b.toBasis] at hsize hk
  exact ⟨fun x => (hkm (coord b x)).comp_measurePreserving (measurePreserving_coord b),
    fun x x' y hxy => norm_coord_sub_coord_le b hδ hsize hk hxy,
    coordConj_ae_eq_integral_of_ball b T hrep, eLpNorm_coordConj_le b T hTs,
    eLpNorm_coordConj_le b T hTp⟩

/-- If `g = β f` on `V`, then `g = (β ∘ e) f` in coordinates. -/
private theorem coeFn_lpCoord_ae_eq_smul {β : V → ℝ} {f g : Lp E 2 (volume : Measure V)}
    (hg : g =ᵐ[volume] fun y => β y • f y) :
    lpCoord b E g =ᵐ[volume] fun y => (β ∘ coord b) y • lpCoord b E f y := by
  filter_upwards [coeFn_lpCoord b g, coeFn_lpCoord b f,
    (measurePreserving_coord b).quasiMeasurePreserving.ae hg] with y h₁ h₂ h₃
  rw [h₁, h₂]
  exact h₃

/-- The commutator `[β, T]` in coordinates is the commutator on `V` read in coordinates. -/
private theorem smul_coordConj_sub_ae_eq
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) (β : V → ℝ)
    (f g : Lp E 2 (volume : Measure V)) :
    (fun y => (β ∘ coord b) y • coordConj b T (lpCoord b E f) y -
        coordConj b T (lpCoord b E g) y) =ᵐ[volume]
      (fun v => β v • T f v - T g v) ∘ coord b := by
  filter_upwards [coeFn_lpCoord b (T f), coeFn_lpCoord b (T g)] with y h₁ h₂
  simp only [coordConj_lpCoord, h₁, h₂, Function.comp_apply]

/-- A function vanishing off the ball `B(x₀, r)` vanishes in coordinates off the sup-distance ball
`B(e⁻¹ x₀, r)`. -/
private theorem lpCoord_ae_eq_zero_of_ball {f : Lp E 2 (volume : Measure V)} {x₀ : V} {r : ℝ}
    (hf : ∀ᵐ y, y ∉ ball x₀ r → f y = 0) :
    ∀ᵐ y, y ∉ ball ((coord b).symm x₀) r → lpCoord b E f y = 0 := by
  filter_upwards [coeFn_lpCoord b f, (measurePreserving_coord b).quasiMeasurePreserving.ae hf]
    with y h₁ h₂ hy
  rw [h₁]
  exact h₂ fun hmem => hy (preimage_ball_subset_ball_coord_symm b x₀ r hmem)

/-- The `Lᵖ` norm of the commutator `[β, T] f` on the ball `B(x₀, r)` is at most that of the
commutator in coordinates on the sup-distance ball `B(e⁻¹ x₀, r)`. -/
private theorem eLpNorm_restrict_ball_smul_sub_le_coordConj
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) {β : V → ℝ}
    (hβ : AEStronglyMeasurable β volume) (f g : Lp E 2 (volume : Measure V)) (x₀ : V) (r : ℝ)
    (q : ℝ≥0∞) :
    eLpNorm (fun y => β y • T f y - T g y) q (volume.restrict (ball x₀ r)) ≤
      eLpNorm (fun y => (β ∘ coord b) y • coordConj b T (lpCoord b E f) y -
        coordConj b T (lpCoord b E g) y) q (volume.restrict (ball ((coord b).symm x₀) r)) := by
  have he := measurePreserving_coord b
  have hm : AEStronglyMeasurable (fun y => β y • T f y - T g y) volume :=
    (hβ.smul (Lp.aestronglyMeasurable _)).sub (Lp.aestronglyMeasurable _)
  rw [eLpNorm_congr_ae ((smul_coordConj_sub_ae_eq b T β f g).filter_mono ae_restrict_le),
    ← eLpNorm_comp_measurePreserving hm.restrict (he.restrict_preimage measurableSet_ball)]
  exact eLpNorm_mono_measure _
    (Measure.restrict_mono (preimage_ball_subset_ball_coord_symm b x₀ r) le_rfl)

variable [CompleteSpace E]

/-- **The cancellation condition in coordinates.** If `T` has a standard kernel on `V`, the
operator `T` in coordinates satisfies the cancellation condition of the Calderón–Zygmund theorem
on `ι → ℝ` with a finite constant. -/
private theorem exists_cancellation
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
    {k : V → V → E →L[ℝ] F} (hkm : StronglyMeasurable (Function.uncurry k)) {C₀ C : ℝ≥0}
    {δ : ℝ} (hδ : 0 < δ)
    (hsize : ∀ x y, x ≠ y → ‖k x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ)))
    (hk : ∀ x y y', 2 * dist y y' < dist x y' →
      ‖k x y - k x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ))))
    (hrep : ∀ (f : Lp E 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, k x z (f z)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ (f : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (r : ℝ),
      (∀ᵐ x, x ∉ closedBall y r → f x = 0) → ∫ x, f x = 0 →
        ∫⁻ x in (closedBall y (2 * r))ᶜ, ‖coordConj b T f x‖ₑ ≤ B * ∫⁻ x, ‖f x‖ₑ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- In dimension zero, a function of mean zero is zero, so the condition is vacuous.
    classical
    refine ⟨0, ENNReal.zero_ne_top, fun f y r _ hmean => ?_⟩
    have h0 := integral_dirac (fun x => (f : (ι → ℝ) → E) x) isEmptyElim
    rw [← Measure.volume_pi_eq_dirac, hmean] at h0
    have hf : f = 0 := Lp.ext <| by
      filter_upwards [Lp.coeFn_zero E 2 (volume : Measure (ι → ℝ))] with x hx
      rw [hx, Subsingleton.elim x isEmptyElim]
      exact h0.symm
    subst hf
    simp
  have hn : Module.finrank ℝ V = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis
  rw [hn] at hsize hk
  have he := measurePreserving_coord b
  refine ⟨_, ?_, setLIntegral_compl_closedBall_enorm_apply_le_of_hormander (coordConj b T)
    (K := fun x y => k (coord b x) (coord b y))
    (hkm.comp_measurable (he.measurable.prodMap he.measurable))
    (fun y y' => setLIntegral_enorm_sub_le_of_norm_sub_le_mul_rpow_pi
      (K := fun x y => k (coord b x) (coord b y)) hδ fun x => norm_coord_sub_le b hδ.le hsize hk)
    (coordConj_ae_eq_integral b T hrep)⟩
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

/-- **Hörmander's condition in coordinates.** If `T` is given off compact sets by a kernel `k`
satisfying Hörmander's condition for the distance of `V`, then `T` in coordinates satisfies the
cancellation condition of the Calderón–Zygmund theorem on `ι → ℝ` with dilation factor `2 √n` and
the same constant. A sup-distance ball of radius `r` lies in the Euclidean ball of radius `√n r`
with the same centre, and the complement of the sup-distance ball of radius `2 √n r` lies in the
complement of the Euclidean ball of radius `2 √n r`, where Hörmander's condition applies. -/
private theorem setLIntegral_compl_closedBall_enorm_coordConj_le_of_hormander
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
    {k : V → V → E →L[ℝ] F} (hkm : StronglyMeasurable (Function.uncurry k)) {B : ℝ≥0∞}
    (hB : ∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖k x y - k x y'‖ₑ ≤ B)
    (hrep : ∀ (f : Lp E 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, k x z (f z))
    (f : Lp E 2 (volume : Measure (ι → ℝ))) (y : ι → ℝ) (r : ℝ)
    (hf : ∀ᵐ x, x ∉ closedBall y r → f x = 0) (hmean : ∫ x, f x = 0) :
    ∫⁻ x in (closedBall y (2 * NNReal.sqrt (Fintype.card ι) * r))ᶜ, ‖coordConj b T f x‖ₑ ≤
      B * ∫⁻ x, ‖f x‖ₑ := by
  set e := coord b
  set L : ℝ := (NNReal.sqrt (Fintype.card ι) : ℝ)
  have he := measurePreserving_coord b
  set g := (lpCoord b E).symm f
  have hge : g ∘ e =ᵐ[volume] f := by
    filter_upwards [he.quasiMeasurePreserving.ae_eq_comp (coeFn_lpCoord_symm b f)] with x hx
    simpa using hx
  -- `g = f ∘ e⁻¹` vanishes off the Euclidean ball of radius `√n r`, and has integral zero.
  have hgs : ∀ᵐ v, v ∉ closedBall (e y) (L * r) → g v = 0 := by
    filter_upwards [coeFn_lpCoord_symm b f, he.symm.quasiMeasurePreserving.ae hf]
      with v hv hv' hvs
    rw [hv]
    refine hv' fun hmem => hvs ?_
    rw [mem_closedBall] at hmem ⊢
    calc dist v (e y) = dist (e (e.symm v)) (e y) := by rw [e.apply_symm_apply]
      _ ≤ L * dist (e.symm v) y := dist_coord_le b _ _
      _ ≤ L * r := by gcongr
  have hg : Integrable g :=
    (Lp.memLp g).integrable_of_ae_notMem_eq_zero one_le_two measure_closedBall_lt_top.ne hgs
  have hgmean : ∫ v, g v = 0 := by
    rw [← he.integral_comp' (fun v => g v), ← hmean]
    exact integral_congr_ae hge
  have hcanc := TauCeti.setLIntegral_compl_closedBall_enorm_le_of_hormander hkm hB hg hgs hgmean
    (hrep g _ (isCompact_closedBall _ _) hgs)
  -- Transfer back to coordinates, where `T` in coordinates is `(T g) ∘ e`.
  have hsub : (closedBall y (2 * L * r))ᶜ ⊆ e ⁻¹' (closedBall (e y) (2 * (L * r)))ᶜ :=
    fun x hx hx' => hx <| by
      rw [mem_closedBall, ← mul_assoc] at hx'
      exact (dist_le_dist_coord b x y).trans hx'
  calc ∫⁻ x in (closedBall y (2 * L * r))ᶜ, ‖coordConj b T f x‖ₑ
      ≤ ∫⁻ x in e ⁻¹' (closedBall (e y) (2 * (L * r)))ᶜ, ‖coordConj b T f x‖ₑ :=
        lintegral_mono_set hsub
    _ = ∫⁻ x in e ⁻¹' (closedBall (e y) (2 * (L * r)))ᶜ, ‖T g (e x)‖ₑ := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [coeFn_lpCoord b (T g)] with x hx
        rw [coordConj_apply, hx, Function.comp_apply]
    _ = ∫⁻ v in (closedBall (e y) (2 * (L * r)))ᶜ, ‖T g v‖ₑ :=
        he.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun v => ‖T g v‖ₑ) _
    _ ≤ B * ∫⁻ v, ‖g v‖ₑ := hcanc
    _ = B * ∫⁻ x, ‖f x‖ₑ := by
        rw [← he.lintegral_comp_emb e.measurableEmbedding]
        exact congrArg _ (lintegral_congr_ae (hge.mono fun x hx => congrArg eNorm hx))

end Coordinates

variable [FiniteDimensional ℝ V]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Calderón–Zygmund theorem on an inner product space**, weak type `(1, 1)`. Let `V` be a
finite-dimensional real inner product space of dimension `n`, and let `T` be a bounded linear
operator on `L²(V)` such that `T f x = ∫ K x y (f y) dy` for almost every `x` off any compact set
outside which `f` vanishes, where for some `δ > 0` the kernel `K` satisfies the size and smoothness
estimates

`‖K x y‖ ≤ C₀ ‖x - y‖ ^ (-n)` for `x ≠ y`, and
`‖K x y - K x y'‖ ≤ C ‖y - y'‖ ^ δ ‖x - y'‖ ^ (-(n + δ))` whenever `‖x - y'‖ > 2 ‖y - y'‖`.

Then there is a constant `A` with `t · |{‖T f‖ > t}| ≤ A ‖f‖₁` for every `f ∈ L²` and every `t`. -/
theorem exists_mul_volume_lt_enorm_le_of_norm_sub_le_mul_rpow
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
    {k : V → V → E →L[ℝ] F} (hkm : StronglyMeasurable (Function.uncurry k)) {C₀ C : ℝ≥0}
    {δ : ℝ} (hδ : 0 < δ)
    (hsize : ∀ x y, x ≠ y → ‖k x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ)))
    (hk : ∀ x y y', 2 * dist y y' < dist x y' →
      ‖k x y - k x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ))))
    (hrep : ∀ (f : Lp E 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, k x z (f z)) :
    ∃ A : ℝ≥0, ∀ (f : Lp E 2 (volume : Measure V)) (t : ℝ≥0∞),
      t * volume {x | t < ‖T f x‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ := by
  set b := stdOrthonormalBasis ℝ V
  obtain ⟨B, hB, hT⟩ := exists_cancellation b T hkm hδ hsize hk hrep
  refine ⟨(2 ^ Fintype.card (Fin (Module.finrank ℝ V)) * (4 * ‖coordConj b T‖ₑ ^ 2) +
    ENNReal.ofReal 2 ^ Fintype.card (Fin (Module.finrank ℝ V)) + 4 * B).toNNReal, ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  exact mul_volume_lt_enorm_le_of_coordConj b T
    (mul_volume_lt_enorm_le_of_setLIntegral_compl_closedBall_le (coordConj b T) hT)

/-- **The Calderón–Zygmund theorem on an inner product space under Hörmander's condition**, weak
type `(1, 1)`, with a constant depending only on the data. Let `V` be a finite-dimensional real
inner product space of dimension `n`, and let `M` and `B` be finite. There is a constant `A`
with the following property. Let `T` be a bounded linear operator on `L²(V)` with `‖T‖ ≤ M`, such
that `T f x = ∫ k x y (f y) dy` for almost every `x` off any compact set outside which `f` vanishes,
where the kernel `k` satisfies **Hörmander's condition**

`∫_{‖x - y'‖ > 2 ‖y - y'‖} ‖k x y - k x y'‖ dx ≤ B` for all `y`, `y'`.

Then `t · |{‖T f‖ > t}| ≤ A ‖f‖₁` for every `f ∈ L²` and every `t`. One can take
`A = 4 · 2ⁿ M² + (2 √n)ⁿ + 4 B`. -/
theorem _root_.TauCeti.exists_mul_volume_lt_enorm_le_of_hormander {M B : ℝ≥0∞}
    (hM : M ≠ ∞) (hB : B ≠ ∞) :
    ∃ A : ℝ≥0, ∀ (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
      (k : V → V → E →L[ℝ] F), ‖T‖ₑ ≤ M → StronglyMeasurable (Function.uncurry k) →
      (∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖k x y - k x y'‖ₑ ≤ B) →
      (∀ (f : Lp E 2 (volume : Measure V)) (s : Set V), IsCompact s →
        (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, k x z (f z)) →
      ∀ (f : Lp E 2 (volume : Measure V)) (t : ℝ≥0∞),
        t * volume {x | t < ‖T f x‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ := by
  set b := stdOrthonormalBasis ℝ V
  refine ⟨(2 ^ Fintype.card (Fin (Module.finrank ℝ V)) * (4 * M ^ 2) +
    ENNReal.ofReal (2 * NNReal.sqrt (Fintype.card (Fin (Module.finrank ℝ V)))) ^
      Fintype.card (Fin (Module.finrank ℝ V)) + 4 * B).toNNReal,
    fun T k hTM hkm hk hrep f t => ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness)]
  refine mul_volume_lt_enorm_le_of_coordConj b T (fun g s => ?_) f t
  refine (mul_volume_lt_enorm_le_of_setLIntegral_compl_closedBall_le (coordConj b T)
    (setLIntegral_compl_closedBall_enorm_coordConj_le_of_hormander b T hkm hk hrep) g s).trans ?_
  rw [enorm_coordConj]
  gcongr

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] {p : ℝ≥0∞}

/-- **The Calderón–Zygmund theorem on an inner product space**, strong type `(p, p)` for
`1 < p < ∞`. Let `V` be a finite-dimensional real inner product space of dimension `n`,
and let `T` be a bounded linear operator on `L²(V)` of Hilbert space valued functions. Suppose
that `T` and its adjoint `T†` are given off the support of their argument by kernels `k` and `k'`:
for every compact set `s` and every `f` vanishing off `s`, `T f x = ∫ k x y (f y) dy` (respectively
`T† f x = ∫ k' x y (f y) dy`) for almost every `x ∉ s`. Suppose that, for some `δ > 0`, the
kernel `k` satisfies the size and smoothness estimates

`‖k x y‖ ≤ C₀ ‖x - y‖ ^ (-n)` for `x ≠ y`, and
`‖k x y - k x y'‖ ≤ C ‖y - y'‖ ^ δ ‖x - y'‖ ^ (-(n + δ))` whenever `‖x - y'‖ > 2 ‖y - y'‖`,

and that `k'` satisfies the same estimates with its own constants `C₀'`, `C'` and exponent
`δ' > 0`.

Then for every `1 < p < ∞` there is a constant `C` with `‖T f‖_p ≤ C ‖f‖_p` for every `f ∈ L²`. -/
theorem exists_eLpNorm_le_of_norm_sub_le_mul_rpow
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp K 2 (volume : Measure V))
    {k : V → V → H →L[ℝ] K} (hkm : StronglyMeasurable (Function.uncurry k))
    {k' : V → V → K →L[ℝ] H} (hk'm : StronglyMeasurable (Function.uncurry k'))
    {C₀ C C₀' C' : ℝ≥0} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hsize : ∀ x y, x ≠ y → ‖k x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ)))
    (hsize' : ∀ x y, x ≠ y → ‖k' x y‖ ≤ C₀' * dist x y ^ (-(Module.finrank ℝ V : ℝ)))
    (hk : ∀ x y y', 2 * dist y y' < dist x y' →
      ‖k x y - k x y'‖ ≤ C * (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ))))
    (hk' : ∀ x y y', 2 * dist y y' < dist x y' →
      ‖k' x y - k' x y'‖ ≤ C' * (dist y y' ^ δ' * dist x y' ^ (-(Module.finrank ℝ V + δ'))))
    (hrep : ∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, k x z (f z))
    (hrep' : ∀ (f : Lp K 2 (volume : Measure V)) (s : Set V), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → adjoint T f x = ∫ z, k' x z (f z))
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp H 2 (volume : Measure V),
      eLpNorm (T f) p volume ≤ C * eLpNorm f p volume := by
  set b := stdOrthonormalBasis ℝ V
  obtain ⟨B, hB, hT⟩ := exists_cancellation b T hkm hδ hsize hk hrep
  obtain ⟨B', hB', hT'⟩ := exists_cancellation b (adjoint T) hk'm hδ' hsize' hk' hrep'
  rw [← adjoint_coordConj] at hT'
  obtain ⟨A, hA⟩ := exists_eLpNorm_le_of_setLIntegral_compl_closedBall_le
    (ι := Fin (Module.finrank ℝ V)) (H := H) (K := K) 2 (M := ‖coordConj b T‖ₑ) eNorm_ne_top hB hB'
    hp hp_top
  refine ⟨A, fun f => ?_⟩
  simpa only [coordConj_lpCoord, eLpNorm_lpCoord] using
    hA (coordConj b T) le_rfl hT hT' (lpCoord b H f)


/-- **The Calderón–Zygmund theorem on an inner product space under Hörmander's condition**, strong
type `(p, p)` for `1 < p < ∞`, with a constant depending only on the data. Let `V` be a
finite-dimensional real inner product space of dimension `n`, let `M`, `B` and `B'` be finite,
and let `1 < p < ∞`. There is a constant `C` with the following property. Let `T` be a bounded
linear operator on `L²(V)` of Hilbert space valued functions with `‖T‖ ≤ M`. Suppose that `T` and
its adjoint `T†` are given off the support of their argument by kernels `k` and `k'`: for every
compact set `s` and every `f` vanishing off `s`, `T f x = ∫ k x y (f y) dy` (respectively
`T† f x = ∫ k' x y (f y) dy`) for almost every `x ∉ s`. Suppose that both kernels satisfy
**Hörmander's condition**

`∫_{‖x - y'‖ > 2 ‖y - y'‖} ‖k x y - k x y'‖ dx ≤ B` and
`∫_{‖x - y'‖ > 2 ‖y - y'‖} ‖k' x y - k' x y'‖ dx ≤ B'` for all `y`, `y'`.

Then `‖T f‖_p ≤ C ‖f‖_p` for every `f ∈ L²`. Since `C` does not depend on `T`, the theorem applies
uniformly to families of operators, such as the truncations of a Fourier multiplier. -/
theorem _root_.TauCeti.exists_eLpNorm_le_of_hormander {M B B' : ℝ≥0∞}
    (hM : M ≠ ∞) (hB : B ≠ ∞) (hB' : B' ≠ ∞) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp K 2 (volume : Measure V))
      (k : V → V → H →L[ℝ] K) (k' : V → V → K →L[ℝ] H), ‖T‖ₑ ≤ M →
      StronglyMeasurable (Function.uncurry k) → StronglyMeasurable (Function.uncurry k') →
      (∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖k x y - k x y'‖ₑ ≤ B) →
      (∀ y y', ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖k' x y - k' x y'‖ₑ ≤ B') →
      (∀ (f : Lp H 2 (volume : Measure V)) (s : Set V), IsCompact s →
        (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ z, k x z (f z)) →
      (∀ (f : Lp K 2 (volume : Measure V)) (s : Set V), IsCompact s →
        (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → adjoint T f x = ∫ z, k' x z (f z)) →
      ∀ f : Lp H 2 (volume : Measure V), eLpNorm (T f) p volume ≤ C * eLpNorm f p volume := by
  set b := stdOrthonormalBasis ℝ V
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_setLIntegral_compl_closedBall_le
    (ι := Fin (Module.finrank ℝ V)) (H := H) (K := K)
    (2 * NNReal.sqrt (Fintype.card (Fin (Module.finrank ℝ V)))) hM hB hB' hp hp_top
  refine ⟨C, fun T k k' hTM hkm hk'm hk hk' hrep hrep' f => ?_⟩
  have hT' :=
    setLIntegral_compl_closedBall_enorm_coordConj_le_of_hormander b (adjoint T) hk'm hk' hrep'
  rw [← adjoint_coordConj] at hT'
  simpa only [coordConj_lpCoord, eLpNorm_lpCoord] using
    hC (coordConj b T) ((enorm_coordConj b T).trans_le hTM)
      (setLIntegral_compl_closedBall_enorm_coordConj_le_of_hormander b T hkm hk hrep) hT'
      (lpCoord b H f)

/-- **Hörmander's condition for a translation-invariant kernel.** Let `k` be a kernel dominated by
the differences of an integrable function `K`, `‖k x y - k x y'‖ ≤ ‖K (x - y) - K (x - y')‖`. If
`K` satisfies Hörmander's condition in the translation-invariant form
`∫_{‖x‖ > 2 ‖h‖} ‖K (x - h) - K x‖ dx ≤ B`, then `k` satisfies it in the two-variable form
`∫_{‖x - y'‖ > 2 ‖y - y'‖} ‖k x y - k x y'‖ dx ≤ B` of the Calderón–Zygmund theorems. -/
theorem _root_.TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le {G G' : Type*}
    [NormedAddCommGroup G] [NormedAddCommGroup G'] {K : V → G'} (hK : Integrable K)
    {k : V → V → G} (hk : ∀ x y y', ‖k x y - k x y'‖ ≤ ‖K (x - y) - K (x - y')‖) {B : ℝ}
    (hB : ∀ h, ∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖K (x - h) - K x‖ ≤ B) (y y' : V) :
    ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖k x y - k x y'‖ₑ ≤ ENNReal.ofReal B := by
  set h := y - y'
  have hS : MeasurableSet {z : V | 2 * ‖h‖ < ‖z‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hS' : MeasurableSet {x : V | 2 * dist y y' < dist x y'} :=
    measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  have hint : Integrable (fun z ↦ K (z - h) - K z) := (hK.comp_sub_right h).sub hK
  calc ∫⁻ x in {x | 2 * dist y y' < dist x y'}, ‖k x y - k x y'‖ₑ
      ≤ ∫⁻ x, {z : V | 2 * ‖h‖ < ‖z‖}.indicator (fun z ↦ ‖K (z - h) - K z‖ₑ) (x - y') := by
        rw [← lintegral_indicator hS']
        refine lintegral_mono fun x ↦ ?_
        simp only [Set.indicator, Set.mem_ofPred_eq, dist_eq_norm, h]
        split_ifs
        · refine eNorm_le_iff_norm_le.2 ((hk x y y').trans_eq ?_)
          rw [sub_sub_sub_cancel_right]
        · exact le_rfl
    _ = ∫⁻ z in {z | 2 * ‖h‖ < ‖z‖}, ‖K (z - h) - K z‖ₑ := by
        rw [lintegral_sub_right_eq_self, lintegral_indicator hS]
    _ = ENNReal.ofReal (∫ z in {z | 2 * ‖h‖ < ‖z‖}, ‖K (z - h) - K z‖) :=
        (ofReal_integral_norm_eq_lintegral_eNorm hint.integrableOn).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hB h)

end ContinuousLinearMap

/-! ### The Coifman–Rochberg–Weiss theorem on an inner product space

The commutator theorem `TauCeti.exists_eLpNorm_smul_sub_le_of_norm_sub_le_mul_rpow` is stated on
`ι → ℝ` with the sup distance, where the sharp maximal function and the John–Nirenberg inequality
run on cubes. In coordinates, the size estimate of the kernel extends its smoothness estimate in the
first variable to the region the sup distance needs, the image of a cube is a countable union of
Euclidean balls on which the kernel represents `T`, and the BMO seminorm and the VMO modulus over
cubes are controlled by those over Euclidean balls. As on cubes, the constants depend only on the
dimension, the exponents and the constants of the hypotheses, not on the operator. -/

namespace TauCeti

open ContinuousLinearMap MeasureTheory Metric Set
open scoped ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a space of dimension zero, the commutator of `T` with any multiplier vanishes. -/
private theorem smul_sub_ae_eq_zero_of_subsingleton [Subsingleton V]
    (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V)) {b : V → ℝ}
    {f g : Lp E 2 (volume : Measure V)} (hg : g =ᵐ[volume] fun y => b y • f y) :
    (fun y => b y • T f y - T g y) =ᵐ[volume] 0 := by
  have hb : ∀ y, b y = b 0 := fun y => congrArg b (Subsingleton.elim y 0)
  have hgf : g = b 0 • f := Lp.ext <| by
    filter_upwards [hg, Lp.coeFn_smul (b 0) f] with y h₁ h₂
    rw [h₁, h₂, Pi.smul_apply, hb y]
  filter_upwards [Lp.coeFn_smul (b 0) (T f)] with y h
  rw [hgf, map_smul, h, Pi.smul_apply, hb y, sub_self, Pi.zero_apply]

variable [CompleteSpace F]

/-- **The Coifman–Rochberg–Weiss theorem on an inner product space.** Let `V` be a
finite-dimensional real inner product space of dimension `n`, let `1 ≤ s < p`, `δ > 0`, and let
`A`, `Aₚ`, `C₀`, `C` be constants. There is a constant `C'`, depending only on these and `n`, with
the following property.

Let `T` be a bounded linear operator on `L²(V)` such that `T h x = ∫ k x z (h z) dz` for almost
every `x` in any ball on which `h` vanishes, where the kernel `k` satisfies the size estimate and
the smoothness estimate in its first variable,

`‖k x y‖ ≤ C₀ ‖x - y‖ ^ (-n)` for `x ≠ y`, and
`‖k x y - k x' y‖ ≤ C ‖x - x'‖ ^ δ ‖y - x'‖ ^ (-(n + δ))` whenever `‖y - x'‖ > 2 ‖x - x'‖`,

and such that `‖T h‖_s ≤ A ‖h‖_s` and `‖T h‖_p ≤ Aₚ ‖h‖_p` for `h ∈ L²`. Let `b : V → ℝ` be almost
everywhere strongly measurable with `‖b‖_{BMO} ≤ M`, the BMO seminorm being taken over Euclidean
balls, and let `f, g ∈ L²` with `g = b f`. Then the commutator `[b, T] f = b T f - T g` satisfies

`‖[b, T] f‖_p ≤ C' M ‖f‖_p`. -/
theorem exists_eLpNorm_smul_sub_le_of_norm_le_mul_rpow {s p : ℝ}
    (hs : 1 ≤ s) (hsp : s < p) (A Aₚ C₀ C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' : ℝ≥0, ∀ (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
      {k : V → V → E →L[ℝ] F}, (∀ x, AEStronglyMeasurable (k x) volume) →
      (∀ x y, x ≠ y → ‖k x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ))) →
      (∀ x x' y, 2 * dist x x' < dist y x' →
        ‖k x y - k x' y‖ ≤ C * (dist x x' ^ δ * dist y x' ^ (-(Module.finrank ℝ V + δ)))) →
      (∀ (h : Lp E 2 (volume : Measure V)) (y : V) (ρ : ℝ),
        (∀ᵐ z, z ∈ ball y ρ → h z = 0) → ∀ᵐ x, x ∈ ball y ρ → T h x = ∫ z, k x z (h z)) →
      (∀ h : Lp E 2 (volume : Measure V),
        eLpNorm (T h) (ENNReal.ofReal s) volume ≤ A * eLpNorm h (ENNReal.ofReal s) volume) →
      (∀ h : Lp E 2 (volume : Measure V),
        eLpNorm (T h) (ENNReal.ofReal p) volume ≤ Aₚ * eLpNorm h (ENNReal.ofReal p) volume) →
      ∀ {b : V → ℝ} {M : ℝ≥0}, AEStronglyMeasurable b volume → bmoSeminorm b volume ≤ M →
      ∀ f g : Lp E 2 (volume : Measure V), g =ᵐ[volume] (fun y => b y • f y) →
        eLpNorm (fun y => b y • T f y - T g y) (ENNReal.ofReal p) volume ≤
          C' * M * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨0, fun T K _ _ _ _ _ _ b M _ _ f g hg => ?_⟩
    rw [eLpNorm_congr_ae (smul_sub_ae_eq_zero_of_subsingleton T hg)]
    simp
  set ob := stdOrthonormalBasis ℝ V
  set n := Module.finrank ℝ V
  have : Nonempty (Fin n) := ⟨⟨0, Module.finrank_pos⟩⟩
  set L := NNReal.sqrt (Fintype.card (Fin n))
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_smul_sub_le_of_norm_sub_le_mul_rpow
    (ι := Fin n) (E := E) (F := F) hs hsp A Aₚ
    (C * L ^ δ + 2 * C₀ * (2 * L) ^ (Fintype.card (Fin n) + δ)) hδ
  refine ⟨C₂ * (2 * L ^ Fintype.card (Fin n)),
    fun T k hkm hsize hk hrep hTs hTp b M hb hM f g hg => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := coordConj_commutator_hyps ob T hkm hδ.le hsize hk hrep hTs hTp
  have he := measurePreserving_coord ob
  -- In coordinates the multiplier is `b ∘ e`, with `‖b ∘ e‖_{BMO} ≤ 2 √nⁿ M`.
  have hbe : bmoSeminorm (b ∘ coord ob) volume ≤
      ((2 * L ^ Fintype.card (Fin n) * M : ℝ≥0) : ℝ≥0∞) := by
    refine (bmoSeminorm_comp_coord_le ob hb).trans ?_
    push_cast
    gcongr
  have h := hC₂ (coordConj ob T) (K := fun x y => k (coord ob x) (coord ob y)) h₁ h₂ h₃ h₄ h₅
    (hb.comp_measurePreserving he) hbe (lpCoord ob E f) (lpCoord ob E g)
    (coeFn_lpCoord_ae_eq_smul ob hg)
  have hm : AEStronglyMeasurable (fun y => b y • T f y - T g y) volume :=
    (hb.smul (Lp.aestronglyMeasurable _)).sub (Lp.aestronglyMeasurable _)
  rw [eLpNorm_congr_ae (smul_coordConj_sub_ae_eq ob T b f g),
    eLpNorm_comp_measurePreserving hm he, eLpNorm_lpCoord] at h
  refine h.trans_eq ?_
  push_cast
  ring

/-- **The small-radius commutator estimate on an inner product space.** Let `V` be a
finite-dimensional real inner product space of dimension `n`, let `1 ≤ s < p`, `δ > 0`, and let `A`,
`Aₚ`, `C₀`, `C` be constants. There is a constant `C'`, depending only on these and `n`, with the
following property. Let `T` be an operator as in
`TauCeti.exists_eLpNorm_smul_sub_le_of_norm_le_mul_rpow` with these constants. Then for every
locally integrable `b : V → ℝ`, every ball `B = B(x₀, r)` and all `f, g ∈ L²` with `f` vanishing off
`B` and `g = b f`,

`‖[b, T] f‖_{Lᵖ(B)} = ‖b T f - T g‖_{Lᵖ(B)} ≤ C' η_b(r) ‖f‖_p`,

where `η_b` is the VMO modulus of `b` over Euclidean balls, bounded here by `M`. For `b` of
vanishing mean oscillation the commutator is therefore small on small balls, uniformly in their
centre. -/
theorem exists_eLpNorm_restrict_ball_smul_sub_le_of_norm_le_mul_rpow_of_vmoModulus_le {s p : ℝ}
    (hs : 1 ≤ s) (hsp : s < p) (A Aₚ C₀ C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' : ℝ≥0, ∀ (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
      {k : V → V → E →L[ℝ] F}, (∀ x, AEStronglyMeasurable (k x) volume) →
      (∀ x y, x ≠ y → ‖k x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ))) →
      (∀ x x' y, 2 * dist x x' < dist y x' →
        ‖k x y - k x' y‖ ≤ C * (dist x x' ^ δ * dist y x' ^ (-(Module.finrank ℝ V + δ)))) →
      (∀ (h : Lp E 2 (volume : Measure V)) (y : V) (ρ : ℝ),
        (∀ᵐ z, z ∈ ball y ρ → h z = 0) → ∀ᵐ x, x ∈ ball y ρ → T h x = ∫ z, k x z (h z)) →
      (∀ h : Lp E 2 (volume : Measure V),
        eLpNorm (T h) (ENNReal.ofReal s) volume ≤ A * eLpNorm h (ENNReal.ofReal s) volume) →
      (∀ h : Lp E 2 (volume : Measure V),
        eLpNorm (T h) (ENNReal.ofReal p) volume ≤ Aₚ * eLpNorm h (ENNReal.ofReal p) volume) →
      ∀ {b : V → ℝ} {M : ℝ≥0}, LocallyIntegrable b volume → ∀ (x₀ : V) (r : ℝ),
      vmoModulus b volume r ≤ M →
      ∀ f g : Lp E 2 (volume : Measure V), (∀ᵐ y, y ∉ ball x₀ r → f y = 0) →
      g =ᵐ[volume] (fun y => b y • f y) →
      eLpNorm (fun y => b y • T f y - T g y) (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) ≤
        C' * M * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨0, fun T K _ _ _ _ _ _ b M _ _ _ _ f g _ hg => ?_⟩
    rw [eLpNorm_congr_ae (ae_restrict_of_ae (smul_sub_ae_eq_zero_of_subsingleton T hg))]
    simp
  set ob := stdOrthonormalBasis ℝ V
  set n := Module.finrank ℝ V
  have : Nonempty (Fin n) := ⟨⟨0, Module.finrank_pos⟩⟩
  set L := NNReal.sqrt (Fintype.card (Fin n))
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_restrict_ball_smul_sub_le_of_vmoModulus_le
    (ι := Fin n) (E := E) (F := F) hs hsp A Aₚ
    (C * L ^ δ + 2 * C₀ * (2 * L) ^ (Fintype.card (Fin n) + δ)) hδ
  obtain ⟨D, hD⟩ := exists_vmoModulus_mul_le_mul (E := V) (F := ℝ) (μ := volume) L.coe_nonneg
  refine ⟨C₂ * (2 * L ^ Fintype.card (Fin n) * D),
    fun T k hkm hsize hk hrep hTs hTp b M hb x₀ r hM f g hf hg => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := coordConj_commutator_hyps ob T hkm hδ.le hsize hk hrep hTs hTp
  have he := measurePreserving_coord ob
  -- In coordinates the multiplier is `b ∘ e`, with `η_{b ∘ e}(r) ≤ 2 √nⁿ η_b(√n r)`, and
  -- `η_b(√n r) ≤ D η_b(r)`.
  have hbe : vmoModulus (b ∘ coord ob) volume r ≤
      ((2 * L ^ Fintype.card (Fin n) * D * M : ℝ≥0) : ℝ≥0∞) := by
    have hDM : vmoModulus b volume (L * r) ≤ D * M :=
      (hD b hb.aestronglyMeasurable r).trans (by gcongr)
    calc vmoModulus (b ∘ coord ob) volume r
        ≤ 2 * ((L ^ Fintype.card (Fin n) : ℝ≥0) : ℝ≥0∞) * vmoModulus b volume (L * r) :=
          vmoModulus_comp_coord_le ob hb.aestronglyMeasurable r
      _ ≤ 2 * ((L ^ Fintype.card (Fin n) : ℝ≥0) : ℝ≥0∞) * (D * M) := by gcongr
      _ = ((2 * L ^ Fintype.card (Fin n) * D * M : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  refine (eLpNorm_restrict_ball_smul_sub_le_coordConj ob T hb.aestronglyMeasurable f g x₀ r
    _).trans ((hC₂ (coordConj ob T) (K := fun x y => k (coord ob x) (coord ob y)) h₁ h₂ h₃ h₄ h₅
    (hb.comp_of_map_le (continuous_coord ob) (by rw [he.map_eq, one_smul]) ENNReal.one_ne_top)
    _ r hbe (lpCoord ob E f) (lpCoord ob E g) (lpCoord_ae_eq_zero_of_ball ob hf)
    (coeFn_lpCoord_ae_eq_smul ob hg)).trans_eq ?_)
  rw [eLpNorm_lpCoord]
  push_cast
  ring

/-- **The Coifman–Rochberg–Weiss theorem on `Lᵖ` of an inner product space.** Let `V` be a
finite-dimensional real inner product space of dimension `n`, let `1 ≤ s`, let `1 ≤ p < ∞` with
`s < p`, and let `δ > 0` and `A`, `Aₚ`, `C₀`, `C` be constants. There is a constant `C'`, depending
only on these and `n`, with the following property. Let `T` be an operator as in
`TauCeti.exists_eLpNorm_smul_sub_le_of_norm_le_mul_rpow` with these constants, with
`‖T h‖_s ≤ A ‖h‖_s` and `‖T h‖_p ≤ Aₚ ‖h‖_p` for `h ∈ L²`. Let `b : V → ℝ` be almost everywhere
strongly measurable with `‖b‖_{BMO} ≤ M`. Then the commutator `[b, T] f = b T f - T (b f)` extends
to a bounded operator `S` on `Lᵖ` with

`‖S‖ ≤ C' M`,

in the sense that `S f = b T f - T g` for all `f, g ∈ L²` with `f ∈ Lᵖ` and `g = b f`. These `f`
are dense in `Lᵖ`, so `S` is the only bounded operator on `Lᵖ` with this property. -/
theorem exists_continuousLinearMap_apply_ae_eq_smul_sub_of_norm_le_mul_rpow {s : ℝ} (hs : 1 ≤ s)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hsp : ENNReal.ofReal s < p)
    (A Aₚ C₀ C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' : ℝ≥0, ∀ (T : Lp E 2 (volume : Measure V) →L[ℝ] Lp F 2 (volume : Measure V))
      {k : V → V → E →L[ℝ] F}, (∀ x, AEStronglyMeasurable (k x) volume) →
      (∀ x y, x ≠ y → ‖k x y‖ ≤ C₀ * dist x y ^ (-(Module.finrank ℝ V : ℝ))) →
      (∀ x x' y, 2 * dist x x' < dist y x' →
        ‖k x y - k x' y‖ ≤ C * (dist x x' ^ δ * dist y x' ^ (-(Module.finrank ℝ V + δ)))) →
      (∀ (h : Lp E 2 (volume : Measure V)) (y : V) (ρ : ℝ),
        (∀ᵐ z, z ∈ ball y ρ → h z = 0) → ∀ᵐ x, x ∈ ball y ρ → T h x = ∫ z, k x z (h z)) →
      (∀ h : Lp E 2 (volume : Measure V),
        eLpNorm (T h) (ENNReal.ofReal s) volume ≤ A * eLpNorm h (ENNReal.ofReal s) volume) →
      (∀ h : Lp E 2 (volume : Measure V), eLpNorm (T h) p volume ≤ Aₚ * eLpNorm h p volume) →
      ∀ {b : V → ℝ} {M : ℝ≥0}, AEStronglyMeasurable b volume → bmoSeminorm b volume ≤ M →
      ∃ S : Lp E p (volume : Measure V) →L[ℝ] Lp F p volume, ‖S‖ ≤ C' * M ∧
        (∀ (f g : Lp E 2 (volume : Measure V)) (hf : MemLp f p volume),
          g =ᵐ[volume] (fun y => b y • f y) →
            S (hf.toLp f) =ᵐ[volume] fun y => b y • T f y - T g y) ∧
        ∀ S' : Lp E p (volume : Measure V) →L[ℝ] Lp F p volume,
          (∀ (f g : Lp E 2 (volume : Measure V)) (hf : MemLp f p volume),
            g =ᵐ[volume] (fun y => b y • f y) →
              S' (hf.toLp f) =ᵐ[volume] fun y => b y • T f y - T g y) → S' = S := by
  have hp' : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  obtain ⟨C', hC'⟩ := exists_eLpNorm_smul_sub_le_of_norm_le_mul_rpow
    (V := V) (E := E) (F := F) hs ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hp).1 hsp)
    A Aₚ C₀ C hδ
  refine ⟨C', fun T k hkm hsize hk hrep hTs hTp b M hb hM => ?_⟩
  refine T.exists_continuousLinearMap_apply_ae_eq_smul_sub hb hp (B := C' * M) fun f g _ hg => ?_
  have := hC' T hkm hsize hk hrep hTs (by rwa [hp']) hb hM f g hg
  rwa [hp', ← ENNReal.coe_mul] at this

end TauCeti
