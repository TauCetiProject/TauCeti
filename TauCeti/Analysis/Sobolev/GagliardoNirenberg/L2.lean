/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Parabolic
import TauCeti.Analysis.Sobolev.GraphStep.Density
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# The `L²`-based Gagliardo–Nirenberg inequality in dimension at least three

Let `E` be a real inner product space of dimension `d ≥ 3` with its Lebesgue measure. For
`0 ≤ θ ≤ 1` and the exponent `q` with `1 / q = 1 / 2 - θ / d`, that is `2 ≤ q ≤ 2 d / (d - 2)` and
`θ = d (1 / 2 - 1 / q)`, this file proves the Gagliardo–Nirenberg inequality

`‖u‖_q ≤ C(d) ^ θ ‖u‖₂ ^ (1 - θ) ‖∇u‖₂ ^ θ`.

It holds in three settings, with the constant `C(d) = TauCeti.sobolevConst d 2` depending on the
dimension alone.

* For compactly supported `C¹` maps `u : E → F` into a real inner product space; here `‖∇u‖₂` is
  the `L²` norm of the pointwise operator norm of the derivative `Du(x) : E →L[ℝ] F`. Since the
  operator norm is at most the Hilbert–Schmidt norm, the same bound holds with the Hilbert–Schmidt
  norm of `Du`, the usual norm of the gradient of a vector field.
* For `u ∈ L²(E, F)`, with `F` a real Hilbert space, that has a weak derivative in `L²`, again with
  the pointwise operator norm of the derivative.
* For real-valued `u` in the zero-boundary Sobolev space `W^{1,2}_0(Ω)` of any open set `Ω ⊆ E`,
  with the norms taken over `Ω` and `∇u` the weak gradient. Every `u ∈ W^{1,2}(E)` lies in
  `W^{1,2}_0(E)` (`TauCeti.W1p.mem_w1p0Submodule_top`), so the case `Ω = E` is the inequality on
  `W^{1,2}(E)`.

In dimension three with `q = 4` and `θ = 3 / 4` this is Ladyzhenskaya's inequality
`‖u‖₄ ≤ C ‖u‖₂ ^ (1 / 4) ‖∇u‖₂ ^ (3 / 4)` with an absolute constant `C`.

Integrating the inequality in time gives the parabolic interpolation inequality. Let
`0 ≤ θ ≤ 1`, `1 / q = 1 / 2 - θ / d` and `1 / r = θ / 2`, so that `2 / r + d / q = d / 2` with
`2 ≤ r ≤ ∞` and `2 ≤ q ≤ 2 d / (d - 2)`. An almost everywhere strongly measurable
`W^{1,2}_0(Ω)`-valued family `u(t)`, indexed by an arbitrary measure space, satisfies

`‖u‖_{L^r(L^q)} ≤ C(d) ^ θ ‖u‖_{L^∞(L²)} ^ (1 - θ) ‖∇u‖_{L²(L²)} ^ θ`,

and if `u ∈ L^∞(L²)` and `∇u ∈ L²(L²)` then the `L^q(Ω)`-valued family `u(t)` lies in `L^r`. These
are the bounds through which the energy class `L^∞(0,T; L²) ∩ L²(0,T; H¹)` of the Navier–Stokes
equations controls the convective term, for instance `L⁴(0,T; L³)` in dimension three. When
`r = q = 2 + 4 / d`, the family is an `L^q` function of time and space, for instance in
`L^{10/3}((0,T) × E)` in dimension three. Dimension two is treated in
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/Planar.lean`.

## The argument

The inequality interpolates between the trivial endpoint `θ = 0` and the Sobolev inequality
`‖u‖_{2⋆} ≤ C(d) ‖∇u‖₂`, `1 / 2⋆ = 1 / 2 - 1 / d`, at `θ = 1`: logarithmic convexity of the `Lᵖ`
norms (`MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`) gives
`‖u‖_q ≤ ‖u‖₂ ^ (1 - θ) ‖u‖_{2⋆} ^ θ`. The Sobolev inequality with the dimensional constant is
`TauCeti.eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv` for test functions and
`TauCeti.W1p.eLpNorm_value_le_sobolevConst_mul_enorm_gradient` on `W^{1,p}_0(Ω)`. For vector-valued
fields with a weak derivative the inequality follows from the smooth case by density
(`TauCeti.HasWeakFDerivOn.eLpNorm_le_mul_rpow_mul_rpow_of_forall_contDiff`).

## Main results

* `TauCeti.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow`: the Gagliardo–Nirenberg
  inequality for compactly supported `C¹` maps, and `TauCeti.eLpNorm_four_le_of_finrank_eq_three`
  its case `d = 3`, `q = 4`.
* `TauCeti.HasWeakFDerivOn.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow`: the inequality for
  vector-valued fields with a weak derivative in `L²`.
* `TauCeti.HasWeakFDerivOn.eLpNorm_le_finrank_mul_eLpNorm_rpow_mul_eLpNorm_rpow`: the inequality
  for operator-valued fields, such as the gradient of a field in `H²`.
* `TauCeti.W1p.eLpNorm_value_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow`: the inequality on
  `W^{1,2}_0(Ω)`, with `TauCeti.W1p.eLpNorm_value_four_le_of_finrank_eq_three` its case `d = 3`,
  `q = 4`.
* `TauCeti.W1p0.eLpNorm_eLpNorm_value_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow`: the
  parabolic interpolation inequality, and `TauCeti.W1p0.memLp_lpEmbeddingL_comp` the membership of
  the `L^q(Ω)`-valued family in `L^r`, through the embedding `TauCeti.W1p0.lpEmbeddingL` of
  `W^{1,2}_0(Ω)` into `L^q(Ω)`.
* `TauCeti.W1p0.exists_memLp_prod_ae_ae_eq_value`: the energy class lies in `L^{2 + 4 / d}` of time
  and space.

## References

* E. Gagliardo, *Ulteriori proprietà di alcune classi di funzioni in più variabili*, Ricerche Mat.
  8 (1959).
* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa 13
  (1959), Lecture II.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations*, Theorem A.26.
* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, 2nd ed., Chapter 1,
  §1.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The reciprocal exponents `1 / q = 1 / 2 - θ / d`, `0 ≤ θ ≤ 1`, of the `L²`-based
Gagliardo–Nirenberg inequality in dimension `d ≥ 3` lie in the interval
`[1 / 2 - 1 / d, 1 / 2]`, whose lower endpoint is positive. -/
private theorem inv_mem_Icc_of_eq_sub_div {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {x : ℝ} (hx : x = 2⁻¹ - θ / d) :
    0 < 2⁻¹ - (d : ℝ)⁻¹ ∧ x ∈ Icc (2⁻¹ - (d : ℝ)⁻¹) 2⁻¹ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hθd : θ / d ≤ (d : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hθ.2
  have hd3 : (d : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hd'
  have hθ0 : 0 ≤ θ / d := div_nonneg hθ.1 (by positivity)
  subst hx
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A finite Sobolev conjugate `2⋆` of `2` in dimension `d`, `1 / 2⋆ + 1 / d = 1 / 2`, exists only
in dimension `d ≥ 3`. -/
private theorem three_le_of_inv_add_inv_eq_inv_two {d : ℕ} {s : ℝ≥0∞} (hs : s ≠ ∞)
    (hexp : s⁻¹ + (d : ℝ≥0∞)⁻¹ = 2⁻¹) : 3 ≤ d := by
  by_contra! h
  have h2 : (2 : ℝ≥0∞)⁻¹ ≤ (d : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 (by exact_mod_cast (by omega))
  have hlt : (2 : ℝ≥0∞)⁻¹ < 2⁻¹ + s⁻¹ := ENNReal.lt_add_right (by simp) (ENNReal.inv_ne_zero.2 hs)
  refine hlt.not_ge ?_
  calc (2 : ℝ≥0∞)⁻¹ + s⁻¹ ≤ (d : ℝ≥0∞)⁻¹ + s⁻¹ := by gcongr
    _ = 2⁻¹ := by rw [add_comm, hexp]

/-- The exponent relation `1 / q = (1 - θ) / 2 + θ / 2⋆` behind the interpolation between `L²`
and `L^{2⋆}`, for `1 / q = 1 / 2 - θ / d` and the Sobolev conjugate `1 / 2⋆ + 1 / d = 1 / 2`. -/
private theorem inv_coe_eq_of_inv_eq {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {q : ℝ≥0} {s : ℝ≥0∞} (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / d) (hexp : s⁻¹ + (d : ℝ≥0∞)⁻¹ = 2⁻¹) :
    (q : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹ := by
  obtain ⟨hpos, hq1, -⟩ := inv_mem_Icc_of_eq_sub_div hd hθ hq
  have hs := toReal_inv_add_inv_eq_inv two_ne_zero hexp
  refine inv_eq_of_inv_toReal_eq (ENNReal.coe_ne_zero.2 fun h ↦ ?_) two_ne_zero
    (by rintro rfl; simp [eq_comm (a := ∞)] at hexp) hθ ?_
  · rw [h, NNReal.coe_zero, inv_zero] at hq1
    linarith
  · simp only [ENNReal.coe_toReal, ENNReal.toReal_ofNat] at hs ⊢
    rw [hq, eq_sub_of_add_eq hs]
    ring

/-- The rearrangement `a (C b) ^ θ = C ^ θ a b ^ θ` that moves the constant of the Sobolev
inequality to the front of an interpolation bound. -/
private theorem mul_mul_rpow_eq {θ : ℝ} (hθ : 0 ≤ θ) (a b C : ℝ≥0∞) :
    a * (C * b) ^ θ = C ^ θ * a * b ^ θ := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ]
  ring

/-- For `0 ≤ θ ≤ 1` and a finite Sobolev conjugate `2⋆` of `2` in dimension `d`,
`1 / 2⋆ + 1 / d = 1 / 2`, the exponent `q` with `1 / q = 1 / 2 - θ / d` lies between `2` and `2⋆`.
This is the range of the embedding `TauCeti.W1p0.lpEmbeddingL` of `W^{1,2}_0(Ω)` into
`L^q(Ω)`. -/
theorem coe_mem_Icc_of_inv_eq_sub_div {d : ℕ} {s : ℝ≥0∞} (hs : s ≠ ∞)
    (hexp : s⁻¹ + (d : ℝ≥0∞)⁻¹ = 2⁻¹) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ≥0}
    (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / d) : (q : ℝ≥0∞) ∈ Icc 2 s := by
  have h2s : (2 : ℝ≥0∞) ≤ s := ENNReal.inv_le_inv.1 (by rw [← hexp]; exact le_self_add)
  rw [← uIcc_of_le h2s]
  exact mem_uIcc_of_inv_eq hθ
    (inv_coe_eq_of_inv_eq (three_le_of_inv_add_inv_eq_inv_two hs hexp) hθ hq hexp)

/-- **The Gagliardo–Nirenberg inequality**, `L²` form, in dimension `d ≥ 3`. Let `E` be a real
inner product space of dimension `d ≥ 3` with its Lebesgue measure, `0 ≤ θ ≤ 1` and
`1 / q = 1 / 2 - θ / d`, so that `2 ≤ q ≤ 2 d / (d - 2)`. A compactly supported `C¹` map `u` from
`E` to a real inner product space satisfies

`‖u‖_q ≤ C(d) ^ θ ‖u‖₂ ^ (1 - θ) ‖Du‖₂ ^ θ`

with `C(d) = TauCeti.sobolevConst d 2`, where `‖Du‖₂` is the `L²` norm of the pointwise operator
norm of the derivative; the bound with the Hilbert–Schmidt norm of `Du` follows by domination. The
exponent `θ = d (1 / 2 - 1 / q)` is the one forced by the dilations `u ↦ u (λ ·)`. -/
theorem eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow (hd : 3 ≤ finrank ℝ E) {u : E → F}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {q : ℝ≥0} (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E) :
    eLpNorm u q volume ≤ (sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) ^ θ *
      eLpNorm u 2 volume ^ (1 - θ) * eLpNorm (fderiv ℝ u) 2 volume ^ θ := by
  obtain ⟨s, hs, hexp⟩ := exists_inv_add_inv_eq_inv_of_lt (p := 2) (n := finrank ℝ E)
    (by exact_mod_cast (by omega : 2 < finrank ℝ E))
  have hreal := toReal_inv_add_inv_eq_inv two_ne_zero hexp
  rw [ENNReal.toReal_ofNat] at hreal
  have hS := eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv (p := 2) (p' := s.toNNReal) hu h2u
    one_le_two (by omega)
    (by rw [ENNReal.coe_toNNReal_eq_toReal, NNReal.coe_inv, NNReal.coe_ofNat]; linarith)
  rw [ENNReal.coe_toNNReal hs, NNReal.coe_ofNat, ENNReal.coe_ofNat] at hS
  calc eLpNorm u q volume ≤ eLpNorm u 2 volume ^ (1 - θ) * eLpNorm u s volume ^ θ :=
        eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ (inv_coe_eq_of_inv_eq hd hθ hq hexp)
    _ ≤ eLpNorm u 2 volume ^ (1 - θ) *
          ((sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 volume) ^ θ :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hS hθ.1)
    _ = _ := mul_mul_rpow_eq hθ.1 _ _ _

/-- **Ladyzhenskaya's inequality in dimension three.** On a three-dimensional real inner product
space, a compactly supported `C¹` map `u` into a real inner product space satisfies
`‖u‖₄ ≤ C ‖u‖₂ ^ (1 / 4) ‖Du‖₂ ^ (3 / 4)` with the absolute constant
`C = TauCeti.sobolevConst 3 2 ^ (3 / 4)`, where `‖Du‖₂` is the `L²` norm of the pointwise operator
norm of the derivative. -/
theorem eLpNorm_four_le_of_finrank_eq_three (hE : finrank ℝ E = 3) {u : E → F}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) :
    eLpNorm u 4 volume ≤ (sobolevConst 3 2 : ℝ≥0∞) ^ (3 / 4 : ℝ) *
      eLpNorm u 2 volume ^ (1 / 4 : ℝ) * eLpNorm (fderiv ℝ u) 2 volume ^ (3 / 4 : ℝ) := by
  have h := eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow (q := 4) hE.ge hu h2u
    (θ := 3 / 4) ⟨by norm_num, by norm_num⟩ (by rw [hE]; norm_num)
  rw [hE] at h
  norm_num at h ⊢
  exact h

/-- **The Gagliardo–Nirenberg inequality for weak derivatives**, `L²` form, in dimension `d ≥ 3`.
For `0 ≤ θ ≤ 1` and `1 / q = 1 / 2 - θ / d`, a field `u ∈ L²` with values in a real Hilbert space
and with a weak derivative `U ∈ L²` satisfies

`‖u‖_q ≤ C(d) ^ θ ‖u‖₂ ^ (1 - θ) ‖U‖₂ ^ θ`

with `C(d) = TauCeti.sobolevConst d 2`, where `‖U‖₂` is the `L²` norm of the pointwise operator
norm. -/
theorem HasWeakFDerivOn.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow (hd : 3 ≤ finrank ℝ E)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ≥0} (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E)
    {u : E → F} {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U)
    (hu2 : MemLp u 2) (hU : MemLp U 2) :
    eLpNorm u q volume ≤ (sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) ^ θ *
      eLpNorm u 2 volume ^ (1 - θ) * eLpNorm U 2 volume ^ θ := by
  rw [← ENNReal.coe_rpow_of_nonneg _ hθ.1]
  refine hu.eLpNorm_le_mul_rpow_mul_rpow_of_forall_contDiff one_le_two ENNReal.ofNat_ne_top hθ
    (fun φ hφ hφc ↦ ?_) hu2 hU
  rw [ENNReal.coe_rpow_of_nonneg _ hθ.1]
  exact eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow hd
    (hφ.of_le (by exact_mod_cast le_top)) hφc hθ hq

/-- **The Gagliardo–Nirenberg inequality for operator-valued fields**, `L²` form, in dimension
`d ≥ 3`. For `0 ≤ θ ≤ 1` and `1 / q = 1 / 2 - θ / d`, a field `U ∈ L²` of operators `E →L[ℝ] F`,
with `F` a real Hilbert space, that has a weak derivative `V ∈ L²` satisfies

`‖U‖_q ≤ d C(d) ^ θ ‖U‖₂ ^ (1 - θ) ‖V‖₂ ^ θ`

with `C(d) = TauCeti.sobolevConst d 2`, where all norms are pointwise operator norms. The factor `d`
comes from applying `TauCeti.HasWeakFDerivOn.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow` to the
`d` columns `U (bᵢ)` in an orthonormal basis. For `U = ∇u` this bounds the gradient of a field
in `H²` in `L^q`. -/
theorem HasWeakFDerivOn.eLpNorm_le_finrank_mul_eLpNorm_rpow_mul_eLpNorm_rpow [CompleteSpace F]
    (hd : 3 ≤ finrank ℝ E) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ≥0}
    (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E) {U : E → E →L[ℝ] F}
    {V : E → E →L[ℝ] E →L[ℝ] F} (hU : HasWeakFDerivOn volume ⊤ U V) (hU2 : MemLp U 2)
    (hV2 : MemLp V 2) :
    eLpNorm U q volume ≤ finrank ℝ E * (sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) ^ θ *
      eLpNorm U 2 volume ^ (1 - θ) * eLpNorm V 2 volume ^ θ := by
  set b := stdOrthonormalBasis ℝ E
  set C := (sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) ^ θ * eLpNorm U 2 volume ^ (1 - θ) *
    eLpNorm V 2 volume ^ θ
  have hq1 : (1 : ℝ≥0∞) ≤ q := by
    obtain ⟨hpos, hlo, hhi⟩ := inv_mem_Icc_of_eq_sub_div hd hθ hq
    have hq0 : 0 < (q : ℝ) := inv_pos.1 (hpos.trans_le hlo)
    have h2 : (2 : ℝ) ≤ q := (inv_le_inv₀ hq0 two_pos).1 hhi
    exact ENNReal.one_le_coe_iff.2 (by exact_mod_cast (by linarith : (1 : ℝ) ≤ q))
  -- Each column `U (bᵢ)` has the weak derivative `V (·) (bᵢ)`, and is bounded by `C` in `L^q`.
  have hcol (i : Fin (finrank ℝ E)) : eLpNorm (fun x ↦ U x (b i)) q volume ≤ C := by
    let L := ContinuousLinearMap.apply ℝ F (b i)
    have hLU (x : E) : ‖L (U x)‖ ≤ ‖U x‖ := by
      simpa [L, b.orthonormal.1 i] using (U x).le_opNorm (b i)
    have hLV (x : E) : ‖L.comp (V x)‖ ≤ ‖V x‖ := by
      refine (L.opNorm_comp_le (V x)).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
      exact L.opNorm_le_bound zero_le_one fun A ↦ by
        simpa [L, b.orthonormal.1 i] using A.le_opNorm (b i)
    have hLU2 : MemLp (fun x ↦ L (U x)) 2 volume :=
      hU2.of_le_mul (g := U) (f := fun x ↦ L (U x)) (c := 1)
        (L.continuous.comp_aestronglyMeasurable hU2.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ (hLU x).trans_eq (one_mul _).symm)
    have hLV2 : MemLp (fun x ↦ L.comp (V x)) 2 volume :=
      hV2.of_le_mul (g := V) (f := fun x ↦ L.comp (V x)) (c := 1)
        ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] F) F L).continuous.comp_aestronglyMeasurable
          hV2.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ (hLV x).trans_eq (one_mul _).symm)
    refine ((hU.clm_comp L).eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow hd hθ hq hLU2
      hLV2).trans ?_
    have hU' := eLpNorm_mono (p := 2) (μ := volume) (g := U) hLU2.aestronglyMeasurable hLU
    have hV' := eLpNorm_mono (p := 2) (μ := volume) (g := V) hLV2.aestronglyMeasurable hLV
    exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hU' (by linarith [hθ.2])))
      (ENNReal.rpow_le_rpow hV' hθ.1)
  -- The operator norm of `U x` is at most the sum of the norms of its columns.
  have hpt (x : E) : ‖U x‖ ≤ ∑ i, ‖U x (b i)‖ :=
    (U x).opNorm_le_sum_norm_apply_orthonormalBasis b
  have hmeas (i : Fin (finrank ℝ E)) : AEStronglyMeasurable (fun x ↦ U x (b i)) volume :=
    (ContinuousLinearMap.apply ℝ F (b i)).continuous.comp_aestronglyMeasurable
      hU2.aestronglyMeasurable
  calc eLpNorm U q volume ≤ eLpNorm (fun x ↦ ∑ i, ‖U x (b i)‖) q volume :=
        eLpNorm_mono_real hU2.aestronglyMeasurable hpt
    _ ≤ ∑ i, eLpNorm (fun x ↦ ‖U x (b i)‖) q volume := by
        simpa only [Finset.sum_fn] using eLpNorm_sum_le (f := fun i x ↦ ‖U x (b i)‖)
          (s := Finset.univ) (μ := volume) (p := q) hq1
    _ ≤ ∑ _i : Fin (finrank ℝ E), C := Finset.sum_le_sum fun i _ ↦ by
        rw [eLpNorm_norm _ (hmeas i)]
        exact hcol i
    _ = finrank ℝ E * C := by simp
    _ = _ := by simp only [C, mul_assoc]

/-! ### The inequality on `W^{1,2}_0(Ω)` -/

/-- **The Gagliardo–Nirenberg inequality on `W^{1,2}_0(Ω)`** in dimension `d ≥ 3`. For
`0 ≤ θ ≤ 1` and `1 / q = 1 / 2 - θ / d`, every real-valued `u ∈ W^{1,2}_0(Ω)` on an open set
`Ω ⊆ E` satisfies

`‖u‖_{L^q(Ω)} ≤ C(d) ^ θ ‖u‖_{L²(Ω)} ^ (1 - θ) ‖∇u‖_{L²(Ω)} ^ θ`

with `C(d) = TauCeti.sobolevConst d 2`. For `Ω = E` the hypothesis holds for every
`u ∈ W^{1,2}(E)` by `TauCeti.W1p.mem_w1p0Submodule_top`. -/
theorem W1p.eLpNorm_value_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow
    (hd : 3 ≤ finrank ℝ E) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {q : ℝ≥0} (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E)
    {Ω : Opens E} {u : W1p (volume : Measure E) Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2) :
    eLpNorm (W1p.value u : E → ℝ) q (volume.restrict Ω) ≤
      (sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) ^ θ *
        ‖W1p.value u‖ₑ ^ (1 - θ) * ‖W1p.gradient u‖ₑ ^ θ := by
  obtain ⟨s, hs, hexp⟩ := exists_inv_add_inv_eq_inv_of_lt (p := 2) (n := finrank ℝ E)
    (by exact_mod_cast (by omega : 2 < finrank ℝ E))
  have hS := W1p.eLpNorm_value_le_sobolevConst_mul_enorm_gradient hs hexp hu
  rw [ENNReal.toReal_ofNat] at hS
  calc eLpNorm (W1p.value u : E → ℝ) q (volume.restrict Ω)
      ≤ ‖W1p.value u‖ₑ ^ (1 - θ) * eLpNorm (W1p.value u : E → ℝ) s (volume.restrict Ω) ^ θ := by
        rw [Lp.eNorm_def]
        exact eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ (inv_coe_eq_of_inv_eq hd hθ hq hexp)
    _ ≤ ‖W1p.value u‖ₑ ^ (1 - θ) *
          ((sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) * ‖W1p.gradient u‖ₑ) ^ θ :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hS hθ.1)
    _ = _ := mul_mul_rpow_eq hθ.1 _ _ _

/-- **Ladyzhenskaya's inequality on `W^{1,2}_0(Ω)` in dimension three**: every real-valued
`u ∈ W^{1,2}_0(Ω)` on an open set `Ω ⊆ E` satisfies
`‖u‖_{L⁴(Ω)} ≤ C ‖u‖_{L²(Ω)} ^ (1 / 4) ‖∇u‖_{L²(Ω)} ^ (3 / 4)` with the absolute constant
`C = TauCeti.sobolevConst 3 2 ^ (3 / 4)`. -/
theorem W1p.eLpNorm_value_four_le_of_finrank_eq_three (hE : finrank ℝ E = 3) {Ω : Opens E}
    {u : W1p (volume : Measure E) Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2) :
    eLpNorm (W1p.value u : E → ℝ) 4 (volume.restrict Ω) ≤
      (sobolevConst 3 2 : ℝ≥0∞) ^ (3 / 4 : ℝ) *
        ‖W1p.value u‖ₑ ^ (1 / 4 : ℝ) * ‖W1p.gradient u‖ₑ ^ (3 / 4 : ℝ) := by
  have h := W1p.eLpNorm_value_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow (q := 4) hE.ge
    (θ := 3 / 4) ⟨by norm_num, by norm_num⟩ (by rw [hE]; norm_num) hu
  rw [hE] at h
  norm_num at h ⊢
  exact h

/-! ### Parabolic interpolation -/

/-- **Parabolic interpolation** in dimension `d ≥ 3`. Let `0 ≤ θ ≤ 1`, `1 / q = 1 / 2 - θ / d` and
`1 / r = θ / 2`, so that `2 / r + d / q = d / 2` with `2 ≤ r ≤ ∞` and `2 ≤ q ≤ 2 d / (d - 2)`.
For an almost everywhere strongly measurable family `u` of elements of `W^{1,2}_0(Ω)`, `Ω ⊆ E`
open, indexed by a measure space,

`‖u‖_{L^r(L^q)} ≤ C(d) ^ θ ‖u‖_{L^∞(L²)} ^ (1 - θ) ‖∇u‖_{L²(L²)} ^ θ`

with `C(d) = TauCeti.sobolevConst d 2` and all spatial norms over `Ω`. -/
theorem W1p0.eLpNorm_eLpNorm_value_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow
    {α : Type*} [MeasurableSpace α] {ν : Measure α} (hd : 3 ≤ finrank ℝ E) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ≥0} (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E) {r : ℝ≥0∞}
    (hr : r⁻¹ = ENNReal.ofReal (θ / 2)) {Ω : Opens E} {u : α → W1p0 (volume : Measure E) Ω 2}
    (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun t ↦ eLpNorm (W1p.value (u t : W1p volume Ω 2) : E → ℝ) q (volume.restrict Ω))
        r ν ≤
      (sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) ^ θ *
        eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ^ (1 - θ) *
        eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ^ θ := by
  rw [← ENNReal.coe_rpow_of_nonneg _ hθ.1]
  refine W1p0.eLpNorm_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_ae_le hθ hr hu
    ((W1p0.aestronglyMeasurable_value hu).aemeasurable_eLpNorm_Lp .rfl
      (q : ℝ≥0∞)).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [eNorm_eq_self, ENNReal.coe_rpow_of_nonneg _ hθ.1]
  exact W1p.eLpNorm_value_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow hd hθ hq
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 (u t).property)

/-- **The energy class lies in `L^r(L^q)`** in dimension `d`. Let `2⋆ < ∞` be the Sobolev
conjugate of `2`, `1 / 2⋆ + 1 / d = 1 / 2` (so `d ≥ 3`), let `0 ≤ θ ≤ 1`, `1 / q = 1 / 2 - θ / d`
and `1 / r = θ / 2`. An almost everywhere strongly measurable family `u` in `W^{1,2}_0(Ω)` has its
image under the Sobolev embedding `TauCeti.W1p0.lpEmbeddingL : W^{1,2}_0(Ω) → L^q(Ω)` in `L^r`,
provided `u ∈ L^∞(L²)` when `θ < 1` and `∇u ∈ L²(L²)` when `0 < θ`. -/
theorem W1p0.memLp_lpEmbeddingL_comp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {s : ℝ≥0∞} (hs : s ≠ ∞) (hexp : s⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ≥0} (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E) {r : ℝ≥0∞}
    (hr : r⁻¹ = ENNReal.ofReal (θ / 2)) {Ω : Opens E} {u : α → W1p0 (volume : Measure E) Ω 2}
    (hu : AEStronglyMeasurable u ν)
    (hvalue : θ < 1 → eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ≠ ∞)
    (hgradient : 0 < θ → eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ≠ ∞) :
    letI := Fact.mk (one_le_two.trans (coe_mem_Icc_of_inv_eq_sub_div hs hexp hθ hq).1)
    MemLp (fun t ↦ W1p0.lpEmbeddingL hs hexp (coe_mem_Icc_of_inv_eq_sub_div hs hexp hθ hq) (u t))
      r ν := by
  let _ := Fact.mk (one_le_two.trans (coe_mem_Icc_of_inv_eq_sub_div hs hexp hθ hq).1)
  refine W1p0.memLp_of_ae_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow
    (C := sobolevConst (finrank ℝ E) 2 ^ θ) hθ hr hu
    ((W1p0.lpEmbeddingL hs hexp _).continuous.comp_aestronglyMeasurable hu)
    (.of_forall fun t ↦ ?_) hvalue hgradient
  rw [Lp.eNorm_def, eLpNorm_congr_ae (W1p0.coeFn_lpEmbeddingL hs hexp _ (u t)),
    ENNReal.coe_rpow_of_nonneg _ hθ.1]
  exact W1p.eLpNorm_value_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow
    (three_le_of_inv_add_inv_eq_inv_two hs hexp) hθ hq
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 (u t).property)

/-- **The energy class lies in `L^{2 + 4 / d}` of space-time** in dimension `d ≥ 3`. Let `u` be an
almost everywhere strongly measurable family in `W^{1,2}_0(Ω)`, indexed by a measure space `α`,
with `u ∈ L^∞(L²)` and `∇u ∈ L²(L²)`, and let `q = 2 + 4 / d`. Then `u` is represented by a
function `w ∈ L^q(α × Ω)`, and

`‖w‖_q ≤ C(d) ^ (2 / q) ‖u‖_{L^∞(L²)} ^ (1 - 2 / q) ‖∇u‖_{L²(L²)} ^ (2 / q)`

with `C(d) = TauCeti.sobolevConst d 2`. In dimension three `q = 10 / 3`. -/
theorem W1p0.exists_memLp_prod_ae_ae_eq_value {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (hd : 3 ≤ finrank ℝ E) {q : ℝ≥0} (hq : (q : ℝ) = 2 + 4 / finrank ℝ E) {Ω : Opens E}
    {u : α → W1p0 (volume : Measure E) Ω 2} (hu : AEStronglyMeasurable u ν)
    (hvalue : eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ≠ ∞)
    (hgradient : eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ≠ ∞) :
    ∃ w : α × E → ℝ, MemLp w q (ν.prod (volume.restrict Ω)) ∧
      (∀ᵐ t ∂ν, (fun x ↦ w (t, x)) =ᵐ[volume.restrict Ω]
        (W1p.value (u t : W1p volume Ω 2) : E → ℝ)) ∧
      eLpNorm w q (ν.prod (volume.restrict Ω)) ≤
        (sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) ^ (2 / q : ℝ) *
          eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ^ (1 - 2 / q : ℝ) *
          eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ^ (2 / q : ℝ) := by
  obtain ⟨s, hs, hexp⟩ := exists_inv_add_inv_eq_inv_of_lt (p := 2) (n := finrank ℝ E)
    (by exact_mod_cast (by omega : 2 < finrank ℝ E))
  have hd0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  have h2q : (2 : ℝ) ≤ q := by rw [hq]; linarith [div_pos four_pos hd0]
  have hq0 : (0 : ℝ) < q := by linarith
  have hθ : 2 / (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hq0).2 h2q⟩
  have hqθ : (q : ℝ)⁻¹ = 2⁻¹ - 2 / q / finrank ℝ E := by
    have : (2 + 4 / (finrank ℝ E : ℝ)) ≠ 0 := by positivity
    rw [hq]
    field_simp
    ring
  have hr : (q : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 / q / 2) := by
    rw [div_div_cancel_left₀ two_ne_zero, ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_coe_nnreal]
  have hmem := coe_mem_Icc_of_inv_eq_sub_div hs hexp hθ hqθ
  let _ := Fact.mk (one_le_two.trans hmem.1)
  have hT := W1p0.memLp_lpEmbeddingL_comp hs hexp hθ hqθ hr hu (fun _ ↦ hvalue) fun _ ↦ hgradient
  obtain ⟨w, hw, hwu, hwnorm⟩ := hT.exists_memLp_prod_ae_ae_eq ENNReal.coe_ne_top
    (.of_forall fun t ↦ W1p0.coeFn_lpEmbeddingL hs hexp hmem (u t))
  exact ⟨w, hw, hwu, hwnorm.trans_le <|
    W1p0.eLpNorm_eLpNorm_value_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow hd hθ hqθ hr hu⟩

end TauCeti
