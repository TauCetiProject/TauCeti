/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Dilation
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.Topology.Algebra.InfiniteSum.Group
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.LatticeSum
import TauCeti.Topology.Algebra.Module.Equiv.SMul

/-!
# Dilated Poisson summation and the adelic theta function

Let `K` be a number field, `f ∈ S(𝔸_K)` an adelic Schwartz–Bruhat function and
`𝓕 f (y) = ∫ ψ (-x y) f (x) dμ_𝔸 (x)` its Fourier transform for the standard character and the
normalized Haar measure `μ_𝔸`. For an idele `a` with idele norm `‖a‖`, this file proves the
**dilated Poisson summation formula**

`∑_{ξ ∈ K} f (a ξ) = ‖a‖⁻¹ |d_K|^(-1/2) ∑_{ξ ∈ K} 𝓕 f (a⁻¹ ξ)`

(`tsum_comp_mul_algebraMap`). For the transform `𝓕_sd = |d_K|^(-1/2) 𝓕` of the self-dual
measure (`adeleSelfDualFourier`) it reads `∑_{ξ ∈ K} f (a ξ) = ‖a‖⁻¹ ∑_{ξ ∈ K} 𝓕_sd f (a⁻¹ ξ)`.
It is Poisson summation
(`tsum_adeleFourier_algebraMap`) for the dilated function `f (a ·)`, whose transform is
`‖a‖⁻¹ 𝓕 f (a⁻¹ ·)` (`adeleFourier_comp_mul`).

The **adelic theta function** `θ_f (a) = ∑_{ξ ∈ K^×} f (a ξ)` depends only on the idele class
of `a` (`adelicTheta`). Splitting off the term `ξ = 0` on both sides of the dilated formula gives
the **adelic Riemann–Roch theorem**

`θ_f (c) = ‖c‖⁻¹ |d_K|^(-1/2) (θ_{𝓕 f} (c⁻¹) + 𝓕 f (0)) - f (0)`

for every idele class `c` (`adelicTheta_riemannRoch`), that is
`θ_f (c) = ‖c‖⁻¹ θ_{𝓕_sd f} (c⁻¹) + ‖c‖⁻¹ 𝓕_sd f (0) - f (0)` for the self-dual transform
(`adelicTheta_riemannRoch_selfDual`).

For `f ∈ S(𝔸_K)` the series `∑_{ξ ∈ K} |f (a (x + ξ))|` converges uniformly for `(a, x)` in a
compact set of pairs of an idele and an adele: its terms have a summable majorant
(`exists_summable_forall_norm_comp_mul_add_algebraMap_le`), the one-coordinate case of the
majorant on `𝔸^ι` (`exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le`).
Hence `(a, x) ↦ ∑_{ξ ∈ K} f (a (x + ξ))` is continuous, and so is `θ_f` on the idele class
group (`continuous_adelicTheta`).

## Main definitions

* `TauCeti.GlobalNumberFields.adelicTheta`: the theta function `θ_f (c) = ∑_{ξ ∈ K^×} f (a ξ)`
  of a function `f` on `𝔸_K`, on the idele class group, for any representative `a` of `c`.

## Main results

* `TauCeti.GlobalNumberFields.tsum_comp_mul_algebraMap`: dilated Poisson summation for the
  normalized measure.
* `TauCeti.GlobalNumberFields.tsum_comp_mul_algebraMap_eq_inv_ideleNorm_mul_tsum`: the same in
  the self-dual normalization.
* `TauCeti.GlobalNumberFields.norm_adelicTheta_le`: `‖θ_f‖ ≤ θ_{|f|}`.
* `TauCeti.GlobalNumberFields.adelicTheta_riemannRoch`: the adelic Riemann–Roch theorem for the
  normalized measure.
* `TauCeti.GlobalNumberFields.adelicTheta_riemannRoch_selfDual`: the same in the self-dual
  normalization.
* `TauCeti.GlobalNumberFields.exists_summable_forall_norm_comp_mul_add_algebraMap_le`,
  `TauCeti.GlobalNumberFields.tendstoUniformlyOn_tsum_norm_comp_mul_add_algebraMap`: uniform
  domination and uniform convergence of `∑_{ξ ∈ K} |f (a (x + ξ))|` on compact sets.
* `TauCeti.GlobalNumberFields.continuous_tsum_comp_mul_add_algebraMap`: continuity of
  `(a, x) ↦ ∑_{ξ ∈ K} f (a (x + ξ))`.
* `TauCeti.GlobalNumberFields.continuous_adelicTheta`: continuity of the adelic theta function.
* `TauCeti.GlobalNumberFields.measurable_adelicTheta`: measurability for a function measurable on
  the ideles, without any pointwise convergence assumption.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2 (Theorem 4.2.1).
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
* The theta function and the Riemann–Roch identity follow `adelicTheta` and
  `adelicTheta_riemannRoch` (Definition 2.2.3.1 and Theorem 2.2.3.2 of the formalised text) in the
  Riemann–Masullo formalisation, https://github.com/mccorvie/riemann-masullo,
  `Ch02_AdelicTheta/Sec2a.lean`, which works on Bruhat's intrinsic Schwartz–Bruhat space with the
  additive Tamagawa measure. The uniform convergence and the continuity statements follow its
  `adelicAverage_summableUniformlyOn` and `adelicAverage_continuous` (Lemma 2.2.2.1 of the
  formalised text).
-/

public section
noncomputable section

open NumberField
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### Dilated Poisson summation -/

/-- For `f ∈ S(𝔸_K)` and an idele `a`, the function `ξ ↦ f (a ξ)` is summable over `K`. -/
theorem summable_comp_mul_algebraMap (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    Summable fun ξ : K ↦ f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) :=
  summable_algebraMap_of_mem_adeleSchwartzBruhat (comp_mul_mem_adeleSchwartzBruhat a hf)

/-- For `f ∈ S(𝔸_K)` and an idele `a`, the function `ξ ↦ 𝓕 f (a ξ)` is summable over `K`. -/
theorem summable_adeleFourier_mul_algebraMap (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    Summable fun ξ : K ↦ adeleFourier K f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) := by
  have h := summable_adeleFourier_algebraMap (comp_mul_mem_adeleSchwartzBruhat a⁻¹ hf)
  simp only [adeleFourier_comp_mul, inv_inv, Complex.real_smul] at h
  refine (summable_mul_left_iff ?_).1 h
  exact Complex.ofReal_ne_zero.2 (inv_ne_zero (NNReal.coe_ne_zero.2 (Units.ne_zero _)))

/-- **Dilated Poisson summation on the adeles.** For `f ∈ S(𝔸_K)`, its transform `𝓕 f` for the
normalized measure and an idele `a` with idele norm `‖a‖`,
`∑_{ξ ∈ K} f (a ξ) = ‖a‖⁻¹ |d_K|^(-1/2) ∑_{ξ ∈ K} 𝓕 f (a⁻¹ ξ)`; both series converge
(`summable_comp_mul_algebraMap`, `summable_adeleFourier_mul_algebraMap`). -/
theorem tsum_comp_mul_algebraMap (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    ∑' ξ : K, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) =
      (((ideleNorm a : ℝ≥0) : ℝ) : ℂ)⁻¹ * (√|(discr K : ℝ)| : ℂ)⁻¹ *
        ∑' ξ : K, adeleFourier K f ((↑a⁻¹ : 𝔸[K]) * algebraMap K 𝔸[K] ξ) := by
  have h := tsum_adeleFourier_algebraMap (comp_mul_mem_adeleSchwartzBruhat a hf)
  simp only [adeleFourier_comp_mul, Complex.real_smul, Complex.ofReal_inv, tsum_mul_left] at h
  have hd : (√|(discr K : ℝ)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 (by exact_mod_cast discr_ne_zero K)))
  rw [mul_comm _ (√|(discr K : ℝ)| : ℂ)⁻¹, mul_assoc, h, inv_mul_cancel_left₀ hd]

/-- **Dilated Poisson summation in the self-dual normalization.** For the transform `𝓕_sd` of the
self-dual measure and an idele `a`, `∑_{ξ ∈ K} f (a ξ) = ‖a‖⁻¹ ∑_{ξ ∈ K} 𝓕_sd f (a⁻¹ ξ)`. -/
theorem tsum_comp_mul_algebraMap_eq_inv_ideleNorm_mul_tsum (a : IdeleGroup (𝓞 K) K)
    {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    ∑' ξ : K, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) =
      (((ideleNorm a : ℝ≥0) : ℝ) : ℂ)⁻¹ *
        ∑' ξ : K, adeleSelfDualFourier K f ((↑a⁻¹ : 𝔸[K]) * algebraMap K 𝔸[K] ξ) := by
  simp only [adeleSelfDualFourier_apply_eq_smul, Complex.real_smul, Complex.ofReal_inv,
    tsum_mul_left]
  rw [tsum_comp_mul_algebraMap a hf, mul_assoc]

/-! ### The adelic theta function -/

/-- Multiplying the argument by a principal idele permutes the nonzero elements of `K`, so the
sum over `K^×` of `f (a ξ)` depends only on the idele class of `a`. -/
private theorem tsum_units_comp_mul_eq_of_leftRel (f : 𝔸[K] → ℂ) {a b : IdeleGroup (𝓞 K) K}
    (h : a⁻¹ * b ∈ IdeleGroup.principalSubgroup (𝓞 K) K) :
    ∑' ξ : Kˣ, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) =
      ∑' ξ : Kˣ, f ((b : 𝔸[K]) * algebraMap K 𝔸[K] ξ) := by
  obtain ⟨γ, hγ⟩ := h
  have hb : b = a * IdeleGroup.unitEmbedding (𝓞 K) K γ := by
    rw [hγ, mul_inv_cancel_left]
  rw [← (Equiv.mulLeft γ).tsum_eq]
  refine tsum_congr fun ξ ↦ ?_
  rw [hb, Equiv.coe_mulLeft, Units.val_mul, Units.val_mul, IdeleGroup.val_unitEmbedding_apply,
    map_mul, mul_assoc]

variable (K) in
/-- **The adelic theta function** of a function `f` on `𝔸_K`: on the class of an idele `a`,
`θ_f (a) = ∑_{ξ ∈ K^×} f (a ξ)` (`adelicTheta_mk`). It is well defined on the idele class group
because multiplication by `γ ∈ K^×` permutes `K^×`. -/
def adelicTheta (f : 𝔸[K] → ℂ) : IdeleClassGroup (𝓞 K) K → ℂ :=
  Quotient.lift (fun a : IdeleGroup (𝓞 K) K ↦ ∑' ξ : Kˣ, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ))
    fun _ _ h ↦ tsum_units_comp_mul_eq_of_leftRel f (QuotientGroup.leftRel_apply.1 h)

/-- The adelic theta function at the class of an idele `a` is `∑_{ξ ∈ K^×} f (a ξ)`. -/
@[simp]
theorem adelicTheta_mk (f : 𝔸[K] → ℂ) (a : IdeleGroup (𝓞 K) K) :
    adelicTheta K f a = ∑' ξ : Kˣ, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) :=
  (rfl)

/-- The adelic theta function is homogeneous: `θ_{r f} = r θ_f`. -/
theorem adelicTheta_const_mul (r : ℂ) (f : 𝔸[K] → ℂ) (c : IdeleClassGroup (𝓞 K) K) :
    adelicTheta K (fun x ↦ r * f x) c = r * adelicTheta K f c := by
  induction c using QuotientGroup.induction_on with
  | H a => simp only [adelicTheta_mk, tsum_mul_left]

/-- The norm of the theta function of `f` is at most the theta function of the norm of `f`. If the
series do not converge absolutely, both sides are `0`. -/
theorem norm_adelicTheta_le (f : 𝔸[K] → ℂ) (c : IdeleClassGroup (𝓞 K) K) :
    ‖adelicTheta K f c‖ ≤ (adelicTheta K (fun x ↦ (‖f x‖ : ℂ)) c).re := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [adelicTheta_mk, adelicTheta_mk, ← Complex.ofReal_tsum, Complex.ofReal_re]
    by_cases h : Summable fun ξ : Kˣ ↦ ‖f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ)‖
    · exact norm_tsum_le_tsum_norm h
    · rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable (summable_norm_iff.not.1 h),
        norm_zero]

/-- For `f ∈ S(𝔸_K)` and an idele `a`, `∑_{ξ ∈ K} f (a ξ) = f (0) + θ_f (a)`. -/
theorem tsum_comp_mul_algebraMap_eq_add_adelicTheta (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    ∑' ξ : K, f ((a : 𝔸[K]) * algebraMap K 𝔸[K] ξ) = f 0 + adelicTheta K f a := by
  rw [(summable_comp_mul_algebraMap a hf).tsum_eq_add_tsum_units, map_zero, mul_zero,
    adelicTheta_mk]

/-- **The adelic Riemann–Roch theorem.** For `f ∈ S(𝔸_K)`, its transform `𝓕 f` for the
normalized measure and an idele class `c` with idele norm `‖c‖`,
`θ_f (c) = ‖c‖⁻¹ |d_K|^(-1/2) (θ_{𝓕 f} (c⁻¹) + 𝓕 f (0)) - f (0)`. -/
theorem adelicTheta_riemannRoch {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K)
    (c : IdeleClassGroup (𝓞 K) K) :
    adelicTheta K f c =
      (((ideleClassNorm c : ℝ≥0) : ℝ) : ℂ)⁻¹ * (√|(discr K : ℝ)| : ℂ)⁻¹ *
        (adelicTheta K (adeleFourier K f) c⁻¹ + adeleFourier K f 0) - f 0 := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    have h := tsum_comp_mul_algebraMap a hf
    rw [tsum_comp_mul_algebraMap_eq_add_adelicTheta a hf,
      (summable_adeleFourier_mul_algebraMap a⁻¹ hf).tsum_eq_add_tsum_units, map_zero, mul_zero]
      at h
    rw [← adelicTheta_mk] at h
    rw [ideleClassNorm_mk, ← QuotientGroup.mk_inv, add_comm (adelicTheta _ _ _), ← h,
      add_sub_cancel_left]

/-- **The adelic Riemann–Roch theorem in the self-dual normalization.** For the transform `𝓕_sd`
of the self-dual measure, `f ∈ S(𝔸_K)` and an idele class `c`,
`θ_f (c) = ‖c‖⁻¹ θ_{𝓕_sd f} (c⁻¹) + ‖c‖⁻¹ 𝓕_sd f (0) - f (0)`. -/
theorem adelicTheta_riemannRoch_selfDual {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K)
    (c : IdeleClassGroup (𝓞 K) K) :
    adelicTheta K f c =
      (((ideleClassNorm c : ℝ≥0) : ℝ) : ℂ)⁻¹ * adelicTheta K (adeleSelfDualFourier K f) c⁻¹ +
        (((ideleClassNorm c : ℝ≥0) : ℝ) : ℂ)⁻¹ * adeleSelfDualFourier K f 0 - f 0 := by
  have h : adeleSelfDualFourier K f = fun x ↦ (√|(discr K : ℝ)| : ℂ)⁻¹ * adeleFourier K f x := by
    ext x
    rw [adeleSelfDualFourier_apply_eq_smul, Complex.real_smul, Complex.ofReal_inv]
  rw [adelicTheta_riemannRoch hf, h, adelicTheta_const_mul, mul_assoc, mul_add, mul_add]

/-! ### Locally uniform convergence and continuity -/

section Continuity

/-- **Uniform domination of adelic lattice sums.** For `f ∈ S(𝔸_K)` and a compact set `S` of pairs
`(a, x)` of an idele and an adele, there is a summable `u` on `K` with `‖f (a (x + ξ))‖ ≤ u (ξ)`
for all `ξ ∈ K` and `(a, x) ∈ S`. -/
theorem exists_summable_forall_norm_comp_mul_add_algebraMap_le {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) {S : Set (IdeleGroup (𝓞 K) K × 𝔸[K])} (hS : IsCompact S) :
    ∃ u : K → ℝ, Summable u ∧ ∀ ξ : K, ∀ p ∈ S,
      ‖f ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ))‖ ≤ u ξ := by
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le
    (fun a ↦ LinearEquiv.smulOfUnit a) LinearEquiv.continuous_smulOfUnit_symm_apply
    (comp_eval_mem_adelePiSchwartzBruhat_iff.2 hf)
    (hS.image (continuous_fst.prodMk (continuous_pi fun _ : Unit ↦ continuous_snd)))
  refine ⟨fun ξ ↦ u fun _ ↦ ξ, hu.comp_injective fun _ _ h ↦ congrFun h (),
    fun ξ p hp ↦ ?_⟩
  simpa [LinearEquiv.smulOfUnit_apply] using hfu (fun _ ↦ ξ) (p.1, fun _ ↦ p.2) ⟨p, hp, rfl⟩

/-- **Uniform convergence of adelic lattice sums.** For `f ∈ S(𝔸_K)` the series
`∑_{ξ ∈ K} |f (a (x + ξ))|` converges uniformly for `(a, x)` in a compact set of pairs of an idele
and an adele. -/
theorem tendstoUniformlyOn_tsum_norm_comp_mul_add_algebraMap {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) {S : Set (IdeleGroup (𝓞 K) K × 𝔸[K])} (hS : IsCompact S) :
    TendstoUniformlyOn
      (fun s p ↦ ∑ ξ ∈ s, ‖f ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ))‖)
      (fun p ↦ ∑' ξ : K, ‖f ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ))‖) Filter.atTop S := by
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_mul_add_algebraMap_le hf hS
  exact tendstoUniformlyOn_tsum hu fun ξ p hp ↦ (norm_norm _).trans_le (hfu ξ p hp)

/-- For `f ∈ S(𝔸_K)` the series `∑_{ξ ∈ K} f (a (x + ξ))` converges uniformly for `(a, x)` in a
compact set of pairs of an idele and an adele. -/
theorem tendstoUniformlyOn_tsum_comp_mul_add_algebraMap {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) {S : Set (IdeleGroup (𝓞 K) K × 𝔸[K])} (hS : IsCompact S) :
    TendstoUniformlyOn
      (fun s p ↦ ∑ ξ ∈ s, f ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ)))
      (fun p ↦ ∑' ξ : K, f ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ))) Filter.atTop S := by
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_mul_add_algebraMap_le hf hS
  exact tendstoUniformlyOn_tsum hu hfu

/-- For `f ∈ S(𝔸_K)` the function `(a, x) ↦ ∑_{ξ ∈ K} f (a (x + ξ))` of an idele and an adele is
continuous. -/
theorem continuous_tsum_comp_mul_add_algebraMap {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    Continuous fun p : IdeleGroup (𝓞 K) K × 𝔸[K] ↦
      ∑' ξ : K, f ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ)) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨S, hS, hpS⟩ := exists_compact_mem_nhds p
  obtain ⟨u, hu, hfu⟩ := exists_summable_forall_norm_comp_mul_add_algebraMap_le hf hS
  refine (continuousOn_tsum (fun ξ ↦ Continuous.continuousOn ?_) hu hfu).continuousAt hpS
  exact (continuous_of_mem_adeleSchwartzBruhat hf).comp
    ((Units.continuous_val.comp continuous_fst).mul (continuous_snd.add continuous_const))

/-- **The adelic theta function is continuous** on the idele class group, for `f ∈ S(𝔸_K)`. -/
theorem continuous_adelicTheta {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    Continuous (adelicTheta K f) := by
  have h := (continuous_tsum_comp_mul_add_algebraMap hf).comp
    (continuous_id.prodMk (continuous_const (y := (0 : 𝔸[K]))))
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    ((h.sub (continuous_const (y := f 0))).congr fun a ↦ ?_)
  simp only [Pi.sub_apply, Function.comp_apply, id_eq, zero_add]
  rw [tsum_comp_mul_algebraMap_eq_add_adelicTheta a hf, add_sub_cancel_left]

end Continuity

open MeasureTheory in
/-- A test function measurable on the ideles has measurable adelic theta function on idele
classes, with the series value zero on nonsummable orbits. -/
theorem measurable_adelicTheta
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [MeasurableMul (IdeleGroup (𝓞 K) K)]
    {f : 𝔸[K] → ℂ} (hf : Measurable fun a : IdeleGroup (𝓞 K) K ↦ f (a : 𝔸[K])) :
    Measurable (adelicTheta K f) := by
  apply QuotientGroup.measurable_from_quotient.mpr
  simp only [Function.comp_def, adelicTheta_mk]
  refine (StronglyMeasurable.tsum fun (u : Kˣ) ↦ ?_).measurable
  have hu := hf.comp (measurable_mul_const (IdeleGroup.unitEmbedding (𝓞 K) K u))
  simpa only [Function.comp_def, Units.val_mul, IdeleGroup.val_unitEmbedding_apply] using
    hu.stronglyMeasurable

end TauCeti.GlobalNumberFields
