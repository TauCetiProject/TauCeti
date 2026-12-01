/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Dilation
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.Topology.Algebra.InfiniteSum.Group
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice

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
compact set of pairs of an idele and an adele: at a fixed finite level its terms are dominated by
`C (1 + ‖ξ‖)^(-k)` on the lattice of a fractional ideal
(`exists_summable_forall_norm_comp_mul_add_algebraMap_le`). Hence `(a, x) ↦ ∑_{ξ ∈ K} f (a (x + ξ))`
is continuous, and so is `θ_f` on the idele class group (`continuous_adelicTheta`).

## Main definitions

* `TauCeti.GlobalNumberFields.adelicTheta`: the theta function `θ_f (c) = ∑_{ξ ∈ K^×} f (a ξ)`
  of a function `f` on `𝔸_K`, on the idele class group, for any representative `a` of `c`.

## Main results

* `TauCeti.GlobalNumberFields.tsum_comp_mul_algebraMap`: dilated Poisson summation for the
  normalized measure.
* `TauCeti.GlobalNumberFields.tsum_comp_mul_algebraMap_eq_inv_ideleNorm_mul_tsum`: the same in
  the self-dual normalization.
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

open IsDedekindDomain
open scoped nonZeroDivisors SchwartzMap

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-- For a compact set `S` of pairs `(a, x)` of an idele and an adele and a compact set `T` of finite
adeles, the `ξ ∈ K` with `a_f (x_f + ξ) - b ∈ T` for some `(a, x) ∈ S` lie in one fractional
ideal. -/
private theorem exists_forall_mem_fractionalIdeal {S : Set (IdeleGroup (𝓞 K) K × 𝔸[K])}
    (hS : IsCompact S) {T : Set 𝔸f} (hT : IsCompact T) (b : 𝔸f) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∀ p ∈ S, ∀ ξ : K,
      (p.1 : 𝔸[K]).2 * (p.2.2 + algebraMap K 𝔸f ξ) - b ∈ T →
        ξ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  let g : (IdeleGroup (𝓞 K) K × 𝔸[K]) × 𝔸f → 𝔸f :=
    fun q ↦ ((q.1.1⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 * (b + q.2) - q.1.2.2
  have hg : Continuous g :=
    ((continuous_snd.comp (Units.continuous_val.comp (continuous_inv.comp
      (continuous_fst.comp continuous_fst)))).mul (continuous_const.add continuous_snd)).sub
      (continuous_snd.comp (continuous_snd.comp continuous_fst))
  obtain ⟨t, ht⟩ :=
    FiniteAdeleRing.exists_subset_finiteAdelicIdeal_of_isCompact ((hS.prod hT).image hg)
  refine ⟨FiniteAdeleRing.toFractionalIdeal t, fun p hp ξ hξ ↦ ?_⟩
  rw [← FiniteAdeleRing.algebraMap_mem_finiteAdelicIdeal_iff]
  refine ht ⟨(p, _), ⟨hp, hξ⟩, ?_⟩
  have h1 : ((p.1⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).2 * (p.1 : 𝔸[K]).2 = 1 := by
    rw [← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, ← Units.val_mul,
      ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  simp only [g, add_sub_cancel, ← mul_assoc, h1, one_mul, add_sub_cancel_left]

open scoped Classical in
/-- Uniformly for `(a, x)` in a compact set of pairs of an idele and an adele, a Schwartz function
`φ` on the mixed space satisfies `‖φ (a_∞ (x_∞ + ξ))‖ ≤ C (1 + ‖ξ‖)^(-k)` for `ξ ∈ K`. -/
private theorem exists_forall_norm_le_one_add_norm_pow_inv (φ : 𝓢(mixedEmbedding.mixedSpace K, ℂ))
    (k : ℕ) {S : Set (IdeleGroup (𝓞 K) K × 𝔸[K])} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ ξ : K,
      ‖φ (eMixed ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ)).1)‖ ≤
        C * ((1 + ‖mixedEmbedding K ξ‖) ^ k)⁻¹ := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (f := fun p ↦
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((p.1⁻¹ : IdeleGroup (𝓞 K) K) : 𝔸[K]).1)
    ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp (continuous_fst.comp
      (Units.continuous_val.comp (continuous_inv.comp continuous_fst)))).continuousOn
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn (f := fun p ↦ eMixed p.2.1)
    ((InfiniteAdeleRing.continuousAddEquivMixedSpace K).continuous.comp
      (continuous_fst.comp continuous_snd)).continuousOn
  obtain ⟨D, hD⟩ : ∃ D, ∀ y, (1 + ‖y‖) ^ k * ‖φ y‖ ≤ D :=
    ⟨_, fun y ↦ by
      simpa using φ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl y⟩
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 0)
  refine ⟨D * ((1 + max R 0) * (1 + max M 0)) ^ k, by positivity, fun p hp ξ ↦ ?_⟩
  set z := eMixed p.2.1 + mixedEmbedding K ξ
  set y := (IdeleGroup.toMixedUnits (𝓞 K) K p.1 : mixedEmbedding.mixedSpace K) * z
  have hy : eMixed ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ)).1 = y := by
    rw [AdeleRing.fst_mul, continuousAddEquivMixedSpace_mul, AdeleRing.fst_add, map_add,
      AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst]
  -- `z = a_∞⁻¹ y`, so `‖z‖ ≤ M ‖y‖`, and Peetre's inequality bounds `1 + ‖ξ‖` by `1 + ‖y‖`.
  have hz : ‖z‖ ≤ max M 0 * ‖y‖ := by
    have : z = (IdeleGroup.toMixedUnits (𝓞 K) K p.1⁻¹ : mixedEmbedding.mixedSpace K) * y := by
      rw [map_inv, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this, IdeleGroup.coe_toMixedUnits]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((hM p hp).trans
      (le_max_left _ _)) (norm_nonneg _))
  have hξ : 1 + ‖mixedEmbedding K ξ‖ ≤ (1 + max R 0) * (1 + max M 0) * (1 + ‖y‖) := by
    have h1 : ‖mixedEmbedding K ξ‖ ≤ ‖z‖ + max R 0 := by
      have := norm_sub_le z (eMixed p.2.1)
      rw [add_sub_cancel_left] at this
      linarith [(hR p hp).trans (le_max_left R 0)]
    nlinarith [norm_nonneg y, norm_nonneg z, le_max_right R 0, le_max_right M 0,
      mul_nonneg (le_max_right M 0) (norm_nonneg y)]
  have hpos : 0 < (1 + ‖mixedEmbedding K ξ‖) ^ k := by positivity
  rw [hy, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖φ y‖ * (1 + ‖mixedEmbedding K ξ‖) ^ k
      ≤ ‖φ y‖ * (((1 + max R 0) * (1 + max M 0)) ^ k * (1 + ‖y‖) ^ k) := by
        rw [← mul_pow]
        gcongr
    _ = ((1 + max R 0) * (1 + max M 0)) ^ k * ((1 + ‖y‖) ^ k * ‖φ y‖) := by ring
    _ ≤ ((1 + max R 0) * (1 + max M 0)) ^ k * D := by gcongr; exact hD y
    _ = D * ((1 + max R 0) * (1 + max M 0)) ^ k := mul_comm _ _

open scoped Classical in
/-- `ξ ↦ (1 + ‖ξ‖)^(-k)` on a fractional ideal `I`, extended by zero to `K`, is summable over `K`
once `k` exceeds the rank of the lattice of `I`. -/
private theorem summable_indicator_one_add_norm_pow_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {k : ℕ}
    (hk : Module.finrank ℤ (mixedEmbedding.idealLattice K I) < k) :
    Summable (((I : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator
      fun ξ ↦ ((1 + ‖mixedEmbedding K ξ‖) ^ k)⁻¹) := by
  rw [← summable_subtype_iff_indicator]
  let e : ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) ≃ mixedEmbedding.idealLattice K I :=
    (Equiv.subtypeEquivRight fun _ ↦
      SetLike.mem_coe.trans FractionalIdeal.mem_coeToSubmodule.symm).trans
      (mixedEmbedding.idealLatticeEquiv I)
  refine (e.summable_iff.2 (ZLattice.summable_one_add_norm_pow_inv _ hk)).congr fun x ↦ ?_
  simp [e]

open scoped Classical in
/-- The uniform bound of `exists_summable_forall_norm_comp_mul_add_algebraMap_le` for a generator
`φ ⊗ 1_{b + L}` of `S(𝔸_K)`. -/
private theorem exists_summable_forall_norm_adeleTensor_le (φ : 𝓢(mixedEmbedding.mixedSpace K, ℂ))
    (L : OpenAddSubgroup 𝔸f) (b : 𝔸f) (hL : IsCompact (L : Set 𝔸f))
    {S : Set (IdeleGroup (𝓞 K) K × 𝔸[K])} (hS : IsCompact S) :
    ∃ u : K → ℝ, Summable u ∧ ∀ ξ : K, ∀ p ∈ S,
      ‖adeleTensor K φ (fun y ↦ (L : Set 𝔸f).indicator 1 (y - b))
        ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ))‖ ≤ u ξ := by
  obtain ⟨I, hI⟩ := exists_forall_mem_fractionalIdeal hS hL b
  obtain ⟨C, hC0, hC⟩ := exists_forall_norm_le_one_add_norm_pow_inv φ
    (Module.finrank ℤ (mixedEmbedding.idealLattice K I) + 1) hS
  refine ⟨fun ξ ↦ C * ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator
    (fun ξ ↦ ((1 + ‖mixedEmbedding K ξ‖) ^
      (Module.finrank ℤ (mixedEmbedding.idealLattice K I) + 1))⁻¹) ξ,
    (summable_indicator_one_add_norm_pow_inv I (Nat.lt_succ_self _)).mul_left C,
    fun ξ p hp ↦ ?_⟩
  dsimp only
  rw [adeleTensor_apply, norm_mul]
  by_cases hm : (p.1 : 𝔸[K]).2 * (p.2.2 + algebraMap K 𝔸f ξ) - b ∈ (L : Set 𝔸f)
  · have hξ : ξ ∈ ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) := hI p hp ξ hm
    rw [Set.indicator_of_mem hξ]
    have hm' : ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ)).2 - b ∈ (L : Set 𝔸f) := by
      simpa only [AdeleRing.snd_mul, AdeleRing.snd_add, AdeleRing.algebraMap_snd_def] using hm
    rw [Set.indicator_of_mem hm', Pi.one_apply, norm_one, mul_one]
    exact hC p hp ξ
  · have hm' : ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ)).2 - b ∉ (L : Set 𝔸f) := by
      simpa only [AdeleRing.snd_mul, AdeleRing.snd_add, AdeleRing.algebraMap_snd_def] using hm
    rw [Set.indicator_of_notMem hm', norm_zero, mul_zero]
    exact mul_nonneg hC0 (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)

/-- **Uniform domination of adelic lattice sums.** For `f ∈ S(𝔸_K)` and a compact set `S` of pairs
`(a, x)` of an idele and an adele, there is a summable `u` on `K` with `‖f (a (x + ξ))‖ ≤ u (ξ)`
for all `ξ ∈ K` and `(a, x) ∈ S`. -/
theorem exists_summable_forall_norm_comp_mul_add_algebraMap_le {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) {S : Set (IdeleGroup (𝓞 K) K × 𝔸[K])} (hS : IsCompact S) :
    ∃ u : K → ℝ, Summable u ∧ ∀ ξ : K, ∀ p ∈ S,
      ‖f ((p.1 : 𝔸[K]) * (p.2 + algebraMap K 𝔸[K] ξ))‖ ≤ u ξ := by
  induction hf using adeleSchwartzBruhat_induction with
  | tensor φ L b hL => exact exists_summable_forall_norm_adeleTensor_le φ L b hL hS
  | zero => exact ⟨0, summable_zero, fun _ _ _ ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨u, hu, hfu⟩ := hf
    obtain ⟨v, hv, hgv⟩ := hg
    exact ⟨u + v, hu.add hv, fun ξ p hp ↦
      (norm_add_le _ _).trans (add_le_add (hfu ξ p hp) (hgv ξ p hp))⟩
  | smul c f _ hf =>
    obtain ⟨u, hu, hfu⟩ := hf
    exact ⟨fun ξ ↦ ‖c‖ * u ξ, hu.mul_left _, fun ξ p hp ↦ by
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hfu ξ p hp) (norm_nonneg c)⟩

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

end TauCeti.GlobalNumberFields
