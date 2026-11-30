/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.Topology.Algebra.Support

/-!
# Poisson summation on the adeles of a number field

Let `K` be a number field with adeles `𝔸_K = K_∞ × 𝔸_f`, `S(𝔸_K)` the adelic Schwartz–Bruhat
space and `𝓕 f (y) = ∫ ψ (-x y) f (x) dμ_𝔸 (x)` the adelic Fourier transform of
`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat`, for the standard
character `ψ` and the normalized Haar measure `μ_𝔸 = μ_∞ × μ_f`. This file proves **Poisson
summation** for the lattice `K ⊂ 𝔸_K`: for `f ∈ S(𝔸_K)` both `γ ↦ f γ` and `γ ↦ 𝓕 f γ` are
summable over `K`, and
`∑_{γ ∈ K} 𝓕 f (γ) = |d_K|^(1/2) ∑_{γ ∈ K} f (γ)` (`tsum_adeleFourier_algebraMap`).

The constant `|d_K|^(1/2)` is the covolume of `K` in `𝔸_K` for the normalized measure, although
that volume is not computed here: it appears through the covolumes of ideal lattices. For the
self-dual measure `|d_K|^(-1/2) μ_𝔸`, whose transform is `f̂ = |d_K|^(-1/2) 𝓕 f`, the
identity reads `∑_{γ ∈ K} f (γ) = ∑_{γ ∈ K} f̂ (γ)` (`tsum_algebraMap_eq_tsum_adeleFourier`).

The proof reduces to generators. Both sides are linear in `f`, and a generator `φ ⊗ 1_{a + L}`
is a finite combination of tensors `φ ⊗ 1_{b + I Ô}` with `I` a fractional ideal and, by the
density of `K` in `𝔸_f`, `b ∈ K`. For such a tensor the `K`-points of the support are `b + I`,
so the left sum is `∑_{x ∈ I} φ (σ (b + x))` over the lattice `σ(I)` of the mixed space. The
finite transform is `μ_f(I Ô) ψ_f (-b y) 1_{𝔇⁻¹ I⁻¹ Ô} (y)`, whose `K`-points are the trace dual
`I^∨ = 𝔇⁻¹ I⁻¹`, and on `K` the phase `ψ_f (-b γ)` is `exp (-2πi Tr (b γ))`. The Euclidean
dual of `σ(I)` is `traceToEuclidean K (σ(I^∨))`
(`TauCeti.NumberField.mixedEmbedding.mixedDual_idealLattice`), so Poisson summation on the mixed
space (`TauCeti.NumberField.mixedEmbedding.tsum_eq_tsum_mixedDual_mixedFourier`) applies. The
constants combine as `μ_f(I Ô) · 2^{r₂} · covol σ(I) = N(I)⁻¹ · 2^{r₂} · N(I) 2^{-r₂} |d_K|^(1/2)`,
using `μ_f(I Ô) = N(I)⁻¹` (`TauCeti.GlobalNumberFields.finiteAdeleHaar_real_finiteAdelicIdeal`)
and Mathlib's `NumberField.mixedEmbedding.covolume_idealLattice`.

## Main results

* `TauCeti.GlobalNumberFields.summable_algebraMap_of_mem_adeleSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.summable_adeleFourier_algebraMap`: summability over `K`.
* `TauCeti.GlobalNumberFields.tsum_adeleFourier_algebraMap`: Poisson summation,
  `∑_{γ ∈ K} 𝓕 f (γ) = |d_K|^(1/2) ∑_{γ ∈ K} f (γ)`.
* `TauCeti.GlobalNumberFields.tsum_algebraMap_eq_tsum_adeleFourier`: the same identity in the
  self-dual normalization, `∑_{γ ∈ K} f (γ) = ∑_{γ ∈ K} |d_K|^(-1/2) 𝓕 f (γ)`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in
  Mathematics 186, Springer, 1999, Chapter 5.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  NumberField.mixedEmbedding NumberField.InfinitePlace SchwartzMap Set Function
open TauCeti.NumberField.mixedEmbedding
open scoped NumberField.AdeleRing nonZeroDivisors Real

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-- The inverse different `𝔇⁻¹ = FractionalIdeal.dual ℤ ℚ 1` of `K`, as a unit. -/
local notation "𝔇⁻¹" => Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
  (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

/-! ### Points of `K` -/

/-- The trace dual of `I` is `𝔇⁻¹ I⁻¹`. -/
private theorem coe_dual_mul_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((𝔇⁻¹ * I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val,
    ← FractionalIdeal.dual_eq_mul_inv]

/-- The points of a fractional ideal `I`, as a subset of `K`, are in bijection with its lattice
`σ(I)` by the mixed embedding. -/
private def coeIdealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) ≃ idealLattice K I :=
  (Equiv.subtypeEquivRight fun _ ↦
    SetLike.mem_coe.trans FractionalIdeal.mem_coeToSubmodule.symm).trans (idealLatticeEquiv I)

private theorem coe_coeIdealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (x : ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K)) :
    (coeIdealLatticeEquiv I x : mixedSpace K) = mixedEmbedding K x := by
  simp [coeIdealLatticeEquiv]

/-- `|d_K|^(1/2) ≠ 0`. -/
private theorem sqrt_abs_discr_ne_zero : √|(discr K : ℝ)| ≠ 0 :=
  (Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K)))).ne'

open scoped Classical in
/-- At a point of `K`, the indicator of an adelic ideal `I Ô` is the indicator of `I`. -/
private theorem indicator_finiteAdelicIdeal_algebraMap (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (g : 𝔸f → ℂ) (γ : K) :
    (finiteAdelicIdeal I : Set 𝔸f).indicator g (algebraMap K 𝔸f γ) =
      ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator (fun x ↦ g (algebraMap K 𝔸f x)) γ := by
  simp only [Set.indicator_apply, SetLike.mem_coe, algebraMap_mem_finiteAdelicIdeal_iff]

open scoped Classical in
/-- The indicator of a coset `y + I Ô` depends only on the coset. -/
private theorem indicator_finiteAdelicIdeal_sub_congr (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {y y' : 𝔸f} (h : y - y' ∈ finiteAdelicIdeal I) (x : 𝔸f) :
    (finiteAdelicIdeal I : Set 𝔸f).indicator (1 : 𝔸f → ℂ) (x - y') =
      (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - y) := by
  have hiff : x - y' ∈ finiteAdelicIdeal I ↔ x - y ∈ finiteAdelicIdeal I := by
    rw [← sub_add_sub_cancel x y y', add_mem_cancel_right h]
  simp only [Set.indicator_apply, SetLike.mem_coe, Pi.one_apply, hiff]

/-- On `K`, the finite character `ψ_f (-b γ)` is the phase `exp (2πi ⟨σ b, -T (σ γ)⟩)`. -/
private theorem finiteAdeleAddChar_neg_algebraMap_mul (b γ : K) :
    (finiteAdeleAddChar K (-(algebraMap K 𝔸f b * algebraMap K 𝔸f γ)) : ℂ) =
      Complex.exp (2 * π * Complex.I * mixedInner K (mixedEmbedding K b)
        (-traceToEuclidean K (mixedEmbedding K γ))) := by
  rw [← map_mul, ← map_neg, finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply,
    Real.fourierChar_apply, mixedInner_neg_right, mixedInner_mixedEmbedding_traceToEuclidean,
    map_neg]
  congr 1
  push_cast
  ring

/-! ### Poisson summation for a generator -/

open scoped Classical in
/-- At `b + x` with `b, x ∈ K`, the generator `φ ⊗ 1_{b + I Ô}` is `1_I (x) φ (σ b + σ x)`. -/
private theorem adeleTensor_indicator_algebraMap_add (φ : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b x : K) :
    adeleTensor K φ (fun y ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (y - algebraMap K 𝔸f b))
        (algebraMap K 𝔸[K] (b + x)) =
      ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator
        (fun x ↦ φ (mixedEmbedding K b + mixedEmbedding K x)) x := by
  rw [adeleTensor_apply, AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst,
    AdeleRing.algebraMap_snd_def, ← map_sub, add_sub_cancel_left,
    indicator_finiteAdelicIdeal_algebraMap]
  simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero, map_add]

open scoped Classical in
/-- At `γ ∈ K`, the transform of the generator `φ ⊗ 1_{b + I Ô}` is supported on the trace dual
`I^∨ = 𝔇⁻¹ I⁻¹`, where it is `μ_f(I Ô) 2^{r₂} 𝓕 φ (m) exp (2πi ⟨σ b, m⟩)` at
`m = -T (σ γ)`. -/
private theorem adeleFourier_adeleTensor_indicator_algebraMap (φ : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b γ : K) :
    adeleFourier K (adeleTensor K φ
        (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - algebraMap K 𝔸f b)))
        (algebraMap K 𝔸[K] γ) =
      (((𝔇⁻¹ * I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator
        (fun γ ↦ ((finiteAdeleHaar K).real (finiteAdelicIdeal I) : ℂ) * 2 ^ nrComplexPlaces K *
          (mixedFourier K φ (-traceToEuclidean K (mixedEmbedding K γ)) *
            Complex.exp (2 * π * Complex.I * mixedInner K (mixedEmbedding K b)
              (-traceToEuclidean K (mixedEmbedding K γ))))) γ := by
  rw [adeleFourier_adeleTensor, adeleTensor_apply,
    AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst, AdeleRing.algebraMap_snd_def,
    finiteAdeleFourier_indicator_sub, indicator_finiteAdelicIdeal_algebraMap,
    mixedSchwartzFourier_apply, Circle.smul_def, finiteAdeleAddChar_neg_algebraMap_mul]
  simp only [Set.indicator_apply, smul_eq_mul, mul_ite, mul_zero]
  congr 1
  ring

open scoped Classical in
/-- The dual side of Poisson summation over the lattice `σ(I)` of a fractional ideal is
summable. -/
private theorem summable_mixedFourier_mul_mixedDual_idealLattice (φ : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (v : mixedSpace K) :
    Summable fun m : mixedDual K (idealLattice K I) ↦
      mixedFourier K φ m * Complex.exp (2 * π * Complex.I * mixedInner K v m) := by
  let e := (idealLatticeEquivMixedDual (coe_dual_mul_inv I)).trans (Equiv.neg _)
  refine e.summable_iff.1 (Summable.of_norm_bounded (ZLattice.summable_norm_poisson_left
    (idealLattice K (𝔇⁻¹ * I⁻¹)) (mixedSchwartzFourier K φ) 0) fun ℓ ↦ ?_)
  have hphase (m : mixedSpace K) :
      ‖Complex.exp (2 * π * Complex.I * mixedInner K v m)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hr : (1 : ℝ) ≤ ‖(2 ^ nrComplexPlaces K : ℂ)‖ := by
    rw [norm_pow, Complex.norm_ofNat]
    exact one_le_pow₀ one_le_two
  simp only [comp_apply, e, Equiv.trans_apply, Equiv.neg_apply, NegMemClass.coe_neg,
    coe_idealLatticeEquivMixedDual, norm_mul, hphase, mul_one, zero_add,
    mixedSchwartzFourier_apply, _root_.norm_smul]
  exact le_mul_of_one_le_left (norm_nonneg _) hr

open scoped Classical in
/-- The constant of Poisson summation over `σ(I)`:
`|d_K|^(1/2) covol(σ(I))⁻¹ = μ_f(I Ô) 2^{r₂}`. -/
private theorem sqrt_abs_discr_mul_inv_covolume_idealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (√|(discr K : ℝ)| : ℂ) * (ZLattice.covolume (idealLattice K I) : ℂ)⁻¹ =
      ((finiteAdeleHaar K).real (finiteAdelicIdeal I) : ℂ) * 2 ^ nrComplexPlaces K := by
  rw [covolume_idealLattice K I, finiteAdeleHaar_real_finiteAdelicIdeal I]
  -- With `√|d_K| ≠ 0` stated in `ℂ` and `(2⁻¹) ^ r` written as `(2 ^ r)⁻¹`, `field_simp`
  -- clears every factor and closes the goal.
  have hs : (√|(discr K : ℝ)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sqrt_abs_discr_ne_zero (K := K))
  push_cast
  simp only [inv_pow]
  field_simp

open scoped Classical in
/-- **Poisson summation for `φ ⊗ 1_{b + I Ô}` with `b ∈ K`**, both sums as `HasSum`: the
`K`-sum of the function is the lattice sum `∑_{ℓ ∈ σ(I)} φ (σ b + ℓ)`, and the `K`-sum of its
transform is `|d_K|^(1/2)` times it. -/
private theorem hasSum_adeleTensor_indicator_algebraMap (φ : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : K) :
    HasSum (fun γ : K ↦ adeleTensor K φ
        (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - algebraMap K 𝔸f b))
        (algebraMap K 𝔸[K] γ))
      (∑' ℓ : idealLattice K I, φ (mixedEmbedding K b + ℓ)) ∧
    HasSum (fun γ : K ↦ adeleFourier K (adeleTensor K φ
        (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - algebraMap K 𝔸f b)))
        (algebraMap K 𝔸[K] γ))
      ((√|(discr K : ℝ)| : ℂ) * ∑' ℓ : idealLattice K I, φ (mixedEmbedding K b + ℓ)) := by
  constructor
  · -- Write `γ = b + x`: the summand is `1_I (x) φ (σ b + σ x)`, and `x ↦ σ x` maps `I` onto
    -- `σ(I)`.
    rw [← (Equiv.addLeft b).hasSum_iff]
    simp only [comp_def, Equiv.coe_addLeft, adeleTensor_indicator_algebraMap_add]
    rw [← hasSum_subtype_iff_indicator]
    simpa only [comp_def, coe_coeIdealLatticeEquiv] using
      ((coeIdealLatticeEquiv I).hasSum_iff
        (f := fun ℓ : idealLattice K I ↦ φ (mixedEmbedding K b + ℓ))).2
        (ZLattice.summable_poisson_left (idealLattice K I) φ (mixedEmbedding K b)).hasSum
  · -- The summand lives on `I^∨`, which `x ↦ -T (σ x)` maps onto the Euclidean dual of `σ(I)`;
    -- conclude by Poisson summation on the mixed space.
    rw [tsum_eq_tsum_mixedDual_mixedFourier K (idealLattice K I) φ, ← mul_assoc,
      sqrt_abs_discr_mul_inv_covolume_idealLattice]
    simp only [adeleFourier_adeleTensor_indicator_algebraMap]
    rw [← hasSum_subtype_iff_indicator]
    let e := (coeIdealLatticeEquiv (𝔇⁻¹ * I⁻¹)).trans
      ((idealLatticeEquivMixedDual (coe_dual_mul_inv I)).trans (Equiv.neg _))
    have h := ((summable_mixedFourier_mul_mixedDual_idealLattice φ I
      (mixedEmbedding K b)).hasSum.mul_left
        (((finiteAdeleHaar K).real (finiteAdelicIdeal I) : ℂ) * 2 ^ nrComplexPlaces K))
    rw [← e.hasSum_iff] at h
    simpa only [comp_def, e, Equiv.trans_apply, Equiv.neg_apply, NegMemClass.coe_neg,
      coe_idealLatticeEquivMixedDual, coe_coeIdealLatticeEquiv] using h

open scoped Classical in
/-- Poisson summation for `φ ⊗ 1_{y + I Ô}` with `y` any finite adele: since `K` is dense in
`𝔸_f`, the coset `y + I Ô` is `b + I Ô` for some `b ∈ K`. -/
private theorem exists_hasSum_adeleTensor_indicator (φ : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : 𝔸f) :
    ∃ S : ℂ, HasSum (fun γ : K ↦ adeleTensor K φ
        (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - y)) (algebraMap K 𝔸[K] γ)) S ∧
      HasSum (fun γ : K ↦ adeleFourier K (adeleTensor K φ
        (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - y))) (algebraMap K 𝔸[K] γ))
        ((√|(discr K : ℝ)| : ℂ) * S) := by
  obtain ⟨b, hb⟩ : ∃ b : K, algebraMap K 𝔸f b - y ∈ finiteAdelicIdeal I :=
    (denseRange_algebraMap (𝓞 K) K).exists_mem_open
      ((isOpen_finiteAdelicIdeal I).preimage (continuous_sub_right y)) ⟨y, by simp⟩
  simp only [indicator_finiteAdelicIdeal_sub_congr I hb]
  exact ⟨_, hasSum_adeleTensor_indicator_algebraMap φ I b⟩

/-! ### Poisson summation on `S(𝔸_K)` -/

open scoped Classical in
/-- Poisson summation for a generator `φ ⊗ 1_{a + L}` of `S(𝔸_K)`, with the sum of the function
over `K` as an existential. -/
private theorem exists_hasSum_adeleTensor_indicator_openAddSubgroup (φ : 𝓢(mixedSpace K, ℂ))
    (L : OpenAddSubgroup 𝔸f) (a : 𝔸f) (hL : IsCompact (L : Set 𝔸f)) :
    ∃ S : ℂ, HasSum (fun γ : K ↦ adeleTensor K φ
        (fun x ↦ (L : Set 𝔸f).indicator 1 (x - a)) (algebraMap K 𝔸[K] γ)) S ∧
      HasSum (fun γ : K ↦ adeleFourier K (adeleTensor K φ
        (fun x ↦ (L : Set 𝔸f).indicator 1 (x - a))) (algebraMap K 𝔸[K] γ))
        ((√|(discr K : ℝ)| : ℂ) * S) := by
  -- Expand `1_{a + L}` in cosets of one adelic ideal `t Ô` and use the generator case.
  obtain ⟨t, s, hs⟩ := exists_eq_sum_indicator_finiteAdelicIdeal
    (g := fun x ↦ (L : Set 𝔸f).indicator (1 : 𝔸f → ℂ) (x - a))
    (L.isLocallyConstant_indicator_sub a) (hL.hasCompactSupport_indicator_sub 1 a)
  set g : 𝔸f → ℂ := fun x ↦ (L : Set 𝔸f).indicator 1 (x - a)
  set U := finiteAdelicIdeal (toFractionalIdeal t)
  set F : 𝔸f → 𝔸[K] → ℂ := fun y ↦ adeleTensor K φ fun x ↦ (U : Set 𝔸f).indicator 1 (x - y)
  have hFmem (y : 𝔸f) : F y ∈ adeleSchwartzBruhat K :=
    adeleTensor_mem_adeleSchwartzBruhat φ
      (OpenAddSubgroup.isLocallyConstant_indicator_sub
        ⟨U.toAddSubgroup, isOpen_finiteAdelicIdeal _⟩ y)
      ((Units.isCompact_finiteAdelicIdeal (toFractionalIdeal t)).hasCompactSupport_indicator_sub
        1 y)
  have heq : adeleTensor K φ g = ∑ y ∈ s, g y • F y := by
    ext x
    rw [adeleTensor_apply]
    simp only [g]
    rw [hs x.2, Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, F, adeleTensor_apply, Set.indicator_apply,
      Pi.one_apply]
    split_ifs <;> ring
  have hlin : adeleFourier K (∑ y ∈ s, g y • F y) = ∑ y ∈ s, g y • adeleFourier K (F y) := by
    have h := congrArg Subtype.val (map_sum (adeleSchwartzBruhatFourier K)
      (fun y ↦ g y • (⟨F y, hFmem y⟩ : adeleSchwartzBruhat K)) s)
    simpa only [map_smul, Submodule.coe_sum, Submodule.coe_smul,
      coe_adeleSchwartzBruhatFourier] using h
  choose S hS using fun y ↦ exists_hasSum_adeleTensor_indicator φ (toFractionalIdeal t) y
  refine ⟨∑ y ∈ s, g y * S y, ?_, ?_⟩
  · rw [heq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hasSum_sum fun y _ ↦ (hS y).1.mul_left (g y)
  · rw [heq, hlin, Finset.mul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine hasSum_sum fun y _ ↦ ?_
    rw [mul_left_comm]
    exact (hS y).2.mul_left (g y)

open scoped Classical in
/-- Poisson summation on `S(𝔸_K)`, with the sum of `f` over `K` as an existential: both
`K`-sums converge and the transform's sum is `|d_K|^(1/2)` times the function's. -/
private theorem exists_hasSum_of_mem_adeleSchwartzBruhat {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    ∃ S : ℂ, HasSum (fun γ : K ↦ f (algebraMap K 𝔸[K] γ)) S ∧
      HasSum (fun γ : K ↦ adeleFourier K f (algebraMap K 𝔸[K] γ))
        ((√|(discr K : ℝ)| : ℂ) * S) := by
  induction hf using adeleSchwartzBruhat_induction with
  | tensor φ L a hL => exact exists_hasSum_adeleTensor_indicator_openAddSubgroup φ L a hL
  | zero => exact ⟨0, by simp [hasSum_zero], by simp [hasSum_zero]⟩
  | add f g hf hg hFf hFg =>
    obtain ⟨S, h1, h2⟩ := hFf
    obtain ⟨T, h3, h4⟩ := hFg
    refine ⟨S + T, h1.add h3, ?_⟩
    rw [adeleFourier_add (integrable_of_mem_adeleSchwartzBruhat hf)
      (integrable_of_mem_adeleSchwartzBruhat hg), mul_add]
    exact h2.add h4
  | smul c f _ hFf =>
    obtain ⟨S, h1, h2⟩ := hFf
    refine ⟨c * S, h1.mul_left c, ?_⟩
    rw [adeleFourier_smul, mul_left_comm]
    exact h2.mul_left c

/-- **Adelic Schwartz–Bruhat functions are summable over `K`.** -/
theorem summable_algebraMap_of_mem_adeleSchwartzBruhat {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) : Summable fun γ : K ↦ f (algebraMap K 𝔸[K] γ) :=
  (exists_hasSum_of_mem_adeleSchwartzBruhat hf).choose_spec.1.summable

/-- **The adelic transform of a Schwartz–Bruhat function is summable over `K`.** -/
theorem summable_adeleFourier_algebraMap {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    Summable fun γ : K ↦ adeleFourier K f (algebraMap K 𝔸[K] γ) :=
  (exists_hasSum_of_mem_adeleSchwartzBruhat hf).choose_spec.2.summable

/-- **Poisson summation on the adeles**, as a `HasSum`: for `f ∈ S(𝔸_K)`, the transform `𝓕 f`
for the normalized measure sums over `K` to `|d_K|^(1/2) ∑_{γ ∈ K} f (γ)`. -/
theorem hasSum_adeleFourier_algebraMap {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    HasSum (fun γ : K ↦ adeleFourier K f (algebraMap K 𝔸[K] γ))
      ((√|(discr K : ℝ)| : ℂ) * ∑' γ : K, f (algebraMap K 𝔸[K] γ)) := by
  obtain ⟨S, h1, h2⟩ := exists_hasSum_of_mem_adeleSchwartzBruhat hf
  rwa [h1.tsum_eq]

/-- **Poisson summation on the adeles.** For an adelic Schwartz–Bruhat function `f` and its
transform `𝓕 f (y) = ∫ ψ (-x y) f (x) dμ_𝔸 (x)` for the standard character and the normalized Haar
measure, `∑_{γ ∈ K} 𝓕 f (γ) = |d_K|^(1/2) ∑_{γ ∈ K} f (γ)`; both series converge
(`summable_algebraMap_of_mem_adeleSchwartzBruhat`, `summable_adeleFourier_algebraMap`). The
factor `|d_K|^(1/2)` is the covolume of `K` in `𝔸_K` for the normalized measure. -/
theorem tsum_adeleFourier_algebraMap {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    ∑' γ : K, adeleFourier K f (algebraMap K 𝔸[K] γ) =
      (√|(discr K : ℝ)| : ℂ) * ∑' γ : K, f (algebraMap K 𝔸[K] γ) :=
  (hasSum_adeleFourier_algebraMap hf).tsum_eq

/-- **Poisson summation in the self-dual normalization.** For the self-dual measure
`|d_K|^(-1/2) μ_𝔸` the transform is `f̂ = |d_K|^(-1/2) 𝓕 f`, and
`∑_{γ ∈ K} f (γ) = ∑_{γ ∈ K} f̂ (γ)`. -/
theorem tsum_algebraMap_eq_tsum_adeleFourier {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    ∑' γ : K, f (algebraMap K 𝔸[K] γ) =
      ∑' γ : K, (√|(discr K : ℝ)| : ℂ)⁻¹ * adeleFourier K f (algebraMap K 𝔸[K] γ) := by
  rw [tsum_mul_left, tsum_adeleFourier_algebraMap hf,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 sqrt_abs_discr_ne_zero)]

end TauCeti.GlobalNumberFields
