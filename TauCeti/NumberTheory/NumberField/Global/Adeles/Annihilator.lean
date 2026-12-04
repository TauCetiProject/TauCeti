/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# A number field is its own annihilator in its adeles

Let `K` be a number field with adele ring `𝔸 = K∞ × 𝔸ᶠ` and standard additive character
`ψ = adeleAddChar K`, `ψ (x) = exp (-2πi ∑_w Tr_{K_w/ℝ} x_w) · ψ_f (x_f)`, which is trivial on `K`.
This file proves that `K` is exactly its own annihilator under the pairing `(x, y) ↦ ψ (x y)`:
an adele `y` with `ψ (ξ y) = 1` for every `ξ ∈ K` lies in `K`. It follows that the pairing is
nondegenerate: `ψ` is a primitive character, so it is nontrivial and `y ↦ (x ↦ ψ (x y))` is
injective.

The proof is elementary and uses no Pontryagin duality.

* The values of `ψ_f` are `exp (2πi q)` with `q` rational
  (`exists_finiteAdeleAddChar_eq_fourierChar`), since by strong approximation every finite adele
  is an element of `K` plus an integral finite adele. So if `ψ (ξ y) = 1` for all
  `ξ ∈ K`, every trace `∑_w Tr_{K_w/ℝ} (ξ y_∞)_w` is rational.
* An infinite adele all of whose traces against `K` are rational lies in `K`. Read in the mixed
  space `ℝ^{r₁} × ℂ^{r₂}`, the trace of `ξ y_∞` is the Euclidean pairing of `y_∞` against
  `traceToEuclidean K (σ ξ)` (`infiniteAdeleTrace_algebraMap_mul`), and a point of the mixed space
  whose pairings against `K` are rational lies in `K`
  (`exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast`, in
  `TauCeti.NumberField.mixedEmbedding`).
* Subtracting that element of `K`, the finite part `z` satisfies `ψ_f (ξ z) = 1` for every
  `ξ ∈ K`, hence for every finite adele `ξ` because `K` is dense in `𝔸ᶠ`. By the annihilator of
  `Ô` under `ψ_f` (`forall_finiteAdeleAddChar_mul_eq_one_iff`), all multiples of `z` lie in
  `𝔇⁻¹ Ô`; multiplying by an element of the different, all multiples of `z` by elements of `K` are
  integral, which forces `z = 0`
  (`IsDedekindDomain.FiniteAdeleRing.eq_zero_of_forall_algebraMap_mul_mem_integralAdeles`).

## Main results

* `TauCeti.GlobalNumberFields.eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one`: a finite
  adele `z` with `ψ_f (ξ z) = 1` for every `ξ ∈ K` is zero.
* `TauCeti.GlobalNumberFields.infiniteAdeleTrace_algebraMap_mul`: the trace of `ξ x` is the
  Euclidean pairing of `x` against `traceToEuclidean K (σ ξ)` in the mixed space.
* `TauCeti.GlobalNumberFields.exists_algebraMap_eq_of_forall_infiniteAdeleTrace_mul_eq_ratCast`: an
  infinite adele whose traces against `K` are all rational lies in `K`.
* `TauCeti.GlobalNumberFields.forall_adeleAddChar_algebraMap_mul_eq_one_iff`: **`K^⊥ = K`**, an
  adele `y` satisfies `ψ (ξ y) = 1` for all `ξ ∈ K` exactly when `y ∈ K`.
* `TauCeti.GlobalNumberFields.forall_adeleAddChar_sum_mul_eq_one_iff`: the same for `K^n ⊂ 𝔸^n`
  with the pairing `ψ (∑_i ξ_i y_i)`.
* `TauCeti.GlobalNumberFields.isPrimitive_adeleAddChar`: the pairing `ψ (x y)` on `𝔸` is
  nondegenerate, that is, `ψ` is primitive. Hence `ψ` is nontrivial
  (`AddChar.IsPrimitive.ne_one`) and `y ↦ (x ↦ ψ (x y))` is injective
  (`AddChar.to_mulShift_inj_of_isPrimitive`).

The character `x ↦ ψ (-x)` has the same kernel, so all statements here hold for it as well.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, Thesis (1950), in
  J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory* (1967), Theorem 4.1.4.

The argument follows grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic PBC),
file `grh/src/Lib/Adelic/Adeles/StrongApproximation.lean`, where it is proved for totally complex
fields through chosen complex embeddings; here it is stated for every number field. In this file,
`eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one` adapts `New.eq_of_forall_ψf_mul_eq`,
`infiniteAdeleTrace_algebraMap_mul` plays the role of `New.trace_eq_sum_Φ`,
`exists_algebraMap_eq_of_forall_infiniteAdeleTrace_mul_eq_ratCast` and
`forall_adeleAddChar_algebraMap_mul_eq_one_iff` adapt `New.mem_ratAdeles_of_stdAddChar_eq_one`,
`isPrimitive_adeleAddChar` adapts `New.eq_zero_of_forall_stdAddChar_eq_one`, and
`forall_adeleAddChar_sum_mul_eq_one_iff` follows the single-entry reduction in
`New.isDualFamily_ratMatrices`. The lemmas adapted from grh-lean that live in other files credit
it there: `exists_finiteAdeleAddChar_eq_fourierChar` (from `New.exists_ψf_eq_fourierChar`),
`IsDedekindDomain.FiniteAdeleRing.eq_zero_of_forall_algebraMap_mul_mem_integralAdeles` (from
`New.eq_zero_of_forall_mul_integral`),
`exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast` (from
`New.exists_eq_Φ_of_forall_sum_re_rat`) and `Real.fourierChar_eq_one_iff` (the statement of
`New.fourierChar_eq_one_iff`).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### The finite part -/

/-- **The annihilator of `K` in `𝔸ᶠ` under `ψ_f` is zero**: a finite adele `z` with
`ψ_f (ξ z) = 1` for every `ξ ∈ K` is zero. -/
theorem eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one {z : FiniteAdeleRing (𝓞 K) K}
    (hz : ∀ ξ : K, finiteAdeleAddChar K (algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ * z) = 1) :
    z = 0 := by
  -- by density of `K`, `ψ_f (t z) = 1` for every finite adele `t`
  have hall (t : FiniteAdeleRing (𝓞 K) K) : finiteAdeleAddChar K (t * z) = 1 :=
    (denseRange_algebraMap (𝓞 K) K).induction_on t
      (isClosed_eq (continuous_finiteAdeleAddChar.comp (continuous_id.mul continuous_const))
        continuous_const) hz
  set D := Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  -- so every multiple `t z` lies in `𝔇⁻¹ Ô`
  have hmem (t : FiniteAdeleRing (𝓞 K) K) : t * z ∈ finiteAdelicIdeal D :=
    (forall_finiteAdeleAddChar_mul_eq_one_iff (t * z)).mp fun u _ ↦ by
      rw [mul_right_comm]; exact hall _
  -- a nonzero element `d` of the different multiplies `𝔇⁻¹ Ô` into `Ô`
  obtain ⟨d, hdD, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (differentIdeal_ne_bot (A := ℤ)
    (B := 𝓞 K))
  have hdK : (d : K) ≠ 0 := by exact_mod_cast hd0
  have hd : algebraMap K (FiniteAdeleRing (𝓞 K) K) d ∈ finiteAdelicIdeal D⁻¹ := by
    rw [algebraMap_mem_finiteAdelicIdeal_iff, Units.val_inv_eq_inv_val, Units.val_mk0,
      ← coeIdeal_differentIdeal ℤ ℚ]
    exact FractionalIdeal.mem_coeIdeal_of_mem _ hdD
  refine eq_zero_of_forall_algebraMap_mul_mem_integralAdeles fun x ↦ ?_
  have h := mul_mem_finiteAdelicIdeal hd (hmem (algebraMap K _ (x / d)))
  rw [inv_mul_cancel, mem_finiteAdelicIdeal_one] at h
  simpa [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hdK] using h

/-! ### The infinite part -/

open TauCeti.NumberField.mixedEmbedding in
/-- The trace of `ξ x`, for `ξ ∈ K` and an infinite adele `x`, is the Euclidean pairing of `x`,
read in the mixed space, against `traceToEuclidean K (σ ξ)`. -/
theorem infiniteAdeleTrace_algebraMap_mul (ξ : K) (x : InfiniteAdeleRing K) :
    infiniteAdeleTrace K (algebraMap K (InfiniteAdeleRing K) ξ * x) =
      mixedInner K (InfiniteAdeleRing.ringEquiv_mixedSpace K x)
        (traceToEuclidean K (mixedEmbedding K ξ)) := by
  classical
  rw [infiniteAdeleTrace_apply, ← Fintype.sum_subtype_add_sum_subtype IsReal,
    mixedInner_def]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mult_isReal w, Nat.cast_one, one_mul,
      ← Completion.extensionEmbeddingOfIsReal_apply w.property, Complex.ofReal_re]
    -- read the coordinate of `ξ x` in the mixed space, where it is `σ ξ * x`
    have hc := congr_arg (fun y ↦ y.1 w)
      (InfiniteAdeleRing.ringEquiv_mixedSpace_apply K (algebraMap K _ ξ * x))
    dsimp only at hc
    rw [← hc, map_mul, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, Prod.fst_mul,
      Pi.mul_apply, traceToEuclidean_apply_isReal, mul_comm]
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex) _ _
      fun w ↦ ?_
    have hw : IsComplex w.val := not_isReal_iff_isComplex.mp w.property
    rw [hw.mult_eq_two, Nat.cast_ofNat]
    -- read the coordinate of `ξ x` in the mixed space, where it is `σ ξ * x`
    have hc := congr_arg (fun y ↦ y.2 ⟨w, hw⟩)
      (InfiniteAdeleRing.ringEquiv_mixedSpace_apply K (algebraMap K _ ξ * x))
    dsimp only at hc
    rw [Equiv.subtypeEquivRight_apply, ← hc, map_mul,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, Prod.snd_mul, Pi.mul_apply,
      traceToEuclidean_apply_isComplex, map_mul, Complex.conj_conj, map_ofNat]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
    ring

open TauCeti.NumberField.mixedEmbedding in
/-- **An infinite adele with rational traces against `K` lies in `K`**: if
`∑_w Tr_{K_w/ℝ} (ξ x)_w` is rational for every `ξ ∈ K`, then `x` is the image of an element
of `K`. -/
theorem exists_algebraMap_eq_of_forall_infiniteAdeleTrace_mul_eq_ratCast
    {x : InfiniteAdeleRing K}
    (h : ∀ ξ : K, ∃ q : ℚ, infiniteAdeleTrace K (algebraMap K (InfiniteAdeleRing K) ξ * x) = q) :
    ∃ a : K, algebraMap K (InfiniteAdeleRing K) a = x := by
  obtain ⟨a, ha⟩ := exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast
    (y := InfiniteAdeleRing.ringEquiv_mixedSpace K x) fun ξ ↦ by
      simpa only [infiniteAdeleTrace_algebraMap_mul] using h ξ
  refine ⟨a, (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective ?_⟩
  rw [← ha, InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]

/-! ### The annihilator of `K` in the adeles -/

/-- If `y` is in the annihilator of `K` and `a ∈ K`, then so is `y - a`. -/
private theorem forall_adeleAddChar_algebraMap_mul_sub_eq_one {y : 𝔸[K]}
    (h : ∀ ξ : K, adeleAddChar K (algebraMap K 𝔸[K] ξ * y) = 1) (a ξ : K) :
    adeleAddChar K (algebraMap K 𝔸[K] ξ * (y - algebraMap K 𝔸[K] a)) = 1 := by
  rw [mul_sub, ← map_mul, AddChar.map_sub_eq_div, h, adeleAddChar_algebraMap, div_one]

/-- **`K` is its own annihilator in the adeles** (Tate's thesis, Theorem 4.1.4): an adele `y`
satisfies `ψ (ξ y) = 1` for every `ξ ∈ K` exactly when `y ∈ K`, where `ψ = adeleAddChar K` is the
standard character. -/
theorem forall_adeleAddChar_algebraMap_mul_eq_one_iff (y : 𝔸[K]) :
    (∀ ξ : K, adeleAddChar K (algebraMap K 𝔸[K] ξ * y) = 1) ↔
      y ∈ Set.range (algebraMap K 𝔸[K]) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  swap
  · rintro ⟨a, rfl⟩ ξ
    rw [← map_mul, adeleAddChar_algebraMap]
  -- the traces of the infinite part against `K` are rational, so it is some `a ∈ K`
  have hrat (ξ : K) : ∃ q : ℚ,
      infiniteAdeleTrace K (algebraMap K (InfiniteAdeleRing K) ξ * y.1) = q := by
    obtain ⟨q, hq⟩ := exists_finiteAdeleAddChar_eq_fourierChar
      (algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ * y.2)
    have h1 := h ξ
    rw [adeleAddChar_algebraMap_mul, hq, infiniteAdeleAddChar_apply, ← AddChar.map_add_eq_mul] at h1
    obtain ⟨n, hn⟩ := Real.fourierChar_eq_one_iff.mp h1
    exact ⟨q - n, by push_cast; linarith⟩
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_forall_infiniteAdeleTrace_mul_eq_ratCast hrat
  -- `y - a` has infinite part zero, so its finite part is annihilated by `K` under `ψ_f`
  have hfst : (y - algebraMap K 𝔸[K] a).1 = 0 := by
    rw [Prod.fst_sub, AdeleRing.algebraMap_fst_def, ha, sub_self]
  have hsnd : (y - algebraMap K 𝔸[K] a).2 = 0 :=
    eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one fun ξ ↦ by
      simpa [adeleAddChar_algebraMap_mul, hfst] using
        forall_adeleAddChar_algebraMap_mul_sub_eq_one h a ξ
  exact ⟨a, (sub_eq_zero.mp (Prod.ext hfst hsnd)).symm⟩

/-- **`K^n` is its own annihilator in `𝔸^n`**: for a finite family `y` of adeles,
`ψ (∑_i ξ_i y_i) = 1` for every family `ξ` of elements of `K` exactly when every `y_i` lies
in `K`. -/
theorem forall_adeleAddChar_sum_mul_eq_one_iff {ι : Type*} [Fintype ι] (y : ι → 𝔸[K]) :
    (∀ ξ : ι → K, adeleAddChar K (∑ i, algebraMap K 𝔸[K] (ξ i) * y i) = 1) ↔
      ∀ i, y i ∈ Set.range (algebraMap K 𝔸[K]) := by
  classical
  refine ⟨fun h i ↦ (forall_adeleAddChar_algebraMap_mul_eq_one_iff _).mp fun η ↦ ?_,
    fun h ξ ↦ ?_⟩
  · have hi := h (Pi.single i η)
    rwa [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
      (by simp), Pi.single_eq_same] at hi
  · rw [AddChar.map_sum_eq_prod]
    exact Finset.prod_eq_one fun i _ ↦
      (forall_adeleAddChar_algebraMap_mul_eq_one_iff (y i)).mpr (h i) (ξ i)

/-- **The pairing `ψ (x y)` on the adeles is nondegenerate**: `ψ` is primitive, that is, if
`ψ (u y) = 1` for every adele `u`, then `y = 0`. -/
theorem isPrimitive_adeleAddChar : (adeleAddChar K).IsPrimitive := by
  intro y hy hψ
  have h (u : 𝔸[K]) : adeleAddChar K (u * y) = 1 := by
    rw [mul_comm, ← AddChar.mulShift_apply, hψ, _root_.one_apply]
  obtain ⟨a, rfl⟩ := (forall_adeleAddChar_algebraMap_mul_eq_one_iff y).mp fun ξ ↦ h _
  -- testing against the finite adeles shows that the finite part of `a` vanishes
  have hfin : algebraMap K (FiniteAdeleRing (𝓞 K) K) a = 0 :=
    eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one fun ξ ↦ by
      have h1 := h (0, algebraMap K _ ξ)
      rw [adeleAddChar_apply, Prod.snd_mul, AdeleRing.algebraMap_snd_def] at h1
      simpa using h1
  refine hy ?_
  rw [(map_eq_zero_iff _ (FiniteAdeleRing.algebraMap_injective (R := 𝓞 K) (K := K)
    (RingOfIntegers.not_isField K))).mp hfin, map_zero]

end TauCeti.GlobalNumberFields
