/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.GaussSum
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Theta
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
public import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv
import TauCeti.RingTheory.Ideal.CoprimeCoset

/-!
# Poisson summation for Hecke's twisted theta series

For an integral ideal `𝔞` prime to the finite conductor `𝔣₀`, split the twisted theta
series into cosets of `𝔞 𝔣₀`. Shifted Poisson summation replaces each coset sum by a
sum on the trace dual of `𝔞 𝔣₀`. The finite sum of phases is the trace Gauss sum of
the primitive presentation. The resulting formula is the Poisson summation step in
Neukirch, *Algebraic Number Theory*, Chapter VII, §7, (7.7).
-/

public section

open Complex NumberField NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding
open scoped NumberField nonZeroDivisors Real

namespace TauCeti.LFunctions.Grossencharacter

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

-- At the origin, the residue character supplies the separate theta constant.
private theorem hasSum_residueCharacter (χ : Grossencharacter K 𝔪)
    (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    HasSum (fun a : 𝔞 ↦ χ.primitive.residueCharacter (Ideal.Quotient.mk χ.conductor.finitePart a) *
      χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K a)) *
        archGaussian y (mixedEmbedding K (algebraMap (𝓞 K) K a)))
      (χ.heckeTheta (Units.mk0 (𝔞 : FractionalIdeal (𝓞 K)⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞)) y) := by
  classical
  rw [heckeTheta_def]
  simp only [Units.val_mk0]
  let e := (FractionalIdeal.coeIdealEquiv (S := (𝓞 K)⁰) (P := K) 𝔞).symm.toEquiv
  rw [← e.tsum_eq]
  let F : 𝔞 → ℂ := fun a ↦
    χ.primitive.residueCharacter (Ideal.Quotient.mk χ.conductor.finitePart a) *
      χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K a)) *
      archGaussian y (mixedEmbedding K (algebraMap (𝓞 K) K a))
  let g : 𝔞 → ℂ := fun a ↦
    χ.primitive.finiteCharacterField (e a) * χ.harmonicFactor (mixedEmbedding K (e a)) *
      archGaussian y (mixedEmbedding K (e a))
  have hF (a : 𝔞) : F a = Pi.single (M := fun _ : 𝔞 ↦ ℂ) 0 χ.heckeEpsilon a + g a := by
    simp only [F, g, e, LinearEquiv.coe_toEquiv, FractionalIdeal.coe_coeIdealEquiv_symm_apply,
      finiteCharacterField_algebraMap]
    by_cases ha : a = 0
    · subst a
      simp only [Submodule.coe_zero, map_zero, archGaussian_zero, mul_one, Pi.single_eq_same,
        zero_mul, add_zero]
      by_cases h : χ.conductor.finitePart = ⊤
      · have : Subsingleton (𝓞 K ⧸ χ.conductor.finitePart) :=
          Ideal.Quotient.subsingleton_iff.mpr h
        rw [χ.primitive.residueCharacter_eq_one_of_finitePart_eq_top h,
          MulChar.one_apply (isUnit_of_subsingleton (0 : 𝓞 K ⧸ χ.conductor.finitePart)), one_mul,
          harmonicFactor_zero_right, heckeEpsilon_def, ← χ.finitePart_conductor]
        simp only [h, true_and]
      · have : Nontrivial (𝓞 K ⧸ χ.conductor.finitePart) :=
          Ideal.Quotient.nontrivial_iff.mpr h
        rw [MulChar.map_zero, zero_mul,
          χ.heckeEpsilon_eq_zero_of_finiteConductor_ne_top (χ.finitePart_conductor ▸ h)]
    · have ha' : (a : 𝓞 K) ≠ 0 := fun h ↦ ha (Subtype.ext h)
      rw [χ.primitive.finiteCharacter_eq_residueCharacter ha', Pi.single_eq_of_ne ha, zero_add]
  have hs : Summable g := e.summable_iff.mpr
    (χ.summable_finiteCharacterField_mul_harmonicFactor_mul_archGaussian
      (Units.mk0 (𝔞 : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞)) hy)
  have hsingle : HasSum (Pi.single (M := fun _ : 𝔞 ↦ ℂ) 0 χ.heckeEpsilon) χ.heckeEpsilon :=
    hasSum_pi_single 0 χ.heckeEpsilon
  -- The reindexed theta series is the sum of `g` plus the origin correction.
  suffices HasSum F (χ.heckeEpsilon + ∑' a, g a) from this
  rw [funext hF]
  exact hsingle.add hs.hasSum

-- A residue class is the translate of the product ideal by any lift in `𝔞`.
private theorem heckeTheta_eq_sum_shifted (χ : Grossencharacter K 𝔪)
    (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥)
    (r : (𝓞 K ⧸ χ.conductor.finitePart) → 𝔞)
    (hr : ∀ x, Ideal.Quotient.mk χ.conductor.finitePart (r x) = x)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    letI := Fintype.ofFinite (𝓞 K ⧸ χ.conductor.finitePart)
    χ.heckeTheta (Units.mk0 (𝔞 : FractionalIdeal (𝓞 K)⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞)) y =
      ∑ x : 𝓞 K ⧸ χ.conductor.finitePart, χ.primitive.residueCharacter x *
        ∑' b : (𝔞 * χ.conductor.finitePart : Ideal (𝓞 K)),
          χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K ((r x : 𝓞 K) + b))) *
            archGaussian y (mixedEmbedding K (algebraMap (𝓞 K) K ((r x : 𝓞 K) + b))) := by
  classical
  let := Fintype.ofFinite (𝓞 K ⧸ χ.conductor.finitePart)
  let c := Ideal.Quotient.mk χ.conductor.finitePart
  let e := 𝔞.quotientProdMulEquivOfSection r hr
  let F : 𝔞 → ℂ := fun a ↦ χ.primitive.residueCharacter (c a) *
    χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K a)) *
      archGaussian y (mixedEmbedding K (algebraMap (𝓞 K) K a))
  have hf : HasSum F _ := χ.hasSum_residueCharacter 𝔞 h𝔞 hy
  have hs := e.summable_iff.mpr hf.summable
  calc
    _ = ∑' p, (F ∘ e) p := hf.tsum_eq.symm.trans (e.tsum_eq _).symm
    _ = ∑' x, ∑' b, (F ∘ e) (x, b) :=
      hs.tsum_prod' fun _ ↦ hs.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
    _ = _ := by
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Function.comp_def, F, c, e, Ideal.mk_quotientProdMulEquivOfSection_apply,
        mul_assoc, tsum_mul_left]
      simp only [Ideal.coe_quotientProdMulEquivOfSection_apply]

-- Read shifted Poisson summation in trace-pairing coordinates.
open scoped Classical in
private theorem tsum_harmonicGaussian_add_eq_traceDual (χ : Grossencharacter K 𝔪)
    (𝔟 : Ideal (𝓞 K)) (h𝔟 : 𝔟 ≠ ⊥) (y : realSpace K) (a : 𝓞 K) :
    let J := Units.mk0 (𝔟 : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔟)
    let D := FractionalIdeal.dualEquiv ℤ ℚ J
    ∑' b : 𝔟, χ.harmonicFactor (mixedEmbedding K (algebraMap (𝓞 K) K (a + b))) *
        archGaussian y (mixedEmbedding K (algebraMap (𝓞 K) K (a + b))) =
      (ZLattice.covolume (idealLattice K J) : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
        (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        ∑' z : (D : Submodule (𝓞 K) K),
          χ.harmonicFactor (traceToEuclidean K (mixedEmbedding K z)) *
            archGaussian y⁻¹ (traceToEuclidean K (mixedEmbedding K z)) *
            (numberFieldTraceChar K (algebraMap (𝓞 K) K a * z) : ℂ) := by
  intro J D
  let e : 𝔟 ≃ idealLattice K J :=
    (FractionalIdeal.coeIdealEquiv (S := (𝓞 K)⁰) (P := K) 𝔟).symm.toEquiv.trans
      (idealLatticeEquiv J)
  have he (b : 𝔟) : (e b : mixedSpace K) = mixedEmbedding K (algebraMap (𝓞 K) K b) := by
    exact (coe_idealLatticeEquiv J _).trans
      (congrArg (mixedEmbedding K) (FractionalIdeal.coe_coeIdealEquiv_symm_apply 𝔟 b))
  let v := mixedEmbedding K (algebraMap (𝓞 K) K a)
  let d := (idealLatticeEquiv D).trans
    (idealLatticeEquivMixedDual (FractionalIdeal.coe_dualEquiv ℤ ℚ J))
  calc
    _ = ∑' b : idealLattice K J, χ.harmonicFactor (v + b) * archGaussian y (v + b) := by
      rw [← e.tsum_eq]
      simp only [map_add, he, v]
    _ = _ := by
      rw [χ.tsum_harmonicFactor_mul_archGaussian_add_eq_mixedDual, ← d.tsum_eq]
      simp only [d, Equiv.trans_apply, coe_idealLatticeEquivMixedDual, coe_idealLatticeEquiv,
        v, mixedInner_mixedEmbedding_traceToEuclidean, numberFieldTraceChar_apply,
        Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1
      refine tsum_congr fun z ↦ ?_
      congr 2
      ring

-- After exchanging the sums, the coefficient at each frequency is a Gauss sum.
private theorem sum_mul_tsum_traceAddChar_eq_tsum_gaussSum (χ : Grossencharacter K 𝔪)
    {ι : Type*} (f : ι → ℂ) (hf : Summable f)
    (z : ι → (FractionalIdeal.dual ℤ ℚ (𝔪.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K)) :
    letI := Fintype.ofFinite (𝓞 K ⧸ 𝔪.finitePart)
    (∑ x : 𝓞 K ⧸ 𝔪.finitePart, χ.residueCharacter x *
      ∑' i, f i * 𝔪.finitePart.traceAddChar (z i) x) =
        ∑' i, χ.gaussSum (z i) * f i := by
  classical
  let := Fintype.ofFinite (𝓞 K ⧸ 𝔪.finitePart)
  have hs (x : 𝓞 K ⧸ 𝔪.finitePart) :
      Summable fun i ↦ χ.residueCharacter x * (f i * 𝔪.finitePart.traceAddChar (z i) x) := by
    refine (hf.norm.mul_left ‖χ.residueCharacter x‖).of_norm_bounded fun i ↦ ?_
    simp only [norm_mul, AddChar.norm_apply, mul_one, le_refl]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun x _ ↦ hs x)]
  refine tsum_congr fun i ↦ ?_
  rw [gaussSum_def, _root_.gaussSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

-- Multiplying a frequency by an element of one factor leaves it dual to the other factor.
private theorem mul_mem_dual_of_mem_dual_mul {𝔞 F : Ideal (𝓞 K)} (a : 𝔞)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) = (𝔞 : FractionalIdeal (𝓞 K)⁰ K) *
      (F : FractionalIdeal (𝓞 K)⁰ K))
    (z : (FractionalIdeal.dualEquiv ℤ ℚ J : Submodule (𝓞 K) K)) :
    algebraMap (𝓞 K) K a * (z : K) ∈
      (FractionalIdeal.dual ℤ ℚ (F : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) := by
  have hF := right_ne_zero_of_mul (hJ ▸ J.ne_zero)
  have hle : FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 K)⁰ K) *
      (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≤ FractionalIdeal.dual ℤ ℚ (F : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.le_dual_iff ℤ ℚ hF, mul_assoc, ← hJ,
      FractionalIdeal.dual_mul_self ℤ ℚ J.ne_zero]
  have hz : (z : K) ∈ FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 K)⁰ K) := by
    simpa only [FractionalIdeal.coe_dualEquiv, FractionalIdeal.mem_coeToSubmodule] using z.property
  rw [FractionalIdeal.mem_coeToSubmodule, mul_comm]
  exact hle (FractionalIdeal.mul_mem_mul hz (FractionalIdeal.mem_coeIdeal_of_mem _ a.property))

open scoped Classical in
/-- Poisson summation for the theta series of an integral ideal `𝔞` prime to the finite
conductor. The frequencies lie in the trace dual of `𝔞 𝔣₀`, where `𝔣₀` is the finite conductor.
If `a₀ ∈ 𝔞` represents `1` modulo `𝔣₀`, the coefficient at frequency `z` is the trace Gauss
sum at `a₀ z`, with the positive Fourier sign. -/
theorem heckeTheta_eq_mul_tsum_traceDual_gaussSum (χ : Grossencharacter K 𝔪)
    (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥) (a₀ : 𝔞)
    (ha₀ : Ideal.Quotient.mk χ.conductor.finitePart a₀ = 1)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    let F := χ.conductor.finitePart
    let J := Units.mk0 ((𝔞 * F : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero h𝔞 χ.conductor.finitePart_ne_bot))
    let D := FractionalIdeal.dualEquiv ℤ ℚ J
    let scale (z : (D : Submodule (𝓞 K) K)) :
        (FractionalIdeal.dual ℤ ℚ (F : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) :=
      ⟨algebraMap (𝓞 K) K a₀ * z, by
        exact mul_mem_dual_of_mem_dual_mul (F := F) a₀ J
          (by rw [Units.val_mk0, FractionalIdeal.coeIdeal_mul]) z⟩
    χ.heckeTheta (Units.mk0 (𝔞 : FractionalIdeal (𝓞 K)⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr h𝔞)) y =
      (ZLattice.covolume (idealLattice K J) : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
        (((√(archNorm y))⁻¹ : ℝ) : ℂ) *
        ((∏ w, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ) *
        ∑' z : (D : Submodule (𝓞 K) K), χ.primitive.gaussSum (scale z) *
          (χ.harmonicFactor (traceToEuclidean K (mixedEmbedding K z)) *
            archGaussian y⁻¹ (traceToEuclidean K (mixedEmbedding K z))) := by
  classical
  intro F J D scale
  let := Fintype.ofFinite (𝓞 K ⧸ F)
  let c := Ideal.Quotient.mk F
  let r (x : 𝓞 K ⧸ F) : 𝔞 := ⟨x.out * a₀, 𝔞.mul_mem_left _ a₀.property⟩
  have hr (x : 𝓞 K ⧸ F) : c (r x) = x :=
    (map_mul c _ _).trans (by rw [ha₀, mul_one, Ideal.Quotient.mk_out])
  let C := (ZLattice.covolume (idealLattice K J) : ℂ)⁻¹ * (-I) ^ χ.harmonicDegree *
    (((√(archNorm y))⁻¹ : ℝ) : ℂ) * ((∏ w, (y w)⁻¹ ^ χ.harmonicExponent w : ℝ) : ℂ)
  let G (z : (D : Submodule (𝓞 K) K)) :=
    χ.harmonicFactor (traceToEuclidean K (mixedEmbedding K z)) *
      archGaussian y⁻¹ (traceToEuclidean K (mixedEmbedding K z))
  let phase (x : 𝓞 K ⧸ F) (z : (D : Submodule (𝓞 K) K)) :=
    (F.traceAddChar (scale z) x : ℂ)
  have hphase (x : 𝓞 K ⧸ F) (z : (D : Submodule (𝓞 K) K)) :
      phase x z = (numberFieldTraceChar K (algebraMap (𝓞 K) K (r x) * z) : ℂ) := by
    have hx : c x.out = x := Ideal.Quotient.mk_out x
    calc
      _ = F.traceAddChar (scale z) (c x.out) := by rw [hx]
      _ = _ := by
        rw [Ideal.traceAddChar_mk]
        congr 2
        simp only [scale, r, map_mul]
        ring
  let e := (idealLatticeEquiv D).trans
    (idealLatticeEquivMixedDual (FractionalIdeal.coe_dualEquiv ℤ ℚ J))
  have hG : Summable G := by
    refine (e.summable_iff.mpr
      (χ.summable_harmonicFactor_mul_archGaussian (mixedDual K (idealLattice K J))
        y⁻¹ (fun w ↦ inv_pos.mpr (hy w)))).congr fun z ↦ ?_
    simp only [Function.comp_def, e, Equiv.trans_apply, coe_idealLatticeEquivMixedDual,
      coe_idealLatticeEquiv, G]
  rw [χ.heckeTheta_eq_sum_shifted 𝔞 h𝔞 r hr hy]
  calc
    _ = ∑ x : 𝓞 K ⧸ F, χ.primitive.residueCharacter x * (C * ∑' z, G z * phase x z) := by
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (χ.primitive.residueCharacter x * ·) ?_
      simpa only [C, G, hphase] using
        χ.tsum_harmonicGaussian_add_eq_traceDual (𝔞 * F)
          (mul_ne_zero h𝔞 χ.conductor.finitePart_ne_bot) y (r x)
    _ = C * ∑ x : 𝓞 K ⧸ F, χ.primitive.residueCharacter x * ∑' z, G z * phase x z := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
    _ = _ := congrArg (C * ·) (χ.primitive.sum_mul_tsum_traceAddChar_eq_tsum_gaussSum G hG scale)

end TauCeti.LFunctions.Grossencharacter
