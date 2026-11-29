/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeilData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat
import TauCeti.Algebra.Group.AddChar.Quotient
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite Fourier expansion of scaled adelic boxes

The indicator of a scaled integral box, restricted to the integral box, is a finite average
of characters. The expansion uses finite character orthogonality on quotients of `Ôⁿ`, from
Mathlib's `AddChar.sum_eq_ite`, and self-duality of the integral adeles. It is the finite-sum
version of the character average in [ShortProof], grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0),
`src/Lib/Weil/MixedModel/SchwartzBruhat.lean`, in the proof of
`New.Space.mem_range_schrodingerCombination`.

## Main results

* `TauCeti.WeilData.sum_quotient_out_selfDualAddChar_star_dotProduct_eq_ite`: finite character
  orthogonality on quotients of `Ôⁿ`, for pairings trivial on the quotient subgroup.
* `TauCeti.WeilData.exists_finset_sum_selfDualAddChar_eq_ite_mem_scaledIntegralBox`: on `B_S`,
  a finite sum of characters is the cardinality of the sum times the indicator of `t B_S`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open scoped NumberField

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] {S : Set (HeightOneSpectrum (𝓞 E))}

/-- **Orthogonality of the characters of `Ôⁿ ⧸ H`.** Let `H` be a subgroup of finite index
of the integral vectors `Ôⁿ`, and `a` a vector such that `u ↦ ψ₀(u* a)` descends to `Ôⁿ ⧸ H`.
Its values at representatives of the cosets of `H` sum to the index of `H` if `a` is integral,
and to `0` otherwise, by self-duality of `Ôⁿ` for `ψ₀`. -/
theorem sum_quotient_out_selfDualAddChar_star_dotProduct_eq_ite
    (H : AddSubgroup (piIntegralAdeles (𝓞 E) E n))
    [Fintype (piIntegralAdeles (𝓞 E) E n ⧸ H)] (a : n → FiniteAdeleRing (𝓞 E) E)
    (ha : ∀ u ∈ H, W.selfDualAddChar (star (u : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ a) = 1)
    [Decidable (∀ i, a i ∈ integralAdeles (𝓞 E) E)] :
    ∑ q : piIntegralAdeles (𝓞 E) E n ⧸ H,
        (W.selfDualAddChar (star (q.out : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ a) : ℂ) =
      if ∀ i, a i ∈ integralAdeles (𝓞 E) E then (Fintype.card (piIntegralAdeles (𝓞 E) E n ⧸ H) : ℂ)
      else 0 := by
  classical
  let χ : AddChar (piIntegralAdeles (𝓞 E) E n) ℂ :=
    (Circle.coeHom.compAddChar W.selfDualAddChar).compAddMonoidHom
      (((dotProductBilin (FiniteAdeleRing (𝓞 E) E) (FiniteAdeleRing (𝓞 E) E) a).toAddMonoidHom.comp
        starAddEquiv.toAddMonoidHom).comp (piIntegralAdeles (𝓞 E) E n).subtype)
  -- `χ` is by construction the coercion to `ℂ` of `ψ₀` composed with `u ↦ u* a`.
  have hχ (u : piIntegralAdeles (𝓞 E) E n) :
      χ u = W.selfDualAddChar (star (u : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ a) := by
    simpa [χ, dotProductBilin, dotProduct_comm] using
      Circle.coeHom_apply (W.selfDualAddChar (a ⬝ᵥ star (u : n → FiniteAdeleRing (𝓞 E) E)))
  have hχH : ∀ u ∈ H, χ u = 1 := by
    intro u hu
    rw [hχ, ha u hu, Circle.coe_one]
  -- `χ` is trivial exactly when `a` is integral, by self-duality of `Ô`.
  have hχ0 : χ = 0 ↔ ∀ i, a i ∈ integralAdeles (𝓞 E) E := by
    have hstar {v : n → FiniteAdeleRing (𝓞 E) E} (hv : v ∈ piIntegralAdeles (𝓞 E) E n) :
        star v ∈ piIntegralAdeles (𝓞 E) E n :=
      mem_piIntegralAdeles.2 <|
        forall_star_apply_mem_integralAdeles_iff.2 (mem_piIntegralAdeles.1 hv)
    -- `ψ₀(u* a) = ψ₀((a*)* u*)`, and `Ôⁿ` is stable under conjugation.
    have hpair (v : n → FiniteAdeleRing (𝓞 E) E) : star v ⬝ᵥ a = star (star a) ⬝ᵥ star v := by
      rw [star_star, dotProduct_comm]
    rw [← forall_star_apply_mem_integralAdeles_iff, ← mem_piIntegralAdeles,
      ← W.forall_selfDualAddChar_star_dotProduct_eq_one_iff, AddChar.eq_zero_iff]
    refine ⟨fun h z hz ↦ ?_, fun h u ↦ ?_⟩
    · have hu := h ⟨star z, hstar hz⟩
      rw [hχ, Circle.coe_eq_one, hpair] at hu
      simpa only [star_star] using hu
    · rw [hχ, Circle.coe_eq_one, hpair]
      exact h _ (hstar u.property)
  simp_rw [← hχ]
  rw [AddChar.sum_quotient_out_eq_ite χ H hχH]
  exact if_congr hχ0 rfl rfl

/-- Conjugate-linearity of `y* z` in `y` moves a scalar across the pairing as its conjugate. -/
private theorem star_smul_dotProduct (c : FiniteAdeleRing (𝓞 E) E)
    (v b : n → FiniteAdeleRing (𝓞 E) E) : star (c • v) ⬝ᵥ b = star v ⬝ᵥ (star c • b) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul]

open Classical in
/-- **Finite Fourier expansion of the scaled box.** For every finite idele `t` there is a
nonempty finite set `Y` of vectors such that on the box `B_S` the characters
`w ↦ ψ₀(y* e_S w)`, `y ∈ Y`, sum to `#Y` times the indicator of the scaled box `t B_S`. The
vectors are `conj t⁻¹ u` for representatives `u` of `Ôⁿ ⧸ (Ôⁿ ∩ conj t · Ôⁿ)`. -/
theorem exists_finset_sum_selfDualAddChar_eq_ite_mem_scaledIntegralBox
    (t : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ∃ Y : Finset (n → FiniteAdeleRing (𝓞 E) E), Y.Nonempty ∧
      ∀ w ∈ integralBox (K := E) (ι := n) S,
        ∑ y ∈ Y, (W.selfDualAddChar (star y ⬝ᵥ (indicatorOne (K := E) S • w)) : ℂ) =
          if w ∈ scaledIntegralBox (K := E) (ι := n) S t then (Y.card : ℂ) else 0 := by
  classical
  set e := indicatorOne (K := E) S
  set s : FiniteAdeleRing (𝓞 E) E := star ((t⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    FiniteAdeleRing (𝓞 E) E)
  set L := piIntegralAdeles (𝓞 E) E n
  -- The finite group `Ôⁿ ⧸ (Ôⁿ ∩ conj t · Ôⁿ)`: the subgroup is open in the compact group `Ôⁿ`.
  let H := (L.comap (DistribSMul.toAddMonoidHom _ s)).addSubgroupOf L
  have hHopen : IsOpen (H : Set L) := AddSubgroup.addSubgroupOf_isOpen L _
    ((isOpen_piIntegralAdeles _ _ _).preimage (continuous_const_smul _))
  have : CompactSpace L := isCompact_iff_compactSpace.1 <| by
    rw [coe_piIntegralAdeles]
    exact isCompact_univ_pi fun _ ↦ isCompact_integralAdeles
  have : Fintype (L ⧸ H) := @Fintype.ofFinite _ (AddSubgroup.quotient_finite_of_isOpen H hHopen)
  have hH : ∀ u ∈ H, ∃ v ∈ L,
      (u : n → FiniteAdeleRing (𝓞 E) E) = star (t : FiniteAdeleRing (𝓞 E) E) • v := by
    intro u hu
    refine ⟨s • (u : n → FiniteAdeleRing (𝓞 E) E), AddSubgroup.mem_addSubgroupOf.1 hu, ?_⟩
    rw [smul_smul, ← star_mul, Units.inv_mul, star_one, one_smul]
  -- `Y` is the image of the representatives under the injective map `u ↦ conj t⁻¹ u`.
  let y (q : L ⧸ H) : n → FiniteAdeleRing (𝓞 E) E := s • (q.out : n → FiniteAdeleRing (𝓞 E) E)
  have hy : Function.Injective y := by
    intro q q' hqq'
    have hs : IsUnit s := (Units.isUnit _).star
    exact Quotient.out_injective (Subtype.ext (hs.smul_left_cancel.1 hqq'))
  refine ⟨Finset.univ.image y, Finset.univ_nonempty.image y, fun w hw ↦ ?_⟩
  rw [Finset.sum_image fun q _ q' _ h ↦ hy h, Finset.card_image_of_injective _ hy,
    Finset.card_univ]
  -- The character of `y q` at `e w` pairs `q` with `a = t⁻¹ e w`.
  let a := t⁻¹ • (e • w)
  have hterm (q : L ⧸ H) : star (y q) ⬝ᵥ (e • w) =
      star (q.out : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ a := by
    rw [star_smul_dotProduct, star_star, ← Units.smul_def]
  have ha : ∀ i, (t • a) i ∈ integralAdeles (𝓞 E) E := by
    simpa only [a, smul_inv_smul, projectPlaces_eq_smul] using (mem_integralBox_iff S w).1 hw
  have hann : ∀ u ∈ H, W.selfDualAddChar (star (u : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ a) = 1 := by
    intro u hu
    obtain ⟨v, hv, huv⟩ := hH u hu
    rw [huv, star_smul_dotProduct, star_star, ← Units.smul_def]
    exact (W.forall_selfDualAddChar_star_dotProduct_eq_one_iff v).2 hv _
      (mem_piIntegralAdeles.2 ha)
  have hscaled : w ∈ scaledIntegralBox (K := E) (ι := n) S t ↔
      ∀ i, a i ∈ integralAdeles (𝓞 E) E := by
    rw [mem_scaledIntegralBox, mem_integralBox_iff, projectPlaces_smul, projectPlaces_eq_smul]
  simp_rw [hterm]
  rw [W.sum_quotient_out_selfDualAddChar_star_dotProduct_eq_ite H _ hann]
  exact if_congr hscaled.symm rfl rfl

end TauCeti.WeilData
