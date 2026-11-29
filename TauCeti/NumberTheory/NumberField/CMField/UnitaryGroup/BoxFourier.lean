/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeilData
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat
import TauCeti.Algebra.Group.AddChar.Quotient

/-!
# Finite Fourier expansion of scaled adelic boxes

The indicator of a scaled lattice `t Ôⁿ`, restricted to `Ôⁿ`, is a finite average of
characters, and so is the indicator of a scaled integral box restricted to the integral box. The
expansion uses finite character orthogonality on quotients of `Ôⁿ`, from Mathlib's
`AddChar.sum_eq_ite`, and self-duality of the integral adeles. It is the finite-sum version of the
character average in [ShortProof], grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0),
`src/Lib/Weil/MixedModel/SchwartzBruhat.lean`, in the proof of
`New.Space.mem_range_schrodingerCombination`.

## Main results

* `TauCeti.WeilData.sum_quotient_out_selfDualAddChar_star_dotProduct_eq_ite`: finite character
  orthogonality on quotients of `Ôⁿ`, for pairings trivial on the quotient subgroup.
* `TauCeti.WeilData.exists_finset_sum_selfDualAddChar_star_dotProduct_eq_ite`: on `Ôⁿ`, the sum
  of the characters `w ↦ ψ₀(y* w)`, `y ∈ Y`, equals `Y.card` times the indicator of `t Ôⁿ`.
* `TauCeti.WeilData.exists_finset_sum_selfDualAddChar_eq_ite_mem_scaledIntegralBox`: on `B_S`,
  the sum equals `Y.card` times the indicator of `t B_S`, where `Y` indexes the characters.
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
    rw [AddChar.compAddMonoidHom_apply, MonoidHom.compAddChar_apply, Function.comp_apply,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      dotProductBilin_apply_apply, AddEquiv.coe_toAddMonoidHom, starAddEquiv_apply,
      AddSubgroup.coe_subtype, dotProduct_comm]
    -- Mathlib defines `Circle.coeHom` as the coercion, with no separate evaluation lemma.
    rfl
  have hχH : ∀ u ∈ H, χ u = 1 := by
    intro u hu
    rw [hχ, ha u hu, Circle.coe_one]
  -- `ψ₀(u* a) = ψ₀((a* u)*) = ψ₀(a* u)⁻¹`, so `χ` is trivial exactly when `a` is integral, by
  -- self-duality of `Ôⁿ`.
  have hχ1 (u : piIntegralAdeles (𝓞 E) E n) :
      χ u = 1 ↔ W.selfDualAddChar (star a ⬝ᵥ (u : n → FiniteAdeleRing (𝓞 E) E)) = 1 := by
    rw [hχ, Circle.coe_eq_one, Matrix.star_dotProduct, W.selfDualAddChar_star,
      AddChar.map_neg_eq_inv, inv_eq_one]
  have hχ0 : χ = 0 ↔ ∀ i, a i ∈ integralAdeles (𝓞 E) E := by
    rw [AddChar.eq_zero_iff, ← mem_piIntegralAdeles,
      ← W.forall_selfDualAddChar_star_dotProduct_eq_one_iff, Subtype.forall]
    simp only [hχ1]
  simp_rw [← hχ]
  rw [AddChar.sum_quotient_out_eq_ite χ H hχH]
  exact if_congr hχ0 rfl rfl

open Classical in
/-- **Finite Fourier expansion of a scaled lattice.** For every finite idele `t` there is a
nonempty finite set `Y` of vectors such that on `Ôⁿ` the characters `w ↦ ψ₀(y* w)`, `y ∈ Y`,
sum to `#Y` times the indicator of `t Ôⁿ`. One possible choice of `Y` is the set of vectors
`conj t⁻¹ u`, for representatives `u` of `Ôⁿ ⧸ (Ôⁿ ∩ conj t · Ôⁿ)`. -/
theorem exists_finset_sum_selfDualAddChar_star_dotProduct_eq_ite
    (t : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ∃ Y : Finset (n → FiniteAdeleRing (𝓞 E) E), Y.Nonempty ∧
      ∀ w ∈ piIntegralAdeles (𝓞 E) E n,
        ∑ y ∈ Y, (W.selfDualAddChar (star y ⬝ᵥ w) : ℂ) =
          if t⁻¹ • w ∈ piIntegralAdeles (𝓞 E) E n then (Y.card : ℂ) else 0 := by
  classical
  set s : FiniteAdeleRing (𝓞 E) E := star ((t⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    FiniteAdeleRing (𝓞 E) E)
  set L := piIntegralAdeles (𝓞 E) E n
  -- The finite group `Ôⁿ ⧸ (Ôⁿ ∩ conj t · Ôⁿ)`: the subgroup is open in the compact group `Ôⁿ`.
  let H := (L.comap (DistribSMul.toAddMonoidHom _ s)).addSubgroupOf L
  have hHopen : IsOpen (H : Set L) := AddSubgroup.addSubgroupOf_isOpen L _ <| by
    rw [AddSubgroup.coe_comap]
    exact (isOpen_piIntegralAdeles _ _ _).preimage <|
      (continuous_const_smul s).congr fun v ↦ (DistribSMul.toAddMonoidHom_apply _ s v).symm
  have : CompactSpace L := isCompact_iff_compactSpace.1 <| by
    rw [coe_piIntegralAdeles]
    exact isCompact_univ_pi fun _ ↦ isCompact_integralAdeles
  have : Fintype (L ⧸ H) := @Fintype.ofFinite _ (AddSubgroup.quotient_finite_of_isOpen H hHopen)
  have hH : ∀ u ∈ H, ∃ v ∈ L,
      (u : n → FiniteAdeleRing (𝓞 E) E) = star (t : FiniteAdeleRing (𝓞 E) E) • v := by
    intro u hu
    have hsu := AddSubgroup.mem_comap.1 (AddSubgroup.mem_addSubgroupOf.1 hu)
    rw [DistribSMul.toAddMonoidHom_apply] at hsu
    refine ⟨s • (u : n → FiniteAdeleRing (𝓞 E) E), hsu, ?_⟩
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
  -- The character of `y q` at `w` pairs `q` with `a = t⁻¹ w`.
  let a := t⁻¹ • w
  have hterm (q : L ⧸ H) : star (y q) ⬝ᵥ w =
      star (q.out : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ a := by
    rw [star_smul, smul_dotProduct, ← dotProduct_smul, star_star, ← Units.smul_def]
  have ha : t • a ∈ L := by
    simpa only [a, smul_inv_smul] using hw
  have hann : ∀ u ∈ H, W.selfDualAddChar (star (u : n → FiniteAdeleRing (𝓞 E) E) ⬝ᵥ a) = 1 := by
    intro u hu
    obtain ⟨v, hv, huv⟩ := hH u hu
    rw [huv, star_smul, smul_dotProduct, ← dotProduct_smul, star_star, ← Units.smul_def]
    exact (W.forall_selfDualAddChar_star_dotProduct_eq_one_iff v).2 hv _ ha
  simp_rw [hterm]
  rw [W.sum_quotient_out_selfDualAddChar_star_dotProduct_eq_ite H _ hann]
  exact if_congr mem_piIntegralAdeles.symm rfl rfl

open Classical in
/-- **Finite Fourier expansion of the scaled box.** For every finite idele `t` there is a
nonempty finite set `Y` of vectors such that on the box `B_S` the characters
`w ↦ ψ₀(y* e_S w)`, `y ∈ Y`, sum to `#Y` times the indicator of the scaled box `t B_S`. The set
`Y` does not depend on `S`: it is any set given by
`TauCeti.WeilData.exists_finset_sum_selfDualAddChar_star_dotProduct_eq_ite`, applied at the
projection `e_S w ∈ Ôⁿ`. -/
theorem exists_finset_sum_selfDualAddChar_eq_ite_mem_scaledIntegralBox
    (t : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    ∃ Y : Finset (n → FiniteAdeleRing (𝓞 E) E), Y.Nonempty ∧
      ∀ w ∈ integralBox (K := E) (ι := n) S,
        ∑ y ∈ Y, (W.selfDualAddChar (star y ⬝ᵥ (indicatorOne (K := E) S • w)) : ℂ) =
          if w ∈ scaledIntegralBox (K := E) (ι := n) S t then (Y.card : ℂ) else 0 := by
  classical
  obtain ⟨Y, hY, hsum⟩ := W.exists_finset_sum_selfDualAddChar_star_dotProduct_eq_ite (n := n) t
  refine ⟨Y, hY, fun w hw ↦ ?_⟩
  rw [← projectPlaces_eq_smul, hsum _ (mem_piIntegralAdeles.2 ((mem_integralBox_iff S w).1 hw))]
  refine if_congr ?_ rfl rfl
  rw [mem_scaledIntegralBox, mem_integralBox_iff, projectPlaces_smul, mem_piIntegralAdeles]

end TauCeti.WeilData
