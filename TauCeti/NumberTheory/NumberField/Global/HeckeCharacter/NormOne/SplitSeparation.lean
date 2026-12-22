/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AlgebraicValues
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
import TauCeti.NumberTheory.NumberField.Units.Basic

/-!
# Characters of `U(1)` whose base changes separate split places

Let `E` be a CM field with CM type `Φ`, and `U(1)` the ideles of `E` whose norm to the maximal
real subfield is one. A character `μ` of `U(1)`, trivial on the principal ideles, has a base change
`y ↦ μ(y / conj y)` to the ideles of `E`. At a split finite place `w` (`conj w ≠ w`) the idele
`x / conj x`, for `x ∈ E_wˣ`, is not principal, and a weight concentrated at one infinite place
already forces `μ(x / conj x) ≠ 1` whenever `x` is not a unit of the local integers: a power of
`μ(x / conj x)` is the monomial `∏_τ τ(γ)^{-n_τ}` of an element `γ` of `E` with the valuations of a
power of `x`, and this monomial is `(conj γ / γ)^a` read through one embedding, which can only be a
root of unity if `γ` has the same valuation at `w` and at `conj w`.

Choosing the weights of two characters to differ by the number of roots of unity at one infinite
place, and to lie below a prescribed bound `e`, gives two characters whose base changes never
agree at `x / conj x`. Twisting by the same power `υ^{-k}` of a Hecke character and by powers
`‖·‖^{j - k/2}`, `‖·‖^{j' - k/2}` of the idele norm keeps the values at such an `x` apart: the
norms of the values give `j = j'`, and then the base changes must agree. With `υ` a splitting
character these twists are the algebraic Hecke characters
`θ_{k,j}(μ) = μ(x / conj x) υ(x)^{-k} ‖x‖^{j - k/2}` of
`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.infinityType_mul_zpow_mul_normPow`, so the
strings of values `θ_{k,j}(μ₀)(ϖ_w)` and `θ_{k,j'}(μ₁)(ϖ_w)` are disjoint at every split place.

The two facts used, `IsDedekindDomain.HeightOneSpectrum.valuation_conjPlace_eq_of_isOfFinOrder`
and `TauCeti.GlobalNumberFields.HeckeCharacter.prod_zpow_neg_normOneInfinityType_of_eq_zero`, are
in the files of finite places of CM fields and of the norm-one infinity type.

## Main results

* `TauCeti.CMType.HasWeightTamePart.apply_ideleDivConj_ofAdicCompletion_ne_one`: a character with
  a weight that is nonzero at one infinite place and zero at all others is nontrivial at
  `x / conj x` for every non-unit `x` of the completion at a split place.
* `TauCeti.CMType.exists_pair_hasWeightTamePart_apply_ideleDivConj_ne`: for every bound `e` there
  are two characters with trivial tame part and weights at most `e` that differ at `x / conj x`
  for every such `x`.
* `TauCeti.CMType.exists_pair_finiteComponent_ne`: for every bound `e` and every Hecke character
  `υ`, there are two such characters `μ₀`, `μ₁` with
  `θ_{k,j}(μ₀)(x) ≠ θ_{k,j'}(μ₁)(x)` for all integers `k, j, j'`, every split place `w` and every
  non-unit `x` of `E_w`, uniformisers included.

## Attribution

Adapted from `New.AutChar.exists_pair_heckeCoeff_ne` in `src/Lib/GaloisRep/Main/AllRanks.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6` (Apache 2.0),
which descends from lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the characters are
built in one statement for the characters `θ_{k,j}(μ)` of the splitting character of Weil data;
here the separation of the base changes is proved first, for every character whose weight is
concentrated at one place, and the twist is by any Hecke character.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CMType

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Q : Finset (HeightOneSpectrum (𝓞 E))}
  {Φ : CMType E} {e : InfinitePlace E → ℤ}
  {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}

/-- **A weight at one place separates `x` from `conj x`.** Let `χ` be a character of the norm-one
ideles, trivial on the principal ones, with weight `e` (and any tame part), where `e` is nonzero at
one infinite place `v₀` and zero at all others. Then `χ(x / conj x) ≠ 1` for every unit `x` of the
completion at a split finite place `w` that is not a unit of the local integers. -/
theorem HasWeightTamePart.apply_ideleDivConj_ofAdicCompletion_ne_one
    {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1)
    (h : Φ.HasWeightTamePart e ψ χ) {v₀ : InfinitePlace E} (he : ∀ v ≠ v₀, e v = 0)
    (he₀ : e v₀ ≠ 0) {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {x : (w.adicCompletion E)ˣ} (hx : Valued.v (x : w.adicCompletion E) ≠ 1) :
    χ (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w x)) ≠ 1 := by
  classical
  intro h1
  -- The base change of `χ` is algebraic, with the infinity type of the default weight `e'`.
  set ν := circleNormOneAutomorphicCharacter χ hχ
  set e' := Φ.weightToDefault e
  have hν := mem_normOneAutomorphicCharacters_iff.mp ν.property
  have he' : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E y.val = 1 →
        (ν.val y : ℂ) =
          ∏ v, extensionEmbedding v (v.ideleInfiniteCoord y.val : v.Completion) ^ e' v := by
    intro y hy
    rw [coe_circleNormOneAutomorphicCharacter_apply, h.apply_of_toFiniteIdele_eq_one y hy,
      normOneWeightCharacter_def, GlobalNumberFields.normOneWeightCharacter_apply, Circle.coe_prod]
    simp only [Circle.coe_zpow, coe_normOneCircleCoord, e']
  -- A power of the value at `x / conj x`, which is `1`, is the monomial of some `γ ∈ Eˣ` such that
  -- `x ^ N / γ` is a unit at every finite place.
  obtain ⟨N, hN, hγ⟩ := exists_pow_finitePart_ofNormOne_eq_prod hν he'
  obtain ⟨γ, hint, hval⟩ := hγ (FiniteAdeleRing.unitsOfAdicCompletion E w x)
  rw [finitePart_unitsOfAdicCompletion, finiteComponent_ofNormOne_apply,
    coe_circleNormOneAutomorphicCharacter_apply, h1, Circle.coe_one, one_pow,
    prod_zpow_neg_normOneInfinityType_of_eq_zero (v₀ := v₀)
      (fun v hv ↦ by simp [e', weightToDefault_apply, he v hv])] at hval
  -- So `conj γ / γ` is a root of unity, and `γ` has the same valuation at `w` and `conj w`.
  have ha : e' v₀ ≠ 0 := by
    simp only [e', weightToDefault_apply]
    split_ifs <;> simpa using he₀
  have hγ0 : (γ : E) ≠ 0 := γ.ne_zero
  have hv := HeightOneSpectrum.valuation_conjPlace_eq_of_isOfFinOrder (γ := (γ : E))
    (isOfFinOrder_iff_zpow_eq_one.mpr
      ⟨e' v₀, ha, v₀.embedding.injective (by rw [map_zpow₀, map_one, ← hval])⟩) w
  -- Read the valuations of `x ^ N / γ` at `w` and at `conj w`.
  have hcomp (v : HeightOneSpectrum (𝓞 E)) :
      Valued.v ((FiniteAdeleRing.unitsProj E v
        (FiniteAdeleRing.unitsOfAdicCompletion E w x) : v.adicCompletion E)) ^ N =
        v.valuation E (γ : E) := by
    -- The component at `v` of the principal idele of `γ` has the valuation of `γ` at `v`.
    have hγv : Valued.v ((FiniteAdeleRing.unitsProj E v (FiniteAdeleRing.unitEmbedding (𝓞 E) E γ) :
        v.adicCompletion E)) = v.valuation E (γ : E) := by
      rw [FiniteAdeleRing.coe_unitsProj_apply, FiniteAdeleRing.unitEmbedding_apply,
        FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have h' := (FiniteAdeleRing.mem_integralUnits_iff.mp hint) v
    simp only [← FiniteAdeleRing.coe_unitsProj_apply, map_div, map_pow, Units.val_div_eq_div_val,
      Units.val_pow_eq_pow_val, map_div₀, hγv] at h'
    exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hγ0)).mp h'
  have hw' := hcomp w
  have hwc := hcomp w.conjPlace
  rw [FiniteAdeleRing.unitsProj_unitsOfAdicCompletion] at hw'
  rw [FiniteAdeleRing.unitsProj_unitsOfAdicCompletion_of_ne hw, Units.val_one, map_one,
    one_pow] at hwc
  exact hx ((pow_eq_one_iff_left hN.ne').mp (by rw [hw', ← hv, ← hwc]))

/-- **Two characters of `U(1)` that differ at every split place.** For every bound `e` on weights
there are characters `μ 0`, `μ 1` of the norm-one ideles, trivial on the principal ones, with
trivial tame part and weights `c 0 ≤ e`, `c 1 ≤ e`, such that `μ 0 (x / conj x) ≠ μ 1 (x / conj x)`
for every unit `x` of the completion at a split finite place that is not a unit of the local
integers. -/
theorem exists_pair_hasWeightTamePart_apply_ideleDivConj_ne (Φ : CMType E)
    (e : InfinitePlace E → ℤ) :
    ∃ (μ : Fin 2 → normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)
      (c : Fin 2 → InfinitePlace E → ℤ),
      (∀ i x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ i x = 1) ∧
      (∀ i, Φ.HasWeightTamePart (Q := ∅) (c i) 1 (μ i)) ∧ (∀ i, c i ≤ e) ∧
      ∀ {w : HeightOneSpectrum (𝓞 E)}, w.conjPlace ≠ w → ∀ x : (w.adicCompletion E)ˣ,
        Valued.v (x : w.adicCompletion E) ≠ 1 →
          μ 0 (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w x)) ≠
            μ 1 (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w x)) := by
  classical
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace E) := inferInstance
  set T : ℤ := ((NumberField.Units.torsionOrder E : ℕ) : ℤ) with hT_def
  have hT : 1 ≤ T := by
    have := NumberField.Units.torsionOrder_pos E
    omega
  let c (i : Fin 2) (v : InfinitePlace E) : ℤ :=
    -T * ((-e v).toNat + if v = v₀ then (i : ℕ) else 0)
  -- An integer `u` of `E` with `u ū = 1` is a root of unity, so `u ^ T = 1` and every weight that
  -- is a multiple of `T` is trivial at `u`.
  have hex (i : Fin 2) : ∃ μ : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle,
      (∀ x : normOneIdeles (maximalRealSubfield E) E,
        x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ x = 1) ∧
        Φ.HasWeightTamePart (Q := ∅) (c i) 1 μ := by
    refine exists_hasWeightTamePart Φ (c i) 1 fun u hU hu ↦ ?_
    obtain ⟨u', rfl⟩ := MonoidHom.mem_range.mp
      ((FiniteAdeleRing.comap_unitEmbedding_integralUnits (𝓞 E) E).le hu)
    have htor :=
      u'.ideleNormMap_unitEmbedding_ringOfIntegers_eq_one_iff.mp (MonoidHom.mem_ker.mp hU)
    have hfin : IsOfFinOrder ((u' : 𝓞 E) : E) :=
      (algebraMap (𝓞 E) E).toMonoidHom.isOfFinOrder
        ((Units.coeHom _).isOfFinOrder ((CommGroup.mem_torsion _).mp htor))
    have hpow := hfin.pow_torsionOrder_eq_one
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [show c i v = T * -((-e v).toNat + if v = v₀ then (i : ℕ) else 0) by simp [c]; ring,
      zpow_mul, hT_def, zpow_natCast, ← map_pow]
    simp [hpow]
  choose μ hμ using hex
  refine ⟨μ, c, fun i ↦ (hμ i).1, fun i ↦ (hμ i).2, fun i v ↦ ?_, fun {w} hw x hx h ↦ ?_⟩
  · have hk : -e v ≤ ((-e v).toNat + if v = v₀ then (i : ℕ) else 0 : ℤ) := by
      have := Int.self_le_toNat (-e v)
      split_ifs <;> omega
    have hk0 : 0 ≤ ((-e v).toNat + if v = v₀ then (i : ℕ) else 0 : ℤ) := by
      split_ifs <;> omega
    simp only [c]
    nlinarith [hk0, hk, hT]
  -- The quotient `μ 0 / μ 1` has weight `T` at `v₀` and `0` elsewhere.
  have hq : Φ.HasWeightTamePart (Q := ∅) (c 0 + -c 1) (1 * 1⁻¹) (μ 0 * (μ 1)⁻¹) :=
    (hμ 0).2.mul (hμ 1).2.inv
  refine HasWeightTamePart.apply_ideleDivConj_ofAdicCompletion_ne_one
    (fun y hy ↦ by simp [(hμ 0).1 y hy, (hμ 1).1 y hy]) hq (v₀ := v₀)
    (fun v hv ↦ by simp [c, hv]) ?_ hw hx ?_
  · have hc01 : (c 0 + -c 1) v₀ = T := by simp [c]; ring
    rw [hc01]
    omega
  simp [h]

/-- **The strings `θ_{k,j}(μ₀)(ϖ_w)` and `θ_{k,j'}(μ₁)(ϖ_w)` are disjoint.** For every bound `e`
and every Hecke character `υ` of `E` there are characters `μ 0`, `μ 1` of the norm-one ideles as in
`exists_pair_hasWeightTamePart_apply_ideleDivConj_ne` such that, for all integers `k, j, j'`, every
split finite place `w` and every unit `x` of `E_w` that is not a unit of the local integers (a
uniformiser, for instance), the Hecke characters `θ_{k,j}(μ) = μ(· / conj ·) υ^{-k} ‖·‖^{j - k/2}`
take different values at `x`: `θ_{k,j}(μ 0)(x) ≠ θ_{k,j'}(μ 1)(x)`. -/
theorem exists_pair_finiteComponent_ne (Φ : CMType E) (υ : HeckeCharacter E)
    (e : InfinitePlace E → ℤ) :
    ∃ (μ : Fin 2 → normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)
      (hμ : ∀ i x, x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → μ i x = 1)
      (c : Fin 2 → InfinitePlace E → ℤ),
      (∀ i, Φ.HasWeightTamePart (Q := ∅) (c i) 1 (μ i)) ∧ (∀ i, c i ≤ e) ∧
      ∀ {w : HeightOneSpectrum (𝓞 E)}, w.conjPlace ≠ w → ∀ x : (w.adicCompletion E)ˣ,
        Valued.v (x : w.adicCompletion E) ≠ 1 → ∀ k j j' : ℤ,
          (ofNormOneHom (circleNormOneAutomorphicCharacter (μ 0) (hμ 0)) * υ ^ (-k) *
              normPow E ((j : ℂ) - (k : ℂ) / 2)).finiteComponent w x ≠
            (ofNormOneHom (circleNormOneAutomorphicCharacter (μ 1) (hμ 1)) * υ ^ (-k) *
              normPow E ((j' : ℂ) - (k : ℂ) / 2)).finiteComponent w x := by
  obtain ⟨μ, c, hμ, hc, hce, hsep⟩ := exists_pair_hasWeightTamePart_apply_ideleDivConj_ne Φ e
  refine ⟨μ, hμ, c, hc, hce, fun {w} hw x hx k j j' h ↦ ?_⟩
  set y := IdeleGroup.ofAdicCompletion (𝓞 E) E w x
  let ν : Fin 2 → normOneAutomorphicCharacters E := fun i ↦
    circleNormOneAutomorphicCharacter (μ i) (hμ i)
  -- Cancel the common factor `υ^{-k}`.
  have h' : ofNormOneHom (ν 0) (QuotientGroup.mk y) *
        normPow E ((j : ℂ) - (k : ℂ) / 2) (QuotientGroup.mk y) =
      ofNormOneHom (ν 1) (QuotientGroup.mk y) *
        normPow E ((j' : ℂ) - (k : ℂ) / 2) (QuotientGroup.mk y) := by
    simp only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply, mul_apply] at h
    have key (a b c a' c' : ℂˣ) (hh : a * b * c = a' * b * c') : a * c = a' * c' := by
      rw [mul_right_comm a b c, mul_right_comm a' b c'] at hh
      exact mul_right_cancel hh
    exact key _ _ _ _ _ h
  -- The base changes have absolute value `1` and `‖x‖ ≠ 1`, so `j = j'`.
  have hnorm (i : Fin 2) : ‖((ofNormOneHom (ν i) (QuotientGroup.mk y) : ℂˣ) : ℂ)‖ = 1 := by
    rw [ofNormOneHom_apply_mk]
    exact norm_val_apply_normOneAutomorphicCharacters _ _
  have hpow (s : ℂ) : ‖((normPow E s (QuotientGroup.mk y) : ℂˣ) : ℂ)‖ =
      ‖(x : w.adicCompletion E)‖ ^ s.re := by
    rw [norm_normPow_apply, ideleClassNorm_mk, coe_ideleNorm_ofAdicCompletion]
  have hx0 : (x : w.adicCompletion E) ≠ 0 := x.ne_zero
  have hjj : j = j' := by
    have h'' := congrArg (fun z : ℂˣ ↦ ‖(z : ℂ)‖) h'
    simp only [Units.val_mul, norm_mul, hnorm, one_mul, hpow] at h''
    have hre := (Real.rpow_right_inj (norm_pos_iff.mpr hx0)
      (mt Valued.toNormedField.norm_eq_one_iff.mp hx)).mp h''
    simp only [Complex.sub_re, Complex.intCast_re, Complex.div_ofNat_re] at hre
    exact_mod_cast (by linarith : (j : ℝ) = j')
  subst hjj
  have h0 := mul_right_cancel h'
  rw [ofNormOneHom_apply_mk, ofNormOneHom_apply_mk] at h0
  refine hsep hw x hx (Circle.ext ?_)
  simpa [ν, coe_circleNormOneAutomorphicCharacter_apply] using congrArg Units.val h0

end TauCeti.CMType
