/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.SplitWeil
import TauCeti.Analysis.Real.FiniteMaximumPrinciple
import TauCeti.LinearAlgebra.Submodule.QPochhammer.NormBound
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
import TauCeti.NumberTheory.NumberField.CMField.Split.PlaceAvoidance
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian.SplitWeil
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian.Summable
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.SplitPlace

/-!
# Vanishing of invariant functionals dominated by the zero terms

Let `E` be a CM field with CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, let `V` be a framed hermitian space of positive even rank `2 p`
over `E`, and let `T` be a framed hermitian space of rank `m > 2 p`. Let `θ` be a continuous linear
form on `𝒮(Hom(V, T))` invariant under the rational vectors, and write `ev_L` for the zero term of
`θ` along a Lagrangian `L` of `V` (`Matrix.IsLagrangian.zeroTerm`), and `ω` for the split Weil
representation of `G(V) × G(T)` on `𝒮(Hom(V, T))` (`TauCeti.WeilData.splitWeilRep`).

If `ℓ : 𝒮(Hom(V, T)) →L[ℂ] ℂ` is invariant under `G(T)` (`ℓ (ω(1, h) f) = ℓ f`) and for every `f`
the function `g ↦ ‖ℓ (ω(g, 1) f)‖ - ∑' L, ‖ev_L (ω(g, 1) vac)‖` is bounded above on `G(V)`, then
`ℓ = 0`. This is the vanishing criterion used to prove the Siegel–Weil formula in Weil's range.

The proof tests `ℓ` on polynomial Fock vectors tensored with finite Heisenberg translates of the
vacuum (`TauCeti.WeilData.map_eq_zero_of_map_realIntegrated_polyVector_eq_zero`). For each such
vector `φ` there is a split place `w` at which `φ` is a vacuum
(`TauCeti.NumberField.IsCMField.infinite_setOf_conjPlace_ne`). At `w`, the Hecke polynomial
identity (`TauCeti.WeilData.sum_submodule_smul_pairWeilRep_ofSplitPlace`) at `X = -q ^ p` relates
`(-1; q)_m · ℓ (ω(g, 1) φ)` to a weighted sum of `ℓ (ω(g · ι_w(γ_U⁻¹), 1) φ)` over the subspaces
`U` of `𝔽_w ^ n`, whose total weight is strictly less than `‖(-1; q)_m‖`
(`TauCeti.sum_submodule_norm_qPochhammer_mul_neg_pow_mul_pow_choose_lt`). On the zero terms of the
vacuum, all summands have the same phase
(`Matrix.IsLagrangian.exists_zeroTerm_splitWeilRep_schrodingerOp_eq`), so `σ(g) = ∑' L,
‖ev_L (ω(g, 1) vac)‖` satisfies the reverse inequality. The finite maximum principle
(`TauCeti.nonpos_of_mul_le_sum`) gives `‖ℓ (ω(g, 1) φ)‖ ≤ σ(g)` for all `g`, and scaling `φ` forces
`ℓ φ = 0`.

## Main results

* `TauCeti.FramedHermitianSpace.eq_zero_of_bddAbove_norm_sub_tsum_norm_zeroTerm`: a `G(T)`-invariant
  continuous linear functional on `𝒮(Hom(V, T))` dominated up to an additive constant by
  `g ↦ ∑' L, ‖ev_L (ω(g, 1) vac)‖` vanishes.

## Attribution

Adapted from `New.SiegelWeil.exists_zeroTerm_transferPoint_eq`,
`New.SiegelWeil.sum_norm_mul_norm_zeroTerm_le` and `New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm` in
`src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There the
summability of the zero terms is taken as a hypothesis and the canonical theta functional is fixed;
here summability is derived from `TauCeti.FramedHermitianSpace.summable_norm_zeroTerm` and `θ` is
any continuous form invariant under the rational vectors.
-/

public section
noncomputable section

open Finset HeckeRing.GLn IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix Module NumberField NumberField.IsCMField
  TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.ReproducingModel
  TauCeti.WeilData
open scoped ComplexConjugate ComplexOrder NumberField NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

section FixedPlace

variable {w : HeightOneSpectrum (𝓞 E)}

local notation3 "𝔽_w" => ResidueField (w.adicCompletionIntegers E)
local notation3 "q_w" => Nat.card (𝓞 E ⧸ w.asIdeal)

private theorem splitPlaceCharacter_one_at_uniformizer (m : ℕ)
    (π : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).IsUniformizer
        (u : w.adicCompletion E)}) :
    (W.splitPlaceCharacter 1 m w π.val : ℂ) =
      ((W.υ.finiteComponent w π.val : ℂ)⁻¹ * √q_w) ^ m := by
  rw [W.splitPlaceCharacter_eq_frobeniusValue (a := 1) (ν := 1) (fun _ ↦ rfl) m π,
    frobeniusValue_def, _root_.one_apply, Circle.coe_one, one_mul, mul_pow, inv_pow]

private theorem splitPlaceCharacter_upsilon_pow_at_uniformizer (p : ℕ)
    (π : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).IsUniformizer
        (u : w.adicCompletion E)}) :
    (W.splitPlaceCharacter (normOneAutomorphicRestriction W.υ ^ p) (2 * p) w π.val : ℂ) =
      (q_w : ℂ) ^ p := by
  have h1 := splitPlaceCharacter_one_at_uniformizer W (2 * p) π
  rw [W.splitPlaceCharacter_apply, OneMemClass.coe_one, _root_.one_apply, Units.val_one,
    one_mul] at h1
  have ha : ((normOneAutomorphicRestriction W.υ ^ p).val
      (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w π.val)) : ℂ) =
      (W.υ.finiteComponent w π.val : ℂ) ^ (2 * p) := by
    have hbc : ofNormOneHom (normOneAutomorphicRestriction W.υ ^ p) = W.υ ^ (2 * p) := by
      rw [map_pow, ofNormOneHom_normOneAutomorphicRestriction W.isSplitting.apply_conj, ← pow_mul]
    simpa only [ofNormOneHom_apply, finiteComponent_ofNormOne_apply,
      HeckeCharacter.finiteComponent_pow, _root_.pow_apply, Units.val_pow_eq_pow_val] using
      congrArg (fun χ : HeckeCharacter E ↦ (χ.finiteComponent w π.val : ℂ)) hbc
  rw [W.splitPlaceCharacter_apply, h1, ha, ← mul_pow, ← mul_assoc,
    mul_inv_cancel₀ (Units.ne_zero _), one_mul, pow_mul, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

omit [DecidableEq n] [DecidableEq n'] in
/-- The weight of a subspace `U ⊆ 𝔽_w ^ n` in the split-place Hecke transfer identity at
`X = -q_w ^ p`. -/
private def transferWeight (p k m : ℕ)
    (π : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).IsUniformizer
        (u : w.adicCompletion E)})
    (U : Submodule 𝔽_w (n → 𝔽_w)) : ℂ :=
  qPochhammer (-(q_w : ℂ) ^ p) (q_w : ℂ) k *
    ((-(-(q_w : ℂ) ^ p * (q_w : ℂ) ^ k / W.splitPlaceCharacter 1 m w π.val)) ^ finrank 𝔽_w U *
      (q_w : ℂ) ^ (finrank 𝔽_w U).choose 2)

omit [DecidableEq n] [DecidableEq n'] in
/-- The total norm of `transferWeight` over all subspaces of `𝔽_w ^ n` is strictly less than
`‖(-1; q_w)_m‖` when `n` has positive even rank `2 p` and `m = 2 p + k` with `k > 0`. -/
private theorem sum_norm_transferWeight_lt [Fintype (Submodule 𝔽_w (n → 𝔽_w))]
    (π : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).IsUniformizer
        (u : w.adicCompletion E)})
    {p k : ℕ} (hn : Fintype.card n = 2 * p) (hp : 0 < p) (hk_pos : 0 < k)
    (hk : Fintype.card n' = Fintype.card n + k) :
    ∑ U : Submodule 𝔽_w (n → 𝔽_w), ‖transferWeight W p k (Fintype.card n') π U‖ <
      ‖qPochhammer (-1 : ℂ) (q_w : ℂ) (Fintype.card n')‖ := by
  have hq_nat : Nat.card 𝔽_w = q_w :=
    Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers (K := E)).symm.toEquiv
  have hq_pos : (0 : ℝ) < (q_w : ℝ) := Nat.cast_pos.2 Nat.card_pos
  have hy_norm : ‖(-(q_w : ℂ) ^ p * (q_w : ℂ) ^ k /
      W.splitPlaceCharacter 1 (Fintype.card n') w π.val)‖ ^ 2 ≤ (Nat.card 𝔽_w : ℝ) ^ k := by
    rw [splitPlaceCharacter_one_at_uniformizer W (Fintype.card n') π, hq_nat]
    have hυ : ‖(W.υ.finiteComponent w π.val : ℂ)‖ = 1 := by
      rw [HeckeCharacter.finiteComponent_apply]
      exact W.isSplitting.norm_apply _
    have hsqrt : (√(q_w : ℝ) ^ Fintype.card n') ^ 2 = (q_w : ℝ) ^ Fintype.card n' := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq_pos.le]
    simp only [norm_div, norm_mul, norm_neg, norm_pow, norm_inv, hυ, inv_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      mul_pow, hsqrt]
    rw [div_le_iff₀ (pow_pos hq_pos _), hk, hn]
    ring_nf
    exact le_rfl
  have hlt := sum_submodule_norm_qPochhammer_mul_neg_pow_mul_pow_choose_lt
    (K := 𝔽_w) (V := n → 𝔽_w) (by simpa [Module.finrank_pi] using hn) hp hk_pos hy_norm
  rw [congrArg (Nat.cast : ℕ → ℂ) hq_nat, ← hn, ← hk] at hlt
  exact hlt

/-- Applying a `G(T)`-invariant continuous linear form `L` to the split-place Hecke identity for
`splitWeilRep` at `X = -q_w ^ p` relates `(-1; q_w)_m · L (ω(g, 1) f)` to the weighted sum of
`L (ω(g · ι_w(γ_U⁻¹), 1) f)` over the subspaces `U` of `𝔽_w ^ n`. -/
private theorem qPochhammer_mul_apply_splitWeilRep_eq_sum [Fintype (Submodule 𝔽_w (n → 𝔽_w))]
    (hw : w.conjPlace ≠ w) {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ)
    (π : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).IsUniformizer
        (u : w.adicCompletion E)})
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π.val)
    {γ : Submodule 𝔽_w (n → 𝔽_w) → GL n (w.adicCompletion E)}
    (hγ : ∀ U, ∃ A B : Matrix n n (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {p k : ℕ} (hn : Fintype.card n = 2 * p) (hk : Fintype.card n' = Fintype.card n + k)
    {L : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hL : ∀ (h : adelicUnitaryGroup E s') (f : W.spaceOfData (pairSigns s' s)),
      L (W.splitWeilRep s s' h₄ h₇ (1, h) f) = L f)
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) {w} f = f)
    (g : adelicUnitaryGroup E s) :
    qPochhammer (-1 : ℂ) (q_w : ℂ) (Fintype.card n') * L (W.splitWeilRep s s' h₄ h₇ (g, 1) f) =
      ∑ U : Submodule 𝔽_w (n → 𝔽_w), transferWeight W p k (Fintype.card n') π U *
        L (W.splitWeilRep s s' h₄ h₇ (g * adelicUnitaryGroup.ofFinite E s
          (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹), 1) f) := by
  let _ : Fintype (Submodule 𝔽_w (n' → 𝔽_w)) := Fintype.ofFinite _
  have hϖ_ne : algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E) ϖ ≠ 0 :=
    hπ.symm ▸ Units.ne_zero _
  choose γ' hγ' using fun U : Submodule 𝔽_w (n' → 𝔽_w) ↦
    exists_generalLinearGroup_residueKer_eq hϖ.not_isUnit hϖ_ne U
  have hα : (W.splitPlaceCharacter (normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
      (Fintype.card n) w π.val : ℂ) = (q_w : ℂ) ^ p := by
    rw [show Fintype.card n / 2 = p by omega, hn]
    exact splitPlaceCharacter_upsilon_pow_at_uniformizer W p π
  have ha :
      (ofNormOneHom (normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))).conductorExponent
        w = 0 := by
    rw [map_pow, ofNormOneHom_normOneAutomorphicRestriction W.isSplitting.apply_conj, ← pow_mul,
      ← zpow_natCast]
    exact W.υ.conductorExponent_zpow_eq_zero _ w (W.isSplitting.conductorExponent_eq_zero w)
  have happ := congrArg (fun v ↦ L (W.splitWeilRep s s' h₄ h₇ (g, 1) v))
    (W.sum_submodule_smul_pairWeilRep_ofSplitPlace
      (normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) 1 h₄ h₇ hw ha
      (by simp) hϖ hπ hγ hγ' hk hf (-(q_w : ℂ) ^ p))
  simp only [map_sum, map_smul, ← splitWeilRep_def, smul_eq_mul] at happ
  have hratio : -((-(q_w : ℂ) ^ p) / (W.splitPlaceCharacter
      (normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) (Fintype.card n) w π.val : ℂ)) =
      1 := by
    rw [hα, neg_div, neg_neg, div_self (pow_ne_zero p (Nat.cast_ne_zero.2 Nat.card_pos.ne'))]
  have hcomm (h : adelicUnitaryGroup E s') :
      L (W.splitWeilRep s s' h₄ h₇ (g, 1) (W.splitWeilRep s s' h₄ h₇ (1, h) f)) =
        L (W.splitWeilRep s s' h₄ h₇ (g, 1) f) := by
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul,
      show (g, h) = (1, h) * (g, 1) by simp, map_mul, mul_apply_eq_comp, hL]
  have hq_res : (Nat.card 𝔽_w : ℂ) = (q_w : ℂ) :=
    congrArg (Nat.cast : ℕ → ℂ)
      (Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers (K := E)).symm.toEquiv)
  simp_rw [hratio, one_pow, one_mul, hcomm, ← sum_mul, ← hq_res] at happ
  rw [show ∑ U : Submodule 𝔽_w (n' → 𝔽_w), (Nat.card 𝔽_w : ℂ) ^ (finrank 𝔽_w U).choose 2 =
      qPochhammer (-1 : ℂ) (Nat.card 𝔽_w : ℂ) (Fintype.card n') by
      simpa [Module.finrank_pi, qPochhammer_def, sub_neg_eq_add] using
        sum_submodule_pow_choose_mul_pow (K := 𝔽_w) (V := n' → 𝔽_w) (1 : ℂ),
    hq_res, mul_sum] at happ
  rw [happ]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, transferWeight]
  ring

/-- On the zero term along a Lagrangian `L` of `V` at `ω(g, 1) vac`, all summands of the split-place
Hecke sum have the same phase, so the sum of their norms is at most the norm of their sum. -/
private theorem sum_norm_mul_norm_zeroTerm_splitWeilRep_le
    (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    [Fintype (Submodule 𝔽_w (n → 𝔽_w))] (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ)
    (π : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).IsUniformizer
        (u : w.adicCompletion E)})
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π.val)
    {γ : Submodule 𝔽_w (n → 𝔽_w) → GL n (w.adicCompletion E)}
    (hγ : ∀ U, ∃ A B : Matrix n n (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {p k : ℕ} (L : {L : Submodule E (n → E) // V.gram.IsLagrangian L})
    (g : adelicUnitaryGroup E s) :
    ∑ U : Submodule 𝔽_w (n → 𝔽_w), ‖transferWeight W p k (Fintype.card n') π U‖ *
        ‖L.property.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g * adelicUnitaryGroup.ofFinite E s
          (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹), 1)
            (W.dataVacuum (pairSigns s' s)))‖ ≤
      ‖∑ U : Submodule 𝔽_w (n → 𝔽_w), transferWeight W p k (Fintype.card n') π U *
        L.property.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g * adelicUnitaryGroup.ofFinite E s
          (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹), 1)
            (W.dataVacuum (pairSigns s' s)))‖ := by
  have hc := indicatorOne_singleton_mul_star_eq_zero_iff.2 hw
  obtain ⟨v, hv⟩ := L.property.exists_zeroTerm_splitWeilRep_schrodingerOp_eq T W hθ h₄ h₇ hc (g, 1)
    (W.dataVacuum (pairSigns s' s))
  set c : ℂ := qPochhammer (-(q_w : ℂ) ^ p) (q_w : ℂ) k
  have hterm (U : Submodule 𝔽_w (n → 𝔽_w)) :
      ∃ r : ℝ, 0 ≤ r ∧ transferWeight W p k (Fintype.card n') π U *
        L.property.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g * adelicUnitaryGroup.ofFinite E s
          (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹), 1)
            (W.dataVacuum (pairSigns s' s))) = (r : ℂ) * (c * v) := by
    have hact := W.pairWeilRep_ofSplitPlace_inv
      (normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) 1 h₄ h₇ hw
      (by simp) hϖ hπ (hγ U) (W.projOn_dataVacuum (s := pairSigns s' s))
    rw [← splitWeilRep_def] at hact
    have hnonneg : (0 : (n' × n → 𝔸ᶠ[E]) → ℂ) ≤ splitPlaceBoxIndicator w (γ U)⁻¹ (1 : GL n' _) :=
      fun x ↦ by rw [Pi.zero_apply, splitPlaceBoxIndicator_apply]; split_ifs <;> simp
    obtain ⟨r₀, hr₀, hzero⟩ := hv _
      ((W.mem_range_schrodingerCombination_iff hc).1
        (W.splitPlaceBoxIndicator_mem_range_schrodingerCombination hw (γ U)⁻¹ 1)) hnonneg
    refine ⟨((q_w : ℝ) ^ p * (q_w : ℝ) ^ k) ^ finrank 𝔽_w U * (q_w : ℝ) ^ (finrank 𝔽_w U).choose 2 *
      r₀, by positivity, ?_⟩
    rw [show (g * adelicUnitaryGroup.ofFinite E s
          (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹), (1 : adelicUnitaryGroup E s')) =
        (g, 1) * (adelicUnitaryGroup.ofFinite E s
          (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹), 1) by simp,
      map_mul, mul_apply_eq_comp, hact, map_smul, map_smul, smul_eq_mul, hzero, transferWeight]
    have hcancel :
        ((-(-(q_w : ℂ) ^ p * (q_w : ℂ) ^ k / W.splitPlaceCharacter 1 (Fintype.card n') w π.val)) ^
          finrank 𝔽_w U * (W.splitPlaceCharacter 1 (Fintype.card n') w π.val : ℂ) ^ finrank 𝔽_w U) =
        ((q_w : ℂ) ^ p * (q_w : ℂ) ^ k) ^ finrank 𝔽_w U := by
      rw [← mul_pow, neg_mul, div_mul_cancel₀ _ (Units.ne_zero _), neg_mul, neg_neg]
    push_cast
    linear_combination c * (q_w : ℂ) ^ (finrank 𝔽_w U).choose 2 * (r₀ : ℂ) * v * hcancel
  choose r hr_nonneg hr_eq using hterm
  simp_rw [← norm_mul, hr_eq, ← sum_mul, ← Complex.ofReal_sum, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hr_nonneg _), Real.norm_of_nonneg (sum_nonneg fun U _ ↦ hr_nonneg U),
    ← sum_mul]
  exact le_rfl

/-- At a split place `w`, any `G(T)`-invariant functional `ℓ` dominated up to an additive constant
by `σ(g) = ∑' L, ‖ev_L (ω(g, 1) vac)‖` satisfies `‖ℓ (ω(g, 1) f)‖ ≤ σ g` whenever `P^{w} f = f`. -/
private theorem norm_apply_splitWeilRep_le_of_projOn_eq
    (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ) (hw : w.conjPlace ≠ w)
    {p k : ℕ} (hn : Fintype.card n = 2 * p) (hp : 0 < p) (hk_pos : 0 < k)
    (hk : Fintype.card n' = Fintype.card n + k)
    {ℓ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hℓ : ∀ (h : adelicUnitaryGroup E s') (f : W.spaceOfData (pairSigns s' s)),
      ℓ (W.splitWeilRep s s' h₄ h₇ (1, h) f) = ℓ f)
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) {w} f = f)
    (h_bound : BddAbove (Set.range fun g : adelicUnitaryGroup E s ↦
      ‖ℓ (W.splitWeilRep s s' h₄ h₇ (g, 1) f)‖ -
        ∑' L : {L : Submodule E (n → E) // V.gram.IsLagrangian L},
          ‖L.property.zeroTerm T W θ
            (W.splitWeilRep s s' h₄ h₇ (g, 1) (W.dataVacuum (pairSigns s' s)))‖))
    (g : adelicUnitaryGroup E s) :
    ‖ℓ (W.splitWeilRep s s' h₄ h₇ (g, 1) f)‖ -
      ∑' L : {L : Submodule E (n → E) // V.gram.IsLagrangian L},
        ‖L.property.zeroTerm T W θ
          (W.splitWeilRep s s' h₄ h₇ (g, 1) (W.dataVacuum (pairSigns s' s)))‖ ≤ 0 := by
  have hm : Fintype.card n < Fintype.card n' := by omega
  have hsum (g : adelicUnitaryGroup E s) :
      Summable fun L : {L : Submodule E (n → E) // V.gram.IsLagrangian L} ↦
        ‖L.property.zeroTerm T W θ
          (W.splitWeilRep s s' h₄ h₇ (g, 1) (W.dataVacuum (pairSigns s' s)))‖ :=
    ((V.summable_norm_zeroTerm T W hθ h₄ h₇ (fun _ ↦ hm)).mul_right _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun L ↦ ContinuousLinearMap.le_opNorm _ _
  obtain ⟨ϖ, hϖ_unif⟩ := Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial
    (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ)))
  have hϖ : Irreducible ϖ :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 hϖ_unif.is_generator
  have hϖ_ne : algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E) ϖ ≠ 0 :=
    (IsFractionRing.injective (w.adicCompletionIntegers E) (w.adicCompletion E)).ne hϖ.ne_zero
  let π : {u : (w.adicCompletion E)ˣ //
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).IsUniformizer
        (u : w.adicCompletion E)} := ⟨Units.mk0 _ hϖ_ne, hϖ_unif⟩
  let _ : Fintype (Submodule 𝔽_w (n → 𝔽_w)) := Fintype.ofFinite _
  choose γ hγ using fun U : Submodule 𝔽_w (n → 𝔽_w) ↦
    exists_generalLinearGroup_residueKer_eq hϖ.not_isUnit hϖ_ne U
  let t (U : Submodule 𝔽_w (n → 𝔽_w)) := adelicUnitaryGroup.ofFinite E s
    (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹)
  refine nonpos_of_mul_le_sum (r := fun U g ↦ g * t U) (fun _ _ ↦ norm_nonneg _)
    (sum_norm_transferWeight_lt W π hn hp hk_pos hk) h_bound (fun g ↦ ?_) g
  have hsub : ‖qPochhammer (-1 : ℂ) (q_w : ℂ) (Fintype.card n')‖ *
        ‖ℓ (W.splitWeilRep s s' h₄ h₇ (g, 1) f)‖ ≤
      ∑ U, ‖transferWeight W p k (Fintype.card n') π U‖ *
        ‖ℓ (W.splitWeilRep s s' h₄ h₇ (g * t U, 1) f)‖ := by
    rw [← norm_mul,
      qPochhammer_mul_apply_splitWeilRep_eq_sum W h₄ h₇ hw hϖ π rfl hγ hn hk hℓ hf g]
    exact (norm_sum_le _ _).trans (sum_le_sum fun U _ ↦ by rw [norm_mul])
  have hsuper : ∑ U, ‖transferWeight W p k (Fintype.card n') π U‖ *
        ∑' L : {L : Submodule E (n → E) // V.gram.IsLagrangian L},
          ‖L.property.zeroTerm T W θ
            (W.splitWeilRep s s' h₄ h₇ (g * t U, 1) (W.dataVacuum (pairSigns s' s)))‖ ≤
      ‖qPochhammer (-1 : ℂ) (q_w : ℂ) (Fintype.card n')‖ *
        ∑' L : {L : Submodule E (n → E) // V.gram.IsLagrangian L},
          ‖L.property.zeroTerm T W θ
            (W.splitWeilRep s s' h₄ h₇ (g, 1) (W.dataVacuum (pairSigns s' s)))‖ := by
    refine hasSum_le (fun L ↦ ?_) (hasSum_sum fun U _ ↦ (hsum _).hasSum.mul_left _)
      ((hsum _).hasSum.mul_left _)
    refine (sum_norm_mul_norm_zeroTerm_splitWeilRep_le
      W h₄ h₇ V T hθ hw hϖ π rfl hγ L g).trans_eq ?_
    rw [← norm_mul, qPochhammer_mul_apply_splitWeilRep_eq_sum W h₄ h₇ hw hϖ π rfl hγ hn hk
      (L.property.zeroTerm_splitWeilRep_one_left T W hθ h₄ h₇) W.projOn_dataVacuum g]
  simp only [mul_sub, sum_sub_distrib]
  exact sub_le_sub hsub hsuper

end FixedPlace

/-- Every polynomial Fock vector tensored with a finite Heisenberg translate of the vacuum is fixed
by the vacuum projection at some split place `w`. -/
private theorem exists_splitPlace_projOn_realIntegrated_eq [DecidableEq (InfinitePlace E)]
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (y : n' × n → 𝔸ᶠ[E]) :
    ∃ w : HeightOneSpectrum (𝓞 E), w.conjPlace ≠ w ∧
      W.projOn (pairSigns s' s) {w}
        (W.realIntegrated (pairSigns s' s) (Fock.polyVector (Fock.blockSign (InfinitePlace E) _) P)
          (W.finHeisenbergOp (pairSigns s' s) y (W.dataVacuum (pairSigns s' s)))) =
        W.realIntegrated (pairSigns s' s) (Fock.polyVector (Fock.blockSign (InfinitePlace E) _) P)
          (W.finHeisenbergOp (pairSigns s' s) y (W.dataVacuum (pairSigns s' s))) := by
  have hfin : (⋃ i : n' × n, {w : HeightOneSpectrum (𝓞 E) | y i w ∉ w.adicCompletionIntegers E} ∪
      {w : HeightOneSpectrum (𝓞 E) |
        y i w.conjPlace ∉ w.conjPlace.adicCompletionIntegers E}).Finite :=
    Set.finite_iUnion fun i ↦ (Filter.eventually_cofinite.1 (y i).property).union
      ((Filter.eventually_cofinite.1 (y i).property).preimage
        (Function.Involutive.injective conjPlace_conjPlace).injOn)
  obtain ⟨w, hw, hyw⟩ :=
    ((TauCeti.NumberField.IsCMField.infinite_setOf_conjPlace_ne E).sdiff hfin).nonempty
  refine ⟨w, hw, ?_⟩
  have hy : y ∈ integralBox ({w} ∪ conjPlace ⁻¹' {w}) := by
    rw [mem_integralBox_iff_forall_mem]
    intro i u hu
    rcases hu with rfl | hu
    · exact by_contra fun h ↦ hyw (Set.mem_iUnion.2 ⟨i, Or.inl h⟩)
    · have hu' : u = w.conjPlace := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using congrArg conjPlace hu
      subst hu'
      exact by_contra fun h ↦ hyw (Set.mem_iUnion.2 ⟨i, Or.inr h⟩)
  rw [projOn_realIntegrated, projOn_finHeisenbergOp_dataVacuum, ite_eq_left hy]

/-- **Vanishing of invariant functionals dominated by the zero terms.** Let `V` be a framed
hermitian space of positive even rank `2 p` and `T` a framed hermitian space of rank `m > 2 p`,
and let `θ` be a continuous linear form on `𝒮(Hom(V, T))` invariant under the rational vectors. If
`ℓ : 𝒮(Hom(V, T)) →L[ℂ] ℂ` is invariant under `G(T)` acting by the split Weil representation
`ω(1, h)`, and for every `f` the function
`g ↦ ‖ℓ (ω(g, 1) f)‖ - ∑' L, ‖ev_L (ω(g, 1) vac)‖` is bounded above on `G(V)`, then `ℓ = 0`. -/
theorem eq_zero_of_bddAbove_norm_sub_tsum_norm_zeroTerm
    (V : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
    {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
    [Nonempty n] (heven : Even (Fintype.card n)) (hm : Fintype.card n < Fintype.card n')
    {ℓ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hℓ : ∀ (h : adelicUnitaryGroup E s') (f : W.spaceOfData (pairSigns s' s)),
      ℓ (W.splitWeilRep s s' h₄ h₇ (1, h) f) = ℓ f)
    (h_bound : ∀ f : W.spaceOfData (pairSigns s' s),
      BddAbove (Set.range fun g : adelicUnitaryGroup E s ↦
        ‖ℓ (W.splitWeilRep s s' h₄ h₇ (g, 1) f)‖ -
          ∑' L : {L : Submodule E (n → E) // V.gram.IsLagrangian L},
            ‖L.property.zeroTerm T W θ
              (W.splitWeilRep s s' h₄ h₇ (g, 1) (W.dataVacuum (pairSigns s' s)))‖)) :
    ℓ = 0 := by
  have : DecidableEq (InfinitePlace E) := Classical.decEq _
  obtain ⟨p, hp_eq⟩ := heven
  have hn : Fintype.card n = 2 * p := by omega
  have hp : 0 < p := by have := Fintype.card_pos (α := n); omega
  obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_add_of_lt hm
  have hk : Fintype.card n' = Fintype.card n + (k₀ + 1) := by omega
  refine ContinuousLinearMap.ext fun _ ↦
    W.map_eq_zero_of_map_realIntegrated_polyVector_eq_zero (S := ∅)
      (by rw [W.projOn_empty]; rfl) (L := ℓ) fun P y _ ↦ ?_
  set φ := W.realIntegrated (pairSigns s' s)
      (Fock.polyVector (Fock.blockSign (InfinitePlace E) _) P)
      (W.finHeisenbergOp (pairSigns s' s) y (W.dataVacuum (pairSigns s' s)))
  by_contra h_ne
  obtain ⟨w, hw, hφ⟩ := exists_splitPlace_projOn_realIntegrated_eq W (s := s) (s' := s') P y
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℂ
    (∑' L : {L : Submodule E (n → E) // V.gram.IsLagrangian L},
      ‖L.property.zeroTerm T W θ
        (W.splitWeilRep s s' h₄ h₇ (1, 1) (W.dataVacuum (pairSigns s' s)))‖)
  have hlarge := norm_apply_splitWeilRep_le_of_projOn_eq W h₄ h₇ V T hθ hw hn hp (Nat.succ_pos k₀)
    hk hℓ (f := (a / ℓ φ) • φ) (by rw [map_smul, hφ]) (h_bound _) 1
  rw [hℓ 1, map_smul, smul_eq_mul, div_mul_cancel₀ _ h_ne] at hlarge
  linarith

end TauCeti.FramedHermitianSpace
