/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.KummerChart.Basic
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import Mathlib.RingTheory.IntegralDomain

/-!
# The letters of a Kummer chart

For a Kummer chart `k` with constant field `𝔽_{p^f}` inside the tilt of `𝓞_ℂ_[p]`, the letters are
the units of `𝔽_{p^f}`. A letter `i` singles out the ring maps `g` of a ring of coefficients into
`ℂ_[p]` with `g ζ = θ([i])`, where `[i]` is the Teichmüller lift; `φ ^ a` sends `[i]` to
`[i ^ (p ^ a)]`.

## Main definitions

* `TauCeti.PadicComplexInt.KummerChart.Letter`: the letters, a finite cyclic group with
  `p ^ f - 1` elements.
* `TauCeti.PadicComplexInt.KummerChart.letterFrob`: the permutation `i ↦ i ^ p`.
* `TauCeti.PadicComplexInt.KummerChart.letterTeich`: the Teichmüller lift, in the ring `S` of the
  chart.
* `TauCeti.PadicComplexInt.KummerChart.Letter.stepBack`: the letter `a` steps before `i`.

## Main statements

* `TauCeti.PadicComplexInt.KummerChart.natCard_letter`: there are `p ^ f - 1` letters.
* `TauCeti.PadicComplexInt.KummerChart.sum_letterTeich_inv_pow`: character orthogonality,
  `Σ_i [i]⁻ⁿ` is `q` for `n = 0` and `0` for `0 < n < q`, `q` the number of letters.
* `TauCeti.PadicComplexInt.KummerChart.frobenius_letterTeich`: `φ [i] = [i ^ p]`.
* `TauCeti.PadicComplexInt.KummerChart.smul_letterTeich`: the chart subgroup fixes every `[i]`.

## Provenance

Adapted from `src/Lib/PadicHodge/Kisin/Modules.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PadicComplexInt.KummerChart

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ε : PreTilt 𝓞_ℂ_[p] p} (k : KummerChart j ε)

/-- The letters of a Kummer chart: the units of the field with `p ^ f` elements in the tilt of
`𝓞_ℂ_[p]`. -/
def Letter : Type := (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f)ˣ

instance : CommGroup k.Letter := inferInstanceAs (CommGroup (_ˣ))

/-- The constant field of the chart has `p ^ f` elements. -/
theorem natCard_constField : Nat.card (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f) = p ^ k.f :=
  TauCeti.IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring p k.chart.f_ne_zero

instance : Finite (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f) :=
  Nat.finite_of_card_ne_zero (by
    rw [natCard_constField]
    exact (pow_pos (Fact.out : p.Prime).pos _).ne')

instance : Finite k.Letter := inferInstanceAs (Finite (_ˣ))

instance : Fintype k.Letter := Fintype.ofFinite _

instance : IsCyclic k.Letter := inferInstanceAs (IsCyclic (_ˣ))

/-- There are `p ^ f - 1` letters. -/
theorem natCard_letter : Nat.card k.Letter = p ^ k.f - 1 := by
  let := (isField_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.chart.f_ne_zero).toField
  calc Nat.card k.Letter = Nat.card (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f) - 1 :=
        Nat.card_units _
    _ = p ^ k.f - 1 := by rw [natCard_constField]

/-- The number `p ^ f - 1` of letters is invertible in `ℤ_[p]`, being a unit modulo `p`. -/
instance : Invertible (Fintype.card k.Letter : ℤ_[p]) :=
  IsUnit.invertible <| .of_map PadicInt.toZMod _ <| by
    rw [Fintype.card_eq_nat_card, natCard_letter, map_natCast,
      Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), Nat.cast_pow, ZMod.natCast_self,
      zero_pow k.chart.f_ne_zero, Nat.cast_one, zero_sub]
    exact isUnit_one.neg

/-- The permutation `i ↦ i ^ p` of the letters. -/
def letterFrob : Equiv.Perm k.Letter :=
  (Units.mapEquiv (frobeniusEquiv (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f)
    p).toMulEquiv).toEquiv

/-- `letterFrob i = i ^ p`. -/
theorem letterFrob_apply (i : k.Letter) : k.letterFrob i = i ^ p :=
  -- the Frobenius of a ring of characteristic `p` is `x ↦ x ^ p` by definition
  Units.ext (rfl)

/-- The Teichmüller lift of a letter, in the ring `S` of the chart. -/
def letterTeich : k.Letter →* k.chart.S :=
  ((k.chart.seriesMap.comp PowerSeries.C).toMonoidHom.codRestrict k.chart.S
      fun _ ↦ k.chart.seriesMap_mem_S _).comp
    ((WittVector.teichmuller p).comp
      (Units.coeHom (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f) : k.Letter →* _))

/-- The Teichmüller lift `[i]` of a letter, as an element of `A_inf`. -/
theorem coe_letterTeich (i : k.Letter) :
    (k.letterTeich i : WittVector p (PreTilt 𝓞_ℂ_[p] p)) =
      WittVector.teichmuller p
        (Units.val (α := frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f) i :
          PreTilt 𝓞_ℂ_[p] p) := by
  simp only [letterTeich, MonoidHom.comp_apply, MonoidHom.codRestrict_apply,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_comp, Function.comp_apply,
    Perfectoid.Chart.seriesMap_C]
  -- the remaining composite is `teichmuller` applied to the unit, by definition
  exact WittVector.map_teichmuller p (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f).subtype
    (Units.val (α := frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f) i)

/-! ### Teichmüller lifts of letters -/

/-- Distinct letters have distinct Teichmüller lifts. -/
theorem coe_letterTeich_injective :
    Function.Injective fun i : k.Letter ↦ (k.letterTeich i : WittVector p (PreTilt 𝓞_ℂ_[p] p)) := by
  intro a b h
  have h0 := congrArg (WittVector.coeff · 0) h
  simp only [coe_letterTeich, WittVector.teichmuller_coeff_zero] at h0
  exact Units.ext (Subtype.ext h0)

/-- Character orthogonality for the Teichmüller lifts: `Σ_i [i]⁻ⁿ` is `q` for `n = 0` and `0` for
`0 < n < q`, where `q` is the number of letters. -/
theorem sum_letterTeich_inv_pow {n : ℕ} (hn : n < Fintype.card k.Letter) :
    ∑ i : k.Letter, (k.letterTeich i⁻¹ : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ n =
      if n = 0 then (Fintype.card k.Letter : WittVector p (PreTilt 𝓞_ℂ_[p] p)) else 0 := by
  split_ifs with h0
  · simp [h0]
  let f : k.Letter →* WittVector p (PreTilt 𝓞_ℂ_[p] p) :=
    (powMonoidHom n).comp (k.chart.S.subtype.toMonoidHom.comp k.letterTeich)
  have hf : f ≠ 1 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := k.Letter)
    have hord : orderOf g = Fintype.card k.Letter := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
    intro h1
    have hg1 := DFunLike.congr_fun h1 g
    refine pow_ne_one_of_lt_orderOf h0 (by rw [hord]; exact hn) (k.coe_letterTeich_injective ?_)
    simpa [f] using hg1
  refine (Fintype.sum_equiv (Equiv.inv k.Letter) _ (fun i ↦ f i) fun i ↦ by simp [f]).trans ?_
  exact sum_hom_units_eq_zero f hf

/-- The Witt vector Frobenius sends the lift of `i` to the lift of `i ^ p`. -/
theorem frobenius_letterTeich (i : k.Letter) :
    WittVector.frobenius (k.letterTeich i : WittVector p (PreTilt 𝓞_ℂ_[p] p)) =
      k.letterTeich (k.letterFrob i) := by
  rw [coe_letterTeich, coe_letterTeich, WittVector.frobenius_teichmuller, letterFrob_apply,
    ← map_pow, ← SubmonoidClass.coe_pow]
  -- a power of a letter is the power of the unit
  exact congrArg (fun u : frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f ↦
      WittVector.teichmuller p (u : PreTilt 𝓞_ℂ_[p] p))
    (Units.val_pow_eq_pow_val (α := frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f) i p).symm

/-- The chart subgroup fixes the Teichmüller lifts of the letters. -/
theorem smul_letterTeich {g : Γ} (hg : g ∈ k.subgroup) (i : k.Letter) :
    j g • (k.letterTeich i : WittVector p (PreTilt 𝓞_ℂ_[p] p)) = k.letterTeich i := by
  have h := ((fixesConstAndThetaZ_iff _ _).mp (k.mem_subgroup_iff.mp hg)).1
    (WittVector.teichmuller p
      (Units.val (α := frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p k.f) i))
  simp only [WittVector.map_teichmuller] at h
  rw [coe_letterTeich, WittVector.smul_teichmuller, PreTilt.smul_def, toRingHom_eq_galoisEquiv]
  simpa using h

/-- The letter `a` steps before `i`: its image under the `a`-th power of `i ↦ i ^ p` is `i`. -/
abbrev Letter.stepBack {k : KummerChart j ε} (i : k.Letter) (a : ℕ) : k.Letter :=
  (k.letterFrob ^ a)⁻¹ i

end TauCeti.PadicComplexInt.KummerChart
