/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.TameLevel
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.FieldTheory.Galois.PrimeDegree
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Profinite
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction.PrimeOrder
import TauCeti.RingTheory.Hilbert90.Profinite

/-!
# Local norms of `1`-units at a place fixed by an automorphism

Let `L / K` be a Galois extension of number fields of prime degree with an integer of trace `1`, and
let `τ ≠ 1` in `Gal(L/K)` fix the finite place `u` of `L`, that is, `|τ x|_u = |x|_u` for `x ∈ L`.
Then `τ` acts on the completion `L_u` by `τ_u = adicCompletionCongr u u τ hs`. As `τ` generates
`Gal(L/K)`, `u` is the only place above the place `w` of `K` below it. This file shows that every
`x ∈ K_w` with `|x - 1|_u < 1` is a product `∏ i < [L : K], τ_u ^ i y` with
`|y - 1|_u ≤ |x - 1|_u`, so the units of every depth `|x - 1|_u ≤ r < 1` are reached. That
such products are local norms from `L_u` to `K_w` is
`IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension_norm_eq_prod`.

The extension to `L` of the finite adele `x - 1` at `w` is `x - 1` at `u` and `0` elsewhere; `τ` is
tame at that level (`exists_isTameAtLevel_integralAdeleEquiv`), and the tame Hilbert 90 of
`TauCeti.TameHilbert90` writes `1 + (x - 1)` as an orbit product.

## Main results

* `TauCeti.GlobalNumberFields.exists_valuation_sub_one_le_prod_range_pow_eq`: in prime degree with
  an integer of trace `1`, at a place fixed by `τ ≠ 1`, every `1`-unit `x` of `K_w` is the product
  of the conjugates under the powers of `τ_u` of a unit `y` of `L_u` at least as close to `1`.

## Provenance

Adapted from `New.exists_local_norm_eq` in `src/Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There `E' / E`
is a step of CM fields and the places are the source's `FinPlace`; here `L / K` is any extension of
number fields of prime degree with an integer of trace `1` and a nontrivial automorphism, on
Tau Ceti's model of completions and finite adeles.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GlobalNumberFields

variable {L : Type*} [Field L] [NumberField L] {u : HeightOneSpectrum (𝓞 L)}

variable {K : Type*} [Field K] [NumberField K] [Algebra K L]

/-- The level for `exists_valuation_sub_one_le_prod_range_pow_eq`: if `u` is the only place above
`w = u.under (𝓞 K)` and `|x - 1|_u < 1` for `x ∈ K_w`, then there is an integral adele `m` fixed by
`τ`, with residue `0` at every place, with `1 + m` a unit, and with component `x - 1` at `u`. -/
private theorem exists_integralAdeles_level (τ : L ≃ₐ[K] L)
    (h_unique : ∀ u' : HeightOneSpectrum (𝓞 L), u'.under (𝓞 K) = u.under (𝓞 K) → u' = u)
    (x : (u.under (𝓞 K)).adicCompletion K)
    (hx : Valued.v
      (HeightOneSpectrum.adicCompletionExtension K L (u.under (𝓞 K)) u x - 1) < 1) :
    ∃ m : FiniteAdeleRing.integralAdeles (𝓞 L) L,
      integralAdeleEquiv L L τ.toRingEquiv m = m ∧
      (∀ u', IsLocalRing.residue _ (FiniteAdeleRing.integralProj L u' m) = 0) ∧
      IsUnit (1 + m) ∧ (m : FiniteAdeleRing (𝓞 L) L) u =
        HeightOneSpectrum.adicCompletionExtension K L (u.under (𝓞 K)) u x - 1 := by
  set ι := HeightOneSpectrum.adicCompletionExtension K L (u.under (𝓞 K)) u
  -- The level: the extension of the finite adele of `K` that is `x - 1` at `w`, which is
  -- `ι x - 1` at `u` and `0` elsewhere, as `u` is the only place above `w`.
  set b : FiniteAdeleRing (𝓞 L) L := finiteAdeleExtension (𝓞 K) K (𝓞 L) L
    (FiniteAdeleRing.single K (u.under (𝓞 K)) (x - 1)) with hb
  have hb_u : b u = ι x - 1 := by
    rw [hb, finiteAdeleExtension_apply, FiniteAdeleRing.single_apply_self, map_sub, map_one]
  have hb_ne (u' : HeightOneSpectrum (𝓞 L)) (hu' : u' ≠ u) : b u' = 0 := by
    rw [hb, finiteAdeleExtension_apply,
      FiniteAdeleRing.single_apply_of_ne fun h ↦ hu' (h_unique u' h), map_zero]
  have hb_lt (u' : HeightOneSpectrum (𝓞 L)) : Valued.v (b u') < 1 := by
    rcases eq_or_ne u' u with rfl | hu'
    · rwa [hb_u]
    · rw [hb_ne u' hu', map_zero]
      exact zero_lt_one
  let m : FiniteAdeleRing.integralAdeles (𝓞 L) L :=
    ⟨b, FiniteAdeleRing.mem_integralAdeles.2 fun u' ↦ (hb_lt u').le⟩
  have hm_fix : integralAdeleEquiv L L τ.toRingEquiv m = m :=
    Subtype.ext (by
      rw [coe_integralAdeleEquiv, ← finiteAdeleGaloisAction_apply K]
      exact finiteAdeleGaloisAction_finiteAdeleExtension K L τ _)
  have hm_res (u' : HeightOneSpectrum (𝓞 L)) :
      IsLocalRing.residue _ (FiniteAdeleRing.integralProj L u' m) = 0 :=
    (u'.residue_integralProj_eq_zero_iff m).2 (by
      rw [← pow_one u'.asIdeal, FiniteAdeleRing.mem_completedIdeal_pow_iff, Nat.cast_one]
      exact TauCeti.lt_one_iff_le_exp_neg_one.1 (hb_lt u'))
  have h_unit : IsUnit (1 + m) := by
    rw [← isUnit_map_iff (FiniteAdeleRing.integralAdelesEquivPi L), Pi.isUnit_iff]
    intro u'
    rw [FiniteAdeleRing.integralAdelesEquivPi_apply, ← IsLocalRing.residue_ne_zero_iff_isUnit,
      map_add, map_add, hm_res, map_one, map_one, add_zero]
    exact one_ne_zero
  exact ⟨m, hm_fix, hm_res, h_unit, hb_u⟩

/-- **Local norms onto the `1`-units at a place with one place above.** Let `L/K` be Galois of
prime degree with an integer of trace `1`, and let `τ ≠ 1` in `Gal(L/K)` fix the place `u` of `L`
(so that `u` is the only place above `w = u.under (𝓞 K)`). Then every `x ∈ K_w` with
`v (x - 1) < 1` in `L_u` is the product `∏ i < [L : K], (τ_u ^ i) y` of a unit `y` of `L_u` with
`v (y - 1) ≤ v (x - 1)`, where `τ_u` is the action of `τ` on `L_u`. -/
theorem exists_valuation_sub_one_le_prod_range_pow_eq
    (hp : (Module.finrank K L).Prime) (he : ∃ e : 𝓞 L, Algebra.trace K L (e : L) = 1)
    {τ : L ≃ₐ[K] L} (hτ : τ ≠ 1) (hs : ∀ x, u.valuation L (τ x) = u.valuation L x)
    (x : (u.under (𝓞 K)).adicCompletion K)
    (hx : Valued.v
      (HeightOneSpectrum.adicCompletionExtension K L (u.under (𝓞 K)) u x - 1) < 1) :
    ∃ y : (u.adicCompletion L)ˣ, Valued.v ((y : u.adicCompletion L) - 1) ≤
        Valued.v (HeightOneSpectrum.adicCompletionExtension K L (u.under (𝓞 K)) u x - 1) ∧
      ∏ i ∈ Finset.range (Module.finrank K L),
          (HeightOneSpectrum.adicCompletionCongr u u τ.toRingEquiv hs ^ i)
            (y : u.adicCompletion L) =
        HeightOneSpectrum.adicCompletionExtension K L (u.under (𝓞 K)) u x := by
  have : Fact (Module.finrank K L).Prime := ⟨hp⟩
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos hp.pos
  have : IsGalois K L := TauCeti.isGalois_of_prime_finrank_of_exists_aut_ne_one K L hp ⟨τ, hτ⟩
  obtain ⟨C, -, h_tame⟩ := exists_isTameAtLevel_integralAdeleEquiv hp hτ he
  -- `τ` generates `Gal(L/K)` and fixes `u`, so `u` is the only place above `u.under (𝓞 K)`
  obtain ⟨m, hm_fix, hm_res, h_unit, hm_u⟩ := exists_integralAdeles_level τ
    ((HeightOneSpectrum.smul_eq_self_iff_forall_eq_of_under_eq (A := 𝓞 K)
      (powers_eq_top_of_prime_card (IsGalois.card_aut_eq_finrank K L) hτ)).1
        ((HeightOneSpectrum.eq_smul_iff_forall_valuation_eq τ).2 hs).symm) x hx
  -- Read the tame orbit product at `u`.
  let θ := (HeightOneSpectrum.adicCompletionCongr u u τ.toRingEquiv hs).toRingHom
  have h_semi : Function.Semiconj (FiniteAdeleRing.integralCompletionProj L u)
      (integralAdeleEquiv L L τ.toRingEquiv).toRingHom θ := fun r ↦ by
    rw [FiniteAdeleRing.integralCompletionProj_apply, FiniteAdeleRing.integralCompletionProj_apply,
      RingEquiv.coe_toRingHom, coe_integralAdeleEquiv,
      finiteAdeleEquiv_apply_eq_adicCompletionCongr _ hs, RingEquiv.coe_toRingHom]
  obtain ⟨y, hy_le, hy⟩ :=
    (h_tame m hm_fix fun u' _ _ ↦
      hm_res u').exists_valuation_sub_one_le_prod_range_pow_eq_of_semiconj
      Valued.v (x := h_unit.unit) (by
        rw [IsUnit.unit_spec, map_add, map_one, RingEquiv.coe_toRingHom, hm_fix])
      (by rw [IsUnit.unit_spec, add_sub_cancel_left]) (fun r ↦ by
        rw [FiniteAdeleRing.integralCompletionProj_apply]
        exact (FiniteAdeleRing.mem_integralAdeles.1 r.property) u) h_semi
  refine ⟨y, by rwa [FiniteAdeleRing.integralCompletionProj_apply, hm_u] at hy_le, ?_⟩
  simp only [θ, RingHom.coe_pow, RingEquiv.coe_toRingHom, ← RingAut.coe_pow] at hy
  rw [hy, IsUnit.unit_spec, map_add, map_one, FiniteAdeleRing.integralCompletionProj_apply, hm_u,
    add_sub_cancel]

end TauCeti.GlobalNumberFields
