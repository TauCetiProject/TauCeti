/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# Transport of ideles along a field isomorphism, place by place

A field isomorphism `e : L ≃+* M` of number fields transports ideles of `L` to ideles of `M` by
`Units.map` of `TauCeti.GlobalNumberFields.adeleEquiv`. This file describes the transport place by
place. Let `e` carry the valuation of the finite place `w` of `L` to the valuation of the finite
place `w'` of `M`. Then the coordinate at `w'` of the transport of `x` is the coordinate of `x` at
`w`, transported along the isomorphism `L_w ≃ M_{w'}` that extends `e`. So the transport of an idele
concentrated at `w` is concentrated at `w'`. The same holds at the infinite places.

The Galois action on ideles is the case `L = M`.

## Main results

* `TauCeti.GlobalNumberFields.ideleFiniteCoord_unitsMap_adeleEquiv`: the finite coordinates of the
  transport of an idele.
* `TauCeti.GlobalNumberFields.valued_ideleFiniteCoord_unitsMap_adeleEquiv`: their valuations.
* `TauCeti.GlobalNumberFields.unitsMap_adeleEquiv_ofFiniteIdele`: transport commutes with the
  inclusion of finite ideles into ideles.
* `TauCeti.GlobalNumberFields.unitsMap_adeleEquiv_ofAdicCompletion`: the transport of an idele
  concentrated at one finite place.
* `TauCeti.GlobalNumberFields.ideleInfiniteCoord_unitsMap_adeleEquiv`,
  `TauCeti.GlobalNumberFields.unitsMap_adeleEquiv_ofCompletion`: the analogues at an infinite place.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace TauCeti.GlobalNumberFields

variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M] (e : L ≃+* M)

/-- The transport of the idele with finite part `a` and infinite part `1` is the idele whose finite
part is the transport of `a` and whose infinite part is `1`. -/
theorem unitsMap_adeleEquiv_ofFiniteIdele (a : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    Units.map (adeleEquiv L M e).toMonoidHom (IdeleGroup.ofFiniteIdele (𝓞 L) L a) =
      IdeleGroup.ofFiniteIdele (𝓞 M) M (Units.map (finiteAdeleEquiv L M e).toMonoidHom a) := by
  refine Units.ext (Prod.ext ?_ ?_) <;> simp [IdeleGroup.coe_ofFiniteIdele]

section FinitePlace

variable {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 M)}
  (h : ∀ a, w'.valuation M (e a) = w.valuation L a)

/-- **Finite coordinates of a transported idele.** If `e` carries the valuation of `w` to the
valuation of `w'`, then the coordinate at `w'` of the transport of `x` is the coordinate of `x` at
`w`, transported along the isomorphism `L_w ≃ M_{w'}` that extends `e`. -/
theorem ideleFiniteCoord_unitsMap_adeleEquiv (x : IdeleGroup (𝓞 L) L) :
    w'.ideleFiniteCoord (Units.map (adeleEquiv L M e).toMonoidHom x) =
      Units.map (adicCompletionCongr w w' e h).toMonoidHom (w.ideleFiniteCoord x) := by
  ext : 1
  simp [coe_ideleFiniteCoord, finiteAdeleEquiv_apply_eq_adicCompletionCongr e h]

include h in
/-- If `e` carries the valuation of `w` to the valuation of `w'`, then the coordinate at `w'` of the
transport of `x` has the valuation of the coordinate of `x` at `w`. -/
theorem valued_ideleFiniteCoord_unitsMap_adeleEquiv (x : IdeleGroup (𝓞 L) L) :
    Valued.v (w'.ideleFiniteCoord (Units.map (adeleEquiv L M e).toMonoidHom x) :
        w'.adicCompletion M) = Valued.v (w.ideleFiniteCoord x : w.adicCompletion L) := by
  rw [ideleFiniteCoord_unitsMap_adeleEquiv e h]
  simp

/-- **Transport of an idele concentrated at one finite place.** If `e` carries the valuation of `w`
to the valuation of `w'`, then the transport of the idele with coordinate `u` at `w` and `1`
elsewhere is the idele with the transported coordinate at `w'` and `1` elsewhere. -/
theorem unitsMap_adeleEquiv_ofAdicCompletion (u : (w.adicCompletion L)ˣ) :
    Units.map (adeleEquiv L M e).toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 L) L w u) =
      IdeleGroup.ofAdicCompletion (𝓞 M) M w'
        (Units.map (adicCompletionCongr w w' e h).toMonoidHom u) := by
  rw [w.ofAdicCompletion_eq_ofFiniteIdele, w'.ofAdicCompletion_eq_ofFiniteIdele,
    unitsMap_adeleEquiv_ofFiniteIdele, unitsMap_finiteAdeleEquiv_unitsOfAdicCompletion e h]

end FinitePlace

section InfinitePlace

variable {w : InfinitePlace L} {w' : InfinitePlace M} (h : ∀ a, w' (e a) = w a)

/-- **Infinite coordinates of a transported idele.** If `e` carries the absolute value of `w` to
that of `w'`, then the coordinate at `w'` of the transport of `x` is the coordinate of `x` at `w`,
transported along the isomorphism `L_w ≃ M_{w'}` that extends `e`. -/
theorem ideleInfiniteCoord_unitsMap_adeleEquiv (x : IdeleGroup (𝓞 L) L) :
    w'.ideleInfiniteCoord (Units.map (adeleEquiv L M e).toMonoidHom x) =
      Units.map (AbsoluteValue.Completion.congr e h).toMonoidHom (w.ideleInfiniteCoord x) := by
  ext : 1
  simp [InfinitePlace.coe_ideleInfiniteCoord, infiniteAdeleEquiv_apply_eq_congr e h]

/-- **Transport of an idele concentrated at one infinite place.** If `e` carries the absolute value
of `w` to that of `w'`, then the transport of the idele with coordinate `u` at `w` and `1` elsewhere
is the idele with the transported coordinate at `w'` and `1` elsewhere. -/
theorem unitsMap_adeleEquiv_ofCompletion (u : w.Completionˣ) :
    Units.map (adeleEquiv L M e).toMonoidHom (IdeleGroup.ofCompletion (𝓞 L) L w u) =
      IdeleGroup.ofCompletion (𝓞 M) M w'
        (Units.map (AbsoluteValue.Completion.congr e h).toMonoidHom u) := by
  refine IdeleGroup.ext (fun v' ↦ ?_) fun v' ↦ Units.ext ?_
  · have hv (a : L) : v' (e a) = v'.comap (e : L →+* M) a := by simp
    rw [ideleInfiniteCoord_unitsMap_adeleEquiv e hv]
    by_cases hv' : v' = w'
    · subst hv'
      obtain rfl : w = v'.comap (e : L →+* M) := InfinitePlace.ext _ _ fun a ↦ by rw [← h, hv]
      simp
    · have hne : v'.comap (e : L →+* M) ≠ w := fun hw ↦ hv' <| InfinitePlace.ext _ _ fun b ↦ by
        rw [← e.apply_symm_apply b, hv, hw, h]
      rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne _ hne,
        InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne _ hv', map_one]
  · simp [HeightOneSpectrum.coe_ideleFiniteCoord]

end InfinitePlace

end TauCeti.GlobalNumberFields
