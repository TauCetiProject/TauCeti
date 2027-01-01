/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.NumberTheory.NumberField.Global.Places.LocalDegree
import TauCeti.FieldTheory.GaloisCohomology.CoprimeDegree
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.RepresentationTheory.Homological.ContCohomology.Sha
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Tate–Shafarevich kernels in an extension of number fields

Let `L/K` be an extension of number fields and `A` a topological representation of the absolute
Galois group `G_K`. For a set `S` of places of `K`, let `Shaⁿ_S(K, A)` be the kernel of the
localization maps `Hⁿ(G_K, A) → Hⁿ(G_{K_v}, A)` at the places `v ∉ S`. Restriction to `G_L` maps
`Shaⁿ_S(K, A)` into `Shaⁿ_{S_L}(L, A)`, where `S_L` is the set of places of `L` above `S`: for a
place `w` of `L` above `v`, the field `K_v` embeds into `L_w`.

The finite and the infinite places are separate families of completions in Mathlib, so there is one
statement for each. For a set `S` of places of both kinds, indexed by
`TauCeti.GlobalNumberFields.Place` with the completions
`TauCeti.GlobalNumberFields.Place.Completion`, there is a third. It is also stated for
representations over any ring of scalars, where Mathlib's Tate–Shafarevich kernel, which is defined
over `ℤ`, is replaced by the condition that a class vanishes at every place outside `S`.

If `A` is discrete and `p`-primary torsion and `p` does not divide `[L : K]`, restriction is
injective on cohomology, so `Shaⁿ_S(K, A)` embeds into `Shaⁿ_{S_L}(L, A)`. In particular
`Shaⁿ_S(K, A)` vanishes as soon as `Shaⁿ_{S_L}(L, A)` does; with `L = K(μ_p)` this removes the roots
of unity from a vanishing statement proved over `L`.

## Main results

* `TauCeti.NumberField.resMap_mem_tateShafarevich_adicCompletion`: the finite places outside `S`.
* `TauCeti.NumberField.resMap_mem_tateShafarevich_completion`: the infinite places outside `S`.
* `TauCeti.NumberField.resMap_mem_tateShafarevich_placeCompletion`: all places outside `S`, and
  `TauCeti.NumberField.resMap_resMap_placeCompletion_eq_zero`: the same over any ring of scalars.
* `TauCeti.NumberField.tateShafarevich_placeCompletion_eq_bot_of_not_dvd_finrank`: if `p` does not
  divide `[L : K]`, then `Shaⁿ_S(K, A) = 0` whenever `Shaⁿ_{S_L}(L, A) = 0`, for discrete
  `p`-primary `A`. Over any ring of scalars this is
  `TauCeti.NumberField.eq_zero_of_resMap_placeCompletion_eq_zero_of_not_dvd_finrank`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VIII, §6.
-/

public section

open CategoryTheory IsDedekindDomain NumberField
open _root_.ContinuousCohomology (resMap tateShafarevich)
open scoped AdicCompletionExtension

namespace TauCeti.NumberField

universe u w

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {A : TopRep.{max u w} ℤ (Field.absoluteGaloisGroup K)} {n : ℕ} {x : continuousCohomology n A}

/-- For a finite place `w` of `L`, the map `K → L → L_w` factors through the completion of `K` at
the place below `w`. -/
private theorem exists_ringHom_adicCompletion (w : HeightOneSpectrum (𝓞 L)) :
    ∃ j : (w.under (𝓞 K)).adicCompletion K →+* w.adicCompletion L,
      j.comp (algebraMap K ((w.under (𝓞 K)).adicCompletion K)) =
        (algebraMap L (w.adicCompletion L)).comp (algebraMap K L) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.1 rfl
  exact ⟨algebraMap _ _, (IsScalarTower.algebraMap_eq K _ _).symm.trans
    (IsScalarTower.algebraMap_eq K L _)⟩

omit [NumberField K] [NumberField L] in
/-- For an infinite place `w` of `L`, the map `K → L → L_w` factors through the completion of `K` at
the place below `w`. -/
private theorem exists_ringHom_completion (w : InfinitePlace L) :
    ∃ j : (w.comap (algebraMap K L)).Completion →+* w.Completion,
      j.comp (algebraMap K (w.comap (algebraMap K L)).Completion) =
        (algebraMap L w.Completion).comp (algebraMap K L) := by
  have := InfinitePlace.liesOver_comap (k := K) w
  let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
  exact ⟨algebraMap _ _, (IsScalarTower.algebraMap_eq K _ _).symm.trans
    (IsScalarTower.algebraMap_eq K L _)⟩

/-- **Restriction to `L` maps `Shaⁿ_S(K, A)` into `Shaⁿ_{S_L}(L, A)`, at the finite places**: if a
class over `K` vanishes at every finite place outside `S`, then its restriction to `L` vanishes at
every finite place of `L` that does not lie above `S`. -/
theorem resMap_mem_tateShafarevich_adicCompletion (S : Set (HeightOneSpectrum (𝓞 K)))
    (hx : x ∈ tateShafarevich
      (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦ v.val.adicCompletion K) A n) :
    (resMap (Field.absoluteGaloisGroup.map (algebraMap K L)) (𝟙 (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A)) n).hom x ∈
      tateShafarevich (fun w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) ∉ S} ↦
          w.val.adicCompletion L)
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A) n :=
  ContinuousCohomology.resMap_mem_tateShafarevich _
    (fun w ↦ ⟨⟨w.val.under (𝓞 K), w.property⟩, exists_ringHom_adicCompletion w.val⟩) hx

omit [NumberField K] [NumberField L] in
/-- **Restriction to `L` maps `Shaⁿ_S(K, A)` into `Shaⁿ_{S_L}(L, A)`, at the infinite places**: if a
class over `K` vanishes at every infinite place outside `S`, then its restriction to `L` vanishes at
every infinite place of `L` that does not lie above `S`. -/
theorem resMap_mem_tateShafarevich_completion (S : Set (InfinitePlace K))
    (hx : x ∈ tateShafarevich (fun v : {v : InfinitePlace K // v ∉ S} ↦ v.val.Completion) A n) :
    (resMap (Field.absoluteGaloisGroup.map (algebraMap K L)) (𝟙 (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A)) n).hom x ∈
      tateShafarevich (fun w : {w : InfinitePlace L // w.comap (algebraMap K L) ∉ S} ↦
          w.val.Completion)
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A) n :=
  ContinuousCohomology.resMap_mem_tateShafarevich _
    (fun w ↦ ⟨⟨w.val.comap (algebraMap K L), w.property⟩, exists_ringHom_completion w.val⟩) hx

section PlaceCompletion

open TauCeti.GlobalNumberFields (Place)
open TauCeti.GlobalNumberFields.Place (under under_inl under_inr)

variable (S : Set (Place K))

/-- For a place `w` of `L`, the map `K → L → L_w` factors through the completion of `K` at the
place below `w`. -/
private theorem exists_ringHom_placeCompletion (w : Place L) :
    ∃ j : (under K w).Completion →+* w.Completion,
      j.comp (algebraMap K (under K w).Completion) =
        (algebraMap L w.Completion).comp (algebraMap K L) := by
  rcases w with w | w
  · rw [under_inl]
    exact exists_ringHom_adicCompletion w
  · rw [under_inr]
    exact exists_ringHom_completion w

/-- **Restriction to `L` preserves vanishing at the places outside `S`**, over any ring of scalars:
if a class of `Hⁿ(G_K, B)` vanishes at every place of `K` outside `S`, finite and infinite, then its
restriction to `L` vanishes at every place of `L` that does not lie above `S`. For representations
over `ℤ` this is `resMap_mem_tateShafarevich_placeCompletion`. -/
theorem resMap_resMap_placeCompletion_eq_zero {R : Type*} [Ring R] [TopologicalSpace R]
    {B : TopRep.{max u w} R (Field.absoluteGaloisGroup K)} {x : continuousCohomology n B}
    (hx : ∀ v : Place K, v ∉ S →
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) n).hom x = 0)
    (w : Place L) (hw : under K w ∉ S) :
    (resMap (Field.absoluteGaloisGroup.map (algebraMap L w.Completion)) (𝟙 _) n).hom
      ((resMap (Field.absoluteGaloisGroup.map (algebraMap K L)) (𝟙 (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) B)) n).hom x) = 0 :=
  ContinuousCohomology.resMap_resMap_absoluteGaloisGroup_map_eq_zero
    (E := fun v : {v : Place K // v ∉ S} ↦ v.val.Completion)
    (fun w : {w : Place L // under K w ∉ S} ↦ w.val.Completion)
    (fun w ↦ ⟨⟨under K w.val, w.property⟩, exists_ringHom_placeCompletion w.val⟩)
    (fun v ↦ hx v.val v.property) ⟨w, hw⟩

/-- **Restriction to `L` maps `Shaⁿ_S(K, A)` into `Shaⁿ_{S_L}(L, A)`, for a set `S` of places**: if
a class over `K` vanishes at every place outside `S`, finite and infinite, then its restriction to
`L` vanishes at every place of `L` that does not lie above `S`. -/
theorem resMap_mem_tateShafarevich_placeCompletion
    (hx : x ∈ tateShafarevich (fun v : {v : Place K // v ∉ S} ↦ v.val.Completion) A n) :
    (resMap (Field.absoluteGaloisGroup.map (algebraMap K L)) (𝟙 (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A)) n).hom x ∈
      tateShafarevich (fun w : {w : Place L // under K w ∉ S} ↦ w.val.Completion)
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A) n :=
  (_root_.ContinuousCohomology.mem_tateShafarevich _ _ _ _).2 fun w ↦
    resMap_resMap_placeCompletion_eq_zero S
      (fun v hv ↦ (_root_.ContinuousCohomology.mem_tateShafarevich _ _ _ _).1 hx ⟨v, hv⟩)
      w.val w.property

/-- **A vanishing statement at the places outside `S` descends from `L` to `K`, for `[L : K]` prime
to `p`**, over any ring of scalars. Let `B` be a discrete `p`-primary torsion representation of
`G_K`, for a prime `p` that does not divide `[L : K]`. If a class of `Hⁿ(G_L, B)` that vanishes at
every place of `L` not above `S` is zero, then a class of `Hⁿ(G_K, B)` that vanishes at every place
of `K` outside `S` is zero: its restriction to `L` is zero, and restriction is injective. -/
theorem eq_zero_of_resMap_placeCompletion_eq_zero_of_not_dvd_finrank {p : ℕ} (hp : p.Prime)
    (hL : ¬ p ∣ Module.finrank K L) {R : Type*} [Ring R] [TopologicalSpace R]
    {B : TopRep.{max u w} R (Field.absoluteGaloisGroup K)} [DiscreteTopology B.V]
    (hB : IsAddPGroup p B.V)
    (h : ∀ y : continuousCohomology n (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) B),
      (∀ w : Place L, under K w ∉ S →
        (resMap (Field.absoluteGaloisGroup.map (algebraMap L w.Completion)) (𝟙 _) n).hom y = 0) →
      y = 0)
    {x : continuousCohomology n B}
    (hx : ∀ v : Place K, v ∉ S →
      (resMap (Field.absoluteGaloisGroup.map (algebraMap K v.Completion)) (𝟙 _) n).hom x = 0) :
    x = 0 :=
  (injective_iff_map_eq_zero _).1
    (resMap_absoluteGaloisGroup_map_injective_of_not_dvd_finrank hp hL hB n) x
    (h _ (resMap_resMap_placeCompletion_eq_zero S hx))

/-- **`Shaⁿ_S(K, A)` vanishes if `Shaⁿ_{S_L}(L, A)` does, for `[L : K]` prime to `p`.** Let `A` be a
discrete `p`-primary torsion representation of `G_K`, for a prime `p` that does not divide
`[L : K]`. If the kernel of localization at the places of `L` not above `S` in `Hⁿ(G_L, A)` is
trivial, then so is the kernel of localization at the places of `K` outside `S` in `Hⁿ(G_K, A)`. -/
theorem tateShafarevich_placeCompletion_eq_bot_of_not_dvd_finrank {p : ℕ} (hp : p.Prime)
    (hL : ¬ p ∣ Module.finrank K L) [DiscreteTopology A.V] (hA : IsAddPGroup p A.V)
    (h : tateShafarevich (fun w : {w : Place L // under K w ∉ S} ↦ w.val.Completion)
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A) n = ⊥) :
    tateShafarevich (fun v : {v : Place K // v ∉ S} ↦ v.val.Completion) A n = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun _ hx ↦
    eq_zero_of_resMap_placeCompletion_eq_zero_of_not_dvd_finrank S hp hL hA
      (fun y hy ↦ (AddSubgroup.eq_bot_iff_forall _).1 h y <|
        (_root_.ContinuousCohomology.mem_tateShafarevich _ _ _ _).2 fun w ↦ hy w.val w.property)
      (fun v hv ↦ (_root_.ContinuousCohomology.mem_tateShafarevich _ _ _ _).1 hx ⟨v, hv⟩)

end PlaceCompletion

end TauCeti.NumberField
