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
statement for each. For all places together, indexed by `TauCeti.GlobalNumberFields.Place` with the
completions `TauCeti.GlobalNumberFields.Place.Completion`, there is a third.

If `A` is discrete and `p`-primary torsion and `p` does not divide `[L : K]`, restriction is
injective on cohomology, so `Shaⁿ(K, A)` embeds into `Shaⁿ(L, A)`. In particular `Shaⁿ(K, A)`
vanishes as soon as `Shaⁿ(L, A)` does; with `L = K(μ_p)` this removes the roots of unity from a
vanishing statement proved over `L`.

## Main results

* `TauCeti.NumberField.resMap_mem_tateShafarevich_adicCompletion`: the finite places outside `S`.
* `TauCeti.NumberField.resMap_mem_tateShafarevich_completion`: the infinite places outside `S`.
* `TauCeti.NumberField.resMap_mem_tateShafarevich_placeCompletion`: all places.
* `TauCeti.NumberField.tateShafarevich_placeCompletion_eq_bot_of_not_dvd_finrank`: if `p` does not
  divide `[L : K]`, then `Shaⁿ(K, A) = 0` whenever `Shaⁿ(L, A) = 0`, for discrete `p`-primary `A`.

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
  ContinuousCohomology.resMap_mem_tateShafarevich _ (fun w ↦ by
    have : w.val.asIdeal.LiesOver (w.val.under (𝓞 K)).asIdeal :=
      HeightOneSpectrum.under_eq_iff_liesOver.1 rfl
    exact ⟨⟨w.val.under (𝓞 K), w.property⟩,
      algebraMap ((w.val.under (𝓞 K)).adicCompletion K) (w.val.adicCompletion L),
      RingHom.ext fun c ↦
        (IsScalarTower.algebraMap_apply K ((w.val.under (𝓞 K)).adicCompletion K)
          (w.val.adicCompletion L) c).symm.trans
            (IsScalarTower.algebraMap_apply K L (w.val.adicCompletion L) c)⟩) hx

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
  ContinuousCohomology.resMap_mem_tateShafarevich _ (fun w ↦ by
    have := InfinitePlace.liesOver_comap (k := K) w.val
    let := AbsoluteValue.Completion.algebraOfLiesOver (w.val.comap (algebraMap K L)).val w.val.val
    exact ⟨⟨w.val.comap (algebraMap K L), w.property⟩,
      algebraMap (w.val.comap (algebraMap K L)).Completion w.val.Completion,
      RingHom.ext fun c ↦
        (IsScalarTower.algebraMap_apply K (w.val.comap (algebraMap K L)).Completion
          w.val.Completion c).symm.trans
            (IsScalarTower.algebraMap_apply K L w.val.Completion c)⟩) hx

/-- **Restriction to `L` maps `Shaⁿ(K, A)` into `Shaⁿ(L, A)`, at all places**: if a class over `K`
vanishes at every place of `K`, finite and infinite, then its restriction to `L` vanishes at every
place of `L`. -/
theorem resMap_mem_tateShafarevich_placeCompletion
    (hx : x ∈ tateShafarevich (GlobalNumberFields.Place.Completion (K := K)) A n) :
    (resMap (Field.absoluteGaloisGroup.map (algebraMap K L)) (𝟙 (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A)) n).hom x ∈
      tateShafarevich (GlobalNumberFields.Place.Completion (K := L))
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A) n := by
  refine ContinuousCohomology.resMap_mem_tateShafarevich _ (fun w ↦ ?_) hx
  -- a place `w` of `L` lies over a place of `K` of the same kind, whose completion embeds in `L_w`
  rcases w with w | w
  · have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal :=
      HeightOneSpectrum.under_eq_iff_liesOver.1 rfl
    exact ⟨.inl (w.under (𝓞 K)),
      algebraMap ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L),
      RingHom.ext fun c ↦
        (IsScalarTower.algebraMap_apply K ((w.under (𝓞 K)).adicCompletion K)
          (w.adicCompletion L) c).symm.trans
            (IsScalarTower.algebraMap_apply K L (w.adicCompletion L) c)⟩
  · have := InfinitePlace.liesOver_comap (k := K) w
    let := AbsoluteValue.Completion.algebraOfLiesOver (w.comap (algebraMap K L)).val w.val
    exact ⟨.inr (w.comap (algebraMap K L)),
      algebraMap (w.comap (algebraMap K L)).Completion w.Completion,
      RingHom.ext fun c ↦
        (IsScalarTower.algebraMap_apply K (w.comap (algebraMap K L)).Completion
          w.Completion c).symm.trans
            (IsScalarTower.algebraMap_apply K L w.Completion c)⟩

/-- **`Shaⁿ(K, A)` vanishes if `Shaⁿ(L, A)` does, for `[L : K]` prime to `p`.** Let `A` be a
discrete `p`-primary torsion representation of `G_K`, for a prime `p` that does not divide
`[L : K]`. If the kernel of localization at all places of `L` in `Hⁿ(G_L, A)` is trivial, then so
is the kernel of localization at all places of `K` in `Hⁿ(G_K, A)`: restriction to `L` maps the
one into the other, and it is injective. -/
theorem tateShafarevich_placeCompletion_eq_bot_of_not_dvd_finrank {p : ℕ} (hp : p.Prime)
    (hL : ¬ p ∣ Module.finrank K L) [DiscreteTopology A.V] (hA : IsAddPGroup p A.V)
    (h : tateShafarevich (GlobalNumberFields.Place.Completion (K := L))
        (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap K L) :
          Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) A) n = ⊥) :
    tateShafarevich (GlobalNumberFields.Place.Completion (K := K)) A n = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦
    (injective_iff_map_eq_zero _).1
      (resMap_absoluteGaloisGroup_map_injective_of_not_dvd_finrank hp hL hA n) x
      ((AddSubgroup.eq_bot_iff_forall _).1 h _ (resMap_mem_tateShafarevich_placeCompletion hx))

end TauCeti.NumberField
