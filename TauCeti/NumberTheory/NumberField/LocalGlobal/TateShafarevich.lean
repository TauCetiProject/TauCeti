/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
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
statement for each. For all places together, use both.

## Main results

* `TauCeti.NumberField.resMap_mem_tateShafarevich_adicCompletion`: the finite places outside `S`.
* `TauCeti.NumberField.resMap_mem_tateShafarevich_completion`: the infinite places outside `S`.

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

end TauCeti.NumberField
