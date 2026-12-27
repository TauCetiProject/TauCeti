/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Theorem
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ContinuousCohomology
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The third cohomology of a class formation vanishes

For a class formation with module `A` on a profinite group `G`, Tate's theorem
`TauCeti.ClassFieldTheory.ClassFormation.tateIso` at degree `1` identifies the third cohomology of
every finite normal layer `V ◁ U` with the first cohomology of its Galois group in trivial integral
coefficients,

```text
H³(U ⧸ V, A^V) ≅ H-hat^3(U ⧸ V, A^V) ≅ H-hat^1(U ⧸ V, ℤ) = Hom(U ⧸ V, ℤ) = 0,
```

which vanishes because the Galois group is finite (`ClassFormation.subsingleton_H3`). Continuous
cohomology being the colimit of the cohomology of the finite quotients `G ⧸ V`, each of which is
the cohomology of the layer `V ◁ G`, the continuous third cohomology `H³(G, A)` vanishes as well
(`ClassFormation.subsingleton_continuousCohomology_three`). For the local class formation this is
the vanishing of `H³(G_K, (Kˢ)ˣ)`, the input to the cohomological dimension of the absolute Galois
group of a local field.

## Main results

* `TauCeti.ClassFieldTheory.ClassFormation.subsingleton_H3`: `H³` of every layer of a class
  formation vanishes.
* `TauCeti.ClassFieldTheory.ClassFormation.subsingleton_continuousCohomology_three`: the continuous
  `H³(G, A)` of the module of a class formation vanishes.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §4.
* J.-P. Serre, *Local Fields*, Chapter XI, §3, and *Galois Cohomology*, Ch. II, §5.3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.1.8).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G}

namespace ClassFormation

/-- **The third cohomology of every layer of a class formation vanishes.** Tate's isomorphism at
degree `1` identifies `H-hat^3(U ⧸ V, A^V)`, which is `H³(U ⧸ V, A^V)`, with
`H-hat^1(U ⧸ V, ℤ) = Hom(U ⧸ V, ℤ)`, which is zero because `U ⧸ V` is finite. -/
theorem subsingleton_H3 (cf : ClassFormation F) (L : NormalLayer G) : Subsingleton (L.H F 3) := by
  have : Subsingleton (L.TrivialTateH 1) :=
    ModuleCat.subsingleton_of_isZero <|
      (TauCeti.groupCohomology.isZero_H1_of_isTrivial (Rep.trivial ℤ L.Gal ℤ)).of_iso
        ((TateCohomology.isoGroupCohomology 1).app (Rep.trivial ℤ L.Gal ℤ))
  have : Subsingleton (L.TateH F (1 + 2)) := (cf.tateIso L 1).symm.injective.subsingleton
  have : Subsingleton (L.TateH F (3 : ℕ)) := this
  exact (L.tateHIsoH F 3).toLinearEquiv.symm.injective.subsingleton

/-- **The continuous third cohomology of a class formation vanishes**: `H³(G, A) = 0` for the
module `A` of a class formation on `G`. Every class is inflated from a finite quotient `G ⧸ V`,
whose third cohomology is that of the layer `V ◁ G`, zero by `subsingleton_H3`. -/
theorem subsingleton_continuousCohomology_three (cf : ClassFormation F) :
    Subsingleton (continuousCohomology 3 F.module) :=
  F.subsingleton_continuousCohomology_of_forall_ofOpenNormal 3 fun V =>
    cf.subsingleton_H3 (NormalLayer.ofOpenNormal V)

end ClassFormation

end TauCeti.ClassFieldTheory
