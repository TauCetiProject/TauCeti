/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FilteredSpace.Tower
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cohomology

/-!
# The cohomology of a fibration and of the preimages of the skeleta of the base

Let `f : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex, with no finiteness or
dimension bound, and let `M` be a module over a ring `R`. Write `E_s = f⁻¹(C^(s))` for the preimages
of the skeleta (`TauCeti.preimageSkeleton`), the filtration of `E` that gives the cohomological
Serre spectral sequence. This file compares the cohomology of `E` with that of the stages `E_s`.

* **Restriction to a stage.** Suppose that `C` contains the image of `f`. Then
  `Hⁿ(E, E_s; M) = 0` for `n ≤ s`
  (`TauCeti.TopCat.isZero_singularCohomology_ofSubset_preimageSkeleton`), so the restriction
  `Hⁿ(E; M) ⟶ Hⁿ(E_s; M)` is an isomorphism for `n < s`
  (`TauCeti.TopCat.isIso_singularCohomologyMap_subtypeVal_preimageSkeleton`) and a monomorphism for
  `n = s` (`TauCeti.TopCat.mono_singularCohomologyMap_subtypeVal_preimageSkeleton`). These bounds
  are sharp for the identity of the disk `D^{s+1}`, whose `s`-skeleton can be the sphere `S^s`, and
  of the sphere `S^{s+1}`, whose `s`-skeleton can be a point.
* **The inverse-limit obstruction vanishes.** In each degree `n` the tower
  `Hⁿ(E_0; M) ← Hⁿ(E_1; M) ← ⋯` satisfies the Mittag-Leffler condition
  (`TauCeti.TopCat.isMittagLeffler_filteredSpaceCohomologyTower_preimageSkeleton`), so its `lim¹`
  vanishes (`TauCeti.TopCat.subsingleton_limOne_filteredSpaceCohomologyTower_preimageSkeleton`). By
  the Milnor sequence `Hⁿ(E; M)` is the limit of the `Hⁿ(E_s; M)`
  (`TauCeti.TopCat.filteredSpaceCohomologyToLim_preimageSkeleton_bijective`) in every degree, when
  `C` contains the image of `f`.

Over an arbitrary base `B` the statements apply to the pullback of the fibration to a CW
approximation of `B`, on which the cohomological Serre spectral sequence over an arbitrary base is
defined.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 3.1 and Theorem 5.2.
* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. 12 (1962), 337–341.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {f : E ⟶ B} [T2Space B] (hf : serreFibrations f)
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)
  (C : Set B) {D : Set B} [RelCWComplex C D]

section Restriction

variable (hfC : range f ⊆ C) {s : ℤ} {n : ℕ}

include hf hfC in
/-- **The cohomology of a Serre fibration relative to the preimage of the `s`-skeleton vanishes up
to degree `s`**: if the image of `f : E ⟶ B` lies in the relative CW complex `C`, then
`Hⁿ(E, f⁻¹(C^(s)); M) = 0` for `n ≤ s`. -/
theorem isZero_singularCohomology_ofSubset_preimageSkeleton (hn : n ≤ s) :
    IsZero ((TopPair.ofSubset (preimageSkeleton C f s)).singularCohomology
      (ModuleCat.of R R) k M n) :=
  isZero_singularCohomology_ofSubset_of_isZero_steps (monotone_preimageSkeleton (C := C) f)
    (fun _ hS ↦ exists_subset_preimageSkeleton_of_isCompact f.hom.continuous hfC hS)
    fun j hj ↦ isZero_singularCohomology_preimageSkeleton hf R k M C j n (by lia)

include hf hfC in
/-- **Restriction to the preimage of the `s`-skeleton is injective on cohomology up to degree
`s`**: for a Serre fibration `f : E ⟶ B` with values in the relative CW complex `C`, the
restriction `Hⁿ(E; M) ⟶ Hⁿ(f⁻¹(C^(s)); M)` is a monomorphism for `n ≤ s`. -/
theorem mono_singularCohomologyMap_subtypeVal_preimageSkeleton (hn : n ≤ s) :
    Mono (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (_root_.TopCat.ofHom (ContinuousMap.subtypeVal (preimageSkeleton C f s))) n) :=
  mono_singularCohomologyMap_subtypeVal_of_isZero_steps _ k M
    (monotone_preimageSkeleton (C := C) f)
    (fun _ hS ↦ exists_subset_preimageSkeleton_of_isCompact f.hom.continuous hfC hS)
    fun j hj ↦ isZero_singularCohomology_preimageSkeleton hf R k M C j n (by lia)

include hf hfC in
/-- **The preimage of the `s`-skeleton carries the cohomology of a Serre fibration below degree
`s`**: for a Serre fibration `f : E ⟶ B` with values in the relative CW complex `C`, the
restriction `Hⁿ(E; M) ⟶ Hⁿ(f⁻¹(C^(s)); M)` is an isomorphism for `n < s`. -/
theorem isIso_singularCohomologyMap_subtypeVal_preimageSkeleton (hn : n < s) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (_root_.TopCat.ofHom (ContinuousMap.subtypeVal (preimageSkeleton C f s))) n) :=
  isIso_singularCohomologyMap_subtypeVal_of_isZero_steps _ k M
    (monotone_preimageSkeleton (C := C) f)
    (fun _ hS ↦ exists_subset_preimageSkeleton_of_isCompact f.hom.continuous hfC hS)
    (fun j hj ↦ isZero_singularCohomology_preimageSkeleton hf R k M C j n (by lia))
    fun j hj ↦ isZero_singularCohomology_preimageSkeleton hf R k M C j (n + 1) (by lia)

end Restriction

include hf in
/-- **The cohomology of the preimages of the skeleta is a Mittag-Leffler tower**: for a Serre
fibration `f : E ⟶ B` and a relative CW complex `C ⊆ B`, the tower
`Hⁿ(f⁻¹(C^(0)); M) ← Hⁿ(f⁻¹(C^(1)); M) ← ⋯` satisfies the Mittag-Leffler condition in every
degree `n`. -/
theorem isMittagLeffler_filteredSpaceCohomologyTower_preimageSkeleton (n : ℕ) :
    (filteredSpaceCohomologyTower (ModuleCat.of R R) k M
      (monotone_preimageSkeleton (C := C) f) n).IsMittagLeffler :=
  isMittagLeffler_filteredSpaceCohomologyTower _ k M _ (n + 1) fun j hj ↦
    isZero_singularCohomology_preimageSkeleton hf R k M C j (n + 1) (by lia)

include hf in
/-- **The inverse-limit obstruction of the cohomological Serre spectral sequence vanishes**: for a
Serre fibration `f : E ⟶ B` and a relative CW complex `C ⊆ B`, `lim¹ₛ Hⁿ(f⁻¹(C^(s)); M) = 0` in
every degree `n`. -/
theorem subsingleton_limOne_filteredSpaceCohomologyTower_preimageSkeleton (n : ℕ) :
    Subsingleton (filteredSpaceCohomologyTower (ModuleCat.of R R) k M
      (monotone_preimageSkeleton (C := C) f) n).limOne :=
  ModuleTower.subsingleton_limOne_of_isMittagLeffler _
    (isMittagLeffler_filteredSpaceCohomologyTower_preimageSkeleton hf R k M C n)

include hf in
/-- **The cohomology of a Serre fibration is the limit of the cohomology of the preimages of the
skeleta**: if the image of `f : E ⟶ B` lies in the relative CW complex `C`, with no finiteness or
dimension bound on `C`, the restrictions induce a bijection `Hⁿ(E; M) ≅ limₛ Hⁿ(f⁻¹(C^(s)); M)` in
every degree `n`. -/
theorem filteredSpaceCohomologyToLim_preimageSkeleton_bijective (hfC : range f ⊆ C) (n : ℕ) :
    Function.Bijective (filteredSpaceCohomologyToLim (ModuleCat.of R R) k M
      (monotone_preimageSkeleton (C := C) f) n) :=
  filteredSpaceCohomologyToLim_bijective _ k M _ n
    (fun _ hS ↦ exists_subset_preimageSkeleton_of_isCompact f.hom.continuous hfC hS) fun j hj ↦
      isZero_singularCohomology_preimageSkeleton hf R k M C j n hj

end TopCat

end TauCeti
