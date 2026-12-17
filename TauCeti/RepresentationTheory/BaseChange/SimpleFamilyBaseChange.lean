/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.AbsoluteSimplicity
public import TauCeti.RepresentationTheory.BaseChange.Endomorphism
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.BaseChange
public import TauCeti.RepresentationTheory.Rep.CoefficientChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Scalar extension of exhaustive simple families

Let `k` be a field, `G` a finite monoid, and `S` an exhaustive family
of pairwise nonisomorphic simple `k[G]`-modules, each with a one-dimensional
endomorphism ring over `k` (the Schurian condition). For every field extension
`L` of `k`, scalar extension carries `S` to an exhaustive family of pairwise
nonisomorphic simple `L[G]`-modules: each base-changed module is simple by
absolute simplicity of Schurian simple modules
(`Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`),
it stays Schurian
(`Representation.finrank_end_asModule_baseChange`, composed with the member's
Schurian hypothesis), two distinct
members stay nonisomorphic because intertwiner dimensions are unchanged by
scalar extension (`Representation.finrank_intertwiningMap_baseChange`), and
every simple `L[G]`-module occurs, since a nonzero vector of such a module
spans a finitely generated `k[G]`-submodule of its restriction of scalars
whose scalar extension maps onto it. The Jordan--Hölder coordinates are
preserved: for every class `x` of `G₀(k[G])`, the multiplicity of the
base-changed simple `L ⊗[k] S i` in the scalar extension of `x` equals the
multiplicity of `S i` in `x`. In particular this holds for
`L = AlgebraicClosure k`, giving the bijection on isomorphism classes of
simple modules induced by scalar extension to an algebraic closure.

## Main definitions

* `TauCeti.baseChangeSimpleFamily`: the family of scalar extensions of a
  family of simple modules.

## Main results

* `TauCeti.isSimpleModule_baseChangeSimpleFamily`: the members of the
  base-changed family are simple.
* `TauCeti.finrank_end_baseChangeSimpleFamily_eq_one`: the members of the
  base-changed family are Schurian.
* `TauCeti.pairwise_isEmpty_linearEquiv_baseChangeSimpleFamily`: the members
  of the base-changed family are pairwise nonisomorphic.
* `TauCeti.jordanHolderCoordinate_baseChangeSimpleFamily`: scalar extension
  preserves Jordan--Hölder coordinates.
* `TauCeti.isExhaustiveSimpleFamily_baseChangeSimpleFamily`: the
  base-changed family is exhaustive.
* `TauCeti.simpleClassBasisBaseChangeSimpleFamily`: the base-changed family
  is a basis of the Grothendieck group over the extension field.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge
  University Press (2016), Chapter 9: splitting fields and scalar extension
  of simple modules.
-/

public section

open CategoryTheory CategoryTheory.ObjectProperty

open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

/-- The restriction of scalars to `k` of a finitely generated `k[G]`-module is
finitely generated over `k`, since `k[G]` is a finite-dimensional `k`-algebra.
This file-local instance feeds `Representation.finite_asModule` for the
`ofModule` and base-change carriers used throughout the file, and stands in for
the eight otherwise-repeated inline `Module.Finite.trans` terms. -/
local instance moduleFiniteRestrictScalars {k G : Type u} [Field k] [Monoid G] [Finite G]
    (M : Type u) [AddCommGroup M] [Module k[G] M] [Module.Finite k[G] M] :
    Module.Finite k (RestrictScalars k k[G] M) :=
  @Module.Finite.trans k k[G] M _ _ _ _
    (Module.restrictScalars k k[G] M) _
    (IsScalarTower.restrictScalars k k[G] M) _ _

/-- The group algebra of a finite monoid over a field is Artinian, being a
finite-dimensional algebra over a field. One file-local instance serves both
`k[G]` and the extension `L[G]`, since each is a group algebra over a field. -/
local instance isArtinianRing_groupAlgebra {k G : Type u} [Field k] [Monoid G] [Finite G] :
    IsArtinianRing k[G] :=
  IsArtinianRing.of_finite k k[G]

section OfModule

variable {k G : Type u} [Field k] [Monoid G] [Finite G]

/-- The finitely generated group-algebra module of the representation built
from a module `M`. -/
private noncomputable def fgModuleCatOfModule (M : Type u) [AddCommGroup M] [Module k[G] M]
    [Module.Finite k[G] M] : FGModuleCat.{u} k[G] :=
  letI : AddCommGroup (Representation.ofModule (k := k) (G := G) M).asModule :=
    inferInstanceAs (AddCommGroup (RestrictScalars k k[G] M))
  FGModuleCat.of k[G] (Representation.ofModule (k := k) (G := G) M).asModule

end OfModule

section FamilyBaseChange

variable {k L G : Type u} [Field k] [Field L] [Algebra k L]
  [Monoid G] [Finite G]
variable {I : Type u} (S : I → FGModuleCat.{u} k[G])
variable [∀ i, IsSimpleModule k[G] (S i : Type u)]

/-- The representation of `G` over `k` whose group-algebra module is the
`i`-th member of the family `S`. It is reducible so that instance synthesis
sees through it to the underlying `Representation.ofModule`. -/
@[expose, reducible]
noncomputable def repOfSimple (i : I) :
    Representation k G (RestrictScalars k k[G] (S i : Type u)) :=
  Representation.ofModule (S i : Type u)

omit [Finite G] in
/-- Simplicity of `(repOfSimple S i).asModule`, with the `asModule` instances
pinned explicitly (they do not synthesise by default on the `ofModule`
carrier). It is derived from simplicity of `S i` through
`Representation.isSimpleModule_iff_irreducible_ofModule` and
`Representation.irreducible_iff_isSimpleModule_asModule`. -/
private theorem isSimpleModule_asModule_repOfSimple (i : I) :
    @IsSimpleModule k[G] _ (repOfSimple S i).asModule
      (@Representation.instAddCommGroupAsModule k G
        (RestrictScalars k k[G] (S i : Type u)) _ _
        (instAddCommGroupRestrictScalars k k[G] (S i : Type u))
        (RestrictScalars.module k k[G] (S i : Type u)) (repOfSimple S i))
      (@Representation.instModuleMonoidAlgebraAsModule k G
        (RestrictScalars k k[G] (S i : Type u)) _ _
        (instAddCommGroupRestrictScalars k k[G] (S i : Type u)).toAddCommMonoid
        (RestrictScalars.module k k[G] (S i : Type u)) (repOfSimple S i)) :=
  (@Representation.irreducible_iff_isSimpleModule_asModule G k
    (RestrictScalars k k[G] (S i : Type u)) _ _
    (instAddCommGroupRestrictScalars k k[G] (S i : Type u))
    (RestrictScalars.module k k[G] (S i : Type u)) (repOfSimple S i)).mp
    ((Representation.isSimpleModule_iff_irreducible_ofModule (k := k) (G := G)
      (S i : Type u)).mp inferInstance)

/-- The finitely generated module over `L[G]` of the base-changed
representation built from a `k[G]`-module `M`. -/
@[expose]
noncomputable def fgModuleCatOfBaseChangeModule (M : Type u) [AddCommGroup M]
    [Module k[G] M] [Module.Finite k[G] M] : FGModuleCat.{u} L[G] :=
  FGModuleCat.of L[G]
    (Representation.baseChange L (Representation.ofModule (k := k) (G := G) M)).asModule

omit [∀ i, IsSimpleModule k[G] (S i : Type u)] in
/-- The carrier of `fgModuleCatOfBaseChangeModule M` is the module of the
base-changed representation of `M`. -/
@[simp]
theorem coe_fgModuleCatOfBaseChangeModule (M : Type u) [AddCommGroup M]
    [Module k[G] M] [Module.Finite k[G] M] :
    (fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) M : Type u)
      = (Representation.baseChange L (Representation.ofModule (k := k) (G := G) M)).asModule :=
  rfl

/-- The family of scalar extensions of the simple family `S`: its `i`-th
member is the module of the base-changed representation of `S i`. -/
@[expose]
noncomputable def baseChangeSimpleFamily (i : I) : FGModuleCat.{u} L[G] :=
  fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) (S i : Type u)

omit [∀ i, IsSimpleModule k[G] (S i : Type u)] in
/-- The carrier of the `i`-th base-changed family member is the module of the
base-changed representation of `S i`. -/
@[simp]
theorem coe_baseChangeSimpleFamily (i : I) :
    (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u)
      = (Representation.baseChange L (repOfSimple S i)).asModule :=
  rfl

/-- The class formula `TauCeti.groupAlgebraBaseChangeK0_of_asModule`, stated
for the finitely generated module built from a general module `M`. -/
private theorem groupAlgebraBaseChangeK0_of_fgModuleCatOfModule (M : Type u)
    [AddCommGroup M] [Module k[G] M] [Module.Finite k[G] M] :
    groupAlgebraBaseChangeK0 (k := k) L (G := G) (ExactK0.of (fgModuleCatOfModule M))
      = ExactK0.of (fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) M) :=
  @TauCeti.groupAlgebraBaseChangeK0_of_asModule k L _ _ _ G _ _
    (RestrictScalars k k[G] M)
    (inferInstanceAs (AddCommGroup (RestrictScalars k k[G] M)))
    (RestrictScalars.module k k[G] M) (moduleFiniteRestrictScalars M)
    (Representation.ofModule (k := k) (G := G) M)

/-- **The class formula for the base-changed module built from a general
`k[G]`-module.** Scalar extension carries the Grothendieck class of a finitely
generated `k[G]`-module `N₀` to the class of its base-changed module; the
`Rep.counitIso` comparison between `N₀` and the module read off its
representation is folded in. This is the general-`N₀` form specialised at the
family members to `groupAlgebraBaseChangeK0_exactK0OfFamily`. -/
theorem groupAlgebraBaseChangeK0_of_fgModuleCatOfBaseChangeModule (N₀ : FGModuleCat.{u} k[G]) :
    groupAlgebraBaseChangeK0 (k := k) L (G := G) (ExactK0.of N₀)
      = ExactK0.of (fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) (N₀ : Type u)) := by
  have h1 : (ExactK0.of N₀ : ExactK0 (finiteModulesExactStructure k[G]))
      = ExactK0.of (fgModuleCatOfModule (N₀ : Type u)) := by
    have : Module.Finite k[G] ↑((Rep.ofModuleMonoidAlgebra ⋙ Rep.toModuleMonoidAlgebra).obj
        (ModuleCat.of k[G] (N₀ : Type u))) :=
      Module.Finite.equiv
        (Rep.counitIso (ModuleCat.of k[G] (N₀ : Type u))).toLinearEquiv.symm
    exact ExactK0.of_congr
      ((Rep.counitIso (ModuleCat.of k[G] (N₀ : Type u))).toLinearEquiv).toFGModuleCatIso.symm
  rw [h1]
  exact groupAlgebraBaseChangeK0_of_fgModuleCatOfModule (N₀ : Type u)

omit [∀ (i : I), IsSimpleModule k[G] (S i : Type u)] in
/-- Scalar extension sends the class of the `i`-th member of `S` to the class
of the `i`-th member of the base-changed family. -/
@[simp]
theorem groupAlgebraBaseChangeK0_exactK0OfFamily (i : I) :
    groupAlgebraBaseChangeK0 (k := k) L (G := G) (exactK0OfFamily S i)
      = exactK0OfFamily (baseChangeSimpleFamily S) i := by
  rw [exactK0OfFamily_apply, exactK0OfFamily_apply]
  exact groupAlgebraBaseChangeK0_of_fgModuleCatOfBaseChangeModule (k := k) (L := L) (S i)

/-- **The members of the base-changed family are simple.** Each `S i` is a
Schurian simple module over `k`, so its scalar extension is
simple by absolute simplicity
(`Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`).
The Schurian hypothesis `hEnd` is stated for the endomorphism ring of the
module of the representation of `S i`. -/
theorem isSimpleModule_baseChangeSimpleFamily
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1) (i : I) :
    IsSimpleModule L[G] (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u) :=
  @Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one
    k L G (RestrictScalars k k[G] (S i : Type u)) _ _ _ _ _
    (RestrictScalars.module k k[G] (S i : Type u))
    (moduleFiniteRestrictScalars (S i : Type u)) (repOfSimple S i)
    (isSimpleModule_asModule_repOfSimple S i) (hEnd i)

omit [∀ (i : I), IsSimpleModule k[G] (S i : Type u)] in
/-- **The members of the base-changed family are Schurian**: the endomorphism
ring of the `i`-th base-changed member is one-dimensional over `L`, since the
Schurian condition passes to scalar extensions
(`Representation.finrank_end_asModule_baseChange`, composed with the member's
Schurian hypothesis). The carrier is the module of the base-changed
representation, which is the `i`-th family member by
`coe_baseChangeSimpleFamily`. -/
theorem finrank_end_baseChangeSimpleFamily_eq_one
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1) (i : I) :
    Module.finrank L
      (Module.End L[G] (Representation.baseChange L (repOfSimple S i)).asModule) = 1 :=
  (@Representation.finrank_end_asModule_baseChange
    k L G (RestrictScalars k k[G] (S i : Type u)) _ _ _ _ _ _
    (RestrictScalars.module k k[G] (S i : Type u))
    (moduleFiniteRestrictScalars (S i : Type u)) (repOfSimple S i)).trans (hEnd i)

end FamilyBaseChange

section Nonisomorphic

variable {k L G : Type u} [Field k] [Field L] [Algebra k L]
  [Monoid G] [Finite G]
variable {I : Type u} (S : I → FGModuleCat.{u} k[G])
variable [∀ i, IsSimpleModule k[G] (S i : Type u)]

omit [Finite G] in
/-- A nonzero intertwiner between two members of the family is an
isomorphism of the underlying modules: Schur's lemma
(`LinearMap.bijective_of_ne_zero`) applied through the simplicity of the
`asModule` carriers (`isSimpleModule_asModule_repOfSimple`). The additive-group
and module structures on the `asModule` carriers do not synthesise by default
on the `ofModule` carrier, so they are pinned explicitly. -/
private noncomputable def linearEquiv_asModule_of_intertwiningMap_ne_zero {i j : I}
    (f : Representation.IntertwiningMap (repOfSimple S i) (repOfSimple S j))
    (hf : f ≠ 0) :
    (repOfSimple S i).asModule ≃ₗ[k[G]] (repOfSimple S j).asModule :=
  LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule (repOfSimple S i)
      (repOfSimple S j) f)
    (@LinearMap.bijective_of_ne_zero k[G] _
      (repOfSimple S i).asModule
      (@Representation.instAddCommGroupAsModule k G
        (RestrictScalars k k[G] (S i : Type u)) _ _
        (instAddCommGroupRestrictScalars k k[G] (S i : Type u))
        (RestrictScalars.module k k[G] (S i : Type u)) (repOfSimple S i))
      (@Representation.instModuleMonoidAlgebraAsModule k G
        (RestrictScalars k k[G] (S i : Type u)) _ _
        (instAddCommGroupRestrictScalars k k[G] (S i : Type u)).toAddCommMonoid
        (RestrictScalars.module k k[G] (S i : Type u)) (repOfSimple S i))
      (repOfSimple S j).asModule
      (@Representation.instAddCommGroupAsModule k G
        (RestrictScalars k k[G] (S j : Type u)) _ _
        (instAddCommGroupRestrictScalars k k[G] (S j : Type u))
        (RestrictScalars.module k k[G] (S j : Type u)) (repOfSimple S j))
      (@Representation.instModuleMonoidAlgebraAsModule k G
        (RestrictScalars k k[G] (S j : Type u)) _ _
        (instAddCommGroupRestrictScalars k k[G] (S j : Type u)).toAddCommMonoid
        (RestrictScalars.module k k[G] (S j : Type u)) (repOfSimple S j))
      (isSimpleModule_asModule_repOfSimple S i)
      (isSimpleModule_asModule_repOfSimple S j)
      (Representation.IntertwiningMap.equivLinearMapAsModule (repOfSimple S i)
        (repOfSimple S j) f)
      (fun h ↦ hf ((Representation.IntertwiningMap.equivLinearMapAsModule
        (repOfSimple S i) (repOfSimple S j)).map_eq_zero_iff.mp h)))

omit [Finite G] in
/-- Intertwiners between two distinct members of a pairwise nonisomorphic
simple family vanish: a nonzero intertwiner would be an isomorphism. -/
theorem finrank_intertwiningMap_repOfSimple_eq_zero
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    {i j : I} (hij : i ≠ j) :
    Module.finrank k (Representation.IntertwiningMap (repOfSimple S i) (repOfSimple S j)) = 0 := by
  have hzero : ∀ f : Representation.IntertwiningMap (repOfSimple S i) (repOfSimple S j),
      f = 0 := by
    intro f
    by_contra hf
    have ei : (Representation.ofModule (S i : Type u)).asModule ≃ₗ[k[G]] (S i : Type u) :=
      (Rep.counitIso (ModuleCat.of k[G] (S i : Type u))).toLinearEquiv
    have ej : (Representation.ofModule (S j : Type u)).asModule ≃ₗ[k[G]] (S j : Type u) :=
      (Rep.counitIso (ModuleCat.of k[G] (S j : Type u))).toLinearEquiv
    obtain ⟨e⟩ : Nonempty
        ((repOfSimple S i).asModule ≃ₗ[k[G]] (repOfSimple S j).asModule) :=
      ⟨linearEquiv_asModule_of_intertwiningMap_ne_zero S f hf⟩
    exact (hnoniso hij).false (ei.symm.trans (e.trans ej))
  have hsub : Subsingleton
      (Representation.IntertwiningMap (repOfSimple S i) (repOfSimple S j)) :=
    ⟨fun f g ↦ by rw [hzero f, hzero g]⟩
  exact Module.finrank_zero_of_subsingleton

/-- The intertwining space between two distinct base-changed simples has
dimension zero: scalar extension preserves intertwiner dimensions, and
intertwiners between distinct members of the original family vanish. -/
theorem finrank_intertwiningMap_baseChange_repOfSimple_eq_zero
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    {i j : I} (hij : i ≠ j) :
    Module.finrank L (Representation.IntertwiningMap
        (Representation.baseChange L (repOfSimple S i))
        (Representation.baseChange L (repOfSimple S j))) = 0 :=
  (@Representation.finrank_intertwiningMap_baseChange k L G
    (RestrictScalars k k[G] (S i : Type u)) (RestrictScalars k k[G] (S j : Type u))
    _ _ _ _ _ _ (RestrictScalars.module k k[G] (S i : Type u)) _
    (RestrictScalars.module k k[G] (S j : Type u))
    (repOfSimple S i) (repOfSimple S j)
    (inferInstanceAs (Module.Finite k[G]
      (Representation.ofModule (k := k) (G := G) (S i : Type u)).asModule))).trans
    (finrank_intertwiningMap_repOfSimple_eq_zero S hnoniso hij)

/-- Every intertwiner between two distinct base-changed simples is zero,
since their intertwining space has dimension zero. -/
theorem intertwiningMap_baseChange_repOfSimple_eq_zero
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    {i j : I} (hij : i ≠ j) :
    ∀ f : Representation.IntertwiningMap
        (Representation.baseChange L (repOfSimple S i))
        (Representation.baseChange L (repOfSimple S j)), f = 0 := by
  have hfin : Module.finrank L (Representation.IntertwiningMap
      (Representation.baseChange L (repOfSimple S i))
      (Representation.baseChange L (repOfSimple S j))) = 0 :=
    finrank_intertwiningMap_baseChange_repOfSimple_eq_zero S hnoniso hij
  have : IsNoetherian L (L ⊗[k] RestrictScalars k k[G] (S j : Type u)) :=
    isNoetherian_of_isNoetherianRing_of_finite L _
  have : Module.Finite L (Representation.IntertwiningMap
      (Representation.baseChange L (repOfSimple S i))
      (Representation.baseChange L (repOfSimple S j))) := inferInstance
  exact (finrank_zero_iff_forall_zero (K := L)
    (V := Representation.IntertwiningMap
      (Representation.baseChange L (repOfSimple S i))
      (Representation.baseChange L (repOfSimple S j)))).mp hfin

/-- **Distinct members of the base-changed family stay nonisomorphic.**
Intertwiner dimensions are unchanged by scalar extension
(`Representation.finrank_intertwiningMap_baseChange`), and intertwiners
between distinct members of `S` vanish, so intertwiners between distinct
base-changed members vanish too; an isomorphism would be a nonzero
intertwiner. The Schurian condition is not needed: nontriviality of the
codomain comes from nontriviality of `S j`, since `L` is faithfully flat
over `k`. -/
theorem pairwise_isEmpty_linearEquiv_baseChangeSimpleFamily
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j)) :
    Pairwise fun i j ↦ IsEmpty
      ((baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u) ≃ₗ[L[G]]
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S j : Type u)) := by
  intro i j hij
  constructor
  intro e
  have hzero : ∀ f : Representation.IntertwiningMap
      (Representation.baseChange L (repOfSimple S i))
      (Representation.baseChange L (repOfSimple S j)), f = 0 :=
    intertwiningMap_baseChange_repOfSimple_eq_zero S hnoniso hij
  have he0 : e.toLinearMap = 0 :=
    (Representation.IntertwiningMap.equivLinearMapAsModule
      (Representation.baseChange L (repOfSimple S i))
      (Representation.baseChange L (repOfSimple S j))).symm.map_eq_zero_iff.mp
      (hzero ((Representation.IntertwiningMap.equivLinearMapAsModule
        (Representation.baseChange L (repOfSimple S i))
        (Representation.baseChange L (repOfSimple S j))).symm e.toLinearMap))
  -- `L ⊗[k] S j` is nontrivial because `S j` is, and `L` is faithfully flat
  -- over `k`; the module instances are pinned since they do not synthesise
  -- through the `RestrictScalars` carrier here.
  have hntj : Nontrivial (RestrictScalars k k[G] (S j : Type u)) :=
    IsSimpleModule.nontrivial (R := k[G]) (M := (S j : Type u))
  have : Nontrivial (baseChangeSimpleFamily (k := k) (L := L) (G := G) S j : Type u) :=
    @Module.FaithfullyFlat.lTensor_nontrivial k L _ _ _ _
      (RestrictScalars k k[G] (S j : Type u))
      (instAddCommGroupRestrictScalars k k[G] (S j : Type u))
      (RestrictScalars.module k k[G] (S j : Type u)) hntj
  obtain ⟨y, hy⟩ := exists_ne
    (0 : (baseChangeSimpleFamily (k := k) (L := L) (G := G) S j : Type u))
  have hxy : e.toLinearMap (e.symm y) = y := LinearEquiv.apply_symm_apply e y
  rw [he0, LinearMap.zero_apply] at hxy
  exact hy hxy.symm

end Nonisomorphic

section Coordinates

variable {k L G : Type u} [Field k] [Field L] [Algebra k L]
  [Monoid G] [Finite G]
variable {I : Type u} (S : I → FGModuleCat.{u} k[G])
variable [∀ i, IsSimpleModule k[G] (S i : Type u)]

/-- The coordinate functionals are compatible with scalar extension: the
`L`-coordinate at a base-changed simple, composed with the base-change map
on `G₀`, is the `k`-coordinate at the original simple. Both sides agree on
the simple-class basis, since scalar extension sends the `j`-th basis
vector to the `j`-th base-changed basis vector and the coordinates of a
simple class are the Kronecker delta in either family. -/
theorem toIntLinearMap_jordanHolderCoordinate_comp_baseChange
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1)
    (hexhaustive : IsExhaustiveSimpleFamily S) (i : I) :
    (jordanHolderCoordinate L[G]
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u)).toIntLinearMap.comp
        (groupAlgebraBaseChangeK0 (k := k) L (G := G)).toAddMonoidHom.toIntLinearMap
      = (jordanHolderCoordinate k[G] (S i : Type u)).toIntLinearMap := by
  classical
  have hSimple : ∀ i, IsSimpleModule L[G]
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u) :=
    fun i ↦ isSimpleModule_baseChangeSimpleFamily S hEnd i
  have hpair : Pairwise fun i j ↦ IsEmpty
      ((baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u) ≃ₗ[L[G]]
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S j : Type u)) :=
    pairwise_isEmpty_linearEquiv_baseChangeSimpleFamily S hnoniso
  have hcoe : ∀ x, (groupAlgebraBaseChangeK0 (k := k) L (G := G)).toAddMonoidHom x
      = groupAlgebraBaseChangeK0 (k := k) L (G := G) x := fun _ ↦ rfl
  apply (simpleClassBasis S hnoniso hexhaustive).ext
  intro j
  simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, simpleClassBasis_apply,
    ← exactK0OfFamily_apply, hcoe, groupAlgebraBaseChangeK0_exactK0OfFamily]
  have hcoordL : jordanHolderCoordinate L[G]
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u)
      (exactK0OfFamily (baseChangeSimpleFamily S) j) = if j = i then 1 else 0 :=
    @jordanHolderCoordinate_exactK0OfFamily (L[G]) _ _ I (baseChangeSimpleFamily S)
      hSimple _ hpair i j
  rw [hcoordL, jordanHolderCoordinate_exactK0OfFamily S hnoniso i j]

/-- **Scalar extension preserves Jordan--Hölder coordinates.** For every
class `x` of `G₀(k[G])`, the multiplicity of the base-changed simple
`L ⊗[k] S i` in the scalar extension of `x` equals the multiplicity of
`S i` in `x`: both coordinate homomorphisms agree on the simple-class basis,
since scalar extension sends the `j`-th basis vector to the `j`-th
base-changed basis vector and the coordinates of a simple class are the
Kronecker delta in either family. -/
theorem jordanHolderCoordinate_baseChangeSimpleFamily
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1)
    (hexhaustive : IsExhaustiveSimpleFamily S) (i : I)
    (x : ExactK0 (finiteModulesExactStructure k[G])) :
    jordanHolderCoordinate L[G] (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u)
        (groupAlgebraBaseChangeK0 (k := k) L (G := G) x)
      = jordanHolderCoordinate k[G] (S i : Type u) x := by
  have hcoe : ∀ x, (groupAlgebraBaseChangeK0 (k := k) L (G := G)).toAddMonoidHom x
      = groupAlgebraBaseChangeK0 (k := k) L (G := G) x := fun _ ↦ rfl
  have h := LinearMap.congr_fun
    (toIntLinearMap_jordanHolderCoordinate_comp_baseChange (k := k) (L := L) (G := G)
      S hnoniso hEnd hexhaustive i) x
  simpa only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, hcoe] using h

end Coordinates
section Exhaustive

variable {k L G : Type u} [Field k] [Field L] [Algebra k L]
  [Monoid G] [Finite G]
variable {I : Type u} (S : I → FGModuleCat.{u} k[G])
variable [∀ i, IsSimpleModule k[G] (S i : Type u)]

/-- The coordinate of the scalar extension of a `k[G]`-module at a simple
`L[G]`-module expands over the simple-class basis of the original class:
it is the combination, with the basis coefficients of the original class,
of the coordinates at the base-changed simples. -/
theorem jordanHolderCoordinate_of_fgModuleCatOfBaseChangeModule
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hexh : IsExhaustiveSimpleFamily S)
    {T : FGModuleCat.{u} L[G]} (N₀ : FGModuleCat.{u} k[G]) :
    jordanHolderCoordinate L[G] (T : Type u)
        (ExactK0.of (fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) (N₀ : Type u)))
      = ((simpleClassBasis S hnoniso hexh).repr (ExactK0.of N₀)).sum
        (fun i c ↦ c • jordanHolderCoordinate L[G] (T : Type u)
          (ExactK0.of (baseChangeSimpleFamily S i))) := by
  have hclass : groupAlgebraBaseChangeK0 (k := k) L (G := G) (ExactK0.of N₀)
      = ExactK0.of (fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) (N₀ : Type u)) :=
    groupAlgebraBaseChangeK0_of_fgModuleCatOfBaseChangeModule (k := k) (L := L) N₀
  have hN : ((simpleClassBasis S hnoniso hexh).repr (ExactK0.of N₀)).sum
      (fun i c ↦ c • exactK0OfFamily S i) = ExactK0.of N₀ := by
    have h := (simpleClassBasis S hnoniso hexh).linearCombination_repr (ExactK0.of N₀)
    rw [Finsupp.linearCombination_apply] at h
    simpa only [simpleClassBasis_apply, ← exactK0OfFamily_apply] using h
  conv_lhs => rw [← hclass, ← hN]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, groupAlgebraBaseChangeK0_exactK0OfFamily, exactK0OfFamily_apply]

/-- **A simple module receiving a surjection from a scalar extension of a
`k[G]`-module is isomorphic to a member of the base-changed family.**
The class of the scalar extension has Jordan--Hölder coordinate at least
`1` at the simple module (it surjects onto it), while its coordinates are
the base-changed coordinates of the original class, which is a combination
of family classes; some family member must therefore share the coordinate,
and a simple module with nonzero coordinate at another simple module is
isomorphic to it. -/
theorem exists_linearEquiv_baseChangeSimpleFamily_of_surjective
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hexh : IsExhaustiveSimpleFamily S)
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1)
    {T : FGModuleCat.{u} L[G]} (hT : IsSimpleModule L[G] (T : Type u))
    (N₀ : FGModuleCat.{u} k[G])
    (Φ : (Representation.baseChange L
      (Representation.ofModule (k := k) (G := G) (N₀ : Type u))).asModule
      →ₗ[L[G]] (T : Type u))
    (hΦ : Function.Surjective Φ) :
    ∃ i, Nonempty ((T : Type u) ≃ₗ[L[G]]
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u)) := by
  classical
  have hmult : (1 : ℤ) ≤ jordanHolderCoordinate L[G] (T : Type u)
      (ExactK0.of (fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) (N₀ : Type u))) := by
    rw [jordanHolderCoordinate_of]
    have h1 : jordanHolderMultiplicity L[G] (T : Type u) (T : Type u) = 1 :=
      @jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv (L[G]) _
        (T : Type u) _ _ hT (T : Type u) _ _
        (LinearEquiv.refl L[G] (T : Type u))
    have h2 : jordanHolderMultiplicity L[G] (T : Type u) (T : Type u)
        ≤ jordanHolderMultiplicity L[G]
          ((fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G)
            (N₀ : Type u)) : Type u)
          (T : Type u) :=
      jordanHolderMultiplicity_le_of_surjective Φ hΦ
    rw [h1] at h2
    exact_mod_cast h2
  have hsum : jordanHolderCoordinate L[G] (T : Type u)
        (ExactK0.of (fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) (N₀ : Type u)))
      = ((simpleClassBasis S hnoniso hexh).repr (ExactK0.of N₀)).sum
        (fun i c ↦ c • jordanHolderCoordinate L[G] (T : Type u)
          (ExactK0.of (baseChangeSimpleFamily S i))) :=
    jordanHolderCoordinate_of_fgModuleCatOfBaseChangeModule S hnoniso hexh N₀
  obtain ⟨i, hi⟩ : ∃ i, jordanHolderCoordinate L[G] (T : Type u)
      (ExactK0.of (baseChangeSimpleFamily S i)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsum0 : ((simpleClassBasis S hnoniso hexh).repr (ExactK0.of N₀)).sum
        (fun i c ↦ c • jordanHolderCoordinate L[G] (T : Type u)
          (ExactK0.of (baseChangeSimpleFamily S i))) = 0 := by
      simp only [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [hcon i, smul_zero]
    rw [hsum, hsum0] at hmult
    omega
  refine ⟨i, ?_⟩
  by_contra hne
  have hEmpty : IsEmpty ((baseChangeSimpleFamily S i : Type u) ≃ₗ[L[G]] (T : Type u)) :=
    ⟨fun e ↦ hne ⟨e.symm⟩⟩
  have h0 := @jordanHolderCoordinate_eq_zero_of_isEmpty_linearEquiv (L[G]) _ _
    (T : Type u) _ _ (baseChangeSimpleFamily S i : Type u) _ _ _
    (isSimpleModule_baseChangeSimpleFamily S hEnd i) hEmpty
  exact hi h0

/-- **The action of `g` on `Representation.ofModule M`**, read through the
`RestrictScalars` additive equivalence: a group element acts by the
corresponding element of the group algebra. This is the single fact behind the
`key1`/`key2`/`key0` steps of the intertwiner below, for both `k` and `L`. -/
private theorem ofModule_apply_addEquiv {F H : Type u} [Field F] [Monoid H]
    (M : Type u) [AddCommGroup M] [Module F[H] M] (g : H) (n : RestrictScalars F F[H] M) :
    (Representation.ofModule (k := F) (G := H) M) g n
      = (RestrictScalars.addEquiv F F[H] M).symm
          ((MonoidAlgebra.of F H g) • RestrictScalars.addEquiv F F[H] M n) := by
  simp only [Representation.ofModule, MonoidAlgebra.lift_symm_apply, MonoidAlgebra.of_apply]
  exact RestrictScalars.lsmul_apply_apply (R := F) (S := F[H]) (M := M) _ _

omit [Finite G] in
/-- **Every simple `L[G]`-module receives a surjection from a scalar
extension of a `k[G]`-module** (auxiliary form, with the restricted
`k[G]`-action on the `L[G]`-module and its defining identity as
hypotheses): for a nonzero vector `t` of the simple module, the scalar
extension of the cyclic `k[G]`-submodule generated by `t` surjects onto
it. -/
private theorem exists_baseChange_surjective_of_isSimpleModule_aux
    {T : FGModuleCat.{u} L[G]} (hT : IsSimpleModule L[G] (T : Type u))
    [Module k[G] (T : Type u)]
    (hactT : ∀ (x : k[G]) (y : (T : Type u)), x • y
      = MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L) x • y) :
    ∃ (N₀ : FGModuleCat.{u} k[G])
      (Φ : (Representation.baseChange L
          (Representation.ofModule (k := k) (G := G) (N₀ : Type u))).asModule
        →ₗ[L[G]] (T : Type u)),
      Function.Surjective Φ := by
  obtain ⟨t, ht⟩ : ∃ t : (T : Type u), t ≠ 0 := by
    have hnt : Nontrivial (T : Type u) :=
      IsSimpleModule.nontrivial (R := L[G]) (M := (T : Type u))
    exact exists_ne 0
  set p : Submodule k[G] (T : Type u) := Submodule.span k[G] {t} with hp
  have hfin : Module.Finite k[G] (p : Type u) :=
    Module.Finite.of_fg (Submodule.fg_span_singleton t)
  -- Stage 1: build the `k[G]`-linear inclusion `p ↪ T` as an intertwiner of
  -- `k`-representations into the restriction of scalars of `T`, then transport
  -- it across the scalar-extension adjunction `Rep.extendRestrictScalarsAdj`.
  let V : Rep.{u} k G :=
    { V := RestrictScalars k k[G] (p : Type u),
      hV2 := RestrictScalars.module k k[G] (p : Type u),
      ρ := Representation.ofModule (k := k) (G := G) (p : Type u) }
  let W : Rep.{u} L G :=
    { V := RestrictScalars L L[G] (T : Type u),
      hV2 := RestrictScalars.module L L[G] (T : Type u),
      ρ := Representation.ofModule (k := L) (G := G) (T : Type u) }
  let lin : (V : Type u) →ₗ[k] ((Rep.restrictScalars k).obj W : Type u) :=
    { toFun := fun n ↦ (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
        ((RestrictScalars.addEquiv k k[G] (p : Type u) n : (p : Type u)) : (T : Type u)),
      map_add' := fun _a _b ↦ rfl,
      map_smul' := fun a n ↦ by
        have hψ : MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L)
            (algebraMap k k[G] a) = algebraMap L L[G] (algebraMap k L a) :=
          RingHom.congr_fun
            (MonoidAlgebra.mapRingHom_comp_algebraMap (M := G)
              (algebraMap k L : k →+* L)) a
        -- `change`: unfold `lin`'s `map_smul'` goal through the `RestrictScalars`
        -- additive equivalence; no rewrite reaches inside the `addEquiv` wrapper.
        change (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
            ((algebraMap k k[G] a) •
              ((RestrictScalars.addEquiv k k[G] (p : Type u) n : (p : Type u)) :
                (T : Type u)))
          = (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
            ((algebraMap L L[G] (algebraMap k L a)) •
              ((RestrictScalars.addEquiv k k[G] (p : Type u) n : (p : Type u)) :
                (T : Type u)))
        congr 1
        rw [hactT, hψ] }
  let f₀ : Representation.IntertwiningMap
      (Representation.ofModule (k := k) (G := G) (p : Type u))
      ((Rep.restrictScalars k).obj W).ρ :=
    { toLinearMap := lin,
        isIntertwining' := fun g ↦ by
          have hof : MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L)
              (MonoidAlgebra.of k G g) = MonoidAlgebra.of L G g := by
            simp [MonoidAlgebra.of_apply]
          apply LinearMap.ext fun n ↦ ?_
          simp only [LinearMap.comp_apply]
          -- `change`: expose the pointwise intertwining equation for `lin`.
          change lin (V.ρ g n)
            = ((Rep.restrictScalars k).obj W).ρ g (lin n)
          have key1 : V.ρ g n
              = (RestrictScalars.addEquiv k k[G] (p : Type u)).symm
                ((MonoidAlgebra.of k G g) •
                  (RestrictScalars.addEquiv k k[G] (p : Type u) n)) :=
            ofModule_apply_addEquiv (p : Type u) g n
          have key2 : ((Rep.restrictScalars k).obj W).ρ g (lin n)
              = (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
                ((MonoidAlgebra.of L G g) •
                  ((RestrictScalars.addEquiv k k[G] (p : Type u) n : (p : Type u)) :
                    (T : Type u))) := by
            simp only [Rep.restrictScalars_obj_ρ_apply]
            exact ofModule_apply_addEquiv (T : Type u) g (lin n)
          have key0 : (RestrictScalars.addEquiv k k[G] (p : Type u)) (V.ρ g n)
              = (MonoidAlgebra.of k G g) •
                (RestrictScalars.addEquiv k k[G] (p : Type u) n) := by
            rw [key1]
            exact (RestrictScalars.addEquiv k k[G] (p : Type u)).apply_symm_apply _
          rw [key2]
          -- `change`: unfold `lin (V.ρ g n)` to its `addEquiv` form so that
          -- `key0` can rewrite the inner `addEquiv (V.ρ g n)`.
          change (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
              (((RestrictScalars.addEquiv k k[G] (p : Type u)) (V.ρ g n) :
                (p : Type u)) : (T : Type u))
            = (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
              ((MonoidAlgebra.of L G g) •
                ((RestrictScalars.addEquiv k k[G] (p : Type u) n : (p : Type u)) :
                  (T : Type u)))
          rw [key0]
          -- `change`: present both sides in the shape matched by `hactT`/`hof`,
          -- the `k[G] →+* L[G]` action identity; the smul lives behind `addEquiv`.
          change (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
              ((MonoidAlgebra.of k G g) •
                ((RestrictScalars.addEquiv k k[G] (p : Type u) n : (p : Type u)) :
                  (T : Type u)))
            = (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
              ((MonoidAlgebra.of L G g) •
                ((RestrictScalars.addEquiv k k[G] (p : Type u) n : (p : Type u)) :
                  (T : Type u)))
          rw [hactT, hof] }
  let f : V ⟶ (Rep.restrictScalars k).obj W :=
    ConcreteCategory.ofHom (C := Rep.{u} k G) f₀
  let g : (Rep.extendScalars L).obj V ⟶ W :=
    ((Rep.extendRestrictScalarsAdj k L).homEquiv V W).symm f
  let Φ : (Representation.baseChange L
        (Representation.ofModule (k := k) (G := G) (p : Type u))).asModule
      →ₗ[L[G]] (T : Type u) :=
    ((Rep.counitIso (ModuleCat.of L[G] (T : Type u))).toLinearEquiv).toLinearMap.comp
      (Rep.toModuleMonoidAlgebraMap g).hom
  -- Stage 2: evaluate `Φ` at `1 ⊗ₜ t`; it returns `t`, so `Φ` is nonzero.
  set x : (Representation.baseChange L
        (Representation.ofModule (k := k) (G := G) (p : Type u))).asModule :=
    (1 : L) ⊗ₜ[k]
      ((RestrictScalars.addEquiv k k[G] (p : Type u)).symm ⟨t, hp ▸
        Submodule.mem_span_singleton_self t⟩ :
        (V : Type u)) with hx
  have hΦt : Φ x = t := by
    -- `change`: unfold `Φ` to the counit composed with `toModuleMonoidAlgebraMap g`.
    change ((Rep.counitIso (ModuleCat.of L[G] (T : Type u))).toLinearEquiv)
        ((Rep.toModuleMonoidAlgebraMap g).hom x) = t
    rw [show (Rep.toModuleMonoidAlgebraMap g).hom x = g.hom x from rfl, hx,
      show g = ((Rep.extendRestrictScalarsAdj k L).homEquiv V W).symm f from rfl]
    -- `erw`: the adjunction lemma's LHS matches only after unfolding the
    -- `Rep.Hom.hom`/`ConcreteCategory.ofHom` wrappers around `g`, which `rw`
    -- does not see through; the rewrite itself is the stated equation.
    erw [Rep.extendRestrictScalarsAdj_homEquiv_symm_apply_hom_tmul]
    rw [one_smul]
    -- `change`: present the adjunction's value at `1 ⊗ₜ t` through the two
    -- `addEquiv` wrappers so `apply_symm_apply` cancels them to `t`.
    change (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
        (((RestrictScalars.addEquiv k k[G] (p : Type u))
          ((RestrictScalars.addEquiv k k[G] (p : Type u)).symm ⟨t, hp ▸
            Submodule.mem_span_singleton_self t⟩) : (p : Type u)) :
          (T : Type u)) = t
    rw [AddEquiv.apply_symm_apply]
    rfl
  have hΦ : Φ ≠ 0 := by
    intro h
    have h2 := LinearMap.congr_fun h x
    simp only [hΦt, LinearMap.zero_apply] at h2
    exact ht h2
  -- Stage 3: a nonzero map into the simple module `T` is surjective.
  have hsurj : Function.Surjective Φ :=
    @LinearMap.surjective_of_ne_zero L[G] _
      (Representation.baseChange L
        (Representation.ofModule (k := k) (G := G) (p : Type u))).asModule
      _ _ (T : Type u) _ _ hT Φ hΦ
  exact ⟨FGModuleCat.of k[G] (p : Type u), Φ, hsurj⟩

omit [Finite G] in
/-- **Every simple `L[G]`-module receives a surjection from a scalar
extension of a `k[G]`-module**: this is the auxiliary statement above for
the restricted action along `k[G] →+* L[G]`, whose action identity holds
by definition. -/
theorem exists_baseChange_surjective_of_isSimpleModule
    {T : FGModuleCat.{u} L[G]} (hT : IsSimpleModule L[G] (T : Type u)) :
    ∃ (N₀ : FGModuleCat.{u} k[G])
      (Φ : (Representation.baseChange L
          (Representation.ofModule (k := k) (G := G) (N₀ : Type u))).asModule
        →ₗ[L[G]] (T : Type u)),
      Function.Surjective Φ :=
  letI : Module k[G] (T : Type u) :=
    Module.compHom (T : Type u)
      (MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L))
  exists_baseChange_surjective_of_isSimpleModule_aux hT (fun _x _y ↦ rfl)

/-- **Scalar extension preserves exhaustive simple families**: the scalar
extension of an exhaustive Schurian simple family over a field is
an exhaustive simple family over any extension field. -/
theorem isExhaustiveSimpleFamily_baseChangeSimpleFamily
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hexh : IsExhaustiveSimpleFamily S)
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1) :
    IsExhaustiveSimpleFamily (baseChangeSimpleFamily (k := k) (L := L) (G := G) S) := by
  rw [isExhaustiveSimpleFamily_iff]
  intro T hT
  obtain ⟨N₀, Φ, hΦ⟩ := exists_baseChange_surjective_of_isSimpleModule (k := k) hT
  exact exists_linearEquiv_baseChangeSimpleFamily_of_surjective S hnoniso hexh hEnd hT
    N₀ Φ hΦ

/-- **The simple-class basis over the extension field.** Under the same
hypotheses, the base-changed family is a basis of the Grothendieck group
over `L[G]`, indexed by the same set as the original family. Taking
`L = AlgebraicClosure k` gives the basis over the algebraic closure. -/
noncomputable def simpleClassBasisBaseChangeSimpleFamily
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hexh : IsExhaustiveSimpleFamily S)
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1) :
    Module.Basis I ℤ (ExactK0 (finiteModulesExactStructure L[G])) :=
  haveI : ∀ i, IsSimpleModule L[G]
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u) :=
    fun i ↦ isSimpleModule_baseChangeSimpleFamily S hEnd i
  simpleClassBasis (baseChangeSimpleFamily (k := k) (L := L) (G := G) S)
    (pairwise_isEmpty_linearEquiv_baseChangeSimpleFamily S hnoniso)
    (isExhaustiveSimpleFamily_baseChangeSimpleFamily S hnoniso hexh hEnd)

/-- The `i`-th basis vector of `simpleClassBasisBaseChangeSimpleFamily` is the
Grothendieck class of the `i`-th base-changed family member. -/
@[simp]
theorem simpleClassBasisBaseChangeSimpleFamily_apply
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hexh : IsExhaustiveSimpleFamily S)
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1) (i : I) :
    simpleClassBasisBaseChangeSimpleFamily (k := k) (L := L) (G := G) S hnoniso hexh hEnd i
      = ExactK0.of (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i) :=
  haveI : ∀ i, IsSimpleModule L[G]
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u) :=
    fun i ↦ isSimpleModule_baseChangeSimpleFamily S hEnd i
  simpleClassBasis_apply (baseChangeSimpleFamily (k := k) (L := L) (G := G) S)
    (pairwise_isEmpty_linearEquiv_baseChangeSimpleFamily S hnoniso)
    (isExhaustiveSimpleFamily_baseChangeSimpleFamily S hnoniso hexh hEnd) i

end Exhaustive
































end TauCeti
