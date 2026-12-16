/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.AbsoluteSimplicity
public import TauCeti.RepresentationTheory.BaseChange.Splitting
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.BaseChange

/-!
# Scalar extension of exhaustive simple families

Let `k` be a perfect field, `G` a finite monoid, and `S` an exhaustive family
of pairwise nonisomorphic simple `k[G]`-modules, each with a one-dimensional
endomorphism ring over `k` (the Schurian condition). For every field extension
`L` of `k`, scalar extension carries `S` to an exhaustive family of pairwise
nonisomorphic simple `L[G]`-modules: each base-changed module is simple by
absolute simplicity of Schurian simple modules over a perfect field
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
* `TauCeti.finrank_end_baseChangeSimpleFamily`: the members of the
  base-changed family are Schurian.
* `TauCeti.pairwise_baseChangeSimpleFamily`: the members of the base-changed
  family are pairwise nonisomorphic.
* `TauCeti.jordanHolderCoordinate_baseChangeSimpleFamily`: scalar extension
  preserves Jordan--Hölder coordinates.
* `TauCeti.isExhaustiveSimpleFamily_baseChangeSimpleFamily`: the
  base-changed family is exhaustive.
* `TauCeti.isExhaustiveSimpleFamily_baseChangeSimpleFamily_algebraicClosure`:
  the algebraic-closure case.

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

section OfModule

variable {k G : Type u} [Field k] [Monoid G] [Finite G]

/-- The group-algebra module of the representation built from a module is
that module: `Representation.ofModule` and `Representation.asModule` are
inverse constructions, and the comparison is the identity on elements. -/
noncomputable def ofModuleAsModuleLinearEquiv (M : Type u) [AddCommGroup M] [Module k[G] M] :
    (Representation.ofModule (k := k) (G := G) M).asModule ≃ₗ[k[G]] M where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' r m := Representation.smul_ofModule_asModule M r m
  left_inv _ := rfl
  right_inv _ := rfl

/-- The additive group structure on the module of the representation built
from a module `M`, transported from its restriction-of-scalars carrier. This
is registered as an instance so that the structure is the canonical one
wherever an `asModule` carrier of this form occurs. -/
noncomputable instance (M : Type u) [AddCommGroup M] [Module k[G] M] :
    AddCommGroup (Representation.ofModule (k := k) (G := G) M).asModule :=
  inferInstanceAs (AddCommGroup (RestrictScalars k k[G] M))

/-- The module of the representation built from a finitely generated module
is finitely generated. -/
instance (M : Type u) [AddCommGroup M] [Module k[G] M] [Module.Finite k[G] M] :
    Module.Finite k[G] (Representation.ofModule (k := k) (G := G) M).asModule :=
  letI : Module.Finite k (RestrictScalars k k[G] M) :=
    @Module.Finite.trans k k[G] M _ _ _ _
      (Module.restrictScalars k k[G] M) _
      (IsScalarTower.restrictScalars k k[G] M) _ _
  Module.Finite.of_restrictScalars_finite k k[G] _

/-- The finitely generated group-algebra module of the representation built
from a module `M`. -/
noncomputable def fgModuleCatOfModule (M : Type u) [AddCommGroup M] [Module k[G] M]
    [Module.Finite k[G] M] : FGModuleCat.{u} k[G] :=
  FGModuleCat.of k[G] (Representation.ofModule (k := k) (G := G) M).asModule

end OfModule

section FamilyBaseChange

variable {k L G : Type u} [Field k] [PerfectField k] [Field L] [Algebra k L]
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

/-- The additive group structure on the module of the base-changed
representation built from a module `M`, transported from its tensor-product
carrier. This is registered as an instance so that the structure is the
canonical one wherever an `asModule` carrier of this form occurs. -/
noncomputable instance (M : Type u) [AddCommGroup M] [Module k[G] M] :
    AddCommGroup
      (Representation.baseChange L (Representation.ofModule (k := k) (G := G) M)).asModule :=
  inferInstanceAs (AddCommGroup (L ⊗[k] RestrictScalars k k[G] M))

/-- The module of the base-changed representation built from a finitely
generated module is finitely generated. -/
instance (M : Type u) [AddCommGroup M] [Module k[G] M] [Module.Finite k[G] M] :
    Module.Finite L[G]
      (Representation.baseChange L (Representation.ofModule (k := k) (G := G) M)).asModule :=
  letI : Module.Finite k (RestrictScalars k k[G] M) :=
    @Module.Finite.trans k k[G] M _ _ _ _
      (Module.restrictScalars k k[G] M) _
      (IsScalarTower.restrictScalars k k[G] M) _ _
  Module.Finite.of_restrictScalars_finite L L[G] _

/-- The finitely generated module over `L[G]` of the base-changed
representation built from a `k[G]`-module `M`. -/
noncomputable def fgModuleCatOfBaseChangeModule (M : Type u) [AddCommGroup M]
    [Module k[G] M] [Module.Finite k[G] M] : FGModuleCat.{u} L[G] :=
  FGModuleCat.of L[G]
    (Representation.baseChange L (Representation.ofModule (k := k) (G := G) M)).asModule

/-- The family of scalar extensions of the simple family `S`: its `i`-th
member is the module of the base-changed representation of `S i`. -/
noncomputable def baseChangeSimpleFamily (i : I) : FGModuleCat.{u} L[G] :=
  fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) (S i : Type u)

omit [PerfectField k] in
/-- The class of a scalar extension is the scalar extension of the class, for
the module of the representation built from a module by
`Representation.ofModule`. -/
theorem groupAlgebraBaseChangeK0_of_ofModule {M : Type u} [AddCommGroup M]
    [Module k[G] M] [Module.Finite k[G] M] :
    groupAlgebraBaseChangeK0 (k := k) L (G := G) (ExactK0.of (fgModuleCatOfModule M))
      = ExactK0.of (fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) M) := by
  have hfin : Module.Finite k (RestrictScalars k k[G] M) :=
    @Module.Finite.trans k k[G] M _ _ _ _
      (Module.restrictScalars k k[G] M) _
      (IsScalarTower.restrictScalars k k[G] M) _ _
  exact @groupAlgebraBaseChangeK0_of_asModule k L _ _ _ G _ _
    (RestrictScalars k k[G] M) _ (RestrictScalars.module k k[G] M) hfin
    (Representation.ofModule (k := k) (G := G) M)

omit [PerfectField k] [∀ (i : I), IsSimpleModule k[G] (S i : Type u)] in
/-- Scalar extension sends the class of the `i`-th member of `S` to the class
of the `i`-th member of the base-changed family. -/
theorem groupAlgebraBaseChangeK0_exactK0OfFamily (i : I) :
    groupAlgebraBaseChangeK0 (k := k) L (G := G) (exactK0OfFamily S i)
      = exactK0OfFamily (baseChangeSimpleFamily S) i := by
  rw [exactK0OfFamily_apply, exactK0OfFamily_apply]
  have h1 : (ExactK0.of (S i) : ExactK0 (finiteModulesExactStructure k[G]))
      = ExactK0.of (fgModuleCatOfModule (S i : Type u)) :=
    ExactK0.of_congr
      (ofModuleAsModuleLinearEquiv (k := k) (G := G) (S i : Type u)).toFGModuleCatIso.symm
  rw [h1]
  exact groupAlgebraBaseChangeK0_of_ofModule

omit [PerfectField k] in
/-- **The members of the base-changed family are simple.** Each `S i` is a
Schurian simple module over the perfect field `k`, so its scalar extension is
simple by absolute simplicity
(`Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one`).
The Schurian hypothesis `hEnd` is stated for the endomorphism ring of the
module of the representation of `S i`. -/
theorem isSimpleModule_baseChangeSimpleFamily
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1) (i : I) :
    IsSimpleModule L[G] (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u) := by
  have hfin : @Module.Finite k (RestrictScalars k k[G] (S i : Type u)) _ _
      (RestrictScalars.module k k[G] (S i : Type u)) :=
    @Module.Finite.trans k k[G] (S i : Type u) _ _ _ _
      (Module.restrictScalars k k[G] (S i : Type u)) _
      (IsScalarTower.restrictScalars k k[G] (S i : Type u)) _ _
  have hsi : IsSimpleModule k[G] (repOfSimple S i).asModule :=
    IsSimpleModule.congr (ofModuleAsModuleLinearEquiv (k := k) (G := G) (S i : Type u))
  exact @Representation.isSimpleModule_asModule_baseChange_of_finrank_end_eq_one
    k L G (RestrictScalars k k[G] (S i : Type u)) _ _ _ _ _
    (RestrictScalars.module k k[G] (S i : Type u)) hfin (repOfSimple S i) hsi (hEnd i)

omit [PerfectField k] [∀ (i : I), IsSimpleModule k[G] (S i : Type u)] in
/-- **The members of the base-changed family are Schurian**: the endomorphism
ring of the `i`-th base-changed member is one-dimensional over `L`, since the
Schurian condition passes to scalar extensions
(`Representation.finrank_end_asModule_baseChange`, composed with the member's
Schurian hypothesis). -/
theorem finrank_end_baseChangeSimpleFamily
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1) (i : I) :
    Module.finrank L
      (Module.End L[G] (Representation.baseChange L (repOfSimple S i)).asModule) = 1 := by
  have hfin : @Module.Finite k (RestrictScalars k k[G] (S i : Type u)) _ _
      (RestrictScalars.module k k[G] (S i : Type u)) :=
    @Module.Finite.trans k k[G] (S i : Type u) _ _ _ _
      (Module.restrictScalars k k[G] (S i : Type u)) _
      (IsScalarTower.restrictScalars k k[G] (S i : Type u)) _ _
  exact (@Representation.finrank_end_asModule_baseChange
    k L G (RestrictScalars k k[G] (S i : Type u)) _ _ _ _ _ _
    (RestrictScalars.module k k[G] (S i : Type u)) hfin (repOfSimple S i)).trans (hEnd i)

end FamilyBaseChange

section Nonisomorphic

variable {k L G : Type u} [Field k] [PerfectField k] [Field L] [Algebra k L]
  [Monoid G] [Finite G]
variable {I : Type u} (S : I → FGModuleCat.{u} k[G])
variable [∀ i, IsSimpleModule k[G] (S i : Type u)]

/-- A nonzero linear map between simple modules is an isomorphism. -/
theorem nonempty_linearEquiv_of_ne_zero {R M N : Type*} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] [IsSimpleModule R M] [IsSimpleModule R N]
    (f : M →ₗ[R] N) (hf : f ≠ 0) : Nonempty (M ≃ₗ[R] N) := by
  have hker : LinearMap.ker f = ⊥ := by
    rcases eq_bot_or_eq_top (LinearMap.ker f) with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hf
  have hrange : LinearMap.range f = ⊤ := by
    rcases eq_bot_or_eq_top (LinearMap.range f) with h | h
    · exact absurd (LinearMap.range_eq_bot.mp h) hf
    · exact h
  exact ⟨LinearEquiv.ofBijective f
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩⟩

omit [PerfectField k] [Finite G] in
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
    have hsi : IsSimpleModule k[G] (repOfSimple S i).asModule :=
      IsSimpleModule.congr (ofModuleAsModuleLinearEquiv (k := k) (G := G) (S i : Type u))
    have hsj : IsSimpleModule k[G] (repOfSimple S j).asModule :=
      IsSimpleModule.congr (ofModuleAsModuleLinearEquiv (k := k) (G := G) (S j : Type u))
    obtain ⟨e⟩ := @nonempty_linearEquiv_of_ne_zero k[G]
      (repOfSimple S i).asModule (repOfSimple S j).asModule _ _ _ _ _ hsi hsj
      (Representation.IntertwiningMap.equivLinearMapAsModule (repOfSimple S i)
        (repOfSimple S j) f) (by
        intro h
        apply hf
        exact (Representation.IntertwiningMap.equivLinearMapAsModule (repOfSimple S i)
          (repOfSimple S j)).map_eq_zero_iff.mp h)
    exact (hnoniso hij).false
      ((ofModuleAsModuleLinearEquiv (k := k) (G := G) (S i : Type u)).symm.trans
        (e.trans (ofModuleAsModuleLinearEquiv (k := k) (G := G) (S j : Type u))))
  have hsub : Subsingleton
      (Representation.IntertwiningMap (repOfSimple S i) (repOfSimple S j)) :=
    ⟨fun f g ↦ by rw [hzero f, hzero g]⟩
  exact Module.finrank_zero_of_subsingleton

omit [PerfectField k] in
/-- The intertwining space between two distinct base-changed simples has
dimension zero: scalar extension preserves intertwiner dimensions, and
intertwiners between distinct members of the original family vanish. -/
theorem finrank_intertwiningMap_baseChange_repOfSimple_eq_zero
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    {i j : I} (hij : i ≠ j) :
    Module.finrank L (Representation.IntertwiningMap
        (Representation.baseChange L (repOfSimple S i))
        (Representation.baseChange L (repOfSimple S j))) = 0 := by
  have _hfin_src : @Module.Finite k (RestrictScalars k k[G] (S i : Type u)) _ _
      (RestrictScalars.module k k[G] (S i : Type u)) :=
    @Module.Finite.trans k k[G] (S i : Type u) _ _ _ _
      (Module.restrictScalars k k[G] (S i : Type u)) _
      (IsScalarTower.restrictScalars k k[G] (S i : Type u)) _ _
  have hbc := @Representation.finrank_intertwiningMap_baseChange k L G
    (RestrictScalars k k[G] (S i : Type u)) (RestrictScalars k k[G] (S j : Type u))
    _ _ _ _ _ _ (RestrictScalars.module k k[G] (S i : Type u)) _
    (RestrictScalars.module k k[G] (S j : Type u))
    (repOfSimple S i) (repOfSimple S j)
    (inferInstanceAs (Module.Finite k[G]
      (Representation.ofModule (k := k) (G := G) (S i : Type u)).asModule))
  exact hbc.trans (finrank_intertwiningMap_repOfSimple_eq_zero S hnoniso hij)

omit [PerfectField k] in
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
  have hfinL : Module.Finite L (Representation.IntertwiningMap
      (Representation.baseChange L (repOfSimple S i))
      (Representation.baseChange L (repOfSimple S j))) :=
    letI : Module.Finite k (RestrictScalars k k[G] (S i : Type u)) :=
      @Module.Finite.trans k k[G] (S i : Type u) _ _ _ _
        (Module.restrictScalars k k[G] (S i : Type u)) _
        (IsScalarTower.restrictScalars k k[G] (S i : Type u)) _ _
    letI : Module.Finite k (RestrictScalars k k[G] (S j : Type u)) :=
      @Module.Finite.trans k k[G] (S j : Type u) _ _ _ _
        (Module.restrictScalars k k[G] (S j : Type u)) _
        (IsScalarTower.restrictScalars k k[G] (S j : Type u)) _ _
    letI : IsNoetherian L (L ⊗[k] RestrictScalars k k[G] (S j : Type u)) :=
      isNoetherian_of_isNoetherianRing_of_finite L _
    inferInstance
  intro f
  by_contra hf
  have hpos : 0 < Module.finrank L (Representation.IntertwiningMap
      (Representation.baseChange L (repOfSimple S i))
      (Representation.baseChange L (repOfSimple S j))) :=
    (@Module.finrank_pos_iff_exists_ne_zero L _ _ _ _ _ hfinL _ _).mpr ⟨f, hf⟩
  rw [hfin] at hpos
  exact lt_irrefl 0 hpos

omit [PerfectField k] in
/-- **Distinct members of the base-changed family stay nonisomorphic.**
Intertwiner dimensions are unchanged by scalar extension
(`Representation.finrank_intertwiningMap_baseChange`), and intertwiners
between distinct members of `S` vanish, so intertwiners between distinct
base-changed members vanish too; an isomorphism would be a nonzero
intertwiner. -/
theorem pairwise_baseChangeSimpleFamily
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1) :
    Pairwise fun i j ↦ IsEmpty
      ((baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u) ≃ₗ[L[G]]
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S j : Type u)) := by
  have hSimple : ∀ i, IsSimpleModule L[G]
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S i : Type u) :=
    fun i ↦ isSimpleModule_baseChangeSimpleFamily S hEnd i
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
  obtain ⟨y, hy⟩ := @exists_ne _
    (@IsSimpleModule.nontrivial (L[G]) _
      (baseChangeSimpleFamily (k := k) (L := L) (G := G) S j : Type u) _ _ (hSimple j))
    (0 : (baseChangeSimpleFamily (k := k) (L := L) (G := G) S j : Type u))
  have hxy : e.toLinearMap (e.symm y) = y := LinearEquiv.apply_symm_apply e y
  rw [he0, LinearMap.zero_apply] at hxy
  exact hy hxy.symm

end Nonisomorphic

section Coordinates

variable {k L G : Type u} [Field k] [PerfectField k] [Field L] [Algebra k L]
  [Monoid G] [Finite G]
variable {I : Type u} (S : I → FGModuleCat.{u} k[G])
variable [∀ i, IsSimpleModule k[G] (S i : Type u)]

/-- The group algebra of a finite monoid over a field is Artinian, being a
finite-dimensional algebra over a field. -/
local instance : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]

/-- The group algebra of a finite monoid over a field is Artinian, being a
finite-dimensional algebra over a field. -/
local instance : IsArtinianRing L[G] := IsArtinianRing.of_finite L L[G]

omit [PerfectField k] in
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
    pairwise_baseChangeSimpleFamily S hnoniso hEnd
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

omit [PerfectField k] in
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

variable {k L G : Type u} [Field k] [PerfectField k] [Field L] [Algebra k L]
  [Monoid G] [Finite G]
variable {I : Type u} (S : I → FGModuleCat.{u} k[G])
variable [∀ i, IsSimpleModule k[G] (S i : Type u)]

/-- The group algebra of a finite monoid over a field is Artinian, being a
finite-dimensional algebra over a field. -/
local instance : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]

/-- The group algebra of a finite monoid over a field is Artinian, being a
finite-dimensional algebra over a field. -/
local instance : IsArtinianRing L[G] := IsArtinianRing.of_finite L L[G]

omit [PerfectField k] in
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
      = ExactK0.of (fgModuleCatOfBaseChangeModule (k := k) (L := L) (G := G) (N₀ : Type u)) := by
    have h1 : (ExactK0.of N₀ : ExactK0 (finiteModulesExactStructure k[G]))
        = ExactK0.of (fgModuleCatOfModule (N₀ : Type u)) :=
      ExactK0.of_congr
        (ofModuleAsModuleLinearEquiv (k := k) (G := G) (N₀ : Type u)).toFGModuleCatIso.symm
    rw [h1]
    exact groupAlgebraBaseChangeK0_of_ofModule
  have hN : ((simpleClassBasis S hnoniso hexh).repr (ExactK0.of N₀)).sum
      (fun i c ↦ c • exactK0OfFamily S i) = ExactK0.of N₀ := by
    have h := (simpleClassBasis S hnoniso hexh).linearCombination_repr (ExactK0.of N₀)
    rw [Finsupp.linearCombination_apply] at h
    simpa only [simpleClassBasis_apply, ← exactK0OfFamily_apply] using h
  have _hcoe : ∀ x, (groupAlgebraBaseChangeK0 (k := k) L (G := G)).toAddMonoidHom x
      = groupAlgebraBaseChangeK0 (k := k) L (G := G) x := fun _ ↦ rfl
  conv_lhs => rw [← hclass, ← hN]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, groupAlgebraBaseChangeK0_exactK0OfFamily, exactK0OfFamily_apply]

omit [PerfectField k] in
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
          ((Representation.baseChange L
            (Representation.ofModule (k := k) (G := G) (N₀ : Type u))).asModule)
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
    exact (by decide : ¬ (1 : ℤ) ≤ 0) hmult
  refine ⟨i, ?_⟩
  by_contra hne
  have hEmpty : IsEmpty ((baseChangeSimpleFamily S i : Type u) ≃ₗ[L[G]] (T : Type u)) :=
    ⟨fun e ↦ hne ⟨e.symm⟩⟩
  have h0 := @jordanHolderCoordinate_eq_zero_of_isEmpty_linearEquiv (L[G]) _ _
    (T : Type u) _ _ (baseChangeSimpleFamily S i : Type u) _ _ _
    (isSimpleModule_baseChangeSimpleFamily S hEnd i) hEmpty
  exact hi h0

omit [PerfectField k] [Finite G] [Algebra k L] in
/-- The representation built from a submodule acts through the
group-algebra action of the group elements, seen through the restriction
of scalars. -/
theorem ofModule_submodule_apply {T : FGModuleCat.{u} L[G]} [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u)) :
    ∀ (g : G) (m : RestrictScalars k k[G] (p : Type u)),
      (Representation.ofModule (k := k) (G := G) (p : Type u)) g m
        = (MonoidAlgebra.of k G g) • (RestrictScalars.addEquiv k k[G] (p : Type u) m) := by
  intro g m
  simp only [Representation.ofModule, MonoidAlgebra.lift_symm_apply, MonoidAlgebra.of_apply]
  exact RestrictScalars.lsmul_apply_apply (R := k) (S := k[G]) (M := (p : Type u)) _ _

omit [PerfectField k] [Finite G] in
/-- The representation built from a module acts through the group-algebra
action of the group elements. -/
theorem ofModule_apply {T : FGModuleCat.{u} L[G]} :
    ∀ (g : G) (y : (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule),
      (Representation.ofModule (k := L) (G := G) (T : Type u)) g y
        = (MonoidAlgebra.of L G g) • y := by
  intro g y
  rw [← Representation.asAlgebraHom_of,
    show (MonoidAlgebra.of L G g) • y
      = ((Representation.ofModule (k := L) (G := G) (T : Type u)).asAlgebraHom
          (MonoidAlgebra.of L G g)) y from rfl]

omit [PerfectField k] [Finite G] in
/-- The inclusion of a submodule in the ambient module, viewed in the
module of the representation built from the ambient module. -/
@[expose] noncomputable def inclusionAsModule {T : FGModuleCat.{u} L[G]} [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u)) :
    RestrictScalars k k[G] (p : Type u)
      → (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule :=
  fun n ↦ (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
    (↑(RestrictScalars.addEquiv k k[G] (p : Type u) n))

omit [PerfectField k] [Finite G] [Algebra k L] in
/-- The inclusion map is additive. -/
theorem inclusionAsModule_add {T : FGModuleCat.{u} L[G]} [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u)) (a b : RestrictScalars k k[G] (p : Type u)) :
    inclusionAsModule p (a + b) = inclusionAsModule p a + inclusionAsModule p b :=
  rfl

omit [PerfectField k] [Finite G] in
/-- The `L`-action on the module of the representation built from a module
is through `algebraMap`. -/
theorem asModule_smul_eq_algebraMap_smul {T : FGModuleCat.{u} L[G]} :
    ∀ (c : L) (w : (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule),
      c • w = (algebraMap L L[G] c) • w := by
  intro c w
  apply (Representation.ofModule (k := L) (G := G) (T : Type u)).asModuleEquiv.injective
  rw [map_smul, Representation.asModuleEquiv_map_smul,
    Representation.ofModule_asAlgebraHom_apply_apply, RestrictScalars.smul_def]

omit [PerfectField k] [Finite G] in
/-- The inclusion map is compatible with the scalar action of `k`. -/
theorem inclusionAsModule_smul {T : FGModuleCat.{u} L[G]} [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u))
    (hactT : ∀ (x : k[G]) (y : (T : Type u)), x • y
      = MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L) x • y)
    [Module k (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule] :
    ∀ (a : k) (n : RestrictScalars k k[G] (p : Type u)),
      inclusionAsModule p (a • n)
        = (algebraMap L L[G] (algebraMap k L a)) • inclusionAsModule p n := by
  intro a n
  have hψ : MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L)
      (algebraMap k k[G] a) = algebraMap L L[G] (algebraMap k L a) := by
    have h := RingHom.congr_fun
      (MonoidAlgebra.mapRingHom_comp_algebraMap (M := G) (algebraMap k L : k →+* L)) a
    exact h
  change (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
      (↑(RestrictScalars.addEquiv k k[G] (p : Type u) (a • n)))
    = (algebraMap L L[G] (algebraMap k L a)) • inclusionAsModule p n
  rw [RestrictScalars.addEquiv_map_smul, Submodule.coe_smul, hactT, hψ,
    show (algebraMap L L[G] (algebraMap k L a)) • inclusionAsModule p n
      = ((Representation.ofModule (k := L) (G := G) (T : Type u)).asAlgebraHom
          (algebraMap L L[G] (algebraMap k L a)))
        ((RestrictScalars.addEquiv L L[G] (T : Type u)).symm
          (↑(RestrictScalars.addEquiv k k[G] (p : Type u) n))) from rfl,
    Representation.ofModule_asAlgebraHom_apply_apply, AddEquiv.apply_symm_apply]

omit [PerfectField k] [Finite G] in
/-- The inclusion map is compatible with the group action. -/
theorem inclusionAsModule_rep {T : FGModuleCat.{u} L[G]} [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u))
    (hactT : ∀ (x : k[G]) (y : (T : Type u)), x • y
      = MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L) x • y) :
    ∀ (g : G) (n : RestrictScalars k k[G] (p : Type u)),
      inclusionAsModule p ((Representation.ofModule (k := k) (G := G) (p : Type u)) g n)
        = (MonoidAlgebra.of L G g) • inclusionAsModule p n := by
  intro g n
  have hof : MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L)
      (MonoidAlgebra.of k G g) = MonoidAlgebra.of L G g := by
    simp [MonoidAlgebra.of_apply]
  change (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
      (↑(RestrictScalars.addEquiv k k[G] (p : Type u)
        ((Representation.ofModule (k := k) (G := G) (p : Type u)) g n)))
    = (MonoidAlgebra.of L G g) • inclusionAsModule p n
  rw [ofModule_submodule_apply p]
  change (RestrictScalars.addEquiv L L[G] (T : Type u)).symm
      ((MonoidAlgebra.of k G g) • ↑(RestrictScalars.addEquiv k k[G] (p : Type u) n))
    = (MonoidAlgebra.of L G g) • inclusionAsModule p n
  rw [hactT, hof,
    show (MonoidAlgebra.of L G g) • inclusionAsModule p n
      = ((Representation.ofModule (k := L) (G := G) (T : Type u)).asAlgebraHom
          (MonoidAlgebra.of L G g))
        ((RestrictScalars.addEquiv L L[G] (T : Type u)).symm
          (↑(RestrictScalars.addEquiv k k[G] (p : Type u) n))) from rfl,
    Representation.ofModule_asAlgebraHom_apply_apply, AddEquiv.apply_symm_apply]

omit [PerfectField k] [Finite G] in
/-- The evaluation pairing of a submodule: scalars in `L` against vectors
of the submodule, evaluated in the ambient module. It is `k`-bilinear in
the scalar and the vector. -/
noncomputable def evaluationPairing {T : FGModuleCat.{u} L[G]} [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u))
    (hactT : ∀ (x : k[G]) (y : (T : Type u)), x • y
      = MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L) x • y)
    [Module k (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule]
    (hactK : ∀ (a : k)
      (z : (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule),
      a • z = (algebraMap L L[G] (algebraMap k L a)) • z) :
    L →ₗ[k] (RestrictScalars k k[G] (p : Type u)
      →ₗ[k] (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule) :=
  { toFun := fun l ↦
      { toFun := fun n ↦ l • inclusionAsModule p n,
        map_add' := fun a b ↦ by
          show l • inclusionAsModule p (a + b)
            = l • inclusionAsModule p a + l • inclusionAsModule p b
          rw [inclusionAsModule_add, smul_add],
        map_smul' := fun a n ↦ by
          change l • inclusionAsModule p (a • n) = a • (l • inclusionAsModule p n)
          rw [inclusionAsModule_smul p hactT, hactK]
          simp only [asModule_smul_eq_algebraMap_smul]
          rw [← mul_smul, ← mul_smul, Algebra.commutes] },
    map_add' := fun l₁ l₂ ↦ by
      ext n
      change (l₁ + l₂) • inclusionAsModule p n
        = l₁ • inclusionAsModule p n + l₂ • inclusionAsModule p n
      rw [add_smul],
    map_smul' := fun a l ↦ by
      ext n
      rw [LinearMap.smul_apply]
      change (a • l) • inclusionAsModule p n = a • (l • inclusionAsModule p n)
      rw [Algebra.smul_def, hactK]
      simp only [asModule_smul_eq_algebraMap_smul]
      rw [map_mul, mul_smul] }

omit [PerfectField k] [Finite G] in
/-- The evaluation map is `L`-linear in the tensor factor. -/
theorem lift_evaluationPairing_smul {T : FGModuleCat.{u} L[G]} [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u))
    (hactT : ∀ (x : k[G]) (y : (T : Type u)), x • y
      = MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L) x • y)
    [Module k (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule]
    (hactK : ∀ (a : k)
      (z : (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule),
      a • z = (algebraMap L L[G] (algebraMap k L a)) • z) :
    ∀ (c : L) (x : L ⊗[k] RestrictScalars k k[G] (p : Type u)),
      (TensorProduct.lift (evaluationPairing p hactT hactK)) (c • x)
        = c • (TensorProduct.lift (evaluationPairing p hactT hactK)) x := by
  intro c x
  induction x using TensorProduct.inductionOn with
  | tmul l n =>
    change (TensorProduct.lift (evaluationPairing p hactT hactK)) ((c * l) ⊗ₜ[k] n)
        = c • (TensorProduct.lift (evaluationPairing p hactT hactK)) (l ⊗ₜ[k] n)
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change (c * l) • inclusionAsModule p n = c • (l • inclusionAsModule p n)
    simp only [asModule_smul_eq_algebraMap_smul]
    rw [map_mul, mul_smul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

omit [PerfectField k] [Finite G] in
/-- The evaluation map of a submodule, as an `L`-linear map out of the
scalar extension of the submodule. -/
noncomputable def evaluationMap {T : FGModuleCat.{u} L[G]} [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u))
    (hactT : ∀ (x : k[G]) (y : (T : Type u)), x • y
      = MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L) x • y)
    [Module k (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule]
    (hactK : ∀ (a : k)
      (z : (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule),
      a • z = (algebraMap L L[G] (algebraMap k L a)) • z) :
    (L ⊗[k] RestrictScalars k k[G] (p : Type u))
      →ₗ[L] (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule :=
  { toFun := TensorProduct.lift (evaluationPairing p hactT hactK),
    map_add' := (TensorProduct.lift (evaluationPairing p hactT hactK)).map_add',
    map_smul' := lift_evaluationPairing_smul p hactT hactK }

omit [PerfectField k] [Finite G] in
/-- The evaluation map intertwines the scalar extension of the submodule's
representation with the ambient representation. -/
theorem lift_evaluationPairing_intertwines {T : FGModuleCat.{u} L[G]}
    [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u))
    (hactT : ∀ (x : k[G]) (y : (T : Type u)), x • y
      = MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L) x • y)
    [Module k (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule]
    (hactK : ∀ (a : k)
      (z : (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule),
      a • z = (algebraMap L L[G] (algebraMap k L a)) • z) :
    ∀ (g : G) (x : L ⊗[k] RestrictScalars k k[G] (p : Type u)),
      (TensorProduct.lift (evaluationPairing p hactT hactK))
          ((Representation.baseChange L
            (Representation.ofModule (k := k) (G := G) (p : Type u))) g x)
        = (Representation.ofModule (k := L) (G := G) (T : Type u)) g
          ((TensorProduct.lift (evaluationPairing p hactT hactK)) x) := by
  intro g x
  induction x using TensorProduct.inductionOn with
  | tmul l n =>
    rw [Representation.baseChange_apply, LinearMap.baseChange_tmul,
      TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    change l • inclusionAsModule p
          ((Representation.ofModule (k := k) (G := G) (p : Type u)) g n)
        = (Representation.ofModule (k := L) (G := G) (T : Type u)) g
          (l • inclusionAsModule p n)
    rw [inclusionAsModule_rep p hactT, ofModule_apply]
    simp only [asModule_smul_eq_algebraMap_smul]
    rw [← mul_smul, ← mul_smul, Algebra.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]; exact (map_add
      ((Representation.ofModule (k := L) (G := G) (T : Type u)) g)
      ((TensorProduct.lift (evaluationPairing p hactT hactK)) x)
      ((TensorProduct.lift (evaluationPairing p hactT hactK)) y)).symm

omit [PerfectField k] [Finite G] in
/-- The evaluation map as a morphism of `L[G]`-modules, through the
intertwining-map correspondence. -/
noncomputable def evaluationIntertwiner {T : FGModuleCat.{u} L[G]} [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u))
    (hactT : ∀ (x : k[G]) (y : (T : Type u)), x • y
      = MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L) x • y)
    [Module k (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule]
    (hactK : ∀ (a : k)
      (z : (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule),
      a • z = (algebraMap L L[G] (algebraMap k L a)) • z) :
    (Representation.baseChange L
        (Representation.ofModule (k := k) (G := G) (p : Type u))).asModule
      →ₗ[L[G]] (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule
    (Representation.baseChange L (Representation.ofModule (k := k) (G := G) (p : Type u)))
    (Representation.ofModule (k := L) (G := G) (T : Type u))
    ((evaluationMap p hactT hactK).intertwiningMap_of_isIntertwiningMap
      (Representation.baseChange L (Representation.ofModule (k := k) (G := G) (p : Type u)))
      (Representation.ofModule (k := L) (G := G) (T : Type u))
      (lift_evaluationPairing_intertwines p hactT hactK))

omit [PerfectField k] [Finite G] in
/-- The evaluation map onto a simple module is surjective: its range is a
submodule of a simple module, and it contains the prescribed nonzero
vector `t` of the submodule, so it is not the zero submodule. -/
theorem range_evaluationIntertwiner_eq_top {T : FGModuleCat.{u} L[G]}
    (hT : IsSimpleModule L[G] (T : Type u))
    [Module k[G] (T : Type u)]
    (p : Submodule k[G] (T : Type u))
    (hactT : ∀ (x : k[G]) (y : (T : Type u)), x • y
      = MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L) x • y)
    [Module k (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule]
    (hactK : ∀ (a : k)
      (z : (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule),
      a • z = (algebraMap L L[G] (algebraMap k L a)) • z)
    {t : (T : Type u)} (ht : t ≠ 0) (htm : t ∈ p) :
    LinearMap.range (evaluationIntertwiner p hactT hactK) = ⊤ := by
  have hSimpleσ : IsSimpleModule L[G]
      (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule :=
    IsSimpleModule.congr (ofModuleAsModuleLinearEquiv (k := L) (G := G) (T : Type u))
  rcases @eq_bot_or_eq_top _ _ _ hSimpleσ.toIsSimpleOrder
      (LinearMap.range (evaluationIntertwiner p hactT hactK)) with h | h
  · exfalso
    have htmem : ((t : (T : Type u)) :
        (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule)
        ∈ LinearMap.range (evaluationIntertwiner p hactT hactK) := by
      refine ⟨(1 : L) ⊗ₜ[k] (((RestrictScalars.addEquiv k k[G] (p : Type u)).symm ⟨t, htm⟩) :
        RestrictScalars k k[G] (p : Type u)), ?_⟩
      change (TensorProduct.lift (evaluationPairing p hactT hactK)) ((1 : L) ⊗ₜ[k]
        (((RestrictScalars.addEquiv k k[G] (p : Type u)).symm ⟨t, htm⟩) :
        RestrictScalars k k[G] (p : Type u))) = t
      rw [TensorProduct.lift.tmul]
      change (1 : L) • inclusionAsModule p
          (((RestrictScalars.addEquiv k k[G] (p : Type u)).symm ⟨t, htm⟩) :
          RestrictScalars k k[G] (p : Type u)) = t
      rw [one_smul]
      rfl
    obtain ⟨w, hw⟩ := htmem
    have hΦ0 : evaluationIntertwiner p hactT hactK = 0 := LinearMap.range_eq_bot.mp h
    rw [hΦ0] at hw
    exact ht (show @Eq (Representation.ofModule (k := L) (G := G)
      (T : Type u)).asModule ((t : ↥T) : (Representation.ofModule (k := L)
      (G := G) (T : Type u)).asModule) 0 from by simpa using hw.symm)
  · exact h

omit [PerfectField k] [Finite G] in
/-- **Every simple `L[G]`-module receives a surjection from a scalar
extension of a `k[G]`-module** (auxiliary form, with the two restricted
actions and their defining identities as hypotheses): the scalar extension
of the cyclic `k[G]`-submodule generated by any nonzero vector, where
`k[G]` acts on the `L[G]`-module by restriction along `k[G] → L[G]`,
surjects onto it by evaluation. -/
theorem exists_baseChange_surjective_of_isSimpleModule_aux
    {T : FGModuleCat.{u} L[G]} (hT : IsSimpleModule L[G] (T : Type u))
    [Module k[G] (T : Type u)]
    (hactT : ∀ (x : k[G]) (y : (T : Type u)), x • y
      = MonoidAlgebra.mapRingHom G (algebraMap k L : k →+* L) x • y)
    [Module k (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule]
    (hactK : ∀ (a : k)
      (z : (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule),
      a • z = (algebraMap L L[G] (algebraMap k L a)) • z) :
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
  have hrange : LinearMap.range (evaluationIntertwiner p hactT hactK) = ⊤ :=
    range_evaluationIntertwiner_eq_top hT p hactT hactK ht
      (hp ▸ Submodule.mem_span_singleton_self t)
  have hΦsurj : Function.Surjective
      ((ofModuleAsModuleLinearEquiv (k := L) (G := G) (T : Type u)).toLinearMap.comp
        (evaluationIntertwiner p hactT hactK)) :=
    (ofModuleAsModuleLinearEquiv (k := L) (G := G) (T : Type u)).surjective.comp
      (LinearMap.range_eq_top.mp hrange)
  exact ⟨letI : Module.Finite k[G] (p : Type u) := hfin
    FGModuleCat.of k[G] (p : Type u),
    (ofModuleAsModuleLinearEquiv (k := L) (G := G) (T : Type u)).toLinearMap.comp
      (evaluationIntertwiner p hactT hactK), hΦsurj⟩

omit [PerfectField k] [Finite G] in
/-- **Every simple `L[G]`-module receives a surjection from a scalar
extension of a `k[G]`-module**: this is the auxiliary statement above for
the two restricted actions, along `k[G] →+* L[G]` and along `k →+* L[G]`,
whose action identities hold by definition. -/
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
  letI : Module k (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule :=
    Module.compHom (Representation.ofModule (k := L) (G := G) (T : Type u)).asModule
      ((algebraMap L L[G] : L →+* L[G]).comp (algebraMap k L : k →+* L))
  exists_baseChange_surjective_of_isSimpleModule_aux hT (fun _x _y ↦ rfl) (fun _a _z ↦ rfl)


omit [PerfectField k] in
/-- **Scalar extension preserves exhaustive simple families**: the scalar
extension of an exhaustive Schurian simple family over a perfect field is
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

omit [PerfectField k] in
/-- **The §2.3 bijection over the algebraic closure**: the scalar extension
of an exhaustive Schurian simple family over a perfect field `k` to the
algebraic closure of `k` is again an exhaustive simple family, hence (with
simplicity, pairwise nonisomorphism and coordinate preservation) the two
families have the same simple-class coordinates. -/
theorem isExhaustiveSimpleFamily_baseChangeSimpleFamily_algebraicClosure
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hexh : IsExhaustiveSimpleFamily S)
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1) :
    IsExhaustiveSimpleFamily
      (baseChangeSimpleFamily (L := AlgebraicClosure k) S) :=
  letI : IsArtinianRing (AlgebraicClosure k)[G] :=
    IsArtinianRing.of_finite (AlgebraicClosure k) ((AlgebraicClosure k)[G])
  isExhaustiveSimpleFamily_baseChangeSimpleFamily S hnoniso hexh hEnd

/-- **The simple-class basis over the algebraic closure**: under the same
hypotheses, the base-changed family is a basis of the Grothendieck group
over the algebraic closure, indexed by the same set as the original
family. -/
noncomputable def simpleClassBasis_baseChangeSimpleFamily_algebraicClosure
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hexh : IsExhaustiveSimpleFamily S)
    (hEnd : ∀ i, Module.finrank k (Module.End k[G] (repOfSimple S i).asModule) = 1) :
    Module.Basis I ℤ (ExactK0 (finiteModulesExactStructure (AlgebraicClosure k)[G])) := by
  haveI : IsArtinianRing (AlgebraicClosure k)[G] :=
    IsArtinianRing.of_finite (AlgebraicClosure k) ((AlgebraicClosure k)[G])
  haveI : ∀ i, IsSimpleModule (AlgebraicClosure k)[G]
      (baseChangeSimpleFamily (L := AlgebraicClosure k) S i : Type u) :=
    fun i ↦ isSimpleModule_baseChangeSimpleFamily (L := AlgebraicClosure k) S hEnd i
  exact simpleClassBasis (baseChangeSimpleFamily (L := AlgebraicClosure k) S)
    (pairwise_baseChangeSimpleFamily (L := AlgebraicClosure k) S hnoniso hEnd)
    (isExhaustiveSimpleFamily_baseChangeSimpleFamily_algebraicClosure S hnoniso hexh hEnd)

end Exhaustive

end TauCeti
