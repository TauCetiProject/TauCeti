/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenHom

/-!
# Chains of modifications of vector bundles

Let `U₀, …, U_{k-1}` be open subschemes of a scheme `X`. A chain of modifications of rank `n` is a
diagram

`E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k`

of vector bundles of rank `n` on `X` in which `E_j ⤳ E_{j + 1}` is an isomorphism over `U_j`. In the
applications `X` is the product of a curve with a test scheme, and `U_j` is the complement of the
graphs of some points of the curve.

This file defines the category of chains, the restriction of the modifications to smaller opens and
the pullback of chains along a morphism of schemes, with the natural isomorphisms relating them.
A morphism of chains is determined by its value on any one of the bundles as soon as restriction to
every `U_j` is faithful.

For lattices in a vector space, chains of modifications along ideals are the subject of
`TauCeti/Algebra/Module/Submodule/Modification/Chain.lean`.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain`: chains of modifications of rank `n`;
* `TauCeti.AlgebraicGeometry.ModificationChain.hom_ext_of_app`: morphisms of chains are determined
  by their value on any one of the bundles;
* `TauCeti.AlgebraicGeometry.ModificationChain.lift`: functors into the category of chains;
* `TauCeti.AlgebraicGeometry.ModificationChain.globalModification`: a modification defined on all of
  `X`, as an isomorphism of bundles;
* `TauCeti.AlgebraicGeometry.ModificationChain.tail`: removal of the first bundle of a chain;
* `TauCeti.AlgebraicGeometry.ModificationChain.const`: the constant chain of a bundle, and
  `TauCeti.AlgebraicGeometry.ModificationChain.exists_const_iso_of_modification_eq_map`: chains
  whose modifications are restrictions of isomorphisms of bundles are constant;
* `TauCeti.AlgebraicGeometry.ModificationChain.isEquivalence_bundleFunctor_of_eq_top`: if the
  modifications are defined on all of `X`, a chain is determined by any one of its bundles;
* `TauCeti.AlgebraicGeometry.ModificationChain.restrict`: restriction to smaller opens;
* `TauCeti.AlgebraicGeometry.ModificationChain.pullback`: pullback along a morphism of schemes,
  which takes constant chains to constant chains
  (`TauCeti.AlgebraicGeometry.ModificationChain.constPullbackOfCommSq`);
* `TauCeti.AlgebraicGeometry.ModificationChain.pullbackId`,
  `TauCeti.AlgebraicGeometry.ModificationChain.pullbackComp`,
  `TauCeti.AlgebraicGeometry.ModificationChain.pullbackCongr`: compatibility with identities,
  composites and equality of morphisms;
* `TauCeti.AlgebraicGeometry.ModificationChain.pullbackIsoRestrictOfEq`,
  `TauCeti.AlgebraicGeometry.ModificationChain.pullbackCompIsoOfEq`: the same for a morphism only
  propositionally equal to the identity or to a composite;
* `TauCeti.AlgebraicGeometry.ModificationChain.restrictEquivalence`: replacing the opens `U_j` by
  equal ones;
* `TauCeti.AlgebraicGeometry.ModificationChain.pullbackEquivOfIso`: pullback along an isomorphism of
  schemes is an equivalence, with unit and counit given by
  `TauCeti.AlgebraicGeometry.ModificationChain.pullbackCompIsoId`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 1.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.Hom
open Scheme.Opens (ι)

universe u

noncomputable section

variable {X Y Z : Scheme.{u}} {n k : ℕ}

/-- A **chain of modifications** of rank `n` vector bundles on `X`, along open subschemes
`U₀, …, U_{k-1}`: finite locally free sheaves `E₀, …, E_k` of constant rank `n`, together with
isomorphisms `E_j|_{U_j} ≅ E_{j + 1}|_{U_j}`. Nothing is required of the opens; when `U_j` is the
complement of a relative effective Cartier divisor, `E_{j + 1}` is a modification of `E_j` along
that divisor. -/
structure ModificationChain (n : ℕ) {k : ℕ} (U : Fin k → X.Opens) where
  /-- The bundles `E₀, …, E_k`. -/
  bundle : Fin (k + 1) → FixedRank X n
  /-- The modification `E_j|_{U_j} ≅ E_{j + 1}|_{U_j}`. -/
  modification (j : Fin k) : (pullback (ι (U j))).obj (bundle j.castSucc).obj ≅
    (pullback (ι (U j))).obj (bundle j.succ).obj

namespace ModificationChain

variable {U V : Fin k → X.Opens}

/-- A morphism of chains of modifications is a family of morphisms of the bundles commuting with the
modifications. -/
@[ext]
structure Hom (C D : ModificationChain n U) where
  /-- The morphism of the `j`-th bundles. -/
  app (j : Fin (k + 1)) : (C.bundle j).obj ⟶ (D.bundle j).obj
  /-- The morphisms of bundles commute with the modifications. -/
  comm (j : Fin k) :
    (C.modification j).hom ≫ (pullback (ι (U j))).map (app j.succ) =
      (pullback (ι (U j))).map (app j.castSucc) ≫ (D.modification j).hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

instance : Category (ModificationChain n U) where
  Hom := Hom
  id C := { app j := 𝟙 (C.bundle j).obj }
  comp f g := { app j := f.app j ≫ g.app j }

@[simp] lemma id_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    Hom.app (𝟙 C) j = 𝟙 (C.bundle j).obj := (rfl)

@[simp, reassoc] lemma comp_app {C D E : ModificationChain n U} (f : C ⟶ D) (g : D ⟶ E)
    (j : Fin (k + 1)) : Hom.app (f ≫ g) j = f.app j ≫ g.app j := (rfl)

@[ext] lemma hom_ext {C D : ModificationChain n U} {f g : C ⟶ D} (h : ∀ j, f.app j = g.app j) :
    f = g :=
  Hom.ext (funext h)

/-- Isomorphisms of the bundles which commute with the modifications give an isomorphism of
chains. -/
@[expose, simps]
def isoMk {C D : ModificationChain n U} (e : ∀ j, (C.bundle j).obj ≅ (D.bundle j).obj)
    (h : ∀ j, (C.modification j).hom ≫ (pullback (ι (U j))).map (e j.succ).hom =
      (pullback (ι (U j))).map (e j.castSucc).hom ≫ (D.modification j).hom := by cat_disch) :
    C ≅ D where
  hom := { app j := (e j).hom, comm := h }
  inv := {
    app j := (e j).inv
    comm j := by
      rw [← cancel_mono ((pullback (ι (U j))).map (e j.succ).hom), Category.assoc, Category.assoc,
        h j, ← Functor.map_comp, ← Functor.map_comp_assoc]
      simp }

/-- Two chains with the same bundles and the same modifications are isomorphic, by the identities of
the bundles. -/
@[expose]
def isoOfModificationEq (B : Fin (k + 1) → FixedRank X n)
    (m m' : ∀ j : Fin k, (pullback (ι (U j))).obj (B j.castSucc).obj ≅
      (pullback (ι (U j))).obj (B j.succ).obj) (h : ∀ j, (m j).hom = (m' j).hom) :
    (⟨B, m⟩ : ModificationChain n U) ≅ ⟨B, m'⟩ :=
  isoMk (fun j ↦ Iso.refl (B j).obj) fun j ↦ by simp [h j]

@[simp] lemma isoOfModificationEq_hom_app (B : Fin (k + 1) → FixedRank X n)
    (m m' : ∀ j : Fin k, (pullback (ι (U j))).obj (B j.castSucc).obj ≅
      (pullback (ι (U j))).obj (B j.succ).obj) (h : ∀ j, (m j).hom = (m' j).hom) (j : Fin (k + 1)) :
    (isoOfModificationEq (U := U) B m m' h).hom.app j = 𝟙 (B j).obj := (rfl)

@[simp] lemma isoOfModificationEq_inv_app (B : Fin (k + 1) → FixedRank X n)
    (m m' : ∀ j : Fin k, (pullback (ι (U j))).obj (B j.castSucc).obj ≅
      (pullback (ι (U j))).obj (B j.succ).obj) (h : ∀ j, (m j).hom = (m' j).hom) (j : Fin (k + 1)) :
    (isoOfModificationEq (U := U) B m m' h).inv.app j = 𝟙 (B j).obj := (rfl)

variable (n U) in
/-- The functor sending a chain of modifications to its `j`-th bundle. -/
@[expose, simps]
def bundleFunctor (j : Fin (k + 1)) : ModificationChain n U ⥤ FixedRank X n where
  obj C := C.bundle j
  map f := ObjectProperty.homMk (f.app j)

instance {C D : ModificationChain n U} (f : C ⟶ D) [IsIso f] (j : Fin (k + 1)) :
    IsIso (f.app j) :=
  inferInstanceAs (IsIso ((bundleFunctor n U j ⋙ ObjectProperty.ι _).map f))

/-- **A morphism of chains is determined by its value on any one of the bundles** when restriction
to each of the opens `U_j` is faithful, for instance when each `U_j` is the complement of an
effective Cartier divisor. -/
theorem hom_ext_of_app {C D : ModificationChain n U}
    (hU : ∀ j, (pullback (ι (U j))).Faithful) {f g : C ⟶ D} (i : Fin (k + 1))
    (h : f.app i = g.app i) : f = g := by
  have step (j : Fin k) : f.app j.castSucc = g.app j.castSucc ↔ f.app j.succ = g.app j.succ := by
    rw [← (hU j).map_injective.eq_iff, ← (hU j).map_injective.eq_iff,
      ← cancel_mono (D.modification j).hom, ← f.comm, ← g.comm, cancel_epi]
  have aux (j : Fin (k + 1)) : f.app j = g.app j ↔ f.app 0 = g.app 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j hj => rw [← step, hj]
  exact hom_ext fun j ↦ (aux j).mpr ((aux i).mp h)

section Lift

variable {C : Type*} [Category* C]

/-- **Functors into chains of modifications.** A family of functors `B₀, …, B_k` to vector bundles
of rank `n`, with natural isomorphisms `B_j|_{U_j} ≅ B_{j + 1}|_{U_j}`, gives a functor to chains.
-/
@[expose, simps]
def lift (B : Fin (k + 1) → C ⥤ FixedRank X n)
    (μ : ∀ j : Fin k, B j.castSucc ⋙ FixedRank.toFiniteLocallyFree X n ⋙
        FiniteLocallyFreeSheaf.pullback (ι (U j)) ≅
      B j.succ ⋙ FixedRank.toFiniteLocallyFree X n ⋙ FiniteLocallyFreeSheaf.pullback (ι (U j))) :
    C ⥤ ModificationChain n U where
  obj A := { bundle j := (B j).obj A, modification j := (μ j).app A }
  map g := { app j := ((B j).map g).hom, comm j := ((μ j).hom.naturality g).symm }

variable (n U) in
/-- The `j`-th modification of a chain, as a natural isomorphism. -/
@[expose, simps!]
def modificationIso (j : Fin k) :
    bundleFunctor n U j.castSucc ⋙ FixedRank.toFiniteLocallyFree X n ⋙
        FiniteLocallyFreeSheaf.pullback (ι (U j)) ≅
      bundleFunctor n U j.succ ⋙ FixedRank.toFiniteLocallyFree X n ⋙
        FiniteLocallyFreeSheaf.pullback (ι (U j)) :=
  NatIso.ofComponents (fun C ↦ C.modification j) fun f ↦ (f.comm j).symm

end Lift

variable (n) in
/-- The functor removing the first bundle of a chain: it sends `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{k + 1}` to
`E₁ ⤳ ⋯ ⤳ E_{k + 1}`. -/
@[expose, simps]
def tail (U : Fin (k + 1) → X.Opens) :
    ModificationChain n U ⥤ ModificationChain n (Fin.tail U) where
  obj C := { bundle j := C.bundle j.succ, modification j := C.modification j.succ }
  map f := { app j := f.app j.succ, comm j := f.comm j.succ }

variable (n U) in
/-- The functor sending a vector bundle `E` of rank `n` to the constant chain `E ⤳ E ⤳ ⋯ ⤳ E`, all
of whose modifications are the identity. -/
@[expose, simps]
def const : FixedRank X n ⥤ ModificationChain n U where
  obj E := { bundle _ := E, modification _ := Iso.refl _ }
  map f := { app _ := f.hom }

/-- If restriction to each of the opens `U_j` is faithful, every morphism of constant chains comes
from a morphism of bundles. -/
theorem full_const (hU : ∀ j, (pullback (ι (U j))).Faithful) : (const n U).Full where
  -- All components of the image of a morphism `φ` of bundles are `φ`, by definition.
  map_surjective f :=
    ⟨ObjectProperty.homMk (f.app 0), hom_ext_of_app hU 0 rfl⟩

/-- A morphism of constant chains has the same value on all the bundles when restriction to each of
the opens `U_j` is faithful. -/
theorem app_eq_app_of_const (hU : ∀ j, (pullback (ι (U j))).Faithful) {E F : FixedRank X n}
    (f : (const n U).obj E ⟶ (const n U).obj F) (i j : Fin (k + 1)) :
    (f.app i : E.obj ⟶ F.obj) = f.app j := by
  obtain ⟨φ, rfl⟩ := (full_const hU).map_surjective f
  -- All components of `(const n U).map φ` are the morphism underlying `φ`, by definition.
  rfl

section GlobalModification

variable (C : ModificationChain n U) (j : Fin k) (hU : U j = ⊤)

/-- A modification `E_j ⤳ E_{j + 1}` that is defined on all of `X` is an isomorphism of the bundles
`E_j` and `E_{j + 1}`. -/
def globalModification : (C.bundle j.castSucc).obj ≅ (C.bundle j.succ).obj :=
  haveI := isEquivalence_pullback_ι_of_eq_top hU
  (FiniteLocallyFreeSheaf.pullback (ι (U j))).preimageIso (C.modification j)

@[simp] lemma pullback_map_globalModification_hom :
    (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (C.globalModification j hU).hom =
      (C.modification j).hom :=
  haveI := isEquivalence_pullback_ι_of_eq_top hU
  Functor.map_preimage _ _

@[simp] lemma pullback_map_globalModification_inv :
    (FiniteLocallyFreeSheaf.pullback (ι (U j))).map (C.globalModification j hU).inv =
      (C.modification j).inv :=
  haveI := isEquivalence_pullback_ι_of_eq_top hU
  Functor.map_preimage _ _

/-- A triangle containing a modification `E_j ⤳ E_{j + 1}` that is defined on all of `X` commutes if
and only if it commutes on the open where the chain defines the modification. -/
lemma globalModification_hom_comp_eq_iff {F : FiniteLocallyFreeSheaf X}
    {u : (C.bundle j.succ).obj ⟶ F} {v : (C.bundle j.castSucc).obj ⟶ F} :
    (C.globalModification j hU).hom ≫ u = v ↔
      (C.modification j).hom ≫ (FiniteLocallyFreeSheaf.pullback (ι (U j))).map u =
        (FiniteLocallyFreeSheaf.pullback (ι (U j))).map v := by
  have := isEquivalence_pullback_ι_of_eq_top hU
  rw [← Functor.map_injective_iff (FiniteLocallyFreeSheaf.pullback (ι (U j))), Functor.map_comp,
    pullback_map_globalModification_hom]

variable {C} in
/-- Morphisms of chains commute with the modifications that are defined on all of `X`. -/
@[reassoc]
lemma globalModification_hom_naturality {D : ModificationChain n U} (f : C ⟶ D) :
    (C.globalModification j hU).hom ≫ f.app j.succ =
      f.app j.castSucc ≫ (D.globalModification j hU).hom := by
  rw [globalModification_hom_comp_eq_iff]
  simp

end GlobalModification

/-- **Chains of isomorphisms are constant.** If every modification of a chain is the restriction of
an isomorphism of bundles on `X`, the chain is isomorphic to the constant chain of its last bundle,
by an isomorphism which is the identity on the last bundle. -/
theorem exists_const_iso_of_modification_eq_map (C : ModificationChain n U)
    (φ : ∀ j : Fin k, (C.bundle j.castSucc).obj ≅ (C.bundle j.succ).obj)
    (hφ : ∀ j, (C.modification j).hom = (pullback (ι (U j))).map (φ j).hom) :
    ∃ e : (const n U).obj (C.bundle (Fin.last k)) ≅ C, e.hom.app (Fin.last k) = 𝟙 _ := by
  obtain ⟨e, he, he'⟩ : ∃ e : ∀ j, (C.bundle (Fin.last k)).obj ≅ (C.bundle j).obj,
      e (Fin.last k) = Iso.refl _ ∧ ∀ j : Fin k, e j.castSucc = e j.succ ≪≫ (φ j).symm :=
    ⟨Fin.reverseInduction (Iso.refl _) fun j e ↦ e ≪≫ (φ j).symm, by simp, by simp⟩
  have h (j : Fin k) : (pullback (ι (U j))).map (e j.succ).hom =
      (pullback (ι (U j))).map (e j.castSucc).hom ≫ (C.modification j).hom := by
    rw [hφ, he', ← Functor.map_comp]
    simp
  -- The modifications of the constant chain are identities by definition.
  exact ⟨isoMk e fun j ↦ (Category.id_comp _).trans (h j), congrArg Iso.hom he⟩

/-- If the modifications of a chain are defined on all of `X`, the chain is isomorphic to the
constant chain of its last bundle, by an isomorphism which is the identity on the last bundle. -/
theorem exists_const_iso_of_eq_top (hU : ∀ j, U j = ⊤) (C : ModificationChain n U) :
    ∃ e : (const n U).obj (C.bundle (Fin.last k)) ≅ C, e.hom.app (Fin.last k) = 𝟙 _ :=
  C.exists_const_iso_of_modification_eq_map (fun j ↦ C.globalModification j (hU j)) (by simp)

section EqTop

variable (hU : ∀ j, U j = ⊤)

include hU

/-- If the modifications are defined on all of `X`, a chain is the same as a vector bundle: the
functor sending a bundle to its constant chain is an equivalence. -/
theorem isEquivalence_const_of_eq_top : (const n U).IsEquivalence where
  -- All bundles of the constant chain of `E` are `E`, by definition.
  faithful := ⟨fun h ↦ ObjectProperty.hom_ext _ congr(($h).app 0)⟩
  full := full_const fun j ↦
    have := isEquivalence_pullback_ι_of_eq_top (hU j)
    inferInstance
  essSurj := ⟨fun C ↦ ⟨_, ⟨(C.exists_const_iso_of_eq_top hU).choose⟩⟩⟩

/-- If the modifications are defined on all of `X`, the functor sending a chain to its `i`-th bundle
is an equivalence. -/
theorem isEquivalence_bundleFunctor_of_eq_top (i : Fin (k + 1)) :
    (bundleFunctor n U i).IsEquivalence :=
  have := isEquivalence_const_of_eq_top (n := n) hU
  -- The `i`-th bundle of the constant chain of `E` is `E`, by definition.
  have : (const n U ⋙ bundleFunctor n U i).IsEquivalence :=
    inferInstanceAs (𝟭 (FixedRank X n)).IsEquivalence
  Functor.isEquivalence_of_comp_left (const n U) _

/-- If the modifications are defined on all of `X`, every morphism of the `i`-th bundles extends to
a morphism of chains. It is unique by `hom_ext_of_app`. -/
theorem exists_hom_app_eq_of_eq_top {C D : ModificationChain n U} (i : Fin (k + 1))
    (g : (C.bundle i).obj ⟶ (D.bundle i).obj) : ∃ u : C ⟶ D, u.app i = g :=
  have := isEquivalence_bundleFunctor_of_eq_top (n := n) hU i
  have ⟨u, hu⟩ := (bundleFunctor n U i).map_surjective (ObjectProperty.homMk g)
  -- The morphism underlying `(bundleFunctor n U i).map u` is `u.app i`, by definition.
  ⟨u, congr(($hu).hom)⟩

/-- If the modifications are defined on all of `X`, every isomorphism of the `i`-th bundles extends
to an isomorphism of chains. It is unique by `hom_ext_of_app`. -/
theorem exists_iso_hom_app_eq_of_eq_top {C D : ModificationChain n U} (i : Fin (k + 1))
    (g : (C.bundle i).obj ≅ (D.bundle i).obj) : ∃ u : C ≅ D, u.hom.app i = g.hom := by
  have := isEquivalence_bundleFunctor_of_eq_top (n := n) hU i
  let g' : (bundleFunctor n U i).obj C ≅ (bundleFunctor n U i).obj D := ObjectProperty.isoMk _ g
  -- The morphism underlying `(bundleFunctor n U i).map u` is `u.app i`, by definition.
  exact ⟨(bundleFunctor n U i).preimageIso g',
    congr(($((bundleFunctor n U i).map_preimage g'.hom)).hom)⟩

end EqTop

variable (n U) in
/-- The trivial chain: every bundle is `𝒪_X^n` and every modification is the identity. -/
@[expose, simps]
def trivial : ModificationChain n U where
  bundle _ := FixedRank.free X n
  modification _ := Iso.refl _

/-- The modifications of the trivial chain are identities. All its bundles are `𝒪_X^n` by
definition, so the identity of the restriction of `𝒪_X^n` to `U_j` has the type of a modification.
-/
lemma trivial_modification_hom (j : Fin k) : ((trivial n U).modification j).hom =
    𝟙 ((pullback (ι (U j))).obj (FixedRank.free X n).obj) :=
  congrArg Iso.hom (trivial_modification n U j)

/-- Trivializations of all the bundles of a chain, carried to each other by the modifications, give
an isomorphism from the trivial chain. -/
def trivialIsoMk {C : ModificationChain n U}
    (e : ∀ j, free X (ULift.{u} (Fin n)) ≅ (C.bundle j).obj)
    (h : ∀ j, (pullback (ι (U j))).map (e j.castSucc).hom ≫ (C.modification j).hom =
      (pullback (ι (U j))).map (e j.succ).hom) : trivial n U ≅ C :=
  -- By definition the bundles of the trivial chain are `𝒪_X^n` and its modifications identities.
  isoMk e fun j ↦ (Category.id_comp _).trans (h j).symm

@[simp] lemma trivialIsoMk_hom_app {C : ModificationChain n U}
    (e : ∀ j, free X (ULift.{u} (Fin n)) ≅ (C.bundle j).obj)
    (h : ∀ j, (pullback (ι (U j))).map (e j.castSucc).hom ≫ (C.modification j).hom =
      (pullback (ι (U j))).map (e j.succ).hom) (j : Fin (k + 1)) :
    (trivialIsoMk e h).hom.app j = (e j).hom := (rfl)

@[simp] lemma trivialIsoMk_inv_app {C : ModificationChain n U}
    (e : ∀ j, free X (ULift.{u} (Fin n)) ≅ (C.bundle j).obj)
    (h : ∀ j, (pullback (ι (U j))).map (e j.castSucc).hom ≫ (C.modification j).hom =
      (pullback (ι (U j))).map (e j.succ).hom) (j : Fin (k + 1)) :
    (trivialIsoMk e h).inv.app j = (e j).inv := (rfl)

section Restrict

/-- Restriction of the modifications to smaller opens `V_j ≤ U_j`. The bundles are unchanged. -/
@[expose, simps obj_bundle map_app]
def restrict (h : ∀ j, V j ≤ U j) : ModificationChain n U ⥤ ModificationChain n V where
  obj C := {
    bundle := C.bundle
    modification j := asIso (restrictOpenHom (h j) (C.modification j).hom) }
  map f := {
    app := f.app
    comm j := (CommSq.restrictOpenHom (h j) ⟨f.comm j⟩).w }

@[simp] lemma restrict_obj_modification_hom (h : ∀ j, V j ≤ U j) (C : ModificationChain n U)
    (j : Fin k) : (((restrict h).obj C).modification j).hom =
      restrictOpenHom (h j) (C.modification j).hom := (rfl)

@[simp] lemma restrict_obj_modification_inv (h : ∀ j, V j ≤ U j) (C : ModificationChain n U)
    (j : Fin k) : (((restrict h).obj C).modification j).inv =
      restrictOpenHom (h j) (C.modification j).inv := by
  rw [← IsIso.Iso.inv_hom (C.modification j), restrictOpenHom_inv]
  -- The modification is built from its morphism by `asIso`, by definition.
  rfl

/-- The modifications of the restriction of the trivial chain are identities. -/
lemma restrict_obj_trivial_modification_hom (h : ∀ j, V j ≤ U j) (j : Fin k) :
    (((restrict h).obj (trivial n U)).modification j).hom =
      𝟙 ((FiniteLocallyFreeSheaf.pullback (ι (V j))).obj (FixedRank.free X n).obj) := by
  rw [restrict_obj_modification_hom, trivial_modification_hom]
  exact restrictOpenHom_id (h j) _

/-- Restricting the modifications to the same opens does nothing. -/
def restrictRefl : restrict (n := n) (fun j ↦ le_refl (U j)) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun C ↦ isoOfModificationEq _ _ C.modification
    fun j ↦ restrictOpenHom_rfl _)

@[simp] lemma restrictRefl_hom_app_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    (restrictRefl.hom.app C).app j = 𝟙 (C.bundle j).obj := (rfl)

@[simp] lemma restrictRefl_inv_app_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    (restrictRefl.inv.app C).app j = 𝟙 (C.bundle j).obj := (rfl)

/-- Restricting the modifications twice is restricting them once. -/
def restrictTrans {W : Fin k → X.Opens} (h : ∀ j, V j ≤ U j) (h' : ∀ j, W j ≤ V j) :
    restrict (n := n) h ⋙ restrict h' ≅ restrict fun j ↦ (h' j).trans (h j) :=
  NatIso.ofComponents fun C ↦ isoOfModificationEq _ _ _
    fun j ↦ restrictOpenHom_trans (h j) (h' j) _

@[simp] lemma restrictTrans_hom_app_app {W : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ V j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((restrictTrans (n := n) h h').hom.app C).app j =
      𝟙 (C.bundle j).obj := (rfl)

@[simp] lemma restrictTrans_inv_app_app {W : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ V j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((restrictTrans (n := n) h h').inv.app C).app j =
      𝟙 (C.bundle j).obj := (rfl)

/-- If the opens `V_j` and `U_j` agree, restriction of the modifications is an equivalence. -/
@[expose, simps functor inverse]
def restrictEquivalence (h : ∀ j, V j = U j) :
    ModificationChain n U ≌ ModificationChain n V where
  functor := restrict fun j ↦ (h j).le
  inverse := restrict fun j ↦ (h j).ge
  unitIso := restrictRefl.symm ≪≫ (restrictTrans _ _).symm
  counitIso := restrictTrans _ _ ≪≫ restrictRefl
  -- By definition both factors are composites of two identities on every bundle.
  functor_unitIso_comp C := hom_ext fun j ↦ by
    have h₁ : 𝟙 (C.bundle j).obj ≫ 𝟙 (C.bundle j).obj = 𝟙 _ := Category.comp_id _
    exact (congr($h₁ ≫ $h₁)).trans h₁

end Restrict

section Pullback

variable (g : Y ⟶ X) {W : Fin k → Y.Opens}

/-- Pullback of a chain of modifications along `g : Y ⟶ X`, with the modifications restricted to
opens `W_j` of `Y` which map into `U_j`. -/
@[expose, simps obj_bundle map_app]
def pullback (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) : ModificationChain n U ⥤ ModificationChain n W where
  obj C := {
    bundle j := (FixedRank.pullback g).obj (C.bundle j)
    modification j := (asIso (pullbackOpenHom g (h j) (C.modification j).hom) :) }
  map f := {
    app j := (FiniteLocallyFreeSheaf.pullback g).map (f.app j)
    -- The bundles underlying the pullbacks of fixed rank are the ordinary pullbacks.
    comm j := (CommSq.pullbackOpenHom g (h j) ⟨f.comm j⟩).w }

@[simp] lemma pullback_obj_modification_hom (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (C : ModificationChain n U) (j : Fin k) : (((pullback g h).obj C).modification j).hom =
      pullbackOpenHom g (h j) (C.modification j).hom := (rfl)

@[simp] lemma pullback_obj_modification_inv (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (C : ModificationChain n U) (j : Fin k) : (((pullback g h).obj C).modification j).inv =
      pullbackOpenHom g (h j) (C.modification j).inv := by
  rw [← IsIso.Iso.inv_hom (C.modification j), pullbackOpenHom_inv]
  -- The modification is built from its morphism by `asIso`, by definition.
  rfl

/-- The modifications of the pullback of a constant chain are identities. -/
lemma pullback_obj_const_modification_hom (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (E : FixedRank X n)
    (j : Fin k) : (((pullback g h).obj ((const n U).obj E)).modification j).hom =
      𝟙 ((FiniteLocallyFreeSheaf.pullback (ι (W j))).obj
        ((FiniteLocallyFreeSheaf.pullback g).obj E.obj)) := by
  rw [pullback_obj_modification_hom, const_obj_modification, Iso.refl_hom]
  exact pullbackOpenHom_id g (h j) _

/-- In a commutative square with sides `g ≫ q = q' ≫ g'`, the pullback along `g` of the constant
chain of `q^* E` is the constant chain of `q'^* g'^* E`. On every bundle this is the comparison
`FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq`. -/
def constPullbackOfCommSq {X' Y' : Scheme.{u}} {q : X ⟶ X'} {q' : Y ⟶ Y'} {g' : Y' ⟶ X'}
    (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (sq : CommSq g q' q g') :
    (FixedRank.pullback q ⋙ const n U) ⋙ pullback g h ≅
      FixedRank.pullback g' ⋙ FixedRank.pullback q' ⋙ const n W :=
  NatIso.ofComponents (fun E ↦ isoMk (fun _ ↦ (pullbackCompIsoOfCommSq sq).app E.obj) fun j ↦ by
      dsimp only [Functor.comp_obj]
      rw [pullback_obj_const_modification_hom, const_obj_modification, Iso.refl_hom]
      -- The bundles of a constant chain are all equal to the given one, by definition.
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
    fun φ ↦ hom_ext fun j ↦ by
      rw [comp_app, comp_app]
      -- All components of the image of `φ` are the pullback of `φ`, by definition, so the square is
      -- this naturality.
      exact (pullbackCompIsoOfCommSq sq).hom.naturality φ.hom

@[simp] lemma constPullbackOfCommSq_hom_app_app {X' Y' : Scheme.{u}} {q : X ⟶ X'} {q' : Y ⟶ Y'}
    {g' : Y' ⟶ X'} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (sq : CommSq g q' q g') (E : FixedRank X' n)
    (j : Fin (k + 1)) : ((constPullbackOfCommSq g h sq).hom.app E).app j =
      (pullbackCompIsoOfCommSq sq).hom.app E.obj := (rfl)

@[simp] lemma constPullbackOfCommSq_inv_app_app {X' Y' : Scheme.{u}} {q : X ⟶ X'} {q' : Y ⟶ Y'}
    {g' : Y' ⟶ X'} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (sq : CommSq g q' q g') (E : FixedRank X' n)
    (j : Fin (k + 1)) : ((constPullbackOfCommSq g h sq).inv.app E).app j =
      (pullbackCompIsoOfCommSq sq).inv.app E.obj := (rfl)

/-- The modifications of the pullback of the trivial chain are identities. -/
lemma pullback_obj_trivial_modification_hom (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (j : Fin k) :
    (((pullback g h).obj (trivial n U)).modification j).hom =
      𝟙 ((FiniteLocallyFreeSheaf.pullback (ι (W j))).obj
        ((FiniteLocallyFreeSheaf.pullback g).obj (FixedRank.free X n).obj)) :=
  -- The trivial chain is the constant chain of `𝒪_X^n`, by definition.
  pullback_obj_const_modification_hom g h (FixedRank.free X n) j

/-- The pullback of the trivial chain is the trivial chain. On bundles this is the identification
`FiniteLocallyFreeSheaf.pullbackFreeIso` of `g^* 𝒪_X^n` with `𝒪_Y^n`. -/
def trivialIsoPullback (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) :
    trivial n W ≅ (pullback g h).obj (trivial n U) :=
  -- All bundles of the trivial chain are `𝒪_X^n` by definition, so all bundles of its pullback are
  -- `g^* 𝒪_X^n`.
  trivialIsoMk (fun _ ↦ (pullbackFreeIso g _).symm) fun j ↦
    (congrArg (_ ≫ ·) (pullback_obj_trivial_modification_hom (n := n) g h j)).trans
      (Category.comp_id _)

@[simp] lemma trivialIsoPullback_hom_app (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (j : Fin (k + 1)) :
    (trivialIsoPullback (n := n) g h).hom.app j = (pullbackFreeIso g _).inv := (rfl)

@[simp] lemma trivialIsoPullback_inv_app (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (j : Fin (k + 1)) :
    (trivialIsoPullback (n := n) g h).inv.app j = (pullbackFreeIso g _).hom := (rfl)

/-- Restricting the modifications of a pulled-back chain is pulling back to the smaller opens. -/
def pullbackRestrict {W' : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ W j) :
    pullback (n := n) g h ⋙ restrict h' ≅ pullback g fun j ↦ (h' j).trans (h j) :=
  NatIso.ofComponents fun C ↦ isoOfModificationEq _ _ _
    fun j ↦ restrictOpenHom_pullbackOpenHom g (h' j) (h j) _

@[simp] lemma pullbackRestrict_hom_app_app {W' : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ W j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackRestrict (n := n) g h h').hom.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle j).obj) := (rfl)

@[simp] lemma pullbackRestrict_inv_app_app {W' : Fin k → Y.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ W j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackRestrict (n := n) g h h').inv.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle j).obj) := (rfl)

/-- Pulling back a chain with restricted modifications is pulling back the original chain. -/
def restrictPullback {V : Fin k → X.Opens} (h : ∀ j, V j ≤ U j) (h' : ∀ j, W j ≤ g ⁻¹ᵁ V j) :
    restrict (n := n) h ⋙ pullback g h' ≅
      pullback g fun j ↦ (h' j).trans (g.preimage_mono (h j)) :=
  NatIso.ofComponents fun C ↦ isoOfModificationEq _ _ _
    fun j ↦ pullbackOpenHom_restrictOpenHom g (h j) (h' j) _

@[simp] lemma restrictPullback_hom_app_app {V : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ g ⁻¹ᵁ V j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((restrictPullback (n := n) g h h').hom.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle j).obj) := (rfl)

@[simp] lemma restrictPullback_inv_app_app {V : Fin k → X.Opens} (h : ∀ j, V j ≤ U j)
    (h' : ∀ j, W j ≤ g ⁻¹ᵁ V j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((restrictPullback (n := n) g h h').inv.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle j).obj) := (rfl)

/-- Pulling back along the identity is restricting the modifications. -/
def pullbackId (h : ∀ j, V j ≤ U j) :
    pullback (n := n) (𝟙 X) (W := V) (U := U) h ≅ restrict h :=
  NatIso.ofComponents (fun C ↦ isoMk
    (fun j ↦ (FiniteLocallyFreeSheaf.pullbackId X).app (C.bundle j).obj) fun j ↦
      pullbackOpenHom_id_comp_pullbackId_hom_app (h j) (C.modification j).hom)
    fun f ↦ hom_ext fun j ↦ by
      rw [comp_app, comp_app]
      -- `rw` cannot use `pullback_map_app` here, because `V j ≤ 𝟙 X ⁻¹ᵁ U j` is `h j` only up to
      -- unfolding the preimage. By definition the bundles of the pulled-back chain are the ordinary
      -- pullbacks and its morphisms are the pulled-back ones, so the square is this naturality.
      exact (FiniteLocallyFreeSheaf.pullbackId X).hom.naturality (f.app j)

@[simp] lemma pullbackId_hom_app_app (h : ∀ j, V j ≤ U j)
    (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackId (n := n) h).hom.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackId X).hom.app (C.bundle j).obj := (rfl)

@[simp] lemma pullbackId_inv_app_app (h : ∀ j, V j ≤ U j)
    (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackId (n := n) h).inv.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackId X).inv.app (C.bundle j).obj := (rfl)

/-- Pulling back along `g` and then along `f` is pulling back along `f ≫ g`. -/
def pullbackComp (f : Z ⟶ Y) {W' : Fin k → Z.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) :
    pullback (n := n) g h ⋙ pullback f h' ≅
      pullback (f ≫ g) fun j ↦ (h' j).trans (f.preimage_mono (h j)) :=
  NatIso.ofComponents (fun C ↦ isoMk
    (fun j ↦ (FiniteLocallyFreeSheaf.pullbackComp f g).app (C.bundle j).obj) fun j ↦
      pullbackOpenHom_comp_base g f (h j) (h' j) (C.modification j).hom)
    fun φ ↦ hom_ext fun j ↦ by
      rw [comp_app, comp_app]
      -- As in `pullbackId`, with `(f ≫ g) ⁻¹ᵁ U j` equal to `f ⁻¹ᵁ g ⁻¹ᵁ U j` by definition.
      exact (FiniteLocallyFreeSheaf.pullbackComp f g).hom.naturality (φ.app j)

@[simp] lemma pullbackComp_hom_app_app (f : Z ⟶ Y) {W' : Fin k → Z.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackComp (n := n) g f h h').hom.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackComp f g).hom.app (C.bundle j).obj := (rfl)

@[simp] lemma pullbackComp_inv_app_app (f : Z ⟶ Y) {W' : Fin k → Z.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackComp (n := n) g f h h').inv.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackComp f g).inv.app (C.bundle j).obj := (rfl)

/-- Pulling back along a morphism equal to the identity is restricting the modifications. On bundles
it is `FiniteLocallyFreeSheaf.pullbackIsoIdOfEq`. -/
def pullbackIsoRestrictOfEq {g : X ⟶ X} (hg : g = 𝟙 X) (h : ∀ j, V j ≤ U j) :
    pullback (n := n) g (fun j ↦ (h j).trans (by rw [hg]; rfl)) ≅ restrict h :=
  NatIso.ofComponents (fun C ↦ isoMk
    (fun j ↦ (pullbackIsoIdOfEq hg).app (C.bundle j).obj) fun j ↦ by
      subst hg
      rw [pullbackIsoIdOfEq_rfl]
      exact pullbackOpenHom_id_comp_pullbackId_hom_app (h j) (C.modification j).hom)
    fun f ↦ hom_ext fun j ↦ (pullbackIsoIdOfEq hg).hom.naturality (f.app j)

@[simp] lemma pullbackIsoRestrictOfEq_hom_app_app {g : X ⟶ X} (hg : g = 𝟙 X)
    (h : ∀ j, V j ≤ U j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackIsoRestrictOfEq hg h).hom.app C).app j =
      (pullbackIsoIdOfEq hg).hom.app (C.bundle j).obj := (rfl)

@[simp] lemma pullbackIsoRestrictOfEq_inv_app_app {g : X ⟶ X} (hg : g = 𝟙 X)
    (h : ∀ j, V j ≤ U j) (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackIsoRestrictOfEq hg h).inv.app C).app j =
      (pullbackIsoIdOfEq hg).inv.app (C.bundle j).obj := (rfl)

/-- Pulling back along `g` and then along `f` is pulling back along a morphism equal to `f ≫ g`. On
bundles it is `FiniteLocallyFreeSheaf.pullbackCompIsoOfEq`. -/
def pullbackCompIsoOfEq {f : Z ⟶ Y} {g : Y ⟶ X} {g' : Z ⟶ X} (hg : f ≫ g = g')
    {W' : Fin k → Z.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) :
    pullback (n := n) g h ⋙ pullback f h' ≅ pullback g' fun j ↦
      ((h' j).trans (f.preimage_mono (h j))).trans (by rw [← hg]; rfl) :=
  NatIso.ofComponents (fun C ↦ isoMk
    (fun j ↦ (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).app (C.bundle j).obj) fun j ↦ by
      subst hg
      rw [FiniteLocallyFreeSheaf.pullbackCompIsoOfEq_rfl]
      exact pullbackOpenHom_comp_base g f (h j) (h' j) (C.modification j).hom)
    fun φ ↦ hom_ext fun j ↦
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.naturality (φ.app j)

@[simp] lemma pullbackCompIsoOfEq_hom_app_app {f : Z ⟶ Y} {g : Y ⟶ X} {g' : Z ⟶ X}
    (hg : f ≫ g = g') {W' : Fin k → Z.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) (C : ModificationChain n U)
    (j : Fin (k + 1)) : ((pullbackCompIsoOfEq hg h h').hom.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.app (C.bundle j).obj := (rfl)

@[simp] lemma pullbackCompIsoOfEq_inv_app_app {f : Z ⟶ Y} {g : Y ⟶ X} {g' : Z ⟶ X}
    (hg : f ≫ g = g') {W' : Fin k → Z.Opens} (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (h' : ∀ j, W' j ≤ f ⁻¹ᵁ W j) (C : ModificationChain n U)
    (j : Fin (k + 1)) : ((pullbackCompIsoOfEq hg h h').inv.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).inv.app (C.bundle j).obj := (rfl)

/-- Pullback along two equal morphisms gives isomorphic chains. -/
def pullbackCongr {g g' : Y ⟶ X} (hg : g = g') (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) :
    pullback (n := n) g h ≅ pullback g' fun j ↦ hg ▸ h j :=
  eqToIso (by subst hg; rfl)

@[simp] lemma pullbackCongr_hom_app_app {g g' : Y ⟶ X} (hg : g = g') (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackCongr hg h).hom.app C).app j = eqToHom (by subst hg; rfl) := by
  subst hg
  rfl

@[simp] lemma pullbackCongr_inv_app_app {g g' : Y ⟶ X} (hg : g = g') (h : ∀ j, W j ≤ g ⁻¹ᵁ U j)
    (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((pullbackCongr hg h).inv.app C).app j = eqToHom (by subst hg; rfl) := by
  subst hg
  rfl

/-- If `g` is a retraction of `f`, pulling back along `g` and then along `f` does nothing to a
chain. On bundles this is `FiniteLocallyFreeSheaf.pullbackCompIsoId`. -/
def pullbackCompIsoId {f : X ⟶ Y} {g : Y ⟶ X} (hfg : f ≫ g = 𝟙 X)
    (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (h' : ∀ j, U j ≤ f ⁻¹ᵁ W j) :
    pullback (n := n) g h ⋙ pullback f h' ≅ 𝟭 _ :=
  pullbackComp g f h h' ≪≫ pullbackCongr hfg _ ≪≫ pullbackId (fun j ↦ le_refl (U j)) ≪≫ restrictRefl

@[simp] lemma pullbackCompIsoId_hom_app_app {f : X ⟶ Y} {g : Y ⟶ X} (hfg : f ≫ g = 𝟙 X)
    (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (h' : ∀ j, U j ≤ f ⁻¹ᵁ W j) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    ((pullbackCompIsoId (n := n) hfg h h').hom.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId hfg).hom.app (C.bundle j).obj := by
  have h₂ := (pullbackCongr_hom_app_app hfg (fun j ↦ (h' j).trans (f.preimage_mono (h j)))
    C j).trans (eqToHom_app (congrArg (fun k ↦ FiniteLocallyFreeSheaf.pullback k) hfg)
      (C.bundle j).obj).symm
  -- The bundles underlying the pullbacks of fixed rank are the ordinary pullbacks, and the
  -- components of the four factors are those of `FiniteLocallyFreeSheaf.pullbackCompIsoId_hom_app`
  -- and an identity, by definition.
  exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) h₂).trans
    (congrArg (_ ≫ ·) (Category.comp_id _)))).trans
      (FiniteLocallyFreeSheaf.pullbackCompIsoId_hom_app hfg _).symm

@[simp] lemma pullbackCompIsoId_inv_app_app {f : X ⟶ Y} {g : Y ⟶ X} (hfg : f ≫ g = 𝟙 X)
    (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) (h' : ∀ j, U j ≤ f ⁻¹ᵁ W j) (C : ModificationChain n U)
    (j : Fin (k + 1)) :
    ((pullbackCompIsoId (n := n) hfg h h').inv.app C).app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoId hfg).inv.app (C.bundle j).obj := by
  -- Both sides are inverse to the morphism in `pullbackCompIsoId_hom_app_app`.
  -- `bundleFunctor` sends a morphism of chains to its `j`-th component by definition.
  exact congrArg Iso.inv (Iso.ext
    (α := (bundleFunctor n U j ⋙ ObjectProperty.ι _).mapIso ((pullbackCompIsoId hfg h h').app C))
    (β := (FiniteLocallyFreeSheaf.pullbackCompIsoId hfg).app (C.bundle j).obj)
    (pullbackCompIsoId_hom_app_app hfg h h' C j))

-- The body is exposed because the statements of `pullbackEquivOfIso_unitIso` and
-- `pullbackEquivOfIso_counitIso` compare isomorphisms between composites of its two functors.
/-- Pullback along an isomorphism `e : Y ≅ X` is an equivalence between the chains on `X` modified
along `U_j` and the chains on `Y` modified along `W_j`, if `W_j` is the preimage of `U_j`. This is
stated as the two inclusions along which chains are pulled back. -/
@[expose]
def pullbackEquivOfIso (e : Y ≅ X) (h : ∀ j, W j ≤ e.hom ⁻¹ᵁ U j) (h' : ∀ j, U j ≤ e.inv ⁻¹ᵁ W j) :
    ModificationChain n U ≌ ModificationChain n W where
  functor := pullback e.hom h
  inverse := pullback e.inv h'
  unitIso := (pullbackCompIsoId e.inv_hom_id h h').symm
  counitIso := pullbackCompIsoId e.hom_inv_id h' h
  functor_unitIso_comp C := hom_ext fun j ↦ by
    have h₁ := pullbackCompIsoId_inv_app_app e.inv_hom_id h h' C j
    have h₂ := pullbackCompIsoId_hom_app_app e.hom_inv_id h' h ((pullback e.hom h).obj C) j
    rw [comp_app, pullback_map_app, Iso.symm_hom, h₁, h₂]
    -- The bundles underlying the pullbacks of fixed rank are the ordinary pullbacks.
    exact (FiniteLocallyFreeSheaf.pullbackEquivOfIso e).functor_unitIso_comp (C.bundle j).obj

@[simp] lemma pullbackEquivOfIso_functor (e : Y ≅ X) (h : ∀ j, W j ≤ e.hom ⁻¹ᵁ U j)
    (h' : ∀ j, U j ≤ e.inv ⁻¹ᵁ W j) :
    (pullbackEquivOfIso (n := n) e h h').functor = pullback e.hom h := (rfl)

@[simp] lemma pullbackEquivOfIso_inverse (e : Y ≅ X) (h : ∀ j, W j ≤ e.hom ⁻¹ᵁ U j)
    (h' : ∀ j, U j ≤ e.inv ⁻¹ᵁ W j) :
    (pullbackEquivOfIso (n := n) e h h').inverse = pullback e.inv h' := (rfl)

@[simp] lemma pullbackEquivOfIso_unitIso (e : Y ≅ X) (h : ∀ j, W j ≤ e.hom ⁻¹ᵁ U j)
    (h' : ∀ j, U j ≤ e.inv ⁻¹ᵁ W j) :
    (pullbackEquivOfIso (n := n) e h h').unitIso = (pullbackCompIsoId e.inv_hom_id h h').symm := rfl

@[simp] lemma pullbackEquivOfIso_counitIso (e : Y ≅ X) (h : ∀ j, W j ≤ e.hom ⁻¹ᵁ U j)
    (h' : ∀ j, U j ≤ e.inv ⁻¹ᵁ W j) :
    (pullbackEquivOfIso (n := n) e h h').counitIso = pullbackCompIsoId e.hom_inv_id h' h := rfl

end Pullback

end ModificationChain
end
end TauCeti.AlgebraicGeometry
