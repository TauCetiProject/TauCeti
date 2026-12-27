/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.Shtuka.TwoLeg.BaseChange

/-!
# Two-leg shtukas as global shtukas

A two-leg shtuka `E₀ ⟶ E₁ ⟵ E₂ ≅ (Frob_S × id_X)^* E₀` consists of two elementary modifications, one
along the graph of the pole and one along the graph of the zero. Away from the graphs these are
isomorphisms, so the diagram is a chain of modifications `E₀ ⤳ E₁ ⤳ E₂` in which the second map is
inverted. This gives a global shtuka with two legs in the order (pole, zero) and one leg in each
block (`TauCeti.AlgebraicGeometry.TwoLegShtuka.toGlobalShtuka`).

If `X` is separated and smooth of relative dimension one, this functor is fully faithful. Its
essential image consists of the global shtukas whose first modification `E₀ ⤳ E₁` and whose inverted
second modification `E₂ ⤳ E₁` extend to elementary modifications along the graphs of the pole and of
the zero. These are the two minuscule bounds. No assumption is made on `S`, which may be nonreduced,
or on the legs, which may coincide. The comparison commutes with base change.

## Main declarations

* `TauCeti.AlgebraicGeometry.TwoLegShtuka.toGlobalShtuka`: the global shtuka of a two-leg shtuka;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isTwoLeg`: the two minuscule bounds;
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.essImage_toGlobalShtuka`: the essential image;
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.equivalenceIsTwoLeg`: the equivalence of two-leg shtukas
  with the global shtukas satisfying the two bounds;
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.baseChangeCompToGlobalShtukaIso`: compatibility with base
  change.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1 and Remark 2.2.
* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Chapter I, Definitions I.1 and I.2.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (ExtendsToElementaryModification)
open Scheme.Opens (ι)

noncomputable section

/-- An elementary modification along the graph of a leg is an isomorphism away from the graphs of
the legs in the block of that leg. -/
theorem
  _root_.AlgebraicGeometry.Scheme.Modules.Hom.IsElementaryModification.isIso_pullback_legsCompl_map
    {B X : Scheme.{u}} {f : X ⟶ B} {S : Over B} {I : Type*} [Fintype I] {m : ℕ}
    {c : I → Fin m} {x : I → (S ⟶ Over.mk f)} {i : I}
    {E F : FiniteLocallyFreeSheaf (pullback S.hom f)} {g : E ⟶ F}
    (hg : g.hom.IsElementaryModification (graphSection (x i))) {j : Fin m} (hj : c i = j) :
    IsIso ((FiniteLocallyFreeSheaf.pullback (ι (legsCompl c x j))).map g) := by
  subst hj
  have := hg.isIso_pullback_map (graphSection_preimage_legsCompl c x i)
  rw [← ObjectProperty.isIso_hom_iff, FiniteLocallyFreeSheaf.pullback_map_hom]
  infer_instance

/-- Equal maps over an open are intertwined by the identities of the two bundles. The statement is
used up to unfolding of the bundles, where `simp` cannot rewrite. -/
private theorem comp_map_id_eq_map_id_comp {Z : Scheme.{u}} {U : Z.Opens}
    {E F : FiniteLocallyFreeSheaf Z}
    {g g' : (FiniteLocallyFreeSheaf.pullback (ι U)).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback (ι U)).obj F} (h : g = g') :
    g ≫ (FiniteLocallyFreeSheaf.pullback (ι U)).map (𝟙 F) =
      (FiniteLocallyFreeSheaf.pullback (ι U)).map (𝟙 E) ≫ g' := by
  simp [h]

/-- The restriction of a pulled-back morphism, in the form in which it occurs as an inverted
modification of a pulled-back chain. -/
private theorem map_pullback_map_eq_inv_pullbackOpenHom_inv {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    {U : Z.Opens} {V : Y.Opens} (h : V ≤ g ⁻¹ᵁ U) {E F : FiniteLocallyFreeSheaf Z} (t : E ⟶ F)
    [IsIso ((FiniteLocallyFreeSheaf.pullback (ι U)).map t)] :
    (FiniteLocallyFreeSheaf.pullback (ι V)).map ((FiniteLocallyFreeSheaf.pullback g).map t) =
      inv (Scheme.Hom.pullbackOpenHom g h
        (inv ((FiniteLocallyFreeSheaf.pullback (ι U)).map t))) := by
  simp

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' : Over (Spec (.of k))}
  {ha : Nat.card k = p ^ a}

/-- The two minuscule bounds of a two-leg shtuka with pole `pole` and zero `zero`, for a global
shtuka `E₀ ⤳ E₁ ⤳ E₂` with these legs: the first modification extends to an elementary modification
`E₀ ⟶ E₁` along the graph of the pole, and the inverse of the second one extends to an elementary
modification `E₂ ⟶ E₁` along the graph of the zero. -/
def GlobalShtuka.isTwoLeg (ha : Nat.card k = p ^ a) (pole zero : S ⟶ Over.mk f) (r : ℕ) :
    ObjectProperty (GlobalShtuka ha id r ![pole, zero]) := fun E ↦
  ExtendsToElementaryModification (graphSection pole) (E.chain.modification 0).hom ∧
    ExtendsToElementaryModification (graphSection zero) (E.chain.modification 1).inv

/-- A global shtuka satisfies the two minuscule bounds if and only if its modifications extend to
elementary modifications `E₀ ⟶ E₁` and `E₂ ⟶ E₁`. -/
theorem GlobalShtuka.isTwoLeg_iff {pole zero : S ⟶ Over.mk f} {r : ℕ}
    {E : GlobalShtuka ha id r ![pole, zero]} : isTwoLeg ha pole zero r E ↔
      ExtendsToElementaryModification (graphSection pole) (E.chain.modification 0).hom ∧
        ExtendsToElementaryModification (graphSection zero) (E.chain.modification 1).inv :=
  Iff.rfl

namespace TwoLegShtuka

variable {pole zero : S ⟶ Over.mk f} {r : ℕ}

instance (E : TwoLegShtuka ha pole zero r) :
    IsIso ((FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 0))).map E.map₀₁) :=
  E.isElementaryModification_map₀₁.isIso_pullback_legsCompl_map (c := id) (x := ![pole, zero])
    (i := 0) rfl

instance (E : TwoLegShtuka ha pole zero r) :
    IsIso ((FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 1))).map E.map₂₁) :=
  E.isElementaryModification_map₂₁.isIso_pullback_legsCompl_map (c := id) (x := ![pole, zero])
    (i := 1) rfl

variable (ha pole zero r) in
/-- The chain of modifications `E₀ ⤳ E₁ ⤳ E₂` of a two-leg shtuka `E₀ ⟶ E₁ ⟵ E₂`. The first
modification is defined away from the graph of the pole and the second one, the inverse of
`E₂ ⟶ E₁`, away from the graph of the zero. -/
@[expose]
def toModificationChain :
    TwoLegShtuka ha pole zero r ⥤ ModificationChain r (legsCompl (f := f) id ![pole, zero]) where
  obj E := {
    bundle := ![⟨E.E₀, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr E.rank₀⟩,
      ⟨E.E₁, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr E.rank₁⟩,
      ⟨E.E₂, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr E.rank₂⟩]
    modification
      | 0 => (asIso ((FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 0))).map
          E.map₀₁) :)
      | 1 => (asIso ((FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 1))).map
          E.map₂₁) :).symm }
  map φ := {
    app
      | 0 => φ.hom₀
      | 1 => φ.hom₁
      | 2 => φ.hom₂
    comm
      | 0 => ((CommSq.mk φ.map₀₁_comm.symm).map (FiniteLocallyFreeSheaf.pullback _)).w.symm
      | 1 => ((CommSq.mk φ.map₂₁_comm).map (FiniteLocallyFreeSheaf.pullback _)).horiz_inv.w }
  map_id E := by
    ext1 j
    fin_cases j <;> rfl
  map_comp φ ψ := by
    ext1 j
    fin_cases j <;> rfl

section

variable (E : TwoLegShtuka ha pole zero r)

@[simp] theorem toModificationChain_obj_bundle_zero_obj :
    (((toModificationChain ha pole zero r).obj E).bundle 0).obj = E.E₀ := (rfl)

@[simp] theorem toModificationChain_obj_bundle_one_obj :
    (((toModificationChain ha pole zero r).obj E).bundle 1).obj = E.E₁ := (rfl)

@[simp] theorem toModificationChain_obj_bundle_two_obj :
    (((toModificationChain ha pole zero r).obj E).bundle 2).obj = E.E₂ := (rfl)

@[simp] theorem toModificationChain_obj_modification_zero_hom :
    (((toModificationChain ha pole zero r).obj E).modification 0).hom =
      (FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 0))).map E.map₀₁ := (rfl)

@[simp] theorem toModificationChain_obj_modification_one_inv :
    (((toModificationChain ha pole zero r).obj E).modification 1).inv =
      (FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 1))).map E.map₂₁ := (rfl)

variable {E} {F : TwoLegShtuka ha pole zero r} (φ : E ⟶ F)

@[simp] theorem toModificationChain_map_app_zero :
    ((toModificationChain ha pole zero r).map φ).app 0 = φ.hom₀ := (rfl)

@[simp] theorem toModificationChain_map_app_one :
    ((toModificationChain ha pole zero r).map φ).app 1 = φ.hom₁ := (rfl)

@[simp] theorem toModificationChain_map_app_two :
    ((toModificationChain ha pole zero r).map φ).app 2 = φ.hom₂ := (rfl)

end

/-- Isomorphisms from the three bundles of a two-leg shtuka to those of a chain `C`, compatible with
the two elementary modifications, give an isomorphism from the chain of the shtuka to `C`. -/
def toModificationChainIsoMk {E : TwoLegShtuka ha pole zero r}
    {C : ModificationChain r (legsCompl (f := f) id ![pole, zero])}
    (e₀ : E.E₀ ≅ (C.bundle 0).obj) (e₁ : E.E₁ ≅ (C.bundle 1).obj) (e₂ : E.E₂ ≅ (C.bundle 2).obj)
    (h₀ : (FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 0))).map E.map₀₁ ≫
        (FiniteLocallyFreeSheaf.pullback _).map e₁.hom =
      (FiniteLocallyFreeSheaf.pullback _).map e₀.hom ≫ (C.modification 0).hom)
    (h₁ : (FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 1))).map E.map₂₁ ≫
        (FiniteLocallyFreeSheaf.pullback _).map e₁.hom =
      (FiniteLocallyFreeSheaf.pullback _).map e₂.hom ≫ (C.modification 1).inv) :
    (toModificationChain ha pole zero r).obj E ≅ C :=
  ModificationChain.isoMk (fun | 0 => e₀ | 1 => e₁ | 2 => e₂)
    (fun
      | 0 => h₀
      | 1 => (CommSq.horiz_inv (f := asIso ((FiniteLocallyFreeSheaf.pullback _).map E.map₂₁))
          (i := (C.modification 1).symm) ⟨h₁⟩).w)

section

variable {E : TwoLegShtuka ha pole zero r}
  {C : ModificationChain r (legsCompl (f := f) id ![pole, zero])}
  (e₀ : E.E₀ ≅ (C.bundle 0).obj) (e₁ : E.E₁ ≅ (C.bundle 1).obj) (e₂ : E.E₂ ≅ (C.bundle 2).obj)
  (h₀ : (FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 0))).map E.map₀₁ ≫
      (FiniteLocallyFreeSheaf.pullback _).map e₁.hom =
    (FiniteLocallyFreeSheaf.pullback _).map e₀.hom ≫ (C.modification 0).hom)
  (h₁ : (FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 1))).map E.map₂₁ ≫
      (FiniteLocallyFreeSheaf.pullback _).map e₁.hom =
    (FiniteLocallyFreeSheaf.pullback _).map e₂.hom ≫ (C.modification 1).inv)

@[simp] theorem toModificationChainIsoMk_hom_app_zero :
    (toModificationChainIsoMk e₀ e₁ e₂ h₀ h₁).hom.app 0 = e₀.hom := (rfl)

@[simp] theorem toModificationChainIsoMk_hom_app_one :
    (toModificationChainIsoMk e₀ e₁ e₂ h₀ h₁).hom.app 1 = e₁.hom := (rfl)

@[simp] theorem toModificationChainIsoMk_hom_app_two :
    (toModificationChainIsoMk e₀ e₁ e₂ h₀ h₁).hom.app 2 = e₂.hom := (rfl)

@[simp] theorem toModificationChainIsoMk_inv_app_zero :
    (toModificationChainIsoMk e₀ e₁ e₂ h₀ h₁).inv.app 0 = e₀.inv := (rfl)

@[simp] theorem toModificationChainIsoMk_inv_app_one :
    (toModificationChainIsoMk e₀ e₁ e₂ h₀ h₁).inv.app 1 = e₁.inv := (rfl)

@[simp] theorem toModificationChainIsoMk_inv_app_two :
    (toModificationChainIsoMk e₀ e₁ e₂ h₀ h₁).inv.app 2 = e₂.inv := (rfl)

end

variable (ha pole zero r) in
/-- **Two-leg shtukas are global shtukas.** The global shtuka of a two-leg shtuka
`E₀ ⟶ E₁ ⟵ E₂ ≅ (Frob_S × id_X)^* E₀` is the chain `E₀ ⤳ E₁ ⤳ E₂` with the same Frobenius
isomorphism. Its legs are the pole and the zero, in this order, in separate blocks. -/
@[expose]
def toGlobalShtuka : TwoLegShtuka ha pole zero r ⥤ GlobalShtuka ha id r ![pole, zero] :=
  GlobalShtuka.lift (toModificationChain ha pole zero r)
    (NatIso.ofComponents (fun E ↦ E.frobeniusIso) fun φ ↦ φ.frobeniusIso_comm.symm)

@[simp] theorem toGlobalShtuka_obj_chain (E : TwoLegShtuka ha pole zero r) :
    ((toGlobalShtuka ha pole zero r).obj E).chain = (toModificationChain ha pole zero r).obj E :=
  (rfl)

@[simp] theorem toGlobalShtuka_obj_frobeniusIso (E : TwoLegShtuka ha pole zero r) :
    ((toGlobalShtuka ha pole zero r).obj E).frobeniusIso = E.frobeniusIso :=
  GlobalShtuka.lift_obj_frobeniusIso _ _ E

@[simp] theorem toGlobalShtuka_map_hom_hom {E F : TwoLegShtuka ha pole zero r} (φ : E ⟶ F) :
    ((toGlobalShtuka ha pole zero r).map φ).hom.hom = (toModificationChain ha pole zero r).map φ :=
  (rfl)

instance : (toGlobalShtuka ha pole zero r).Faithful where
  map_injective h := hom_ext_of_hom₁ <| congrArg (fun θ ↦ θ.hom.hom.app 1) h

/-- If `X` is separated and smooth of relative dimension one, a morphism between the global shtukas
of two two-leg shtukas commutes with the elementary modifications, because it does so away from the
graphs of the legs. -/
instance [IsSeparated f] [SmoothOfRelativeDimension 1 f] :
    (toGlobalShtuka ha pole zero r).Full where
  map_surjective {E F} φ := by
    have h₀ := φ.hom.hom.comm 0
    have h₁ := (CommSq.mk (φ.hom.hom.comm 1)).horiz_inv.w
    have hσ := GlobalShtuka.frobeniusIso_hom_app_last φ
    rw [toGlobalShtuka_obj_frobeniusIso, toGlobalShtuka_obj_frobeniusIso] at hσ
    -- The bundles of the two chains are those of `E` and `F` by definition, and so are the
    -- modifications, up to inverting the second one.
    refine ⟨{ hom₀ := φ.hom.hom.app 0, hom₁ := φ.hom.hom.app 1, hom₂ := φ.hom.hom.app 2
              map₀₁_comm := ?_, map₂₁_comm := ?_, frobeniusIso_comm := hσ }, ?_⟩
    · exact (FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 0))).map_injective
        ((Functor.map_comp _ _ _).trans (h₀.trans (Functor.map_comp _ _ _).symm))
    · exact (FiniteLocallyFreeSheaf.pullback (ι (legsCompl id ![pole, zero] 1))).map_injective
        ((Functor.map_comp _ _ _).trans (h₁.trans (Functor.map_comp _ _ _).symm))
    · ext1 j
      fin_cases j <;> rfl

/-- The global shtuka of a two-leg shtuka satisfies the two minuscule bounds. -/
theorem isTwoLeg_toGlobalShtuka_obj (E : TwoLegShtuka ha pole zero r) :
    GlobalShtuka.isTwoLeg ha pole zero r ((toGlobalShtuka ha pole zero r).obj E) :=
  GlobalShtuka.isTwoLeg_iff.mpr
    ⟨E.isElementaryModification_map₀₁.extendsToElementaryModification _,
      E.isElementaryModification_map₂₁.extendsToElementaryModification _⟩

/-- **The essential image of two-leg shtukas** in global shtukas with the same legs consists of
those satisfying the two minuscule bounds: the modifications extend to elementary modifications
`E₀ ⟶ E₁` and `E₂ ⟶ E₁` along the graphs of the pole and of the zero. -/
theorem essImage_toGlobalShtuka :
    (toGlobalShtuka ha pole zero r).essImage = GlobalShtuka.isTwoLeg ha pole zero r := by
  ext E
  constructor
  · rintro ⟨T, ⟨e⟩⟩
    obtain ⟨h₀, h₁⟩ := GlobalShtuka.isTwoLeg_iff.mp (isTwoLeg_toGlobalShtuka_obj T)
    let c := (GlobalShtuka.forget ha id r ![pole, zero]).mapIso e
    let i (j : Fin 3) := (ModificationChain.bundleFunctor r _ j ⋙
      FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree _ r).mapIso c
    exact GlobalShtuka.isTwoLeg_iff.mpr ⟨h₀.of_iso (i 0) (i 1) (c.hom.comm 0),
      h₁.of_iso (i 2) (i 1) (CommSq.mk (c.hom.comm 1)).horiz_inv.w⟩
  · intro hE
    obtain ⟨h₀, h₁⟩ := GlobalShtuka.isTwoLeg_iff.mp hE
    obtain ⟨j, hj, hj'⟩ := FiniteLocallyFreeSheaf.extendsToElementaryModification_iff.mp h₀
    obtain ⟨t, ht, ht'⟩ := FiniteLocallyFreeSheaf.extendsToElementaryModification_iff.mp h₁
    let T : TwoLegShtuka ha pole zero r :=
      { E₀ := (E.chain.bundle 0).obj
        E₁ := (E.chain.bundle 1).obj
        E₂ := (E.chain.bundle 2).obj
        rank₀ := (E.chain.bundle 0).rank_apply
        rank₁ := (E.chain.bundle 1).rank_apply
        map₀₁ := j
        map₂₁ := t
        frobeniusIso := E.frobeniusIso
        isElementaryModification_map₀₁ := hj
        isElementaryModification_map₂₁ := ht }
    let c : (toModificationChain ha pole zero r).obj T ≅ E.chain :=
      toModificationChainIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (comp_map_id_eq_map_id_comp hj') (comp_map_id_eq_map_id_comp ht')
    have hc₀ : c.hom.app 0 = 𝟙 _ := toModificationChainIsoMk_hom_app_zero _ _ _ _ _
    have hc₂ : c.hom.app (Fin.last 2) = 𝟙 _ := toModificationChainIsoMk_hom_app_two _ _ _ _ _
    refine ⟨T, ⟨GlobalShtuka.isoMk c ?_⟩⟩
    rw [toGlobalShtuka_obj_frobeniusIso]
    exact FiniteLocallyFreeSheaf.comp_eq_pullback_map_comp_of_eq_id E.frobeniusIso.hom hc₀ hc₂

variable (ha pole zero r) in
/-- If `X` is separated and smooth of relative dimension one, two-leg shtukas with given pole and
zero are equivalent to the global shtukas with these legs that satisfy the two minuscule bounds. -/
@[expose]
def equivalenceIsTwoLeg [IsSeparated f] [SmoothOfRelativeDimension 1 f] :
    TwoLegShtuka ha pole zero r ≌ (GlobalShtuka.isTwoLeg ha pole zero r).FullSubcategory :=
  (toGlobalShtuka ha pole zero r).toEssImage.asEquivalence.trans
    (ObjectProperty.fullSubcategoryCongr essImage_toGlobalShtuka)

@[simp] theorem equivalenceIsTwoLeg_functor_obj_obj [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (E : TwoLegShtuka ha pole zero r) :
    ((equivalenceIsTwoLeg ha pole zero r).functor.obj E).obj =
      (toGlobalShtuka ha pole zero r).obj E := (rfl)

@[simp] theorem equivalenceIsTwoLeg_functor_map_hom [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {E F : TwoLegShtuka ha pole zero r} (φ : E ⟶ F) :
    ((equivalenceIsTwoLeg ha pole zero r).functor.map φ).hom =
      (toGlobalShtuka ha pole zero r).map φ := (rfl)

section BaseChange

variable [IsSeparated f] (φ : S' ⟶ S) {pole' zero' : S' ⟶ Over.mk f} (hp : φ ≫ pole = pole')
  (hz : φ ≫ zero = zero')

include hp hz in
/-- The complements of the graphs of the base-changed pole and zero lie over those of the graphs of
the pole and the zero. -/
theorem legsCompl_le_preimage (j : Fin 2) :
    legsCompl id ![pole', zero'] j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl id ![pole, zero] j :=
  (legsCompl_eq_preimage_of_comp_eq id φ (Fin.forall_fin_two.mpr ⟨hp, hz⟩) j).le

/-- The chain of the base change of a two-leg shtuka is the pullback of its chain. The isomorphism
is the identity on the three bundles. -/
def toModificationChainObjBaseChangeIso (E : TwoLegShtuka ha pole zero r) :
    (toModificationChain ha pole' zero' r).obj ((baseChange φ hp hz).obj E) ≅
      (ModificationChain.pullback (baseChangeMap f φ) (legsCompl_le_preimage φ hp hz)).obj
        ((toModificationChain ha pole zero r).obj E) :=
  toModificationChainIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (comp_map_id_eq_map_id_comp
      (Scheme.Hom.pullbackOpenHom_map _ (legsCompl_le_preimage φ hp hz 0) E.map₀₁).symm)
    (comp_map_id_eq_map_id_comp
      (map_pullback_map_eq_inv_pullbackOpenHom_inv _ (legsCompl_le_preimage φ hp hz 1) E.map₂₁))

@[simp] theorem toModificationChainObjBaseChangeIso_hom_app_zero (E : TwoLegShtuka ha pole zero r) :
    (toModificationChainObjBaseChangeIso φ hp hz E).hom.app 0 = 𝟙 _ := (rfl)

@[simp] theorem toModificationChainObjBaseChangeIso_hom_app_one (E : TwoLegShtuka ha pole zero r) :
    (toModificationChainObjBaseChangeIso φ hp hz E).hom.app 1 = 𝟙 _ := (rfl)

@[simp] theorem toModificationChainObjBaseChangeIso_hom_app_two (E : TwoLegShtuka ha pole zero r) :
    (toModificationChainObjBaseChangeIso φ hp hz E).hom.app 2 = 𝟙 _ := (rfl)

@[simp] theorem toModificationChainObjBaseChangeIso_inv_app_zero (E : TwoLegShtuka ha pole zero r) :
    (toModificationChainObjBaseChangeIso φ hp hz E).inv.app 0 = 𝟙 _ := (rfl)

@[simp] theorem toModificationChainObjBaseChangeIso_inv_app_one (E : TwoLegShtuka ha pole zero r) :
    (toModificationChainObjBaseChangeIso φ hp hz E).inv.app 1 = 𝟙 _ := (rfl)

@[simp] theorem toModificationChainObjBaseChangeIso_inv_app_two (E : TwoLegShtuka ha pole zero r) :
    (toModificationChainObjBaseChangeIso φ hp hz E).inv.app 2 = 𝟙 _ := (rfl)

/-- **The comparison with global shtukas commutes with base change** along `φ : S' ⟶ S`. The
isomorphism is the identity on the three bundles. -/
def baseChangeCompToGlobalShtukaIso :
    baseChange φ hp hz ⋙ toGlobalShtuka ha pole' zero' r ≅
      toGlobalShtuka ha pole zero r ⋙ GlobalShtuka.baseChange φ (legsCompl_le_preimage φ hp hz) :=
  GlobalShtuka.natIsoMk
    (NatIso.ofComponents (toModificationChainObjBaseChangeIso φ hp hz) fun φ ↦ by
      ext1 j
      -- On every bundle both sides are the pulled-back map composed with an identity.
      fin_cases j <;> exact (Category.comp_id _).trans (Category.id_comp _).symm) fun E ↦ by
    simp only [Functor.comp_obj, toGlobalShtuka_obj_frobeniusIso,
      GlobalShtuka.baseChange_obj_frobeniusIso]
    -- The Frobenius isomorphism of the base change of a two-leg shtuka is the same composite.
    exact FiniteLocallyFreeSheaf.comp_eq_pullback_map_comp_of_eq_id
      ((baseChange φ hp hz).obj E).frobeniusIso.hom
      (toModificationChainObjBaseChangeIso_hom_app_zero φ hp hz E)
      (toModificationChainObjBaseChangeIso_hom_app_two φ hp hz E)

@[simp] theorem baseChangeCompToGlobalShtukaIso_hom_app_hom_hom (E : TwoLegShtuka ha pole zero r) :
    ((baseChangeCompToGlobalShtukaIso φ hp hz).hom.app E).hom.hom =
      (toModificationChainObjBaseChangeIso φ hp hz E).hom :=
  GlobalShtuka.natIsoMk_hom_app_hom_hom _ _ E

@[simp] theorem baseChangeCompToGlobalShtukaIso_inv_app_hom_hom (E : TwoLegShtuka ha pole zero r) :
    ((baseChangeCompToGlobalShtukaIso φ hp hz).inv.app E).hom.hom =
      (toModificationChainObjBaseChangeIso φ hp hz E).inv :=
  GlobalShtuka.natIsoMk_inv_app_hom_hom _ _ E

end BaseChange

end TwoLegShtuka

end
end TauCeti.AlgebraicGeometry
