/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.EffectiveEpi.Types
import TauCeti.CategoryTheory.EffectiveEpi.Colimit
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Connected
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Quasicompact and quasiseparated objects and morphisms of a topos

In a topos, the covering families of an object `X` are the effective epimorphic families
`Y i ⟶ X`. Following SGA 4 VI, an object `X` is *quasicompact* if every such family has a finite
subfamily that is still effective epimorphic, and *quasiseparated* if the fibre product of any two
quasicompact objects over `X` is quasicompact. A morphism `f : Y ⟶ X` is *quasicompact* if its base
change along every map from a quasicompact object has quasicompact source, and *quasiseparated* if
its diagonal `Y ⟶ Y ×_X Y` is quasicompact.

The definitions make sense in any category, and are stated in that generality; they are meant for
Grothendieck topoi, where effective epimorphic families are the jointly epimorphic ones. Coherent
(quasicompact and quasiseparated) objects are the finiteness condition on objects used, for
instance, to define locally weakly contractible and algebraic topoi.

Quasicompactness of an object is not quasicompactness of its map to the terminal object: the
identity of every object is a quasicompact morphism, while in sheaves on an infinite discrete
space the terminal sheaf is not a quasicompact object. When the terminal object is quasicompact,
an object whose map to it is quasicompact is itself quasicompact
(`TauCeti.Topos.isQuasicompact_of_isTerminal`).

## Main definitions

* `TauCeti.Topos.IsQuasicompact X`: every effective epimorphic family onto `X` has a finite
  effective epimorphic subfamily.
* `TauCeti.Topos.IsQuasiseparated X`: fibre products over `X` of quasicompact objects are
  quasicompact.
* `TauCeti.Topos.quasicompact`: the quasicompact morphisms, as a `MorphismProperty`.
* `TauCeti.Topos.quasiseparated`: the quasiseparated morphisms, whose diagonal is quasicompact.

## Main results

* `TauCeti.Topos.isQuasicompact_of_isInitial`: an initial object is quasicompact. When initial
  objects are strict, as in a topos, it is also quasiseparated
  (`TauCeti.Topos.isQuasiseparated_of_isInitial`).
* `TauCeti.Topos.IsQuasicompact.exists_comp_ι_app_eq`: a morphism from a quasicompact object to a
  filtered colimit of subobjects factors through one of them, when such colimits are exact.
* Quasicompact morphisms contain the identities and are stable under composition and base change;
  hence so are quasiseparated morphisms, through Mathlib's `MorphismProperty.diagonal`. Every
  monomorphism is quasiseparated (`TauCeti.Topos.monomorphisms_le_quasiseparated`).
* `TauCeti.Topos.IsQuasiseparated.of_mono`: a subobject of a quasiseparated object is
  quasiseparated.
* `TauCeti.Topos.IsQuasiseparated.isQuasicompact_of_isPullback_comp`: refining one leg of a fibre
  product through a quasiseparated object by a quasicompact object preserves quasicompactness.
* `TauCeti.Topos.isQuasicompact_of_quasicompact`: the source of a quasicompact morphism with
  quasicompact target is quasicompact. In particular, if the terminal object is quasicompact, an
  object whose map to it is quasicompact is quasicompact
  (`TauCeti.Topos.isQuasicompact_of_isTerminal`).
* `TauCeti.Topos.isQuasicompact_iff_finite`: in the topos of sets, an object is quasicompact if and
  only if it is finite. Every set is quasiseparated (`TauCeti.Topos.isQuasiseparated_type`) and
  every map of sets is quasiseparated (`TauCeti.Topos.quasiseparated_type`).

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *Théorie des topos et cohomologie étale des schémas*
  (SGA 4), Exposé VI, Définitions 1.1, 1.7 and 1.13.
-/

public section

open CategoryTheory Limits MorphismProperty

universe v u

namespace TauCeti.Topos

variable {C : Type u} [Category.{v} C]

/-- An object `X` is *quasicompact* if every effective epimorphic family onto `X`, indexed by a
type in the universe of morphisms, has a finite subfamily which is effective epimorphic. -/
def IsQuasicompact (X : C) : Prop :=
  ∀ ⦃ι : Type v⦄ (Y : ι → C) (π : (i : ι) → Y i ⟶ X), EffectiveEpiFamily Y π →
    ∃ s : Finset ι, EffectiveEpiFamily (fun i : s ↦ Y i) (fun i ↦ π i)

/-- An object `X` is *quasiseparated* if every fibre product over `X` of two quasicompact objects
is quasicompact. -/
def IsQuasiseparated (X : C) : Prop :=
  ∀ ⦃Y Z W : C⦄ (f : Y ⟶ X) (g : Z ⟶ X) (fst : W ⟶ Y) (snd : W ⟶ Z),
    IsPullback fst snd f g → IsQuasicompact Y → IsQuasicompact Z → IsQuasicompact W

/-- A morphism `f : Y ⟶ X` is *quasicompact* if for every morphism `g : Z ⟶ X` from a
quasicompact object, the fibre product `Z ×_X Y` is quasicompact. -/
def quasicompact : MorphismProperty C := fun _ X f ↦
  ∀ ⦃Z W : C⦄ (g : Z ⟶ X) (fst : W ⟶ Z) (snd : W ⟶ _), IsPullback fst snd g f →
    IsQuasicompact Z → IsQuasicompact W

/-- A morphism is *quasiseparated* if its diagonal is quasicompact. -/
def quasiseparated [HasPullbacks C] : MorphismProperty C := quasicompact.diagonal

theorem isQuasicompact_iff (X : C) :
    IsQuasicompact X ↔ ∀ ⦃ι : Type v⦄ (Y : ι → C) (π : (i : ι) → Y i ⟶ X),
      EffectiveEpiFamily Y π →
        ∃ s : Finset ι, EffectiveEpiFamily (fun i : s ↦ Y i) (fun i ↦ π i) :=
  Iff.rfl

theorem isQuasiseparated_iff (X : C) :
    IsQuasiseparated X ↔ ∀ ⦃Y Z W : C⦄ (f : Y ⟶ X) (g : Z ⟶ X) (fst : W ⟶ Y) (snd : W ⟶ Z),
      IsPullback fst snd f g → IsQuasicompact Y → IsQuasicompact Z → IsQuasicompact W :=
  Iff.rfl

theorem quasicompact_iff {X Y : C} (f : Y ⟶ X) :
    quasicompact f ↔ ∀ ⦃Z W : C⦄ (g : Z ⟶ X) (fst : W ⟶ Z) (snd : W ⟶ Y),
      IsPullback fst snd g f → IsQuasicompact Z → IsQuasicompact W :=
  Iff.rfl

theorem quasiseparated_iff [HasPullbacks C] {X Y : C} (f : Y ⟶ X) :
    quasiseparated f ↔ quasicompact (pullback.diagonal f) :=
  Iff.rfl

/-- Quasicompactness is invariant under isomorphism. -/
theorem IsQuasicompact.of_iso {X X' : C} (e : X ≅ X') (hX : IsQuasicompact X) :
    IsQuasicompact X' := by
  intro ι Y π _
  obtain ⟨s, _⟩ := hX Y (fun i ↦ π i ≫ e.inv) inferInstance
  refine ⟨s, ?_⟩
  simpa using (inferInstance :
    EffectiveEpiFamily (fun i : s ↦ Y i) (fun i ↦ (π i ≫ e.inv) ≫ e.hom))

theorem isQuasicompact_iff_of_iso {X X' : C} (e : X ≅ X') :
    IsQuasicompact X ↔ IsQuasicompact X' :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- An initial object is quasicompact: the empty subfamily of any family onto it is effective
epimorphic. -/
theorem isQuasicompact_of_isInitial {X : C} (hX : IsInitial X) : IsQuasicompact X := by
  intro ι Y π _
  refine ⟨∅, ⟨⟨{ desc := fun _ _ ↦ hX.to _, fac := fun _ _ i ↦ ?_, uniq := ?_ }⟩⟩⟩
  · exact (Finset.notMem_empty _ i.property).elim
  · exact fun _ _ _ _ ↦ hX.hom_ext _ _

/-- In a category with strict initial objects, an initial object is quasiseparated. -/
theorem isQuasiseparated_of_isInitial [HasStrictInitialObjects C] {X : C} (hX : IsInitial X) :
    IsQuasiseparated X :=
  -- A fibre product over `X` maps to `X`, so it is initial too.
  fun _ _ _ f _ fst _ _ _ _ ↦ isQuasicompact_of_isInitial (IsInitial.ofStrict (fst ≫ f) hX)

/-- A morphism from a quasicompact object to the colimit of a filtered diagram, all of whose
coprojections are monomorphisms, factors through one of the coprojections, provided that colimits
of this shape are exact. -/
theorem IsQuasicompact.exists_comp_ι_app_eq {X : C} (hX : IsQuasicompact X) [HasPullbacks C]
    {K : Type v} [Category* K] [IsFiltered K] [HasColimitsOfShape K C]
    [HasExactColimitsOfShape K C] {F : K ⥤ C} {c : Cocone F} (hc : IsColimit c)
    [∀ k, Mono (c.ι.app k)] (f : X ⟶ c.pt) :
    ∃ (k : K) (g : X ⟶ F.obj k), g ≫ c.ι.app k = f := by
  classical
  have : Mono c.ι := NatTrans.mono_of_mono_app _
  have := IsFiltered.isConnected K
  let P := pullback c.ι ((Functor.const K).map f)
  let π : P ⟶ (Functor.const K).obj X := pullback.snd c.ι ((Functor.const K).map f)
  have : Mono π := inferInstanceAs (Mono (pullback.snd c.ι ((Functor.const K).map f)))
  let p (k : K) : P.obj k ⟶ X := π.app k
  have (k : K) : Mono (p k) := (NatTrans.mono_iff_mono_app π).mp this k
  have hp {i j : K} (u : i ⟶ j) : P.map u ≫ p j = p i := (Cocone.mk X π).w u
  -- The pullbacks of the coprojections along `f` form a colimit cocone on `X`.
  have hπ : IsColimit (Cocone.mk X π) := hc.pullbackOfHasExactColimitsOfShape f
  have hfamily : EffectiveEpiFamily P.obj p := hπ.effectiveEpiFamily
  obtain ⟨s, hs⟩ := hX _ _ hfamily
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists s
  let a (i : s) : i.val ⟶ k := (hk i.property).some
  -- The pullback at an upper bound of the finite subfamily is all of `X`.
  have compat {Z : C} (i j : s) (g₁ : Z ⟶ P.obj i.val) (g₂ : Z ⟶ P.obj j.val)
      (h : g₁ ≫ p i.val = g₂ ≫ p j.val) : g₁ ≫ P.map (a i) = g₂ ≫ P.map (a j) := by
    rwa [← cancel_mono (p k), Category.assoc, Category.assoc, hp, hp]
  obtain ⟨r, hr⟩ : ∃ r : X ⟶ P.obj k, ∀ i : s, p i.val ≫ r = P.map (a i) :=
    ⟨_, EffectiveEpiFamily.fac (fun i : s ↦ P.obj i.val) (fun i ↦ p i.val)
      (fun i ↦ P.map (a i)) compat⟩
  have hrp : r ≫ p k = 𝟙 X :=
    EffectiveEpiFamily.hom_ext (fun i : s ↦ P.obj i.val) (fun i ↦ p i.val) _ _ fun i ↦ by
      rw [← Category.assoc, hr, hp, Category.comp_id]
  let q : P.obj k ⟶ F.obj k := (pullback.fst c.ι ((Functor.const K).map f)).app k
  have w : q ≫ c.ι.app k = p k ≫ f := by
    have h := NatTrans.congr_app
      (pullback.condition (f := c.ι) (g := (Functor.const K).map f)) k
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.const_map_app] at h
    exact h
  exact ⟨k, r ≫ q, by rw [Category.assoc, w, ← Category.assoc, hrp, Category.id_comp]⟩

/-- A subobject of a quasiseparated object is quasiseparated: a fibre product over the subobject
is also a fibre product over the ambient object. -/
theorem IsQuasiseparated.of_mono {X X' : C} (m : X' ⟶ X) [Mono m] (hX : IsQuasiseparated X) :
    IsQuasiseparated X' :=
  fun _ _ _ f g _ _ h hY hZ ↦ hX (f ≫ m) (g ≫ m) _ _ (h.comp_mono m) hY hZ

/-- Refining one leg of a fibre product through a quasiseparated object preserves quasicompactness:
if `G ×_F Z` and `U` are quasicompact and `G` is quasiseparated, then `U ×_F Z` is quasicompact for
every `m : U ⟶ G`, because it is the fibre product of `U` and `G ×_F Z` over `G`. -/
theorem IsQuasiseparated.isQuasicompact_of_isPullback_comp {F G Z P U W : C}
    (hG : IsQuasiseparated G) {a : G ⟶ F} {g : Z ⟶ F} {p : P ⟶ G} {q : P ⟶ Z}
    (sq : IsPullback p q a g) (hP : IsQuasicompact P) (hU : IsQuasicompact U) {m : U ⟶ G}
    {fst : W ⟶ U} {snd : W ⟶ Z} (t : IsPullback fst snd (m ≫ a) g) : IsQuasicompact W :=
  hG m p _ _ (.of_bot' t sq) hU hP

/-- Identities are quasicompact: a fibre product along an identity is isomorphic to the base. -/
instance : (quasicompact : MorphismProperty C).ContainsIdentities where
  id_mem _ _ _ g _ _ h hZ :=
    hZ.of_iso (h.isoIsPullback _ _ (IsPullback.of_id_fst (f := g))).symm

/-- Quasicompact morphisms are stable under base change, by pasting pullback squares. -/
instance : (quasicompact : MorphismProperty C).IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ f _ f' _} sq hg _ _ h fst snd t hZ :=
    hg (h ≫ f) fst (snd ≫ f') (t.flip.paste_horiz sq).flip hZ

/-- Quasicompact morphisms are stable under composition. -/
instance [HasPullbacks C] : (quasicompact : MorphismProperty C).IsStableUnderComposition where
  comp_mem {_ _ _} f g hf hg _ W h fst snd t hZ := by
    -- `Z ×_S X` is quasicompact since `g` is, and `W = Z ×_S Y` is its fibre product with `Y`
    -- over `X`, which is quasicompact since `f` is.
    have hP := hg h (pullback.fst h g) (pullback.snd h g) (.of_hasPullback h g) hZ
    let u : W ⟶ pullback h g := pullback.lift fst (snd ≫ f) (by simpa using t.w)
    exact hf (pullback.snd h g) u snd
      (IsPullback.of_bot (by simpa [u] using t.flip) (by simp [u])
        (IsPullback.of_hasPullback h g).flip).flip hP

/-- Every monomorphism is quasiseparated: its diagonal is an isomorphism. -/
theorem monomorphisms_le_quasiseparated [HasPullbacks C] :
    monomorphisms C ≤ quasiseparated := by
  rw [← diagonal_isomorphisms]
  exact fun _ _ f (_ : IsIso _) ↦ quasicompact.of_isIso (pullback.diagonal f)

/-- The source of a quasicompact morphism with quasicompact target is quasicompact: it is the
fibre product of the morphism with the identity of the target. -/
theorem isQuasicompact_of_quasicompact {X Y : C} (f : X ⟶ Y) (hY : IsQuasicompact Y)
    (hf : quasicompact f) : IsQuasicompact X :=
  hf (𝟙 Y) f (𝟙 X) (IsPullback.of_id_snd (f := f)) hY

/-- If the terminal object is quasicompact, every object whose map to it is quasicompact is
quasicompact. Without the assumption on the terminal object this fails: the identity of any
object is a quasicompact morphism. -/
theorem isQuasicompact_of_isTerminal {T X : C} (hT : IsTerminal T) (hTq : IsQuasicompact T)
    (hX : quasicompact (hT.from X)) : IsQuasicompact X :=
  isQuasicompact_of_quasicompact (hT.from X) hTq hX

/-! ### The topos of sets -/

/-- In the topos of sets, an object is quasicompact if and only if it is finite. -/
@[simp]
theorem isQuasicompact_iff_finite (X : Type u) : IsQuasicompact X ↔ Finite X := by
  simp only [isQuasicompact_iff, Types.effectiveEpiFamily_iff]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h (fun _ : X ↦ PUnit) (fun x ↦ TypeCat.ofHom fun _ ↦ x)
      fun x ↦ ⟨x, PUnit.unit, rfl⟩
    refine Finite.of_surjective (fun i : s ↦ (i : X)) fun x ↦ ?_
    obtain ⟨i, _, hi⟩ := hs x
    exact ⟨i, hi⟩
  · intro _ ι Y π hπ
    classical
    choose a y hy using hπ
    have := Fintype.ofFinite X
    refine ⟨Finset.univ.image a, fun x ↦ ⟨⟨a x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩,
      y x, hy x⟩⟩

/-- In the topos of sets, a monomorphism is quasicompact: a subset of a finite set is finite. -/
theorem monomorphisms_le_quasicompact_type : monomorphisms (Type u) ≤ quasicompact := by
  intro Y X f (_ : Mono f) Z W g fst snd h hZ
  rw [isQuasicompact_iff_finite] at hZ ⊢
  have : Mono fst := h.mono_fst_of_mono
  exact Finite.of_injective _ ((mono_iff_injective fst).mp this)

/-- In the topos of sets, every map is quasiseparated, its diagonal being a monomorphism. -/
theorem quasiseparated_type : (quasiseparated : MorphismProperty (Type u)) = ⊤ := by
  ext Y X f
  simp only [MorphismProperty.top_apply, iff_true]
  exact monomorphisms_le_quasicompact_type _ (monomorphisms.infer_property _)

/-- In the topos of sets, every object is quasiseparated: a fibre product of finite sets is
finite. -/
@[simp]
theorem isQuasiseparated_type (X : Type u) : IsQuasiseparated X := by
  intro Y Z W f g fst snd h hY hZ
  rw [isQuasicompact_iff_finite] at hY hZ ⊢
  refine Finite.of_injective (β := Y × Z) (fun w ↦ (fst w, snd w)) fun w w' hw ↦ ?_
  simp only [Prod.mk.injEq] at hw
  rw [← homOfElement_eq_iff]
  exact h.hom_ext (ConcreteCategory.hom_ext _ _ fun _ ↦ hw.1)
    (ConcreteCategory.hom_ext _ _ fun _ ↦ hw.2)

end TauCeti.Topos
