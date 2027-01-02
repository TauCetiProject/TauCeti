/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Plus.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Stalk.GlobalSections
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
public import Mathlib.CategoryTheory.HomCongr

/-!
# Recovering Huber-pair maps from affinoid morphisms

For complete Hausdorff Huber pairs, pullback on global sections of a pre-adic morphism
`Spa(B,B⁺) → Spa(A,A⁺)` gives a continuous ring homomorphism `A → B`. Its pullback on
valuations is the original map on points, and it preserves the plus rings. Thus it is a
morphism of Huber pairs. Recovery respects identity and composition, so an isomorphism of
spectra induces a ring isomorphism of the coefficient rings, continuous in both directions
(`TauCeti.ValuationSpectrum.presentationLimitRingEquivOfIso`).

This is the global-sections direction of the correspondence between affinoid morphisms and
Huber-pair morphisms. It supplies the ring map to which a quotient factorisation can be applied.
No sheaf condition is required for this direction of the correspondence.

More generally, a morphism `f : X ⟶ Spa(A,A⁺)` from any object of `𝒱^pre` has a global-sections
map `A → 𝒪_X(X)` (`TauCeti.ValuationSpectrum.presentationLimitAppTop`). For an affinoid source
`X = Spa(B,B⁺)` it is the recovered map `A → B` up to the identification of `B` with the global
sections, so the two have the same kernel. This is the form in which the factorisation property
of closed immersions is stated for sources that are not affinoid.

The global-sections map is natural in the source (`presentationLimitAppTop_comp`) and carries
`A⁺` into the integral sections `𝒪_X⁺(X)` (`presentationLimitAppTop_mem_plus`). Conversely, an
integral global section of `Spa(B,B⁺)` lies in `B⁺` (`presentationLimitPreAdicSpaceTopIso_hom_mem`).

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1 and §8.3.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition

universe u

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
  (P : PairOfDefinition A) (Aplus : Subring A)
  (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (hP : P.ringOfDefinition ≤ Aplus)

/-- The global sections of the pre-adic spectrum of a complete Hausdorff pair are its
coefficient ring, as a topological ring. -/
noncomputable def presentationLimitPreAdicSpaceTopIso :
    ((presentationLimitPreAdicSpace P Aplus hAplus hP).toPresheafedSpace.presheaf.obj
      (Opposite.op ⊤)).obj ≅ _root_.TopCommRingCat.of A :=
  TopCommRingCat.isCompleteSeparated.ι.mapIso
    (eqToIso (presentationLimitPresheaf_obj P Aplus (Opposite.op ⊤)) ≪≫
      presentationLimitTopIso Aplus hAplus) ≪≫
    eqToIso (CompleteSeparatedTopCommRingCat.of_obj A)

/-- The inverse global-sections isomorphism is the canonical coefficient map. -/
@[simp]
theorem presentationLimitPreAdicSpaceTopIso_inv :
    (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv =
      eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
        TopCommRingCat.isCompleteSeparated.ι.map (toPresentationLimit (P := P) Aplus ⊤) ≫
          eqToHom (congrArg ObjectProperty.FullSubcategory.obj
            (presentationLimitPresheaf_obj P Aplus (Opposite.op ⊤)).symm) := by
  simp only [presentationLimitPreAdicSpaceTopIso, Iso.trans_inv,
    Functor.mapIso_inv, presentationLimitTopIso_inv]
  erw [Functor.map_comp]
  erw [eqToIso.inv, eqToIso.inv]
  erw [eqToHom_map TopCommRingCat.isCompleteSeparated.ι
    (presentationLimitPresheaf_obj P Aplus (Opposite.op ⊤)).symm]
  rfl

/-- The global-sections isomorphism of `Spa(A, A⁺)` followed by its inverse, applied through the
underlying ring maps, is the identity. -/
theorem presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply
    (s : ((presentationLimitPreAdicSpace P Aplus hAplus hP).toPresheafedSpace.presheaf.obj
      (Opposite.op ⊤)).obj) :
    (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv.val
      ((presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).hom.val s) = s :=
  -- The underlying ring map `.val` of a `TopCommRingCat` morphism is its coercion to a function.
  Iso.hom_inv_id_apply (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP) s

-- This equality compares the native topological-ring isomorphism with the coefficient map
-- used by the stalk-valuation API; the presheaf-object equalities supply the transports.
private theorem topIso_inv_comp_germ
    (x : presentationLimitPreAdicSpace P Aplus hAplus hP) :
    ((forget₂ _root_.TopCommRingCat CommRingCat).map
        (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv ≫
      (presentationLimitPreAdicSpace P Aplus hAplus hP).toRingPresheafedSpace.presheaf.germ
        ⊤ x (Opens.mem_top x)).hom = presentationLimitGlobalGerm P Aplus x := by
  erw [presentationLimitPreAdicSpaceTopIso_inv, presentationLimitGlobalGerm_def]
  apply congrArg CommRingCat.Hom.hom
  erw [Functor.map_comp, Functor.map_comp]
  erw [eqToHom_map, eqToHom_map, Category.assoc, Category.assoc]

section AppTop

variable {X : PreAdicSpace.{u}}

/-- The global-sections map `A → 𝒪_X(X)` of a morphism `f : X ⟶ Spa(A, A⁺)` of pre-adic spaces
into the pre-adic spectrum of a complete Hausdorff pair: the component of `f` on the whole space,
precomposed with the identification of `A` with the global sections of `Spa(A, A⁺)`. It is the
analogue of Mathlib's `AlgebraicGeometry.Scheme.Hom.appTop` for a target `Spec A`. -/
noncomputable def presentationLimitAppTop
    (f : X ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP) :
    A →+* (X.toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj :=
  ((presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv ≫
    TopCommRingCat.isCompleteSeparated.ι.map
      (PresheafedSpace.Γ.map (PreAdicSpace.forgetToPresheafedSpace.map f).op)).val

/-- The global-sections map of `f : X ⟶ Spa(A, A⁺)` is the component of `f` on the whole space,
precomposed with the identification of `A` with the global sections of `Spa(A, A⁺)`. -/
theorem presentationLimitAppTop_def
    (f : X ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP) :
    presentationLimitAppTop P Aplus hAplus hP f =
      ((presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv ≫
        TopCommRingCat.isCompleteSeparated.ι.map
          (PresheafedSpace.Γ.map (PreAdicSpace.forgetToPresheafedSpace.map f).op)).val :=
  (rfl)

/-- The global-sections map of a morphism `f` into `Spa(A, A⁺)` is `f^♯` precomposed with the
identification of `A` with the global sections of `Spa(A, A⁺)`. -/
theorem presentationLimitAppTop_eq_appTop_comp
    (f : X ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP) :
    presentationLimitAppTop P Aplus hAplus hP f =
      f.appTop.comp (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv.val := by
  rw [presentationLimitAppTop_def, PreAdicSpace.Hom.appTop_def]
  -- A composite in `TopCommRingCat` is by definition the composite of the underlying ring maps.
  rfl

/-- The global-sections map of `h ≫ f` is that of `f` followed by `h^♯`. -/
@[simp]
theorem presentationLimitAppTop_comp {W : PreAdicSpace.{u}} (h : W ⟶ X)
    (f : X ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP) :
    presentationLimitAppTop P Aplus hAplus hP (h ≫ f) =
      h.appTop.comp (presentationLimitAppTop P Aplus hAplus hP f) := by
  rw [presentationLimitAppTop_eq_appTop_comp, presentationLimitAppTop_eq_appTop_comp,
    PreAdicSpace.Hom.appTop_comp, RingHom.comp_assoc]

/-- The identification of `A` with the global sections of `Spa(A, A⁺)` is the global-sections
map of the identity. -/
@[simp]
theorem presentationLimitAppTop_id :
    presentationLimitAppTop P Aplus hAplus hP (𝟙 _) =
      (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv.val := by
  rw [presentationLimitAppTop_eq_appTop_comp, PreAdicSpace.Hom.appTop_id, RingHom.id_comp]

/-- Precomposing a morphism into `Spa(A, A⁺)` with any morphism `h : W ⟶ X` can only enlarge the
kernel of its global-sections map, since the global-sections map of `h ≫ f` is that of `f`
followed by restriction of sections along `h`. -/
theorem ker_presentationLimitAppTop_le_comp {W : PreAdicSpace.{u}} (h : W ⟶ X)
    (f : X ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP) :
    RingHom.ker (presentationLimitAppTop P Aplus hAplus hP f) ≤
      RingHom.ker (presentationLimitAppTop P Aplus hAplus hP (h ≫ f)) := by
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  rw [presentationLimitAppTop_comp, RingHom.comp_apply, ha]
  exact map_zero _

/-- Taking the germ of the global pullback of a coefficient is the same as pulling back its
coefficient germ along the stalk map. This holds for an arbitrary pre-adic source. -/
theorem presentationLimitAppTop_comp_germ
    (f : X ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP) (x : X) :
    (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom.comp
        (presentationLimitAppTop P Aplus hAplus hP f) =
      (f.stalkMap x).hom.comp (presentationLimitGlobalGerm P Aplus (f.base x)) := by
  rw [presentationLimitAppTop_def, ← topIso_inv_comp_germ P Aplus hAplus hP (f.base x),
    PreAdicSpace.Hom.stalkMap_def]
  have hg := PresheafedSpace.stalkMap_germ (PreAdicSpace.toRingPresheafedSpaceHom f.toHom)
    ⊤ x (Opens.mem_top _)
  exact congrArg CommRingCat.Hom.hom
    ((Category.assoc _ _ _).trans (congrArg
      (fun k ↦ (forget₂ _root_.TopCommRingCat CommRingCat).map
        (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv ≫ k) hg.symm))

/-- The image of a point under a morphism into an affinoid spectrum is obtained by pulling its
stalk valuation back along the global-sections map followed by the germ map. -/
theorem base_eq_comap_presentationLimitAppTop
    (f : X ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP) (x : X) :
    (f.base x : spa Aplus).val =
      comap (presentationLimitAppTop P Aplus hAplus hP f)
        (comap (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom
          (X.stalkValuation x)) := by
  calc
    (f.base x : spa Aplus).val =
        comap (presentationLimitGlobalGerm P Aplus (f.base x))
          ((presentationLimitPreAdicSpace P Aplus hAplus hP).stalkValuation (f.base x)) :=
      ((congrArg (comap (presentationLimitGlobalGerm P Aplus (f.base x)))
        (presentationLimitPreAdicSpace_stalkValuation P Aplus hAplus hP (f.base x))).trans
          (comap_presentationLimitGlobalGerm P Aplus hAplus hP (f.base x))).symm
    _ = comap ((f.stalkMap x).hom.comp (presentationLimitGlobalGerm P Aplus (f.base x)))
        (X.stalkValuation x) := by
      rw [f.stalkValuation_eq_comap]
      exact (congrFun (comap_comp (presentationLimitGlobalGerm P Aplus (f.base x))
        (f.stalkMap x).hom) (X.stalkValuation x)).symm
    _ = comap (presentationLimitAppTop P Aplus hAplus hP f)
        (comap (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom
          (X.stalkValuation x)) := by
      rw [← presentationLimitAppTop_comp_germ]
      exact congrFun (comap_comp (presentationLimitAppTop P Aplus hAplus hP f)
        (X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom) (X.stalkValuation x)

/-- A coefficient has value at most `1` at the image of a point `x` exactly when the germ at `x`
of its global pullback has stalk value at most `1`. -/
theorem base_vle_one_iff_germ_presentationLimitAppTop
    (f : X ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP) (x : X) (a : A) :
    (f.base x : spa Aplus).val.toValuativeRel.vle a 1 ↔
      (X.stalkValuation x).toValuativeRel.vle
        ((X.toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x)).hom
          (presentationLimitAppTop P Aplus hAplus hP f a)) 1 := by
  rw [base_eq_comap_presentationLimitAppTop, comap_vle]
  -- The source section ring is also the section ring of its ring-valued presheaf, but `rw`
  -- does not unfold the forgetful functor enough to identify the carrier of the inner comap.
  -- The two sides then differ only in that carrier.
  erw [comap_vle, map_one, map_one]
  exact Iff.rfl

/-- Pullback on global sections carries the plus ring of the target pair into the integral
sections of the source. No sheaf condition on either space is required. -/
theorem presentationLimitAppTop_mem_plus
    (f : X ⟶ presentationLimitPreAdicSpace P Aplus hAplus hP) {a : A} (ha : a ∈ Aplus) :
    presentationLimitAppTop P Aplus hAplus hP f a ∈ X.plusSubring ⊤ :=
  PreAdicSpace.mem_plusSubring_iff.mpr fun x _ ↦
    (base_vle_one_iff_germ_presentationLimitAppTop P Aplus hAplus hP f x a).mp
      (((mem_spa_iff Aplus (f.base x : spa Aplus).val).mp (f.base x : spa Aplus).property).2 a ha)

/-- The pullback of a section `s` of `𝒪_X` over an open `U` along a morphism `f : Spa(A, A⁺) ⟶ X`
landing in `U` is given by an element `a` of `A`: at every point `z`, the germ of `a` is the image
of the germ of `s` under the stalk map of `f`. -/
theorem exists_presentationLimitGlobalGerm_eq_stalkMap_germ
    (f : presentationLimitPreAdicSpace P Aplus hAplus hP ⟶ X) {U : Opens X}
    (hf : Set.range f.base ⊆ U) (s : X.toRingPresheafedSpace.presheaf.obj (Opposite.op U)) :
    ∃ a : A, ∀ z, presentationLimitGlobalGerm P Aplus z a =
      f.stalkMap z (X.toRingPresheafedSpace.presheaf.germ U (f.base z) (hf ⟨z, rfl⟩) s) := by
  have hU : (⊤ : Opens (presentationLimitPreAdicSpace P Aplus hAplus hP)) ≤
      (Opens.map f.base).obj U := fun z _ ↦ hf ⟨z, rfl⟩
  -- the pullback of `s`, restricted to the whole space, is a global section of `Spa(A, A⁺)`
  let t := (presentationLimitPreAdicSpace P Aplus hAplus hP).toRingPresheafedSpace.presheaf.map
    (homOfLE hU).op ((PreAdicSpace.toRingPresheafedSpaceHom f.toHom).c.app (Opposite.op U) s)
  refine ⟨(presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).hom.val t, fun z ↦ ?_⟩
  -- `z` is a point of the space, but the germ lemmas expect a point of `toRingPresheafedSpace`, and
  -- the global sections of the ring presheaf are those of the presheaf of topological rings. Both
  -- pairs of types agree only up to unfolding, so `rw`/`simp` cannot match these lemmas and their
  -- equations are chained by elaboration
  refine (RingHom.congr_fun (topIso_inv_comp_germ P Aplus hAplus hP z).symm _).trans ?_
  refine Eq.trans ?_ (f.stalkMap_germ_apply U z (hf ⟨z, rfl⟩) s).symm
  refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply _ (homOfLE hU) z (Opens.mem_top z) _)
  exact congrArg (CommRingCat.Hom.hom ((presentationLimitPreAdicSpace P Aplus hAplus
    hP).toRingPresheafedSpace.presheaf.germ ⊤ z (Opens.mem_top z)))
    (presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply P Aplus hAplus hP t)

/-- Let `f : Spa(A, A⁺) ⟶ X` be a morphism and `z` a point of `Spa(A, A⁺)`. If the germs at `z` of
`a, b ∈ A` are the images of the germs `p, q` at `f z` under the stalk map of `f`, then
`v(p) ≤ v(q)` for the stalk valuation at `f z` exactly when `z(a) ≤ z(b)`. -/
theorem stalkValuation_vle_iff_of_presentationLimitGlobalGerm_eq
    (f : presentationLimitPreAdicSpace P Aplus hAplus hP ⟶ X)
    {z : presentationLimitPreAdicSpace P Aplus hAplus hP}
    {p q : X.toRingPresheafedSpace.presheaf.stalk (f.base z)} {a b : A}
    (ha : presentationLimitGlobalGerm P Aplus z a = f.stalkMap z p)
    (hb : presentationLimitGlobalGerm P Aplus z b = f.stalkMap z q) :
    (X.stalkValuation (f.base z)).toValuativeRel.vle p q ↔
      (z : spa Aplus).val.toValuativeRel.vle a b := by
  rw [f.stalkValuation_eq_comap z, comap_vle, presentationLimitPreAdicSpace_stalkValuation]
  refine Iff.trans ?_ (Iff.of_eq (congrArg (fun v : Spv A ↦ v.toValuativeRel.vle a b)
    (comap_presentationLimitGlobalGerm P Aplus hAplus hP z)))
  -- `z` is a point of the space, but the germ and the stalk map live at a point of
  -- `toRingPresheafedSpace`. The two types agree only up to unfolding, so after this rewrite the
  -- two sides differ only in the type of the stalk, and `rw` cannot close the goal by itself
  rw [comap_vle, ha, hb]
  exact Iff.rfl

end AppTop

variable {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  (P' : PairOfDefinition B) (Bplus : Subring B)
  (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b) (hP' : P'.ringOfDefinition ≤ Bplus)

-- The construction uses Mathlib's `PresheafedSpace.Γ` and `Iso.homCongr` with the topological
-- isomorphism `presentationLimitTopIso`; preservation of plus rings below uses the
-- characterisation of open integrally closed subrings by valuations in `mem_of_forall_vle_one`.
private noncomputable def globalSectionsPullback
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP) :
    _root_.TopCommRingCat.of A ⟶ _root_.TopCommRingCat.of B :=
  (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).homCongr
    (presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP')
    (TopCommRingCat.isCompleteSeparated.ι.map (PresheafedSpace.Γ.map
      (PreAdicSpace.forgetToPresheafedSpace.map f).op))

/-- The continuous ring homomorphism `A → B` obtained by pullback on global sections from a
morphism `Spa(B,B⁺) → Spa(A,A⁺)` of complete affinoid pre-adic spectra. -/
noncomputable def presentationLimitHomRingHom
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP) : A →+* B :=
  ((forget₂ _root_.TopCommRingCat CommRingCat).map
    (globalSectionsPullback P Aplus hAplus hP P' Bplus hBplus hP' f)).hom

/-- The recovered ring homomorphism is the map on global sections transported through the
canonical topological ring isomorphisms. -/
theorem presentationLimitHomRingHom_def
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP) :
    presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f =
      ((forget₂ _root_.TopCommRingCat CommRingCat).map
        ((presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).homCongr
          (presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP')
          (TopCommRingCat.isCompleteSeparated.ι.map
            (PresheafedSpace.Γ.map (PreAdicSpace.forgetToPresheafedSpace.map f).op)))).hom :=
  (rfl)

/-- Recovery produces a continuous ring homomorphism. -/
theorem continuous_presentationLimitHomRingHom
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP) :
    Continuous (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f) :=
  (globalSectionsPullback P Aplus hAplus hP P' Bplus hBplus hP' f).property

/-- For a morphism of complete affinoid pre-adic spectra, the recovered ring homomorphism `A → B`
is the global-sections map `A → 𝒪(Spa(B, B⁺))` followed by the identification of the global
sections of `Spa(B, B⁺)` with `B`. -/
theorem presentationLimitHomRingHom_eq_comp_presentationLimitAppTop
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP) :
    presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f =
      (presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP').hom.val.comp
        (presentationLimitAppTop P Aplus hAplus hP f) := by
  rw [presentationLimitHomRingHom_def, Iso.homCongr_apply]
  rfl

/-- For a morphism of complete affinoid pre-adic spectra, the recovered ring homomorphism `A → B`
and the global-sections map `A → 𝒪(Spa(B, B⁺))` have the same kernel: they differ by the
identification of `B` with the global sections of `Spa(B, B⁺)`. -/
theorem ker_presentationLimitHomRingHom
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP) :
    RingHom.ker (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f) =
      RingHom.ker (presentationLimitAppTop P Aplus hAplus hP f) := by
  rw [presentationLimitHomRingHom_eq_comp_presentationLimitAppTop]
  refine RingHom.ker_comp_of_injective _ (Function.LeftInverse.injective (g :=
    (presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP').inv.val) fun b ↦ ?_)
  exact Iso.hom_inv_id_apply (presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP') b

/-- The global germs commute with the ring map of a morphism of affinoid pre-adic spectra. -/
theorem presentationLimitGlobalGerm_comp_presentationLimitHomRingHom
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP)
    (x : presentationLimitPreAdicSpace P' Bplus hBplus hP') :
    (presentationLimitGlobalGerm P' Bplus x).comp
        (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f) =
      (f.stalkMap x).hom.comp (presentationLimitGlobalGerm P Aplus (f.base x)) := by
  rw [presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
    ← topIso_inv_comp_germ P' Bplus hBplus hP' x,
    ← presentationLimitAppTop_comp_germ]
  ext a
  -- The forgetful functor and ring-hom composition obscure the isomorphism cancellation
  -- from `rw`; expose their pointwise application before using the categorical inverse law.
  change (presentationLimitPreAdicSpace P' Bplus hBplus hP').toRingPresheafedSpace.presheaf.germ
    ⊤ x (Opens.mem_top x) ((presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP').inv
    ((presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP').hom
      (presentationLimitAppTop P Aplus hAplus hP f a))) = _
  rw [Iso.hom_inv_id_apply]
  rfl

/-- The residue-field map of a morphism `Spa B ⟶ Spa A` is compatible with its ring map
`A →+* B`. -/
theorem residueFieldMap_residue_presentationLimitGlobalGerm
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP)
    (x : presentationLimitPreAdicSpace P' Bplus hBplus hP') (a : A) :
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hAplus hP (f.base x)
    letI := isLocalRing_stalk_presentationLimitPresheafInCommRingCat hBplus hP' x
    f.residueFieldMap x
        (IsLocalRing.residue _ (presentationLimitGlobalGerm P Aplus (f.base x) a)) =
      IsLocalRing.residue _ (presentationLimitGlobalGerm P' Bplus x
        (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f a)) := by
  refine (PreAdicSpace.Hom.residueFieldMap_residue f x _).trans ?_
  exact congrArg (IsLocalRing.residue _) (DFunLike.congr_fun
    (presentationLimitGlobalGerm_comp_presentationLimitHomRingHom P Aplus hAplus hP P' Bplus
      hBplus hP' f x) a).symm

/-- The map on points of an affinoid pre-adic morphism is pullback along its recovered ring
homomorphism. Equality is in the valuation spectrum, so no representative value group is chosen. -/
@[simp]
theorem base_eq_comap_presentationLimitHomRingHom
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP)
    (x : presentationLimitPreAdicSpace P' Bplus hBplus hP') :
    (f.base x : spa Aplus).val =
      comap (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f)
        (x : spa Bplus).val := by
  calc
    (f.base x : spa Aplus).val =
        comap
          (((presentationLimitPreAdicSpace P' Bplus hBplus hP').toRingPresheafedSpace.presheaf.germ
            ⊤ x (Opens.mem_top x)).hom.comp (presentationLimitAppTop P Aplus hAplus hP f))
          ((presentationLimitPreAdicSpace P' Bplus hBplus hP').stalkValuation x) :=
      (base_eq_comap_presentationLimitAppTop P Aplus hAplus hP f x).trans
        (congrFun (comap_comp (presentationLimitAppTop P Aplus hAplus hP f)
          ((presentationLimitPreAdicSpace P' Bplus hBplus hP').toRingPresheafedSpace.presheaf.germ
            ⊤ x (Opens.mem_top x)).hom)
          ((presentationLimitPreAdicSpace P' Bplus hBplus hP').stalkValuation x)).symm
    _ = comap ((presentationLimitGlobalGerm P' Bplus x).comp
        (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f))
        ((presentationLimitPreAdicSpace P' Bplus hBplus hP').stalkValuation x) := by
      rw [presentationLimitAppTop_comp_germ,
        presentationLimitGlobalGerm_comp_presentationLimitHomRingHom]
      rfl
    _ = comap (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f)
        (x : spa Bplus).val :=
      (congrFun (comap_comp
        (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f)
        (presentationLimitGlobalGerm P' Bplus x))
        ((presentationLimitPreAdicSpace P' Bplus hBplus hP').stalkValuation x)).trans
        (congrArg (comap (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f))
          ((congrArg (comap (presentationLimitGlobalGerm P' Bplus x))
            (presentationLimitPreAdicSpace_stalkValuation P' Bplus hBplus hP' x)).trans
              (comap_presentationLimitGlobalGerm P' Bplus hBplus hP' x)))

/-- The identity morphism recovers the identity ring homomorphism. -/
@[simp]
theorem presentationLimitHomRingHom_id :
    presentationLimitHomRingHom P Aplus hAplus hP P Aplus hAplus hP
      (𝟙 (presentationLimitPreAdicSpace P Aplus hAplus hP)) = RingHom.id A := by
  have htop : globalSectionsPullback P Aplus hAplus hP P Aplus hAplus hP
      (𝟙 (presentationLimitPreAdicSpace P Aplus hAplus hP)) =
      𝟙 (_root_.TopCommRingCat.of A) := by
    rw [globalSectionsPullback]
    have hi := (PreAdicSpace.forgetToPresheafedSpace.op ⋙ PresheafedSpace.Γ ⋙
      TopCommRingCat.isCompleteSeparated.ι).map_id
      (Opposite.op (presentationLimitPreAdicSpace P Aplus hAplus hP))
    exact (congrArg (fun g ↦ (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv ≫ g ≫
      (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).hom) hi).trans
      ((congrArg (fun g ↦ (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv ≫ g)
        (Category.id_comp (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).hom)).trans
          (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).inv_hom_id)
  exact congrArg (fun g ↦ ((forget₂ _root_.TopCommRingCat CommRingCat).map g).hom) htop

variable {C : Type u} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
  [IsTopologicalRing C] [CompleteSpace C] [T0Space C]
  (P'' : PairOfDefinition C) (Cplus : Subring C)
  (hCplus : ∀ ⦃c⦄, c ∈ Cplus → IsPowerBounded c) (hP'' : P''.ringOfDefinition ≤ Cplus)

/-- Recovery from global sections is contravariant with respect to composition. -/
@[simp]
theorem presentationLimitHomRingHom_comp
    (f : presentationLimitPreAdicSpace P'' Cplus hCplus hP'' ⟶
      presentationLimitPreAdicSpace P' Bplus hBplus hP')
    (g : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP) :
    presentationLimitHomRingHom P Aplus hAplus hP P'' Cplus hCplus hP'' (f ≫ g) =
      (presentationLimitHomRingHom P' Bplus hBplus hP' P'' Cplus hCplus hP'' f).comp
        (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' g) := by
  have hc := (PreAdicSpace.forgetToPresheafedSpace.op ⋙ PresheafedSpace.Γ ⋙
    TopCommRingCat.isCompleteSeparated.ι).map_comp g.op f.op
  have htop := (congrArg ((presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP).homCongr
    (presentationLimitPreAdicSpaceTopIso P'' Cplus hCplus hP'')) hc).trans
    (Iso.homCongr_comp (presentationLimitPreAdicSpaceTopIso P Aplus hAplus hP)
      (presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP')
      (presentationLimitPreAdicSpaceTopIso P'' Cplus hCplus hP'') _ _)
  exact congrArg (fun k ↦ ((forget₂ _root_.TopCommRingCat CommRingCat).map k).hom) htop

/-- An isomorphism `Spa(B, B⁺) ≅ Spa(A, A⁺)` of pre-adic spectra of complete Hausdorff pairs
induces, by pullback on global sections, a ring isomorphism `A ≃+* B`, continuous in both
directions (`continuous_presentationLimitRingEquivOfIso` and
`continuous_presentationLimitRingEquivOfIso_symm`). No sheaf condition is required. -/
noncomputable def presentationLimitRingEquivOfIso
    (e : presentationLimitPreAdicSpace P' Bplus hBplus hP' ≅
      presentationLimitPreAdicSpace P Aplus hAplus hP) : A ≃+* B :=
  RingEquiv.ofRingHom (presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' e.hom)
    (presentationLimitHomRingHom P' Bplus hBplus hP' P Aplus hAplus hP e.inv)
    (by rw [← presentationLimitHomRingHom_comp, e.hom_inv_id, presentationLimitHomRingHom_id])
    (by rw [← presentationLimitHomRingHom_comp, e.inv_hom_id, presentationLimitHomRingHom_id])

/-- The underlying ring homomorphism of `presentationLimitRingEquivOfIso` is the global-sections
pullback along `e.hom`. -/
@[simp]
theorem coe_presentationLimitRingEquivOfIso
    (e : presentationLimitPreAdicSpace P' Bplus hBplus hP' ≅
      presentationLimitPreAdicSpace P Aplus hAplus hP) :
    (presentationLimitRingEquivOfIso P Aplus hAplus hP P' Bplus hBplus hP' e : A →+* B) =
      presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' e.hom :=
  (rfl)

/-- The inverse of `presentationLimitRingEquivOfIso` is the global-sections pullback along
`e.inv`. -/
@[simp]
theorem coe_presentationLimitRingEquivOfIso_symm
    (e : presentationLimitPreAdicSpace P' Bplus hBplus hP' ≅
      presentationLimitPreAdicSpace P Aplus hAplus hP) :
    ((presentationLimitRingEquivOfIso P Aplus hAplus hP P' Bplus hBplus hP' e).symm : B →+* A) =
      presentationLimitHomRingHom P' Bplus hBplus hP' P Aplus hAplus hP e.inv :=
  (rfl)

/-- `presentationLimitRingEquivOfIso` acts on elements by the global-sections pullback along
`e.hom`. -/
@[simp]
theorem presentationLimitRingEquivOfIso_apply
    (e : presentationLimitPreAdicSpace P' Bplus hBplus hP' ≅
      presentationLimitPreAdicSpace P Aplus hAplus hP) (a : A) :
    presentationLimitRingEquivOfIso P Aplus hAplus hP P' Bplus hBplus hP' e a =
      presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' e.hom a :=
  (rfl)

/-- The inverse of `presentationLimitRingEquivOfIso` acts on elements by the global-sections
pullback along `e.inv`. -/
@[simp]
theorem presentationLimitRingEquivOfIso_symm_apply
    (e : presentationLimitPreAdicSpace P' Bplus hBplus hP' ≅
      presentationLimitPreAdicSpace P Aplus hAplus hP) (b : B) :
    (presentationLimitRingEquivOfIso P Aplus hAplus hP P' Bplus hBplus hP' e).symm b =
      presentationLimitHomRingHom P' Bplus hBplus hP' P Aplus hAplus hP e.inv b :=
  (rfl)

/-- The ring isomorphism induced by an isomorphism of spectra is continuous. -/
theorem continuous_presentationLimitRingEquivOfIso
    (e : presentationLimitPreAdicSpace P' Bplus hBplus hP' ≅
      presentationLimitPreAdicSpace P Aplus hAplus hP) :
    Continuous (presentationLimitRingEquivOfIso P Aplus hAplus hP P' Bplus hBplus hP' e) :=
  continuous_presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' e.hom

/-- The inverse of the ring isomorphism induced by an isomorphism of spectra is continuous. -/
theorem continuous_presentationLimitRingEquivOfIso_symm
    (e : presentationLimitPreAdicSpace P' Bplus hBplus hP' ≅
      presentationLimitPreAdicSpace P Aplus hAplus hP) :
    Continuous (presentationLimitRingEquivOfIso P Aplus hAplus hP P' Bplus hBplus hP' e).symm :=
  continuous_presentationLimitHomRingHom P' Bplus hBplus hP' P Aplus hAplus hP e.inv

variable [IsHuberRing B]

/-- **Integral global sections of `Spa(B, B⁺)` lie in `B⁺`**: a global section of the
spectrum of a complete Hausdorff Huber pair whose value at every point is at most `1` is, under
the identification of the global sections with `B`, an element of `B⁺`. -/
theorem presentationLimitPreAdicSpaceTopIso_hom_mem
    (hopen : IsOpen (Bplus : Set B)) [IsIntegrallyClosedIn Bplus B]
    {s : ((presentationLimitPreAdicSpace P' Bplus hBplus hP').toPresheafedSpace.presheaf.obj
      (Opposite.op ⊤)).obj}
    (hs : s ∈ (presentationLimitPreAdicSpace P' Bplus hBplus hP').plusSubring ⊤) :
    (presentationLimitPreAdicSpaceTopIso P' Bplus hBplus hP').hom.val s ∈ Bplus := by
  apply mem_of_forall_vle_one hopen
  intro v hv
  let x : presentationLimitPreAdicSpace P' Bplus hBplus hP' := ⟨v, hv⟩
  have hx := PreAdicSpace.mem_plusSubring_iff.mp hs x (Opens.mem_top x)
  rw [← presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply P' Bplus hBplus hP' s,
    ← presentationLimitAppTop_id] at hx
  -- The identity acts trivially on points and the point `x` has underlying valuation `v`, so the
  -- left side of `base_vle_one_iff_germ_presentationLimitAppTop` at `𝟙 _` and `x` is the goal.
  exact (base_vle_one_iff_germ_presentationLimitAppTop P' Bplus hBplus hP' (𝟙 _) x _).mpr hx

/-- The recovered ring map carries the source plus ring into the target plus ring when the
latter is open and integrally closed. -/
theorem presentationLimitHomRingHom_mem_plus
    (hopen : IsOpen (Bplus : Set B)) [IsIntegrallyClosedIn Bplus B]
    (f : presentationLimitPreAdicSpace P' Bplus hBplus hP' ⟶
      presentationLimitPreAdicSpace P Aplus hAplus hP) {a : A} (ha : a ∈ Aplus) :
    presentationLimitHomRingHom P Aplus hAplus hP P' Bplus hBplus hP' f a ∈ Bplus := by
  rw [presentationLimitHomRingHom_eq_comp_presentationLimitAppTop, RingHom.comp_apply]
  exact presentationLimitPreAdicSpaceTopIso_hom_mem P' Bplus hBplus hP' hopen
    (presentationLimitAppTop_mem_plus P Aplus hAplus hP f ha)

variable [IsHuberRing A]
/-- A morphism between the pre-adic spectra of complete Hausdorff Huber pairs determines a
continuous morphism of the Huber pairs, by pullback on global sections. -/
noncomputable def presentationLimitHomPairHom (S : Pair A) (T : Pair B)
    (hS : P.ringOfDefinition ≤ S.plus) (hT : P'.ringOfDefinition ≤ T.plus)
    (f : presentationLimitPreAdicSpace P' T.plus T.isRingOfIntegralElements.isPowerBounded_of_mem
      hT ⟶
      presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hS) :
    Pair.Hom S T where
  toRingHom := presentationLimitHomRingHom P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hS
    P' T.plus T.isRingOfIntegralElements.isPowerBounded_of_mem hT f
  continuous_toRingHom := (globalSectionsPullback P S.plus
    S.isRingOfIntegralElements.isPowerBounded_of_mem hS P' T.plus
    T.isRingOfIntegralElements.isPowerBounded_of_mem hT f).property
  map_mem_plus _ ha := by
    have := T.isRingOfIntegralElements.isIntegrallyClosedIn
    exact presentationLimitHomRingHom_mem_plus P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hS P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT T.isRingOfIntegralElements.isOpen f ha

/-- The underlying ring map of the recovered Huber-pair map is the recovered section map. -/
@[simp]
theorem presentationLimitHomPairHom_toRingHom (S : Pair A) (T : Pair B)
    (hS : P.ringOfDefinition ≤ S.plus) (hT : P'.ringOfDefinition ≤ T.plus)
    (f : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶
      presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hS) :
    (presentationLimitHomPairHom P P' S T hS hT f).toRingHom =
      presentationLimitHomRingHom P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hS
        P' T.plus T.isRingOfIntegralElements.isPowerBounded_of_mem hT f :=
  (rfl)

/-- The identity pre-adic morphism recovers the identity Huber-pair morphism. -/
@[simp]
theorem presentationLimitHomPairHom_id (S : Pair A) (hS : P.ringOfDefinition ≤ S.plus) :
    presentationLimitHomPairHom P P S S hS hS
      (𝟙 (presentationLimitPreAdicSpace P S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hS)) = Pair.Hom.id S := by
  apply Pair.Hom.ext
  simp

/-- Recovery of Huber-pair morphisms is contravariant with respect to composition. -/
@[simp]
theorem presentationLimitHomPairHom_comp [IsHuberRing C]
    (S : Pair A) (T : Pair B) (U : Pair C)
    (hS : P.ringOfDefinition ≤ S.plus) (hT : P'.ringOfDefinition ≤ T.plus)
    (hU : P''.ringOfDefinition ≤ U.plus)
    (f : presentationLimitPreAdicSpace P'' U.plus
      U.isRingOfIntegralElements.isPowerBounded_of_mem hU ⟶
      presentationLimitPreAdicSpace P' T.plus T.isRingOfIntegralElements.isPowerBounded_of_mem hT)
    (g : presentationLimitPreAdicSpace P' T.plus
      T.isRingOfIntegralElements.isPowerBounded_of_mem hT ⟶
      presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hS) :
    presentationLimitHomPairHom P P'' S U hS hU (f ≫ g) =
      (presentationLimitHomPairHom P' P'' T U hT hU f).comp
        (presentationLimitHomPairHom P P' S T hS hT g) := by
  apply Pair.Hom.ext
  simp

end TauCeti.ValuationSpectrum

end
