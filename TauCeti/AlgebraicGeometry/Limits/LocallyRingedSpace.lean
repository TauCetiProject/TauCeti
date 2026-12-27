/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks

import Mathlib.AlgebraicGeometry.Limits
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GlueMorphisms

/-!
# Fibre products of schemes are fibre products of locally ringed spaces

The fibre product `X ×_S Y` of schemes has its universal property for morphisms from every
locally ringed space `T`, not only from schemes: the inclusion of schemes into locally ringed
spaces preserves fibre products (`AlgebraicGeometry.Scheme.isPullback_toLRSHom`). It also preserves
the terminal object `Spec ℤ`, hence all finite limits.

For affine schemes this is the adjunction between global sections and `Spec`, which holds on all
locally ringed spaces. In general, `X ×_S Y` is covered by open subschemes `U ×_W V` with `U`, `V`
and `W` affine. A morphism `l : T ⟶ X ×_S Y` sends the open set where the two projections of `l`
lie in `U` and `V` into `U ×_W V`. So two morphisms with the same projections agree near every
point, and a pair of morphisms to `X` and `Y` over `S` lifts to `X ×_S Y` near every point; by
uniqueness the local lifts glue.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

namespace Scheme

/-- A cartesian square of affine schemes is cartesian in locally ringed spaces. -/
private theorem isPullback_toLRSHom_of_isAffine {P X Y S : Scheme.{u}} [IsAffine P] [IsAffine X]
    [IsAffine Y] [IsAffine S] {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (h : IsPullback fst snd f g) :
    IsPullback fst.toLRSHom snd.toLRSHom f.toLRSHom g.toLRSHom := by
  -- The square of spectra of global sections is cartesian in schemes, hence so is the square of
  -- global sections in the opposite of rings, and `Spec` is a right adjoint.
  have h₁ : IsPullback (Scheme.Spec.map fst.appTop.op) (Scheme.Spec.map snd.appTop.op)
      (Scheme.Spec.map f.appTop.op) (Scheme.Spec.map g.appTop.op) :=
    h.of_iso P.isoSpec X.isoSpec Y.isoSpec S.isoSpec (isoSpec_hom_naturality _).symm
      (isoSpec_hom_naturality _).symm (isoSpec_hom_naturality _).symm
      (isoSpec_hom_naturality _).symm
  have h₂ : IsPullback fst.appTop.op snd.appTop.op f.appTop.op g.appTop.op :=
    IsPullback.of_map Scheme.Spec (by rw [← op_comp, ← op_comp, ← Hom.comp_appTop,
      ← Hom.comp_appTop, h.w]) h₁
  have : Spec.toLocallyRingedSpace.{u}.IsRightAdjoint :=
    ⟨_, ⟨ΓSpec.locallyRingedSpaceAdjunction⟩⟩
  have h₃ := h₂.map Spec.toLocallyRingedSpace.{u}
  let e (Z : Scheme.{u}) [IsAffine Z] := forgetToLocallyRingedSpace.mapIso Z.isoSpec.symm
  have he {Z W : Scheme.{u}} [IsAffine Z] [IsAffine W] (k : Z ⟶ W) :
      Spec.toLocallyRingedSpace.map k.appTop.op ≫ (e W).hom = (e Z).hom ≫ k.toLRSHom :=
    -- `Spec.toLocallyRingedSpace.map φ.op` is `(Spec.map φ).toLRSHom` by definition, and `toLRSHom`
    -- sends composites to composites by definition.
    congrArg Hom.toLRSHom (isoSpec_inv_naturality k)
  exact h₃.of_iso (e P) (e X) (e Y) (e S) (he fst) (he snd) (he f) (he g)

variable {P X Y S : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- Charts of a fibre product: if `x` and `y` have the same image in `S`, there are affine open
neighbourhoods `U` of `x` and `V` of `y` such that `fst⁻¹ U ⊓ snd⁻¹ V` is the fibre product of `U`
and `V` over some affine open `W`, also in locally ringed spaces. -/
private theorem exists_isPullback_chart (h : IsPullback fst snd f g) {x : X} {y : Y}
    (hxy : f x = g y) :
    ∃ (U : X.Opens) (V : Y.Opens) (W : S.Opens) (hU : U ≤ f ⁻¹ᵁ W) (hV : V ≤ g ⁻¹ᵁ W)
      (h₁ : fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V ≤ fst ⁻¹ᵁ U) (h₂ : fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V ≤ snd ⁻¹ᵁ V),
      x ∈ U ∧ y ∈ V ∧
      IsPullback (fst.resLE U _ h₁).toLRSHom (snd.resLE V _ h₂).toLRSHom
        (f.resLE W U hU).toLRSHom (g.resLE W V hV).toLRSHom := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := f ⁻¹ᵁ W) hxW
  obtain ⟨V, hV, hyV, hVW⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := g ⁻¹ᵁ W)
    (show g y ∈ W from hxy ▸ hxW)
  have hp := Hom.isPullback_resLE h hVW hUW rfl
  have : IsAffine W := hW
  have : IsAffine U := hU
  have : IsAffine V := hV
  have : IsAffine (fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V : P.Opens) := .of_isIso hp.isoPullback.hom
  exact ⟨U, V, W, hUW, hVW, inf_le_left, inf_le_right, hxU, hyV,
    isPullback_toLRSHom_of_isAffine hp⟩

/-- A morphism of locally ringed spaces into a scheme whose image lies in an open subset `U` factors
through the open subscheme `U`. -/
private theorem exists_comp_ι_eq {T : LocallyRingedSpace.{u}} (l : T ⟶ X.toLocallyRingedSpace)
    (U : X.Opens) (hl : ∀ t, l.base t ∈ U) : ∃ m : T ⟶ U.toScheme.toLocallyRingedSpace,
      m ≫ U.ι.toLRSHom = l :=
  have hr : Set.range l.base ⊆ Set.range U.ι.toLRSHom.base := by
    rintro _ ⟨t, rfl⟩
    -- `U.ι` and `U.ι.toLRSHom` have the same map on points by definition.
    exact U.range_ι.ge (hl t)
  ⟨LocallyRingedSpace.IsOpenImmersion.lift _ l hr,
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _⟩

/-- The restriction of a morphism of schemes to open subschemes is compatible with the inclusions,
as morphisms of locally ringed spaces. -/
@[reassoc]
private theorem resLE_toLRSHom_comp_ι_toLRSHom (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) :
    (f.resLE U V e).toLRSHom ≫ U.ι.toLRSHom = V.ι.toLRSHom ≫ f.toLRSHom := by
  rw [← Hom.comp_toLRSHom, ← Hom.comp_toLRSHom, f.resLE_comp_ι e]

/-- The two composites of a commutative square of locally ringed spaces, whose second maps are
morphisms of schemes, agree at every point. -/
private theorem apply_base_eq_of_comp_toLRSHom_eq {T : LocallyRingedSpace.{u}}
    {a : T ⟶ X.toLocallyRingedSpace} {b : T ⟶ Y.toLocallyRingedSpace}
    (h : a ≫ f.toLRSHom = b ≫ g.toLRSHom) (t : T) : f (a.base t) = g (b.base t) := by
  have ht := congrArg (fun k ↦ k.base t) h
  simp only [LocallyRingedSpace.comp_base, TopCat.comp_app] at ht
  -- The map on points of a morphism of schemes is that of its `toLRSHom` by definition.
  exact ht

/-- Two morphisms from a locally ringed space to a fibre product of schemes agree if their
projections do. -/
private theorem hom_ext_of_isPullback (h : IsPullback fst snd f g) {T : LocallyRingedSpace.{u}}
    {l l' : T ⟶ P.toLocallyRingedSpace} (h₁ : l ≫ fst.toLRSHom = l' ≫ fst.toLRSHom)
    (h₂ : l ≫ snd.toLRSHom = l' ≫ snd.toLRSHom) : l = l' := by
  have hw (t : T) : f (fst (l.base t)) = g (snd (l.base t)) := by
    rw [← Hom.comp_apply, ← Hom.comp_apply, h.w]
  choose U V W hU hV e₁ e₂ hx hy hp using fun t ↦ exists_isPullback_chart h (hw t)
  let N (t : T) : TopologicalSpace.Opens T := (Opens.map l.base).obj (fst ⁻¹ᵁ U t ⊓ snd ⁻¹ᵁ V t)
  refine LocallyRingedSpace.hom_ext_of_ofRestrict N
    (TopologicalSpace.Opens.ext <| Set.eq_univ_of_forall fun t ↦
      TopologicalSpace.Opens.mem_iSup.mpr ⟨t, hx t, hy t⟩) fun t ↦ ?_
  have hl' (s : T) (hs : s ∈ N t) : l'.base s ∈ fst ⁻¹ᵁ U t ⊓ snd ⁻¹ᵁ V t := by
    rw [Opens.mem_inf, Hom.mem_preimage, Hom.mem_preimage,
      ← apply_base_eq_of_comp_toLRSHom_eq h₁, ← apply_base_eq_of_comp_toLRSHom_eq h₂]
    exact hs
  obtain ⟨m, hm⟩ := exists_comp_ι_eq (T.ofRestrict (N t).isOpenEmbedding ≫ l)
    (fst ⁻¹ᵁ U t ⊓ snd ⁻¹ᵁ V t) fun s ↦ s.property
  obtain ⟨m', hm'⟩ := exists_comp_ι_eq (T.ofRestrict (N t).isOpenEmbedding ≫ l') _
    fun s ↦ hl' s.val s.property
  have : m = m' := (hp t).hom_ext
    ((cancel_mono (U t).ι.toLRSHom).mp (by
      rw [Category.assoc, Category.assoc, resLE_toLRSHom_comp_ι_toLRSHom,
        reassoc_of% hm, reassoc_of% hm', h₁]))
    ((cancel_mono (V t).ι.toLRSHom).mp (by
      rw [Category.assoc, Category.assoc, resLE_toLRSHom_comp_ι_toLRSHom,
        reassoc_of% hm, reassoc_of% hm', h₂]))
  rw [← hm, ← hm', this]

/-- A pair of compatible morphisms from a locally ringed space to schemes `X` and `Y` over `S`
lifts, near every point, to the fibre product of `X` and `Y`. -/
private theorem exists_local_lift (h : IsPullback fst snd f g) {T : LocallyRingedSpace.{u}}
    (a : T ⟶ X.toLocallyRingedSpace) (b : T ⟶ Y.toLocallyRingedSpace)
    (hab : a ≫ f.toLRSHom = b ≫ g.toLRSHom) (t : T) :
    ∃ (N : TopologicalSpace.Opens T)
      (k : T.restrict N.isOpenEmbedding ⟶ P.toLocallyRingedSpace), t ∈ N ∧
      k ≫ fst.toLRSHom = T.ofRestrict N.isOpenEmbedding ≫ a ∧
      k ≫ snd.toLRSHom = T.ofRestrict N.isOpenEmbedding ≫ b := by
  obtain ⟨U, V, W, hU, hV, e₁, e₂, hx, hy, hp⟩ := exists_isPullback_chart h
    (x := a.base t) (y := b.base t) (apply_base_eq_of_comp_toLRSHom_eq hab t)
  let N : TopologicalSpace.Opens T := (Opens.map a.base).obj U ⊓ (Opens.map b.base).obj V
  obtain ⟨m, hm⟩ := exists_comp_ι_eq (T.ofRestrict N.isOpenEmbedding ≫ a) U fun s ↦ s.property.1
  obtain ⟨n, hn⟩ := exists_comp_ι_eq (T.ofRestrict N.isOpenEmbedding ≫ b) V fun s ↦ s.property.2
  have hmn : m ≫ (f.resLE W U hU).toLRSHom = n ≫ (g.resLE W V hV).toLRSHom := by
    refine (cancel_mono W.ι.toLRSHom).mp ?_
    rw [Category.assoc, Category.assoc, resLE_toLRSHom_comp_ι_toLRSHom,
      resLE_toLRSHom_comp_ι_toLRSHom, reassoc_of% hm, reassoc_of% hn, hab]
  refine ⟨N, hp.lift m n hmn ≫ (fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ V).ι.toLRSHom, ⟨hx, hy⟩, ?_, ?_⟩
  · rw [Category.assoc, ← resLE_toLRSHom_comp_ι_toLRSHom _ _ _ e₁, hp.lift_fst_assoc, hm]
  · rw [Category.assoc, ← resLE_toLRSHom_comp_ι_toLRSHom _ _ _ e₂, hp.lift_snd_assoc, hn]

/-- **Fibre products of schemes are fibre products of locally ringed spaces.** A cartesian square of
schemes is cartesian in the category of locally ringed spaces. -/
theorem isPullback_toLRSHom (h : IsPullback fst snd f g) :
    IsPullback fst.toLRSHom snd.toLRSHom f.toLRSHom g.toLRSHom := by
  have key {T : LocallyRingedSpace.{u}} (a : T ⟶ X.toLocallyRingedSpace)
      (b : T ⟶ Y.toLocallyRingedSpace) (hab : a ≫ f.toLRSHom = b ≫ g.toLRSHom) :
      ∃ l : T ⟶ P.toLocallyRingedSpace, l ≫ fst.toLRSHom = a ∧ l ≫ snd.toLRSHom = b := by
    choose N k ht hk₁ hk₂ using exists_local_lift h a b hab
    have hN : ⨆ t, N t = ⊤ := TopologicalSpace.Opens.ext <| Set.eq_univ_of_forall fun t ↦
      TopologicalSpace.Opens.mem_iSup.mpr ⟨t, ht t⟩
    -- The local lifts agree on overlaps, since a lift is determined by its projections.
    have hk (s t : T) : T.restrictHomOfLE (inf_le_left : N s ⊓ N t ≤ N s) ≫ k s =
        T.restrictHomOfLE inf_le_right ≫ k t :=
      hom_ext_of_isPullback h (by simp [hk₁]) (by simp [hk₂])
    exact ⟨LocallyRingedSpace.glueMorphisms N hN k hk,
      LocallyRingedSpace.hom_ext_of_ofRestrict N hN fun t ↦ by simp [hk₁],
      LocallyRingedSpace.hom_ext_of_ofRestrict N hN fun t ↦ by simp [hk₂]⟩
  refine ⟨⟨by rw [← Hom.comp_toLRSHom, ← Hom.comp_toLRSHom, h.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (key s.fst s.snd s.condition).choose)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.1)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.2) fun s m hm₁ hm₂ ↦ ?_⟩⟩
  exact hom_ext_of_isPullback h (hm₁.trans (key s.fst s.snd s.condition).choose_spec.1.symm)
    (hm₂.trans (key s.fst s.snd s.condition).choose_spec.2.symm)

/-- The inclusion of schemes into locally ringed spaces preserves fibre products. -/
instance preservesLimitsOfShape_walkingCospan_forgetToLocallyRingedSpace :
    PreservesLimitsOfShape WalkingCospan forgetToLocallyRingedSpace.{u} :=
  -- `forgetToLocallyRingedSpace.map f` is `f.toLRSHom` by definition.
  preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f g _ ↦
    ⟨_, _, _, .of_hasPullback f g, isPullback_toLRSHom (.of_hasPullback f g)⟩

/-- The inclusion of schemes into locally ringed spaces preserves finite limits. -/
instance preservesFiniteLimits_forgetToLocallyRingedSpace :
    PreservesFiniteLimits forgetToLocallyRingedSpace.{u} := by
  have : Spec.toLocallyRingedSpace.{u}.IsRightAdjoint :=
    ⟨_, ⟨ΓSpec.locallyRingedSpaceAdjunction⟩⟩
  -- `Spec ℤ` is terminal in locally ringed spaces, as the image of a terminal object under the
  -- right adjoint `Spec`.
  have h : IsTerminal (forgetToLocallyRingedSpace.obj (Spec (.of (ULift.{u} ℤ)))) :=
    (terminalOpOfInitial CommRingCat.isInitial).isTerminalObj Spec.toLocallyRingedSpace.{u} _
  have : PreservesLimit (Functor.empty.{0} Scheme.{u}) forgetToLocallyRingedSpace.{u} :=
    preservesLimit_of_preserves_limit_cone specULiftZIsTerminal
      ((isLimitMapConeEmptyConeEquiv _ _).symm h)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal forgetToLocallyRingedSpace.{u}
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

end Scheme

end AlgebraicGeometry
