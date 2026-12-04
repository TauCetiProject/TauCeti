/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosedSubfunctor
public import TauCeti.RingTheory.Spectrum.Prime.BasicOpenCover

/-!
# Ideal sheaves of an LRS-scheme are closed subfunctors of its points functor

For an LRS-scheme `X` over `Spec R` and an ideal sheaf `I` of `X`, the points `Spec A ⟶ X` that
factor through the closed subscheme cut out by `I`, that is whose kernel contains `I`, form a
subfunctor of the points functor of `X`. This file shows that it is a closed subfunctor in the
native sense of `TauCeti.FunctorOfPoints.IsClosedSubfunctor`, and that `I ↦ (points through I)` is
an order-reversing isomorphism from ideal sheaves of `X` to closed subfunctors of its points
functor. It then characterizes closed immersions through points. These are comparison results: the
native theory does not use them.

At a point `x : Spec A ⟶ X` the closed subfunctor is cut out by the ideal of `A` of the pullback
ideal sheaf `I.comap x`, since `I ≤ ker (g ≫ x)` iff `I.comap x ≤ ker g`. Conversely, a closed
subfunctor `G` is cut out at the chart `Spec Γ(X, U) ⟶ X` of each affine open `U` by an ideal of
`Γ(X, U)`; these ideals are compatible with restriction to basic opens, so they form an ideal sheaf,
and membership in `G` and in its closed subfunctor are both Zariski-local and agree on charts. The
dictionary is with ideal sheaves, not closed subsets: `V(t²)` and `V(t)` in `𝔸¹` have the same
field-valued points but different closed subfunctors.

## Main declarations

* `TauCeti.CommAlgCat.closedPoints`: the subfunctor of points factoring through the closed
  subscheme of an ideal sheaf, a closed subfunctor by
  `TauCeti.CommAlgCat.isClosedSubfunctor_closedPoints`.
* `TauCeti.CommAlgCat.idealSheafEquivClosedSubfunctor`: ideal sheaves of `X` are the closed
  subfunctors of its points functor, order-reversingly.
* `TauCeti.CommAlgCat.isClosedImmersion_iff_pointsFunctor`: a morphism over `Spec R` is a closed
  immersion iff its map of points functors is, up to isomorphism of the source, the inclusion of a
  closed subfunctor.
* `TauCeti.CommAlgCat.closedSubfunctor_eq_preimage_closedPoints`: on `Spec A`, the native affine
  closed subfunctor `V(I)` is the closed subfunctor of the ideal sheaf of `I`.
* `TauCeti.CommAlgCat.mem_closedPoints_powIdealSheaf_two_iff_one`,
  `TauCeti.CommAlgCat.closedPoints_powIdealSheaf_two_ne_one`: the check on `V(t²)` and `V(t)`.

## References

* [N. P. Strickland, *Formal schemes and formal groups*, §§2.3, 3](
  https://arxiv.org/abs/math/0011121)
* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.6 and I.2.4.1.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat TauCeti.FunctorOfPoints Scheme

variable {R : Type u} [CommRing R] {X : Over (Spec (CommRingCat.of R))}

variable (X) in
/-- The subfunctor of the points functor of `X` of the points `x : Spec A ⟶ X` factoring through
the closed subscheme cut out by an ideal sheaf `I`, that is with `I ≤ ker x`. -/
@[expose] def closedPoints (I : X.left.IdealSheafData) : Subfunctor ((pointsFunctor R).obj X) where
  obj A := {x | I ≤ x.left.ker}
  map {A B} φ x hx := by
    let x' : (algSpec (CommRingCat.of R)).obj A.unop ⟶ X := x
    change I ≤ ((algSpec (CommRingCat.of R)).map φ.unop ≫ x').left.ker
    exact hx.trans (Hom.le_ker_comp _ _)

theorem mem_closedPoints_iff (I : X.left.IdealSheafData) {A : CommAlgCat.{u} R}
    (x : ((pointsFunctor R).obj X).obj (op (op A))) :
    x ∈ (closedPoints X I).obj _ ↔ I ≤ x.left.ker :=
  Iff.rfl

/-- On `Spec A`, the ideal sheaf of an ideal `L` of global sections lies in the kernel of
`Spec φ` iff `φ` kills the corresponding ideal of `A`. -/
theorem _root_.AlgebraicGeometry.Scheme.ofIdealTop_le_ker_Spec_map_iff {A B : CommRingCat.{u}}
    (L : Ideal Γ(Spec A, ⊤)) (φ : A ⟶ B) :
    IdealSheafData.ofIdealTop L ≤ (Spec.map φ).ker ↔
      ∀ a ∈ L.comap (ΓSpecIso A).inv.hom, φ a = 0 := by
  rw [← map_le_map_iff (IdealSheafData.equivOfIsAffine (X := Spec A)),
    Scheme.ker_of_isAffine]
  simp only [← IdealSheafData.equivOfIsAffine_symm_apply, OrderRingIso.apply_symm_apply]
  have hnat (a : A) : (Spec.map φ).appTop ((ΓSpecIso A).inv a) = (ΓSpecIso B).inv (φ a) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) a).symm
  refine ⟨fun h a ha ↦ ?_, fun h s hs ↦ ?_⟩
  · have h' : _ = (0 : Γ(Spec B, ⊤)) := h ha
    rw [hnat] at h'
    simpa using congrArg (ΓSpecIso B).hom h'
  · rw [RingHom.mem_ker, ← Iso.hom_inv_id_apply (ΓSpecIso A) s, hnat,
      h _ (by simpa using hs), map_zero]

/-- **The points factoring through a closed subscheme form a closed subfunctor.** At a point
`x : Spec A ⟶ X`, the closed subfunctor is cut out by the ideal of `A` of the pullback ideal sheaf
`I.comap x`. -/
theorem isClosedSubfunctor_closedPoints (I : X.left.IdealSheafData) :
    IsClosedSubfunctor (closedPoints X I) := by
  rw [isClosedSubfunctor_iff]
  intro A x
  let g : Spec (CommRingCat.of A) ⟶ X.left := x.left
  refine ⟨(IdealSheafData.equivOfIsAffine (I.comap g)).comap
    (ΓSpecIso (CommRingCat.of A)).inv.hom, fun B φ ↦ ?_⟩
  change I ≤ (Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ g).ker ↔ _
  have key : I.comap g ≤ (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).ker ↔
      IdealSheafData.ofIdealTop (IdealSheafData.equivOfIsAffine (I.comap g)) ≤
        (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).ker := by
    rw [← IdealSheafData.equivOfIsAffine_symm_apply, OrderRingIso.symm_apply_apply]
  rw [← IdealSheafData.map_ker, IdealSheafData.le_map_iff_comap_le, key,
    Scheme.ofIdealTop_le_ker_Spec_map_iff]
  rfl

/-- **Ideal sheaves are determined by their points.** `I ↦ closedPoints X I` reverses and reflects
the order: the closed subscheme cut out by `I` is covered by affine charts, which are points of `X`
factoring through it, and `I` is the infimum of their kernels. -/
theorem closedPoints_le_closedPoints_iff {I J : X.left.IdealSheafData} :
    closedPoints X I ≤ closedPoints X J ↔ J ≤ I := by
  refine ⟨fun h ↦ ?_, fun h A x hx ↦ h.trans hx⟩
  let 𝒰 := I.subscheme.affineOpenCover
  refine le_trans ?_ ((Hom.iInf_ker_openCover_map_comp I.subschemeι 𝒰.openCover).trans
    I.ker_subschemeι).le
  refine le_iInf fun i ↦ ?_
  let _ : Algebra R (𝒰.X i) :=
    (Spec.preimage ((𝒰.f i ≫ I.subschemeι) ≫ X.hom)).hom.toAlgebra
  -- The chart `Spec B ⟶ I.subscheme ⟶ X` as a point of `X` factoring through `I`.
  let w : ((pointsFunctor R).obj X).obj (op (op (CommAlgCat.of R (𝒰.X i)))) :=
    Over.homMk (𝒰.f i ≫ I.subschemeι) (Spec.map_preimage _).symm
  have hw : w ∈ (closedPoints X I).obj (op (op (CommAlgCat.of R (𝒰.X i)))) :=
    (mem_closedPoints_iff I w).2 (I.ker_subschemeι.symm.le.trans (Hom.le_ker_comp _ _))
  exact (mem_closedPoints_iff J w).1 (h _ hw)

/-- `I ↦ closedPoints X I` is injective. -/
theorem closedPoints_injective : Function.Injective (closedPoints X) := fun _ _ h ↦
  le_antisymm (closedPoints_le_closedPoints_iff.1 h.ge) (closedPoints_le_closedPoints_iff.1 h.le)

/-! ### The ideal cutting out a closed subfunctor at a point -/

section ClosedIdeal

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {G : Subfunctor F}

/-- The ideal of `A` cutting out a closed subfunctor `G` at a point `x ∈ F(A)`: the restriction of
`x` along `φ` lies in `G` iff `φ` kills it. It is unique (`closedIdeal_eq`). -/
noncomputable def closedIdeal (hG : IsClosedSubfunctor G) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : Ideal A :=
  ((isClosedSubfunctor_iff G).1 hG A x).choose

theorem map_mem_iff_closedIdeal (hG : IsClosedSubfunctor G) {A B : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) (φ : A ⟶ B) :
    F.map φ.op.op x ∈ G.obj _ ↔ ∀ a ∈ closedIdeal hG x, φ a = 0 :=
  ((isClosedSubfunctor_iff G).1 hG A x).choose_spec B φ

theorem mem_iff_closedIdeal_eq_bot (hG : IsClosedSubfunctor G) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) : x ∈ G.obj _ ↔ closedIdeal hG x = ⊥ := by
  rw [Submodule.eq_bot_iff]
  simpa using map_mem_iff_closedIdeal hG x (𝟙 _)

/-- The ideal cutting out a closed subfunctor at a point is unique. -/
theorem closedIdeal_eq (hG : IsClosedSubfunctor G) {A : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) (K : Ideal A)
    (hK : ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B), F.map φ.op.op x ∈ G.obj _ ↔ ∀ a ∈ K, φ a = 0) :
    closedIdeal hG x = K := by
  have key (J J' : Ideal A) (h : ∀ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      (∀ a ∈ J, φ a = 0) ↔ ∀ a ∈ J', φ a = 0) : J ≤ J' := by
    intro a ha
    have := (h _ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R J'))).2 fun b hb ↦
      Ideal.Quotient.eq_zero_iff_mem.2 hb
    exact Ideal.Quotient.eq_zero_iff_mem.1 (this a ha)
  have h B φ := (map_mem_iff_closedIdeal hG x φ).symm.trans (hK B φ)
  exact le_antisymm (key _ _ h) (key _ _ fun B φ ↦ (h B φ).symm)

/-- Restricting a point along `ψ` maps the ideal cutting out a closed subfunctor along `ψ`. -/
theorem closedIdeal_map (hG : IsClosedSubfunctor G) {A A' : CommAlgCat.{u} R}
    (x : F.obj (op (op A))) (ψ : A ⟶ A') :
    closedIdeal hG (F.map ψ.op.op x) = (closedIdeal hG x).map ψ.hom := by
  refine closedIdeal_eq hG _ _ fun B φ ↦ ?_
  rw [← Functor.map_comp_apply, ← op_comp, ← op_comp, map_mem_iff_closedIdeal hG]
  refine ⟨fun h b hb ↦ ?_, fun h a ha ↦ h _ (Ideal.mem_map_of_mem _ ha)⟩
  have hle : (closedIdeal hG x).map ψ.hom ≤ RingHom.ker φ.hom :=
    Ideal.map_le_iff_le_comap.2 fun a ha ↦ (RingHom.mem_ker).2 (h a ha)
  exact (RingHom.mem_ker).1 (hle hb)

/-- An element vanishing in every member `A[1/g k]` of a principal localization cover is zero. -/
theorem _root_.eq_zero_of_forall_algebraMap_away_eq_zero {A : Type*} [CommRing A] {ι : Type*}
    (g : ι → A) (hg : Ideal.span (Set.range g) = ⊤) {a : A}
    (h : ∀ k, algebraMap A (Localization.Away (g k)) a = 0) : a = 0 := by
  have h' : ∀ x ∈ Set.range g, ∃ n : ℕ, x ^ n * a = 0 := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (g k)) _ a).1 (h k)
    exact ⟨n, hn⟩
  choose n hn using h'
  have hle : Ideal.span (Set.range fun x : Set.range g ↦ x.val ^ n x.val x.property) ≤
      LinearMap.ker (LinearMap.mulRight A a) :=
    Ideal.span_le.2 (by rintro _ ⟨x, rfl⟩; exact hn x.val x.property)
  have h1 : (1 : A) ∈ LinearMap.ker (LinearMap.mulRight A a) :=
    hle ((Ideal.span_range_pow_eq_top _ hg fun x ↦ n x.val x.property) ▸ Submodule.mem_top)
  simpa using h1

/-- **Membership in a closed subfunctor is Zariski-local.** A point lies in a closed subfunctor iff
its restrictions to all members of a principal localization cover do. -/
theorem mem_iff_forall_principalLocalizationMap_mem (hG : IsClosedSubfunctor G)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) {ι : Type*} (g : ι → A)
    (hg : Ideal.span (Set.range g) = ⊤) :
    x ∈ G.obj _ ↔ ∀ k, F.map (principalLocalizationMap A (g k)).op.op x ∈ G.obj _ := by
  rw [mem_iff_closedIdeal_eq_bot hG, Submodule.eq_bot_iff]
  simp only [map_mem_iff_closedIdeal hG]
  refine ⟨fun h k a ha ↦ by rw [h a ha, map_zero], fun h a ha ↦ ?_⟩
  exact eq_zero_of_forall_algebraMap_away_eq_zero g hg fun k ↦
    (principalLocalizationMap_apply A (g k) a).symm.trans (h k a ha)

end ClosedIdeal

/-! ### Affine charts -/

/-- On an affine open `U`, the pullback of an ideal sheaf `I` along `Spec Γ(X, U) ⟶ X` is the ideal
`I(U)`. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.equivOfIsAffine_comap_fromSpec
    {Y : Scheme.{u}} (I : Y.IdealSheafData) {U : Y.Opens} (hU : IsAffineOpen U) :
    (IdealSheafData.equivOfIsAffine (I.comap hU.fromSpec)).comap (ΓSpecIso Γ(Y, U)).inv.hom =
      I.ideal ⟨U, hU⟩ := by
  have := hU.isOpenImmersion_fromSpec
  have hV : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have key : Y.presheaf.map (homOfLE hV.le).op ≫ (hU.fromSpec.appIso ⊤).hom =
      (ΓSpecIso Γ(Y, U)).inv := by
    rw [Hom.appIso_hom, hU.fromSpec_app_of_le _ hV.ge]
    simp only [← Category.assoc, ← Functor.map_comp]
    have hX (f : op U ⟶ op U) : f = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    have hS (f : op (⊤ : (Spec Γ(Y, U)).Opens) ⟶ op ⊤) : f = 𝟙 _ :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rw [hX (_ ≫ _), CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      ← Functor.map_comp, hS (_ ≫ _), CategoryTheory.Functor.map_id, Category.comp_id]
  rw [IdealSheafData.equivOfIsAffine_apply, IdealSheafData.ideal_comap_of_isOpenImmersion,
    Ideal.comap_comap, ← I.map_ideal (U := ⟨_, (isAffineOpen_top _).image_of_isOpenImmersion _⟩)
      (V := ⟨U, hU⟩) hV.le, ← CommRingCat.hom_comp, ← key, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  have : IsIso (homOfLE hV.le : hU.fromSpec ''ᵁ ⊤ ⟶ U) :=
    (iso_of_both_ways (homOfLE hV.le) (homOfLE hV.ge)).isIso_hom
  exact Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _)

variable (X) in
/-- The `R`-algebra structure on the sections `Γ(X, U)` over an affine open, through the structure
morphism `Spec Γ(X, U) ⟶ X ⟶ Spec R`. -/
noncomputable abbrev chartAlgebra (U : X.left.affineOpens) : Algebra R Γ(X.left, U.val) :=
  (Spec.preimage ((show IsAffineOpen U.val from U.property).fromSpec ≫ X.hom)).hom.toAlgebra

variable (X) in
/-- The sections `Γ(X, U)` over an affine open, as an `R`-algebra. -/
@[expose] noncomputable def chartAlg (U : X.left.affineOpens) : CommAlgCat.{u} R :=
  letI := chartAlgebra X U
  CommAlgCat.of R Γ(X.left, U.val)

variable (X) in
/-- The chart `Spec Γ(X, U) ⟶ X` of an affine open, as a point of `X`. -/
@[expose] noncomputable def chartPoint (U : X.left.affineOpens) :
    ((pointsFunctor R).obj X).obj (op (op (chartAlg X U))) :=
  Over.homMk (show IsAffineOpen U.val from U.property).fromSpec (Spec.map_preimage _).symm

@[simp]
theorem chartPoint_left (U : X.left.affineOpens) :
    (chartPoint X U).left = (show IsAffineOpen U.val from U.property).fromSpec :=
  (rfl)

/-- On an affine chart, the closed subfunctor of an ideal sheaf `I` is cut out by `I(U)`. -/
theorem map_chartPoint_mem_closedPoints_iff (I : X.left.IdealSheafData) (U : X.left.affineOpens)
    {B : CommAlgCat.{u} R} (ψ : chartAlg X U ⟶ B) :
    ((pointsFunctor R).obj X).map ψ.op.op (chartPoint X U) ∈ (closedPoints X I).obj _ ↔
      ∀ a ∈ I.ideal U, ψ a = 0 := by
  have hU : IsAffineOpen U.val := U.property
  let ψ' : Γ(X.left, U.val) ⟶ CommRingCat.of B := CommRingCat.ofHom ψ.hom.toRingHom
  rw [mem_closedPoints_iff]
  change I ≤ (Spec.map ψ' ≫ hU.fromSpec).ker ↔ _
  have key : I.comap hU.fromSpec ≤ (Spec.map ψ').ker ↔
      IdealSheafData.ofIdealTop (IdealSheafData.equivOfIsAffine (I.comap hU.fromSpec)) ≤
        (Spec.map ψ').ker := by
    rw [← IdealSheafData.equivOfIsAffine_symm_apply, OrderRingIso.symm_apply_apply]
  rw [← IdealSheafData.map_ker, IdealSheafData.le_map_iff_comap_le, key,
    Scheme.ofIdealTop_le_ker_Spec_map_iff, I.equivOfIsAffine_comap_fromSpec hU]
  rfl

/-- A point landing in an affine open `U` is a restriction of the chart of `U`. -/
theorem exists_map_chartPoint_eq (U : X.left.affineOpens) {B : CommAlgCat.{u} R}
    (z : ((pointsFunctor R).obj X).obj (op (op B))) (hz : Set.range z.left ⊆ U.val) :
    ∃ ψ : chartAlg X U ⟶ B, ((pointsFunctor R).obj X).map ψ.op.op (chartPoint X U) = z := by
  have hU : IsAffineOpen U.val := U.property
  have := hU.isOpenImmersion_fromSpec
  let l := IsOpenImmersion.lift hU.fromSpec z.left (by rwa [hU.range_fromSpec])
  have hl : l ≫ hU.fromSpec = z.left := IsOpenImmersion.lift_fac _ _ _
  let m : (algSpec (CommRingCat.of R)).obj (op B) ⟶
      (algSpec (CommRingCat.of R)).obj (op (chartAlg X U)) :=
    Over.homMk l (by
      change l ≫ Spec.map (Spec.preimage _) = _
      rw [Spec.map_preimage, reassoc_of% hl]
      exact Over.w z)
  refine ⟨((algSpec.fullyFaithful (R := CommRingCat.of R)).preimage m).unop, ?_⟩
  change (algSpec (CommRingCat.of R)).map
    ((algSpec.fullyFaithful (R := CommRingCat.of R)).preimage m) ≫ chartPoint X U = z
  rw [Functor.FullyFaithful.map_preimage]
  ext1
  exact hl

/-! ### The ideal sheaf of a closed subfunctor -/

/-- The restriction map `Γ(X, U) ⟶ Γ(X, D(f))` to a basic open, as a map of `R`-algebras, carrying
the chart of `U` to the chart of `D(f)`. -/
theorem exists_chartAlg_hom_basicOpen (U : X.left.affineOpens) (f : Γ(X.left, U.val)) :
    ∃ ρ : chartAlg X U ⟶ chartAlg X (X.left.affineBasicOpen f),
      (⇑ρ = X.left.presheaf.map (homOfLE (X.left.basicOpen_le f)).op) ∧
      ((pointsFunctor R).obj X).map ρ.op.op (chartPoint X U) =
        chartPoint X (X.left.affineBasicOpen f) := by
  have hU : IsAffineOpen U.val := U.property
  have hV : IsAffineOpen (X.left.affineBasicOpen f).val := (X.left.affineBasicOpen f).property
  let r := X.left.presheaf.map (homOfLE (X.left.basicOpen_le f)).op
  have hr : Spec.map r ≫ hU.fromSpec = hV.fromSpec := hU.map_fromSpec hV _
  obtain ⟨z, hz⟩ := exists_map_chartPoint_eq U (chartPoint X (X.left.affineBasicOpen f)) (by
    rw [chartPoint_left]
    exact hV.range_fromSpec.le.trans (X.left.basicOpen_le f))
  refine ⟨z, ?_, hz⟩
  have h := congrArg Over.Hom.left hz
  change Spec.map (CommRingCat.ofHom z.hom.toRingHom) ≫ hU.fromSpec = hV.fromSpec at h
  rw [← hr] at h
  have := hU.isOpenImmersion_fromSpec
  have h' := Spec.map_injective ((cancel_mono hU.fromSpec).1 h)
  exact congrArg (fun g : CommRingCat.of Γ(X.left, U.val) ⟶ _ ↦ ⇑g) h'

variable {G : Subfunctor ((pointsFunctor R).obj X)}

/-- The ideal sheaf of `X` cutting out a closed subfunctor `G` of its points functor: on an affine
open `U` it is the ideal of `Γ(X, U)` cutting out `G` at the chart of `U`. -/
noncomputable def idealOfClosedSubfunctor (hG : IsClosedSubfunctor G) : X.left.IdealSheafData where
  ideal U := closedIdeal hG (chartPoint X U)
  map_ideal_basicOpen U f := by
    obtain ⟨ρ, hρ, hpt⟩ := exists_chartAlg_hom_basicOpen U f
    rw [← hpt, closedIdeal_map]
    change Ideal.span (_ '' _) = Ideal.span (_ '' _)
    rw [← hρ]
    rfl

theorem idealOfClosedSubfunctor_ideal (hG : IsClosedSubfunctor G) (U : X.left.affineOpens) :
    (idealOfClosedSubfunctor hG).ideal U = closedIdeal hG (chartPoint X U) :=
  (rfl)

/-- **Closed subfunctors come from ideal sheaves.** A closed subfunctor of the points functor of
`X` is the closed subfunctor of the ideal sheaf it cuts out on affine charts: both are
Zariski-local, and on a chart they are cut out by the same ideal. -/
theorem closedPoints_idealOfClosedSubfunctor (hG : IsClosedSubfunctor G) :
    closedPoints X (idealOfClosedSubfunctor hG) = G := by
  ext ⟨⟨A⟩⟩ y
  let g : Spec (CommRingCat.of A) ⟶ X.left := y.left
  obtain ⟨s, hsT, hs⟩ := (Ideal.span_eq_top_iff_finite _).1
    (PrimeSpectrum.span_setOf_basicOpen_subset_eq_top
      (V := fun i : X.left.affineOpens ↦
        ((g ⁻¹ᵁ i.val : Set (Spec (CommRingCat.of A))) : Set (PrimeSpectrum A)))
      (fun i ↦ (g ⁻¹ᵁ i.val).isOpen)
      (Set.iUnion_eq_univ_iff.2 fun q ↦ by
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
          ((AlgebraicGeometry.iSup_affineOpens_eq_top X.left).symm ▸ trivial :
            g q ∈ ⨆ U : X.left.affineOpens, U.val)
        exact ⟨i, hi⟩))
  have hg : Ideal.span (Set.range (Subtype.val : s → A)) = ⊤ := by
    rw [Subtype.range_coe]
    exact hs
  rw [mem_iff_forall_principalLocalizationMap_mem (isClosedSubfunctor_closedPoints _) y _ hg,
    mem_iff_forall_principalLocalizationMap_mem hG y _ hg]
  refine forall_congr' fun k ↦ ?_
  obtain ⟨U, hU⟩ := hsT k.property
  obtain ⟨ψ, hψ⟩ := exists_map_chartPoint_eq U
    (((pointsFunctor R).obj X).map (principalLocalizationMap A k.val).op.op y) (by
      rintro _ ⟨q, rfl⟩
      let q' : PrimeSpectrum (Localization.Away k.val) := q
      refine hU (show PrimeSpectrum.comap (principalLocalizationMap A k.val).hom.toRingHom q' ∈
        PrimeSpectrum.basicOpen _ from fun hq ↦ ?_)
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hq
      change (principalLocalizationMap A k.val).hom k.val ∈ q'.asIdeal at hq
      rw [principalLocalizationMap_hom_apply] at hq
      exact q'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq
        (IsLocalization.Away.algebraMap_isUnit k.val)))
  rw [← hψ, map_chartPoint_mem_closedPoints_iff, map_mem_iff_closedIdeal hG]
  rfl

/-! ### The affine case -/

/-- **Affine closed subfunctors.** Under the identification of the points of `Spec A` with the
functor represented by `A`, the points factoring through the closed subscheme `V(I)` form the
native affine closed subfunctor `V(I)`. -/
theorem closedSubfunctor_eq_preimage_closedPoints (A : CommAlgCat.{u} R) (I : Ideal A) :
    closedSubfunctor A I = (closedPoints ((algSpec (CommRingCat.of R)).obj (op A))
      (IdealSheafData.ofIdealTop
      (I.comap (ΓSpecIso (CommRingCat.of A)).hom.hom))).preimage
        ((pointsFunctorAlgSpecIso R).inv.app (op A)) := by
  ext ⟨⟨B⟩⟩ φ
  obtain ⟨ψ, rfl⟩ : ∃ ψ : A ⟶ B, φ = ψ.op := ⟨φ.unop, rfl⟩
  rw [mem_closedSubfunctor_iff, Subfunctor.preimage_obj, Set.mem_preimage,
    pointsFunctorAlgSpecIso_inv_app_app_apply]
  change _ ↔ IdealSheafData.ofIdealTop _ ≤ (Spec.map (CommRingCat.ofHom ψ.hom.toRingHom)).ker
  refine Iff.trans ?_ (Scheme.ofIdealTop_le_ker_Spec_map_iff (A := CommRingCat.of A)
    (I.comap (ΓSpecIso (CommRingCat.of A)).hom.hom) (CommRingCat.ofHom ψ.hom.toRingHom)).symm
  rw [Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
    Ideal.comap_id]
  rfl

/-! ### Closed immersions -/

/-- Morphisms over `S` into the source of a closed immersion `f : Y ⟶ X` are the morphisms into
`X` whose kernel contains that of `f`. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.overHomEquivOfIsClosedImmersion
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsClosedImmersion f.left] :
    (T ⟶ Y) ≃ { x : T ⟶ X // f.left.ker ≤ x.left.ker } where
  toFun y := ⟨y ≫ f, Hom.le_ker_comp y.left f.left⟩
  invFun x := Over.homMk (x.val.left.toImage ≫ IdealSheafData.inclusion x.property ≫
      inv f.left.toImage) (by
    rw [← Over.w f, ← Over.w x.val]
    simp only [Category.assoc]
    rw [reassoc_of% (IsIso.inv_comp_eq _).2 (Hom.toImage_imageι f.left).symm,
      IdealSheafData.inclusion_subschemeι_assoc, Hom.toImage_imageι_assoc])
  left_inv y := by
    ext1
    rw [← cancel_mono f.left]
    simp only [Over.homMk_left, Category.assoc]
    rw [(IsIso.inv_comp_eq _).2 (Hom.toImage_imageι f.left).symm,
      IdealSheafData.inclusion_subschemeι, Hom.toImage_imageι]
    rfl
  right_inv x := Subtype.ext (by
    ext1
    change (_ ≫ _ ≫ _) ≫ f.left = x.val.left
    simp only [Category.assoc]
    rw [(IsIso.inv_comp_eq _).2 (Hom.toImage_imageι f.left).symm,
      IdealSheafData.inclusion_subschemeι, Hom.toImage_imageι])

/-- **Closed immersions give closed subfunctors.** The points functor of a closed immersion
`f : Y ⟶ X` over `Spec R` is, up to isomorphism of its source, the inclusion of the closed
subfunctor of points whose kernel contains that of `f`. -/
theorem exists_closedSubfunctor_of_isClosedImmersion {Y : Over (Spec (CommRingCat.of R))}
    (f : Y ⟶ X) [IsClosedImmersion f.left] :
    ∃ G : Subfunctor ((pointsFunctor R).obj X), IsClosedSubfunctor G ∧
      ∃ e : (pointsFunctor R).obj Y ≅ G.toFunctor, (pointsFunctor R).map f = e.hom ≫ G.ι :=
  ⟨closedPoints X f.left.ker, isClosedSubfunctor_closedPoints _,
    NatIso.ofComponents (fun A ↦ Equiv.toIso (Scheme.overHomEquivOfIsClosedImmersion f))
      fun _ ↦ by ext y; exact Subtype.ext (Category.assoc _ _ _),
    by ext A y; rfl⟩

@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.overHomEquivOfIsClosedImmersion_symm_comp
    {S : Scheme.{u}} {T Y X : Over S} (f : Y ⟶ X) [IsClosedImmersion f.left]
    (x : { x : T ⟶ X // f.left.ker ≤ x.left.ker }) :
    (Scheme.overHomEquivOfIsClosedImmersion f).symm x ≫ f = x.val :=
  congrArg Subtype.val ((Scheme.overHomEquivOfIsClosedImmersion f).apply_symm_apply x)

variable (X) in
/-- **Ideal sheaves are closed subfunctors.** The ideal sheaves `I` of an LRS-scheme `X` over
`Spec R` correspond to the closed subfunctors of its points functor, by
`I ↦ (x ↦ x factors through the closed subscheme of I)`, as an order-reversing isomorphism. -/
noncomputable def idealSheafEquivClosedSubfunctor :
    X.left.IdealSheafData ≃o
      {G : Subfunctor ((pointsFunctor R).obj X) // IsClosedSubfunctor G}ᵒᵈ where
  toFun I := OrderDual.toDual ⟨closedPoints X I, isClosedSubfunctor_closedPoints I⟩
  invFun G := idealOfClosedSubfunctor (OrderDual.ofDual G).property
  left_inv _ := closedPoints_injective (closedPoints_idealOfClosedSubfunctor _)
  right_inv G := OrderDual.ofDual.injective (Subtype.ext (closedPoints_idealOfClosedSubfunctor _))
  map_rel_iff' := by
    intro I J
    rw [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual, Subtype.mk_le_mk,
      closedPoints_le_closedPoints_iff]

@[simp]
theorem idealSheafEquivClosedSubfunctor_apply_coe (I : X.left.IdealSheafData) :
    ((OrderDual.ofDual (idealSheafEquivClosedSubfunctor X I) :
      {G : Subfunctor ((pointsFunctor R).obj X) // IsClosedSubfunctor G}) :
        Subfunctor ((pointsFunctor R).obj X)) = closedPoints X I :=
  (rfl)

variable (X) in
/-- The closed subscheme cut out by an ideal sheaf `I`, as an LRS-scheme over `Spec R`, with its
inclusion into `X`. -/
noncomputable abbrev closedOverι (I : X.left.IdealSheafData) :
    Over.mk (I.subschemeι ≫ X.hom) ⟶ X :=
  Over.homMk I.subschemeι

instance (I : X.left.IdealSheafData) : IsClosedImmersion (closedOverι X I).left :=
  inferInstanceAs (IsClosedImmersion I.subschemeι)

/-- A morphism `f : Y ⟶ X` all of whose points factor through the closed subscheme of `I` factors
on points through it. -/
noncomputable def pointsLiftToClosed {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    (I : X.left.IdealSheafData)
    (h : ∀ (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A),
      I ≤ (y ≫ f).left.ker) :
    (pointsFunctor R).obj Y ⟶ (pointsFunctor R).obj (Over.mk (I.subschemeι ≫ X.hom)) where
  app A := TypeCat.ofHom fun y ↦ (Scheme.overHomEquivOfIsClosedImmersion (closedOverι X I)).symm
    ⟨y ≫ f, I.ker_subschemeι.le.trans (h A y)⟩
  naturality A B g := by
    ext y
    apply (Scheme.overHomEquivOfIsClosedImmersion (closedOverι X I)).injective
    refine Subtype.ext ?_
    change (Scheme.overHomEquivOfIsClosedImmersion (closedOverι X I)).symm
        ⟨((algSpec (CommRingCat.of R)).map g.unop ≫ y) ≫ f, _⟩ ≫ closedOverι X I =
      ((algSpec (CommRingCat.of R)).map g.unop ≫
        (Scheme.overHomEquivOfIsClosedImmersion (closedOverι X I)).symm
          ⟨y ≫ f, I.ker_subschemeι.le.trans (h A y)⟩) ≫ closedOverι X I
    rw [Scheme.overHomEquivOfIsClosedImmersion_symm_comp, Category.assoc,
      Scheme.overHomEquivOfIsClosedImmersion_symm_comp]
    exact Category.assoc _ _ _

theorem pointsLiftToClosed_app_comp {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X)
    (I : X.left.IdealSheafData) (h) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (y : ((pointsFunctor R).obj Y).obj A) :
    (pointsLiftToClosed f I h).app A y ≫ closedOverι X I = y ≫ f :=
  Scheme.overHomEquivOfIsClosedImmersion_symm_comp _ _

/-- If the points of `f : Y ⟶ X` factor bijectively through the closed subscheme of `I`, then `f`
is a closed immersion: by full faithfulness of the points functor, `Y` is isomorphic to that
closed subscheme over `X`. -/
theorem isClosedImmersion_of_isIso_pointsLiftToClosed {Y : Over (Spec (CommRingCat.of R))}
    (f : Y ⟶ X) (I : X.left.IdealSheafData) (h) [IsIso (pointsLiftToClosed f I h)] :
    IsClosedImmersion f.left := by
  let m := (fullyFaithfulPointsFunctor R).preimage (pointsLiftToClosed f I h)
  have : IsIso ((pointsFunctor R).map m) := by
    rw [Functor.FullyFaithful.map_preimage]
    infer_instance
  have : IsIso m := (fullyFaithfulPointsFunctor R).isIso_of_isIso_map m
  have hm : m ≫ closedOverι X I = f := (fullyFaithfulPointsFunctor R).map_injective (by
    rw [Functor.map_comp, Functor.FullyFaithful.map_preimage]
    ext A y
    exact pointsLiftToClosed_app_comp f I h A y)
  have : IsIso m.left := (Over.forget _).map_isIso m
  rw [← hm]
  exact inferInstanceAs (IsClosedImmersion (m.left ≫ I.subschemeι))

/-- **Closed immersions in terms of points.** A morphism `f : Y ⟶ X` of LRS-schemes over
`Spec R` is a closed immersion iff its map of points functors is, up to isomorphism of its
source, the inclusion of a closed subfunctor. -/
theorem isClosedImmersion_iff_pointsFunctor {Y : Over (Spec (CommRingCat.of R))} (f : Y ⟶ X) :
    IsClosedImmersion f.left ↔
      ∃ G : Subfunctor ((pointsFunctor R).obj X), IsClosedSubfunctor G ∧
        ∃ e : (pointsFunctor R).obj Y ≅ G.toFunctor, (pointsFunctor R).map f = e.hom ≫ G.ι := by
  refine ⟨fun _ ↦ exists_closedSubfunctor_of_isClosedImmersion f, ?_⟩
  rintro ⟨G, hG, e, he⟩
  -- The points of `f` factor bijectively through the closed subscheme of the ideal sheaf of `G`.
  let I := idealOfClosedSubfunctor hG
  have hpt (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A) :
      ((pointsFunctor R).map f).app A y = G.ι.app A (e.hom.app A y) := by
    rw [he]; rfl
  have hmem (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (y : ((pointsFunctor R).obj Y).obj A) :
      I ≤ (y ≫ f).left.ker := by
    have h : ((pointsFunctor R).map f).app A y ∈ (closedPoints X I).obj A := by
      rw [closedPoints_idealOfClosedSubfunctor hG, hpt]
      exact (e.hom.app A y).property
    exact h
  have : IsIso (pointsLiftToClosed f I hmem) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro A
    rw [isIso_iff_bijective]
    refine ⟨fun y y' hyy ↦ ?_, fun z ↦ ?_⟩
    · have h := congrArg (· ≫ closedOverι X I) hyy
      simp only [pointsLiftToClosed_app_comp] at h
      change ((pointsFunctor R).map f).app A y = ((pointsFunctor R).map f).app A y' at h
      rw [hpt, hpt] at h
      exact (isIso_iff_bijective (e.hom.app A)).1 inferInstance |>.1 (Subtype.val_injective h)
    · have hz : z ≫ closedOverι X I ∈ G.obj A := by
        rw [← closedPoints_idealOfClosedSubfunctor hG]
        exact I.ker_subschemeι.symm.le.trans
          ((Scheme.overHomEquivOfIsClosedImmersion (closedOverι X I)) z).property
      refine ⟨e.inv.app A ⟨z ≫ closedOverι X I, hz⟩,
        (Scheme.overHomEquivOfIsClosedImmersion (closedOverι X I)).injective (Subtype.ext ?_)⟩
      change (pointsLiftToClosed f I hmem).app A _ ≫ closedOverι X I = z ≫ closedOverι X I
      rw [pointsLiftToClosed_app_comp]
      change ((pointsFunctor R).map f).app A _ = _
      rw [hpt, Iso.inv_hom_id_app_apply]
      rfl
  exact isClosedImmersion_of_isIso_pointsLiftToClosed f I hmem

/-! ### Check: the dictionary is with ideal sheaves, not closed subsets -/

section Check

variable (R) in
/-- The affine line `𝔸¹ = Spec R[t]` over `Spec R`. -/
noncomputable abbrev affineLineOver : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (Polynomial R)))

variable (R) in
/-- The ideal sheaf of `𝔸¹` of the closed subscheme `V(tⁿ)`. -/
noncomputable abbrev powIdealSheaf (n : ℕ) :
    (Spec (CommRingCat.of (Polynomial R))).IdealSheafData :=
  IdealSheafData.ofIdealTop ((Ideal.span {(Polynomial.X : Polynomial R) ^ n}).comap
    (ΓSpecIso (CommRingCat.of (Polynomial R))).hom.hom)

/-- A point of `𝔸¹`, an `R`-algebra map `φ : R[t] ⟶ A`, factors through `V(tⁿ)` iff `φ(t)ⁿ = 0`. -/
theorem mem_closedPoints_powIdealSheaf_iff (n : ℕ) {A : CommAlgCat.{u} R}
    (φ : CommAlgCat.of R (Polynomial R) ⟶ A) :
    (algSpec (CommRingCat.of R)).map φ.op ∈
        (closedPoints (affineLineOver R) (powIdealSheaf R n)).obj (op (op A)) ↔
      φ Polynomial.X ^ n = 0 := by
  change powIdealSheaf R n ≤ (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).ker ↔ _
  refine (Scheme.ofIdealTop_le_ker_Spec_map_iff (A := CommRingCat.of (Polynomial R)) _
    (CommRingCat.ofHom φ.hom.toRingHom)).trans ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
  · have hmem : (Polynomial.X ^ n : Polynomial R) ∈
        ((Ideal.span {(Polynomial.X : Polynomial R) ^ n}).comap
          (ΓSpecIso (CommRingCat.of (Polynomial R))).hom.hom).comap
            (ΓSpecIso (CommRingCat.of (Polynomial R))).inv.hom := by
      rw [Ideal.mem_comap, Ideal.mem_comap, Iso.inv_hom_id_apply]
      exact Ideal.mem_span_singleton_self _
    simpa using h _ hmem
  · rw [Ideal.mem_comap, Ideal.mem_comap, Iso.inv_hom_id_apply] at ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    change φ (b * _) = 0
    rw [map_mul, map_pow, h, mul_zero]

/-- **`V(t²)` and `V(t)` have the same field-valued points.** -/
theorem mem_closedPoints_powIdealSheaf_two_iff_one {K : Type u} [Field K] [Algebra R K]
    (x : ((pointsFunctor R).obj (affineLineOver R)).obj (op (op (CommAlgCat.of R K)))) :
    x ∈ (closedPoints (affineLineOver R) (powIdealSheaf R 2)).obj _ ↔
      x ∈ (closedPoints (affineLineOver R) (powIdealSheaf R 1)).obj _ := by
  obtain ⟨φ, rfl⟩ := (AlgebraicGeometry.algSpecHomEquivAlgHom (R := CommRingCat.of R)
    (CommAlgCat.of R (Polynomial R)) (CommAlgCat.of R K)).symm.surjective x
  rw [AlgebraicGeometry.algSpecHomEquivAlgHom_symm_apply]
  refine (mem_closedPoints_powIdealSheaf_iff 2 _).trans
    (Iff.trans ?_ (mem_closedPoints_powIdealSheaf_iff 1 _).symm)
  rw [pow_one]
  exact pow_eq_zero_iff two_ne_zero

/-- **`V(t²)` and `V(t)` are different closed subfunctors** for `R ≠ 0`: the ideal sheaves differ,
although their closed subsets agree. -/
theorem closedPoints_powIdealSheaf_two_ne_one [Nontrivial R] :
    closedPoints (affineLineOver R) (powIdealSheaf R 2) ≠
      closedPoints (affineLineOver R) (powIdealSheaf R 1) := by
  intro h
  have h' := congrArg (fun I ↦ (IdealSheafData.equivOfIsAffine I).comap
    (ΓSpecIso (CommRingCat.of (Polynomial R))).inv.hom) (closedPoints_injective h)
  simp only [← IdealSheafData.equivOfIsAffine_symm_apply, OrderRingIso.apply_symm_apply,
    Ideal.comap_comap, pow_one] at h'
  rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.comap_id,
    Ideal.comap_id] at h'
  have hX : (Polynomial.X : Polynomial R) ∈ Ideal.span {Polynomial.X ^ 2} :=
    h' ▸ Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hX
  simpa using hX 1 one_lt_two

end Check

end TauCeti.CommAlgCat
