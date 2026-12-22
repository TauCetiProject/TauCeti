/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.InvariantDifferential.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Base change of pointed Weierstrass charts

Let `g : X' ⟶ X` be the base change of `π : X ⟶ S` along `f : S' ⟶ S`, compatible with sections
`zero'` and `zero`. A pointed Weierstrass chart `c` of `π`, with equation `W` over `R`, induces a
chart of `π'` on every affine open `V` of `S'` with a morphism `h : V ⟶ c.base` over `f`: its
equation is `W` with coefficients extended along the ring map `R ⟶ Γ(V, ⊤)` of `h`, and its
isomorphism with the projective model is the base change of that of `c`
(`PointedWeierstrassChart.baseChange`).

The relation between the two charts is recorded by the predicate
`PointedWeierstrassChart.IsBaseChange hg k c h`: the equation of `k` is a coefficient extension of
the equation of `c`, compatibly with the identifications of the restrictions of `X'` and `X` with
the projective models. It holds for a chart and itself, and composes along composite base changes.
Since a pointed isomorphism of projective Weierstrass models determines its change of variables,
the change of variables between two base-changed charts over a scheme is that between the original
charts (`PointedWeierstrassChart.IsBaseChange.variableChange_eq`).

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.IsBaseChange`: a chart of `π'` is the base
  change of a chart of `π`.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.baseChange`: the base change of a chart.

## Main results

* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.isBaseChange_baseChange`: the chart
  `baseChange` is a base change.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.exists_isBaseChange`: the base changes of `c`
  cover the preimage under `f` of the image of `c`.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.IsBaseChange.refl` and
  `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.IsBaseChange.trans`: identity and
  composition.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.IsBaseChange.variableChange_eq`: changes of
  variables are invariant under base change of charts.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve

universe u

namespace TauCeti.AlgebraicGeometry

namespace PointedWeierstrassChart

variable {S X S' X' : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X} {π' : X' ⟶ S'} {zero' : S' ⟶ X'}
  {g : X' ⟶ X} {f : S' ⟶ S}

-- Coefficient extensions of Weierstrass curves compose, through the identifications of equations.
private theorem eqToHom_projModelBaseChange_comp {R R' R'' : Type u} [CommRing R] [CommRing R']
    [CommRing R''] {W : WeierstrassCurve R} {W' : WeierstrassCurve R'} {W'' : WeierstrassCurve R''}
    (φ : R →+* R') (ψ : R' →+* R'') (h : W' = W.map φ) (h' : W'' = W'.map ψ) :
    eqToHom (congrArg projModel h') ≫ W'.projModelBaseChange ψ ≫ eqToHom (congrArg projModel h) ≫
        W.projModelBaseChange φ =
      eqToHom (congrArg projModel (by rw [h', h, map_map])) ≫
        W.projModelBaseChange (ψ.comp φ) := by
  subst h h'
  simp

-- A relation by a change of variables is unchanged by identifying the equations with equal ones.
private theorem exists_eq_comp_variableChangeIso_of_eq {R : Type u} [CommRing R]
    {W₁ W₂ W₁' W₂' : WeierstrassCurve R} {Z : Scheme.{u}} {t₁ : Z ⟶ W₁.projModel}
    {t₂ : Z ⟶ W₂.projModel} {t₁' : Z ⟶ W₁'.projModel} {t₂' : Z ⟶ W₂'.projModel}
    {C : VariableChange R} (h₁ : W₁ = W₁') (h₂ : W₂ = W₂')
    (ht₁ : t₁ ≫ eqToHom (congrArg projModel h₁) = t₁')
    (ht₂ : t₂ ≫ eqToHom (congrArg projModel h₂) = t₂') (hC : C • W₂ = W₁)
    (ht : t₂ = t₁ ≫ eqToHom (congrArg projModel hC.symm) ≫ (W₂.projModelVariableChangeIso C).hom) :
    ∃ hC' : C • W₂' = W₁', t₂' = t₁' ≫ eqToHom (congrArg projModel hC'.symm) ≫
      (W₂'.projModelVariableChangeIso C).hom := by
  subst h₁ h₂
  refine ⟨hC, ?_⟩
  rw [← ht₁, ← ht₂, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, ht]

-- Morphisms to affine schemes are given by ring maps to global functions.
private theorem exists_toSpecΓ_specMap {Y : Scheme.{u}} {R : CommRingCat.{u}} (q : Y ⟶ Spec R) :
    ∃ φ : R →+* Γ(Y, ⊤), Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = q :=
  ⟨((Scheme.ΓSpecIso R).inv ≫ q.appTop).hom,
    Scheme.toSpecΓ_SpecMap_eq_iff.mpr (CommRingCat.ofHom_hom _)⟩

/-- **Base change of charts.** For a base change square `hg` of `π` along `f : S' ⟶ S`, the chart
`k` of `π'` is the *base change* of the chart `c` of `π` along `h : k.base ⟶ c.base` if `h` lies
over `f` and there is a ring map `φ : c.ring →+* k.ring`, inducing `h` on spectra, such that the
equation of `k` is that of `c` with coefficients extended along `φ` and the identifications with
the projective models are compatible with the base change morphism between them. -/
structure IsBaseChange (hg : IsPullback g π' π f) (k : PointedWeierstrassChart π' zero')
    (c : PointedWeierstrassChart π zero) (h : k.base ⟶ c.base) : Prop where
  /-- The morphism of bases lies over `f`. -/
  comp_baseMap : h ≫ c.baseMap = k.baseMap ≫ f
  /-- The equation and the identification with the projective model of `k` are those of `c` with
  coefficients extended along the ring map of `h`. -/
  exists_ringHom : ∃ (φ : c.ring →+* k.ring) (hW : k.equation = c.equation.map φ),
    k.baseIso.hom ≫ Spec.map (CommRingCat.ofHom φ) = h ≫ c.baseIso.hom ∧
    k.modelIso.hom ≫ eqToHom (congrArg projModel hW) ≫ c.equation.projModelBaseChange φ =
      carrierMap hg comp_baseMap ≫ c.modelIso.hom

section Existence

variable (c : PointedWeierstrassChart π zero) (hg : IsPullback g π' π f)
  (h0 : zero' ≫ g = f ≫ zero) {V : Scheme.{u}} [IsAffine V] (j : V ⟶ S') [IsOpenImmersion j]
  (h : V ⟶ c.base) (hh : h ≫ c.baseMap = j ≫ f)

-- The ring map `c.ring ⟶ Γ(V, ⊤)` of `h : V ⟶ c.base ≅ Spec c.ring`.
private noncomputable def baseChangeRingHom : c.ring ⟶ Γ(V, ⊤) :=
  (Scheme.ΓSpecIso c.ring).inv ≫ (h ≫ c.baseIso.hom).appTop

omit [IsAffine V] in
private theorem toSpecΓ_specMap_baseChangeRingHom :
    V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (c.baseChangeRingHom h).hom) =
      h ≫ c.baseIso.hom := by
  exact Scheme.toSpecΓ_SpecMap_eq_iff.mpr (CommRingCat.ofHom_hom _)

omit [IsAffine V] [IsOpenImmersion j] in
include hg hh in
private theorem isPullback_baseChange :
    IsPullback (pullback.fst π' j ≫ g) (pullback.snd π' j) π (h ≫ c.baseMap) := by
  rw [hh]
  exact (IsPullback.of_hasPullback π' j).paste_horiz hg

-- The restriction of `X'` to `V` maps to the projective model of the extended equation.
private noncomputable def baseChangeModelHom :
    pullback π' j ⟶ (c.equation.map (c.baseChangeRingHom h).hom).projModel :=
  c.toProjModel (c.isPullback_baseChange hg j h hh) _ (c.toSpecΓ_specMap_baseChangeRingHom h)

private instance : IsIso (c.baseChangeModelHom hg j h hh) :=
  (c.isPullback_toProjModel (c.isPullback_baseChange hg j h hh) _
    (c.toSpecΓ_specMap_baseChangeRingHom h)).isIso_fst_of_isIso

/-- **The base change of a pointed Weierstrass chart.** For a base change square `hg` of `π` along
`f : S' ⟶ S` compatible with the sections, an open immersion `j : V ⟶ S'` from an affine scheme on
whose image `zero'` is a section, and `h : V ⟶ c.base` over `f`, this is the chart of `π'` with
base `V`, coefficient ring `Γ(V, ⊤)` and the equation of `c` with coefficients extended along the
ring map of `h`. -/
noncomputable def baseChange (hsec : j ≫ zero' ≫ π' = j) : PointedWeierstrassChart π' zero' where
  base := V
  baseMap := j
  baseMap_open := inferInstance
  ring := Γ(V, ⊤)
  baseIso := V.isoSpec
  equation := c.equation.map (c.baseChangeRingHom h).hom
  equation_elliptic := inferInstance
  pullbackCarrier := pullback π' j
  toTotal := pullback.fst π' j
  toBase := pullback.snd π' j
  isPullback := .of_hasPullback π' j
  modelIso := asIso (c.baseChangeModelHom hg j h hh)
  modelIso_over := c.toProjModel_projModelOver _ _ _
  pulledZero := pullback.lift (j ≫ zero') (𝟙 V) (by simp [hsec])
  pulledZero_toBase := pullback.lift_snd _ _ _
  pulledZero_toTotal := pullback.lift_fst _ _ _
  modelIso_zero := c.toProjModel_zero _ _ _ (by simp [h0, reassoc_of% hh]) (pullback.lift_snd _ _ _)

/-- The base of the chart `c.baseChange hg h0 j h hh hsec` is `V`. -/
noncomputable def baseChangeBaseIso (hsec : j ≫ zero' ≫ π' = j) :
    (c.baseChange hg h0 j h hh hsec).base ≅ V :=
  Iso.refl _

/-- The base of the chart `c.baseChange hg h0 j h hh hsec` is included in `S'` by `j`. -/
@[reassoc (attr := simp)]
theorem baseChangeBaseIso_hom_comp (hsec : j ≫ zero' ≫ π' = j) :
    (c.baseChangeBaseIso hg h0 j h hh hsec).hom ≫ j =
      (c.baseChange hg h0 j h hh hsec).baseMap :=
  Category.id_comp _

/-- The chart `c.baseChange hg h0 j h hh hsec` is the base change of `c` along `h`. -/
theorem isBaseChange_baseChange (hsec : j ≫ zero' ≫ π' = j) :
    IsBaseChange hg (c.baseChange hg h0 j h hh hsec) c
      ((c.baseChangeBaseIso hg h0 j h hh hsec).hom ≫ h) where
  comp_baseMap := by rw [Category.assoc, hh, baseChangeBaseIso_hom_comp_assoc]
  exists_ringHom := by
    refine ⟨(c.baseChangeRingHom h).hom, rfl, ?_, ?_⟩
    · exact (c.toSpecΓ_specMap_baseChangeRingHom h).trans
        (congrArg (· ≫ c.baseIso.hom) (Category.id_comp h).symm)
    · refine (congrArg _ (Category.id_comp _)).trans ?_
      rw [← Iso.comp_inv_eq]
      refine c.isPullback.hom_ext ?_ ?_
      · rw [carrierMap_toTotal, Category.assoc]
        exact (Category.assoc _ _ _).trans
          (c.toProjModel_projModelBaseChange_modelIso_inv_toTotal _ _ _)
      · rw [carrierMap_toBase, Category.assoc]
        refine (Category.assoc _ _ _).trans
          ((c.toProjModel_projModelBaseChange_modelIso_inv_toBase _ _ _).trans ?_)
        exact congrArg _ (Category.id_comp h).symm

end Existence

/-- **Base changes of charts cover.** A point `s` of `S'` over the image of a chart `c` of `π` lies
in the image of a base change of `c`. -/
theorem exists_isBaseChange (c : PointedWeierstrassChart π zero) (hg : IsPullback g π' π f)
    (h0 : zero' ≫ g = f ≫ zero) (hzero' : zero' ≫ π' = 𝟙 S') {s : S'}
    (hs : f s ∈ Set.range c.baseMap) :
    ∃ (k : PointedWeierstrassChart π' zero') (h : k.base ⟶ c.base),
      IsBaseChange hg k c h ∧ s ∈ Set.range k.baseMap := by
  obtain ⟨V, hV, hsV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (U := f ⁻¹ᵁ c.baseMap.opensRange) (x := s) hs
  have : IsAffine V := hV
  have hr : Set.range (V.ι ≫ f) ⊆ Set.range c.baseMap := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hVU y.property
  let h : V.toScheme ⟶ c.base := IsOpenImmersion.lift c.baseMap _ hr
  have hh : h ≫ c.baseMap = V.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hsec : V.ι ≫ zero' ≫ π' = V.ι := by rw [hzero', Category.comp_id]
  refine ⟨_, _, c.isBaseChange_baseChange hg h0 V.ι h hh hsec, ?_⟩
  obtain ⟨y, hy⟩ : s ∈ Set.range V.ι := by rwa [V.range_ι]
  refine ⟨(c.baseChangeBaseIso hg h0 V.ι h hh hsec).inv y, ?_⟩
  rw [← baseChangeBaseIso_hom_comp, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc, hy]

namespace IsBaseChange

variable {S'' X'' : Scheme.{u}} {π'' : X'' ⟶ S''} {zero'' : S'' ⟶ X''} {g' : X'' ⟶ X'}
  {f' : S'' ⟶ S'} {hg : IsPullback g π' π f} {hg' : IsPullback g' π'' π' f'}
  {k : PointedWeierstrassChart π' zero'} {c : PointedWeierstrassChart π zero} {h : k.base ⟶ c.base}
  {l : PointedWeierstrassChart π'' zero''} {h' : l.base ⟶ k.base}

/-- Every chart is the base change of itself along the identity square. -/
theorem refl (c : PointedWeierstrassChart π zero) :
    IsBaseChange (.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 X) π π (𝟙 S)) c c (𝟙 _) where
  comp_baseMap := by simp
  exists_ringHom := by
    refine ⟨.id _, c.equation.map_id.symm, ?_, ?_⟩
    · rw [Category.id_comp]
      exact (congrArg _ (Spec.map_id _)).trans (Category.comp_id _)
    · have : carrierMap (k := c) (c := c) (h := 𝟙 _)
          (.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 X) π π (𝟙 S)) (by simp) = 𝟙 _ :=
        c.isPullback.hom_ext (by simp) (by simp)
      simp [this]

/-- Base changes of charts compose. -/
theorem trans (H' : IsBaseChange hg' l k h') (H : IsBaseChange hg k c h) :
    IsBaseChange (hg'.paste_horiz hg) l c (h' ≫ h) where
  comp_baseMap := by
    rw [Category.assoc, H.comp_baseMap, ← Category.assoc, H'.comp_baseMap, Category.assoc]
  exists_ringHom := by
    obtain ⟨φ, hW, hφ, hm⟩ := H.exists_ringHom
    obtain ⟨ψ, hW', hψ, hm'⟩ := H'.exists_ringHom
    refine ⟨ψ.comp φ, by rw [hW', hW, map_map], ?_, ?_⟩
    · rw [CommRingCat.ofHom_comp, Spec.map_comp, reassoc_of% hψ, hφ, Category.assoc]
    · rw [← eqToHom_projModelBaseChange_comp φ ψ hW hW', reassoc_of% hm', hm, ← Category.assoc]
      congr 1
      exact c.isPullback.hom_ext (by simp) (by simp)

section VariableChange

variable {Y P : Scheme.{u}} {a : P ⟶ X'} {p : P ⟶ Y}

/-- If `k` is the base change of `c` along `h`, a base change of `X'` to `Y` along
`m : Y ⟶ k.base` is a base change of `X` along `m ≫ h`. -/
theorem isPullback_comp {m : Y ⟶ k.base} (H : IsBaseChange hg k c h)
    (hP : IsPullback a p π' (m ≫ k.baseMap)) :
    IsPullback (a ≫ g) p π ((m ≫ h) ≫ c.baseMap) := by
  rw [Category.assoc, H.comp_baseMap, ← Category.assoc]
  exact hP.paste_horiz hg

/-- If `k` is the base change of `c` along `h`, the reading of `k` over `m : Y ⟶ k.base` is the
reading of `c` over `m ≫ h`: they are the same morphism to the same projective model over
`Γ(Y, ⊤)`. -/
theorem exists_toProjModel_comp_eqToHom {m : Y ⟶ k.base} (H : IsBaseChange hg k c h)
    (hP : IsPullback a p π' (m ≫ k.baseMap)) (φ : k.ring →+* Γ(Y, ⊤))
    (hφ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = m ≫ k.baseIso.hom) :
    ∃ (χ : c.ring →+* Γ(Y, ⊤))
      (hχ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom χ) = (m ≫ h) ≫ c.baseIso.hom)
      (hW : k.equation.map φ = c.equation.map χ),
      k.toProjModel hP φ hφ ≫ eqToHom (congrArg projModel hW) =
        c.toProjModel (H.isPullback_comp hP) χ hχ := by
  obtain ⟨ψ, hW, hψ, hm⟩ := H.exists_ringHom
  rw [← Iso.eq_inv_comp] at hm
  have hχ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ.comp ψ)) = (m ≫ h) ≫ c.baseIso.hom := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, reassoc_of% hφ, hψ, Category.assoc]
  have hW' : k.equation.map φ = c.equation.map (φ.comp ψ) := by rw [hW, map_map]
  refine ⟨φ.comp ψ, hχ, hW', ?_⟩
  refine (c.equation.isPullback_projModelBaseChange _).hom_ext ?_ ?_
  · rw [Category.assoc, ← eqToHom_projModelBaseChange_comp ψ φ hW rfl, eqToHom_refl,
      Category.id_comp, hm, ← cancel_mono c.modelIso.inv]
    refine c.isPullback.hom_ext ?_ ?_
    · simp [-projModelBaseChange_comp, toProjModel_projModelBaseChange_modelIso_inv_toTotal,
        toProjModel_projModelBaseChange_modelIso_inv_toTotal_assoc]
    · simp [-projModelBaseChange_comp, toProjModel_projModelBaseChange_modelIso_inv_toBase,
        toProjModel_projModelBaseChange_modelIso_inv_toBase_assoc]
  · rw [Category.assoc, eqToHom_projModelOver hW', toProjModel_projModelOver,
      toProjModel_projModelOver]

/-- **Changes of variables are invariant under base change of charts.** If `k₁` and `k₂` are the
base changes of `c₁` and `c₂` along `h₁` and `h₂`, the change of variables between `k₁` and `k₂`
over `Y` is that between `c₁` and `c₂`. -/
theorem variableChange_eq {k₁ k₂ : PointedWeierstrassChart π' zero'}
    {c₁ c₂ : PointedWeierstrassChart π zero} {h₁ : k₁.base ⟶ c₁.base} {h₂ : k₂.base ⟶ c₂.base}
    (H₁ : IsBaseChange hg k₁ c₁ h₁) (H₂ : IsBaseChange hg k₂ c₂ h₂) {a₁ : Y ⟶ k₁.base}
    {a₂ : Y ⟶ k₂.base} (w : a₁ ≫ k₁.baseMap = a₂ ≫ k₂.baseMap) :
    variableChange k₁ k₂ w = variableChange c₁ c₂ (f₁ := a₁ ≫ h₁) (f₂ := a₂ ≫ h₂)
      (by simp only [Category.assoc, H₁.comp_baseMap, H₂.comp_baseMap, reassoc_of% w]) := by
  have hP₁ := IsPullback.of_hasPullback π' (a₁ ≫ k₁.baseMap)
  have hP₂ : IsPullback (pullback.fst π' (a₁ ≫ k₁.baseMap)) (pullback.snd π' (a₁ ≫ k₁.baseMap)) π'
      (a₂ ≫ k₂.baseMap) := by rwa [← w]
  obtain ⟨φ₁, hφ₁⟩ := exists_toSpecΓ_specMap (a₁ ≫ k₁.baseIso.hom)
  obtain ⟨φ₂, hφ₂⟩ := exists_toSpecΓ_specMap (a₂ ≫ k₂.baseIso.hom)
  obtain ⟨hC, hm⟩ := variableChange_spec k₁ k₂ w hP₁ hP₂ hφ₁ hφ₂
  obtain ⟨χ₁, hχ₁, hW₁, ht₁⟩ := H₁.exists_toProjModel_comp_eqToHom hP₁ φ₁ hφ₁
  obtain ⟨χ₂, hχ₂, hW₂, ht₂⟩ := H₂.exists_toProjModel_comp_eqToHom hP₂ φ₂ hφ₂
  exact eq_variableChange c₁ c₂ _ (H₁.isPullback_comp hP₁) (H₂.isPullback_comp hP₂) hχ₁ hχ₂
    (exists_eq_comp_variableChangeIso_of_eq hW₁ hW₂ ht₁ ht₂ hC hm)

end VariableChange

end IsBaseChange

end PointedWeierstrassChart

end TauCeti.AlgebraicGeometry
