/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.OverScheme
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Pointed Weierstrass charts read over a scheme

Let `π : X ⟶ S` be a morphism pointed by `zero : S ⟶ X`, and `c` a pointed Weierstrass chart of
`π` with equation `W` over `R`. A morphism `f : Y ⟶ c.base` induces a ring map `R ⟶ Γ(Y, ⊤)`
(`PointedWeierstrassChart.coeffRingHom`), and with coefficients extended along it, `W` presents
the base change of `X` to `Y` (`PointedWeierstrassChart.isPullback_toProjModel`).

Two charts `c₁` and `c₂` are compared over every scheme `Y` with morphisms `f₁` and `f₂` to their
bases that agree over `S`. With coefficients extended to `Γ(Y, ⊤)`, both equations present the same
base change of `X` to `Y`, so they are related by a unique change of variables over `Γ(Y, ⊤)`
(`PointedWeierstrassChart.variableChange`), by the classification of pointed isomorphisms of
projective Weierstrass models over a scheme. It is `1` for a chart and itself, multiplicative along
three charts and compatible with pulling back along `Y' ⟶ Y`.

The bases of a family of charts covering `S` form an fpqc covering family
(`PointedWeierstrassChart.ofArrows_baseMap_mem_fpqcTopology`), in particular those of all charts of
an elliptic curve (`EllipticCurveGeom.ofArrows_baseMap_mem_fpqcTopology`).

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.coeffRingHom`: the ring map
  `c.ring ⟶ Γ(Y, ⊤)` of a morphism `Y ⟶ c.base`, characterised by
  `PointedWeierstrassChart.toSpecΓ_specMap_coeffRingHom` and
  `PointedWeierstrassChart.eq_coeffRingHom`, and compatible with composition by
  `PointedWeierstrassChart.coeffRingHom_comp`.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toProjModel`: for a base change `P` of `X`
  along `f ≫ c.baseMap`, the morphism from `P` to the projective model of the equation of `c` with
  coefficients extended to `Γ(Y, ⊤)`.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange`: the change of variables
  between two charts over a scheme.

## Main results

* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toProjModel_projModelOver`,
  `PointedWeierstrassChart.toProjModel_projModelBaseChange_modelIso_inv_toTotal` and
  `PointedWeierstrassChart.toProjModel_projModelBaseChange_modelIso_inv_toBase`: the morphism
  `toProjModel` lies over `Y ⟶ Spec Γ(Y, ⊤)` and, through the restriction of `X` to the base of
  the chart, over `a : P ⟶ X` and `p ≫ f : P ⟶ c.base`.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.eq_toProjModel`: it is determined by its
  composites to `Spec Γ(Y, ⊤)` and to `X`.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.isPullback_toProjModel`: `P` is the base change
  of the projective model along `Y ⟶ Spec Γ(Y, ⊤)`.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.comp_toProjModel` and
  `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.toProjModel_comp_projModelBaseChange`:
  `toProjModel` does not depend on the base change `P` and commutes with base change along
  `Y' ⟶ Y`.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange_spec` and
  `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.eq_variableChange`: the change of
  variables between two charts is the unique one relating their projective models, on every base
  change.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange_self`,
  `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange_mul` and
  `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange_comp`: the cocycle law.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.variableChange_ofModelIso`: for two equations
  of one curve over `Spec R` it is the change of variables between the equations.
* `TauCeti.AlgebraicGeometry.PointedWeierstrassChart.ofArrows_baseMap_mem_fpqcTopology` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.ofArrows_baseMap_mem_fpqcTopology`: the bases of
  charts covering `S` form an fpqc covering family.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1, Table 3.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve

universe u

namespace TauCeti.AlgebraicGeometry

namespace PointedWeierstrassChart

variable {S X : Scheme.{u}} {π : X ⟶ S} {zero : S ⟶ X}

/-! ### A chart read over a scheme -/

section Model

variable (c : PointedWeierstrassChart π zero) {Y P : Scheme.{u}} {a : P ⟶ X} {p : P ⟶ Y}
  {f : Y ⟶ c.base}

/-- The ring map `c.ring ⟶ Γ(Y, ⊤)` of a morphism `f : Y ⟶ c.base`, adjoint to
`f ≫ c.baseIso.hom : Y ⟶ Spec c.ring` under the Γ–Spec adjunction
(`AlgebraicGeometry.Scheme.Hom.specHomRingHom`). -/
noncomputable def coeffRingHom (f : Y ⟶ c.base) : c.ring →+* Γ(Y, ⊤) :=
  Scheme.Hom.specHomRingHom (A := c.ring) (f ≫ c.baseIso.hom)

/-- The ring map `c.coeffRingHom f` induces `f`, through `Y ⟶ Spec Γ(Y, ⊤)` and
`c.base ≅ Spec c.ring`. -/
@[reassoc (attr := simp)]
theorem toSpecΓ_specMap_coeffRingHom (f : Y ⟶ c.base) :
    Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (c.coeffRingHom f)) = f ≫ c.baseIso.hom := by
  rw [Scheme.toSpecΓ_SpecMap_eq_iff, coeffRingHom, Scheme.Hom.specHomRingHom_def]
  exact CommRingCat.ofHom_hom _

/-- The ring map `c.coeffRingHom f` is the only one that induces `f`, through `Y ⟶ Spec Γ(Y, ⊤)` and
`c.base ≅ Spec c.ring`. -/
theorem eq_coeffRingHom {φ : c.ring →+* Γ(Y, ⊤)}
    (hφ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = f ≫ c.baseIso.hom) :
    φ = c.coeffRingHom f := by
  have h := Scheme.toSpecΓ_SpecMap_eq_iff.mp hφ
  have hc := Scheme.toSpecΓ_SpecMap_eq_iff.mp (c.toSpecΓ_specMap_coeffRingHom f)
  exact CommRingCat.hom_ext_iff.mp (h.trans hc.symm)

/-- The ring map of a composite `g ≫ f` is that of `f` followed by `g.appTop`. -/
theorem coeffRingHom_comp {Y' : Scheme.{u}} (g : Y' ⟶ Y) (f : Y ⟶ c.base) :
    c.coeffRingHom (g ≫ f) = g.appTop.hom.comp (c.coeffRingHom f) := by
  rw [coeffRingHom, coeffRingHom, Category.assoc, Scheme.Hom.comp_specHomRingHom]

-- The morphism from a base change `P` of `X` along `f ≫ c.baseMap` to the restriction of `X` to
-- the base of `c`, lying over `f`.
private noncomputable def toPullbackCarrier (hP : IsPullback a p π (f ≫ c.baseMap)) :
    P ⟶ c.pullbackCarrier :=
  c.isPullback.lift a (p ≫ f) (by rw [hP.w, Category.assoc])

@[reassoc (attr := simp)]
private theorem toPullbackCarrier_toTotal (hP : IsPullback a p π (f ≫ c.baseMap)) :
    c.toPullbackCarrier hP ≫ c.toTotal = a :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
private theorem toPullbackCarrier_toBase (hP : IsPullback a p π (f ≫ c.baseMap)) :
    c.toPullbackCarrier hP ≫ c.toBase = p ≫ f :=
  IsPullback.lift_snd _ _ _ _

-- The chart base is open in `S`, so its pullback is already determined over `X`.
private theorem comp_toPullbackCarrier (hP : IsPullback a p π (f ≫ c.baseMap))
    {Z : Scheme.{u}} {n : Z ⟶ P} {m : Z ⟶ c.pullbackCarrier} (hn : n ≫ a = m ≫ c.toTotal) :
    n ≫ c.toPullbackCarrier hP = m := by
  have : Mono c.toTotal := c.isPullback.mono_fst_of_mono
  rw [← cancel_mono c.toTotal, Category.assoc, toPullbackCarrier_toTotal, hn]

private theorem isPullback_toPullbackCarrier (hP : IsPullback a p π (f ≫ c.baseMap)) :
    IsPullback (c.toPullbackCarrier hP) p c.toBase f :=
  .of_right (by rwa [toPullbackCarrier_toTotal]) (c.toPullbackCarrier_toBase hP) c.isPullback

/-- **A pointed Weierstrass chart read over a scheme.** Let `P` be a base change of `X` along
`f ≫ c.baseMap` for a morphism `f : Y ⟶ c.base`, and let `φ : c.ring →+* Γ(Y, ⊤)` be the ring map
of `f` followed by `c.base ≅ Spec c.ring`. This is the morphism from `P` to the projective model of
the equation of `c` with coefficients extended along `φ`, through the restriction of `X` to the base
of `c`. It exhibits `P` as the base change of that model along `Y ⟶ Spec Γ(Y, ⊤)`
(`isPullback_toProjModel`), carrying the section induced by `zero` to the zero section
(`toProjModel_zero`). -/
noncomputable def toProjModel (hP : IsPullback a p π (f ≫ c.baseMap)) (φ : c.ring →+* Γ(Y, ⊤))
    (hφ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = f ≫ c.baseIso.hom) :
    P ⟶ (c.equation.map φ).projModel :=
  (c.equation.isPullback_projModelBaseChange φ).lift (c.toPullbackCarrier hP ≫ c.modelIso.hom)
    (p ≫ Y.toSpecΓ) (by simp [hφ])

variable (hP : IsPullback a p π (f ≫ c.baseMap)) (φ : c.ring →+* Γ(Y, ⊤))
  (hφ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = f ≫ c.baseIso.hom)

@[reassoc]
private theorem toProjModel_projModelBaseChange :
    c.toProjModel hP φ hφ ≫ c.equation.projModelBaseChange φ =
      c.toPullbackCarrier hP ≫ c.modelIso.hom :=
  IsPullback.lift_fst _ _ _ _

/-- Through the restriction of `X` to the base of `c`, the morphism `c.toProjModel hP φ hφ` lies
over `a : P ⟶ X`. -/
@[reassoc]
theorem toProjModel_projModelBaseChange_modelIso_inv_toTotal :
    c.toProjModel hP φ hφ ≫ c.equation.projModelBaseChange φ ≫ c.modelIso.inv ≫ c.toTotal =
      a := by
  rw [toProjModel_projModelBaseChange_assoc, Iso.hom_inv_id_assoc, toPullbackCarrier_toTotal]

/-- Through the restriction of `X` to the base of `c`, the morphism `c.toProjModel hP φ hφ` lies
over `p ≫ f : P ⟶ c.base`. -/
@[reassoc]
theorem toProjModel_projModelBaseChange_modelIso_inv_toBase :
    c.toProjModel hP φ hφ ≫ c.equation.projModelBaseChange φ ≫ c.modelIso.inv ≫ c.toBase =
      p ≫ f := by
  rw [toProjModel_projModelBaseChange_assoc, Iso.hom_inv_id_assoc, toPullbackCarrier_toBase]

/-- The morphism `c.toProjModel hP φ hφ` lies over `Y ⟶ Spec Γ(Y, ⊤)`. -/
@[reassoc (attr := simp)]
theorem toProjModel_projModelOver :
    c.toProjModel hP φ hφ ≫ (c.equation.map φ).projModelOver = p ≫ Y.toSpecΓ :=
  IsPullback.lift_snd _ _ _ _

/-- The morphism `c.toProjModel hP φ hφ` is the only one over `Y ⟶ Spec Γ(Y, ⊤)` which lies over
`a : P ⟶ X`. -/
theorem eq_toProjModel {n : P ⟶ (c.equation.map φ).projModel}
    (hn : n ≫ (c.equation.map φ).projModelOver = p ≫ Y.toSpecΓ)
    (hna : n ≫ c.equation.projModelBaseChange φ ≫ c.modelIso.inv ≫ c.toTotal = a) :
    n = c.toProjModel hP φ hφ := by
  refine (c.equation.isPullback_projModelBaseChange φ).hom_ext ?_ (by simp [hn])
  refine c.isPullback_modelIso_inv_toTotal.hom_ext ?_ ?_
  · simp only [Category.assoc, hna, toProjModel_projModelBaseChange_modelIso_inv_toTotal]
  · simp only [Category.assoc, (c.equation.isPullback_projModelBaseChange φ).w, reassoc_of% hn,
      toProjModel_projModelOver_assoc]

/-- A base change `P` of `X` along `f ≫ c.baseMap` is the base change along `Y ⟶ Spec Γ(Y, ⊤)` of
the projective model of the equation of `c` with coefficients extended to `Γ(Y, ⊤)`, through
`c.toProjModel hP φ hφ`. -/
theorem isPullback_toProjModel :
    IsPullback (c.toProjModel hP φ hφ) p (c.equation.map φ).projModelOver Y.toSpecΓ := by
  -- `P` is the base change of the projective model of `c` along `f ≫ c.baseIso.hom`
  have hbig : IsPullback (c.toPullbackCarrier hP ≫ c.modelIso.hom) p c.equation.projModelOver
      (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) := by
    rw [hφ]
    exact (c.isPullback_toPullbackCarrier hP).paste_horiz
      (IsPullback.of_horiz_isIso ⟨c.modelIso_over⟩)
  refine .of_right ?_ (c.toProjModel_projModelOver hP φ hφ)
    (c.equation.isPullback_projModelBaseChange φ)
  rwa [c.toProjModel_projModelBaseChange]

/-- The morphism `c.toProjModel hP φ hφ` carries the section of `P` induced by `zero` to the zero
section of the projective model. -/
theorem toProjModel_zero {z : Y ⟶ P} (hza : z ≫ a = f ≫ c.baseMap ≫ zero) (hzp : z ≫ p = 𝟙 Y) :
    z ≫ c.toProjModel hP φ hφ = Y.toSpecΓ ≫ (c.equation.map φ).projModelZero := by
  have hz : z ≫ c.toPullbackCarrier hP = f ≫ c.pulledZero :=
    c.comp_toPullbackCarrier hP (by simpa using hza)
  refine (c.equation.isPullback_projModelBaseChange φ).hom_ext ?_ ?_
  · rw [Category.assoc, toProjModel_projModelBaseChange, reassoc_of% hz, modelIso_zero,
      Category.assoc, projModelZero_projModelBaseChange, reassoc_of% hφ]
  · simp only [Category.assoc, toProjModel_projModelOver, reassoc_of% hzp,
      projModelZero_projModelOver]
    exact (Category.comp_id _).symm

/-- The morphism `c.toProjModel` does not depend on the base change `P`: a morphism `n` of base
changes of `X` over `Y` commutes with it. -/
theorem comp_toProjModel {P' : Scheme.{u}} {a' : P' ⟶ X} {p' : P' ⟶ Y}
    (hP' : IsPullback a' p' π (f ≫ c.baseMap)) {n : P' ⟶ P} (hna : n ≫ a = a') (hnp : n ≫ p = p') :
    n ≫ c.toProjModel hP φ hφ = c.toProjModel hP' φ hφ := by
  have hn : n ≫ c.toPullbackCarrier hP = c.toPullbackCarrier hP' :=
    c.comp_toPullbackCarrier hP (by simpa using hna)
  refine (c.equation.isPullback_projModelBaseChange φ).hom_ext ?_ ?_
  · rw [Category.assoc, toProjModel_projModelBaseChange, reassoc_of% hn,
      toProjModel_projModelBaseChange]
  · simp [reassoc_of% hnp]

/-- The morphism `c.toProjModel` commutes with base change along `g : Y' ⟶ Y`: for a morphism `n`
of base changes of `X` lying over `g`, the morphism over `Y'`, with coefficients extended along
`g.appTop.hom.comp φ`, followed by the base change of projective models along `g.appTop.hom`, is
`n ≫ c.toProjModel hP φ hφ` after identifying the two coefficient extensions by `map_map`. -/
theorem toProjModel_comp_projModelBaseChange {Y' P' : Scheme.{u}} {a' : P' ⟶ X}
    {p' : P' ⟶ Y'} (g : Y' ⟶ Y) (hP' : IsPullback a' p' π ((g ≫ f) ≫ c.baseMap))
    (hφ' : Y'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (g.appTop.hom.comp φ)) =
      (g ≫ f) ≫ c.baseIso.hom) {n : P' ⟶ P} (hna : n ≫ a = a') (hnp : n ≫ p = p' ≫ g) :
    c.toProjModel hP' (g.appTop.hom.comp φ) hφ' ≫
        eqToHom (congrArg projModel (c.equation.map_map φ g.appTop.hom).symm) ≫
        (c.equation.map φ).projModelBaseChange g.appTop.hom =
      n ≫ c.toProjModel hP φ hφ := by
  have hn : n ≫ c.toPullbackCarrier hP = c.toPullbackCarrier hP' :=
    c.comp_toPullbackCarrier hP (by simpa using hna)
  refine (c.equation.isPullback_projModelBaseChange φ).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ← projModelBaseChange_comp, toProjModel_projModelBaseChange,
      Category.assoc, toProjModel_projModelBaseChange, reassoc_of% hn]
  · rw [Category.assoc, Category.assoc, projModelBaseChange_projModelOver,
      eqToHom_projModelOver_assoc (c.equation.map_map φ g.appTop.hom).symm,
      toProjModel_projModelOver_assoc, CommRingCat.ofHom_hom, ← Scheme.toSpecΓ_naturality]
    simp [reassoc_of% hnp]

end Model

/-! ### The change of variables between two charts over a scheme -/

section VariableChange

variable {S₁ S₂ X₁ X₂ : Scheme.{u}} {π₁ : X₁ ⟶ S₁} {zero₁ : S₁ ⟶ X₁} {π₂ : X₂ ⟶ S₂}
  {zero₂ : S₂ ⟶ X₂} (c₁ : PointedWeierstrassChart π₁ zero₁) (c₂ : PointedWeierstrassChart π₂ zero₂)
  {Y P : Scheme.{u}} {f₁ : Y ⟶ c₁.base} {f₂ : Y ⟶ c₂.base} {a₁ : P ⟶ X₁} {a₂ : P ⟶ X₂}
  {p : P ⟶ Y}

/-- **Two charts over a scheme differ by a unique change of variables.** Let `P` be a base change
over `Y` both of `X₁` along `f₁ ≫ c₁.baseMap` and of `X₂` along `f₂ ≫ c₂.baseMap`, with a section
`z` lying over `zero₁` and `zero₂`. Then the equations `W₁` and `W₂` of `c₁` and `c₂`, with
coefficients extended to `Γ(Y, ⊤)`, are related by a unique change of variables `C` with
`C • W₂ = W₁` which carries `c₁.toProjModel` to `c₂.toProjModel`. -/
theorem existsUnique_variableChange (hP₁ : IsPullback a₁ p π₁ (f₁ ≫ c₁.baseMap))
    (hP₂ : IsPullback a₂ p π₂ (f₂ ≫ c₂.baseMap)) {φ₁ : c₁.ring →+* Γ(Y, ⊤)}
    (hφ₁ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₁) = f₁ ≫ c₁.baseIso.hom)
    {φ₂ : c₂.ring →+* Γ(Y, ⊤)}
    (hφ₂ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₂) = f₂ ≫ c₂.baseIso.hom) {z : Y ⟶ P}
    (hzp : z ≫ p = 𝟙 Y) (hza₁ : z ≫ a₁ = f₁ ≫ c₁.baseMap ≫ zero₁)
    (hza₂ : z ≫ a₂ = f₂ ≫ c₂.baseMap ≫ zero₂) :
    ∃! C : VariableChange Γ(Y, ⊤), ∃ h : C • c₂.equation.map φ₂ = c₁.equation.map φ₁,
      c₂.toProjModel hP₂ φ₂ hφ₂ = c₁.toProjModel hP₁ φ₁ hφ₁ ≫ eqToHom (congrArg projModel h.symm) ≫
        ((c₂.equation.map φ₂).projModelVariableChangeIso C).hom := by
  have H := existsUnique_hom_comp_eq_comp_projModelVariableChangeIso_hom
    (c₁.isPullback_toProjModel hP₁ φ₁ hφ₁) (c₂.isPullback_toProjModel hP₂ φ₂ hφ₂) (Iso.refl P)
    (Category.id_comp p) hzp (c₁.toProjModel_zero hP₁ φ₁ hφ₁ hza₁ hzp)
    (by rw [Iso.refl_hom, Category.id_comp]; exact c₂.toProjModel_zero hP₂ φ₂ hφ₂ hza₂ hzp)
  simp only [Iso.refl_hom, Category.id_comp] at H
  exact H

end VariableChange

section VariableChangeOfCharts

variable (c₁ c₂ : PointedWeierstrassChart π zero) {Y : Scheme.{u}} {f₁ : Y ⟶ c₁.base}
  {f₂ : Y ⟶ c₂.base}

-- The base change of `X` along `f₁ ≫ c₁.baseMap` is one along `f₂ ≫ c₂.baseMap` when they agree.
private theorem isPullback_of_eq (h : f₁ ≫ c₁.baseMap = f₂ ≫ c₂.baseMap) :
    IsPullback (pullback.fst π (f₁ ≫ c₁.baseMap)) (pullback.snd π (f₁ ≫ c₁.baseMap)) π
      (f₂ ≫ c₂.baseMap) := by
  rw [← h]
  exact .of_hasPullback π _

-- `existsUnique_variableChange` for two charts of the same curve, with the section of the base
-- change induced by `zero`; the two maps to `S` agree since `p` has a section.
private theorem existsUnique_variableChange_of_charts {P : Scheme.{u}} {a : P ⟶ X} {p : P ⟶ Y}
    (hP₁ : IsPullback a p π (f₁ ≫ c₁.baseMap)) (hP₂ : IsPullback a p π (f₂ ≫ c₂.baseMap))
    {φ₁ : c₁.ring →+* Γ(Y, ⊤)}
    (hφ₁ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₁) = f₁ ≫ c₁.baseIso.hom)
    {φ₂ : c₂.ring →+* Γ(Y, ⊤)}
    (hφ₂ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₂) = f₂ ≫ c₂.baseIso.hom) :
    ∃! C : VariableChange Γ(Y, ⊤), ∃ h : C • c₂.equation.map φ₂ = c₁.equation.map φ₁,
      c₂.toProjModel hP₂ φ₂ hφ₂ = c₁.toProjModel hP₁ φ₁ hφ₁ ≫ eqToHom (congrArg projModel h.symm) ≫
        ((c₂.equation.map φ₂).projModelVariableChangeIso C).hom := by
  obtain ⟨z, hzp, hza⟩ : ∃ z : Y ⟶ P, z ≫ p = 𝟙 Y ∧ z ≫ a = f₁ ≫ c₁.baseMap ≫ zero :=
    ⟨hP₁.lift (f₁ ≫ c₁.baseMap ≫ zero) (𝟙 Y) (by simp),
      hP₁.lift_snd _ _ _, hP₁.lift_fst _ _ _⟩
  have h : f₁ ≫ c₁.baseMap = f₂ ≫ c₂.baseMap := by
    simpa [reassoc_of% hzp] using z ≫= (hP₁.w.symm.trans hP₂.w)
  exact existsUnique_variableChange c₁ c₂ hP₁ hP₂ hφ₁ hφ₂ hzp hza (by rw [hza, reassoc_of% h])

/-- **The change of variables between two charts over a scheme.** For morphisms `f₁ : Y ⟶ c₁.base`
and `f₂ : Y ⟶ c₂.base` agreeing over `S`, the unique change of variables `C` over `Γ(Y, ⊤)` with
`C • W₂ = W₁` relating the equations `W₁` and `W₂` of `c₁` and `c₂` with coefficients extended to
`Γ(Y, ⊤)`, as presentations of the base change of `X` to `Y` (`variableChange_spec`,
`eq_variableChange`). -/
noncomputable def variableChange (h : f₁ ≫ c₁.baseMap = f₂ ≫ c₂.baseMap) :
    VariableChange Γ(Y, ⊤) :=
  (existsUnique_variableChange_of_charts c₁ c₂ (.of_hasPullback π (f₁ ≫ c₁.baseMap))
    (isPullback_of_eq c₁ c₂ h) (c₁.toSpecΓ_specMap_coeffRingHom f₁)
    (c₂.toSpecΓ_specMap_coeffRingHom f₂)).exists.choose

variable {P : Scheme.{u}} {a : P ⟶ X} {p : P ⟶ Y} (h : f₁ ≫ c₁.baseMap = f₂ ≫ c₂.baseMap)
  (hP₁ : IsPullback a p π (f₁ ≫ c₁.baseMap)) (hP₂ : IsPullback a p π (f₂ ≫ c₂.baseMap))
  {φ₁ : c₁.ring →+* Γ(Y, ⊤)}
  (hφ₁ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₁) = f₁ ≫ c₁.baseIso.hom)
  {φ₂ : c₂.ring →+* Γ(Y, ⊤)}
  (hφ₂ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ₂) = f₂ ≫ c₂.baseIso.hom)

/-- **The defining property of `variableChange`.** On every base change `P` of `X` to `Y`, the
change of variables `C = variableChange c₁ c₂ h` satisfies `C • W₂ = W₁` and carries
`c₁.toProjModel` to `c₂.toProjModel`. -/
theorem variableChange_spec :
    ∃ hC : variableChange c₁ c₂ h • c₂.equation.map φ₂ = c₁.equation.map φ₁,
      c₂.toProjModel hP₂ φ₂ hφ₂ = c₁.toProjModel hP₁ φ₁ hφ₁ ≫ eqToHom (congrArg projModel hC.symm) ≫
        ((c₂.equation.map φ₂).projModelVariableChangeIso (variableChange c₁ c₂ h)).hom := by
  obtain rfl := c₁.eq_coeffRingHom hφ₁
  obtain rfl := c₂.eq_coeffRingHom hφ₂
  have hP₀ := IsPullback.of_hasPullback π (f₁ ≫ c₁.baseMap)
  have hP₀' := isPullback_of_eq c₁ c₂ h
  obtain ⟨hC, hm⟩ := (existsUnique_variableChange_of_charts c₁ c₂ hP₀ hP₀'
    (c₁.toSpecΓ_specMap_coeffRingHom f₁) (c₂.toSpecΓ_specMap_coeffRingHom f₂)).exists.choose_spec
  refine ⟨hC, ?_⟩
  -- transport from the chosen pullback along the comparison isomorphism
  rw [← c₂.comp_toProjModel hP₀' _ _ hP₂ (n := hP₁.isoPullback.hom) hP₁.isoPullback_hom_fst
      hP₁.isoPullback_hom_snd,
    ← c₁.comp_toProjModel hP₀ _ _ hP₁ (n := hP₁.isoPullback.hom) hP₁.isoPullback_hom_fst
      hP₁.isoPullback_hom_snd]
  exact (congrArg (hP₁.isoPullback.hom ≫ ·) hm).trans (Category.assoc _ _ _).symm

/-- **`variableChange` is the only change of variables relating the two charts.** A change of
variables `C` with `C • W₂ = W₁` carrying `c₁.toProjModel` to `c₂.toProjModel` on some base change
`P` of `X` to `Y` is `variableChange c₁ c₂ h`. -/
theorem eq_variableChange {C : VariableChange Γ(Y, ⊤)}
    (hC : ∃ hW : C • c₂.equation.map φ₂ = c₁.equation.map φ₁,
      c₂.toProjModel hP₂ φ₂ hφ₂ = c₁.toProjModel hP₁ φ₁ hφ₁ ≫ eqToHom (congrArg projModel hW.symm) ≫
        ((c₂.equation.map φ₂).projModelVariableChangeIso C).hom) :
    C = variableChange c₁ c₂ h :=
  (existsUnique_variableChange_of_charts c₁ c₂ hP₁ hP₂ hφ₁ hφ₂).unique hC
    (variableChange_spec c₁ c₂ h hP₁ hP₂ hφ₁ hφ₂)

/-- **The change of variables from a chart to itself is `1`.** -/
@[simp]
theorem variableChange_self (c : PointedWeierstrassChart π zero) (g : Y ⟶ c.base) :
    variableChange c c (f₁ := g) (f₂ := g) rfl = 1 := by
  have hP := IsPullback.of_hasPullback π (g ≫ c.baseMap)
  refine (eq_variableChange c c rfl hP hP (c.toSpecΓ_specMap_coeffRingHom g)
    (c.toSpecΓ_specMap_coeffRingHom g) ⟨one_smul _ _, ?_⟩).symm
  rw [projModelVariableChangeIso_one, eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **The changes of variables between three charts compose.** -/
theorem variableChange_mul (c₃ : PointedWeierstrassChart π zero) {f₃ : Y ⟶ c₃.base}
    (h₁₂ : f₁ ≫ c₁.baseMap = f₂ ≫ c₂.baseMap) (h₂₃ : f₂ ≫ c₂.baseMap = f₃ ≫ c₃.baseMap) :
    variableChange c₁ c₂ h₁₂ * variableChange c₂ c₃ h₂₃ =
      variableChange c₁ c₃ (h₁₂.trans h₂₃) := by
  have hP₁ := IsPullback.of_hasPullback π (f₁ ≫ c₁.baseMap)
  have hP₂ := isPullback_of_eq c₁ c₂ h₁₂
  have hP₃ := isPullback_of_eq c₁ c₃ (h₁₂.trans h₂₃)
  have hφ₁ := c₁.toSpecΓ_specMap_coeffRingHom f₁
  have hφ₂ := c₂.toSpecΓ_specMap_coeffRingHom f₂
  have hφ₃ := c₃.toSpecΓ_specMap_coeffRingHom f₃
  obtain ⟨hW₁₂, hm₁₂⟩ := variableChange_spec c₁ c₂ h₁₂ hP₁ hP₂ hφ₁ hφ₂
  obtain ⟨hW₂₃, hm₂₃⟩ := variableChange_spec c₂ c₃ h₂₃ hP₂ hP₃ hφ₂ hφ₃
  exact eq_variableChange c₁ c₃ _ hP₁ hP₃ hφ₁ hφ₃
    (exists_eq_comp_projModelVariableChangeIso_mul_hom hW₁₂ hW₂₃ hm₁₂ hm₂₃)

/-- **The change of variables between two charts commutes with base change**: over `Y'`, along
`g : Y' ⟶ Y`, it is the change of variables over `Y` with coefficients mapped along
`g.appTop : Γ(Y, ⊤) ⟶ Γ(Y', ⊤)`. -/
theorem variableChange_comp {Y' : Scheme.{u}} (g : Y' ⟶ Y) :
    variableChange c₁ c₂ (f₁ := g ≫ f₁) (f₂ := g ≫ f₂)
        (by rw [Category.assoc, Category.assoc, h]) =
      (variableChange c₁ c₂ h).map g.appTop.hom := by
  have hP₁ := IsPullback.of_hasPullback π (f₁ ≫ c₁.baseMap)
  have hP₂ := isPullback_of_eq c₁ c₂ h
  have hsq := IsPullback.of_hasPullback (pullback.snd π (f₁ ≫ c₁.baseMap)) g
  have hP₁' : IsPullback (pullback.fst (pullback.snd π (f₁ ≫ c₁.baseMap)) g ≫
      pullback.fst π (f₁ ≫ c₁.baseMap)) (pullback.snd (pullback.snd π (f₁ ≫ c₁.baseMap)) g) π
      ((g ≫ f₁) ≫ c₁.baseMap) := by
    rw [Category.assoc]
    exact hsq.paste_horiz hP₁
  have hP₂' : IsPullback (pullback.fst (pullback.snd π (f₁ ≫ c₁.baseMap)) g ≫
      pullback.fst π (f₁ ≫ c₁.baseMap)) (pullback.snd (pullback.snd π (f₁ ≫ c₁.baseMap)) g) π
      ((g ≫ f₂) ≫ c₂.baseMap) := by
    rw [Category.assoc]
    exact hsq.paste_horiz hP₂
  have hφ₁ := c₁.toSpecΓ_specMap_coeffRingHom f₁
  have hφ₂ := c₂.toSpecΓ_specMap_coeffRingHom f₂
  have hφ₁' := c₁.toSpecΓ_specMap_coeffRingHom (g ≫ f₁)
  have hφ₂' := c₂.toSpecΓ_specMap_coeffRingHom (g ≫ f₂)
  rw [coeffRingHom_comp] at hφ₁' hφ₂'
  obtain ⟨hW, hm⟩ := variableChange_spec c₁ c₂ h hP₁ hP₂ hφ₁ hφ₂
  obtain ⟨h', hk⟩ := exists_eq_comp_projModelVariableChangeIso_map_hom g.appTop.hom hW hm
    (c₁.equation.map_map _ _).symm (c₂.equation.map_map _ _).symm
    (c₁.toProjModel_comp_projModelBaseChange hP₁ _ hφ₁ g hP₁' hφ₁' rfl pullback.condition)
    (c₂.toProjModel_comp_projModelBaseChange hP₂ _ hφ₂ g hP₂' hφ₂' rfl pullback.condition)
    ((c₁.toProjModel_projModelOver hP₁' _ hφ₁').trans
      (c₂.toProjModel_projModelOver hP₂' _ hφ₂').symm)
  exact (eq_variableChange c₁ c₂ _ hP₁' hP₂' hφ₁' hφ₂' ⟨h', hk⟩).symm

/-- **The change of variables between two equations of one curve.** Let `X` over `Spec R` be
identified with the projective models of the equations `W₁` and `W₂` by `e₁` and `e₂`, and let `C`
with `C • W₂ = W₁` be the change of variables which carries `e₁` to `e₂`. Over a scheme `Y` with a
morphism to `Spec R`, the change of variables between the two charts `ofModelIso` is `C`, with
coefficients read as functions on `Y`. -/
theorem variableChange_ofModelIso {R : Type u} [CommRing R] {X : Scheme.{u}} {π : X ⟶ Spec (.of R)}
    {zero : Spec (.of R) ⟶ X} {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic]
    {e₁ : X ≅ W₁.projModel} (he₁ : e₁.hom ≫ W₁.projModelOver = π)
    (h₁ : zero ≫ e₁.hom = W₁.projModelZero) {e₂ : X ≅ W₂.projModel}
    (he₂ : e₂.hom ≫ W₂.projModelOver = π) (h₂ : zero ≫ e₂.hom = W₂.projModelZero)
    {C : VariableChange R} (hC : C • W₂ = W₁)
    (he : e₂.hom = e₁.hom ≫ eqToHom (congrArg projModel hC.symm) ≫
      (W₂.projModelVariableChangeIso C).hom)
    {f f' : Y ⟶ Spec (.of R)}
    (h : f ≫ (ofModelIso W₁ e₁ he₁ h₁).baseMap = f' ≫ (ofModelIso W₂ e₂ he₂ h₂).baseMap)
    {φ : R →+* Γ(Y, ⊤)}
    (hφ : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = f) :
    variableChange (ofModelIso W₁ e₁ he₁ h₁) (ofModelIso W₂ e₂ he₂ h₂) h = C.map φ := by
  obtain rfl : f = f' := (cancel_mono (𝟙 _)).mp h
  have hP : IsPullback (pullback.fst π f) (pullback.snd π f) π (f ≫ 𝟙 _) := by
    simpa using IsPullback.of_hasPullback π f
  have hφ' : Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) = f ≫ 𝟙 _ := by simpa using hφ
  let m := (ofModelIso W₁ e₁ he₁ h₁).toProjModel hP φ hφ'
  have hm : m ≫ W₁.projModelBaseChange φ = pullback.fst _ _ ≫ e₁.hom := by
    rw [← cancel_mono e₁.inv]
    simpa using
      (ofModelIso W₁ e₁ he₁ h₁).toProjModel_projModelBaseChange_modelIso_inv_toTotal hP φ hφ'
  have hW : C.map φ • W₂.map φ = W₁.map φ := by rw [map_variableChange, hC]
  have h3 : m ≫ eqToHom (congrArg projModel hW.symm) ≫
      ((W₂.map φ).projModelVariableChangeIso (C.map φ)).hom ≫ W₂.projModelBaseChange φ =
        pullback.fst _ _ ≫ e₂.hom := by
    subst hC
    rw [projModelVariableChangeIso_hom_projModelBaseChange W₂ φ C, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, reassoc_of% hm, he, eqToHom_refl, Category.id_comp]
  refine (eq_variableChange _ _ h hP hP hφ' hφ' ⟨hW, ?_⟩).symm
  refine ((ofModelIso W₂ e₂ he₂ h₂).eq_toProjModel hP φ hφ' ?_ ?_).symm
  · simp only [Category.assoc, projModelVariableChangeIso_hom_projModelOver]
    rw [eqToHom_projModelOver hW.symm]
    exact (ofModelIso W₁ e₁ he₁ h₁).toProjModel_projModelOver hP φ hφ'
  · have h4 := congr($h3 ≫ e₂.inv)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h4 ⊢
    exact h4

end VariableChangeOfCharts

/-! ### Covering families of charts -/

/-- The bases of a family of pointed Weierstrass charts whose images cover `S` form an fpqc covering
family, since they are open immersions. -/
theorem ofArrows_baseMap_mem_fpqcTopology {ι : Type*} (c : ι → PointedWeierstrassChart π zero)
    (hc : ∀ s : S, ∃ i, s ∈ Set.range (c i).baseMap) :
    Sieve.ofArrows _ (fun i ↦ (c i).baseMap) ∈ Scheme.fpqcTopology S :=
  Scheme.zariskiTopology_le_fpqcTopology _
    (Scheme.Cover.mem_grothendieckTopology (P := @IsOpenImmersion)
      (.mkOfCovers ι (fun i ↦ (c i).base) (fun i ↦ (c i).baseMap) hc))

end PointedWeierstrassChart

/-- The bases of the pointed Weierstrass charts of an elliptic curve form an fpqc covering family:
they are open immersions whose images cover the base. -/
theorem EllipticCurveGeom.ofArrows_baseMap_mem_fpqcTopology {S : Scheme.{u}}
    (E : EllipticCurveGeom S) :
    Sieve.ofArrows _ (fun c : PointedWeierstrassChart E.structureMap E.zero ↦ c.baseMap) ∈
      Scheme.fpqcTopology S :=
  PointedWeierstrassChart.ofArrows_baseMap_mem_fpqcTopology _ fun s ↦ by
    obtain ⟨A⟩ := E.localModel
    obtain ⟨i, hi⟩ := A.covers s
    exact ⟨A.chart i, hi⟩

end TauCeti.AlgebraicGeometry
