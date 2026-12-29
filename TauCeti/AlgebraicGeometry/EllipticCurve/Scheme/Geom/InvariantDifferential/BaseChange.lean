/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Chart
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.InvariantDifferential.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.BaseChangeHom
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.GeneratorGluing
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-!
# Base change of the invariant differential line

Let `E'` over `S'` be the base change of an elliptic curve `E` over `S` along `f : S' ⟶ S`, given by
a cartesian square with top edge `g : E' ⟶ E` that respects the zero sections. The invariant
differential line is compatible with base change: there is a canonical isomorphism
`f^* ω_{E/S} ≅ ω_{E'/S'}` (`EllipticCurveGeom.invariantDifferentialLineBaseChangeIso`), for an
arbitrary morphism `f`.

The isomorphism is characterised on charts. If a pointed Weierstrass chart `k` of `E'` is the base
change of a chart `c` of `E`, it carries the pullback of the invariant differential `ω_c` to `ω_k`
(`EllipticCurveGeom.baseChangeHom_invariantDifferentialLineBaseChangeIso_hom_app`), and it is the
only morphism that does so for a set of charts covering `S'`
(`EllipticCurveGeom.eq_invariantDifferentialLineBaseChangeIso`). It exists because the charts of
`E'` that are base changes of charts of `E` cover `S'`, and the change of variables between two of
them is that between the original charts, so the pullbacks of the `ω_c` and the `ω_k` have the same
transition functions. The characterisation gives the identity and composition laws.

The square is arbitrary, so the results apply to the chosen base change `E.baseChange f` through
`EllipticCurveGeom.isPullback_baseChange` as well as to any other presentation of `E'` as a base
change.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.invariantDifferentialLineBaseChangeIso`: the
  isomorphism `f^* ω_{E/S} ≅ ω_{E'/S'}`.

## Main results

* `EllipticCurveGeom.baseChangeHom_invariantDifferentialLineBaseChangeIso_hom_app`:
  its value on the invariant differentials of charts.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.baseChange_globalChartDifferential`: its value on the
  global section given by a chart over all of `S`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.hom_ext_pullback_invariantDifferentialLine`:
  morphisms out of `f^* ω_{E/S}` are determined, locally on `S'`, by their values on the pullbacks
  of the invariant differentials of charts of `E`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.eq_invariantDifferentialLineBaseChangeIso`:
  uniqueness.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.invariantDifferentialLineBaseChangeIso_id` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.invariantDifferentialLineBaseChangeIso_comp`:
  the isomorphisms for the identity square and for composite squares.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry WeierstrassCurve

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

open PointedWeierstrassChart Scheme.Modules

noncomputable section

variable {S S' : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom S'}
  {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
  (hg : IsPullback g E'.structureMap E.structureMap f)

section Glue

-- A chart of `E'` together with a chart of `E` of which it is a base change.
private structure BaseChangeChart where
  chart : PointedWeierstrassChart E'.structureMap E'.zero
  source : PointedWeierstrassChart E.structureMap E.zero
  map : chart.base ⟶ source.base
  isBaseChange : IsBaseChange hg chart source map

variable {hg}

-- The pullback of the invariant differential of the chart of `E`, a section of `f^* ω_{E/S}` over
-- the base of the chart of `E'`.
private def pulledDifferential (i : BaseChangeChart hg) :
    Γ((Scheme.Modules.pullback (i.chart.baseMap ≫ f)).obj E.invariantDifferentialLine.obj, ⊤) :=
  bigSectionsRestrictLE _ i.map i.isBaseChange.comp_baseMap ⊤ ⊤ i.map.preimage_top.ge
    (E.chartDifferential i.source)

private theorem isIso_unitHomEquivTop_symm_pulledDifferential (i : BaseChangeChart hg) :
    IsIso (C := i.chart.base.Modules) (((Scheme.Modules.pullback (i.chart.baseMap ≫ f)).obj
      E.invariantDifferentialLine.obj).unitHomEquivTop.symm (pulledDifferential i)) := by
  rw [pulledDifferential]
  exact isIso_unitHomEquivTop_symm_bigSectionsRestrictLE _ _ _
    (E.isIso_unitHomEquivTop_symm_chartDifferential i.source)

-- The pullbacks of the invariant differentials have the transition functions of the charts of `E'`.
private theorem bigSectionsRestrictLE_pulledDifferential (i j : BaseChangeChart hg) {Y : Scheme.{u}}
    (a : Y ⟶ i.chart.base) (b : Y ⟶ j.chart.base) {q : Y ⟶ S'} (ha : a ≫ i.chart.baseMap = q)
    (hb : b ≫ j.chart.baseMap = q) :
    bigSectionsRestrictLE E.invariantDifferentialLine.obj a
        (by rw [← ha, Category.assoc] : a ≫ i.chart.baseMap ≫ f = q ≫ f) ⊤ ⊤ a.preimage_top.ge
        (pulledDifferential i) =
      ((variableChange i.chart j.chart (ha.trans hb.symm)).u : Γ(Y, ⊤)) •
        bigSectionsRestrictLE E.invariantDifferentialLine.obj b
          (by rw [← hb, Category.assoc] : b ≫ j.chart.baseMap ≫ f = q ≫ f) ⊤ ⊤ b.preimage_top.ge
          (pulledDifferential j) := by
  rw [pulledDifferential, pulledDifferential, bigSectionsRestrictLE_comp,
    bigSectionsRestrictLE_comp, i.isBaseChange.variableChange_eq j.isBaseChange]
  exact E.bigSectionsRestrictLE_chartDifferential _ _ _ _

-- The charts of `E'` which are base changes of charts of `E` form an fpqc covering family.
private theorem ofArrows_chart_mem_fpqcTopology (h0 : E'.zero ≫ g = f ≫ E.zero) :
    Sieve.ofArrows _ (fun i : BaseChangeChart hg ↦ i.chart.baseMap) ∈ Scheme.fpqcTopology S' :=
  PointedWeierstrassChart.ofArrows_baseMap_mem_fpqcTopology _ fun s ↦ by
    obtain ⟨A⟩ := E.localModel
    obtain ⟨i, hi⟩ := A.covers (f s)
    obtain ⟨k, h, H, hs⟩ := (A.chart i).exists_isBaseChange hg h0 E'.zero_comp hi
    exact ⟨⟨k, _, h, H⟩, hs⟩

-- The isomorphism, characterised on all the charts of `E'` which are base changes.
private theorem existsUnique_iso (h0 : E'.zero ≫ g = f ≫ E.zero) :
    ∃! θ : (Scheme.Modules.pullback f).obj E.invariantDifferentialLine.obj ≅
        E'.invariantDifferentialLine.obj,
      ∀ i : BaseChangeChart hg, (baseChangeHom θ.hom i.chart.baseMap).app ⊤ (pulledDifferential i) =
        E'.chartDifferential i.chart := by
  have key := Descent.existsUnique_iso_app_eq_of_ofArrows_mem_fpqcTopology
    (M := (Scheme.Modules.pullback f).obj E.invariantDifferentialLine.obj)
    (N := E'.invariantDifferentialLine.obj) (fun i : BaseChangeChart hg ↦ i.chart.baseMap)
    (ofArrows_chart_mem_fpqcTopology h0)
    (fun i ↦ (baseChangeHom (𝟙 _) i.chart.baseMap).app ⊤ (pulledDifferential i))
    (fun i ↦ E'.chartDifferential i.chart) (fun i ↦ ?_)
    (fun i ↦ E'.isIso_unitHomEquivTop_symm_chartDifferential i.chart)
    fun i j ↦ ⟨_, ?_, E'.bigSectionsRestrictLE_chartDifferential _ _ _ _⟩
  · -- Evaluating a morphism on the generators is evaluating its base changes.
    refine (existsUnique_congr fun θ ↦ forall_congr' fun i ↦ ?_).mp key
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, ← baseChangeHom_comp,
      Category.id_comp]
  · exact isIso_unitHomEquivTop_symm_app _ _ (isIso_unitHomEquivTop_symm_pulledDifferential i)
  · rw [bigSectionsRestrictLE_baseChangeHom_app, bigSectionsRestrictLE_baseChangeHom_app,
      bigSectionsRestrictLE_pulledDifferential i j _ _ pullback.condition rfl,
      Scheme.Modules.Hom.app_smul]

end Glue

/-- **Base change of the invariant differential line.** If `E'` is the base change of `E` along an
arbitrary morphism `f : S' ⟶ S`, by a cartesian square `hg` respecting the zero sections, this is
the canonical isomorphism `f^* ω_{E/S} ≅ ω_{E'/S'}`. It is characterised by
`baseChangeHom_invariantDifferentialLineBaseChangeIso_hom_app`: it carries the pullback of the
invariant differential of a chart of `E` to the invariant differential of its base change. -/
def invariantDifferentialLineBaseChangeIso (h0 : E'.zero ≫ g = f ≫ E.zero) :
    (Scheme.Modules.pullback f).obj E.invariantDifferentialLine.obj ≅
      E'.invariantDifferentialLine.obj :=
  (existsUnique_iso (hg := hg) h0).choose

/-- If the chart `k` of `E'` is the base change of the chart `c` of `E`, the base change isomorphism
`f^* ω_{E/S} ≅ ω_{E'/S'}` carries the pullback of the invariant differential `ω_c` to `ω_k`. -/
theorem baseChangeHom_invariantDifferentialLineBaseChangeIso_hom_app
    (h0 : E'.zero ≫ g = f ≫ E.zero) {k : PointedWeierstrassChart E'.structureMap E'.zero}
    {c : PointedWeierstrassChart E.structureMap E.zero} {h : k.base ⟶ c.base}
    (H : IsBaseChange hg k c h) :
    (baseChangeHom (invariantDifferentialLineBaseChangeIso hg h0).hom k.baseMap).app ⊤
        (bigSectionsRestrictLE E.invariantDifferentialLine.obj h H.comp_baseMap ⊤ ⊤
          h.preimage_top.ge (E.chartDifferential c)) =
      E'.chartDifferential k :=
  -- By definition the isomorphism is the one chosen from `existsUnique_iso`, and the section on the
  -- left is `pulledDifferential ⟨k, c, h, H⟩`.
  (existsUnique_iso (hg := hg) h0).choose_spec.1 ⟨k, c, h, H⟩

/-- Two morphisms out of `f^* ω_{E/S}` are equal if around every point of `S'` there is an open
immersion `j : V ⟶ S'` with a morphism `h` over `f` to the base of a chart `c` of `E`, over which
they agree on the pullback of the invariant differential `ω_c`. -/
theorem hom_ext_pullback_invariantDifferentialLine {N : S'.Modules}
    {φ ψ : (Scheme.Modules.pullback f).obj E.invariantDifferentialLine.obj ⟶ N}
    (H : ∀ s : S', ∃ (V : Scheme.{u}) (j : V ⟶ S') (_ : IsOpenImmersion j)
      (c : PointedWeierstrassChart E.structureMap E.zero) (h : V ⟶ c.base)
      (w : h ≫ c.baseMap = j ≫ f), s ∈ Set.range j ∧
        (baseChangeHom φ j).app ⊤ (bigSectionsRestrictLE E.invariantDifferentialLine.obj h
          w ⊤ ⊤ h.preimage_top.ge (E.chartDifferential c)) =
        (baseChangeHom ψ j).app ⊤ (bigSectionsRestrictLE E.invariantDifferentialLine.obj h
          w ⊤ ⊤ h.preimage_top.ge (E.chartDifferential c))) :
    φ = ψ := by
  choose V j hj c h w hs hφ using H
  have hcov : TopologicalSpace.IsOpenCover fun s ↦ (j s).opensRange :=
    .mk (top_unique fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hs s⟩)
  refine (jointlyFaithful_pullback_of_isOpenCover_opensRange j hcov).map_injective fun s ↦ ?_
  have := isIso_unitHomEquivTop_symm_bigSectionsRestrictLE (h s) (w s) _
    (E.isIso_unitHomEquivTop_symm_chartDifferential (c s))
  have h := hom_ext_of_epi_unitHomEquivTop_symm _
    (IsIso.epi_of_iso (C := (V s).Modules) _) (hφ s)
  rwa [baseChangeHom_def, baseChangeHom_def, cancel_epi] at h

/-- **Uniqueness of the base change isomorphism.** A morphism `f^* ω_{E/S} ⟶ ω_{E'/S'}` which,
around every point of `S'`, carries the pullback of the invariant differential `ω_c` to `ω_k` for
some chart `k` that is the base change of a chart `c`, is the base change isomorphism. -/
theorem eq_invariantDifferentialLineBaseChangeIso (h0 : E'.zero ≫ g = f ≫ E.zero)
    {θ : (Scheme.Modules.pullback f).obj E.invariantDifferentialLine.obj ⟶
      E'.invariantDifferentialLine.obj}
    (hθ : ∀ s : S', ∃ (k : PointedWeierstrassChart E'.structureMap E'.zero)
      (c : PointedWeierstrassChart E.structureMap E.zero) (h : k.base ⟶ c.base)
      (H : IsBaseChange hg k c h), s ∈ Set.range k.baseMap ∧
        (baseChangeHom θ k.baseMap).app ⊤ (bigSectionsRestrictLE E.invariantDifferentialLine.obj h
          H.comp_baseMap ⊤ ⊤ h.preimage_top.ge (E.chartDifferential c)) = E'.chartDifferential k) :
    θ = (invariantDifferentialLineBaseChangeIso hg h0).hom :=
  hom_ext_pullback_invariantDifferentialLine fun s ↦ by
    obtain ⟨k, c, h, H, hs, hk⟩ := hθ s
    exact ⟨k.base, k.baseMap, k.baseMap_open, c, h, H.comp_baseMap, hs, hk.trans
      (baseChangeHom_invariantDifferentialLineBaseChangeIso_hom_app hg h0 H).symm⟩

/-- **Base change of the differential of a chart over the whole base.** Let the chart `k` of `E'`
be the base change of the chart `c` of `E`, with sections `j'` and `j` of the inclusions of their
bases. Then the global section of `ω_{E/S}` given by `c` pulls back
to the global section of `ω_{E'/S'}` given by `k`. -/
theorem baseChange_globalChartDifferential (h0 : E'.zero ≫ g = f ≫ E.zero)
    {k : PointedWeierstrassChart E'.structureMap E'.zero}
    {c : PointedWeierstrassChart E.structureMap E.zero} {h : k.base ⟶ c.base}
    (H : IsBaseChange hg k c h) (j : S ⟶ c.base) (hj : j ≫ c.baseMap = 𝟙 S)
    (j' : S' ⟶ k.base) (hj' : j' ≫ k.baseMap = 𝟙 S') :
    (invariantDifferentialLineBaseChangeIso hg h0).hom.app ⊤
        (f.pullbackSectionsLE _ ⊤ ⊤ f.preimage_top.ge (E.globalChartDifferential c j hj)) =
      E'.globalChartDifferential k j' hj' := by
  have hjj : j' ≫ h = f ≫ j := by
    rw [← cancel_mono c.baseMap, Category.assoc, Category.assoc, H.comp_baseMap, hj,
      reassoc_of% hj', Category.comp_id]
  rw [globalChartDifferential_def, globalChartDifferential_def, Iso.app_hom, Iso.app_hom,
    pullbackSectionsLE_pullbackId_hom_app,
    ← baseChangeHom_invariantDifferentialLineBaseChangeIso_hom_app hg h0 H,
    bigSectionsRestrictLE_baseChangeHom_app _ j' hj', pullbackId_hom_app_baseChangeHom_app,
    pullbackCongr_hom_app_bigSectionsRestrictLE, bigSectionsRestrictLE_comp,
    bigSectionsRestrictLE_comp]
  exact congrArg _ (bigSectionsRestrictLE_congr _ hjj.symm _ _ _ _ _)

variable (E) in
/-- The base change isomorphism for the identity square is the canonical isomorphism
`(𝟙 S)^* ω_{E/S} ≅ ω_{E/S}`. -/
@[simp]
theorem invariantDifferentialLineBaseChangeIso_id :
    invariantDifferentialLineBaseChangeIso (E := E) (E' := E) (g := 𝟙 _) (f := 𝟙 S)
        (.of_horiz_isIso ⟨by simp⟩) (by simp) =
      (Scheme.Modules.pullbackId S).app E.invariantDifferentialLine.obj := by
  refine Iso.ext (eq_invariantDifferentialLineBaseChangeIso _ _ fun s ↦ ?_).symm
  obtain ⟨A⟩ := E.localModel
  obtain ⟨i, hi⟩ := A.covers s
  refine ⟨A.chart i, A.chart i, 𝟙 _, .refl _, hi, ?_⟩
  rw [Iso.app_hom, baseChangeHom_pullbackId_hom_app, pullbackCongr_hom_app_bigSectionsRestrictLE,
    bigSectionsRestrictLE_id]
  simp

/-- The base change isomorphism for a composite of cartesian squares is the composite
`(f' ≫ f)^* ω_{E/S} ≅ f'^* f^* ω_{E/S} ≅ f'^* ω_{E'/S'} ≅ ω_{E''/S''}`. -/
@[reassoc]
theorem invariantDifferentialLineBaseChangeIso_comp {S'' : Scheme.{u}}
    {E'' : EllipticCurveGeom S''} {g' : E''.carrier ⟶ E'.carrier} {f' : S'' ⟶ S'}
    (hg' : IsPullback g' E''.structureMap E'.structureMap f') (h0 : E'.zero ≫ g = f ≫ E.zero)
    (h0' : E''.zero ≫ g' = f' ≫ E'.zero) :
    (Scheme.Modules.pullbackComp f' f).inv.app E.invariantDifferentialLine.obj ≫
        (Scheme.Modules.pullback f').map (invariantDifferentialLineBaseChangeIso hg h0).hom ≫
          (invariantDifferentialLineBaseChangeIso hg' h0').hom =
      (invariantDifferentialLineBaseChangeIso (hg'.paste_horiz hg)
        (by rw [reassoc_of% h0', h0, Category.assoc])).hom := by
  refine eq_invariantDifferentialLineBaseChangeIso _ _ fun s ↦ ?_
  -- Around `s`, take a base change `l` of a base change `k` of a chart `c` of `E`.
  obtain ⟨A⟩ := E.localModel
  obtain ⟨i, hi⟩ := A.covers (f (f' s))
  obtain ⟨k, h, H, hk⟩ := (A.chart i).exists_isBaseChange hg h0 E'.zero_comp hi
  obtain ⟨l, h', H', hl⟩ := k.exists_isBaseChange hg' h0' E''.zero_comp hk
  refine ⟨l, A.chart i, h' ≫ h, H'.trans H, hl, ?_⟩
  rw [baseChangeHom_pullbackComp_inv_app_comp, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    pullbackCongr_hom_app_bigSectionsRestrictLE]
  have w : h' ≫ k.baseMap ≫ f = (l.baseMap ≫ f') ≫ f := by
    rw [← Category.assoc, H'.comp_baseMap]
  rw [← bigSectionsRestrictLE_comp _ h H.comp_baseMap h' w ⊤ ⊤ ⊤ h.preimage_top.ge
      h'.preimage_top.ge, ← bigSectionsRestrictLE_baseChangeHom_app _ h' H'.comp_baseMap,
    baseChangeHom_invariantDifferentialLineBaseChangeIso_hom_app hg h0 H,
    baseChangeHom_invariantDifferentialLineBaseChangeIso_hom_app hg' h0' H']

end

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
