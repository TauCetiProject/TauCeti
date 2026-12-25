/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.Algebra
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.ResidueField

/-!
# Atlases restrict to open subfunctors

If `X` has an atlas of dimension `d` over a Noetherian ring `k` and `V` is an open subfunctor of
`X`, then `V` has an atlas of dimension `d` (`HasAtlas.of_isOpenSubfunctor`). The trace of `V` on a
chart `c` is the basic open of a finitely generated ideal of its (Noetherian) algebra, so the
restrictions of `c` to the basic opens of finitely many generators (`EtaleChart.restrictOpen`) are
charts of `V` that cover the field points of `V` in `c`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/General/Geometry/EtaleCharts.lean`: declaration `New.Variety.IsChartCovered.comap`,
  here for an open subfunctor in place of an open immersion.
-/

public section

open CategoryTheory Opposite TauCeti.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [CommRing k] {X : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}

/-- The restriction of an étale chart `c` of `X` to the basic open `D(r)`, as a chart of an open
subfunctor `V` that contains the image of the point of `c` in `R[1/r]`. -/
@[expose] noncomputable def EtaleChart.restrictOpen (c : EtaleChart X d) {V : Subfunctor X}
    (r : c.R) (hr : X.map (_root_.CommAlgCat.principalLocalizationMap c.R r).op.op c.pt ∈
      V.obj (op (op (_root_.CommAlgCat.of k (Localization.Away r))))) :
    EtaleChart V.toFunctor d where
  R := _root_.CommAlgCat.of k (Localization.Away r)
  coord i := algebraMap c.R _ (c.coord i)
  etale_aeval := c.etale_aeval_away r
  pt := ⟨_, hr⟩
  isOpenImmersion := by
    refine IsOpenImmersion.of_comp (p := V.ι) ?_
    rw [yonedaEquiv_symm_naturality_right]
    exact (c.away r _ (c.etale_aeval_away r)).isOpenImmersion

/-- The algebra of the restriction of `c` to `D(r)` is `R[1/r]`. -/
@[simp]
theorem EtaleChart.restrictOpen_R (c : EtaleChart X d) {V : Subfunctor X} (r : c.R)
    (hr : X.map (_root_.CommAlgCat.principalLocalizationMap c.R r).op.op c.pt ∈
      V.obj (op (op (_root_.CommAlgCat.of k (Localization.Away r))))) :
    (c.restrictOpen r hr).R = _root_.CommAlgCat.of k (Localization.Away r) :=
  rfl

/-- The coordinates of the restriction of `c` to `D(r)` are the images of those of `c`. -/
@[simp]
theorem EtaleChart.restrictOpen_coord (c : EtaleChart X d) {V : Subfunctor X} (r : c.R)
    (hr : X.map (_root_.CommAlgCat.principalLocalizationMap c.R r).op.op c.pt ∈
      V.obj (op (op (_root_.CommAlgCat.of k (Localization.Away r))))) (i : Fin d) :
    (c.restrictOpen r hr).coord i = algebraMap c.R (Localization.Away r) (c.coord i) :=
  rfl

/-- The point of the restriction of `c` to `D(r)` is the image of the point of `c` in
`X(R[1/r])`. -/
@[simp]
theorem EtaleChart.restrictOpen_pt_val (c : EtaleChart X d) {V : Subfunctor X} (r : c.R)
    (hr : X.map (_root_.CommAlgCat.principalLocalizationMap c.R r).op.op c.pt ∈
      V.obj (op (op (_root_.CommAlgCat.of k (Localization.Away r))))) :
    (c.restrictOpen r hr).pt.val =
      X.map (_root_.CommAlgCat.principalLocalizationMap c.R r).op.op c.pt :=
  rfl

/-- A point lies in the locus of a restricted chart exactly when its image in `X` comes from the
point of `c` along a map sending `r` to a unit. -/
theorem EtaleChart.mem_locus_restrictOpen_obj_iff {c : EtaleChart X d} {V : Subfunctor X}
    {r : c.R} (hr : X.map (_root_.CommAlgCat.principalLocalizationMap c.R r).op.op c.pt ∈
      V.obj (op (op (_root_.CommAlgCat.of k (Localization.Away r)))))
    {A : _root_.CommAlgCat.{u} k} {x : V.toFunctor.obj (op (op A))} :
    x ∈ (c.restrictOpen r hr).locus.obj (op (op A)) ↔
      ∃ φ : c.R ⟶ A, IsUnit (φ r) ∧ X.map φ.op.op c.pt = x.val := by
  rw [← c.mem_locus_away_obj_iff r _ (c.etale_aeval_away r), EtaleChart.mem_locus_obj_iff,
    EtaleChart.mem_locus_obj_iff]
  -- the restricted chart and `c.away r` have the same algebra, and the same point in `X`
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ, congrArg Subtype.val hψ⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ, Subtype.ext hψ⟩⟩

/-- **An atlas restricts to open subfunctors.** If `X` has an atlas of dimension `d` over a
Noetherian ring `k` and `V` is an open subfunctor of `X`, then `V` has an atlas of dimension `d`. -/
theorem HasAtlas.of_isOpenSubfunctor [IsNoetherianRing k] (hX : HasAtlas X d) {V : Subfunctor X}
    (hV : IsOpenSubfunctor V) : HasAtlas V.toFunctor d where
  isSeparated :=
    have (A : _root_.CommAlgCat.{u} k) : Mono ((Functor.whiskerLeft (opOp _) V.ι).app A) :=
      (mono_iff_injective _).2 Subtype.val_injective
    have : Mono (Functor.whiskerLeft (opOp _) V.ι) := NatTrans.mono_of_mono_app _
    hX.isSeparated.of_mono (Functor.whiskerLeft (opOp _) V.ι)
  exists_finite_charts := by
    obtain ⟨S, hS, hcov⟩ := hX.exists_finite_charts
    -- The trace of `V` on a chart is the basic open of finitely many elements `gens c`.
    have hI (c : EtaleChart X d) : ∃ s : Finset c.R, ∀ (B : _root_.CommAlgCat.{u} k) (φ : c.R ⟶ B),
        X.map φ.op.op c.pt ∈ V.obj (op (op B)) ↔
          (Ideal.span (s : Set c.R)).map (φ.hom : c.R →+* B) = ⊤ := by
      obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff _).1 hV c.R c.pt
      have := c.isNoetherianRing_R
      obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
      exact ⟨s, fun B φ ↦ (hI B φ).trans (by rw [← hs])⟩
    choose gens hgens using hI
    have hr (c : EtaleChart X d) (a : gens c) :
        X.map (_root_.CommAlgCat.principalLocalizationMap c.R a).op.op c.pt ∈
          V.obj (op (op (_root_.CommAlgCat.of k (Localization.Away (a : c.R))))) :=
      (hgens c _ _).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
        (Ideal.subset_span a.prop)) (by
          rw [RingHom.coe_coe, _root_.CommAlgCat.principalLocalizationMap_hom_apply]
          exact IsLocalization.Away.algebraMap_isUnit _))
    refine ⟨⋃ c ∈ S, Set.range fun a : gens c ↦ c.restrictOpen a (hr c a),
      hS.biUnion fun c _ ↦ Set.finite_range _, fun K hK x ↦ ?_⟩
    let := hK.toField
    obtain ⟨c, hc, hxc⟩ := hcov K hK x.val
    obtain ⟨ζ, hζ⟩ := c.mem_locus_obj_iff.1 hxc
    -- Some generator does not vanish at `x`.
    obtain ⟨a, ha⟩ : ∃ a : gens c, ζ.hom a ≠ 0 := by
      have h := (mem_iff_not_le_ker_of_isField (hgens c) hK ζ).1 (hζ ▸ x.prop)
      rw [Ideal.span_le, Set.not_subset] at h
      obtain ⟨b, hb, hζb⟩ := h
      exact ⟨⟨b, hb⟩, fun h0 ↦ hζb (RingHom.mem_ker.2 h0)⟩
    exact ⟨_, Set.mem_biUnion hc ⟨a, rfl⟩,
      (EtaleChart.mem_locus_restrictOpen_obj_iff (hr c a)).2 ⟨ζ, Ne.isUnit ha, hζ⟩⟩

end TauCeti.FunctorOfPoints
