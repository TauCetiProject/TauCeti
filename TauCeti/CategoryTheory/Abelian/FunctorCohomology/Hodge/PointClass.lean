/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.RationalPoint
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.GrothendieckSymbol.Raised
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.MayerVietoris

/-!
# The classes of rational points in Hodge cohomology

Let `X` be a separated functor of points over a field `k` and `z ∈ X(k)` a rational point in the
locus of an étale chart of dimension `d`. This file defines the class `cl(z) ∈ H^d_Hdg(X)`.

For a set `s` of rational points, let `X ∖ s` be the subfunctor of the points none of whose values
in fields comes from `s` (`TauCeti.FunctorOfPoints.offPoints`). The Hodge cohomology of `X`
relative to `X ∖ s` is that of `X` with support in `s`. If functions `g₁, …, g_d` on a chart `c`
cut out `z ∈ s`, they are unimodular on `c` off `s`, so Grothendieck's symbol `[dg/g]` is a class on
`c` with support in `s`. A class with support in `s` has *multiplicity `a ∈ k`* at `z` if it
restricts to `a • [dg/g]` for some such `c` and `g`.

By excision, classes with support at `z` are the same on `X` and on a chart containing `z`. So
`[dg/g]` is the restriction of exactly one class of `X` with support at `z`; as the symbol only
depends on the ideal of `g`, two classes with support at `z` and multiplicity `1` agree, and `cl(z)`
is their image in the cohomology of `X`. By the Mayer–Vietoris decomposition of supports, a class
with support in a finite set `s` and multiplicity `n(z)` at each `z ∈ s` has image
`∑ z ∈ s, n(z) • cl(z)`.

Excision needs coefficients in the universe of Hodge pairs, so all classes here are raised classes
(`CategoryTheory.Functor.RaisedHodgeCohomology`).

## Main definitions

* `TauCeti.FunctorOfPoints.supportedChains s`: the relative chains `ℤ[X] / ℤ[X ∖ s]`.
* `TauCeti.FunctorOfPoints.EtaleChart.restrict`: the restriction of classes with support to a chart.
* `TauCeti.FunctorOfPoints.forgetSupport`, `TauCeti.FunctorOfPoints.extendSupport`: the maps from
  classes with support in `s` to classes of `X` and to classes with larger support.
* `TauCeti.FunctorOfPoints.HasMultiplicity ξ z a`: the class `ξ` has multiplicity `a` at `z`.
* `TauCeti.FunctorOfPoints.pointClass d z`: the class of the rational point `z`.

## Main results

* `TauCeti.FunctorOfPoints.EtaleChart.bijective_restrict`: excision to a chart containing `s`.
* `TauCeti.FunctorOfPoints.EtaleChart.existsUnique_restrict_eq_tupleSymbol`: for functions `g`
  cutting out `z` on a chart, exactly one class with support at `z` restricts to `[dg/g]`.
* `TauCeti.FunctorOfPoints.EtaleChart.exists_hasMultiplicity_one`: every rational point in the locus
  of a chart has a class with support at it and multiplicity `1`.
* `TauCeti.FunctorOfPoints.HasMultiplicity.forgetSupport_eq_pointClass`: every class with support at
  `z` and multiplicity `1` has image `pointClass d z`.
* `TauCeti.FunctorOfPoints.forgetSupport_eq_sum_smul_pointClass`: a class with support in a finite
  set and multiplicities `n` has image `∑ z ∈ s, n z • pointClass d z`.

## References

* R. Hartshorne, *Residues and Duality*, Lecture Notes in Math. 20, Springer, 1966, III.9
  (Grothendieck's residue symbol).
* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` (declarations `New.Variety.IsLocalSymbol`,
  `New.Variety.IsPointSum`, `New.Variety.pointClass`,
  `New.Variety.EtaleChart.exists_isLocalSymbol`, `New.Variety.IsPointSum.map_eq_pointClass`,
  `New.Variety.IsPointSum.map_eq_sum_pointClass`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  notions and results correspond to these declarations.
-/

public section

open CategoryTheory Limits Opposite TauCeti.CommAlgCat TauCeti.CommAlgCat.HodgePair
open CategoryTheory.NatTrans

universe t u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {k : Type u} [CommRing k] {X : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}

/-- The relative chains `ℤ[X] / ℤ[X ∖ s]` of `X` and the complement of a set `s` of rational points,
on commutative `k`-algebras. Their Hodge cohomology is that of `X` with support in `s`. -/
noncomputable abbrev supportedChains (s : Set (X.obj (op (op (of k k))))) :
    _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} :=
  cokernel (Functor.whiskerRight ((offPoints s).whiskerLeft (opOp _)).ι AddCommGrpCat.free)

namespace EtaleChart

variable (c : EtaleChart X d) {s : Set (X.obj (op (op (of k k))))} {z : X.obj (op (op (of k k)))}
  [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]

/-- The restriction of Hodge classes of `X` with support in `s` to the chart `c`, as classes of the
chart relative to its part off `s`. -/
noncomputable abbrev restrict (s : Set (X.obj (op (op (of k k))))) (q : ℕ) :
    (supportedChains s).RaisedHodgeCohomology.{t} q →ₗ[k]
      (cokernel (Functor.whiskerRight (((offPoints s).whiskerLeft (opOp _)).preimage c.pointMap).ι
        AddCommGrpCat.free)).RaisedHodgeCohomology.{t} q :=
  raisedHodgeCohomologyPullback.{t} (Subfunctor.relativeFreeMap _ _ c.pointMap le_rfl) q

/-- **Excision to a chart.** For `X` separated and `s` a finite set of rational points in the locus
of the chart `c`, the classes of `X` with support in `s` are those of the chart. -/
theorem bijective_restrict
    (hX : (opOp (CommAlgCat.{u} k) ⋙ X).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat))
    (hs : s.Finite) (hsc : ∀ z ∈ s, z ∈ c.locus.obj (op (op (of k k)))) (q : ℕ) :
    Function.Bijective (c.restrict.{t} s q) :=
  raisedHodgeCohomologyPullback_bijective.{t}
    (isExtEquivFor_uliftCoeff_whiskerLeft_relativeFreeMap_of_isField.{t} c.pointMap (offPoints s)
      c.isOpenSubfunctor_locus c.range_pointMap.ge fun K hK x hx ↦
        ⟨offPoints s, isOpenSubfunctor_offPoints hX hs,
          (mem_offPoints_iff_of_isField hX hK).2 fun h ↦ by
            obtain ⟨z, hz, rfl⟩ := comesFromPoints_iff.1 h
            exact hx (constPt_def z K ▸ c.locus.map _ (hsc z hz)), le_rfl⟩)

/-- Let `β` carry the point of the chart `c` to that of `c'`. If a class restricts to `a • [dg/g]`
on `c`, it restricts to the same multiple of the symbol of the image of `g` on `c'`. -/
lemma restrict_eq_smul_tupleSymbol_of_map {c c' : EtaleChart X d} (β : c.R ⟶ c'.R)
    (hβ : X.map β.op.op c.pt = c'.pt) {ξ : (supportedChains s).RaisedHodgeCohomology.{t} d}
    {a : k} {g : Fin d → c.R} (hz : z ∈ s)
    (hg : (opOp _ ⋙ X).CutsOutLocus (ComesFromPoints {z}) c.pt g)
    (hg' : (opOp _ ⋙ X).CutsOutLocus (ComesFromPoints {z}) c'.pt (β.hom ∘ g))
    (h : c.restrict.{t} s d ξ = a • tupleSymbol.{t} g (c.preimage_offPoints_le hz hg)) :
    c'.restrict.{t} s d ξ = a • tupleSymbol.{t} (β.hom ∘ g) (c'.preimage_offPoints_le hz hg') := by
  have hW : ((offPoints s).whiskerLeft (opOp _)).preimage c'.pointMap ≤
      (((offPoints s).whiskerLeft (opOp _)).preimage c.pointMap).preimage
        (uliftCoyoneda.{0}.map β.op) := by
    rw [← Subfunctor.preimage_comp, map_comp_pointMap β hβ]
  have h' := congrArg (raisedHodgeCohomologyPullback.{t} (Subfunctor.relativeFreeMap _ _ _ hW) d) h
  rw [map_smul,
    raisedHodgeCohomologyPullback_tupleSymbol β g _ hW (c'.preimage_offPoints_le hz hg'),
    ← raisedHodgeCohomologyPullback_comp_apply, Subfunctor.relativeFreeMap_comp] at h'
  simpa only [map_comp_pointMap β hβ] using h'

end EtaleChart

variable [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]
  {s s' : Set (X.obj (op (op (of k k))))} {z : X.obj (op (op (of k k)))} {a : k}

/-- The image in the Hodge cohomology of `X` of a class with support in `s`. -/
noncomputable def forgetSupport (s : Set (X.obj (op (op (of k k))))) (q : ℕ) :
    (supportedChains s).RaisedHodgeCohomology.{t} q →ₗ[k]
      ((opOp _ ⋙ X) ⋙ AddCommGrpCat.free).RaisedHodgeCohomology.{t} q :=
  raisedHodgeCohomologyPullback.{t} (cokernel.π _) q

/-- `forgetSupport` is the pull-back along the projection `ℤ[X] ⟶ ℤ[X] / ℤ[X ∖ s]`. -/
lemma forgetSupport_def (s : Set (X.obj (op (op (of k k))))) (q : ℕ) :
    forgetSupport.{t} s q = raisedHodgeCohomologyPullback.{t} (cokernel.π _) q :=
  (rfl)

/-- A class with support in `s'`, regarded as a class with support in a larger set `s`. -/
noncomputable def extendSupport (h : s' ⊆ s) (q : ℕ) :
    (supportedChains s').RaisedHodgeCohomology.{t} q →ₗ[k]
      (supportedChains s).RaisedHodgeCohomology.{t} q :=
  raisedHodgeCohomologyPullback.{t} (((offPoints s).whiskerLeft (opOp _)).relativeFreeMap
    ((offPoints s').whiskerLeft (opOp _)) (𝟙 _)
      ((Subfunctor.whiskerLeft_mono _ (offPoints_anti h)).trans (Subfunctor.preimage_id _).ge)) q

/-- `extendSupport` is the pull-back along the projection `ℤ[X] / ℤ[X ∖ s] ⟶ ℤ[X] / ℤ[X ∖ s']`. -/
lemma extendSupport_def (h : s' ⊆ s) (q : ℕ) :
    extendSupport.{t} h q = raisedHodgeCohomologyPullback.{t}
      (((offPoints s).whiskerLeft (opOp _)).relativeFreeMap ((offPoints s').whiskerLeft (opOp _))
        (𝟙 _)
        ((Subfunctor.whiskerLeft_mono _ (offPoints_anti h)).trans
          (Subfunctor.preimage_id _).ge)) q :=
  (rfl)

/-- Regarding a class as one with the same support does nothing. -/
@[simp]
lemma extendSupport_refl (s : Set (X.obj (op (op (of k k))))) (q : ℕ) :
    extendSupport.{t} (subset_refl s) q = LinearMap.id := by
  rw [extendSupport, Subfunctor.relativeFreeMap_id, raisedHodgeCohomologyPullback_id]

/-- Enlarging the support twice is enlarging it once. -/
@[simp]
lemma extendSupport_extendSupport {s'' : Set (X.obj (op (op (of k k))))} (h : s' ⊆ s)
    (h' : s'' ⊆ s') (q : ℕ) (ξ : (supportedChains s'').RaisedHodgeCohomology.{t} q) :
    extendSupport.{t} h q (extendSupport.{t} h' q ξ) = extendSupport.{t} (h'.trans h) q ξ := by
  rw [extendSupport, extendSupport, extendSupport, ← raisedHodgeCohomologyPullback_comp_apply,
    Subfunctor.relativeFreeMap_comp]
  simp only [Category.id_comp]

/-- The image of a class in the cohomology of `X` does not depend on the support it is given. -/
@[simp]
lemma forgetSupport_extendSupport (h : s' ⊆ s) (q : ℕ)
    (ξ : (supportedChains s').RaisedHodgeCohomology.{t} q) :
    forgetSupport.{t} s q (extendSupport.{t} h q ξ) = forgetSupport.{t} s' q ξ := by
  rw [forgetSupport, forgetSupport, extendSupport, ← raisedHodgeCohomologyPullback_comp_apply]
  simp

/-- A class with empty support has image zero. -/
@[simp]
lemma forgetSupport_empty (q : ℕ) :
    forgetSupport.{t} (∅ : Set (X.obj (op (op (of k k))))) q = 0 := by
  have h : cokernel.π (Functor.whiskerRight ((offPoints (∅ : Set (X.obj (op (op
      (of k k)))))).whiskerLeft (opOp _)).ι AddCommGrpCat.free) = 0 := by
    have hr : Subfunctor.range (𝟙 (opOp (_root_.CommAlgCat.{u} k) ⋙ X)) ≤
        (offPoints ∅).whiskerLeft (opOp _) := fun A x _ ↦
      (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).2 (by simp)
    rw [← Category.id_comp (cokernel.π _), ← Functor.whiskerRight_id', ← Subfunctor.lift_ι _ hr,
      Functor.whiskerRight_comp, Category.assoc, cokernel.condition, comp_zero]
  rw [forgetSupport, h, raisedHodgeCohomologyPullback_zero]

/-- A Hodge class `ξ` of `X` in degree `d` with support in a set `s` of rational points has
*multiplicity `a`* at `z ∈ s` if there are an étale chart of dimension `d` containing `z` and
functions `g₁, …, g_d` on it that cut out `z`, such that `ξ` restricts on the chart to `a` times
Grothendieck's symbol `[dg/g]`. -/
def HasMultiplicity (ξ : (supportedChains s).RaisedHodgeCohomology.{t} d)
    (z : X.obj (op (op (of k k)))) (a : k) : Prop :=
  ∃ (hz : z ∈ s) (c : EtaleChart X d) (g : Fin d → c.R)
    (hg : (opOp _ ⋙ X).CutsOutLocus (ComesFromPoints {z}) c.pt g),
    z ∈ c.locus.obj (op (op (of k k))) ∧
      c.restrict.{t} s d ξ = a • tupleSymbol.{t} g (c.preimage_offPoints_le hz hg)

/-- The definition of `HasMultiplicity`. -/
lemma hasMultiplicity_iff {ξ : (supportedChains s).RaisedHodgeCohomology.{t} d} :
    HasMultiplicity.{t} ξ z a ↔ ∃ (hz : z ∈ s) (c : EtaleChart X d) (g : Fin d → c.R)
      (hg : (opOp _ ⋙ X).CutsOutLocus (ComesFromPoints {z}) c.pt g),
      z ∈ c.locus.obj (op (op (of k k))) ∧
        c.restrict.{t} s d ξ = a • tupleSymbol.{t} g (c.preimage_offPoints_le hz hg) :=
  Iff.rfl

namespace HasMultiplicity

/-- A multiplicity at `z` can be read on a chart contained in any given open subfunctor that
contains `z`. -/
lemma exists_chart [IsLocalRing k] {ξ : (supportedChains s).RaisedHodgeCohomology.{t} d}
    (hξ : HasMultiplicity.{t} ξ z a) {V : Subfunctor X} (hV : IsOpenSubfunctor V)
    (hzV : z ∈ V.obj (op (op (of k k)))) :
    ∃ (hz : z ∈ s) (c : EtaleChart X d) (g : Fin d → c.R)
      (hg : (opOp _ ⋙ X).CutsOutLocus (ComesFromPoints {z}) c.pt g),
      z ∈ c.locus.obj (op (op (of k k))) ∧ c.locus ≤ V ∧
        c.restrict.{t} s d ξ = a • tupleSymbol.{t} g (c.preimage_offPoints_le hz hg) := by
  obtain ⟨hz, c, g, hg, hzc, h⟩ := hξ
  have : IsLocalRing (of k k) := ‹IsLocalRing k›
  obtain ⟨c', β, hβ, hzc', hc'⟩ : ∃ (c' : EtaleChart X d) (β : c.R ⟶ c'.R),
      X.map β.op.op c.pt = c'.pt ∧ z ∈ c'.locus.obj (op (op (of k k))) ∧ c'.locus ≤ V := by
    obtain ⟨r, hzr, hr⟩ := c.exists_away_locus_le hV hzc hzV
    exact ⟨c.away r _ (c.etale_aeval_away r), principalLocalizationMap c.R r,
      (c.away_pt r _ _).symm, hzr, hr⟩
  have hg' : (opOp _ ⋙ X).CutsOutLocus (ComesFromPoints {z}) c'.pt (β.hom ∘ g) := hβ ▸ hg.map β
  exact ⟨hz, c', _, hg', hzc', hc',
    EtaleChart.restrict_eq_smul_tupleSymbol_of_map.{t} β hβ hz hg hg' h⟩

/-- A class with support at `z` is determined by its multiplicity: if `ξ` has multiplicity `a` and
`η` has multiplicity `1`, then `ξ = a • η`. -/
theorem eq_smul [IsLocalRing k]
    (hX : (opOp (CommAlgCat.{u} k) ⋙ X).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat))
    {ξ η : (supportedChains {z}).RaisedHodgeCohomology.{t} d} (hξ : HasMultiplicity.{t} ξ z a)
    (hη : HasMultiplicity.{t} η z 1) : ξ = a • η := by
  obtain ⟨hz, c', g', hg', hzc', h'⟩ := hη
  obtain ⟨_, c, g, hg, hzc, hle, h⟩ := hξ.exists_chart c'.isOpenSubfunctor_locus hzc'
  obtain ⟨β, hβ⟩ := c'.mem_locus_obj_iff.1 (hle _ c.pt_mem_locus)
  have hg'' : (opOp _ ⋙ X).CutsOutLocus (ComesFromPoints {z}) c.pt (β.hom ∘ g') := hβ ▸ hg'.map β
  refine (c.bijective_restrict.{t} hX (Set.finite_singleton z)
    (by simpa using hzc) d).1 ?_
  rw [h, map_smul, EtaleChart.restrict_eq_smul_tupleSymbol_of_map.{t} β hβ hz hg' hg'' h', one_smul,
    tupleSymbol_eq_of_span_eq.{t} c.etale_aeval.formallyEtale (hg.span_range_eq hg'')]

/-- Let `ξ₁` have support in `s₁` and `ξ₂` have support in `s₂`, and let `z ∈ s₁` lie off `s₂`. The
multiplicity of `ξ₁ + ξ₂` at `z` is that of `ξ₁`. -/
lemma of_extendSupport_add [IsLocalRing k] {s₁ s₂ : Set (X.obj (op (op (of k k))))}
    (hs : s = s₁ ∪ s₂) (hs₂ : IsOpenSubfunctor (offPoints s₂)) (hz₁ : z ∈ s₁)
    (hz₂ : z ∈ (offPoints s₂).obj (op (op (of k k))))
    {ξ₁ : (supportedChains s₁).RaisedHodgeCohomology.{t} d}
    {ξ₂ : (supportedChains s₂).RaisedHodgeCohomology.{t} d}
    (h : HasMultiplicity.{t} (extendSupport.{t} (hs ▸ Set.subset_union_left) d ξ₁ +
      extendSupport.{t} (hs ▸ Set.subset_union_right) d ξ₂) z a) :
    HasMultiplicity.{t} ξ₁ z a := by
  subst hs
  obtain ⟨hz, c, g, hg, hzc, hle, h⟩ := h.exists_chart hs₂ hz₂
  refine ⟨hz₁, c, g, hg, hzc, ?_⟩
  have hr : Subfunctor.range c.pointMap ≤ (offPoints s₂).whiskerLeft (opOp _) := by
    rw [c.range_pointMap]
    exact Subfunctor.whiskerLeft_mono _ hle
  have heq : ((offPoints (s₁ ∪ s₂)).whiskerLeft (opOp _)).preimage c.pointMap =
      ((offPoints s₁).whiskerLeft (opOp _)).preimage c.pointMap := by
    rw [offPoints_union, Subfunctor.whiskerLeft_inf]
    ext A x
    exact and_iff_left (hr A ⟨x, rfl⟩)
  refine (raisedHodgeCohomologyPullback_relativeFreeMap_id_bijective.{t} heq d).1 ?_
  rw [map_smul, raisedHodgeCohomologyPullback_id_tupleSymbol, ← h, map_add, extendSupport,
    extendSupport, ← raisedHodgeCohomologyPullback_comp_apply,
    ← raisedHodgeCohomologyPullback_comp_apply, ← raisedHodgeCohomologyPullback_comp_apply,
    Subfunctor.relativeFreeMap_comp, Subfunctor.relativeFreeMap_comp,
    Subfunctor.relativeFreeMap_comp]
  simp only [Category.id_comp, Category.comp_id]
  rw [Subfunctor.relativeFreeMap_eq_zero_of_range_le _ _ _ _ hr, raisedHodgeCohomologyPullback_zero,
    LinearMap.zero_apply, add_zero]

end HasMultiplicity

/-- If functions `g` cut out the rational point `z` on a chart containing it, there is exactly one
Hodge class of `X` with support at `z` that restricts to Grothendieck's symbol `[dg/g]` on the
chart. -/
theorem EtaleChart.existsUnique_restrict_eq_tupleSymbol
    (hX : (opOp (CommAlgCat.{u} k) ⋙ X).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat))
    (c : EtaleChart X d) (hz : z ∈ c.locus.obj (op (op (of k k)))) {g : Fin d → c.R}
    (hg : (opOp _ ⋙ X).CutsOutLocus (ComesFromPoints {z}) c.pt g) :
    ∃! ξ : (supportedChains {z}).RaisedHodgeCohomology.{t} d,
      c.restrict.{t} {z} d ξ =
        tupleSymbol.{t} g (c.preimage_offPoints_le (Set.mem_singleton z) hg) :=
  (c.bijective_restrict.{t} hX (Set.finite_singleton z)
    (by simpa using hz) d).existsUnique _

/-- For every rational point `z` in the locus of an étale chart of dimension `d`, some Hodge class
with support at `z` has multiplicity `1` at `z`. -/
theorem EtaleChart.exists_hasMultiplicity_one
    (hX : (opOp (CommAlgCat.{u} k) ⋙ X).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat))
    (c : EtaleChart X d) (hz : z ∈ c.locus.obj (op (op (of k k)))) :
    ∃ ξ : (supportedChains {z}).RaisedHodgeCohomology.{t} d, HasMultiplicity.{t} ξ z 1 := by
  obtain ⟨c', -, hz', a, hg⟩ := c.exists_cutsOutLocus_comesFromPoints hz
  obtain ⟨ξ, hξ, -⟩ := c'.existsUnique_restrict_eq_tupleSymbol.{t} hX hz' hg
  exact ⟨ξ, rfl, c', _, hg, hz', hξ.trans (one_smul k _).symm⟩

open Classical in
/-- The *class* `cl(z) ∈ H^d_Hdg(X)` *of the rational point `z`*: the image of a class with support
at `z` and multiplicity `1` at `z`. For `X` separated over a local ring it does not depend on the
choice
(`TauCeti.FunctorOfPoints.HasMultiplicity.forgetSupport_eq_pointClass`), and there is one as soon as
`z` lies in an étale chart of dimension `d`
(`TauCeti.FunctorOfPoints.EtaleChart.exists_hasMultiplicity_one`); otherwise the value is `0`. -/
noncomputable def pointClass (d : ℕ) (z : X.obj (op (op (of k k)))) :
    ((opOp _ ⋙ X) ⋙ AddCommGrpCat.free).RaisedHodgeCohomology.{t} d :=
  if h : ∃ ξ : (supportedChains {z}).RaisedHodgeCohomology.{t} d, HasMultiplicity.{t} ξ z 1 then
    forgetSupport.{t} {z} d h.choose
  else 0

/-- A class with support at `z` and multiplicity `a` at `z` has image `a • cl(z)`. -/
theorem HasMultiplicity.forgetSupport_eq_smul_pointClass [IsLocalRing k]
    (hX : (opOp (CommAlgCat.{u} k) ⋙ X).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat))
    {ξ : (supportedChains {z}).RaisedHodgeCohomology.{t} d} (hξ : HasMultiplicity.{t} ξ z a) :
    forgetSupport.{t} {z} d ξ = a • pointClass.{t} d z := by
  have h : ∃ η : (supportedChains {z}).RaisedHodgeCohomology.{t} d, HasMultiplicity.{t} η z 1 := by
    obtain ⟨-, c, -, -, hz, -⟩ := hξ
    exact c.exists_hasMultiplicity_one.{t} hX hz
  rw [pointClass, dite_eq_left h, hξ.eq_smul hX h.choose_spec, map_smul]

/-- **The class of a point.** Every class with support at `z` and multiplicity `1` at `z` has image
`cl(z)`. -/
theorem HasMultiplicity.forgetSupport_eq_pointClass [IsLocalRing k]
    (hX : (opOp (CommAlgCat.{u} k) ⋙ X).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat))
    {ξ : (supportedChains {z}).RaisedHodgeCohomology.{t} d} (hξ : HasMultiplicity.{t} ξ z 1) :
    forgetSupport.{t} {z} d ξ = pointClass.{t} d z := by
  rw [hξ.forgetSupport_eq_smul_pointClass hX, one_smul]

end TauCeti.FunctorOfPoints

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {k : Type u} [Field k] {X : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}
  [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]

/-- Over a field, a Hodge class of a separated `X` with support in the union of two disjoint finite
sets of rational points is the sum of a class with support in each of them. -/
theorem exists_eq_extendSupport_add
    (hX : (opOp (CommAlgCat.{u} k) ⋙ X).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat))
    {s t : Set (X.obj (op (op (of k k))))} (hs : s.Finite) (ht : t.Finite) (hst : Disjoint s t)
    {q : ℕ} (ξ : (supportedChains (s ∪ t)).RaisedHodgeCohomology.{t} q) :
    ∃ ξ₁ ξ₂, ξ = extendSupport.{t} Set.subset_union_left q ξ₁ +
      extendSupport.{t} Set.subset_union_right q ξ₂ :=
  exists_eq_add_of_isZariskiLocallyTop.{t} (by rw [offPoints_union, Subfunctor.whiskerLeft_inf])
    (isZariskiLocallyTop_offPoints_sup_offPoints hX (Field.toIsField k) hs ht hst) ξ

/-- **Classes with finite support.** Over a field, a Hodge class of a separated `X` with support in
a finite set `s` of rational points and multiplicity `n z` at each `z ∈ s` has image
`∑ z ∈ s, n z • cl(z)`. -/
theorem forgetSupport_eq_sum_smul_pointClass
    (hX : (opOp (CommAlgCat.{u} k) ⋙ X).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat))
    (s : Finset (X.obj (op (op (of k k))))) (n : X.obj (op (op (of k k))) → k)
    (ξ : (supportedChains (s : Set (X.obj (op (op (of k k)))))).RaisedHodgeCohomology.{t} d)
    (hξ : ∀ z ∈ s, HasMultiplicity.{t} ξ z (n z)) :
    forgetSupport.{t} (s : Set (X.obj (op (op (of k k))))) d ξ =
      ∑ z ∈ s, n z • pointClass.{t} d z := by
  classical
  generalize ht : (s : Set (X.obj (op (op (of k k))))) = t at ξ
  induction s using Finset.induction_on generalizing t with
  | empty =>
    obtain rfl : t = ∅ := by simpa using ht.symm
    simp
  | @insert z s hz ih =>
    obtain rfl : t = ↑s ∪ {z} := by simpa [Set.union_comm] using ht.symm
    have hsz : Disjoint (s : Set (X.obj (op (op (of k k))))) {z} := by simpa using hz
    have hk := Field.toIsField k
    obtain ⟨ξ₁, ξ₂, rfl⟩ := exists_eq_extendSupport_add.{t} hX s.finite_toSet
      (Set.finite_singleton z) hsz ξ
    have h₁ : ∀ w ∈ s, HasMultiplicity.{t} ξ₁ w (n w) := fun w hw ↦
      (hξ w (Finset.mem_insert_of_mem hw)).of_extendSupport_add rfl
        (isOpenSubfunctor_offPoints hX (Set.finite_singleton z)) hw
        ((mem_offPoints_self_iff hX hk).2 fun h ↦ hz (Set.mem_singleton_iff.1 h ▸ hw))
    have h₂ : HasMultiplicity.{t} ξ₂ z (n z) := by
      have h := hξ z (Finset.mem_insert_self z s)
      rw [add_comm] at h
      exact h.of_extendSupport_add (Set.union_comm _ _)
        (isOpenSubfunctor_offPoints hX s.finite_toSet) rfl ((mem_offPoints_self_iff hX hk).2 hz)
    rw [map_add, forgetSupport_extendSupport, forgetSupport_extendSupport, ih _ rfl ξ₁ h₁,
      h₂.forgetSupport_eq_smul_pointClass hX, Finset.sum_insert hz, add_comm]

end TauCeti.FunctorOfPoints
