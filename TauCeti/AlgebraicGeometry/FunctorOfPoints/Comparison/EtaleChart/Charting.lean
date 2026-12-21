/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.EtaleChart.Intersection
import TauCeti.CategoryTheory.Subfunctor.MayerVietoris

/-!
# A presheaf with an atlas has a charting subfunctor

Let `F` be a presheaf on the affine site of a ring `k` with an atlas of dimension `d`
(`TauCeti.FunctorOfPoints.HasAtlas`). Shifting some coordinates of each chart of the atlas by `1`
and inverting the product of the shifted coordinates gives finitely many charts étale over a
torus; at a point with values in a field, shifting exactly the coordinates that vanish there makes
all of them units, so the loci of these charts contain every point with values in a field. Their
union is a charting subfunctor of `F` (`TauCeti.FunctorOfPoints.IsChartingSubfunctor`): it is
Zariski-locally everything as a union of open subfunctors containing all field points, and its
free abelian functor lies in the relevant closed classes by the Mayer–Vietoris sequence, since the
loci of charts étale over a torus are closed under intersection
(`TauCeti.FunctorOfPoints.EtaleChart.exists_locus_eq_inf`).

## Main results

* `TauCeti.FunctorOfPoints.EtaleChart.exists_mem_locus_addConst_awayProd`: a point of a chart
  with values in a field lies in the locus of the chart obtained by shifting some coordinates by
  `1` and inverting the product of the shifted coordinates.
* `TauCeti.FunctorOfPoints.HasAtlas.exists_isChartingSubfunctor`: a presheaf with an atlas has a
  charting subfunctor. No hypothesis on `k` is needed.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `grh/src/Lib/General/Geometry/EtaleCharts.lean` (declarations
  `New.Variety.IsClosedClass.freeAb_iSup_locus`, `New.Variety.HasAtlas.exists_isCharting`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. There `k` is Noetherian, which is used only for
  the intersection of two charts; here that step needs no hypothesis on `k`.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [CommRing k] {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}

/-- Restricting an intersection of subfunctors is the intersection of the restrictions. -/
private lemma whiskerLeft_inf {C C' : Type*} [Category* C] [Category* C'] {G : C ⥤ Type*}
    (φ : C' ⥤ C) (U V : Subfunctor G) :
    (U ⊓ V).whiskerLeft φ = U.whiskerLeft φ ⊓ V.whiskerLeft φ := by
  ext A : 2
  simp only [Subfunctor.whiskerLeft_obj, Subfunctor.min_obj]

namespace EtaleChart

/-- **Field points of a chart.** A point `x` of the locus of a chart `c` with values in a field
lies in the locus of the chart obtained by shifting by `1` the coordinates in some set `s` and
inverting the product of the shifted coordinates: take for `s` the coordinates that vanish at
`x`. -/
lemma exists_mem_locus_addConst_awayProd (c : EtaleChart F d) {K : CommAlgCat.{u} k}
    (hK : IsField K) {x : F.obj (op (op K))} (hx : x ∈ c.locus.obj (op (op K))) :
    ∃ s : Set (Fin d), x ∈ (c.addConst (s.indicator 1)).awayProd.locus.obj (op (op K)) := by
  obtain ⟨φ, rfl⟩ := c.mem_locus_obj_iff.1 hx
  have h (j : Fin d) : IsUnit (φ (c.coord j +
      algebraMap k c.R ({j | φ (c.coord j) = 0}.indicator 1 j))) := by
    rw [map_add, AlgHom.commutes]
    by_cases hj : φ (c.coord j) = 0
    · rw [Set.indicator_of_mem (show j ∈ {j | φ (c.coord j) = 0} from hj), hj]
      simp
    · rw [Set.indicator_of_notMem (show j ∉ {j | φ (c.coord j) = 0} from hj), map_zero,
        add_zero]
      obtain ⟨b, hb⟩ := hK.mul_inv_cancel hj
      exact IsUnit.of_mul_eq_one b hb
  -- `c.addConst s` has the algebra of `c` and the shifted coordinates (`addConst_R`,
  -- `addConst_coord`), so `φ` and `h` serve for it as they are.
  exact ⟨_, (c.addConst _).mem_locus_awayProd_obj_iff.2 ⟨φ, h, rfl⟩⟩

/-- For a separated presheaf `F`, the free abelian functor on the union of the loci of finitely
many charts whose coordinates are units lies in every closed class containing `ℤ[H]` for every
`H` corepresented by the algebra of a chart whose coordinates are units: the loci of such charts
are closed under intersection (`TauCeti.FunctorOfPoints.EtaleChart.exists_locus_eq_inf`). -/
lemma prop_free_iSup_locus
    (hF : (opOp (CommAlgCat.{u} k) ⋙ F).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat))
    {P : ObjectProperty (CommAlgCat.{u} k ⥤ AddCommGrpCat.{u})} [P.IsClosedClass]
    (hP : ∀ (n : ℕ) (c : EtaleChart F n), (∀ i, IsUnit (c.coord i)) →
      ∀ (H : CommAlgCat.{u} k ⥤ Type u), H.CorepresentableBy c.R →
        P (H ⋙ AddCommGrpCat.free))
    {ι : Type*} [Finite ι] (u : ι → EtaleChart F d) (hu : ∀ p i, IsUnit ((u p).coord i)) :
    P (((⨆ p, (u p).locus).whiskerLeft (opOp _)).toFunctor ⋙ AddCommGrpCat.free) := by
  rw [Subfunctor.whiskerLeft_iSup]
  refine ObjectProperty.IsClosedClass.prop_free_iSup (S := {W | ∃ c : EtaleChart F d,
    (∀ i, IsUnit (c.coord i)) ∧ c.locus.whiskerLeft (opOp _) = W}) ?_ ?_
    fun p ↦ ⟨u p, hu p, rfl⟩
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨R', g, hg, h⟩ := exists_locus_eq_inf hF a b
    refine ⟨b.restrict g hg, fun i ↦ ?_, by rw [h, whiskerLeft_inf]⟩
    rw [restrict_coord]
    exact (hb i).map g.hom
  · rintro _ ⟨c, hc, rfl⟩
    exact hP d c hc _ c.locusCorepresentableBy

end EtaleChart

/-- **A presheaf with an atlas has a charting subfunctor.** If `F` has an atlas of dimension `d`,
shift by `1` the coordinates in a set `s` of each chart `c` of the atlas and invert the product of
the shifted coordinates. The union of the loci of these finitely many charts étale over a torus is
a charting subfunctor of `F`. No hypothesis on `k` is needed. -/
theorem HasAtlas.exists_isChartingSubfunctor (h : HasAtlas F d) :
    ∃ V : Subfunctor F, IsChartingSubfunctor V := by
  obtain ⟨S, hS, hcov⟩ := h.exists_finite_charts
  have := hS.to_subtype
  let u (p : S × Set (Fin d)) : EtaleChart F d := (p.1.val.addConst (p.2.indicator 1)).awayProd
  refine ⟨⨆ p, (u p).locus, ⟨isZariskiLocallyTop_iSup_of_isField
    (fun p ↦ (u p).isOpenSubfunctor_locus) fun K hK x ↦ ?_, fun P _ hP ↦
      EtaleChart.prop_free_iSup_locus h.isSeparated hP u fun p ↦
        (p.1.val.addConst _).isUnit_awayProd_coord⟩⟩
  obtain ⟨c, hc, hx⟩ := hcov K hK x
  obtain ⟨s, hs⟩ := c.exists_mem_locus_addConst_awayProd hK hx
  exact ⟨(⟨c, hc⟩, s), hs⟩

end TauCeti.FunctorOfPoints
