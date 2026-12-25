/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.Basic
public import TauCeti.Algebra.Category.CommAlgCat.CutsOutLocus
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Products of étale charts and charts near the diagonal

For étale charts `a` of `F` (on `R_a`, with coordinates `x`) and `b` of `G` (on `R_b`, with
coordinates `y`), both presheaves on the affine site of a commutative ring `k`, the product chart
`TauCeti.FunctorOfPoints.EtaleChart.prod a b` of `F ⊗ G` lives on `R_a ⊗[k] R_b`, with
coordinates `xᵢ ⊗ 1` followed by `1 ⊗ yⱼ`. Its locus is the set of pairs whose components lie in
the loci of `a` and `b`. Its coordinates are étale by `RingHom.Etale.aeval_sumElim_tmul`.

For a chart `c` of `F`, the two points of `F` with values in `R ⊗[k] R` given by the two
inclusions agree exactly where a fixed element `e` is a unit and the coordinates `xᵢ ⊗ 1` and
`1 ⊗ xᵢ` agree, as `R` is unramified over the polynomial ring of its coordinates
(`RingHom.FormallyUnramified.exists_comp_includeLeft_eq_iff`). Restricting
`c.prod c` to the locus where `e` is a unit gives a chart of `F ⊗ F` near the diagonal whose
coordinate differences cut out the diagonal.

## Main definitions

* `TauCeti.FunctorOfPoints.EtaleChart.prod`: the product of two étale charts.

## Main results

* `TauCeti.FunctorOfPoints.EtaleChart.locus_prod`,
  `TauCeti.FunctorOfPoints.EtaleChart.mem_locus_prod_obj_iff`: the locus of the product chart.
* `TauCeti.FunctorOfPoints.EtaleChart.exists_map_tensorInl_pt_eq_iff`: where the two points of a
  chart with values in `R ⊗[k] R` agree.
* `TauCeti.FunctorOfPoints.EtaleChart.exists_chart_near_diagonal`: a chart of `F ⊗ F` near the
  diagonal whose coordinate differences cut out the diagonal.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/General/Geometry/EtaleCharts.lean` (declarations `New.Variety.EtaleChart.prod`,
  `New.Variety.EtaleChart.mem_locus_prod_iff`, `New.Variety.EtaleChart.exists_eq_iff_coordinate_eq`)
  and file `src/Lib/Cohomology/Hodge/DiagonalClass.lean` (declarations
  `New.Variety.EtaleChart.exists_chart_near_diagonal`,
  `New.Variety.EtaleChart.cutsOutLocus_diagonal_away`,
  `New.Variety.EtaleChart.diag_mem_locus_away`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  statements and proofs are adapted from these declarations.
-/

public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {k : Type u} [CommRing k]

namespace EtaleChart

variable {F G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d n : ℕ}

variable (a : EtaleChart F d) (b : EtaleChart G n)

/-- The point of `F ⊗ G` with values in `R_a ⊗[k] R_b` given by the points of `a` and `b`. -/
def prodPt : (F ⊗ G).obj (op (op (CommAlgCat.of k (a.R ⊗[k] b.R)))) :=
  (F.map (tensorInl a b).op.op a.pt, G.map (tensorInr a b).op.op b.pt)

/-- The first component of the point of the product chart is the image of the point of `a`. -/
@[simp]
lemma prodPt_fst : (prodPt a b).1 = F.map (tensorInl a b).op.op a.pt :=
  (rfl)

/-- The second component of the point of the product chart is the image of the point of `b`. -/
@[simp]
lemma prodPt_snd : (prodPt a b).2 = G.map (tensorInr a b).op.op b.pt :=
  (rfl)

/-- The image of the point of the product chart along `χ` has the images along the restrictions of
`χ` as components. -/
lemma map_prodPt {A : CommAlgCat.{u} k} (χ : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ A) :
    (F ⊗ G).map χ.op.op (prodPt a b) =
      (F.map (tensorInl a b ≫ χ).op.op a.pt, G.map (tensorInr a b ≫ χ).op.op b.pt) := by
  simp only [op_comp, Functor.map_comp_apply]
  -- `F ⊗ G` acts on pairs componentwise
  rfl

/-- The coordinates of the product chart: those of `a` followed by those of `b`. -/
noncomputable def prodCoord : Fin (d + n) → a.R ⊗[k] b.R :=
  Fin.append (fun i ↦ a.coord i ⊗ₜ 1) fun j ↦ 1 ⊗ₜ b.coord j

/-- The first `d` coordinates of the product chart are those of `a`. -/
@[simp]
lemma prodCoord_castAdd (i : Fin d) : prodCoord a b (Fin.castAdd n i) = a.coord i ⊗ₜ 1 :=
  Fin.append_left _ _ i

/-- The last `n` coordinates of the product chart are those of `b`. -/
@[simp]
lemma prodCoord_natAdd (j : Fin n) : prodCoord a b (Fin.natAdd d j) = 1 ⊗ₜ b.coord j :=
  Fin.append_right _ _ j

/-- The coordinates of the product chart are étale. -/
lemma etale_aeval_prodCoord :
    (MvPolynomial.aeval (R := k) (prodCoord a b)).toRingHom.Etale := by
  -- reindex the coordinates `Sum.elim (xᵢ ⊗ 1) (1 ⊗ yⱼ)` along `Fin (d + n) ≃ Fin d ⊕ Fin n`
  have hc : prodCoord a b = Sum.elim (fun i ↦ a.coord i ⊗ₜ[k] (1 : b.R))
      (fun j ↦ (1 : a.R) ⊗ₜ[k] b.coord j) ∘ finSumFinEquiv.symm :=
    (Fin.sumElim_comp_finSumFinEquiv_symm _ _).symm
  rw [hc, ← MvPolynomial.aeval_comp_rename]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (MvPolynomial.renameEquiv k finSumFinEquiv.symm).bijective)
    (a.etale_aeval.aeval_sumElim_tmul b.etale_aeval)

/-- Two maps out of `R_a ⊗[k] R_b` that send the point of the product chart to the same point
are equal. -/
private lemma eq_of_map_prodPt_eq {A : CommAlgCat.{u} k} {χ χ' : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ A}
    (h : (F ⊗ G).map χ.op.op (prodPt a b) = (F ⊗ G).map χ'.op.op (prodPt a b)) : χ = χ' := by
  rw [map_prodPt, map_prodPt] at h
  exact Limits.BinaryCofan.IsColimit.hom_ext (CommAlgCat.binaryCofanIsColimit a.R b.R)
    (a.map_injective (congrArg Prod.fst h)) (b.map_injective (congrArg Prod.snd h))

/-- A point of `F ⊗ G` comes from the point of the product chart exactly when its components lie
in the loci of `a` and `b`. -/
private lemma exists_map_prodPt_iff {A : CommAlgCat.{u} k} {p : (F ⊗ G).obj (op (op A))} :
    (∃ χ : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ A, (F ⊗ G).map χ.op.op (prodPt a b) = p) ↔
      p.1 ∈ a.locus.obj (op (op A)) ∧ p.2 ∈ b.locus.obj (op (op A)) := by
  constructor
  · rintro ⟨χ, rfl⟩
    rw [map_prodPt]
    exact ⟨a.mem_locus_obj_iff.2 ⟨_, rfl⟩, b.mem_locus_obj_iff.2 ⟨_, rfl⟩⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨φ, hφ⟩ := a.mem_locus_obj_iff.1 hx
    obtain ⟨ψ, hψ⟩ := b.mem_locus_obj_iff.1 hy
    obtain ⟨χ, h₁, h₂⟩ : { χ : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ A //
        tensorInl a b ≫ χ = φ ∧ tensorInr a b ≫ χ = ψ } :=
      Limits.BinaryCofan.IsColimit.desc' (CommAlgCat.binaryCofanIsColimit a.R b.R) φ ψ
    -- the pair of the two components of `p` is `p`
    exact ⟨χ, by rw [map_prodPt, h₁, h₂, hφ, hψ]; rfl⟩

/-- The range of the map `h_(R_a ⊗ R_b) ⟶ F ⊗ G` given by the point of the product chart is the
intersection of the preimages of the loci of `a` and `b` under the projections. -/
private lemma range_prodPt : Subfunctor.range (yonedaEquiv.symm (prodPt a b)) =
    a.locus.preimage (fst F G) ⊓ b.locus.preimage (snd F G) := by
  ext ⟨⟨A⟩⟩ p
  simp only [Subfunctor.range_obj, Set.mem_range, Subfunctor.min_obj,
    Set.mem_inter_iff, Subfunctor.preimage_obj, Set.mem_preimage]
  exact ⟨fun ⟨χ, hχ⟩ ↦ (exists_map_prodPt_iff a b).1 ⟨χ.unop, hχ⟩,
    fun h ↦ have ⟨χ, hχ⟩ := (exists_map_prodPt_iff a b).2 h; ⟨χ.op, hχ⟩⟩

/-- The map `h_(R_a ⊗ R_b) ⟶ F ⊗ G` given by the point of the product chart is an open immersion. -/
theorem isOpenImmersion_prodPt : IsOpenImmersion (yonedaEquiv.symm (prodPt a b)) :=
  ⟨fun _ f f' h ↦ Quiver.Hom.unop_inj (eq_of_map_prodPt_eq a b (χ := f.unop) (χ' := f'.unop) h),
    range_prodPt a b ▸ (a.isOpenSubfunctor_locus.preimage (fst F G)).inf
      (b.isOpenSubfunctor_locus.preimage (snd F G))⟩

/-- The product of étale charts `a` of `F` and `b` of `G`: the chart of `F ⊗ G` on `R_a ⊗[k] R_b`
with coordinates `xᵢ ⊗ 1` and `1 ⊗ yⱼ` and point the pair of the images of the points of `a` and
`b`. -/
@[expose] noncomputable def prod : EtaleChart (F ⊗ G) (d + n) where
  R := CommAlgCat.of k (a.R ⊗[k] b.R)
  coord := prodCoord a b
  etale_aeval := etale_aeval_prodCoord a b
  pt := prodPt a b
  isOpenImmersion := isOpenImmersion_prodPt a b

/-- The algebra of the product chart is `R_a ⊗[k] R_b`. -/
@[simp]
lemma prod_R : (a.prod b).R = CommAlgCat.of k (a.R ⊗[k] b.R) :=
  rfl

/-- The coordinates of the product chart are those of `a` followed by those of `b`. -/
@[simp]
lemma prod_coord : (a.prod b).coord = prodCoord a b :=
  rfl

/-- The point of the product chart is the pair of the images of the points of `a` and `b`. -/
@[simp]
lemma prod_pt : (a.prod b).pt = prodPt a b :=
  rfl

/-- The locus of the product chart is the intersection of the preimages of the loci of `a` and `b`
under the projections. -/
@[simp]
lemma locus_prod : (a.prod b).locus = a.locus.preimage (fst F G) ⊓ b.locus.preimage (snd F G) :=
  (locus_eq_range _).trans (range_prodPt a b)

/-- A point of `F ⊗ G` lies in the locus of the product chart exactly when its components lie in
the loci of `a` and `b`. -/
lemma mem_locus_prod_obj_iff {A : CommAlgCat.{u} k} {p : (F ⊗ G).obj (op (op A))} :
    p ∈ (a.prod b).locus.obj (op (op A)) ↔
      p.1 ∈ a.locus.obj (op (op A)) ∧ p.2 ∈ b.locus.obj (op (op A)) :=
  (mem_locus_obj_iff _).trans (exists_map_prodPt_iff a b)

/-- The two points of `F` given by the point of an étale chart `c` and the two inclusions
`R ⟶ R ⊗[k] R` agree after a map `χ` out of `R ⊗[k] R` exactly when `χ e` is a unit and `χ` kills
`xᵢ ⊗ 1 - 1 ⊗ xᵢ` for every coordinate `xᵢ`, for a fixed `e ∈ R ⊗[k] R`. -/
theorem exists_map_tensorInl_pt_eq_iff (c : EtaleChart F d) :
    ∃ e : c.R ⊗[k] c.R, ∀ {C : CommAlgCat.{u} k} (χ : CommAlgCat.of k (c.R ⊗[k] c.R) ⟶ C),
      F.map (tensorInl c c ≫ χ).op.op c.pt = F.map (tensorInr c c ≫ χ).op.op c.pt ↔
        IsUnit (χ e) ∧ ∀ i, χ (c.coord i ⊗ₜ 1 - 1 ⊗ₜ c.coord i) = 0 := by
  obtain ⟨e, he⟩ := c.etale_aeval.formallyUnramified.exists_comp_includeLeft_eq_iff
    (RingHom.FiniteType.of_finitePresentation c.etale_aeval.finitePresentation).essFiniteType
  refine ⟨e, fun {C} χ ↦ c.map_injective.eq_iff.trans (Iff.trans ?_ (he χ.hom))⟩
  simp only [CommAlgCat.hom_ext_iff, CommAlgCat.hom_comp, CommAlgCat.binaryCofan_inl,
    CommAlgCat.binaryCofan_inr, CommAlgCat.hom_ofHom]

/-- An étale chart `c` of `F` gives an étale chart `V` of `F ⊗ F` near the diagonal: the point of
`V` is a pair of points `(φ, ψ)` of `c`, the coordinates of `V` are those of `φ` followed by those
of `ψ`, their differences cut out the diagonal, and the locus of `V` contains `(x, x)` for every
point `x` of the locus of `c`. -/
theorem exists_chart_near_diagonal (c : EtaleChart F d) :
    ∃ (V : EtaleChart (F ⊗ F) (d + d)) (φ ψ : c.R ⟶ V.R),
      V.pt = ((F.map φ.op.op c.pt, F.map ψ.op.op c.pt) : (F ⊗ F).obj (op (op V.R))) ∧
      (∀ i, V.coord (Fin.castAdd d i) = φ (c.coord i)) ∧
      (∀ i, V.coord (Fin.natAdd d i) = ψ (c.coord i)) ∧
      (opOp _ ⋙ (F ⊗ F)).CutsOutLocus (fun _ p ↦ p.1 = p.2) V.pt
        (fun i ↦ V.coord (Fin.castAdd d i) - V.coord (Fin.natAdd d i)) ∧
      ∀ (K : CommAlgCat.{u} k), ∀ x ∈ c.locus.obj (op (op K)),
        ((x, x) : (F ⊗ F).obj (op (op K))) ∈ V.locus.obj (op (op K)) := by
  -- `V` is the restriction of `c.prod c` to the locus where `e` is a unit.
  obtain ⟨e, he⟩ := c.exists_map_tensorInl_pt_eq_iff
  let e' : (c.prod c).R := e
  let V := (c.prod c).away e' _ ((c.prod c).etale_aeval_away e')
  let l : (c.prod c).R ⟶ V.R := principalLocalizationMap (c.prod c).R e'
  have hl (r : (c.prod c).R) : l r = algebraMap (c.prod c).R (Localization.Away e') r :=
    principalLocalizationMap_apply _ e' r
  -- The images of the coordinates `xᵢ ⊗ 1` and `1 ⊗ xᵢ`.
  have hfst (i : Fin d) : V.coord (Fin.castAdd d i) = (tensorInl c c ≫ l) (c.coord i) := by
    rw [away_coord, prod_coord, prodCoord_castAdd]
    -- `tensorInl c c` is `includeLeft` (`CommAlgCat.binaryCofan_inl`)
    exact ((CommAlgCat.comp_apply (tensorInl c c) l (c.coord i)).trans (hl _)).symm
  have hsnd (i : Fin d) : V.coord (Fin.natAdd d i) = (tensorInr c c ≫ l) (c.coord i) := by
    rw [away_coord, prod_coord, prodCoord_natAdd]
    -- `tensorInr c c` is `includeRight` (`CommAlgCat.binaryCofan_inr`)
    exact ((CommAlgCat.comp_apply (tensorInr c c) l (c.coord i)).trans (hl _)).symm
  -- The point of `V` along `α` is the pair of the points of `c` along the two restrictions.
  have hpt {C : CommAlgCat.{u} k} (α : V.R ⟶ C) : (F ⊗ F).map α.op.op V.pt =
      (F.map (tensorInl c c ≫ l ≫ α).op.op c.pt, F.map (tensorInr c c ≫ l ≫ α).op.op c.pt) := by
    have h : V.pt = (F ⊗ F).map l.op.op (c.prod c).pt := away_pt _ _ _ _
    rw [h, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    exact map_prodPt c c (l ≫ α)
  have hdiff (i : Fin d) : V.coord (Fin.castAdd d i) - V.coord (Fin.natAdd d i) =
      l (c.coord i ⊗ₜ 1 - 1 ⊗ₜ c.coord i) := by
    rw [hfst, hsnd]
    exact (map_sub l.hom (c.coord i ⊗ₜ 1) (1 ⊗ₜ c.coord i)).symm
  refine ⟨V, tensorInl c c ≫ l, tensorInr c c ≫ l, ?_, hfst, hsnd, ?_, fun K x hx ↦ ?_⟩
  · exact (congrArg _ (prod_pt c c)).trans (map_prodPt c c l)
  · refine Functor.cutsOutLocus_iff.2 fun C α ↦ ?_
    simp only [Functor.comp_map, opOp_map]
    rw [hpt]
    refine Iff.trans ?_
      ((he (l ≫ α)).trans (and_iff_right (isUnit_principalLocalizationMap_comp_apply e' α))).symm
    refine forall_congr' fun i ↦ ?_
    rw [hdiff]
    exact (iff_of_eq (congrArg (· = 0) (CommAlgCat.comp_apply l α _))).symm
  · -- `(x, x)` comes from a map `χ` out of `R ⊗[k] R` equalizing the two inclusions, so `χ e` is a
    -- unit.
    obtain ⟨χ, hχ⟩ := (exists_map_prodPt_iff c c (p := (x, x))).2 ⟨hx, hx⟩
    rw [map_prodPt] at hχ
    have hu := ((he χ).1 ((congrArg Prod.fst hχ).trans (congrArg Prod.snd hχ).symm)).1
    exact ((c.prod c).mem_locus_away_obj_iff e' _ _).2 ⟨χ, hu, (map_prodPt c c χ).trans hχ⟩

end EtaleChart

end TauCeti.FunctorOfPoints
