/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Corner.Orientation
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Orientation.Interior
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.Boundary.TangentSpace
import TauCeti.LinearAlgebra.Basis.Fin

/-!
# The boundary orientation of the rounded product

Let `M` and `N` be manifolds modelled on `H^(p+1)` and `H^(q+1)`, with smooth collars and
orientations `o₁` and `o₂`. The boundary of the rounded product `M × N` is `∂M × N ∪ M × ∂N`
(`TauCeti.boundary_roundedChartedSpace`). Off the corner `∂M × ∂N`, the orientation it induces from
`TauCeti.roundedOrientation` (outward-first) is a product orientation:
* on the face `∂M × N°`, the product of the induced boundary orientation of `o₁` and the orientation
  of the interior of `N`;
* on the face `M° × ∂N`, `(-1) ^ (p + 1)` times the product of the orientation of the interior of
  `M` and the induced boundary orientation of `o₂`.

These are the usual signs of the boundary of a product, `∂(M × N) = ∂M × N ∪ (-1) ^ dim M M × ∂N`.

## Main definitions

* `TauCeti.roundedBoundaryInl`, `TauCeti.roundedBoundaryInr`: the faces `∂M × N°` and `M° × ∂N`,
  as maps into the boundary of the rounded product.

## Main results

* `TauCeti.isOrientationPreservingAt_roundedBoundaryInl`: on `∂M × N°` the boundary orientation is
  the product orientation.
* `TauCeti.isOrientationPreservingAt_roundedBoundaryInr_ite`: on `M° × ∂N` it is the product
  orientation for `p` odd and its opposite for `p` even
  (`TauCeti.isOrientationPreservingAt_roundedBoundaryInr`,
  `TauCeti.isOrientationReversingAt_roundedBoundaryInr`).

## References

* P. E. Conner and E. E. Floyd, *Differentiable Periodic Maps*, Chapter I, §3.
-/

public noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

open Manifold.Orientation

attribute [local instance] isManifold_boundary

variable {p q : ℕ} {k : WithTop ℕ∞} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (p + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (q + 1)) N]
  [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N]
  [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N]
  (c : SmoothCollar p k M) (d : SmoothCollar q k N) (hk : 1 ≤ k)
  (o₁ : Manifold.Orientation (𝓡∂ (p + 1)) M (Fin (p + 1)))
  (o₂ : Manifold.Orientation (𝓡∂ (q + 1)) N (Fin (q + 1)))

/-! ### An outward-first basis -/

section OutwardBasis

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]

/-- At a boundary point `x`, the outward vector `-e₀` of the preferred chart followed by the image
of a basis `b` of the tangent space of the boundary: a basis of the tangent space at `x`. -/
private def outwardBasis (x : (𝓡∂ (n + 1)).boundary X)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)) :
    Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) (x : X)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := Fin.cons (-(EuclideanSpace.single 0 1 : TangentSpace (𝓡∂ (n + 1)) (x : X)))
      fun i ↦ mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary X → X) x (b i))
    (by
      refine LinearIndependent.finCons (b.linearIndependent.map'
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary X → X) x).toLinearMap
        (LinearMap.ker_eq_bot.2 (injective_mfderiv_subtypeVal_boundary x))) fun h ↦ ?_
      refine (isOutwardPointing_neg_single_zero x.property).notMem_boundaryTangentSpace
        (Submodule.span_le.2 ?_ h)
      rintro _ ⟨i, rfl⟩
      exact mfderiv_subtypeVal_mem_boundaryTangentSpace x (b i))
    (by simp)

private theorem coe_outwardBasis (x : (𝓡∂ (n + 1)).boundary X)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)) :
    ⇑(outwardBasis x b) =
      Fin.cons (-(EuclideanSpace.single 0 1 : TangentSpace (𝓡∂ (n + 1)) (x : X)))
      fun i ↦ mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary X → X) x (b i) :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- A basis `b` of the tangent space of the boundary is oriented for the induced boundary
orientation exactly when the outward-first basis built from it is oriented. -/
private theorem outwardBasis_orientation_iff [IsManifold (𝓡∂ (n + 1)) 1 X]
    (o : Manifold.Orientation (𝓡∂ (n + 1)) X (Fin (n + 1))) (x : (𝓡∂ (n + 1)).boundary X)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)) :
    b.orientation = (boundaryOrientation o).orientationAt x ↔
      (outwardBasis x b).orientation = o.orientationAt (x : X) :=
  boundaryOrientation_spec o x (isOutwardPointing_neg_single_zero x.property) b _
    (coe_outwardBasis x b)

end OutwardBasis

/-- A basis reindexed by `e` is oriented for the orientation reindexed by `e` exactly when the
basis is oriented. -/
private theorem orientation_reindex_eq_orientationAt_reindex_iff {E H X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (o : Manifold.Orientation I X ι) (e : ι ≃ ι') {x : X}
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    (b.reindex e).orientation = (o.reindex e).orientationAt x ↔
      b.orientation = o.orientationAt x := by
  rw [orientationAt_reindex, Module.Basis.orientation_reindex]
  exact (Orientation.reindex ℝ (TangentSpace I x) e).injective.eq_iff

/-! ### Reindexing product families -/

section Reindex

variable {V₁ V₂ W₁ W₂ : Type*} [Zero V₁] [Zero V₂] [Zero W₁] [Zero W₂]

/-- The product family `(u₁, 0), (0, u₂)`, indexed like the rounded product: when `u₁` is an
outward vector followed by the image of `a₁` under `f₁` and `u₂` is the image of `a₂` under `f₂`, it
is `(u₁ 0, 0)` followed by the image of the product family of `a₁` and `a₂` under `f₁ × f₂`. -/
private theorem append_comp_finCongr_inl (u₁ : Fin (p + 1) → V₁) (u₂ : Fin (q + 1) → V₂)
    (a₁ : Fin p → W₁) (a₂ : Fin (q + 1) → W₂) (f₁ : W₁ → V₁) (f₂ : W₂ → V₂)
    (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0)
    (h₁ : ∀ l, u₁ l.succ = f₁ (a₁ l)) (h₂ : ∀ l, u₂ l = f₂ (a₂ l)) :
    (fun i ↦ Fin.append (fun l ↦ (u₁ l, (0 : V₂))) (fun l ↦ ((0 : V₁), u₂ l))
      ((finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1))).symm
        ((finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1)).symm i))) =
      Fin.cons (u₁ 0, 0) fun j ↦ Prod.map f₁ f₂
        (Fin.append (fun l ↦ (a₁ l, (0 : W₂))) (fun l ↦ ((0 : W₁), a₂ l)) j) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hi : (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1))).symm
        ((finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1)).symm 0) =
        Fin.castAdd (q + 1) (0 : Fin (p + 1)) := Fin.ext rfl
    rw [hi, Fin.append_left, Fin.cons_zero]
  · rw [Fin.cons_succ]
    obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ : (∃ l : Fin p, j = Fin.castAdd (q + 1) l) ∨
        ∃ l : Fin (q + 1), j = Fin.natAdd p l :=
      Fin.addCases (m := p) (n := q + 1) (fun l ↦ Or.inl ⟨l, rfl⟩) (fun l ↦ Or.inr ⟨l, rfl⟩) j
    · have hl : (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1))).symm
          ((finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1)).symm
            (Fin.castAdd (q + 1) l).succ) = Fin.castAdd (q + 1) l.succ := Fin.ext (by simp)
      rw [hl, Fin.append_left, Fin.append_left, Prod.map, h₁, hf₂]
    · have hl : (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1))).symm
          ((finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1)).symm
            (Fin.natAdd p l).succ) = Fin.natAdd (p + 1) l := Fin.ext (by simp; omega)
      rw [hl, Fin.append_right, Fin.append_right, Prod.map, h₂, hf₁]

/-- The product family `(u₁, 0), (0, u₂)`, indexed like the rounded product and with the outward
vector `(0, u₂ 0)` cycled to the front: when `u₁` is the image of `a₁` under `f₁` and `u₂` is an
outward vector followed by the image of `a₂` under `f₂`, it is `(0, u₂ 0)` followed by the image of
the product family of `a₁` and `a₂` under `f₁ × f₂`. -/
private theorem append_comp_cycleRange_inr (u₁ : Fin (p + 1) → V₁) (u₂ : Fin (q + 1) → V₂)
    (a₁ : Fin (p + 1) → W₁) (a₂ : Fin q → W₂) (f₁ : W₁ → V₁) (f₂ : W₂ → V₂)
    (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0)
    (h₁ : ∀ l, u₁ l = f₁ (a₁ l)) (h₂ : ∀ l, u₂ l.succ = f₂ (a₂ l)) :
    (fun i ↦ Fin.append (fun l ↦ (u₁ l, (0 : V₂))) (fun l ↦ ((0 : V₁), u₂ l))
      ((finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1))).symm
        ((finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1)).symm
          ((⟨p + 1, by omega⟩ : Fin (p + q + 1 + 1)).cycleRange.symm i)))) =
      Fin.cons (0, u₂ 0) fun j ↦ Prod.map f₁ f₂
        (Fin.append (fun l ↦ (a₁ l, (0 : W₂))) (fun l ↦ ((0 : W₁), a₂ l))
          ((finCongr (by omega : p + 1 + q = p + q + 1)).symm j)) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hi : (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1))).symm
        ((finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1)).symm
          ((⟨p + 1, by omega⟩ : Fin (p + q + 1 + 1)).cycleRange.symm 0)) =
        Fin.natAdd (p + 1) (0 : Fin (q + 1)) := Fin.ext (by simp [Fin.cycleRange_symm_zero])
    rw [hi, Fin.append_right, Fin.cons_zero]
  · rw [Fin.cons_succ, Fin.cycleRange_symm_succ]
    obtain ⟨l, hl⟩ | ⟨l, hl⟩ : (∃ l : Fin (p + 1),
        (finCongr (by omega : p + 1 + q = p + q + 1)).symm j = Fin.castAdd q l) ∨
        ∃ l : Fin q, (finCongr (by omega : p + 1 + q = p + q + 1)).symm j =
        Fin.natAdd (p + 1) l :=
      Fin.addCases (motive := fun k : Fin (p + 1 + q) ↦
        (∃ l, k = Fin.castAdd q l) ∨ ∃ l, k = Fin.natAdd (p + 1) l)
        (fun l ↦ Or.inl ⟨l, rfl⟩) (fun l ↦ Or.inr ⟨l, rfl⟩) _
    · have hjv : (j : ℕ) = l := by simpa using congrArg Fin.val hl
      have hi : (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1))).symm
          ((finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1)).symm
            ((⟨p + 1, by omega⟩ : Fin (p + q + 1 + 1)).succAbove j)) = Fin.castAdd (q + 1) l := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
        exact Fin.ext (by simp [hjv])
      rw [hi, Fin.append_left, hl, Fin.append_left, Prod.map, h₁, hf₂]
    · have hjv : (j : ℕ) = p + 1 + l := by simpa using congrArg Fin.val hl
      have hi : (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1))).symm
          ((finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1)).symm
            ((⟨p + 1, by omega⟩ : Fin (p + q + 1 + 1)).succAbove j)) =
          Fin.natAdd (p + 1) l.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
        exact Fin.ext (by simp [hjv]; omega)
      rw [hi, Fin.append_right, hl, Fin.append_right, Prod.map, h₂, hf₁]

end Reindex

variable {R : Type*} [Semiring R] {V₁ V₂ W₁ W₂ : Type*} [AddCommMonoid V₁] [AddCommMonoid V₂]
  [AddCommMonoid W₁] [AddCommMonoid W₂] [Module R V₁] [Module R V₂] [Module R W₁] [Module R W₂]

/-- The product basis of `BM` and `BN`, indexed like the rounded product: when `BM` is an outward
vector followed by the image of `bL` under `f₁` and `BN` is the image of `bR` under `f₂`, it is
`(BM 0, 0)` followed by the image of the product basis of `bL` and `bR` under `f₁ × f₂`. -/
private theorem coe_reindex_prod_inl (BM : Module.Basis (Fin (p + 1)) R V₁)
    (BN : Module.Basis (Fin (q + 1)) R V₂) (bL : Module.Basis (Fin p) R W₁)
    (bR : Module.Basis (Fin (q + 1)) R W₂) (f₁ : W₁ →ₗ[R] V₁) (f₂ : W₂ →ₗ[R] V₂)
    (h₁ : ∀ l, BM l.succ = f₁ (bL l)) (h₂ : ∀ l, BN l = f₂ (bR l)) :
    ⇑((((BM.prod BN).reindex finSumFinEquiv).reindex
      (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1)))).reindex
      (finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1))) =
      Fin.cons (BM 0, 0) fun j ↦ Prod.map f₁ f₂ ((bL.prod bR).reindex finSumFinEquiv j) := by
  rw [Module.Basis.coe_prod_reindex_finSumFinEquiv]
  refine (funext fun i ↦ ?_).trans (append_comp_finCongr_inl BM BN bL bR f₁ f₂ (map_zero _)
    (map_zero _) h₁ h₂)
  erw [Module.Basis.reindex_apply, Module.Basis.reindex_apply,
    Module.Basis.coe_prod_reindex_finSumFinEquiv]

/-- The product basis of `BM` and `BN`, indexed like the rounded product and with `(0, BN 0)`
cycled to the front: when `BM` is the image of `bL` under `f₁` and `BN` is an outward vector
followed by the image of `bR` under `f₂`, it is `(0, BN 0)` followed by the image of the product
basis of `bL` and `bR` under `f₁ × f₂`. -/
private theorem coe_reindex_prod_inr (BM : Module.Basis (Fin (p + 1)) R V₁)
    (BN : Module.Basis (Fin (q + 1)) R V₂) (bL : Module.Basis (Fin (p + 1)) R W₁)
    (bR : Module.Basis (Fin q) R W₂) (f₁ : W₁ →ₗ[R] V₁) (f₂ : W₂ →ₗ[R] V₂)
    (h₁ : ∀ l, BM l = f₁ (bL l)) (h₂ : ∀ l, BN l.succ = f₂ (bR l)) :
    ⇑(((((BM.prod BN).reindex finSumFinEquiv).reindex
      (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1)))).reindex
      (finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1))).reindex
      (⟨p + 1, by omega⟩ : Fin (p + q + 1 + 1)).cycleRange) =
      Fin.cons (0, BN 0) fun j ↦ Prod.map f₁ f₂
        ((((bL.prod bR).reindex finSumFinEquiv).reindex
          (finCongr (by omega : p + 1 + q = p + q + 1))) j) := by
  refine (funext fun i ↦ ?_).trans ((append_comp_cycleRange_inr BM BN bL bR f₁ f₂ (map_zero _)
    (map_zero _) h₁ h₂).trans (congrArg _ (funext fun j ↦ ?_)))
  · erw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Module.Basis.reindex_apply,
      Module.Basis.coe_prod_reindex_finSumFinEquiv]
  · erw [Module.Basis.reindex_apply, Module.Basis.coe_prod_reindex_finSumFinEquiv]

/-! ### Outward vectors and product bases off the corner -/

omit [IsManifold (𝓡∂ (q + 1)) 1 N] in
include hk in
/-- Off the corner, at a point of `∂M × N`, the vector of the rounded product read as `(-e₀, 0)` in
the product atlas is outward. -/
private theorem isOutwardPointing_symm_inl {z : M × N}
    (hz : z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N))
    (hz₁ : z.1 ∈ (𝓡∂ (p + 1)).boundary M) :
    letI := roundedChartedSpace c d
    ∀ (D : TangentSpace (𝓡∂ (p + q + 1 + 1)) z ≃L[ℝ]
        TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z),
      (∀ u, D u = mfderiv (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z u) →
      IsOutwardPointing z (D.symm (-EuclideanSpace.single 0 1, 0)) := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  intro D hD
  have hk0 : k ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hk
  have hid : MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z :=
    (isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).mdifferentiableAt hk0
  have hzb : z ∈ (𝓡∂ (p + q + 1 + 1)).boundary (M × N) := by
    rw [boundary_roundedChartedSpace]
    exact Or.inl ⟨hz₁, trivial⟩
  let ν : TangentSpace (𝓡∂ (p + 1)) z.1 := -EuclideanSpace.single 0 1
  let g : M → ℝ := fun u ↦ (chartAt (EuclideanHalfSpace (p + 1)) z.1 u).val 0
  have hg : MDifferentiableAt (𝓡∂ (p + 1)) 𝓘(ℝ) g z.1 :=
    mdifferentiableAt_normal (IsManifold.chart_mem_maximalAtlas z.1) (mem_chart_source _ _)
  have hgf : MDifferentiableAt ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) 𝓘(ℝ) (g ∘ Prod.fst) z :=
    hg.comp z mdifferentiableAt_fst
  have hdf (u : TangentSpace (𝓡∂ (p + q + 1 + 1)) z) :
      mvfderiv (𝓡∂ (p + q + 1 + 1)) ((g ∘ Prod.fst) ∘ id) z u =
        mvfderiv (𝓡∂ (p + 1)) g z.1 (D u).1 := by
    have h := mvfderiv_comp_apply (f := Prod.fst) z hg mdifferentiableAt_fst (D u)
    rw [mvfderiv_comp_apply z hgf hid, ← hD u]
    erw [h, mfderiv_fst]
    rfl
  have hgν : mvfderiv (𝓡∂ (p + 1)) g z.1 ν < 0 :=
    (isOutwardPointing_iff_mvfderiv_chartAt_normal_neg hz₁ ν).1
      (isOutwardPointing_neg_single_zero hz₁)
  have hmin : IsLocalMin ((g ∘ Prod.fst) ∘ id) z := Filter.Eventually.of_forall fun u ↦
    isMinOn_univ_iff.1 (isMinOn_extChartAt_apply_zero hz₁ univ) u.1
  have hv' : mvfderiv (𝓡∂ (p + q + 1 + 1)) ((g ∘ Prod.fst) ∘ id) z (D.symm (ν, 0)) < 0 := by
    have hDv : D (D.symm (ν, 0)) = (ν, 0) := D.apply_symm_apply _
    rw [hdf, hDv]
    exact hgν
  exact (isOutwardPointing_iff_mvfderiv_neg_of_isLocalMin hzb hmin
    (fun h ↦ hv'.ne (by rw [h]; rfl)) _).2 hv'

omit [IsManifold (𝓡∂ (p + 1)) 1 M] in
include hk in
/-- Off the corner, at a point of `M × ∂N`, the vector of the rounded product read as `(0, -e₀)` in
the product atlas is outward. -/
private theorem isOutwardPointing_symm_inr {z : M × N}
    (hz : z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N))
    (hz₂ : z.2 ∈ (𝓡∂ (q + 1)).boundary N) :
    letI := roundedChartedSpace c d
    ∀ (D : TangentSpace (𝓡∂ (p + q + 1 + 1)) z ≃L[ℝ]
        TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z),
      (∀ u, D u = mfderiv (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z u) →
      IsOutwardPointing z (D.symm (0, -EuclideanSpace.single 0 1)) := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  intro D hD
  have hk0 : k ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hk
  have hid : MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z :=
    (isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).mdifferentiableAt hk0
  have hzb : z ∈ (𝓡∂ (p + q + 1 + 1)).boundary (M × N) := by
    rw [boundary_roundedChartedSpace]
    exact Or.inr ⟨trivial, hz₂⟩
  let ν : TangentSpace (𝓡∂ (q + 1)) z.2 := -EuclideanSpace.single 0 1
  let g : N → ℝ := fun u ↦ (chartAt (EuclideanHalfSpace (q + 1)) z.2 u).val 0
  have hg : MDifferentiableAt (𝓡∂ (q + 1)) 𝓘(ℝ) g z.2 :=
    mdifferentiableAt_normal (IsManifold.chart_mem_maximalAtlas z.2) (mem_chart_source _ _)
  have hgf : MDifferentiableAt ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) 𝓘(ℝ) (g ∘ Prod.snd) z :=
    hg.comp z mdifferentiableAt_snd
  have hdf (u : TangentSpace (𝓡∂ (p + q + 1 + 1)) z) :
      mvfderiv (𝓡∂ (p + q + 1 + 1)) ((g ∘ Prod.snd) ∘ id) z u =
        mvfderiv (𝓡∂ (q + 1)) g z.2 (D u).2 := by
    have h := mvfderiv_comp_apply (f := Prod.snd) z hg mdifferentiableAt_snd (D u)
    rw [mvfderiv_comp_apply z hgf hid, ← hD u]
    erw [h, mfderiv_snd]
    rfl
  have hgν : mvfderiv (𝓡∂ (q + 1)) g z.2 ν < 0 :=
    (isOutwardPointing_iff_mvfderiv_chartAt_normal_neg hz₂ ν).1
      (isOutwardPointing_neg_single_zero hz₂)
  have hmin : IsLocalMin ((g ∘ Prod.snd) ∘ id) z := Filter.Eventually.of_forall fun u ↦
    isMinOn_univ_iff.1 (isMinOn_extChartAt_apply_zero hz₂ univ) u.2
  have hv' : mvfderiv (𝓡∂ (p + q + 1 + 1)) ((g ∘ Prod.snd) ∘ id) z (D.symm (0, ν)) < 0 := by
    have hDv : D (D.symm (0, ν)) = (0, ν) := D.apply_symm_apply _
    rw [hdf, hDv]
    exact hgν
  exact (isOutwardPointing_iff_mvfderiv_neg_of_isLocalMin hzb hmin
    (fun h ↦ hv'.ne (by rw [h]; rfl)) _).2 hv'

omit [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] in
/-- A product basis of the tangent space of `M × N`, reindexed like the rounded product, is oriented
for the product orientation exactly when its two factors are both oriented or both not. -/
private theorem orientation_reindex_prod_iff (z : M × N)
    (BM : Module.Basis (Fin (p + 1)) ℝ (TangentSpace (𝓡∂ (p + 1)) z.1))
    (BN : Module.Basis (Fin (q + 1)) ℝ (TangentSpace (𝓡∂ (q + 1)) z.2)) :
    ((((BM.prod BN).reindex finSumFinEquiv).reindex
        (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1)))).reindex
        (finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1)) :
        Module.Basis (Fin (p + q + 1 + 1)) ℝ
          (TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z)).orientation =
        (reindexedProdOrientation o₁ o₂).orientationAt z ↔
      (BM.orientation = o₁.orientationAt z.1 ↔ BN.orientation = o₂.orientationAt z.2) := by
  have h : reindexedProdOrientation o₁ o₂ =
      ((o₁.prod o₂).reindex (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1)))).reindex
        (finCongr (by omega)) := by
    rw [reindexedProdOrientation_def, reindex_reindex]
    rfl
  rw [h, orientationAt_reindex, orientationAt_reindex]
  exact (Eq.congr_left ((Module.Basis.orientation_reindex _ _).trans
    (congrArg _ (Module.Basis.orientation_reindex _ _)))).trans
    ((((Orientation.reindex ℝ (TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z)
      _).injective.eq_iff).trans
      (Orientation.reindex ℝ (TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) z)
        _).injective.eq_iff).trans
      (orientation_eq_orientationAt_prod_iff o₁ o₂ (x := z) BM BN))

omit [IsManifold (𝓡∂ (p + 1)) 1 M] [IsManifold (𝓡∂ (q + 1)) 1 N] in
include hk in
/-- Off the corner, a map `F` into the boundary of the rounded product whose underlying map is a
product `fA × fB` of `C¹` maps with injective derivatives has invertible derivative, read in the
product atlas as the product of the derivatives of `fA` and `fB`. -/
private theorem exists_mfderiv_eq_prodMap {EA HA A EB HB B : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [TopologicalSpace HA]
    {IA : ModelWithCorners ℝ EA HA} [TopologicalSpace A] [ChartedSpace HA A]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    {fA : A → M} {fB : B → N} (hA : ContMDiff IA (𝓡∂ (p + 1)) 1 fA)
    (hB : ContMDiff IB (𝓡∂ (q + 1)) 1 fB) (w : A × B)
    (hAi : Injective (mfderiv IA (𝓡∂ (p + 1)) fA w.1))
    (hBi : Injective (mfderiv IB (𝓡∂ (q + 1)) fB w.2))
    (hdim : Module.finrank ℝ EA + Module.finrank ℝ EB = p + q + 1)
    (hz : (fA w.1, fB w.2) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) :
    letI := roundedChartedSpace c d
    ∀ F : A × B → (𝓡∂ (p + q + 1 + 1)).boundary (M × N), (∀ w, (F w : M × N) = (fA w.1, fB w.2)) →
      ∃ Dj : TangentSpace (IA.prod IB) w ≃L[ℝ] TangentSpace (𝓡 (p + q + 1)) (F w),
        (Dj : TangentSpace (IA.prod IB) w →L[ℝ] TangentSpace (𝓡 (p + q + 1)) (F w)) =
          mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w ∧
        ∀ t, mfderiv (𝓡 (p + q + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)))
          (fun u : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) ↦ id (u : M × N)) (F w)
            (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w t) =
          ((mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2)) t := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  intro F hF
  have hk0 : k ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hk
  have hFz : (F w : M × N) = (fA w.1, fB w.2) := hF w
  have hid : MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id
      (F w : M × N) :=
    hFz ▸ (isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).mdifferentiableAt hk0
  have hJ : ContMDiff (IA.prod IB) (𝓡∂ (p + q + 1 + 1)) 1 (Subtype.val ∘ F) := by
    have h : Subtype.val ∘ F = id ∘ Prod.map fA fB := funext hF
    rw [h]
    exact ((contMDiff_id_roundedChartedSpace c d).of_le hk).comp (hA.prodMap hB)
  have hj : MDifferentiableAt (IA.prod IB) (𝓡 (p + q + 1)) F w :=
    ((contMDiff_iff_comp_subtypeVal_boundary.2 hJ) w).mdifferentiableAt one_ne_zero
  have hvalr : MDifferentiableAt (𝓡 (p + q + 1)) (𝓡∂ (p + q + 1 + 1))
      (Subtype.val : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) → M × N) (F w) :=
    (contMDiff_subtypeVal_boundary (k := 1) _).mdifferentiableAt one_ne_zero
  have hchain (t : TangentSpace (IA.prod IB) w) :
      mfderiv (𝓡 (p + q + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)))
        (fun u : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) ↦ id (u : M × N)) (F w)
        (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w t) =
        ((mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2)) t := by
    have h1 := mfderiv_comp_apply (F w) hid hvalr (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w t)
    have h2 := mfderiv_comp_apply w hvalr hj t
    have h3 := mfderiv_comp_apply w hid ((hJ w).mdifferentiableAt one_ne_zero) t
    have h4 := mfderiv_prodMap (p := w) ((hA w.1).mdifferentiableAt one_ne_zero)
      ((hB w.2).mdifferentiableAt one_ne_zero)
    have h5 : mfderiv (IA.prod IB) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (Subtype.val ∘ F) w =
        (mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2) := by
      rw [show Subtype.val ∘ F = Prod.map fA fB from funext hF]
      exact h4
    exact h1.trans ((congrArg _ h2.symm).trans (h3.symm.trans (DFunLike.congr_fun h5 t)))
  have hinj : Injective (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w) := fun t t' h ↦ by
    have hP := hAi.prodMap hBi
    rw [← ContinuousLinearMap.coe_prodMap'] at hP
    exact hP <| (hchain t).symm.trans ((congrArg _ h).trans (hchain t'))
  obtain ⟨Dj, hDj⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    (by simp [Module.finrank_prod, hdim])).2 hinj
  exact ⟨Dj, hDj, hchain⟩

include hk in
/-- Off the corner, let `F` be a map into the boundary of the rounded product whose underlying map
is a product `fA × fB` of `C¹` maps with injective derivatives, and let `B'` be a basis of the
product tangent space at `F w` that starts with an outward vector and continues with the image of a
basis `b` at `w`. Then the image `b'` of `b` under the derivative of `F` is oriented for the
boundary orientation of `TauCeti.roundedOrientation` exactly when `B'` is oriented for the product
orientation. -/
private theorem exists_basis_orientation_roundedFace_iff {EA HA A EB HB B : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [TopologicalSpace HA]
    {IA : ModelWithCorners ℝ EA HA} [TopologicalSpace A] [ChartedSpace HA A]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    {fA : A → M} {fB : B → N} (hA : ContMDiff IA (𝓡∂ (p + 1)) 1 fA)
    (hB : ContMDiff IB (𝓡∂ (q + 1)) 1 fB) (w : A × B)
    (hAi : Injective (mfderiv IA (𝓡∂ (p + 1)) fA w.1))
    (hBi : Injective (mfderiv IB (𝓡∂ (q + 1)) fB w.2))
    (hdim : Module.finrank ℝ EA + Module.finrank ℝ EB = p + q + 1)
    (hz : (fA w.1, fB w.2) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N))
    (b : Module.Basis (Fin (p + q + 1)) ℝ (TangentSpace (IA.prod IB) w))
    (B' : Module.Basis (Fin (p + q + 1 + 1)) ℝ
      (TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (fA w.1, fB w.2)))
    (hB' : ∀ i, B' i.succ =
      ((mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2)) (b i)) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    (∀ (D : TangentSpace (𝓡∂ (p + q + 1 + 1)) (fA w.1, fB w.2) ≃L[ℝ]
        TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (fA w.1, fB w.2)),
      (∀ u, D u = mfderiv (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id
        (fA w.1, fB w.2) u) → IsOutwardPointing (fA w.1, fB w.2) (D.symm (B' 0))) →
    ∀ F : A × B → (𝓡∂ (p + q + 1 + 1)).boundary (M × N), (∀ w, (F w : M × N) = (fA w.1, fB w.2)) →
      ∃ b' : Module.Basis (Fin (p + q + 1)) ℝ (TangentSpace (𝓡 (p + q + 1)) (F w)),
        (∀ i, mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w (b i) = b' i) ∧
        (b'.orientation =
            (boundaryOrientation (roundedOrientation c d hk o₁ o₂)).orientationAt (F w) ↔
          B'.orientation = (reindexedProdOrientation o₁ o₂).orientationAt (fA w.1, fB w.2)) := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  intro hv F hF'
  have hF (w : A × B) : (fA w.1, fB w.2) ∈ (𝓡∂ (p + q + 1 + 1)).boundary (M × N) :=
    hF' w ▸ (F w).property
  rw [show F = fun w ↦ ⟨(fA w.1, fB w.2), hF w⟩ from funext fun w ↦ Subtype.ext (hF' w)]
  have hk0 : k ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hk
  obtain ⟨D, hD⟩ := (isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).isInvertible_mfderiv hk0
  obtain ⟨Dj, hDj, hchain⟩ := exists_mfderiv_eq_prodMap c d hk hA hB w hAi hBi hdim hz
    (fun w ↦ ⟨(fA w.1, fB w.2), hF w⟩) fun _ ↦ rfl
  let b' := b.map Dj.toLinearEquiv
  refine ⟨b', fun i ↦ by rw [Module.Basis.map_apply, ← hDj]; rfl,
    boundaryOrientation_spec_of_isOrientationPreservingAt
    (⟨(fA w.1, fB w.2), hF w⟩ : (𝓡∂ (p + q + 1 + 1)).boundary (M × N))
    (isOrientationPreservingAt_id_roundedOrientation c d hk o₁ o₂ hz)
    (hv D (DFunLike.congr_fun hD)) b' B' (funext fun i ↦ ?_)⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Fin.cons_zero, ← hD]
    exact (D.apply_symm_apply _).symm
  · rw [Fin.cons_succ, hB', ← hchain]
    congr 1
    rw [Module.Basis.map_apply, ← hDj]
    rfl

/-- The face `∂M × N°` of the rounded product, as a map into its boundary. -/
def roundedBoundaryInl :
    letI := roundedChartedSpace c d
    (𝓡∂ (p + 1)).boundary M × (𝓡∂ (q + 1)).interior N →
      (𝓡∂ (p + q + 1 + 1)).boundary (M × N) :=
  letI := roundedChartedSpace c d
  fun w ↦ ⟨(w.1, w.2), by
    rw [boundary_roundedChartedSpace]
    exact Or.inl ⟨w.1.property, trivial⟩⟩

include hk in
/-- **The boundary orientation of the rounded product on the face `∂M × N°`.** The inclusion of
`∂M × N°` into the boundary of the rounded product preserves orientations from the product of the
induced boundary orientation of `o₁` and the orientation of the interior of `N` to the boundary
orientation of `TauCeti.roundedOrientation`. -/
theorem isOrientationPreservingAt_roundedBoundaryInl
    (w : (𝓡∂ (p + 1)).boundary M × (𝓡∂ (q + 1)).interior N) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    IsOrientationPreservingAt ((boundaryOrientation o₁).prod o₂.interior)
      (boundaryOrientation (roundedOrientation c d hk o₁ o₂)) (roundedBoundaryInl c d) w := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  obtain ⟨x, y⟩ := w
  have hz : ((x : M), (y : N)) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) :=
    fun h ↦ (𝓡∂ (q + 1)).disjoint_interior_boundary.notMem_of_mem_left y.property h.2
  obtain ⟨E, hE⟩ := ((𝓡∂ (q + 1)).isLocalDiffeomorph_subtypeVal_interior (n := 1)
    y).isInvertible_mfderiv one_ne_zero
  -- Bases of the two sides: the product basis `b` of `∂M × N°`, and the outward-first basis `B'`
  -- of the product, read in the product atlas.
  let bL : Module.Basis (Fin p) ℝ (TangentSpace (𝓡 p) x) := (EuclideanSpace.basisFun _ ℝ).toBasis
  let bR : Module.Basis (Fin (q + 1)) ℝ (TangentSpace (𝓡 (q + 1)) y) :=
    (EuclideanSpace.basisFun _ ℝ).toBasis
  let b : Module.Basis (Fin (p + (q + 1))) ℝ (TangentSpace ((𝓡 p).prod (𝓡 (q + 1))) (x, y)) :=
    (bL.prod bR).reindex finSumFinEquiv
  let BM := outwardBasis x bL
  let BN := bR.map E.toLinearEquiv
  let B' : Module.Basis (Fin (p + q + 1 + 1)) ℝ
      (TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) ((x : M), (y : N))) :=
    (((BM.prod BN).reindex finSumFinEquiv).reindex
      (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1)))).reindex
      (finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1))
  have hB' := coe_reindex_prod_inl BM BN bL bR
    (mfderiv (𝓡 p) (𝓡∂ (p + 1)) (Subtype.val : (𝓡∂ (p + 1)).boundary M → M) x : _ →ₗ[ℝ] _)
    (mfderiv (𝓡 (q + 1)) (𝓡∂ (q + 1)) (Subtype.val : (𝓡∂ (q + 1)).interior N → N) y : _ →ₗ[ℝ] _)
    (fun l ↦ congrFun (coe_outwardBasis x bL) l.succ)
    (fun l ↦ (Module.Basis.map_apply _ _ _).trans (DFunLike.congr_fun hE (bR l)))
  obtain ⟨b', hbb', hspec⟩ := exists_basis_orientation_roundedFace_iff c d hk o₁ o₂
    (contMDiff_subtypeVal_boundary (k := 1)) ((𝓡∂ (q + 1)).contMDiff_subtypeVal_interior (n := 1))
    (x, y) (injective_mfderiv_subtypeVal_boundary x) (hE ▸ E.injective) (by simp; omega) hz b B'
    (fun i ↦ (congrFun hB' i.succ).trans (by rw [Fin.cons_succ]; rfl))
    (fun D hD ↦ by
      rw [show B' 0 = (BM 0, 0) from congrFun hB' 0]
      simp only [BM, coe_outwardBasis]
      exact isOutwardPointing_symm_inl c d hk hz x.property D hD)
    (roundedBoundaryInl c d) fun _ ↦ rfl
  rw [isOrientationPreservingAt_iff_of_basis b b' hbb', hspec]
  have hN := (isOrientationPreservingAt_iff_of_basis bR BN fun i ↦ by
    rw [Module.Basis.map_apply, ← hE]; rfl).1 (isOrientationPreservingAt_interior o₂ y)
  exact (orientation_eq_orientationAt_prod_iff (boundaryOrientation o₁) o₂.interior
    (x := (x, y)) bL bR).trans ((iff_congr (outwardBasis_orientation_iff o₁ x bL) hN).trans
      (orientation_reindex_prod_iff o₁ o₂ ((x : M), (y : N)) BM BN).symm)

/-- Let `b'` and `B'` be bases with `b'` oriented for `oV` exactly when `B'` is oriented for `oW`,
and let `B'` differ from `C` by a permutation of sign `(-1) ^ (p + 1)`. Then `b'` is oriented for
`oV` if `p` is odd and for `-oV` if `p` is even exactly when `C` is oriented for `oW`. -/
private theorem orientation_eq_ite_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {m n : ℕ}
    (hV : Nat.card (Fin m) = Module.finrank ℝ V) (hW : Nat.card (Fin n) = Module.finrank ℝ W)
    {b' : Module.Basis (Fin m) ℝ V} {oV : Orientation ℝ V (Fin m)}
    {B' C : Module.Basis (Fin n) ℝ W} {oW : Orientation ℝ W (Fin n)} (p : ℕ)
    (hspec : b'.orientation = oV ↔ B'.orientation = oW)
    (hcyc : B'.orientation = (-1 : ℝˣ) ^ (p + 1) • C.orientation) :
    b'.orientation = (if Even p then -oV else oV) ↔ C.orientation = oW := by
  rcases Nat.even_or_odd p with hp | hp
  · simp only [hp, ↓reduceIte]
    have hs : B'.orientation = -C.orientation := by
      rw [hcyc, hp.add_one.neg_one_pow]
      exact Module.Ray.units_smul_of_neg (-1) (by simp) _
    exact (Orientation.ne_iff_eq_neg _ _ hV).symm.trans (hspec.not.trans
      ((Eq.congr_left hs).not.trans (((neg_eq_iff_eq_neg (G := Orientation ℝ W (Fin n))).trans
        (Orientation.ne_iff_eq_neg _ _ hW).symm).not.trans not_not)))
  · simp only [Nat.not_even_iff_odd.2 hp, ↓reduceIte]
    have hs : B'.orientation = C.orientation := by
      rw [hcyc, (Nat.even_add_one.2 (Nat.not_even_iff_odd.2 hp)).neg_one_pow, one_smul]
    exact hspec.trans (Eq.congr_left hs)

/-- The face `M° × ∂N` of the rounded product, as a map into its boundary. -/
def roundedBoundaryInr :
    letI := roundedChartedSpace c d
    (𝓡∂ (p + 1)).interior M × (𝓡∂ (q + 1)).boundary N →
      (𝓡∂ (p + q + 1 + 1)).boundary (M × N) :=
  letI := roundedChartedSpace c d
  fun w ↦ ⟨(w.1, w.2), by
    rw [boundary_roundedChartedSpace]
    exact Or.inr ⟨trivial, w.2.property⟩⟩

include hk in
/-- **The boundary orientation of the rounded product on the face `M° × ∂N`.** The inclusion of
`M° × ∂N` into the boundary of the rounded product preserves orientations from the product of the
orientation of the interior of `M` and the induced boundary orientation of `o₂` to the boundary
orientation of `TauCeti.roundedOrientation` if `p` is odd, and to its opposite if `p` is even. -/
theorem isOrientationPreservingAt_roundedBoundaryInr_ite
    (w : (𝓡∂ (p + 1)).interior M × (𝓡∂ (q + 1)).boundary N) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    IsOrientationPreservingAt
      ((o₁.interior.prod (boundaryOrientation o₂)).reindex (finCongr (by omega)))
      (if Even p then -boundaryOrientation (roundedOrientation c d hk o₁ o₂)
        else boundaryOrientation (roundedOrientation c d hk o₁ o₂))
      (roundedBoundaryInr c d) w := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  obtain ⟨x, y⟩ := w
  have hz : ((x : M), (y : N)) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) :=
    fun h ↦ (𝓡∂ (p + 1)).disjoint_interior_boundary.notMem_of_mem_left x.property h.1
  obtain ⟨E, hE⟩ := ((𝓡∂ (p + 1)).isLocalDiffeomorph_subtypeVal_interior (n := 1)
    x).isInvertible_mfderiv one_ne_zero
  -- Bases of the two sides: the product basis `b` of `M° × ∂N`, the product basis `C` of the
  -- product, and the outward-first basis obtained from `C` by moving `(0, -e₀)` to the front.
  let eF := finCongr (by omega : p + 1 + q = p + q + 1)
  let bL : Module.Basis (Fin (p + 1)) ℝ (TangentSpace (𝓡 (p + 1)) x) :=
    (EuclideanSpace.basisFun _ ℝ).toBasis
  let bR : Module.Basis (Fin q) ℝ (TangentSpace (𝓡 q) y) := (EuclideanSpace.basisFun _ ℝ).toBasis
  let b : Module.Basis (Fin (p + q + 1)) ℝ (TangentSpace ((𝓡 (p + 1)).prod (𝓡 q)) (x, y)) :=
    ((bL.prod bR).reindex finSumFinEquiv).reindex eF
  let BM := bL.map E.toLinearEquiv
  let BN := outwardBasis y bR
  let C : Module.Basis (Fin (p + q + 1 + 1)) ℝ
      (TangentSpace ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) ((x : M), (y : N))) :=
    (((BM.prod BN).reindex finSumFinEquiv).reindex
      (finCongr (by omega : p + 1 + (q + 1) = p + q + (1 + 1)))).reindex
      (finCongr (by omega : p + q + (1 + 1) = p + q + 1 + 1))
  let i₀ : Fin (p + q + 1 + 1) := ⟨p + 1, by omega⟩
  have hB' := coe_reindex_prod_inr BM BN bL bR
    (mfderiv (𝓡 (p + 1)) (𝓡∂ (p + 1)) (Subtype.val : (𝓡∂ (p + 1)).interior M → M) x : _ →ₗ[ℝ] _)
    (mfderiv (𝓡 q) (𝓡∂ (q + 1)) (Subtype.val : (𝓡∂ (q + 1)).boundary N → N) y : _ →ₗ[ℝ] _)
    (fun l ↦ (Module.Basis.map_apply _ _ _).trans (DFunLike.congr_fun hE (bL l)))
    (fun l ↦ congrFun (coe_outwardBasis y bR) l.succ)
  obtain ⟨b', hbb', hspec⟩ := exists_basis_orientation_roundedFace_iff c d hk o₁ o₂
    ((𝓡∂ (p + 1)).contMDiff_subtypeVal_interior (n := 1)) (contMDiff_subtypeVal_boundary (k := 1))
    (x, y) (hE ▸ E.injective) (injective_mfderiv_subtypeVal_boundary y) (by simp; omega) hz b
    (C.reindex i₀.cycleRange) (fun i ↦ (congrFun hB' i.succ).trans (by rw [Fin.cons_succ]; rfl))
    (fun D hD ↦ by
      rw [show C.reindex i₀.cycleRange 0 = (0, BN 0) from congrFun hB' 0]
      simp only [BN, coe_outwardBasis]
      exact isOutwardPointing_symm_inr c d hk hz y.property D hD)
    (roundedBoundaryInr c d) fun _ ↦ rfl
  rw [isOrientationPreservingAt_iff_of_basis b b' hbb']
  have hM := (isOrientationPreservingAt_iff_of_basis bL BM fun i ↦ by
    rw [Module.Basis.map_apply, ← hE]; rfl).1 (isOrientationPreservingAt_interior o₁ x)
  have hb := (orientation_reindex_eq_orientationAt_reindex_iff
    (o₁.interior.prod (boundaryOrientation o₂)) eF ((bL.prod bR).reindex finSumFinEquiv)).trans
    (orientation_eq_orientationAt_prod_iff o₁.interior (boundaryOrientation o₂) (x := (x, y)) bL bR)
  have hprod := (orientation_reindex_prod_iff o₁ o₂ ((x : M), (y : N)) BM BN).trans
    (iff_congr hM.symm (outwardBasis_orientation_iff o₂ y bR).symm)
  have key := orientation_eq_ite_iff (by simp) (by simp; omega) p hspec
    (Module.Basis.orientation_reindex_cycleRange C i₀)
  by_cases hp : Even p <;> simp only [hp, ↓reduceIte, orientationAt_neg] at key ⊢ <;>
    exact hb.trans (hprod.symm.trans key.symm)

include hk in
/-- On the face `M° × ∂N`, for `p` odd, the boundary orientation of the rounded product is the
product of the orientation of the interior of `M` and the induced boundary orientation of `o₂`. -/
theorem isOrientationPreservingAt_roundedBoundaryInr (hp : Odd p)
    (w : (𝓡∂ (p + 1)).interior M × (𝓡∂ (q + 1)).boundary N) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    IsOrientationPreservingAt
      ((o₁.interior.prod (boundaryOrientation o₂)).reindex (finCongr (by omega)))
      (boundaryOrientation (roundedOrientation c d hk o₁ o₂)) (roundedBoundaryInr c d) w := by
  simpa [Nat.not_even_iff_odd.2 hp] using
    isOrientationPreservingAt_roundedBoundaryInr_ite c d hk o₁ o₂ w

include hk in
/-- On the face `M° × ∂N`, for `p` even, the boundary orientation of the rounded product is the
opposite of the product of the orientation of the interior of `M` and the induced boundary
orientation of `o₂`. -/
theorem isOrientationReversingAt_roundedBoundaryInr (hp : Even p)
    (w : (𝓡∂ (p + 1)).interior M × (𝓡∂ (q + 1)).boundary N) :
    letI := roundedChartedSpace c d
    haveI := (isManifold_roundedChartedSpace c d).of_le hk
    IsOrientationReversingAt
      ((o₁.interior.prod (boundaryOrientation o₂)).reindex (finCongr (by omega)))
      (boundaryOrientation (roundedOrientation c d hk o₁ o₂)) (roundedBoundaryInr c d) w := by
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  rw [← isOrientationPreservingAt_neg_right]
  simpa [hp] using isOrientationPreservingAt_roundedBoundaryInr_ite c d hk o₁ o₂ w

end TauCeti
