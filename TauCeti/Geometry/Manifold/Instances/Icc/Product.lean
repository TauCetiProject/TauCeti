/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Geometry.Manifold.Boundary.SmoothMap

/-!
# Products with a closed interval as manifolds with boundary

For a boundaryless model `J` of dimension `n`, the product model `J.prod (𝓡∂ 1)` on
`Y × Icc a b` is convenient for writing maps, but the boundary manifold construction
uses a single half-space model. `ModelWithCorners.prodIccBandChartedSpace` gives this second
atlas by pulling back `TauCeti.scalarRegularBandChartedSpace` for the height on `Y × ℝ`.
In particular the inward coordinate is in slot zero, not the last slot.

Compose with the identity diffeomorphism `J.prodIccBandDiffeomorph` or its inverse to
check smoothness componentwise in the product model while working with the half-space
atlas. `J.prodIccBandBoundaryDiffeomorph` identifies the boundary manifold with `Y ⊕ Y`,
with the lower face on the left.
-/

public section

noncomputable section

open Module Set TauCeti
open scoped Manifold ContDiff Topology Fact.Manifold

namespace ModelWithCorners

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) [J.Boundaryless] [FiniteDimensional ℝ E]
  (Y : Type*) [TopologicalSpace Y] [ChartedSpace H Y] {n : ℕ} (hn : finrank ℝ E = n)
  (a b : ℝ) [hab : Fact (a < b)] {k : ℕ∞ω}

private theorem finrank_prod_height {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hd : finrank ℝ V = n) : finrank ℝ (V × ℝ) = n + 1 := by
  rw [finrank_prod, finrank_self, hd]

omit [J.Boundaryless] [FiniteDimensional ℝ E] in
private theorem isRegularValue_height (t : ℝ) :
    IsRegularValue (J.prod 𝓘(ℝ)) 𝓘(ℝ) (Prod.snd : Y × ℝ → ℝ) t :=
  isRegularValue_iff.mpr fun p _ ↦ isRegularPoint_snd p

/-- The half-space atlas on `Y × [a,b]` transported by `Homeomorph.Set.preimageSnd`
from the regular band of `Prod.snd`. Both heights are regular by `TauCeti.isRegularPoint_snd`.
Use as a local instance alongside the usual product atlas. -/
@[instance_reducible]
def prodIccBandChartedSpace : ChartedSpace (EuclideanHalfSpace (n + 1)) (Y × Icc a b) :=
  letI := scalarRegularBandChartedSpace contMDiff_snd (finrank_prod_height hn)
    (J.isRegularValue_height Y a) (J.isRegularValue_height Y b) hab.out
  (Homeomorph.Set.preimageSnd (X := Y) (Icc a b)).symm.pullbackChartedSpace

/-- The half-space atlas is the pullback of the regular-band atlas by the map
`(y, t) ↦ ⟨(y, ↑t), t.property⟩`. -/
theorem prodIccBandChartedSpace_eq :
    letI := scalarRegularBandChartedSpace (M := Y × ℝ) (n := n)
      (contMDiff_snd (I := J) (J := 𝓘(ℝ))) (by exact finrank_prod_height hn)
      (by exact J.isRegularValue_height Y a) (by exact J.isRegularValue_height Y b) hab.out
    J.prodIccBandChartedSpace Y hn a b =
      (Homeomorph.Set.preimageSnd (X := Y) (Icc a b)).symm.pullbackChartedSpace := (rfl)

/-- The product with a closed interval is a manifold with boundary in the transported atlas. -/
theorem isManifold_prodIccBand [IsManifold J k Y] :
    letI := J.prodIccBandChartedSpace Y hn a b
    IsManifold (𝓡∂ (n + 1)) k (Y × Icc a b) := by
  by_cases hk : k = 0
  · subst k; infer_instance
  rw [prodIccBandChartedSpace_eq]
  refine (Homeomorph.Set.preimageSnd (X := Y) (Icc a b)).symm.pullback_isManifold
    (𝓡∂ (n + 1)) k (cM := ?_) (manifoldM := ?_)
  exact isManifold_scalarRegularBand (finrank_prod_height hn)
    (J.isRegularValue_height Y a) (J.isRegularValue_height Y b)
    (ENat.one_le_iff_ne_zero_withTop.mpr hk) contMDiff_snd hab.out

omit hab [ChartedSpace H Y] in
private theorem subtypeVal_comp_heightBand :
    Subtype.val ∘ (Homeomorph.Set.preimageSnd (X := Y) (Icc a b)).symm =
      fun x : Y × Icc a b ↦ (x.1, x.2.val) := rfl

/-- The identity identifies the transported half-space atlas with Mathlib's product structure.
The smoothness tests are `TauCeti.contMDiffOn_subtypeVal_comp_scalarRegularBand_iff` for the
band and Mathlib's `contMDiff_iff_comp_subtypeVal_Icc` for the interval. -/
def prodIccBandDiffeomorph [IsManifold J k Y] :
    letI := J.prodIccBandChartedSpace Y hn a b
    (Y × Icc a b) ≃ₘ^k⟮𝓡∂ (n + 1), J.prod (𝓡∂ 1)⟯ Y × Icc a b := by
  have hd := finrank_prod_height hn
  have hr := J.isRegularValue_height Y
  letI := scalarRegularBandChartedSpace contMDiff_snd hd (hr a) (hr b) hab.out
  let e := Homeomorph.Set.preimageSnd (X := Y) (Icc a b)
  letI := J.prodIccBandChartedSpace Y hn a b
  refine { Equiv.refl _ with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · rw [prodIccBandChartedSpace_eq]
    by_cases hk : k = 0
    · subst k; exact contMDiff_zero_iff.mpr continuous_id
    have hv := (contMDiff_subtypeVal_scalarRegularBand hd (hr a) (hr b)
      (ENat.one_le_iff_ne_zero_withTop.mpr hk) contMDiff_snd hab.out).comp
        (e.symm.pullbackDiffeomorph (𝓡∂ (n + 1)) k).contMDiff
    rw [Homeomorph.coe_pullbackDiffeomorph, subtypeVal_comp_heightBand] at hv
    exact hv.fst.prodMk (contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨continuous_snd, hv.snd⟩)
  · rw [prodIccBandChartedSpace_eq]
    by_cases hk : k = 0
    · subst k; exact contMDiff_zero_iff.mpr continuous_id
    have hu : ContMDiff (J.prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k e.symm := by
      apply contMDiffOn_univ.mp
      apply (contMDiffOn_subtypeVal_comp_scalarRegularBand_iff hd (hr a) (hr b)
        (ENat.one_le_iff_ne_zero_withTop.mpr hk) contMDiff_snd hab.out le_rfl).mp
      rw [subtypeVal_comp_heightBand]
      exact (contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).contMDiffOn
    have h := (e.symm.pullbackDiffeomorph (𝓡∂ (n + 1)) k).symm.contMDiff.comp hu
    rw [Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.symm_symm] at h
    exact h.congr fun x ↦ (e.apply_symm_apply x).symm

@[simp]
theorem coe_prodIccBandDiffeomorph [IsManifold J k Y] :
    ⇑(J.prodIccBandDiffeomorph Y hn a b (k := k)) = id := (rfl)

@[simp]
theorem coe_prodIccBandDiffeomorph_symm [IsManifold J k Y] :
    letI := J.prodIccBandChartedSpace Y hn a b
    ⇑(J.prodIccBandDiffeomorph Y hn a b (k := k)).symm = id := (rfl)

theorem prodIccBandDiffeomorph_apply [IsManifold J k Y] (x : Y × Icc a b) :
    J.prodIccBandDiffeomorph Y hn a b (k := k) x = x := (rfl)

theorem prodIccBandDiffeomorph_symm_apply [IsManifold J k Y] (x : Y × Icc a b) :
    letI := J.prodIccBandChartedSpace Y hn a b
    (J.prodIccBandDiffeomorph Y hn a b (k := k)).symm x = x := (rfl)

/-- The two ends form the whole boundary for the transported half-space atlas, even
without differentiability assumptions on `Y`. Mathlib's `boundary_product` transfers to
this atlas by Tau Ceti's `OpenPartialHomeomorph.isBoundaryPoint_iff`. -/
theorem boundary_prodIccBand :
    letI := J.prodIccBandChartedSpace Y hn a b
    (𝓡∂ (n + 1)).boundary (Y × Icc a b) = univ ×ˢ ({⊥, ⊤} : Set (Icc a b)) := by
  let := J.prodIccBandChartedSpace Y hn a b
  -- Topological invariance also covers `k = 0`, when `Diffeomorph.preimage_boundary`
  -- is unavailable.
  refine Eq.trans ?_ (boundary_product (M := Y) J)
  ext x
  exact (OpenPartialHomeomorph.refl _).isBoundaryPoint_iff (𝓡∂ (n + 1)) (J.prod (𝓡∂ 1))
    (by rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hn])
    (x := x) (mem_univ _)

/-- A point of the cylinder lies on its boundary exactly at an endpoint height. -/
@[simp]
theorem mem_boundary_prodIccBand (x : Y × Icc a b) :
    letI := J.prodIccBandChartedSpace Y hn a b
    x ∈ (𝓡∂ (n + 1)).boundary (Y × Icc a b) ↔ x.2 = ⊥ ∨ x.2 = ⊤ := by
  simp [J.boundary_prodIccBand Y hn a b]

section Boundary

variable [IsManifold J k Y]

/-- The two copies of `Y` parametrizing the boundary of the cylinder, lower end first.
The target carries the induced boundary atlas, not an atlas transported from the sum.
`TauCeti.contMDiff_iff_comp_subtypeVal_boundary` checks the inclusions in the ambient
cylinder; `ContMDiff.comp_subtypeVal_boundary` restricts the projection to the boundary. -/
def prodIccBandBoundaryDiffeomorph :
    letI := J.prodIccBandChartedSpace Y hn a b
    (Y ⊕ Y) ≃ₘ^k⟮J, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary (Y × Icc a b)) := by
  letI := J.prodIccBandChartedSpace Y hn a b
  haveI := J.isManifold_prodIccBand Y hn a b (k := k)
  have hb := J.mem_boundary_prodIccBand Y hn a b
  have hne : (⊤ : Icc a b) ≠ ⊥ := by
    intro h
    apply hab.out.ne'
    simpa only [Icc.coe_top, Icc.coe_bot] using congrArg Subtype.val h
  let face (t : Icc a b) := (Prod.snd ⁻¹' {t} : Set (Y × Icc a b))
  let proj (t : Icc a b) : face t ≃ Y :=
    (Homeomorph.Set.preimageSnd {t}).toEquiv.trans (Equiv.prodUnique _ _)
  let split := Equiv.Set.union' (s := face ⊥) (t := face ⊤) (fun p ↦ p.2 = ⊥)
    (fun _ h ↦ h) (fun _ h ↦ ne_of_eq_of_ne h hne)
  let B := (𝓡∂ (n + 1)).boundary (Y × Icc a b)
  let ends : B ≃ ↥(face ⊥ ∪ face ⊤) := Equiv.subtypeEquivRight hb
  let D := J.prodIccBandDiffeomorph Y hn a b (k := k)
  refine { ((ends.trans split).trans ((proj ⊥).sumCongr (proj ⊤))).symm with
    contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · have hs (t : Icc a b) : ContMDiff J (𝓡∂ (n + 1)) k (fun y : Y ↦ (y, t)) := by
      simpa only [D, coe_prodIccBandDiffeomorph_symm, Function.id_comp, id_eq] using
        D.symm.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := t)))
    refine ContMDiff.congr (f := Sum.elim (fun y ↦ (⟨(y, ⊥), (hb _).mpr (.inl rfl)⟩ : B))
      (fun y ↦ (⟨(y, ⊤), (hb _).mpr (.inr rfl)⟩ : B))) ?_ ?_
    · exact (contMDiff_iff_comp_subtypeVal_boundary.mpr (hs ⊥)).sumElim
        (contMDiff_iff_comp_subtypeVal_boundary.mpr (hs ⊤))
    · rintro (_ | _) <;> rfl
  · have hf : ContMDiff (𝓡∂ (n + 1)) J k (@Prod.fst Y (Icc a b)) := by
      simpa only [D, coe_prodIccBandDiffeomorph, id_eq] using D.contMDiff.fst
    let L : Set B := {x | x.val.2 = ⊥}
    have hL : IsClopen L := by
      refine ⟨isClosed_eq continuous_subtypeVal.snd continuous_const, isClosed_compl_iff.mp ?_⟩
      have hc : Lᶜ = {x : B | x.val.2 = ⊤} := by
        ext x
        exact ⟨(hb _ |>.mp x.property).resolve_left, fun h ↦ ne_of_eq_of_ne h hne⟩
      rw [hc]
      exact isClosed_eq continuous_subtypeVal.snd continuous_const
    have hp := hf.comp_subtypeVal_boundary
    refine ((ContMDiff.inl.comp hp).piecewise (s := L) (ContMDiff.inr.comp hp)
      (by simp [hL.frontier_eq])).congr fun x ↦ ?_
    simp only [Equiv.symm_symm, Equiv.trans_apply, split, Equiv.Set.union', Equiv.coe_fn_mk]
    split
    · rename_i h
      rw [L.piecewise_eq_of_mem _ _ (show x ∈ L from h)]
      rfl
    · rename_i h
      rw [L.piecewise_eq_of_notMem _ _ (show x ∉ L from h)]
      rfl

/-- The left summand is the lower face, at height `a`. -/
@[simp]
theorem coe_prodIccBandBoundaryDiffeomorph_inl (y : Y) :
    (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k) (.inl y)).val = (y, ⊥) := (rfl)

/-- The right summand is the upper face, at height `b`. -/
@[simp]
theorem coe_prodIccBandBoundaryDiffeomorph_inr (y : Y) :
    (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k) (.inr y)).val = (y, ⊤) := (rfl)

/-- The inverse sends a boundary point to the summand specified by its height. -/
theorem prodIccBandBoundaryDiffeomorph_symm_apply :
    letI := J.prodIccBandChartedSpace Y hn a b
    ∀ x : (𝓡∂ (n + 1)).boundary (Y × Icc a b),
      (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).symm x =
        if x.val.2 = ⊥ then .inl x.val.1 else .inr x.val.1 := by
  intro x
  apply (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).injective
  rw [Diffeomorph.coe_toEquiv, Diffeomorph.apply_symm_apply]
  apply Subtype.ext
  split
  · rename_i h
    rw [coe_prodIccBandBoundaryDiffeomorph_inl, ← h]
  · rename_i h
    have ht := ((J.mem_boundary_prodIccBand Y hn a b _).mp x.property).resolve_left h
    rw [coe_prodIccBandBoundaryDiffeomorph_inr, ← ht]

@[simp]
theorem prodIccBandBoundaryDiffeomorph_symm_bot (y : Y) :
    letI := J.prodIccBandChartedSpace Y hn a b
    ∀ h, (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).symm ⟨(y, ⊥), h⟩ = .inl y := by
  intro _
  exact (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).symm_apply_apply (.inl y)

@[simp]
theorem prodIccBandBoundaryDiffeomorph_symm_top (y : Y) :
    letI := J.prodIccBandChartedSpace Y hn a b
    ∀ h, (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).symm ⟨(y, ⊤), h⟩ = .inr y := by
  intro _
  exact (J.prodIccBandBoundaryDiffeomorph Y hn a b (k := k)).symm_apply_apply (.inr y)

end Boundary

end ModelWithCorners
