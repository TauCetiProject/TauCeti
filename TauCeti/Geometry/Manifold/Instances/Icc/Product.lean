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
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Boundary.SmoothMap

/-!
# Products with a closed interval as manifolds with boundary

For a boundaryless model `J` of dimension `n`, the product model `J.prod (𝓡∂ 1)` on
`Y × Icc a b` is convenient for writing maps, but the boundary manifold construction
uses a single half-space model. `TauCeti.prodIccBandChartedSpace` gives this second atlas
by pulling back `TauCeti.scalarRegularBandChartedSpace` for the height on `Y × ℝ`.
In particular the inward coordinate is in slot zero, not the last slot.

`TauCeti.prodIccBandDiffeomorph` identifies the two structures by the identity. The
comparison uses the smoothness tests by composition with the inclusions of the regular
band and of the closed interval, respectively. `TauCeti.prodIccBandBoundaryDiffeomorph`
identifies the boundary manifold with `Y ⊕ Y`, with the lower face on the left.
-/

public section

noncomputable section

open Module Set
open scoped Manifold ContDiff Topology Fact.Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) [J.Boundaryless] [FiniteDimensional ℝ E]
  (Y : Type*) [TopologicalSpace Y] [ChartedSpace H Y] {n : ℕ} (hn : finrank ℝ E = n)
  (a b : ℝ) [hab : Fact (a < b)] {k : ℕ∞ω}

/-- The half-space atlas on `Y × [a,b]` transported from the regular band of `Prod.snd`.
Use as a local instance alongside the usual product atlas. -/
@[instance_reducible]
def prodIccBandChartedSpace : ChartedSpace (EuclideanHalfSpace (n + 1)) (Y × Icc a b) :=
  letI := scalarRegularBandChartedSpace (M := Y × ℝ) (n := n)
    (contMDiff_snd (I := J) (J := 𝓘(ℝ))) (by rw [finrank_prod, finrank_self, hn])
    (isRegularValue_iff.mpr fun p _ ↦ isRegularPoint_snd p)
    (isRegularValue_iff.mpr fun p _ ↦ isRegularPoint_snd p) hab.out
  (Homeomorph.Set.preimageSnd (X := Y) (Icc a b)).symm.pullbackChartedSpace

/-- The half-space atlas is the pullback of the regular-band atlas by the map
`(y, t) ↦ ⟨(y, ↑t), t.property⟩`. -/
theorem prodIccBandChartedSpace_eq :
    letI := scalarRegularBandChartedSpace (M := Y × ℝ) (n := n)
      (contMDiff_snd (I := J) (J := 𝓘(ℝ))) (by rw [finrank_prod, finrank_self, hn])
      (isRegularValue_iff.mpr fun p _ ↦ isRegularPoint_snd p)
      (isRegularValue_iff.mpr fun p _ ↦ isRegularPoint_snd p) hab.out
    prodIccBandChartedSpace J Y hn a b =
      (Homeomorph.Set.preimageSnd (X := Y) (Icc a b)).symm.pullbackChartedSpace := (rfl)

/-- The product with a closed interval is a manifold with boundary in the transported atlas. -/
theorem isManifold_prodIccBand [IsManifold J k Y] :
    letI := prodIccBandChartedSpace J Y hn a b
    IsManifold (𝓡∂ (n + 1)) k (Y × Icc a b) := by
  by_cases hk : k = 0
  · subst k; infer_instance
  rw [prodIccBandChartedSpace_eq]
  refine (Homeomorph.Set.preimageSnd (X := Y) (Icc a b)).symm.pullback_isManifold
    (𝓡∂ (n + 1)) k (cM := ?_) (manifoldM := ?_)
  exact isManifold_scalarRegularBand (M := Y × ℝ) (n := n) (by rw [finrank_prod, finrank_self, hn])
    (isRegularValue_iff.mpr fun p _ ↦ isRegularPoint_snd p)
    (isRegularValue_iff.mpr fun p _ ↦ isRegularPoint_snd p)
    (ENat.one_le_iff_ne_zero_withTop.mpr hk) (contMDiff_snd (I := J) (J := 𝓘(ℝ))) hab.out

/-- The identity identifies the transported half-space atlas with Mathlib's product structure. -/
def prodIccBandDiffeomorph [IsManifold J k Y] :
    letI := prodIccBandChartedSpace J Y hn a b
    (Y × Icc a b) ≃ₘ^k⟮𝓡∂ (n + 1), J.prod (𝓡∂ 1)⟯ Y × Icc a b := by
  have hd : finrank ℝ (E × ℝ) = n + 1 := by rw [finrank_prod, finrank_self, hn]
  have hr (t : ℝ) : IsRegularValue (J.prod 𝓘(ℝ)) 𝓘(ℝ) (Prod.snd : Y × ℝ → ℝ) t :=
    isRegularValue_iff.mpr fun p _ ↦ isRegularPoint_snd p
  letI := scalarRegularBandChartedSpace contMDiff_snd hd (hr a) (hr b) hab.out
  let e := Homeomorph.Set.preimageSnd (X := Y) (Icc a b)
  letI := prodIccBandChartedSpace J Y hn a b
  refine { Equiv.refl _ with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · by_cases hk : k = 0
    · subst k; exact contMDiff_zero_iff.mpr continuous_id
    have hv := (contMDiff_subtypeVal_scalarRegularBand hd (hr a) (hr b)
      (ENat.one_le_iff_ne_zero_withTop.mpr hk) contMDiff_snd hab.out).comp
        (e.symm.pullbackDiffeomorph (𝓡∂ (n + 1)) k).contMDiff
    rw [Homeomorph.coe_pullbackDiffeomorph] at hv
    exact hv.fst.prodMk (contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨continuous_snd, hv.snd⟩)
  · by_cases hk : k = 0
    · subst k; exact contMDiff_zero_iff.mpr continuous_id
    have hu : ContMDiff (J.prod (𝓡∂ 1)) (𝓡∂ (n + 1)) k e.symm := by
      apply contMDiffOn_univ.mp
      apply (contMDiffOn_subtypeVal_comp_scalarRegularBand_iff hd (hr a) (hr b)
        (ENat.one_le_iff_ne_zero_withTop.mpr hk) contMDiff_snd hab.out le_rfl).mp
      exact (contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).contMDiffOn
    have h := (e.symm.pullbackDiffeomorph (𝓡∂ (n + 1)) k).symm.contMDiff.comp hu
    rw [Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.symm_symm] at h
    exact h.congr fun x ↦ (e.apply_symm_apply x).symm

@[simp]
theorem prodIccBandDiffeomorph_apply [IsManifold J k Y] (x : Y × Icc a b) :
    prodIccBandDiffeomorph J Y hn a b (k := k) x = x := (rfl)

@[simp]
theorem prodIccBandDiffeomorph_symm_apply [IsManifold J k Y] (x : Y × Icc a b) :
    letI := prodIccBandChartedSpace J Y hn a b
    (prodIccBandDiffeomorph J Y hn a b (k := k)).symm x = x := (rfl)

/-- The two ends form the whole boundary for the transported half-space atlas, even
without differentiability assumptions on `Y`. -/
theorem boundary_prodIccBand :
    letI := prodIccBandChartedSpace J Y hn a b
    (𝓡∂ (n + 1)).boundary (Y × Icc a b) = univ ×ˢ ({⊥, ⊤} : Set (Icc a b)) := by
  let := prodIccBandChartedSpace J Y hn a b
  -- Topological invariance also covers `k = 0`, when `Diffeomorph.preimage_boundary`
  -- is unavailable.
  refine Eq.trans ?_ (boundary_product (M := Y) J)
  ext x
  exact (OpenPartialHomeomorph.refl _).isBoundaryPoint_iff (𝓡∂ (n + 1)) (J.prod (𝓡∂ 1))
    (by rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hn])
    (x := x) (mem_univ _)

section Boundary

variable [IsManifold J k Y]

/-- The two copies of `Y` parametrizing the boundary of the cylinder, lower end first.
The target carries the induced boundary atlas, not an atlas transported from the sum. -/
def prodIccBandBoundaryDiffeomorph :
    letI := prodIccBandChartedSpace J Y hn a b
    (Y ⊕ Y) ≃ₘ^k⟮J, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary (Y × Icc a b)) := by
  letI := prodIccBandChartedSpace J Y hn a b
  haveI := isManifold_prodIccBand J Y hn a b (k := k)
  have hb (x : Y × Icc a b) : x ∈ (𝓡∂ (n + 1)).boundary (Y × Icc a b) ↔
      x.2 = ⊥ ∨ x.2 = ⊤ := by simp [boundary_prodIccBand J Y hn a b]
  have hne : (⊤ : Icc a b) ≠ ⊥ := fun h ↦ hab.out.ne' (congrArg Subtype.val h)
  let D := prodIccBandDiffeomorph J Y hn a b (k := k)
  refine { toFun := Sum.elim (fun y ↦ ⟨(y, ⊥), (hb _).mpr (.inl rfl)⟩)
              (fun y ↦ ⟨(y, ⊤), (hb _).mpr (.inr rfl)⟩)
           invFun := fun x ↦ if x.val.2 = ⊥ then .inl x.val.1 else .inr x.val.1
           left_inv := ?_, right_inv := ?_, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · rintro (y | y) <;> simp [hne]
  · rintro ⟨⟨y, t⟩, ht⟩
    have ht' : t = ⊥ ∨ t = ⊤ := (hb _).mp ht
    rcases ht' with rfl | rfl <;> simp [hne]
  · have hs (t : Icc a b) : ContMDiff J (𝓡∂ (n + 1)) k (fun y : Y ↦ (y, t)) :=
      (D.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).congr
        fun y ↦ (prodIccBandDiffeomorph_symm_apply J Y hn a b (k := k) (y, t)).symm
    exact (contMDiff_iff_comp_subtypeVal_boundary.mpr (hs ⊥)).sumElim
      (contMDiff_iff_comp_subtypeVal_boundary.mpr (hs ⊤))
  · have hf : ContMDiff (𝓡∂ (n + 1)) J k (@Prod.fst Y (Icc a b)) :=
      D.contMDiff.fst.congr fun x ↦ (congrArg Prod.fst
        (prodIccBandDiffeomorph_apply J Y hn a b (k := k) x)).symm
    intro x
    rcases (hb _).mp x.property with h | h
    · refine (ContMDiff.inl.comp hf.comp_subtypeVal_boundary).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_subtypeVal.snd.continuousAt.eventually_ne
        (h ▸ Ne.symm hne : x.val.2 ≠ ⊤))] with z hz
      exact ite_eq_left (((hb _).mp z.property).resolve_right hz)
    · refine (ContMDiff.inr.comp hf.comp_subtypeVal_boundary).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_subtypeVal.snd.continuousAt.eventually_ne
        (h ▸ hne : x.val.2 ≠ ⊥))] with z hz
      exact ite_eq_right hz

/-- The left summand is the lower face, at height `a`. -/
@[simp]
theorem coe_prodIccBandBoundaryDiffeomorph_inl (y : Y) :
    (prodIccBandBoundaryDiffeomorph J Y hn a b (k := k) (.inl y)).val = (y, ⊥) := (rfl)

/-- The right summand is the upper face, at height `b`. -/
@[simp]
theorem coe_prodIccBandBoundaryDiffeomorph_inr (y : Y) :
    (prodIccBandBoundaryDiffeomorph J Y hn a b (k := k) (.inr y)).val = (y, ⊤) := (rfl)

/-- The inverse sends a boundary point to the summand specified by its height. -/
@[simp]
theorem prodIccBandBoundaryDiffeomorph_symm_apply :
    letI := prodIccBandChartedSpace J Y hn a b
    ∀ x : (𝓡∂ (n + 1)).boundary (Y × Icc a b),
      (prodIccBandBoundaryDiffeomorph J Y hn a b (k := k)).symm x =
        if x.val.2 = ⊥ then .inl x.val.1 else .inr x.val.1 := by
  intro x
  rfl

end Boundary

end TauCeti
