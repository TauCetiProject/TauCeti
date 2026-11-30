/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.TopCat.ToSSet
import TauCeti.Topology.EMetricSpace.Lipschitz.Compact
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Homotopies of Lipschitz singular chains

A Lipschitz homotopy of maps restricts the native simplicial homotopy of singular sets to the
Lipschitz subcomplexes. The simplicial cylinder uses the affine time coordinate of each
simplex of `Δ[1]`, so the resulting prism simplices retain Euclidean Lipschitz bounds.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Convexity MonoidalCategory Set
open scoped Simplicial NNReal
open WithLp

universe u

namespace TopCat

open TauCeti.TopCat TauCeti.Convexity.StdSimplex

/-- The affine time coordinate of any simplicial interval simplex is Euclidean Lipschitz. -/
private theorem lipschitzWeights_time {n : ℕ} (α : (Δ[1] : SSet.{u}) _⦋n⦌) :
    LipschitzWeights (fun w ↦ TopCat.I.homeomorph
      (TopCat.I.toSSetObjEquiv _ (SSet.stdSimplex.toSSetObjI.app (.op ⦋n⦌) α) w)) := by
  obtain ⟨K, hK⟩ := lipschitzWeights_map (SSet.stdSimplex.objEquiv α)
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  refine lipschitzWeights_iff.2 ⟨‖p‖₊ * K, lipschitzWithWeights_iff.2 fun x y ↦ ?_⟩
  simp only [Subtype.edist_eq, SSet.stdSimplex.coe_homeomorph_toSSetObjEquiv_toSSetObjI_app,
    ENNReal.coe_mul, mul_assoc]
  let v (w : StdSimplex ℝ (Fin (n + 1))) :=
    toLp 2 (⇑(w.map (SSet.stdSimplex.objEquiv α)).weights)
  refine (p.lipschitzWith (v x) (v y)).trans ?_
  gcongr
  exact hK x y

variable {Y Z : Type u} [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]
  {f g : of Y ⟶ of Z}

private theorem lipschitzWeights_homotopy {n : ℕ} (H : TopCat.Homotopy f g) {K : ℝ≥0}
    (σ : (toSSet.obj (of Y)) _⦋n⦌)
    (hH : LipschitzOnWith K H (univ ×ˢ range ((of Y).toSSetObjEquiv _ σ)))
    (hσ : LipschitzWeights ((of Y).toSSetObjEquiv _ σ))
    (α : (Δ[1] : SSet.{u}) _⦋n⦌) :
    LipschitzWeights ((of Z).toSSetObjEquiv _
      (H.toSSet.h.app (.op ⦋n⦌) (σ, α))) := by
  have hformula (w : StdSimplex ℝ (Fin (n + 1))) :
      (of Z).toSSetObjEquiv _ (H.toSSet.h.app (.op ⦋n⦌) (σ, α)) w =
        H (TopCat.I.homeomorph
          (TopCat.I.toSSetObjEquiv _ (SSet.stdSimplex.toSSetObjI.app (.op ⦋n⦌) α) w),
          (of Y).toSSetObjEquiv _ σ w) := by
    let t := SSet.stdSimplex.toSSetObjI.app (.op ⦋n⦌) α
    let τ := (Functor.LaxMonoidal.μ TopCat.toSSet (of Y) TopCat.I).app (.op ⦋n⦌) (σ, t)
    -- The three components of the native singular homotopy act degreewise.
    change (of Z).toSSetObjEquiv _ ((TopCat.toSSet.map H.h).app _ τ) w = _
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply]
    exact (congrArg (fun p : ↑(of Y ⊗ TopCat.I) ↦ H.h p)
      (TopCat.toSSetObjEquiv_μ_apply σ t w)).trans (H.h_hom_apply _)
  obtain ⟨A, hA⟩ := lipschitzWeights_iff.1 (lipschitzWeights_time α)
  obtain ⟨B, hB⟩ := lipschitzWeights_iff.1 hσ
  refine lipschitzWeights_iff.2 ⟨K * max A B, lipschitzWithWeights_iff.2 fun x y ↦ ?_⟩
  rw [hformula, hformula, ENNReal.coe_mul, mul_assoc]
  refine (hH ⟨mem_univ _, mem_range_self x⟩ ⟨mem_univ _, mem_range_self y⟩).trans ?_
  gcongr
  rw [Prod.edist_eq, max_le_iff]
  exact ⟨(TauCeti.edist_le_mul_of_lipschitzWithWeights hA x y).trans (by
    gcongr
    exact le_max_left A B),
    (TauCeti.edist_le_mul_of_lipschitzWithWeights hB x y).trans (by
      gcongr
      exact le_max_right A B)⟩

section

variable {Kf Kg : ℝ≥0} {f₀ f₁ : Y → Z}
  {hf₀ : LipschitzWith Kf f₀} {hf₁ : LipschitzWith Kg f₁}

private def Homotopy.lipschitzSingularSubcomplexHomotopyOfSimplexBounds
    (H : Homotopy (ofHom ⟨f₀, hf₀.continuous⟩) (ofHom ⟨f₁, hf₁.continuous⟩))
    (hH : ∀ n (σ : (TopCat.toSSet.obj (of Y)) _⦋n⦌),
      ∃ K, LipschitzOnWith K H (univ ×ˢ range ((of Y).toSSetObjEquiv _ σ))) :
    SSet.Homotopy (hf₀.lipschitzSingularSubcomplexMap) (hf₁.lipschitzSingularSubcomplexMap) := by
  let L := lipschitzSingularSubcomplex Y
  let M := lipschitzSingularSubcomplex Z
  let h : L.toSSet ⊗ Δ[1] ⟶ TopCat.toSSet.obj (of Z) := (L.ι ▷ Δ[1]) ≫ H.toSSet.h
  have hrange : SSet.Subcomplex.range h ≤ M := by
    rintro ⟨⟨n⟩⟩ _ ⟨⟨σ, α⟩, rfl⟩
    rw [mem_lipschitzSingularSubcomplex_iff]
    -- The inclusion sends the Lipschitz simplex to its underlying singular simplex.
    obtain ⟨K, hK⟩ := hH n σ.val
    exact lipschitzWeights_homotopy H σ.val hK
      ((mem_lipschitzSingularSubcomplex_iff Y σ.val).1 σ.property) α
  let lift := SSet.Subcomplex.lift h hrange
  refine { h := lift, h₀ := ?_, h₁ := ?_, rel := ?_ }
  · apply (cancel_mono M.ι).1
    simp [lift, h, L, M]
  · apply (cancel_mono M.ι).1
    simp [lift, h, L, M]
  · ext _ ⟨⟨_, ⟨⟩⟩, _⟩

/-- Restrict the native simplicial homotopy to the Lipschitz singular subcomplexes. -/
def Homotopy.lipschitzSingularSubcomplexHomotopy
    (H : Homotopy (ofHom ⟨f₀, hf₀.continuous⟩) (ofHom ⟨f₁, hf₁.continuous⟩))
    {K : ℝ≥0} (hH : LipschitzWith K H) :
    SSet.Homotopy (hf₀.lipschitzSingularSubcomplexMap) (hf₁.lipschitzSingularSubcomplexMap) :=
  H.lipschitzSingularSubcomplexHomotopyOfSimplexBounds fun _ _ ↦ ⟨K, hH.lipschitzOnWith⟩

/-- Forgetting Lipschitz bounds gives the restriction of the ordinary singular cylinder. -/
@[reassoc]
theorem Homotopy.lipschitzSingularSubcomplexHomotopy_ι
    (H : Homotopy (ofHom ⟨f₀, hf₀.continuous⟩) (ofHom ⟨f₁, hf₁.continuous⟩))
    {K : ℝ≥0} (hH : LipschitzWith K H) :
    (H.lipschitzSingularSubcomplexHomotopy (hf₀ := hf₀) (hf₁ := hf₁) hH).h ≫
      (lipschitzSingularSubcomplex Z).ι =
      ((lipschitzSingularSubcomplex Y).ι ▷ Δ[1]) ≫ H.toSSet.h := by
  unfold Homotopy.lipschitzSingularSubcomplexHomotopy
    Homotopy.lipschitzSingularSubcomplexHomotopyOfSimplexBounds
  rfl

/-- A Lipschitz homotopy induces a chain homotopy on integral Lipschitz singular chains. -/
def Homotopy.lipschitzSingularChainHomotopy
    (H : Homotopy (ofHom ⟨f₀, hf₀.continuous⟩) (ofHom ⟨f₁, hf₁.continuous⟩))
    {K : ℝ≥0} (hH : LipschitzWith K H) :
    _root_.Homotopy (hf₀.lipschitzSingularChainMap) (hf₁.lipschitzSingularChainMap) := by
  rw [hf₀.lipschitzSingularChainMap_def, hf₁.lipschitzSingularChainMap_def]
  exact (H.lipschitzSingularSubcomplexHomotopy (hf₀ := hf₀) (hf₁ := hf₁) hH).chainComplexMap
    (ModuleCat.of ℤ (ULift.{u} ℤ))

/-- A Lipschitz homotopy preserves the induced map on integral Lipschitz homology. -/
theorem Homotopy.lipschitzSingularHomologyMap_eq_of_lipschitz
    (H : Homotopy (ofHom ⟨f₀, hf₀.continuous⟩) (ofHom ⟨f₁, hf₁.continuous⟩))
    {K : ℝ≥0} (hH : LipschitzWith K H) (n : ℕ) :
    HomologicalComplex.homologyMap (hf₀.lipschitzSingularChainMap) n =
      HomologicalComplex.homologyMap (hf₁.lipschitzSingularChainMap) n :=
  (H.lipschitzSingularChainHomotopy (hf₀ := hf₀) (hf₁ := hf₁) hH).homologyMap_eq n

end

section LocallyLipschitz

variable {X Y : Type u} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
  {Kf Kg : ℝ≥0} {f₀ f₁ : X → Y}
  {hf₀ : LipschitzWith Kf f₀} {hf₁ : LipschitzWith Kg f₁}

/-- A locally Lipschitz homotopy between Lipschitz maps restricts to the native Lipschitz
singular subcomplexes. For each simplex it suffices to control the homotopy on the compact
preconnected product of its range and the time interval. -/
def Homotopy.lipschitzSingularSubcomplexHomotopyOfLocallyLipschitz
    (H : Homotopy (ofHom ⟨f₀, hf₀.continuous⟩) (ofHom ⟨f₁, hf₁.continuous⟩))
    (hH : LocallyLipschitz H) :
    SSet.Homotopy (hf₀.lipschitzSingularSubcomplexMap) (hf₁.lipschitzSingularSubcomplexMap) :=
  H.lipschitzSingularSubcomplexHomotopyOfSimplexBounds fun _ σ ↦ by
    let s := (of X).toSSetObjEquiv _ σ
    exact hH.locallyLipschitzOn.exists_lipschitzOnWith_of_compact_isPreconnected
      (isCompact_univ.prod (isCompact_range s.continuous))
      (isPreconnected_univ.prod (isPreconnected_range s.continuous))

/-- A locally Lipschitz homotopy between Lipschitz maps induces a chain homotopy. -/
def Homotopy.lipschitzSingularChainHomotopyOfLocallyLipschitz
    (H : Homotopy (ofHom ⟨f₀, hf₀.continuous⟩) (ofHom ⟨f₁, hf₁.continuous⟩))
    (hH : LocallyLipschitz H) :
    _root_.Homotopy (hf₀.lipschitzSingularChainMap) (hf₁.lipschitzSingularChainMap) := by
  rw [hf₀.lipschitzSingularChainMap_def, hf₁.lipschitzSingularChainMap_def]
  exact (H.lipschitzSingularSubcomplexHomotopyOfLocallyLipschitz
    (hf₀ := hf₀) (hf₁ := hf₁) hH).chainComplexMap (ModuleCat.of ℤ (ULift.{u} ℤ))

/-- A locally Lipschitz homotopy preserves the induced map on integral Lipschitz homology. -/
theorem Homotopy.lipschitzSingularHomologyMap_eq
    (H : Homotopy (ofHom ⟨f₀, hf₀.continuous⟩) (ofHom ⟨f₁, hf₁.continuous⟩))
    (hH : LocallyLipschitz H) (n : ℕ) :
    HomologicalComplex.homologyMap (hf₀.lipschitzSingularChainMap) n =
      HomologicalComplex.homologyMap (hf₁.lipschitzSingularChainMap) n :=
  (H.lipschitzSingularChainHomotopyOfLocallyLipschitz
    (hf₀ := hf₀) (hf₁ := hf₁) hH).homologyMap_eq n

end LocallyLipschitz

end TopCat
