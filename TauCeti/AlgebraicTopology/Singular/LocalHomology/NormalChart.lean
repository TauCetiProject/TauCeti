/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.AlgebraicTopology.Singular.ProdThomPair
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.OpenPartialHomeomorph.Ball

/-!
# The product Thom pair in a normal chart

A chart flattening a support onto the zero-normal plane identifies its chart ball,
relative to the complement of the support, with the product Thom pair when the
coordinate ball has positive radius, lies in the chart target, and is centred on the
zero-normal plane. The identification uses radial compression into the coordinate ball
and the inverse chart. Relative singular homology of the chart ball is then identified
with that of the normal fibre by contracting the tangential vector-space factor. The two
comparison maps are characterized by the radial chart and the fibre projection/inclusion;
this does not yet compare orientation generators or prove ambient purity.

## References

* Adapted from [HodgeConjecture, FlattenedSupport](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/FlattenedSupport.lean).
* The local straight-line comparison is adapted from
  [ComplexClassDifferentiableInvariance](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/ComplexClassDifferentiableInvariance.lean).
-/

public section

noncomputable section

open CategoryTheory Set Metric

universe u

namespace OpenPartialHomeomorph

variable {M E F : Type u} [TopologicalSpace M]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  (e : OpenPartialHomeomorph M (E × F)) {b : M} {r : ℝ}
  (hr : 0 < r) (hball : ball (e b) r ⊆ e.target)

/-- If a chart sends the support within the chart ball to the zero-normal plane and its centre
lies in that plane, radial compression followed by the inverse chart identifies the product
Thom pair with the chart ball relative to the complement of the support. -/
def chartBallProdThomPairIso {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) :
    TauCeti.prodThomPair E F ≅ TopPair.interPair (X := TopCat.of M) (e.chartBall b r) Sᶜ :=
  TopPair.ofSubsetIso (chartBallRadialHomeomorph e hr hball) fun v ↦ by
    have hcoord := hS _ (chartBallRadialHomeomorph e hr hball v).property
    rw [chartBallRadialHomeomorph_coordinates, univBall_apply hr, vadd_eq_add] at hcoord
    have hscalar : r / Real.sqrt (1 + ‖v‖ ^ 2) ≠ 0 := by positivity
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, hcoord, Prod.snd_add, hzero,
      add_zero]
    -- Scalar multiplication on the product acts coordinatewise.
    change v.2 ≠ 0 ↔ (r / Real.sqrt (1 + ‖v‖ ^ 2)) • v.2 ≠ 0
    simp [hscalar]

/-- On the ambient space the Thom pair isomorphism is radial compression followed by the
inverse chart. -/
@[simp] lemma chartBallProdThomPairIso_hom_fst_apply {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (v : E × F) :
    (show e.chartBall b r from
      TopPair.Hom.fst (chartBallProdThomPairIso e hr hball hzero hS).hom v).val =
      e.symm (univBall (e b) r v) := by
  unfold chartBallProdThomPairIso
  rw [TopPair.ofSubsetIso_hom]
  -- The domain and codomain are bundled topological spaces; `erw` sees through these wrappers.
  erw [TopPair.ofSubsetMap_fst_apply]
  exact coe_chartBallRadialHomeomorph_apply e hr hball v

section Homology

universe v w

variable {C : Type v} [CategoryTheory.Category.{w} C]
  [CategoryTheory.Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C]
  (R : C)

/-- The relative homology of a flattened chart ball is the local homology of its normal
fibre. This contracts the tangential vector space after applying the inverse radial chart;
it does not identify a chosen generator with the complex orientation. -/
def chartBallNormalSingularHomologyIso {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (n : ℕ) :
    (TopPair.interPair (X := TopCat.of M) (e.chartBall b r) Sᶜ).singularHomology R n ≅
      (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularHomology R n :=
  TopPair.singularHomologyMapIso R (chartBallProdThomPairIso e hr hball hzero hS).symm n ≪≫
    TauCeti.prodThomPairSndSingularHomologyIso F R (0 : E) n

/-- The forward comparison is induced by inverse radial chart coordinates followed by
normal projection. -/
@[simp] lemma chartBallNormalSingularHomologyIso_hom {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (n : ℕ) :
    (chartBallNormalSingularHomologyIso e hr hball R hzero hS n).hom =
      TopPair.singularHomologyMap
        ((chartBallProdThomPairIso e hr hball hzero hS).inv ≫
          TauCeti.prodThomPairSnd E F) R n := by
  simp only [chartBallNormalSingularHomologyIso, Iso.trans_hom,
    TopPair.singularHomologyMapIso_hom, Iso.symm_hom,
    TauCeti.prodThomPairSndSingularHomologyIso_hom, TopPair.singularHomologyMap_comp]

/-- The inverse comparison is induced by inclusion of the normal fibre over zero followed
by the radial chart. -/
@[simp] lemma chartBallNormalSingularHomologyIso_inv {S : Set M} (hzero : (e b).2 = 0)
    (hS : ∀ x ∈ e.chartBall b r, x ∈ S ↔ (e x).2 = 0) (n : ℕ) :
    (chartBallNormalSingularHomologyIso e hr hball R hzero hS n).inv =
      TopPair.singularHomologyMap
        (TauCeti.prodThomPairFiberMap F (0 : E) ≫
          (chartBallProdThomPairIso e hr hball hzero hS).hom) R n := by
  simp only [chartBallNormalSingularHomologyIso, Iso.trans_inv,
    TopPair.singularHomologyMapIso_inv, Iso.symm_inv,
    TauCeti.prodThomPairSndSingularHomologyIso_inv, TopPair.singularHomologyMap_comp]

end Homology

end OpenPartialHomeomorph

open Filter Asymptotics
open scoped Topology

namespace ContinuousLinearMap

variable {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a zero with injective derivative, the straight line from the derivative to the map
avoids zero on a punctured open neighborhood. -/
theorem exists_open_linearization_ne_zero {f : E → F} (f' : E →L[ℝ] F)
    (hf0 : f 0 = 0) (hf' : HasFDerivAt f f' 0) (hinj : Function.Injective f') :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧ ∀ (t : unitInterval) (z : E),
      z ∈ U → z ≠ 0 → f' z + (t : ℝ) • (f z - f' z) ≠ 0 := by
  obtain ⟨K, hKpos, hK⟩ := f'.toLinearMap.injective_iff_antilipschitz.mp hinj
  let ε : ℝ := ((K : ℝ) * 2)⁻¹
  have hKpos' : 0 < (K : ℝ) := by exact_mod_cast hKpos
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have herr : ∀ᶠ z in 𝓝 0, ‖f z - f 0 - f' (z - 0)‖ ≤ ε * ‖z - 0‖ :=
    (isLittleO_iff.1 hf'.isLittleO) hε
  rw [hf0] at herr
  simp only [sub_zero] at herr
  obtain ⟨U, hUsub, hUopen, h0U⟩ := _root_.mem_nhds_iff.mp herr
  refine ⟨U, hUopen, h0U, ?_⟩
  intro t z hzU hz
  have herr_z : ‖f z - f' z‖ ≤ ε * ‖z‖ := hUsub hzU
  have hbound : ‖z‖ ≤ (K : ℝ) * ‖f' z‖ := by
    have h_apply (x : E) : f'.toLinearMap x = f' x := rfl
    simpa only [dist_eq_norm, h_apply, sub_zero, map_zero] using hK.le_mul_dist z 0
  have hf'z : 0 < ‖f' z‖ := norm_pos_iff.mpr (by simpa only [map_zero] using hinj.ne hz)
  have herr_lt : ‖f z - f' z‖ < ‖f' z‖ := by
    calc
      ‖f z - f' z‖ ≤ ε * ‖z‖ := herr_z
      _ ≤ ε * ((K : ℝ) * ‖f' z‖) := mul_le_mul_of_nonneg_left hbound hε.le
      _ = (1 / 2 : ℝ) * ‖f' z‖ := by
        rw [show ε * ((K : ℝ) * ‖f' z‖) = (ε * (K : ℝ)) * ‖f' z‖ by ring]
        congr 1
        dsimp [ε]
        field_simp [hKpos'.ne']
      _ < ‖f' z‖ := by linarith
  intro hzero
  have heq : f' z = -((t : ℝ) • (f z - f' z)) := eq_neg_iff_add_eq_zero.mpr hzero
  have ht : ‖(t : ℝ)‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg t.property.1] using t.property.2
  have hle : ‖f' z‖ ≤ ‖f z - f' z‖ := by
    calc
      ‖f' z‖ = ‖-((t : ℝ) • (f z - f' z))‖ := congrArg norm heq
      _ = ‖(t : ℝ)‖ * ‖f z - f' z‖ := by rw [norm_neg, norm_smul]
      _ ≤ 1 * ‖f z - f' z‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = _ := one_mul _
  exact (not_lt_of_ge hle) herr_lt

end ContinuousLinearMap

universe v

namespace TopPair

variable {E F : Type v} [TopologicalSpace E] [TopologicalSpace F] [Zero E] [Zero F]

/-- A map on a neighborhood that avoids zero off the origin induces a map of punctured pairs. -/
def puncturedRestrictionMap (U : Set E) (f : E → F) (hf : ContinuousOn f U)
    (h : ∀ z ∈ U, z ≠ 0 → f z ≠ 0) :
    ofSubset (X := TopCat.of U) {z : U | z.val ≠ 0} ⟶
      ofSubset (X := TopCat.of F) ({0}ᶜ : Set F) :=
  ofSubsetMap (TopCat.ofHom ⟨fun z : U ↦ f z.val, hf.domRestrict⟩)
    (fun z hz ↦ h z.val z.property hz)

end TopPair

namespace TopPair

variable {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The straight line between a linear map and a continuous map defines a homotopy of
punctured pairs wherever the line avoids zero away from the origin. -/
def linearizationPairHomotopy (U : Set E) (g : E →L[ℝ] F) (f : E → F)
    (hf : ContinuousOn f U)
    (hline : ∀ (t : unitInterval) (z : E), z ∈ U → z ≠ 0 →
      g z + (t : ℝ) • (f z - g z) ≠ 0) :
    Homotopy (puncturedRestrictionMap U g g.continuous.continuousOn
      (fun z hz hz0 ↦ by simpa using hline 0 z hz hz0))
      (puncturedRestrictionMap U f hf (fun z hz hz0 ↦ by simpa using hline 1 z hz hz0)) := by
  let g₀ : TopCat.of U ⟶ TopCat.of F :=
    TopCat.ofHom ⟨fun z : U ↦ g z.val, g.continuous.comp continuous_subtypeVal⟩
  let g₁ : TopCat.of U ⟶ TopCat.of F :=
    TopCat.ofHom ⟨fun z : U ↦ f z.val, hf.domRestrict⟩
  let H : g₀.hom.Homotopy g₁.hom :=
    { toFun := fun tx ↦ g tx.2.val + (tx.1 : ℝ) • (f tx.2.val - g tx.2.val)
      continuous_toFun := by
        have hg : Continuous (fun tx : unitInterval × U ↦ g tx.2.val) :=
          g.continuous.comp (continuous_subtypeVal.comp continuous_snd)
        have hf' : Continuous (fun tx : unitInterval × U ↦ f tx.2.val) :=
          hf.domRestrict.comp continuous_snd
        exact hg.add ((continuous_subtypeVal.comp continuous_fst).smul (hf'.sub hg))
      map_zero_left := fun z ↦ by
        change g z.val + (0 : ℝ) • (f z.val - g z.val) = g z.val
        simp
      map_one_left := fun z ↦ by
        change g z.val + (1 : ℝ) • (f z.val - g z.val) = f z.val
        simp }
  exact ofSubsetHomotopy H (fun t z hz ↦ hline t z.val z.property hz)

end TopPair
