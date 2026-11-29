/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.AffineChain
public import TauCeti.Analysis.Distribution.Flat.Simplex.Boundary

/-!
# Currents of affine chains in a coordinate simplex

An affine vertex tuple determines a map from the source coordinate simplex to the target
coordinate simplex. Integrating each affine simplex gives the Euclidean current of the
affine chain. The boundary formula agrees with the alternating deletion of its vertices.

## References

* H. Federer, *Geometric Measure Theory*, §§4.1.8 and 4.1.14.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18, for simplex orientations.
-/

public section

noncomputable section

open Convexity Distribution Filter Set TestFunction TopologicalSpace
open scoped Distributions NNReal Topology

namespace TauCeti.AffineChain

variable {k m : ℕ}

local notation "D[" p "]" => EuclideanSpace ℝ (Fin p)
local notation "B[" p "]" => StdSimplex ℝ (Fin (p + 1))
local notation "V[" p ", " q "]" => (Fin (p + 1) → B[q])
local notation "C[" p ", " q "]" => (V[p, q] →₀ ℤ)
local notation "Cur[" p ", " q "]" =>
  (𝓓((⊤ : Opens (D[q])), D[q] [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] ℝ)

/-- The current associated with an affine vertex tuple is its oriented simplex pushforward. -/
def vertexCurrent (v : V[k, m]) : Cur[k, m] :=
  lipschitzPushforward (simplexCurrent k ⊤) (coordinateAffineMap v)

/-- Unfold an affine simplex current to the pushforward of the standard oriented simplex. -/
theorem vertexCurrent_def (v : V[k, m]) :
    vertexCurrent v = lipschitzPushforward (simplexCurrent k ⊤) (coordinateAffineMap v) :=
  (rfl)

/-- Evaluation of an affine chain of barycentric vertices in the ambient coordinate space. -/
def coordinateCurrent (k m : ℕ) : C[k, m] →+ Cur[k, m] :=
  Finsupp.liftAddHom fun v ↦ zmultiplesHom _ (vertexCurrent v)

/-- The current of one affine simplex with integral coefficient. -/
@[simp]
theorem coordinateCurrent_single (v : V[k, m]) (a : ℤ) :
    coordinateCurrent k m (Finsupp.single v a) = a • vertexCurrent v := by
  rw [coordinateCurrent, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]

/-- Each affine simplex current is normal. -/
theorem isNormal_vertexCurrent (v : V[k, m]) : IsNormal (vertexCurrent v) := by
  rw [vertexCurrent_def]
  obtain ⟨L, hL⟩ := exists_lipschitzWith_coordinateAffineMap v
  exact isNormal_lipschitzPushforward (isNormal_simplexCurrent k ⊤)
    (isCompact_dsupport_simplexCurrent k) (by simp)
    hL.lipschitzOnWith univ_mem

/-- An affine simplex current is supported in the target coordinate simplex. -/
theorem dsupport_vertexCurrent_subset (v : V[k, m]) :
    dsupport (vertexCurrent v) ⊆ fullSimplex m := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_coordinateAffineMap v
  exact (dsupport_lipschitzPushforward_subset (isNormal_simplexCurrent k ⊤)
    (isCompact_dsupport_simplexCurrent k) (by simp)
    hL.lipschitzOnWith univ_mem).trans
      (image_subset_iff.2 ((mapsTo_coordinateAffineMap v).mono
        (dsupport_simplexCurrent_subset _) subset_rfl))

/-- An affine simplex current has compact support. -/
theorem isCompact_dsupport_vertexCurrent (v : V[k, m]) : IsCompact (dsupport (vertexCurrent v)) :=
  (isCompact_fullSimplex m).of_isClosed_subset isClosed_dsupport (dsupport_vertexCurrent_subset v)

/-- Pushing an affine simplex current along a map Lipschitz on the target coordinate simplex
composes its coordinate parametrization. -/
theorem lipschitzPushforward_vertexCurrent {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Opens F} {f : D[m] → F} {K : ℝ≥0}
    (v : V[k, m]) (hf : LipschitzOnWith K f (fullSimplex m)) :
    (lipschitzPushforward (vertexCurrent v) f : 𝓓(Ω, F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      lipschitzPushforward (simplexCurrent k ⊤) (f ∘ coordinateAffineMap v) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_finite_dimension
  obtain ⟨L, hL⟩ := exists_lipschitzWith_coordinateAffineMap v
  rw [lipschitzPushforward_congr (hfg.mono (dsupport_vertexCurrent_subset v)), vertexCurrent_def,
    lipschitzPushforward_lipschitzPushforward (isNormal_simplexCurrent k ⊤)
      (isCompact_dsupport_simplexCurrent k) (by simp)
      hL.lipschitzOnWith univ_mem (by simp) hg.lipschitzOnWith univ_mem]
  apply lipschitzPushforward_congr
  intro t ht
  exact (hfg (mapsTo_coordinateAffineMap v (dsupport_simplexCurrent_subset _ ht))).symm

/-- An affine chain current is normal. -/
theorem isNormal_coordinateCurrent (c : C[k, m]) : IsNormal (coordinateCurrent k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simpa only [map_add] using hc.add hd
  | single v a =>
    rw [coordinateCurrent_single, ← Int.cast_smul_eq_zsmul ℝ]
    exact (isNormal_vertexCurrent v).smul (a : ℝ)

/-- Every affine chain current is supported in the target coordinate simplex. -/
theorem dsupport_coordinateCurrent_subset (c : C[k, m]) :
    dsupport (coordinateCurrent k m c) ⊆ fullSimplex m := by
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, FunLike.coe_zero, dsupport_zero]
    exact empty_subset _
  | add c d hc hd =>
    rw [map_add]
    exact (dsupport_add_subset _ _).trans (union_subset hc hd)
  | single v a =>
    rw [coordinateCurrent_single, FunLike.coe_smul]
    exact (dsupport_smul_subset _ _).trans (dsupport_vertexCurrent_subset v)

/-- Every affine chain current has compact support. -/
theorem isCompact_dsupport_coordinateCurrent (c : C[k, m]) :
    IsCompact (dsupport (coordinateCurrent k m c)) :=
  (isCompact_fullSimplex m).of_isClosed_subset isClosed_dsupport
    (dsupport_coordinateCurrent_subset c)

/-- The boundary of an affine simplex current is its signed face current. -/
theorem vertexCurrent_comp_extDerivCLM (v : V[k + 1, m]) :
    vertexCurrent v ∘L extDerivCLM =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) • vertexCurrent (v ∘ i.succAbove) := by
  simp only [vertexCurrent_def]
  obtain ⟨L, hL⟩ := exists_lipschitzWith_coordinateAffineMap v
  rw [lipschitzPushforward_simplexCurrent_comp_extDerivCLM hL.lipschitzOnWith]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((_ : ℝ) • ·) ?_
  exact (lipschitzPushforward_congr
    ((coordinateAffineMap_face v i).mono (dsupport_simplexCurrent_subset _))).symm

/-- Affine chain evaluation commutes with the alternating simplicial boundary. -/
theorem coordinateCurrent_comp_extDerivCLM (c : C[k + 1, m]) :
    coordinateCurrent (k + 1) m c ∘L extDerivCLM =
      coordinateCurrent k m (boundary B[m] k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, ContinuousLinearMap.add_comp, hc, hd]
  | single v a =>
    rw [coordinateCurrent_single, ContinuousLinearMap.smul_comp, vertexCurrent_comp_extDerivCLM,
      boundary_single, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coordinateCurrent_single, mul_zsmul, ← Int.cast_smul_eq_zsmul ℝ ((-1 : ℤ) ^ (i : ℕ)),
      Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Pushing an affine chain forward by an affine simplex map agrees with mapping its vertices. -/
theorem coordinateCurrent_map {l : ℕ} (v : V[m, l]) (c : C[k, m]) :
    coordinateCurrent k l (map (StdSimplex.affineMapMk v) k c) =
      lipschitzPushforward (coordinateCurrent k m c) (coordinateAffineMap v) := by
  obtain ⟨L, hv⟩ := exists_lipschitzWith_coordinateAffineMap v
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add, hc, hd]
    exact (lipschitzPushforward_add (isNormal_coordinateCurrent c) (isNormal_coordinateCurrent d)
      (isCompact_dsupport_coordinateCurrent c) (isCompact_dsupport_coordinateCurrent d)
      (by simp) (by simp)
      hv.lipschitzOnWith univ_mem univ_mem).symm
  | single w a =>
    simp only [map_single, coordinateCurrent_single]
    simp_rw [← Int.cast_smul_eq_zsmul ℝ a, lipschitzPushforward_smul]
    congr 1
    rw [lipschitzPushforward_vertexCurrent w hv.lipschitzOnWith, vertexCurrent_def]
    exact lipschitzPushforward_congr
      ((coordinateAffineMap_comp v w).mono (dsupport_simplexCurrent_subset _))

/-- Evaluating the universal affine simplex gives the standard oriented simplex current. -/
theorem coordinateCurrent_simplex (k : ℕ) : coordinateCurrent k k (simplex k) =
    (simplexCurrent k ⊤ : Cur[k, k]) := by
  rw [simplex_def, coordinateCurrent_single, one_zsmul, vertexCurrent_def,
    lipschitzPushforward_congr (coordinateAffineMap_single_eqOn_id.mono
      (dsupport_simplexCurrent_subset _))]
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := (⊤ : Opens (D[k]))) (n := ⊤) (isCompact_dsupport_simplexCurrent k) (by simp)
  rw [lipschitzPushforward_eq_comp_cutoffPullbackCLM (isNormal_simplexCurrent k ⊤) hχ contDiffOn_id]
  ext η
  rw [ContinuousLinearMap.comp_apply]
  apply map_eq_map_of_eventuallyEq
  filter_upwards [hχ] with t ht
  simp only [cutoffPullbackCLM_apply, id_eq, fderiv_id, ht, one_smul]
  ext v
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

end TauCeti.AffineChain
