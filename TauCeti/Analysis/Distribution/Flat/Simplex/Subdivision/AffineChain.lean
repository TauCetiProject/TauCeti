/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.AffineChain
public import TauCeti.Analysis.Distribution.Flat.Simplex.Boundary
import TauCeti.Geometry.Convex.ConvexSpace.Topology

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

/-- The affine coordinate map associated with a vertex tuple in the barycentric simplex. -/
def coordinateAffineMap (v : V[k, m]) : D[k] →ᴬ[ℝ] D[m] :=
  (exists_continuousAffineMap_eq_affineMapMk v).choose

/-- The affine coordinate map restricts to the map of the barycentric simplices given by
the vertex tuple. -/
theorem coordinateAffineMap_apply (v : V[k, m]) (t : fullSimplex k) :
    coordinateAffineMap v t =
      ((fullSimplexEquivStdSimplex m).symm
        (StdSimplex.affineMapMk v (fullSimplexEquivStdSimplex k t))).val := by
  unfold coordinateAffineMap
  exact (exists_continuousAffineMap_eq_affineMapMk v).choose_spec t

/-- The coordinate affine map sends the source simplex into the target simplex. -/
theorem mapsTo_coordinateAffineMap (v : V[k, m]) :
    MapsTo (coordinateAffineMap v) (fullSimplex k) (fullSimplex m) := by
  intro t ht
  rw [coordinateAffineMap_apply v ⟨t, ht⟩]
  exact Subtype.prop _

private theorem coordinateAffineMap_face (v : V[k + 1, m]) (i : Fin (k + 2)) :
    EqOn (coordinateAffineMap (v ∘ i.succAbove))
      (coordinateAffineMap v ∘ simplexMapAmbient i.succAbove) (fullSimplex k) := by
  intro t ht
  let s : fullSimplex k := ⟨t, ht⟩
  have h := mapsTo_simplexMapAmbient i.succAbove ht
  rw [coordinateAffineMap_apply (v ∘ i.succAbove) s, Function.comp_apply,
    coordinateAffineMap_apply v ⟨_, h⟩]
  have heq : (⟨(simplexMapAmbient i.succAbove) t, h⟩ : fullSimplex (k + 1)) =
      simplexFace k i s := Subtype.ext (simplexMapAmbient_succAbove_coe i s)
  rw [heq, fullSimplexEquivStdSimplex_simplexFace]
  congr 2
  simp [StdSimplex.affineMapMk_apply]

/-- The current associated with an affine vertex tuple is its oriented simplex pushforward. -/
def vertexCurrent (v : V[k, m]) : Cur[k, m] :=
  lipschitzPushforward (simplexCurrent k ⊤) (coordinateAffineMap v)

/-- Pushing an affine simplex current along a globally Lipschitz map composes its
coordinate parametrization. -/
theorem lipschitzPushforward_vertexCurrent {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ω : Opens F} {f : D[m] → F} {K : ℝ≥0}
    (v : V[k, m]) (hf : LipschitzWith K f) :
    (lipschitzPushforward (vertexCurrent v) f : 𝓓(Ω, F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      lipschitzPushforward (simplexCurrent k ⊤) (f ∘ coordinateAffineMap v) := by
  unfold vertexCurrent
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L (coordinateAffineMap v) :=
    (coordinateAffineMap v).toAffineMap.lipschitzWith_of_finiteDimensional
  exact lipschitzPushforward_lipschitzPushforward (isNormal_simplexCurrent k ⊤)
    (isCompact_dsupport_simplexCurrent k) (by simp)
    hL.lipschitzOnWith univ_mem (by simp) hf.lipschitzOnWith univ_mem

/-- Evaluation of an affine chain of barycentric vertices in the ambient coordinate space. -/
def coordinateCurrent (k m : ℕ) : C[k, m] →+ Cur[k, m] :=
  Finsupp.liftAddHom fun v ↦ zmultiplesHom _ (vertexCurrent v)

/-- The current of one affine simplex with integral coefficient. -/
@[simp]
theorem coordinateCurrent_single (v : V[k, m]) (a : ℤ) :
    coordinateCurrent k m (Finsupp.single v a) = a • vertexCurrent v := by
  rw [coordinateCurrent, Finsupp.liftAddHom_apply_single]
  rfl

/-- Each affine simplex current is normal. -/
theorem isNormal_vertexCurrent (v : V[k, m]) : IsNormal (vertexCurrent v) := by
  unfold vertexCurrent
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L (coordinateAffineMap v) :=
    (coordinateAffineMap v).toAffineMap.lipschitzWith_of_finiteDimensional
  exact isNormal_lipschitzPushforward (isNormal_simplexCurrent k ⊤)
    (isCompact_dsupport_simplexCurrent k) (by simp)
    hL.lipschitzOnWith univ_mem

/-- An affine simplex current is supported in the target coordinate simplex. -/
theorem dsupport_vertexCurrent_subset (v : V[k, m]) :
    dsupport (vertexCurrent v) ⊆ fullSimplex m := by
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L (coordinateAffineMap v) :=
    (coordinateAffineMap v).toAffineMap.lipschitzWith_of_finiteDimensional
  exact (dsupport_lipschitzPushforward_subset (isNormal_simplexCurrent k ⊤)
    (isCompact_dsupport_simplexCurrent k) (by simp)
    hL.lipschitzOnWith univ_mem).trans
      (image_subset_iff.2 ((mapsTo_coordinateAffineMap v).mono
        (dsupport_simplexCurrent_subset _) subset_rfl))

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

/-- The boundary of an affine simplex current is its signed face current. -/
theorem vertexCurrent_comp_extDerivCLM (v : V[k + 1, m]) :
    vertexCurrent v ∘L extDerivCLM =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) • vertexCurrent (v ∘ i.succAbove) := by
  unfold vertexCurrent
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L (coordinateAffineMap v) :=
    (coordinateAffineMap v).toAffineMap.lipschitzWith_of_finiteDimensional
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

private theorem coordinateAffineMap_comp {l : ℕ} (v : V[m, l]) (w : V[k, m]) :
    EqOn (coordinateAffineMap (StdSimplex.affineMapMk v ∘ w))
      (coordinateAffineMap v ∘ coordinateAffineMap w) (fullSimplex k) := by
  intro t ht
  rw [coordinateAffineMap_apply _ ⟨t, ht⟩, Function.comp_apply,
    coordinateAffineMap_apply v ⟨coordinateAffineMap w t, mapsTo_coordinateAffineMap w ht⟩]
  have hinner : (⟨coordinateAffineMap w t, mapsTo_coordinateAffineMap w ht⟩ : fullSimplex m) =
      (fullSimplexEquivStdSimplex m).symm
        (StdSimplex.affineMapMk w (fullSimplexEquivStdSimplex k ⟨t, ht⟩)) :=
    Subtype.ext (coordinateAffineMap_apply w ⟨t, ht⟩)
  rw [hinner, Homeomorph.apply_symm_apply, ← StdSimplex.comp_affineMapMk]
  rfl

/-- Pushing an affine chain forward by an affine simplex map agrees with mapping its vertices. -/
theorem coordinateCurrent_map {l : ℕ} (v : V[m, l]) (c : C[k, m]) :
    coordinateCurrent k l (map (StdSimplex.affineMapMk v) k c) =
      lipschitzPushforward (coordinateCurrent k m c) (coordinateAffineMap v) := by
  obtain ⟨L, hv⟩ : ∃ L, LipschitzWith L (coordinateAffineMap v) :=
    (coordinateAffineMap v).toAffineMap.lipschitzWith_of_finiteDimensional
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    have hcompact (e : C[k, m]) : IsCompact (dsupport (coordinateCurrent k m e)) :=
      (isCompact_fullSimplex m).of_isClosed_subset isClosed_dsupport
        (dsupport_coordinateCurrent_subset e)
    simp only [map_add, hc, hd]
    exact (lipschitzPushforward_add (isNormal_coordinateCurrent c) (isNormal_coordinateCurrent d)
      (hcompact c) (hcompact d) (by simp) (by simp)
      hv.lipschitzOnWith univ_mem univ_mem).symm
  | single w a =>
    simp only [map_single, coordinateCurrent_single]
    simp_rw [← Int.cast_smul_eq_zsmul ℝ a, lipschitzPushforward_smul]
    congr 1
    unfold vertexCurrent
    obtain ⟨K, hw⟩ : ∃ K, LipschitzWith K (coordinateAffineMap w) :=
      (coordinateAffineMap w).toAffineMap.lipschitzWith_of_finiteDimensional
    rw [lipschitzPushforward_lipschitzPushforward (isNormal_simplexCurrent k ⊤)
      (isCompact_dsupport_simplexCurrent k) (by simp)
      hw.lipschitzOnWith univ_mem (by simp)
      hv.lipschitzOnWith univ_mem]
    exact lipschitzPushforward_congr
      ((coordinateAffineMap_comp v w).mono (dsupport_simplexCurrent_subset _))

/-- The coordinate affine representative of the standard vertex tuple is the identity on
the full coordinate simplex. -/
theorem coordinateAffineMap_single_eqOn_id :
    EqOn (coordinateAffineMap (StdSimplex.single : V[k, k])) id (fullSimplex k) := by
  intro t ht
  rw [coordinateAffineMap_apply _ ⟨t, ht⟩, StdSimplex.affineMapMk_apply,
    StdSimplex.iConvexComb_single, Homeomorph.symm_apply_apply, id_eq]

/-- Evaluating the universal affine simplex gives the standard oriented simplex current. -/
theorem coordinateCurrent_simplex (k : ℕ) : coordinateCurrent k k (simplex k) =
    (simplexCurrent k ⊤ : Cur[k, k]) := by
  rw [simplex_def, coordinateCurrent_single, one_zsmul, vertexCurrent,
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
  rfl


end TauCeti.AffineChain
