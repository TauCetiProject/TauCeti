/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Flat.Simplex.Subdivision.AffineChain
import TauCeti.Analysis.Distribution.Constancy.CompactSupport

/-!
# Subdivision preserves the oriented simplex current

The difference between an oriented simplex current and the evaluation of its affine barycentric
subdivision has zero boundary by induction. It also has compact support, so top-degree constancy
implies equality on the entire model space. Affine naturality gives the same identity for every
affine chain in a coordinate simplex.

## References

* H. Federer, *Geometric Measure Theory*, §§4.1.7, 4.1.8 and 4.1.14.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18, for simplex orientations.
-/

public section

noncomputable section

open Convexity Distribution Filter Set TestFunction TopologicalSpace
open scoped Distributions NNReal Topology

namespace TauCeti.AffineChain

local notation "B[" p "]" => StdSimplex ℝ (Fin (p + 1))
local notation "C[" p ", " q "]" => ((Fin (p + 1) → B[q]) →₀ ℤ)

private theorem coordinateCurrent_subdivision_simplex_succ {k : ℕ}
    (ih : ∀ m (c : C[k, m]),
      coordinateCurrent k m (subdivision B[m] k c) = coordinateCurrent k m c) :
    coordinateCurrent (k + 1) (k + 1) (subdivision B[k + 1] (k + 1) (simplex (k + 1))) =
      coordinateCurrent (k + 1) (k + 1) (simplex (k + 1)) := by
  let c := simplex (k + 1)
  let s := subdivision B[k + 1] (k + 1) c
  let T := coordinateCurrent (k + 1) (k + 1) s - coordinateCurrent (k + 1) (k + 1) c
  have hS : dsupport T ⊆ fullSimplex (k + 1) := by
    dsimp only [T]
    rw [sub_eq_add_neg]
    refine (dsupport_add_subset _ _).trans (union_subset (dsupport_coordinateCurrent_subset s) ?_)
    simpa only [FunLike.coe_neg, dsupport_neg] using dsupport_coordinateCurrent_subset c
  have hc : IsCompact (dsupport T) :=
    (isCompact_fullSimplex (k + 1)).of_isClosed_subset isClosed_dsupport hS
  have hbd : boundary B[k + 1] k s = subdivision B[k + 1] k (boundary B[k + 1] k c) :=
    LinearMap.congr_fun (boundary_subdivision (E := B[k + 1]) k) c
  have hd : T ∘L extDerivCLM = 0 := by
    dsimp only [T]
    rw [ContinuousLinearMap.sub_comp, coordinateCurrent_comp_extDerivCLM,
      coordinateCurrent_comp_extDerivCLM, hbd, ih, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_isCompact_dsupport_comp_extDerivCLM_eq_zero
    finrank_euclideanSpace_fin hc hd)

/-- Evaluation of an affine chain as a current is unchanged by barycentric subdivision. -/
theorem coordinateCurrent_subdivision (k m : ℕ) (c : C[k, m]) :
    coordinateCurrent k m (subdivision B[m] k c) = coordinateCurrent k m c := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have href := coordinateCurrent_subdivision_simplex_succ ih
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | single v a =>
      have hunit :
          coordinateCurrent (k + 1) m (subdivision B[m] (k + 1) (Finsupp.single v 1)) =
            coordinateCurrent (k + 1) m (Finsupp.single v 1) := by
        rw [← map_affineMapMk_simplex v, ← map_subdivision,
          coordinateCurrent_map, coordinateCurrent_map, href]
      have hcoeff : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [hcoeff, map_smul, map_zsmul, map_zsmul, hunit]

/-- The oriented full simplex current is the oriented sum of its affine barycentric pieces. -/
theorem coordinateCurrent_subdivision_simplex (k : ℕ) :
    coordinateCurrent k k (subdivision B[k] k (simplex k)) =
      simplexCurrent k (⊤ : Opens (EuclideanSpace ℝ (Fin k))) := by
  rw [coordinateCurrent_subdivision, coordinateCurrent_simplex]

section Pushforward

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {k : ℕ} {Ω : Opens F} {f : EuclideanSpace ℝ (Fin k) → F} {K : ℝ≥0}

private theorem lipschitzPushforward_simplexCurrent_subdivision_of_lipschitzWith
    (hf : LipschitzWith K f) :
    (lipschitzPushforward (simplexCurrent k ⊤) f :
      𝓓(Ω, F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      ∑ π : Equiv.Perm (Fin (k + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) •
        lipschitzPushforward (simplexCurrent k ⊤)
          (f ∘ coordinateAffineMap (BarycentricSubdivision.vertex π)) := by
  let T (π : Equiv.Perm (Fin (k + 1))) :=
    vertexCurrent (BarycentricSubdivision.vertex π)
  have hTc (π : Equiv.Perm (Fin (k + 1))) : IsCompact (dsupport (T π)) :=
    (isCompact_fullSimplex k).of_isClosed_subset isClosed_dsupport (dsupport_vertexCurrent_subset _)
  have hT : simplexCurrent k (⊤ : Opens (EuclideanSpace ℝ (Fin k))) =
      ∑ π : Equiv.Perm (Fin (k + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) • T π := by
    rw [← coordinateCurrent_subdivision_simplex, simplex_def, subdivision_single, map_sum]
    simp only [one_mul, coordinateCurrent_single]
    apply Finset.sum_congr rfl
    intro π _
    have hv : ⇑(StdSimplex.affineMapMk (R := ℝ) StdSimplex.single) ∘
        BarycentricSubdivision.vertex π = BarycentricSubdivision.vertex π := by
      funext i
      exact StdSimplex.iConvexComb_single _
    rw [hv]
    exact (Int.cast_smul_eq_zsmul ℝ (Equiv.Perm.sign π : ℤ) (T π)).symm
  nth_rw 1 [hT]
  rw [lipschitzPushforward_sum hf.lipschitzOnWith _ _ (fun π _ ↦ (isNormal_vertexCurrent _).smul _)
    (fun π _ ↦ (hTc π).of_isClosed_subset isClosed_dsupport (by
      rw [FunLike.coe_smul]
      exact dsupport_smul_subset _ _)) (fun _ _ ↦ by simp) (fun _ _ ↦ univ_mem)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [lipschitzPushforward_smul]
  congr 1
  unfold vertexCurrent
  let v := BarycentricSubdivision.vertex π
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L (coordinateAffineMap v) :=
    (coordinateAffineMap v).toAffineMap.lipschitzWith_of_finiteDimensional
  exact lipschitzPushforward_lipschitzPushforward (isNormal_simplexCurrent k ⊤)
    (isCompact_dsupport_simplexCurrent k) (by simp)
    hL.lipschitzOnWith univ_mem (by simp) hf.lipschitzOnWith univ_mem

/-- Pushing an oriented simplex forward along a map Lipschitz on the closed simplex agrees with
the signed sum of the pushed-forward barycentric pieces. -/
theorem lipschitzPushforward_simplexCurrent_subdivision
    (hf : LipschitzOnWith K f (fullSimplex k)) :
    (lipschitzPushforward (simplexCurrent k ⊤) f :
      𝓓(Ω, F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) =
      ∑ π : Equiv.Perm (Fin (k + 1)), ((Equiv.Perm.sign π : ℤ) : ℝ) •
        lipschitzPushforward (simplexCurrent k ⊤)
          (f ∘ coordinateAffineMap (BarycentricSubdivision.vertex π)) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_finite_dimension
  rw [lipschitzPushforward_congr (hfg.mono (dsupport_simplexCurrent_subset _)),
    lipschitzPushforward_simplexCurrent_subdivision_of_lipschitzWith hg]
  refine Finset.sum_congr rfl fun π _ ↦ congrArg ((_ : ℝ) • ·) ?_
  apply lipschitzPushforward_congr
  intro t ht
  exact (hfg (mapsTo_coordinateAffineMap _ (dsupport_simplexCurrent_subset _ ht))).symm

end Pushforward

end TauCeti.AffineChain
