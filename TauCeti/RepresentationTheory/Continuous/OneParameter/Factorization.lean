/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.OneParameter.Restriction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Distribution.DixmierMalliavin.Parametrix
import TauCeti.Analysis.LocallyConvex.SmallProduct
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Complete
import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.JointContinuity

/-!
# Factorization of smooth vectors along a one-parameter subgroup

Let `π` be a strongly continuous representation of a Lie group `G` on a Banach space and `X` an
element of the Lie algebra. For every `ε > 0`, each smooth vector `v` can be written as
`π_X(g) η - π_X(h) v`, where `π_X(g) = ∫ g(t) π(exp (t X)) dt`, the functions `g` and `h` are smooth
with support in `[0, ε]`, and `η` is again a smooth vector for the whole group.

The vector `η` is the limit of the products `∏_{j < n} (1 - b j X) X² v`, taken in the complete
space of smooth vectors, for coefficients `b j` small enough for both this convergence and the
construction of `g` and `h`.

## Main results

* `ContRepresentation.exists_eq_integral_lieExp_smul_sub`: the factorization.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, Theorem 3.3.
* [English translation, *Factorizations of infinitely differentiable functions and smooth
  vectors*](https://faculty.gvsu.edu/alayontf/notes/dixmier_malliavin.pdf).
-/

public section

open Filter MeasureTheory Set TauCeti TauCeti.DixmierMalliavin Topology
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V] {π : ContRepresentation 𝕜 G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Applying the products `∏_{j < n} (1 - b j D)` to the second derivative of the orbit of `v` gives
the orbit of `∏_{j < n} (1 - b j X) X² v`. -/
private theorem prodOneSubSmulDeriv_lieExp_smul_orbit (X : LeftInvariantDerivation I G) (b : ℕ → ℝ)
    (v : lieSmoothVectors I π) {w : ℕ → lieSmoothVectors I π}
    (h0 : w 0 = lieSmoothVectorsDerivative I π X (lieSmoothVectorsDerivative I π X v))
    (hw : ∀ n, w (n + 1) = w n - b n • lieSmoothVectorsDerivative I π X (w n)) (n : ℕ) :
    prodOneSubSmulDeriv b (deriv (deriv fun t ↦ π (lieExp (t • X)) (v : V))) n =
      fun t ↦ π (lieExp (t • X)) (w n : V) := by
  have hd (u : lieSmoothVectors I π) : deriv (fun t : ℝ ↦ π (lieExp (t • X)) (u : V)) =
      fun t ↦ π (lieExp (t • X)) (lieSmoothVectorsDerivative I π X u : V) := by
    simpa only [iteratedDeriv_one, pow_one] using iteratedDeriv_lieExp_smul_orbit X 1 u
  induction n with
  | zero => rw [prodOneSubSmulDeriv_zero, hd, hd, h0]
  | succ n ih =>
    rw [prodOneSubSmulDeriv_succ, ih, hd]
    funext t
    rw [hw, Submodule.coe_sub, map_sub]
    congr 1
    exact ((π (lieExp (t • X)) : V →L[𝕜] V).toLinearMap.map_smul_of_tower (b n) _).symm

/-- **Factorization of a smooth vector along a one-parameter subgroup.** Let `π` be a strongly
continuous representation of a Lie group on a Banach space, `v` a smooth vector, `X` an element of
the Lie algebra and `ε > 0`. There are smooth functions `g`, `h` supported in `[0, ε]` and a smooth
vector `η` such that `v = ∫ g(t) π(exp (t X)) η dt - ∫ h(t) π(exp (t X)) v dt`. -/
theorem exists_eq_integral_lieExp_smul_sub [CompleteSpace V] (hπ : ∀ v, Continuous fun g ↦ π g v)
    (X : LeftInvariantDerivation I G) (v : lieSmoothVectors I π) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g h : ℝ → ℝ) (η : lieSmoothVectors I π), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧
      tsupport g ⊆ Icc 0 ε ∧ tsupport h ⊆ Icc 0 ε ∧
      (v : V) = (∫ t, g t • π (lieExp (t • X)) (η : V)) -
        ∫ t, h t • π (lieExp (t • X)) (v : V) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation (BoundarylessManifold.isInteriorPoint (I := I))
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  have : CompleteSpace (LieSmoothSpace I π b) := LieSmoothSpace.completeSpace_basis hπ b
  let e := LieSmoothSpace.linearEquiv I π b
  let A := LieSmoothSpace.derivative I π b X (b.mem_span X)
  obtain ⟨τ, hτ, hconv⟩ :=
    (LieSmoothSpace.withSeminorms I π b).exists_pos_forall_exists_tendsto_of_eq_sub_smul
      A.toLinearMap (A (A (e.symm v)))
  obtain ⟨β, g, h, hβ, hg, hh, hgs, hhs, hmain⟩ := exists_parametrix hε hτ
  let w : ℕ → LieSmoothSpace I π b := fun n ↦
    Nat.rec (A (A (e.symm v))) (fun n u ↦ u - β n • A u) n
  obtain ⟨η, hη⟩ := hconv (fun n ↦ algebraMap ℝ 𝕜 (β n)) w
    (fun n ↦ by rw [norm_algebraMap', Real.norm_of_nonneg (hβ n).1.le]; exact (hβ n).2) rfl
    fun n ↦ by rw [algebraMap_smul]; rfl
  -- The orbit map is jointly continuous on the space of smooth vectors.
  have hcont : Continuous fun p : ℝ × LieSmoothSpace I π b ↦
      π (lieExp (p.1 • X)) (p.2.toSmooth : V) := by
    have := (LieSmoothSpace.inclusion I π b).continuous.comp
      ((LieSmoothSpace.continuous_contRepresentation hπ b.span_eq).comp
        ((continuous_lieExp_smul X).prodMap continuous_id))
    simpa only [Function.comp_def, LieSmoothSpace.inclusion_apply,
      LieSmoothSpace.toSmooth_contRepresentation_apply, coe_lieSmoothVectorsAction_apply,
      Prod.map_fst, Prod.map_snd, id_eq] using this
  have hprod := prodOneSubSmulDeriv_lieExp_smul_orbit X β v (w := fun n ↦ (w n).toSmooth)
    (by simp [w, A, e, LieSmoothSpace.linearEquiv_symm_apply]) fun n ↦ by
      simp only [w, A, LieSmoothSpace.toSmooth_sub, LieSmoothSpace.toSmooth_real_smul,
        LieSmoothSpace.toSmooth_derivative]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ε)).prod hη.isCompact_insert_range
    |>.exists_bound_of_continuousOn hcont.continuousOn
  have hF : ContDiff ℝ ∞ fun t : ℝ ↦ π (lieExp (t • X)) (v : V) := by
    simpa [oneParameterSubgroup_apply] using (isLieSmoothVector_iff_contDiff _ _).1
      (((mem_lieSmoothVectors I π).1 v.property).restrict_oneParameterSubgroup X)
  have key := hmain (fun t ↦ π (lieExp (t • X)) (v : V))
    (fun t ↦ π (lieExp (t • X)) (η.toSmooth : V)) M hF
    (fun n t ht ↦ by
      rw [hprod n]
      exact hM (t, w n) ⟨ht, mem_insert_of_mem _ (mem_range_self n)⟩)
    fun t _ ↦ by
      simp only [hprod]
      exact ((hcont.comp (.prodMk_right t)).tendsto η).comp hη
  refine ⟨g, h, η.toSmooth, hg, hh, hgs, hhs, ?_⟩
  rw [key, zero_smul, lieExp_zero, map_one, one_apply_eq_self, add_sub_cancel_right]

end ContRepresentation
