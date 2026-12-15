/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Small connection coefficients in normal coordinates

The connection differentiates normal coordinate fields by an arbitrarily small amount on a
sufficiently small neighbourhood of the center, uniformly in the two coordinate directions.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, Chapter 5.
* <https://github.com/frenzymath/lean-eval-submissions>
* <https://github.com/frenzymath/PoincareConjecture>
-/

public noncomputable section

open Bundle CovariantDerivative Filter Finset Set
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {U : Set (TangentSpace I p)}

/-- The norm of the covariant derivative of two normal coordinate fields is continuous at the
center and vanishes there. -/
private theorem eventually_norm_leviCivitaConnection_normalCoordinateField_lt
    (h : IsNormalDomain I M p U) (v w : TangentSpace I p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 p, ‖leviCivitaConnection I M (normalCoordinateField I M p U w) x
      (normalCoordinateField I M p U v x)‖ < ε := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hdiff := contMDiffOn_leviCivitaConnection_apply (I := I) (n := 0) (m := ∞) (k := ∞)
    h.isOpen_image (by simp) (by simp) ((h.contMDiffOn_normalCoordinateField v).of_le (by simp))
    ((h.contMDiffOn_normalCoordinateField w).of_le (by simp))
  have hcont := (TauCeti.continuous_norm_bundle E (TangentSpace I : M → Type _)).continuousAt.comp
    (hdiff.contMDiffAt (h.isOpen_image.mem_nhds h.self_mem_image)).continuousAt
  exact hcont.eventually_lt continuousAt_const (by
    simpa only [Function.comp_apply, h.leviCivitaConnection_normalCoordinateField_self,
      zero_apply, norm_zero] using hε)

/-- Near the center, the covariant derivative in normal coordinate fields has arbitrarily
small operator norm in the two coordinate directions. -/
theorem eventually_norm_leviCivitaConnection_normalCoordinateField_le
    (h : IsNormalDomain I M p U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 p, ∀ v w : TangentSpace I p,
      ‖leviCivitaConnection I M (normalCoordinateField I M p U w) x
          (normalCoordinateField I M p U v x)‖ ≤ ε * ‖v‖ * ‖w‖ := by
  let n := Module.finrank ℝ (TangentSpace I p)
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p) :=
    stdOrthonormalBasis ℝ (TangentSpace I p)
  let δ := ε / ((n : ℝ) + 1) ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear : ∀ᶠ x in 𝓝 p, ∀ i j : Fin n,
      ‖leviCivitaConnection I M (normalCoordinateField I M p U (b j)) x
        (normalCoordinateField I M p U (b i) x)‖ < δ :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
      h.eventually_norm_leviCivitaConnection_normalCoordinateField_lt (b i) (b j) hδ
  filter_upwards [h.isOpen_image.mem_nhds h.self_mem_image, hnear] with x hx hb
  let X := normalCoordinateField I M p U
  let cov := leviCivitaConnection I M
  let D : TangentSpace I p →ₗ[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    { toFun := fun w ↦ cov (X w) x
      map_add' := fun w z ↦ by
        dsimp only [X]
        rw [normalCoordinateField_add]
        exact cov.isCovariantDerivativeOnUniv.add
          (h.mdifferentiableAt_normalCoordinateField w hx)
          (h.mdifferentiableAt_normalCoordinateField z hx)
      map_smul' := fun c w ↦ by
        dsimp only [X]
        rw [normalCoordinateField_smul]
        exact cov.isCovariantDerivativeOnUniv.smul_const c
          (h.mdifferentiableAt_normalCoordinateField w hx) }
  let L : TangentSpace I p →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun v ↦ X v x
      map_add' := fun v w ↦ congrFun (normalCoordinateField_add v w) x
      map_smul' := fun c v ↦ congrFun (normalCoordinateField_smul c v) x }
  let B := ((ContinuousLinearMap.precompR (TangentSpace I p)
    (LinearMap.toContinuousLinearMap D)).flip) (LinearMap.toContinuousLinearMap L)
  have hB : ∑ j, ∑ i, ‖B (b j) (b i)‖ ≤ (n : ℝ) ^ 2 * δ := calc
    _ ≤ ∑ _j : Fin n, ∑ _i : Fin n, δ :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ (hb i j).le
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hδn : (n : ℝ) ^ 2 * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm ε (((n : ℝ) + 1) ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n] : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2) hε.le
  intro v w
  calc
    ‖cov (X w) x (X v x)‖ = ‖B w v‖ := rfl
    _ ≤ ‖w‖ * ‖v‖ * ∑ j, ∑ i, ‖B (b j) (b i)‖ :=
      B.norm_apply_apply_le_mul_mul_sum_sum_norm_orthonormalBasis b b w v
    _ ≤ ‖w‖ * ‖v‖ * ε := mul_le_mul_of_nonneg_left (hB.trans hδn) (by positivity)
    _ = ε * ‖v‖ * ‖w‖ := by ring

end TauCeti.Manifold.IsNormalDomain
