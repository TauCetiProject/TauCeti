/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic

/-!
# The Levi-Civita connection in a moving frame

Let `s` be a frame of vector fields at a point and let `g` be a nondegenerate metric of any
signature. The coefficients `Γᵢⱼˡ` of a Levi-Civita connection, `∇_{sᵢ} sⱼ = ∑ₗ Γᵢⱼˡ sₗ`, are the
only solution of the linear system

* `[sᵢ, sⱼ] = ∑ₗ (Γᵢⱼˡ - Γⱼᵢˡ) sₗ` (no torsion),
* `sᵢ(g(sⱼ, sₖ)) = ∑ₗ (Γᵢⱼˡ g(sₗ, sₖ) + Γᵢₖˡ g(sⱼ, sₗ))` (compatibility with `g`),

which is Cartan's first structure equation with the equation for the connection forms of a metric
connection. So a connection is determined in a frame by exhibiting coefficients that solve the
system at the point. The frame need be neither orthonormal nor a coordinate frame.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.cov_eq_sum_smul_of_frame`:
  a solution of the system gives the covariant derivatives of the frame.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3, Theorem 11 (the uniqueness of the Levi-Civita connection).
-/

public section

open Bundle VectorField
open scoped Manifold ContDiff

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- **The Levi-Civita connection in a moving frame.** Let the fields `s i` be differentiable at `x`
and span the tangent space there. If the numbers `Γ i j l` satisfy
`[sᵢ, sⱼ] = ∑ₗ (Γᵢⱼˡ - Γⱼᵢˡ) sₗ` and `sᵢ(g(sⱼ, sₖ)) = ∑ₗ (Γᵢⱼˡ g(sₗ, sₖ) + Γᵢₖˡ g(sⱼ, sₗ))` at `x`,
then `∇_{sᵢ} sⱼ = ∑ₗ Γᵢⱼˡ sₗ` there. -/
theorem IsLeviCivitaConnection.cov_eq_sum_smul_of_frame (hcov : g.IsLeviCivitaConnection cov)
    {ι : Type*} [Fintype ι] {s : ι → Π x : M, TangentSpace I x} {x : M}
    (hs : ∀ i, MDiffAt (T% (s i)) x) (hspan : ⊤ ≤ Submodule.span ℝ (Set.range (s · x)))
    {Γ : ι → ι → ι → ℝ}
    (hbr : ∀ i j, mlieBracket I (s i) (s j) x = ∑ l, (Γ i j l - Γ j i l) • s l x)
    (hg : ∀ i j m, mvfderiv I (fun y ↦ g y (s j y) (s m y)) x (s i x) =
      ∑ l, (Γ i j l * g x (s l x) (s m x) + Γ i m l * g x (s j x) (s l x))) (i j : ι) :
    cov (s j) x (s i x) = ∑ l, Γ i j l • s l x := by
  -- `A i j m` is the pairing of `s m` with the difference of the two sides. It is symmetric in the
  -- first two indices and antisymmetric in the last two, so it vanishes.
  let A (i j m : ι) : ℝ := g x (cov (s j) x (s i x) - ∑ l, Γ i j l • s l x) (s m x)
  have hsymm (i j m : ι) : A i j m = A j i m := by
    have h := ((CovariantDerivative.isTorsionFree_iff cov).mp hcov.isTorsionFree
      (hs i) (hs j)).trans (hbr i j)
    simp only [sub_smul, Finset.sum_sub_distrib] at h
    exact congrArg (g x · (s m x)) (sub_eq_sub_iff_sub_eq_sub.mpr h)
  have hanti (i j m : ι) : A i j m = -A i m j := by
    have h := (hcov.isMetricCompatible.mvfderiv_eq (hs j) (hs m) (s i x)).symm.trans (hg i j m)
    have hc (l : ι) : g x (s j x) (s l x) = g x (s l x) (s j x) := g.apply_comm x _ _
    rw [g.apply_comm x (s j x), Finset.sum_add_distrib] at h
    simp only [A, map_sub, map_sum, map_smul, sub_apply, sum_apply, smul_apply, smul_eq_mul]
    simp only [hc] at h
    linarith
  have hA (m : ι) : A i j m = 0 := by
    linarith [hsymm i j m, hanti j i m, hsymm j m i, hanti m j i, hsymm m i j, hanti i m j]
  refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun w ↦ ?_)
  rw [ContinuousLinearMap.toBilinForm_apply]
  induction hspan (Submodule.mem_top (x := w)) using Submodule.span_induction with
  | mem w hw => obtain ⟨m, rfl⟩ := hw; exact hA m
  | zero => exact map_zero _
  | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
  | smul c w _ hw => rw [map_smul, hw, smul_zero]

end TauCeti.Manifold.ContMDiffNondegenerateMetric
