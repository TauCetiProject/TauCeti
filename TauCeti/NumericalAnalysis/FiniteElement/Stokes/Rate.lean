/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Stokes.TaylorHood
public import TauCeti.NumericalAnalysis.Galerkin.Mixed.Stokes.Projection
public import TauCeti.NumericalAnalysis.FiniteElement.Stokes
import TauCeti.NumericalAnalysis.FiniteElement.ConnectedStars

/-!
# Approximation orders of the MINI and Taylor–Hood projections

On a shape-regular family of meshes of a common connected Lipschitz domain, the
Stokes projections for MINI and Taylor–Hood have orders one and two respectively.
For Taylor–Hood the internal edge directions must span on each cell. The error
is measured in the velocity gradient and the pressure, both in L². We apply
`TauCeti.exists_stokes_rate` with the uniform stability theorems for the two pairs.

The projection acts on all H¹₀ velocities and L² pressures. The error estimate
applies to any pair satisfying the Ritz equations for data with mean-zero pressure
and the stated higher Sobolev regularity. For a solution of the unit-viscosity Stokes
equations the projected pair is the discrete solution by `TauCeti.isRitzProjection_stokesForm_iff`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Remarks 54.6 and 54.10.
-/

public section

open MeasureTheory TopologicalSpace TauCeti

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {T : ℕ → SimplicialMesh d} {σ : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "μ" => volume.restrict (Ω : Set E)
local notation "H" => W1p volume Ω 2
local notation "V" => W1p0 volume Ω 2
local notation "Z" => (Fin d → V) × Lp ℝ 2 μ
local notation "G(" v ")" =>
  (WithLp.toLp 2 (fun i : Fin d ↦ W1p.gradient ((v) i : H)) :
    PiLp 2 (fun _ : Fin d ↦ Lp E 2 μ))

namespace TopologicalSpace.Opens.IsUniformStokesStable

/-- Consider a shape-regular family of meshes of `Ω` with connected stars. Suppose the
finite-dimensional Stokes pairs are uniformly stable and contain the degree-`k` Dirichlet
velocities and mean-zero degree-`m` pressures, with `0 < m`, `s + 1 ≤ k` and `s ≤ m`.
Each mesh admits a unique continuous linear Stokes projection. For zero-trace `H^{s+2}`
velocities and mean-zero `H^{s+1}` pressures, the sum of the L² errors in the velocity
gradient and pressure is at most `C h^{s+1}` times the sum of the top-order seminorms,
where `h` is the mesh size and `C` is independent of the mesh. -/
theorem existsUnique_stokesProjection_with_error_le [IsFiniteMeasure μ]
    {S : ℕ → Submodule ℝ V} {Q : ℕ → Submodule ℝ H}
    [∀ n, FiniteDimensional ℝ ((S n).stokesSpace (Q n))]
    (h : Ω.IsUniformStokesStable S Q) (hT : ∀ n, (T n).domainOpens = Ω)
    (hσ : IsShapeRegular T σ) (hstar : ∀ n, (T n).HasConnectedStars)
    {k m s : ℕ} (hm : 0 < m) (hk : s + 1 ≤ k) (hs : s ≤ m)
    (hS : ∀ n, (T n).lagrangeSubmoduleW1p0 k Ω 2 ≤ S n)
    (hQ : ∀ n, ∀ q ∈ (T n).lagrangeSubmoduleW1p m Ω 2,
      (∫ x in (Ω : Set E), W1p.value q x) = 0 → q ∈ Q n) :
    ∃ C ≥ (0 : ℝ), ∀ n,
      (∃! R : Z →L[ℝ] Z, ∀ x, IsRitzProjection Ω.stokesForm
        ((S n).stokesSpace (Q n)) x (R x)) ∧
      ∀ (u : Fin d → V) (w : Fin d → Wkp volume Ω 2 (s + 2)) (p : Wkp volume Ω 2 (s + 1))
        (y : Z),
        (∀ i, Wkp.firstOrder (s + 1) (w i) = (u i : H)) →
        (∫ x in (Ω : Set E), Wkp.value (s + 1) p x) = 0 →
        IsRitzProjection Ω.stokesForm ((S n).stokesSpace (Q n)) (u, Wkp.value (s + 1) p) y →
        ‖G(u) - G(y.1)‖ + ‖Wkp.value (s + 1) p - y.2‖ ≤ C * (T n).meshSize ^ (s + 1) *
          (Real.sqrt (∑ i, Wkp.seminorm (s + 2) (s + 2) le_rfl (w i) ^ 2) +
            Wkp.seminorm (s + 1) (s + 1) le_rfl p) := by
  obtain ⟨β, hβ, htest⟩ := isUniformStokesStable_iff.mp h
  obtain ⟨C, hC, hrate⟩ := exists_stokes_rate (Ω := Ω) hm hk hs hβ σ
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hnd := h.eq_zero_of_forall_stokesForm_eq_zero n
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_isRitzProjection _ _ hnd
  refine ⟨⟨R, hR, fun R' hR' ↦ ContinuousLinearMap.ext fun x ↦
    (hR' x).unique hnd (hR x)⟩, ?_⟩
  intro u w p y hw hp hr
  rw [Submodule.stokesSpace_def, isRitzProjection_stokesForm_iff, ← Submodule.stokesSpace_def] at hr
  obtain ⟨hy, hv, hq⟩ := hr
  obtain ⟨hu, ⟨ph, hph, he⟩, hz⟩ := Submodule.mem_stokesSpace_iff.mp hy
  rw [← he] at hz hv
  have hcell (i) : ((T n).cell i).cellDiam ≤ σ * ((T n).cell i).cellInball := by
    simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.mp hσ n i
  rw [← he]
  refine hrate (T n) (hT n) hcell (hstar n) (S n) (Q n) (hS n) (hQ n) ?_
    u _ w p ph hw hp hu hph (Measure.mem_meanZeroL2_iff.mp hz) hv ?_
  · simpa only [PiLp.norm_eq_of_L2] using htest n
  intro q hmem hzero
  exact hq (W1p.value q) ⟨⟨q, hmem, rfl⟩, Measure.mem_meanZeroL2_iff.mpr hzero⟩

end TopologicalSpace.Opens.IsUniformStokesStable

namespace TauCeti.SimplicialMesh

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **First-order MINI error bound.** On a shape-regular family of meshes of a common
connected Lipschitz domain, each mesh admits a unique continuous linear Stokes projection
onto the MINI space. For zero-trace H² velocities and mean-zero H¹ pressures, the sum of
the L² errors in the velocity gradient and pressure is at most `C h` times the sum of the
top-order seminorms, where `h` is the mesh size and `C` is independent of the mesh. -/
theorem existsUnique_mini_stokesProjection_with_error_le
    (hΩ : (Ω : Set E).IsLipschitzDomain X) (hc : IsPreconnected (Ω : Set E))
    (hT : ∀ n, (T n).domainOpens = Ω) (hσ : IsShapeRegular T σ) :
    letI : IsFiniteMeasure μ := by rw [← hT 0]; infer_instance
    ∃ C ≥ (0 : ℝ), ∀ n,
      (∃! R : Z →L[ℝ] Z, ∀ x, IsRitzProjection Ω.stokesForm
        (((T n).miniSubmoduleW1p0 Ω 2).stokesSpace ((T n).lagrangeSubmoduleW1p 1 Ω 2)) x (R x)) ∧
      ∀ (u : Fin d → V) (w : Fin d → Wkp volume Ω 2 2) (p : Wkp volume Ω 2 1) (y : Z),
        (∀ i, Wkp.firstOrder 1 (w i) = (u i : H)) →
        (∫ x in (Ω : Set E), Wkp.value 1 p x) = 0 →
        IsRitzProjection Ω.stokesForm
          (((T n).miniSubmoduleW1p0 Ω 2).stokesSpace ((T n).lagrangeSubmoduleW1p 1 Ω 2))
          (u, Wkp.value 1 p) y →
        ‖G(u) - G(y.1)‖ + ‖Wkp.value 1 p - y.2‖ ≤ C * (T n).meshSize *
          (Real.sqrt (∑ i, Wkp.seminorm 2 2 le_rfl (w i) ^ 2) + Wkp.seminorm 1 1 le_rfl p) := by
  let : IsFiniteMeasure μ := by rw [← hT 0]; infer_instance
  have hstar (n) := (T n).hasConnectedStars_of_isLipschitzDomain (hT n ▸ hΩ)
  simpa only [Nat.zero_add, pow_one] using
    (isUniformStokesStable_mini hΩ hc hT hσ).existsUnique_stokesProjection_with_error_le
      hT hσ hstar (m := 1) (k := 1) (s := 0) zero_lt_one le_rfl (Nat.zero_le _)
      (fun n ↦ (T n).lagrangeSubmoduleW1p0_le_miniSubmoduleW1p0) (fun _ _ hq _ ↦ hq)

/-- **Second-order Taylor–Hood error bound.** Consider a shape-regular family of meshes
of a common connected Lipschitz domain. If the internal edge directions span the ambient
space on every cell, each mesh admits a unique continuous linear Stokes projection onto
the Taylor–Hood space. For zero-trace H³ velocities and mean-zero H² pressures, the sum
of the L² errors in the velocity gradient and pressure is at most `C h²` times the sum of
the top-order seminorms, where `h` is the mesh size and `C` is independent of the mesh. -/
theorem existsUnique_taylorHood_stokesProjection_with_error_le
    (hΩ : (Ω : Set E).IsLipschitzDomain X) (hc : IsPreconnected (Ω : Set E))
    (hT : ∀ n, (T n).domainOpens = Ω) (hσ : IsShapeRegular T σ)
    (hedge : ∀ n i, Submodule.span ℝ ((T n).internalEdgeVectors i) = ⊤) :
    letI : IsFiniteMeasure μ := by rw [← hT 0]; infer_instance
    ∃ C ≥ (0 : ℝ), ∀ n,
      (∃! R : Z →L[ℝ] Z, ∀ x, IsRitzProjection Ω.stokesForm
        (((T n).lagrangeSubmoduleW1p0 2 Ω 2).stokesSpace
          ((T n).lagrangeSubmoduleW1p 1 Ω 2)) x (R x)) ∧
      ∀ (u : Fin d → V) (w : Fin d → Wkp volume Ω 2 3) (p : Wkp volume Ω 2 2) (y : Z),
        (∀ i, Wkp.firstOrder 2 (w i) = (u i : H)) →
        (∫ x in (Ω : Set E), Wkp.value 2 p x) = 0 →
        IsRitzProjection Ω.stokesForm
          (((T n).lagrangeSubmoduleW1p0 2 Ω 2).stokesSpace ((T n).lagrangeSubmoduleW1p 1 Ω 2))
          (u, Wkp.value 2 p) y →
        ‖G(u) - G(y.1)‖ + ‖Wkp.value 2 p - y.2‖ ≤ C * (T n).meshSize ^ 2 *
          (Real.sqrt (∑ i, Wkp.seminorm 3 3 le_rfl (w i) ^ 2) + Wkp.seminorm 2 2 le_rfl p) := by
  let : IsFiniteMeasure μ := by rw [← hT 0]; infer_instance
  have hstar (n) := (T n).hasConnectedStars_of_isLipschitzDomain (hT n ▸ hΩ)
  have h := isUniformStokesStable_taylorHood hΩ hc hT hσ hedge
  exact h.existsUnique_stokesProjection_with_error_le
    hT hσ hstar (m := 1) (k := 2) (s := 1) zero_lt_one le_rfl le_rfl
    (fun _ ↦ le_rfl) (fun _ _ hq _ ↦ hq)

end TauCeti.SimplicialMesh
