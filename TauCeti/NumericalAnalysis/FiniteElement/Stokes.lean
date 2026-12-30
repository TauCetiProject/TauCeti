/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Approximation
import TauCeti.NumericalAnalysis.Galerkin.Mixed.Stokes
import TauCeti.MeasureTheory.Function.L2Space.MeanZero

/-!
# Velocity and pressure errors for conforming Stokes elements

Combine `TauCeti.exists_stokes_quasi_optimal_constant` with the Dirichlet gradient estimate
for the velocity and mean-zero Lagrange approximation for the pressure. This gives the
first-order MINI and second-order Taylor–Hood rates under a uniform inf-sup hypothesis.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Corollary 50.5 and Remarks 54.6 and 54.10.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "μ" => volume.restrict (Ω : Set E)
local notation "H" => W1p volume Ω 2
local notation "V" => W1p0 volume Ω 2
local notation "X" => PiLp 2 (fun _ : Fin d ↦ Lp E 2 μ)
local notation "G(" v ")" =>
  (WithLp.toLp 2 (fun i : Fin d ↦ W1p.gradient ((v) i : H)) : X)
local notation "pair(" v ", " q ")" =>
  (∫ x in (Ω : Set E), (∑ i : Fin d, W1p.gradient ((v) i : H) x i) * (q) x)

variable [NeZero d]

/-- **Velocity and pressure rates for stable Stokes elements.** Suppose the scalar
velocity space contains the degree-`k` Dirichlet Lagrange space and the pressure space
contains the mean-zero degree-`m` continuous Lagrange functions. Assume `m ≥ 1`,
`s+1 ≤ k`, `s ≤ m`, inf-sup constant `β > 0` and mean-zero pressures. For `u ∈ H^{s+2}`
componentwise and `p ∈ H^{s+1}`, the gradient and L² pressure errors are of order `s+1`.
The bound is uniform on meshes of `Ω` with shape bound `σ` and facet-connected stars
at every point.

For MINI use `k = m = 1`, `s = 0`. For Taylor–Hood use `k = 2`, `m = s = 1`. The two
error equations express Galerkin orthogonality for the unit-viscosity Stokes system. -/
theorem exists_stokes_rate {k m s : ℕ} (hm : 0 < m) (hk : s + 1 ≤ k) (hs : s ≤ m)
    {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (M : SimplicialMesh d), M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ (S : Submodule ℝ V) (Q : Submodule ℝ H),
        M.lagrangeSubmoduleW1p0 k Ω 2 ≤ S →
        (∀ q ∈ M.lagrangeSubmoduleW1p m Ω 2, (∫ x in (Ω : Set E), W1p.value q x) = 0 → q ∈ Q) →
        (∀ q ∈ Q, (∫ x in (Ω : Set E), W1p.value q x) = 0 →
          ∃ v : Fin d → V, (∀ i, v i ∈ S) ∧ ‖G(v)‖ ≤ ‖W1p.value q‖ ∧
            β * ‖W1p.value q‖ ^ 2 ≤ pair(v, W1p.value q)) →
        ∀ (u uh : Fin d → V) (w : Fin d → Wkp volume Ω 2 (s + 2))
          (p : Wkp volume Ω 2 (s + 1)) (ph : H),
          (∀ i, Wkp.firstOrder (s + 1) (w i) = (u i : H)) →
          (∫ x in (Ω : Set E), Wkp.value (s + 1) p x) = 0 →
          (∀ i, uh i ∈ S) → ph ∈ Q → (∫ x in (Ω : Set E), W1p.value ph x) = 0 →
          (∀ v : Fin d → V, (∀ i, v i ∈ S) →
            ⟪G(u), G(v)⟫ - pair(v, Wkp.value (s + 1) p) =
              ⟪G(uh), G(v)⟫ - pair(v, W1p.value ph)) →
          (∀ q ∈ Q, (∫ x in (Ω : Set E), W1p.value q x) = 0 →
            pair(u, W1p.value q) = pair(uh, W1p.value q)) →
          ‖G(u) - G(uh)‖ + ‖Wkp.value (s + 1) p - W1p.value ph‖ ≤ C * M.meshSize ^ (s + 1) *
            (Real.sqrt (∑ i, Wkp.seminorm (s + 2) (s + 2) le_rfl (w i) ^ 2) +
              Wkp.seminorm (s + 1) (s + 1) le_rfl p) := by
  obtain ⟨A, hA, hgal⟩ := exists_stokes_quasi_optimal_constant (Ω := Ω) hβ
  obtain ⟨U, hU, hvel⟩ :=
    exists_lagrangeSubmoduleW1p0_norm_piLp_gradient_sub_le (d := d) (ι := Fin d)
      (p := 2) (by norm_num) k σ
  obtain ⟨P, _, hpres⟩ :=
    exists_lagrangeSubmoduleW1p_integral_eq_zero_norm_value_sub_le (d := d) hm σ
  refine ⟨A * max U P, by positivity, fun M hΩ hσ hM S Q hS hQ hstable
    u uh w p ph hw hp hu hph hz h₁ h₂ ↦ ?_⟩
  obtain ⟨v, hv, hv'⟩ := hvel M hΩ hσ hM (s + 1) hk w u hw
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at hv'
  subst Ω
  obtain ⟨q, hq, hq₀, hq'⟩ := hpres M hσ hM s hs p hp
  let Q₀ := Q.map W1p.value.toLinearMap ⊓
    (volume.restrict (M.domainOpens : Set E)).meanZeroL2 ℝ
  have hmem (r : W1p volume M.domainOpens 2) (hr : r ∈ Q)
      (h : (∫ x in M.domainOpens, W1p.value r x) = 0) : W1p.value r ∈ Q₀ :=
    ⟨⟨r, hr, rfl⟩, Measure.mem_meanZeroL2_iff.mpr h⟩
  refine (hgal S Q₀ ?_ u uh _ _ hu (hmem ph hph hz) h₁ ?_ v (fun i ↦ hS (hv i)) _
    (hmem q (hQ q hq hq₀) hq₀)).trans ?_
  · rintro _ ⟨⟨r, hr, rfl⟩, hr₀⟩
    exact hstable r hr (Measure.mem_meanZeroL2_iff.mp hr₀)
  · rintro _ ⟨⟨r, hr, rfl⟩, hr₀⟩
    exact h₂ r hr (Measure.mem_meanZeroL2_iff.mp hr₀)
  rw [mul_assoc A, mul_assoc A, mul_add (max U P * _)]
  have := M.meshSize_nonneg
  refine mul_le_mul_of_nonneg_left (add_le_add (hv'.trans ?_) (hq'.trans ?_)) hA
  · gcongr
    exact le_max_left _ _
  · have := apply_nonneg (Wkp.seminorm (s + 1) (s + 1) le_rfl) p
    gcongr
    exact le_max_right _ _

end TauCeti
