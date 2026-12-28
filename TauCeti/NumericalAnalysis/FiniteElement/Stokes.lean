/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm
import TauCeti.NumericalAnalysis.Galerkin.Mixed.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.NumericalAnalysis.Galerkin.DiscreteInfSup
import TauCeti.MeasureTheory.Function.L2Space.MeanZero

/-!
# Velocity and pressure errors for conforming Stokes elements

For the unit-viscosity Stokes problem the energy of a velocity is the squared L² norm
of its gradient matrix. Work in the Hilbert space of such matrices, with discrete
subspace the closed span of the discrete gradients. This gives coercivity with constant
one and keeps the pressure in L² even when the discrete pressures are continuous.

The Galerkin equations are given in error form, so the estimate applies to any common
load. The rate theorem normalizes pressures to have integral zero. Centering the Scott–Zhang
approximant preserves the polynomial degree and can only improve its L² error.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Corollary 50.5 and Remarks 54.6 and 54.10.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Metric
open scoped RealInnerProductSpace

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "μ" => volume.restrict (Ω : Set E)
local notation "H" => W1p volume Ω 2
local notation "V" => W1p0 volume Ω 2
local notation "Y" => Lp ℝ 2 μ
local notation "X" => PiLp 2 (fun _ : Fin d ↦ Lp E 2 μ)
local notation "G(" v ")" =>
  (WithLp.toLp 2 (fun i : Fin d ↦ W1p.gradient ((v) i : H)) : X)
local notation "pair(" v ", " q ")" =>
  (∫ x in (Ω : Set E), (∑ i : Fin d, W1p.gradient ((v) i : H) x i) * (q) x)

private def stokesPressureForm : X →L[ℝ] StrongDual ℝ Y :=
  -((innerSL ℝ).comp (∑ i : Fin d, ((EuclideanSpace.proj i : E →L[ℝ] ℝ).compLpL 2 μ).comp
    (PiLp.proj 2 _ i)))

private theorem stokesPressureForm_apply (v : Fin d → V) (q : Y) :
    stokesPressureForm G(v) q = -pair(v, q) := by
  let f (i : Fin d) := (EuclideanSpace.proj i : E →L[ℝ] ℝ).compLpL 2 μ (G(v) i)
  simp only [stokesPressureForm, neg_apply, ContinuousLinearMap.comp_apply,
    sum_apply, innerSL_apply_apply, L2.inner_def]
  congr 1
  apply integral_congr_ae
  have hf (i : Fin d) : f i =ᵐ[μ] fun x ↦ G(v) i x i :=
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).coeFn_compLpL _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f, ae_all_iff.mpr hf] with x hx he
  rw [Finset.sum_apply] at hx
  simp only [he] at hx
  rw [Real.inner_apply]
  exact congrArg (· * q x) hx

private theorem stokesPressureForm_infSup
    {S : Submodule ℝ V} {Q : Submodule ℝ Y} {β : ℝ} {R : Submodule ℝ X}
    (hR : ∀ v : Fin d → V, (∀ i, v i ∈ S) → G(v) ∈ R)
    (hβ : ∀ q ∈ Q, ∃ v : Fin d → V, (∀ i, v i ∈ S) ∧ ‖G(v)‖ ≤ ‖q‖ ∧
      β * ‖q‖ ^ 2 ≤ pair(v, q)) :
    ∀ q : Q, β * ‖q‖ ≤ ‖(stokesPressureForm.flip q).comp R.subtypeL‖ := by
  intro q
  obtain ⟨v, hv, hn, hb⟩ := hβ q q.property
  let z : R := ⟨G(v), hR v hv⟩
  let F := (stokesPressureForm.flip q).comp R.subtypeL
  have he : F z = -pair(v, (q : Y)) := stokesPressureForm_apply v _
  rcases (norm_nonneg q).eq_or_lt with h | h
  · simp only [← h, mul_zero]
    exact norm_nonneg F
  refine le_of_mul_le_mul_right ?_ h
  calc
    β * ‖q‖ * ‖q‖ ≤ pair(v, (q : Y)) := by
      rwa [mul_assoc, ← sq]
    _ ≤ ‖F z‖ := by rw [he, norm_neg]; exact Real.le_norm_self _
    _ ≤ ‖F‖ * ‖q‖ := (F.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg F))

/-- **Quasi-optimality for stable Stokes pairs.** Suppose the discrete inf-sup test holds
with constant `β` on the pressure space `Q`. If the discrete velocity and pressure
satisfy the two Galerkin error equations, their combined error is controlled by that
of any comparison pair. This also applies to discontinuous discrete pressures. -/
theorem exists_stokes_quasi_optimal_constant {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Submodule ℝ V) (Q : Submodule ℝ Y),
      (∀ q ∈ Q, ∃ v : Fin d → V, (∀ i, v i ∈ S) ∧ ‖G(v)‖ ≤ ‖q‖ ∧
        β * ‖q‖ ^ 2 ≤ pair(v, q)) →
      ∀ (u uh : Fin d → V) (p ph : Y), (∀ i, uh i ∈ S) → ph ∈ Q →
        (∀ v : Fin d → V, (∀ i, v i ∈ S) →
          ⟪G(u), G(v)⟫ - pair(v, p) = ⟪G(uh), G(v)⟫ - pair(v, ph)) →
        (∀ q ∈ Q, pair(u, q) = pair(uh, q)) →
        ∀ (v : Fin d → V), (∀ i, v i ∈ S) → ∀ q ∈ Q,
          ‖G(u) - G(uh)‖ + ‖p - ph‖ ≤ C * (‖G(u) - G(v)‖ + ‖p - q‖) := by
  let A : X →L[ℝ] StrongDual ℝ X := innerSL ℝ
  let B : X →L[ℝ] StrongDual ℝ Y := stokesPressureForm
  obtain ⟨C, hC, h⟩ := A.exists_mixed_quasi_optimal_constant B zero_lt_one hβ
  refine ⟨C, hC, fun S Q hs u uh p ph hu hp h₁ h₂ v hv q hq ↦ ?_⟩
  -- Closing the gradient space gives reflexivity without a closed-range hypothesis.
  let D : Set X := {z | ∃ v : Fin d → V, (∀ i, v i ∈ S) ∧ G(v) = z}
  let R := (Submodule.span ℝ D).topologicalClosure
  have hR (v : Fin d → V) (hv : ∀ i, v i ∈ S) : G(v) ∈ R :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (s := D) ⟨v, hv, rfl⟩)
  have hAe (z w : X) : A z w = ⟪z, w⟫ := innerSL_apply_apply ℝ z w
  have hA := A.infSup_restrict_of_coercive (discreteKernel B R Q) (α := 1)
    (fun z ↦ by simp [hAe])
  let f := A G(u) + B.flip p
  have he : IsMixedSolution A B f (B G(u)) G(u) p := by
    rw [isMixedSolution_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hd : IsDiscreteMixedSolution A B R Q f (B G(u)) G(uh) ph := by
    refine ⟨hR uh hu, hp, ?_, ?_⟩
    · intro z hz
      refine ContinuousLinearMap.eqOn_closure_span
        (s := D) (f := A G(uh) + B.flip ph) (g := f) ?_ hz
      rintro _ ⟨w, hw, rfl⟩
      simpa only [f, add_apply, ContinuousLinearMap.flip_apply, hAe, B,
        stokesPressureForm_apply, sub_eq_add_neg] using (h₁ w hw).symm
    · intro r hr
      simpa only [B, stokesPressureForm_apply, neg_inj] using (h₂ r hr).symm
  refine (h R Q surjective_inclusionInDoubleDual_of_innerProductSpace hA
    (stokesPressureForm_infSup hR hs) he hd).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC)
  · rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem (hR v hv)
  · rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem hq

section Approximation

variable [NeZero d]

/-- **Mean-zero pressure approximation.** A mean-zero pressure in `H^{s+1}` admits a
mean-zero continuous Lagrange approximant of degree `k ≥ max 1 s` with L² error of
order `s+1`. The constant is uniform over domains and meshes with the given shape
bound and connected vertex stars. -/
theorem exists_lagrangeSubmoduleW1p_integral_eq_zero_norm_value_sub_le
    {k : ℕ} (hk : 0 < k) (σ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ s ≤ k, ∀ p : Wkp volume M.domainOpens 2 (s + 1),
        (∫ x in M.domainOpens, Wkp.value (s + 1) p x) = 0 →
        ∃ q ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2,
          (∫ x in M.domainOpens, W1p.value q x) = 0 ∧
          ‖Wkp.value (s + 1) p - W1p.value q‖ ≤
            C * M.meshSize ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl p := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    obtain ⟨C, hC, hI⟩ := SimplicialMesh.exists_scottZhang (n := n) (p := 2) (by norm_num) hk σ
    refine ⟨C ^ (2 : ENNReal).toReal⁻¹, Real.rpow_nonneg hC _, fun M hσ hM s hs p hp ↦ ?_⟩
    obtain ⟨I, hmem, _, _, herr⟩ := hI M hσ hM
    let r := I (Wkp.firstOrder s p)
    let ν := volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1))))
    let c := ⨍ x, W1p.value r x ∂ν
    let Z : Submodule ℝ (Lp ℝ 2 ν) := ν.meanZeroL2 ℝ
    have hc : W1p.const c ∈ M.lagrangeSubmoduleW1p k M.domainOpens 2 := by
      let a : polynomialsDegLE (Fin (n + 1)) k := ⟨_, const_mem_polynomialsDegLE _ k c⟩
      refine M.mem_lagrangeSubmoduleW1p_iff.mpr ⟨_, (M.lagrangeOfPolynomial k a).property,
        (W1p.value_const_ae c).trans ?_⟩
      filter_upwards [ae_restrict_mem M.domainOpens.isOpen.measurableSet] with x hx
      exact (M.eqOn_lagrangeOfPolynomial k a (M.domainOpens_subset_domain hx)).symm
    refine ⟨r - W1p.const c, Submodule.sub_mem _ (hmem _) hc, ?_⟩
    rw [map_sub, W1p.value_const, ← Measure.starProjection_meanZeroL2_eq_sub_const_average
      (𝕜 := ℝ) (W1p.value r)]
    refine ⟨Measure.mem_meanZeroL2_iff.mp (Z.starProjection_apply_mem _), ?_⟩
    have hz : Z.starProjection (Wkp.value (s + 1) p) = Wkp.value (s + 1) p :=
      Submodule.starProjection_eq_self_iff.mpr (Measure.mem_meanZeroL2_iff.mpr hp)
    have hl := Z.norm_starProjection_apply_le (Wkp.value (s + 1) p - W1p.value r)
    rw [map_sub, hz] at hl
    refine hl.trans ?_
    let e := Wkp.firstOrder s p - r
    simpa only [e, map_sub, Wkp.value_firstOrder] using
      M.norm_le_mul_meshSize_pow_of_sum_le (by norm_num) hC p (W1p.value e)
        (fun i ↦ W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) e))
        (fun i ↦ W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) e) (herr s hs p).1

private theorem exists_stokes_velocity_approximation (k : ℕ) (σ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (M : SimplicialMesh d), M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ s ≤ k, ∀ (w : Fin d → Wkp volume Ω 2 (s + 1)) (u : Fin d → V),
        (∀ i, Wkp.firstOrder s (w i) = (u i : H)) →
        ∃ v : Fin d → V, (∀ i, v i ∈ M.lagrangeSubmoduleW1p0 k Ω 2) ∧
          ‖G(u) - G(v)‖ ≤ C * M.meshSize ^ s *
            Real.sqrt (∑ i, Wkp.seminorm (s + 1) (s + 1) le_rfl (w i) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_lagrangeSubmoduleW1p0_norm_gradient_sub_le
    (d := d) (p := 2) (by norm_num) k σ
  refine ⟨C, hC, fun M hΩ hσ hM s hs w u hw ↦ ?_⟩
  choose v hv he using fun i ↦ h M hΩ hσ hM s hs (w i) (u i) (hw i)
  refine ⟨v, hv, ?_⟩
  have hc := mul_nonneg hC (pow_nonneg M.meshSize_nonneg s)
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _), PiLp.norm_eq_of_L2, Finset.mul_sum]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_pow, PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply, ← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (he i) _

/-- **Velocity and pressure rates for stable Stokes elements.** Suppose the scalar
velocity space contains the degree-`k` Dirichlet Lagrange space and the pressure space
contains the degree-`m` continuous Lagrange space. With inf-sup constant `β > 0` and
mean-zero pressures, the gradient and L² pressure errors are of order `s+1` for
`s+1 ≤ k` and `s ≤ m`. The bound is uniform on meshes of `Ω` with shape bound `σ`
and connected stars.

For MINI use `k = m = 1`, `s = 0`. For Taylor–Hood use `k = 2`, `m = s = 1`. The two
error equations express Galerkin orthogonality for the unit-viscosity Stokes system. -/
theorem exists_stokes_rate {k m s : ℕ} (hm : 0 < m) (hk : s + 1 ≤ k) (hs : s ≤ m)
    {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ (M : SimplicialMesh d), M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ (S : Submodule ℝ V) (Q : Submodule ℝ H),
        M.lagrangeSubmoduleW1p0 k Ω 2 ≤ S → M.lagrangeSubmoduleW1p m Ω 2 ≤ Q →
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
  obtain ⟨U, hU, hvel⟩ := exists_stokes_velocity_approximation (Ω := Ω) k σ
  obtain ⟨P, _, hpres⟩ :=
    exists_lagrangeSubmoduleW1p_integral_eq_zero_norm_value_sub_le (d := d) hm σ
  refine ⟨A * max U P, by positivity, fun M hΩ hσ hM S Q hS hQ hstable
    u uh w p ph hw hp hu hph hz h₁ h₂ ↦ ?_⟩
  obtain ⟨v, hv, hv'⟩ := hvel M hΩ hσ hM (s + 1) hk w u hw
  subst Ω
  obtain ⟨q, hq, hq₀, hq'⟩ := hpres M hσ hM s hs p hp
  let Q₀ := Q.map W1p.value.toLinearMap ⊓
    (volume.restrict (M.domainOpens : Set E)).meanZeroL2 ℝ
  have hmem (r : W1p volume M.domainOpens 2) (hr : r ∈ Q)
      (h : (∫ x in M.domainOpens, W1p.value r x) = 0) : W1p.value r ∈ Q₀ :=
    ⟨⟨r, hr, rfl⟩, Measure.mem_meanZeroL2_iff.mpr h⟩
  refine (hgal S Q₀ ?_ u uh _ _ hu (hmem ph hph hz) h₁ ?_ v (fun i ↦ hS (hv i)) _
    (hmem q (hQ hq) hq₀)).trans ?_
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

end Approximation

end TauCeti
