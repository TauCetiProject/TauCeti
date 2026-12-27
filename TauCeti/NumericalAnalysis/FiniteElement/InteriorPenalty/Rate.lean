/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.FacetTrace
public import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Error
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Consistency
import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Duality
import TauCeti.NumericalAnalysis.FiniteElement.NormalGradientTrace

/-!
# Error rates of the symmetric interior penalty method

Let `u ∈ H¹₀(Ω) ∩ H^{s+1}(Ω)` be the weak solution of `-Δu = f`, and `u_h` its symmetric interior
penalty approximation of degree `k ≥ s ≥ 1` on a simplicial mesh of `Ω` of dimension at least two
with `h_K ≤ σ ρ_K` on every cell. For every penalty parameter above a threshold that does not
depend on the mesh, the domain or the data,

* `TauCeti.exists_sipg_energy_rate`: the energy error
  `(∑_K ‖∇(u - u_h)‖²_K + ∑_F h_F⁻¹ ‖[u_h]‖²_F)^{1/2}` is at most `C h^s |u|_{H^{s+1}}`;
* `TauCeti.exists_sipg_L2_rate`: if the Dirichlet Laplacian on `Ω` has `H²` regularity, the
  `L²` error is at most `C h^{s+1} |u|_{H^{s+1}}`.

The constants are uniform over all such meshes and domains; for the `L²` rate they depend on the
regularity constant. Cells of very different diameters are allowed, and no connectedness of stars
is assumed.

Both follow from the rate in the augmented norm, which adds the scaled error
`(∑_F h_F ‖∇u·n - {∇u_h·n}‖²_F)^{1/2}` of the normal fluxes
(`TauCeti.SimplicialMesh.exists_sipg_augmented_error_le`). The method is consistent
(`TauCeti.SimplicialMesh.sipgAction_normalDerivTrace_eq`), so the Strang estimate bounds this
error by that of a broken polynomial comparison. For the `L²` error, duality pairs it with the
augmented approximation error of order one of the adjoint solution.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Theorems 38.10 and 38.12, pp. 206–207.
-/

public section

open MeasureTheory MvPolynomial TopologicalSpace
open scoped ENNReal

namespace TauCeti

open PDE

/-- The part of the Strang estimate and the flux bound that is arithmetic: a comparison with
energy error `V` and flux error `W` controls the sum of the discrete errors `E` and `F`. -/
private theorem add_le_mul_add_of_strang {E F V W A β η : ℝ} (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hE : E ≤ 2 * V + 2 * (A * ((1 + η ^ 2) * V + W + 0 ^ 2)))
    (hF : F ≤ 2 * W + 4 * β * (V + E)) :
    E + F ≤ ((1 + 4 * β) * (2 + 2 * A * (1 + η ^ 2)) + 2 + 4 * β) * (V + W) := by
  have h : E ≤ (2 + 2 * A * (1 + η ^ 2)) * (V + W) := by
    nlinarith [mul_nonneg (mul_nonneg hA (sq_nonneg η)) hW]
  nlinarith [mul_le_mul_of_nonneg_left h hβ, mul_nonneg hβ hW]

namespace SimplicialMesh

/-- **Rate of the symmetric interior penalty method in the augmented norm.** In dimension at least
two, let `m + 1 ≤ k`. There is a penalty threshold, depending only on the dimension, `k`, `m` and
`σ`, such that for every larger `η` some `C ≥ 0` has the following property on every mesh with
`h_K ≤ σ ρ_K`. If the weak solution `u ∈ H¹₀(Ω)` of `-Δu = f` is the first-order part of
`w ∈ H^{m+2}(Ω)`, then the energy error of the interior penalty approximation `v` of degree `k`,
together with its flux error, is at most `C h^{m+1} |w|_{H^{m+2}}`. -/
theorem exists_sipg_augmented_error_le {n k m : ℕ} (hmk : m + 1 ≤ k) (σ : ℝ) :
    ∃ η₀ : ℝ, ∀ η, η₀ < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 2),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 2)))))}
        {u : W1p0 volume M.domainOpens 2} (w : Wkp volume M.domainOpens 2 (m + 2)),
        Wkp.firstOrder (m + 1) w = (u : W1p volume M.domainOpens 2) →
        IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u → ∀ v, M.IsSipgSolution k η f v →
          √(M.sipgErrorSq (W1p.gradient (u : W1p volume M.domainOpens 2)) v +
              M.sipgFluxErrorSq (fun i a ↦ M.normalDerivTrace ENNReal.ofNat_ne_top i a w) v) ≤
            C * M.meshSize ^ (m + 1) * Wkp.seminorm (m + 2) (m + 2) le_rfl w := by
  obtain ⟨c, -, htr⟩ := exists_hasGradTrace (d := n + 2) k σ
  obtain ⟨B, hB, happ⟩ := exists_brokenPoly_sipg_approximation (n := n) σ m
  set β : ℝ := ((n + 2 : ℕ) + 1) * c ^ 2
  have hβ : 0 ≤ β := by positivity
  refine ⟨β, fun η hη ↦ ?_⟩
  set A : ℝ := (3 + β) / ((η - β) / (1 + η)) ^ 2
  have hA : 0 ≤ A := by positivity
  set K : ℝ := (1 + 4 * β) * (2 + 2 * A * (1 + η ^ 2)) + 2 + 4 * β
  have hK : 0 ≤ K := by positivity
  refine ⟨√(K * B), Real.sqrt_nonneg _, fun M hM f u w hw hu v hv ↦ ?_⟩
  obtain ⟨z, hz, hzB⟩ := happ M hM w (hw ▸ u.property)
  rw [hw] at hzB
  have hzk : z ∈ M.brokenPoly k :=
    M.mem_brokenPoly.mpr fun i ↦ (M.mem_brokenPoly.mp hz i).trans hmk
  have hφ (i a) := Lp.memLp (M.normalDerivTrace ENNReal.ofNat_ne_top i a w)
  have hg (i l) : MemLp (fun x ↦ W1p.gradient (u : W1p volume M.domainOpens 2) x l) 2
      (volume.restrict (M.cell i).closedInterior) := by
    refine (MemLp.eval_piLp (Lp.memLp _) l).mono_measure ?_
    rw [M.restrict_domainOpens]
    exact Measure.restrict_mono (M.closedInterior_subset_domain i) le_rfl
  -- Consistency removes the residual from the Strang estimate.
  have hE := sipgErrorSq_le (R := 0) (by omega) (htr M hM) hη hg hφ hv.mem
    (fun y hy ↦ by
      rw [hv.sipgForm_eq y hy,
        M.sipgAction_normalDerivTrace_eq hu w hw, sub_self, zero_mul])
    hzk
  have hF := (htr M hM).sipgFluxErrorSq_le hφ (W1p.gradient (u : W1p volume M.domainOpens 2))
    ((M.brokenPoly k).sub_mem hzk hv.mem)
  have h := (add_le_mul_add_of_strang hA hβ (M.sipgErrorSq_nonneg _ _)
    (M.sipgFluxErrorSq_nonneg _ _) hE hF).trans (mul_le_mul_of_nonneg_left hzB hK)
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hK hB), Real.sqrt_sq
    (mul_nonneg (pow_nonneg M.meshSize_nonneg _) (apply_nonneg _ _)), mul_assoc]

end SimplicialMesh

variable {d : ℕ} [NeZero d] {k s : ℕ}

/-- **Energy rate of the symmetric interior penalty method** (Ern–Guermond II, Theorem 38.10).
Let `d ≥ 2` and `1 ≤ s ≤ k`. For every penalty parameter `η` above a threshold depending only on
`d`, `k`, `s` and `σ`, there is a constant `C ≥ 0`, uniform over all open sets `Ω` and all mesh
families covering `Ω` with shape bound `σ`. If the weak solution `u ∈ H¹₀(Ω)` of `-Δu = f` is the
first-order part of `w ∈ H^{s+1}(Ω)`, every interior penalty approximation `v` of degree `k`
satisfies
`(∑_K ‖∇(u - v)‖²_K + ∑_F h_F⁻¹ ‖[v]‖²_F)^{1/2} ≤ C h^s |w|_{H^{s+1}}`. -/
theorem exists_sipg_energy_rate (hd : 2 ≤ d) (hs : 1 ≤ s) (hsk : s ≤ k) (σ : ℝ) :
    ∃ η₀ : ℝ, ∀ η, η₀ < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : ℕ → SimplicialMesh d),
      (∀ n, (T n).domainOpens = Ω) → IsShapeRegular T σ →
      ∀ {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
        {u : W1p0 volume Ω 2} (w : Wkp volume Ω 2 (s + 1)),
        Wkp.firstOrder s w = (u : W1p volume Ω 2) →
        IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u → ∀ n v, (T n).IsSipgSolution k η f v →
          √((T n).sipgErrorSq (W1p.gradient (u : W1p volume Ω 2)) v) ≤
            C * (T n).meshSize ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨η₀, h⟩ := SimplicialMesh.exists_sipg_augmented_error_le (n := d) hsk σ
  refine ⟨η₀, fun η hη ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h η hη
  refine ⟨C, hC, fun {Ω} T hT hσ f u w hw hu n v hv ↦ ?_⟩
  obtain rfl := hT n
  have hcell (i) : ((T n).cell i).cellDiam ≤ σ * ((T n).cell i).cellInball := by
    simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.mp hσ n i
  exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right ((T n).sipgFluxErrorSq_nonneg _ _))).trans
    (h (T n) hcell w hw hu v hv)

/-- **`L²` rate of the symmetric interior penalty method** (Ern–Guermond II, Theorem 38.12). Let
`d ≥ 2` and `1 ≤ s ≤ k`. For every penalty parameter `η` above a threshold there is a constant
`C ≥ 0`, uniform over all open sets `Ω` on which the Dirichlet Laplacian has `H²` regularity with
constant `Creg` and all mesh families covering `Ω` with shape bound `σ`. If the weak solution
`u ∈ H¹₀(Ω)` of `-Δu = f` is the first-order part of `w ∈ H^{s+1}(Ω)`, every interior penalty
approximation `v` of degree `k` satisfies
`(∑_K ‖u - v‖²_K)^{1/2} ≤ C h^{s+1} |w|_{H^{s+1}}`. -/
theorem exists_sipg_L2_rate (hd : 2 ≤ d) (hs : 1 ≤ s) (hsk : s ≤ k) (σ Creg : ℝ) :
    ∃ η₀ : ℝ, ∀ η, η₀ < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))},
      HasAdjointH2Regularity volume Ω (fun _ ↦ 1) Creg → ∀ T : ℕ → SimplicialMesh d,
      (∀ n, (T n).domainOpens = Ω) → IsShapeRegular T σ →
      ∀ {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
        {u : W1p0 volume Ω 2} (w : Wkp volume Ω 2 (s + 1)),
        Wkp.firstOrder s w = (u : W1p volume Ω 2) →
        IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u → ∀ n v, (T n).IsSipgSolution k η f v →
          √(∑ i, ∫ x in ((T n).cell i).closedInterior,
              (W1p.value (u : W1p volume Ω 2) x - polynomialEvalₗ (Fin d) (v i) x) ^ 2) ≤
            C * (T n).meshSize ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨η₀, h⟩ := SimplicialMesh.exists_sipg_augmented_error_le (n := d) hsk σ
  -- The adjoint solution is approximated to first order in the augmented norm.
  obtain ⟨B, hB, happ⟩ := SimplicialMesh.exists_brokenPoly_sipg_approximation (n := d) σ 0
  refine ⟨η₀, fun η hη ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h η hη
  refine ⟨(3 + |η|) * C * (√B * |Creg|), by positivity,
    fun {Ω} hreg T hT hσ f u w hw hu n v hv ↦ ?_⟩
  obtain rfl := hT n
  have hcell (i) : ((T n).cell i).cellDiam ≤ σ * ((T n).cell i).cellInball := by
    simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.mp hσ n i
  have hh := (T n).meshSize_nonneg
  have hdual := hv.norm_sub_brokenPolyToLp_le_of_hasAdjointH2Regularity
    (ε := √B * (T n).meshSize) (by omega)
    (fun i a ↦ Lp.memLp ((T n).normalDerivTrace ENNReal.ofNat_ne_top i a w))
    (fun y _ ↦ (T n).sipgAction_normalDerivTrace_eq hu w hw y)
    hreg (by positivity) fun e z y hz hy ↦ by
      obtain ⟨r, hr, hrB⟩ := happ (T n) hcell y (hy ▸ z.property)
      refine ⟨fun i a ↦ (T n).normalDerivTrace ENNReal.ofNat_ne_top i a y,
        fun i a ↦ Lp.memLp _,
        (T n).sipgAction_normalDerivTrace_eq hz y hy v, r,
        (T n).mem_brokenPoly.mpr fun i ↦
          ((T n).mem_brokenPoly.mp hr i).trans ((Nat.le_add_left 1 m).trans hsk), ?_⟩
      rw [← hy]
      refine (Real.sqrt_le_sqrt hrB).trans_eq ?_
      rw [Real.sqrt_mul hB, Real.sqrt_sq (by positivity), zero_add, pow_one, mul_assoc]
  have hsq := (T n).norm_sub_brokenPolyToLp_sq
    (Lp.memLp (W1p.value (u : W1p volume (T n).domainOpens 2))) v
  rw [Lp.toLp_coeFn] at hsq
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine hdual.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h (T n) hcell w hw hu v hv) (by positivity)) (by positivity)).trans_eq ?_)
  ring

end TauCeti
