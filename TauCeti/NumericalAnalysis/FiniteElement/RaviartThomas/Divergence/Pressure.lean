/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import TauCeti.MeasureTheory.Integral.Bochner.MeanZero
import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Orthogonal
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.Stability

/-!
# Spurious pressures for Raviart–Thomas elements

A pressure pairs to zero with all divergences of conforming order-`k` fields exactly
when its moments through degree `k` vanish on each cell. Thus raising only the pressure
degree in the mixed diffusion problem destroys the inf-sup bound and leaves the pressure
undetermined. These obstructions hold on each nonempty mesh, independently of its shape.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, discrete problem (51.21) and Lemma 51.10, p. 387,
  for the matching degrees.
-/

public section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) {k m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ
local notation "μ" => volume.restrict (M.domainOpens : Set E)

/-- The annihilator in L² of all conforming discrete divergences is precisely the
orthogonal complement of the broken pressure space of matching degree. -/
theorem mem_orthogonal_brokenPolyLp_iff_inner_rtDivergenceGraph_eq_zero {p : Lp ℝ 2 μ} :
    p ∈ (M.brokenPolyLp 2 k)ᗮ ↔ ∀ v q, (v, q) ∈ M.rtDivergenceGraph k → ⟪q, p⟫ = 0 := by
  constructor
  · exact fun hp _ _ hv ↦ Submodule.inner_right_of_mem_orthogonal
      (M.rtDivergenceGraph_le_prod k hv).2 hp
  intro h
  -- A single finite mesh always admits a common shape bound.
  obtain ⟨ρ, hρ⟩ := (Set.finite_range fun i ↦
    (M.cell i).cellDiam / (M.cell i).cellInball).bddAbove
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_inner_rtDivergenceGraph_le (d := d) k ρ
  have hb (i) : (M.cell i).cellDiam ≤ ρ * (M.cell i).cellInball :=
    (div_le_iff₀ (M.cell i).cellInball_pos).mp (hρ (Set.mem_range_self i))
  rw [← Submodule.starProjection_apply_eq_zero_iff, ← norm_le_zero_iff]
  refine (hC M hb (Submodule.starProjection_apply_mem _ p) (R := 0) le_rfl ?_).trans
    (by simp)
  intro v q hv
  rw [Submodule.inner_starProjection_right_of_mem (M.rtDivergenceGraph_le_prod k hv).2,
    h v q hv, zero_mul]

/-- Every broken polynomial of degree at most `k` is the cellwise divergence of
a conforming Raviart–Thomas field of order `k`. -/
theorem exists_mem_rtFamilies_polyDivergence_eq {q : Fin M.numCells → P}
    (hq : q ∈ M.brokenPoly k) :
    ∃ τ ∈ M.rtFamilies k, (fun i ↦ polyDivergence (τ i)) = q := by
  let D := (M.rtDivergenceGraph k).map (LinearMap.snd ℝ _ _)
  have : Module.Finite ℝ (M.rtDivergenceGraph k) := by
    rw [rtDivergenceGraph_def]
    infer_instance
  have hD : M.brokenPolyLp 2 k ≤ D := by
    rw [← Submodule.orthogonal_le_orthogonal_iff]
    intro p hp
    apply M.mem_orthogonal_brokenPolyLp_iff_inner_rtDivergenceGraph_eq_zero.mpr
    exact fun v g hv ↦ Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_map.mpr ⟨(v, g), hv, rfl⟩) hp
  obtain ⟨⟨v, g⟩, hv, he⟩ := Submodule.mem_map.mp (hD (M.brokenPolyToLp_mem_brokenPolyLp.mpr hq))
  obtain ⟨τ, hτ, -, hd⟩ := M.mem_rtDivergenceGraph_iff.mp hv
  exact ⟨τ, hτ, M.brokenPolyToLp_injective 2 (hd.trans he)⟩

/-- Testing arbitrary cell functions against the divergences of all global
Raviart–Thomas fields of order `k` detects exactly their moments through degree `k`. -/
theorem sum_setIntegral_polyDivergence_mul_eq_zero_iff {u : Fin M.numCells → E → ℝ} :
    (∀ τ ∈ M.rtFamilies k, ∑ i, ∫ x in (M.cell i).closedInterior,
      polynomialEvalₗ (Fin d) (polyDivergence (τ i)) x * u i x = 0) ↔
    ∀ i (r : P), r.totalDegree ≤ k →
      ∫ x in (M.cell i).closedInterior, u i x * polynomialEvalₗ (Fin d) r x = 0 := by
  have h := M.sum_setIntegral_mul_brokenPoly_eq_iff (k := k) (u := u) (v := fun _ _ ↦ 0)
  simp only [zero_mul, integral_zero, Finset.sum_const_zero] at h
  rw [← h]
  constructor
  · intro ht q hq
    obtain ⟨τ, hτ, rfl⟩ := M.exists_mem_rtFamilies_polyDivergence_eq hq
    simpa only [mul_comm] using ht τ hτ
  · intro ht τ hτ
    simpa only [mul_comm] using ht _ (M.polyDivergence_mem_brokenPoly (M.mem_rtFamilies.mp hτ).1)

/-- A nonzero pressure invisible to all conforming flux tests exists exactly when
the mesh has a cell and the pressure degree `m` exceeds the Raviart–Thomas order `k`. -/
theorem exists_ne_zero_sum_setIntegral_polyDivergence_mul_eq_zero_iff :
    (∃ q ∈ M.brokenPoly m, q ≠ 0 ∧ ∀ τ ∈ M.rtFamilies k,
      ∑ i, ∫ x in (M.cell i).closedInterior,
        polynomialEvalₗ (Fin d) (polyDivergence (τ i)) x * polynomialEvalₗ (Fin d) (q i) x = 0) ↔
      0 < M.numCells ∧ k < m := by
  simp only [M.sum_setIntegral_polyDivergence_mul_eq_zero_iff]
  constructor
  · rintro ⟨q, hq, hne, ho⟩
    obtain ⟨i, -⟩ := Function.ne_iff.mp hne
    refine ⟨i.pos, lt_of_not_ge fun hmk ↦ hne ?_⟩
    -- At matching or lower degree, the pressure tests against itself on each cell.
    apply (map_eq_zero_iff _ (M.brokenPolyToLp_injective 2)).mp
    rw [← norm_eq_zero, ← sq_eq_zero_iff, M.norm_brokenPolyToLp_sq]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simpa only [sq] using ho j (q j) ((M.mem_brokenPoly.mp hq j).trans hmk)
  · rintro ⟨hM, hkm⟩
    obtain ⟨q, hq, ho⟩ := M.exists_brokenPolyToLp_mem_orthogonal hkm
    refine ⟨q, M.mem_brokenPoly.mpr fun i ↦ (hq i).le, ?_,
      (M.mem_orthogonal_brokenPolyLp_iff (M.coeFn_brokenPolyToLp 2 q)).mp ho⟩
    rintro rfl
    exact (Nat.zero_le k |>.trans_lt hkm).ne (by simpa using hq ⟨0, hM⟩)

/-- **Failure of the inf-sup condition for higher pressure degree.** Even without
any norm constraint on the test field, no positive lifting constant works. -/
theorem not_exists_raviartThomas_infSup_of_lt (hM : 0 < M.numCells) (hkm : k < m) :
    ¬ ∃ β > (0 : ℝ), ∀ q ∈ M.brokenPoly m, ∃ τ ∈ M.rtFamilies k,
      β * (∑ i, ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (q i) x ^ 2) ≤
        ∑ i, ∫ x in (M.cell i).closedInterior,
          polynomialEvalₗ (Fin d) (polyDivergence (τ i)) x * polynomialEvalₗ (Fin d) (q i) x := by
  rintro ⟨β, hβ, htest⟩
  obtain ⟨q, hq, hne, ho⟩ :=
    M.exists_ne_zero_sum_setIntegral_polyDivergence_mul_eq_zero_iff.mpr ⟨hM, hkm⟩
  obtain ⟨τ, hτ, hle⟩ := htest q hq
  rw [ho τ hτ, ← M.norm_brokenPolyToLp_sq] at hle
  have hpos := norm_pos_iff.mpr ((map_ne_zero_iff _ (M.brokenPolyToLp_injective 2)).mpr hne)
  exact (mul_pos hβ (sq_pos_of_pos hpos)).not_ge hle

/-- **Nonuniqueness of the mixed Poisson pressure for higher pressure degree.**
For fixed flux `σ` and compliance `C`, any pressure satisfying the constitutive
equation can be replaced by a distinct one in the same space. The conservation
equation only involves the flux and load, so it is unchanged. -/
theorem exists_ne_of_mixedPoisson_flux_eq_of_lt (hM : 0 < M.numCells) (hkm : k < m)
    {C : E → Matrix (Fin d) (Fin d) ℝ} {σ : Fin M.numCells → Fin d → P}
    {p : Fin M.numCells → P} (hp : p ∈ M.brokenPoly m)
    (he : ∀ τ ∈ M.rtFamilies k, ∑ i, ∫ x in (M.cell i).closedInterior,
      ((∑ l, ∑ j, C x l j * polynomialEvalₗ (Fin d) (σ i j) x * polynomialEvalₗ (Fin d) (τ i l) x) -
        polynomialEvalₗ (Fin d) (polyDivergence (τ i)) x * polynomialEvalₗ (Fin d) (p i) x) = 0) :
    ∃ p' ∈ M.brokenPoly m, p' ≠ p ∧ ∀ τ ∈ M.rtFamilies k,
      ∑ i, ∫ x in (M.cell i).closedInterior,
        ((∑ l, ∑ j, C x l j * polynomialEvalₗ (Fin d) (σ i j) x *
          polynomialEvalₗ (Fin d) (τ i l) x) -
          polynomialEvalₗ (Fin d) (polyDivergence (τ i)) x * polynomialEvalₗ (Fin d) (p' i) x) =
        0 := by
  obtain ⟨q, hq, hne, ho⟩ :=
    M.exists_ne_zero_sum_setIntegral_polyDivergence_mul_eq_zero_iff.mpr ⟨hM, hkm⟩
  refine ⟨p + q, (M.brokenPoly m).add_mem hp hq, by simpa using hne, fun τ hτ ↦ ?_⟩
  have hm := M.sum_setIntegral_polyDivergence_mul_eq_zero_iff.mp ho
  have hd := M.polyDivergence_mem_brokenPoly (M.mem_rtFamilies.mp hτ).1
  rw [← he τ hτ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, map_add, mul_add, ← sub_sub]
  apply integral_sub_eq_left_of_integral_eq_zero
  · simpa only [IntegrableOn, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      (M.cell i).integrableOn_polynomialEvalₗ_mul (polyDivergence (τ i)) (q i)
  · simpa only [mul_comm] using hm i _ (M.mem_brokenPoly.mp hd i)

end TauCeti.SimplicialMesh
