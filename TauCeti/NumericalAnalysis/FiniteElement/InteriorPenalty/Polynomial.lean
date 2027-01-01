/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Error
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.MvPolynomial.Divergence

/-!
# Polynomial reproduction by the symmetric interior penalty method

For a piecewise polynomial with matching normal derivatives, the flux against test
jumps cancels the boundary terms from integration by parts. If its own jumps vanish,
including the boundary traces, the full SIPG form therefore tests its negative
cellwise Laplacian, for every penalty parameter.

In particular a polynomial of degree at most the trial degree with zero boundary
values solves the discrete problem. Above the coercivity threshold the discrete
solution agrees with this polynomial on every cell. Testing a coordinate function
against itself with zero penalty gives minus the volume of the mesh region.

The assembly step uses `SimplicialMesh.sipgAction_eq_sum` with the broken gradient.
The cell calculation uses `Affine.Simplex.setIntegral_trace_fderiv_mul_eq_sum_sub`
with the polynomial field `polyGradient`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic
  and Mixed PDEs*, Springer, 2021, (38.4), Lemmas 38.2 and 38.6, pp. 201–203.
-/

public section

open MeasureTheory MvPolynomial Set
open scoped Gradient

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] {M : SimplicialMesh d} {k : ℕ} {c η : ℝ}

local notation "𝒫" => MvPolynomial (Fin d) ℝ

/-- Green's identity against broken tests. When the outgoing normal derivatives on
opposite sides of each interior facet sum to zero, the SIPG flux accounts for all
the cell boundary terms, even if the values of the trial polynomials jump. -/
theorem brokenGradientForm_sub_sipgFlux_eq_of_normalDerivPoly_ae_eq_neg {u : M.CellPolynomials}
    (hn : ∀ {i a j b}, M.neighborFacet i a = some (j, b) →
      polynomialEvalₗ (Fin d) ((M.cell j).normalDerivPoly b (u j))
        =ᵐ[μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior]
          -polynomialEvalₗ (Fin d) ((M.cell i).normalDerivPoly a (u i)))
    (v : M.CellPolynomials) :
    M.brokenGradientForm u v - M.sipgFlux u v =
      ∑ i, ∫ x in (M.cell i).closedInterior,
        -polynomialEvalₗ (Fin d) (laplacian (u i)) x * polynomialEvalₗ (Fin d) (v i) x := by
  let φ i a := polynomialEvalₗ (Fin d) ((M.cell i).normalDerivPoly a (u i))
  have hint (i a) : IntegrableOn (φ i a) ((M.cell i).faceOpposite a).closedInterior
      μHE[d - 1] :=
    memLp_one_iff_integrable.mp
      (((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_polynomialEvalₗ _ 1)
  have h := M.sipgAction_eq_sum hint hn (M.brokenGradientL2 u) v
  rw [sipgAction_def, ← inner_brokenGradientL2, ← brokenGradientForm_eq_inner] at h
  rw [sipgFlux_eq_sum_normalDerivPoly]
  simp only [Affine.Simplex.polynomialL2_apply]
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  -- On this cell replace the assembled gradient by the actual polynomial field.
  have hgrad := (M.cell i).setIntegral_trace_fderiv_mul_eq_sum_sub finrank_euclideanSpace_fin
    (fun _ _ ↦ (contDiff_toLp_polynomialEvalₗ (polyGradient (u i))).contDiffAt)
    (fun _ _ ↦ (v i).contDiff_polynomialEvalₗ.contDiffAt)
  simp only [trace_fderiv_toLp_polynomialEvalₗ, polyDivergence_apply, ← normalComp_eq_inner,
    fderiv_polynomialEvalₗ_apply, normalComp_def, polyGradient_apply] at hgrad
  simp only [φ, Affine.Simplex.polynomialEvalₗ_normalDerivPoly, normalComp_def,
    polyGradient_apply, laplacian_apply, neg_mul, integral_neg, hgrad, neg_sub]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_brokenGradientL2 u i] with x hx
  simp only [hx, mul_comm]

/-- A broken trial function with zero jump, including zero boundary trace, contributes
neither the transposed flux nor the penalty term to the SIPG form. -/
theorem sipgForm_eq_of_jumpPoly_eq_zero {u : M.CellPolynomials}
    (hu : ∀ i a, EqOn (polynomialEvalₗ (Fin d) (M.jumpPoly i a u)) 0
      ((M.cell i).faceOpposite a).closedInterior) (η : ℝ) (v : M.CellPolynomials) :
    M.sipgForm η u v = M.brokenGradientForm u v - M.sipgFlux u v := by
  have hz (i a) (p : 𝒫) :
      ((M.cell i).faceOpposite a).polynomialL2 p (M.jumpPoly i a u) = 0 := by
    rw [Affine.Simplex.polynomialL2_apply]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hu i a hx]
  rw [sipgForm_apply, jumpForm_comm]
  simp only [sipgFlux_apply, jumpForm_apply, hz, mul_zero, Finset.sum_const_zero, sub_zero,
    add_zero]

/-- For a polynomial with zero boundary values the squared SIPG error against any
broken polynomial is the squared energy norm of their difference. -/
theorem sipgErrorSq_eq_sipgNormSq_sub_of_eqOn_frontier {p : 𝒫}
    (hp : EqOn (polynomialEvalₗ (Fin d) p) 0 (frontier M.domain)) (v : M.CellPolynomials) :
    M.sipgErrorSq (∇ (polynomialEvalₗ (Fin d) p)) v =
      M.sipgNormSq ((fun _ ↦ p) - v) := by
  rw [sipgErrorSq_def, sipgNormSq_apply, brokenGradientForm_eq_sum_setIntegral]
  congr 1
  · simp only [gradient_apply_eq_fderiv_apply_single, fderiv_polynomialEvalₗ_single,
      Pi.sub_apply, map_sub, sq]
  · rw [jumpForm_apply, jumpForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Affine.Simplex.polynomialL2_apply, Affine.Simplex.polynomialL2_apply]
    refine congrArg (_ * ·) (setIntegral_congr_fun
      ((M.cell i).faceOpposite a).isCompact_closedInterior.measurableSet fun x hx ↦ ?_)
    simp only [map_sub, Pi.sub_apply, M.eqOn_jumpPoly_zero_iff.mpr hp i a hx, Pi.zero_apply,
      zero_sub, neg_mul_neg]

/-- A polynomial of degree at most `k` with zero boundary values solves the degree-`k`
SIPG equations for its negative Laplacian, independently of the penalty. -/
theorem isSipgSolution_of_eqOn_frontier {p : 𝒫} (hk : p.totalDegree ≤ k)
    (hp : EqOn (polynomialEvalₗ (Fin d) p) 0 (frontier M.domain)) (η : ℝ) :
    M.IsSipgSolution k η (-polynomialEvalₗ (Fin d) (laplacian p)) (fun _ ↦ p) := by
  refine ⟨M.mem_brokenPoly.mpr fun _ ↦ hk, fun v _ ↦ ?_⟩
  rw [sipgForm_eq_of_jumpPoly_eq_zero (M.eqOn_jumpPoly_zero_iff.mpr hp)]
  apply brokenGradientForm_sub_sipgFlux_eq_of_normalDerivPoly_ae_eq_neg
  intro i a j b h
  rw [M.normalDerivPoly_eq_neg_of_neighborFacet_eq_some h, map_neg]

/-- **Polynomial reproduction.** Above the coercivity threshold, the SIPG solution
for the negative Laplacian of a polynomial of degree at most `k` that vanishes on
the boundary equals that polynomial on each cell. -/
theorem isSipgSolution_iff_eq_of_eqOn_frontier (hd : 2 ≤ d) (htr : M.HasGradTrace k c)
    (hη : (d + 1) * c ^ 2 < η) {p : 𝒫} (hk : p.totalDegree ≤ k)
    (hp : EqOn (polynomialEvalₗ (Fin d) p) 0 (frontier M.domain)) {u : M.CellPolynomials} :
    M.IsSipgSolution k η (-polynomialEvalₗ (Fin d) (laplacian p)) u ↔ u = fun _ ↦ p := by
  have hs := isSipgSolution_of_eqOn_frontier hk hp η
  refine ⟨fun hu ↦ ?_, fun he ↦ he.symm ▸ hs⟩
  have hf := ((laplacian p).contDiff_polynomialEvalₗ (n := 0)).continuous.neg
  exact (existsUnique_isSipgSolution hd htr hη fun i ↦
    hf.continuousOn.integrableOn_compact (M.cell i).isCompact_closedInterior).unique hu hs

variable (M) in
/-- Without a penalty each coordinate has SIPG energy equal to minus the volume
of the mesh region. The two flux terms each equal the full gradient energy. -/
@[simp]
theorem sipgForm_zero_X (l : Fin d) :
    M.sipgForm 0 (fun _ ↦ X l) (fun _ ↦ X l) = -volume.real M.domain := by
  let u : M.CellPolynomials := fun _ ↦ X l
  have hflux : M.brokenGradientForm u u - M.sipgFlux u u = 0 := by
    rw [brokenGradientForm_sub_sipgFlux_eq_of_normalDerivPoly_ae_eq_neg]
    · simp [u]
    · intro i a j b h
      simp only [u, M.normalDerivPoly_eq_neg_of_neighborFacet_eq_some h, map_neg]
      exact .rfl
  have hgrad : M.brokenGradientForm u u = volume.real M.domain := by
    have hint : IntegrableOn (fun _ ↦ (1 : ℝ)) M.domain :=
      continuousOn_const.integrableOn_compact M.isCompact_domain
    have h := M.setIntegral_domain_eq_sum hint
    rw [setIntegral_const, smul_eq_mul, mul_one] at h
    rw [brokenGradientForm_eq_sum_setIntegral, h]
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [u, pderiv_X, Pi.single_apply, polynomialEvalₗ_apply]
  rw [sipgForm_apply, hflux, ← sub_eq_zero.mp hflux, hgrad]
  simp

variable (M) in
/-- On any nonempty mesh, a nonpositive penalty admits a negative direction in every
trial space containing the coordinate functions. -/
theorem exists_mem_brokenPoly_sipgForm_neg [Nonempty (Fin M.numCells)] (hk : 1 ≤ k)
    (hη : η ≤ 0) : ∃ v ∈ M.brokenPoly k, M.sipgForm η v v < 0 := by
  obtain ⟨i⟩ := ‹Nonempty (Fin M.numCells)›
  have hvol : 0 < volume.real M.domain := by
    rw [measureReal_def]
    have hi := (M.cell i).interior_closedInterior_nonempty finrank_euclideanSpace_fin
    have h := hi.mono (interior_mono (M.closedInterior_subset_domain i))
    exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume h).ne'
      M.isCompact_domain.measure_lt_top.ne
  let v : M.CellPolynomials := fun _ ↦ X 0
  refine ⟨v, M.mem_brokenPoly.mpr fun _ ↦ by simpa [v] using hk, ?_⟩
  calc
    M.sipgForm η v v ≤ M.sipgForm 0 v v := by
      rw [sipgForm_apply, sipgForm_apply]
      gcongr
      exact M.jumpForm_self_nonneg v
    _ = -volume.real M.domain := M.sipgForm_zero_X 0
    _ < 0 := neg_neg_of_pos hvol

end TauCeti.SimplicialMesh
