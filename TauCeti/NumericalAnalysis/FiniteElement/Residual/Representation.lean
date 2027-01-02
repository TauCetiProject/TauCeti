/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Divergence
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.NumericalAnalysis.FiniteElement.Green
public import TauCeti.NumericalAnalysis.FiniteElement.Residual.Estimator
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.Conformity

/-!
# Residual representation of the Galerkin error

Let `M` be a conforming simplicial mesh of `ℝⁿ⁺¹` with open mesh domain `Ω`, and let `A` be a
coefficient matrix field that is constant, equal to `D_i`, on the open cell `K_i`. For the energy
form `a(w, v) = ∫_Ω ⟪A ∇w, ∇v⟫` this file proves:

* `TauCeti.SimplicialMesh.energyFormH1_zero_zero_eq_sub_of_ae_eq_polynomialEvalₗ`: if `u_h` is the
  polynomial `q_i` on every cell, then for `v ∈ H¹₀(Ω)`
  `a(u_h, v) = ½ ∑_{(i, a)} ∫_{F_{i,a}} [D ∇q]_{i,a} Tr_{i,a} v - ∑_i ∫_{K_i} div(D_i ∇q_i) v`;
* `TauCeti.SimplicialMesh.dirichletForcing_sub_energyFormH1_eq_sum_sub_of_ae_eq_polynomialEvalₗ`:
  for `f ∈ L²(Ω)` the residual `∫_Ω f v - a(u_h, v)` is therefore
  `∑_i ∫_{K_i} (f + div(D_i ∇q_i)) v - ½ ∑_{(i, a)} ∫_{F_{i,a}} [D ∇q]_{i,a} Tr_{i,a} v`;
* `TauCeti.SimplicialMesh.energyFormH1_sub_eq_sum_sub_of_ae_eq_polynomialEvalₗ`: if moreover
  `u ∈ H¹(Ω)` satisfies the weak equation of `-div(A ∇u) = f` against `H¹₀(Ω)`, for instance if `u`
  is the weak solution of the Dirichlet problem, then the error has the **residual representation**
  `a(u - u_h, v) = ∑_i ∫_{K_i} (f + div(D_i ∇q_i)) v - ½ ∑_{(i, a)} ∫_{F_{i,a}} [D ∇q]_{i,a} Tr v`,
  with `Tr = Tr_{i,a}`;
* `TauCeti.SimplicialMesh.energyFormH1_sub_eq_sum_sub_of_continuousOn`: if `v` is represented by a
  function continuous on the closed mesh domain, such as a finite element function, that function
  replaces its traces, and the jumps are the polynomials `TauCeti.SimplicialMesh.normalFluxJump`;
  `TauCeti.SimplicialMesh.dirichletForcing_sub_energyFormH1_eq_sum_sub_of_continuousOn` is the same
  for the residual.

Here `(i, a)` runs over the oriented facets, the facet `F_{i,a}` of the cell `i` opposite its
vertex `a`, `Tr_{i,a} v` is the trace on `F_{i,a}` of the restriction of `v` to `K_i`, and the
jump of the normal flux `[D ∇q]_{i,a} = ⟪D_i ∇q_i - D_j ∇q_j, ν_{i,a}⟫` is taken with the outward
unit normal `ν_{i,a}` of `K_i` and the cell `j` across the facet, and is `0` on a boundary facet.
The cell residual `f + div(D_i ∇q_i)` uses the formal divergence of the polynomial flux
`D_i ∇q_i`, the vector of polynomials `(D_i.map C) *ᵥ polyGradient q_i`.

The two residuals, of the cells and of the facets, are what the residual a posteriori error
estimator measures, and the representation is the starting point of its reliability and
efficiency estimates.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, (34.10)–(34.11), p. 146.
* R. Verfürth, *A Posteriori Error Estimation Techniques for Finite Element Methods*, Oxford
  University Press, 2013, §1.4.3, (1.10), p. 13.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace MvPolynomial
open scoped ENNReal RealInnerProductSpace Gradient Matrix
open TauCeti.PDE

namespace TauCeti.SimplicialMesh

variable {n : ℕ} (M : SimplicialMesh (n + 1))
  {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {D : Fin M.numCells → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {q : Fin M.numCells → MvPolynomial (Fin (n + 1)) ℝ}

/-- **The energy of a piecewise polynomial, by Green's formula.** Let the coefficient field `A`
be the constant matrix `D i` on each open cell `i`, and let `u_h ∈ H¹(Ω)` be the polynomial `q i`
on each closed cell. Then for `v ∈ H¹₀(Ω)`
`a(u_h, v) = ½ ∑_{i, a} ∫_{F_{i,a}} [D ∇q]_{i,a} Tr_{i,a} v - ∑_i ∫_{K_i} div(D_i ∇q_i) v`,
where `[D ∇q]_{i,a} = ⟪D_i ∇q_i - D_j ∇q_j, ν_{i,a}⟫` is the jump of the normal flux across the
facet of the cell `i` opposite `a`, with `j` the cell across, and is `0` on a boundary facet. -/
theorem energyFormH1_zero_zero_eq_sub_of_ae_eq_polynomialEvalₗ
    (hAD : ∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i) {uh : W1p volume M.domainOpens 2}
    (huh : ∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin (n + 1)) (q i))
    {v : W1p volume M.domainOpens 2} (hv : v ∈ w1p0Submodule volume M.domainOpens 2) :
    energyFormH1 A 0 0 uh v =
      1 / 2 * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          (M.neighbor i a).elim 0 (fun j ↦
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) x) -
              Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin (n + 1)) (q j)) x),
              (M.cell i).facetNormal a⟫) *
            (M.cell i).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a
              (W1p.restrictL (M.cellOpen_le_domainOpens i) v) x ∂μHE[n] -
        ∑ i, ∫ x in (M.cell i).closedInterior,
          polynomialEvalₗ (Fin (n + 1)) (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x *
            W1p.value v x := by
  have hsmooth (i : Fin M.numCells) : ContDiff ℝ 1
      fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) y) := by
    rw [toEuclideanCLM_gradient_polynomialEvalₗ]
    exact contDiff_piLp' 2 fun l ↦ (((D i).map C *ᵥ polyGradient (q i)) l).contDiff_polynomialEvalₗ
  have hgreen := M.sum_setIntegral_trace_fderiv_mul_eq_sub ENNReal.ofNat_ne_top
    (fun i x _ ↦ (hsmooth i).contDiffAt) hv
  simp only [toEuclideanCLM_gradient_polynomialEvalₗ, trace_fderiv_toLp_polynomialEvalₗ] at hgreen
  -- On each cell the weak gradient of `u_h` is the gradient of `q i`.
  have hG : energyFormH1 A 0 0 uh v = ∑ i, ∫ x in (M.cell i).closedInterior,
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) x),
        W1p.gradient v x⟫ := by
    rw [M.energyFormH1_zero_zero_eq_sum_setIntegral hAD]
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    filter_upwards [M.gradient_ae_eq_of_value_ae_eq i (q i).contDiff_polynomialEvalₗ.contDiffOn
      (huh i)] with x hx
    rw [hx]
  rw [hG, hgreen]
  ring

/-- **The residual of a piecewise polynomial.** Let the coefficient field `A` be the constant matrix
`D i` on each open cell `i` of a mesh with open mesh domain `Ω`, and let `u_h ∈ H¹(Ω)` be the
polynomial `q i` on each closed cell. Then for `f ∈ L²(Ω)` and `v ∈ H¹₀(Ω)`
`∫_Ω f v - a(u_h, v)`
`  = ∑_i ∫_{K_i} (f + div(D_i ∇q_i)) v - ½ ∑_{i, a} ∫_{F_{i,a}} [D ∇q]_{i,a} Tr v`,
with the traces and jumps of
`TauCeti.SimplicialMesh.energyFormH1_zero_zero_eq_sub_of_ae_eq_polynomialEvalₗ`. No solution of the
continuous problem is needed. -/
theorem dirichletForcing_sub_energyFormH1_eq_sum_sub_of_ae_eq_polynomialEvalₗ
    (hAD : ∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i)
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {uh : W1p volume M.domainOpens 2}
    (huh : ∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin (n + 1)) (q i))
    (v : W1p0 volume M.domainOpens 2) :
    dirichletForcing f v - energyFormH1 A 0 0 uh (v : W1p volume M.domainOpens 2) =
      (∑ i, ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin (n + 1))
          (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) *
            W1p.value (v : W1p volume M.domainOpens 2) x) -
        1 / 2 * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          (M.neighbor i a).elim 0 (fun j ↦
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) x) -
              Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin (n + 1)) (q j)) x),
              (M.cell i).facetNormal a⟫) *
            (M.cell i).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a
              (W1p.restrictL (M.cellOpen_le_domainOpens i) (v : W1p volume M.domainOpens 2)) x
              ∂μHE[n] := by
  rw [dirichletForcing_apply,
    M.energyFormH1_zero_zero_eq_sub_of_ae_eq_polynomialEvalₗ hAD huh v.property,
    M.inner_eq_sum_setIntegral_mul (fun _ ↦ .rfl) (fun _ ↦ .rfl)]
  have hint (i : Fin M.numCells) (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (hg : MemLp g 2 (volume.restrict (M.cell i).closedInterior)) :
      Integrable (fun x ↦ g x * W1p.value (v : W1p volume M.domainOpens 2) x)
        (volume.restrict (M.cell i).closedInterior) :=
    hg.integrable_mul ((Lp.memLp _).mono_measure (M.restrict_closedInterior_le i))
  have hcell (i : Fin M.numCells) :
      ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin (n + 1))
          (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) *
            W1p.value (v : W1p volume M.domainOpens 2) x =
        (∫ x in (M.cell i).closedInterior, f x * W1p.value (v : W1p volume M.domainOpens 2) x) +
          ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin (n + 1))
            (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x *
              W1p.value (v : W1p volume M.domainOpens 2) x := by
    have hdiv : MemLp (polynomialEvalₗ (Fin (n + 1))
        (polyDivergence ((D i).map C *ᵥ polyGradient (q i)))) 2
        (volume.restrict (M.cell i).closedInterior) :=
      ((polyDivergence ((D i).map C *ᵥ polyGradient (q i))).contDiff_polynomialEvalₗ
        (n := 0)).continuous.continuousOn.memLp_restrict_of_subset_isCompact
          (M.cell i).isCompact_closedInterior (M.cell i).isClosed_closedInterior.measurableSet
          subset_rfl _
    simp_rw [add_mul]
    exact integral_add (hint i _ ((Lp.memLp f).mono_measure (M.restrict_closedInterior_le i)))
      (hint i _ hdiv)
  simp only [hcell, Finset.sum_add_distrib]
  ring

/-- **Residual representation of the Galerkin error.** Let the coefficient field `A` be the
constant matrix `D i` on each open cell `i` of a mesh with open mesh domain `Ω`, let `u ∈ H¹(Ω)`
satisfy `a(u, w) = ∫_Ω f w` for all `w ∈ H¹₀(Ω)`, and let `u_h ∈ H¹(Ω)` be the polynomial `q i` on
each closed cell. No boundary values are imposed on `u`. Then for `v ∈ H¹₀(Ω)`
`a(u - u_h, v) = ∑_i ∫_{K_i} (f + div(D_i ∇q_i)) v - ½ ∑_{i, a} ∫_{F_{i,a}} [D ∇q]_{i,a} Tr v`,
with `Tr = Tr_{i,a}` the trace on the facet `F_{i,a}` of the restriction of `v` to `K_i`, and
where `[D ∇q]_{i,a} = ⟪D_i ∇q_i - D_j ∇q_j, ν_{i,a}⟫` is the jump of the normal flux across the
facet of the cell `i` opposite `a`, with `j` the cell across, and is `0` on a boundary facet. -/
theorem energyFormH1_sub_eq_sum_sub_of_ae_eq_polynomialEvalₗ
    (hAD : ∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i)
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u uh : W1p volume M.domainOpens 2}
    (hu : ∀ w : W1p0 volume M.domainOpens 2,
      energyFormH1 A 0 0 u (w : W1p volume M.domainOpens 2) = dirichletForcing f w)
    (huh : ∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin (n + 1)) (q i))
    (v : W1p0 volume M.domainOpens 2) :
    energyFormH1 A 0 0 (u - uh) (v : W1p volume M.domainOpens 2) =
      (∑ i, ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin (n + 1))
          (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) *
            W1p.value (v : W1p volume M.domainOpens 2) x) -
        1 / 2 * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          (M.neighbor i a).elim 0 (fun j ↦
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) x) -
              Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin (n + 1)) (q j)) x),
              (M.cell i).facetNormal a⟫) *
            (M.cell i).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a
              (W1p.restrictL (M.cellOpen_le_domainOpens i) (v : W1p volume M.domainOpens 2)) x
              ∂μHE[n] := by
  rw [M.energyFormH1_zero_zero_sub_left hAD, hu,
    M.dirichletForcing_sub_energyFormH1_eq_sum_sub_of_ae_eq_polynomialEvalₗ hAD huh]

/-- **The residual of a piecewise polynomial against continuous test functions.** In the situation
of `TauCeti.SimplicialMesh.dirichletForcing_sub_energyFormH1_eq_sum_sub_of_ae_eq_polynomialEvalₗ`,
on a mesh of dimension `d ≥ 1`, let `w ∈ H¹₀(Ω)` be represented by a function `v` that is continuous
on the closed mesh domain. Then
`∫_Ω f w - a(u_h, w) = ∑_i ∫_{K_i} (f + div(D_i ∇q_i)) v - ½ ∑_{i, a} ∫_{F_{i,a}} J_{i,a} v`, with
`J_{i,a}` the jump `TauCeti.SimplicialMesh.normalFluxJump` of the normal flux of `u_h`. -/
theorem dirichletForcing_sub_energyFormH1_eq_sum_sub_of_continuousOn {d : ℕ} [NeZero d]
    (M : SimplicialMesh d)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ} {q : Fin M.numCells → MvPolynomial (Fin d) ℝ}
    (hAD : ∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i)
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {uh : W1p volume M.domainOpens 2}
    (huh : ∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin d) (q i))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContinuousOn v M.domain)
    {w : W1p0 volume M.domainOpens 2}
    (hw : W1p.value (w : W1p volume M.domainOpens 2) =ᵐ[volume.restrict M.domainOpens] v) :
    dirichletForcing f w - energyFormH1 A 0 0 uh (w : W1p volume M.domainOpens 2) =
      (∑ i, ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin d)
          (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) * v x) -
        1 / 2 * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x * v x ∂μHE[d - 1] := by
  obtain _ | n := d
  · exact absurd rfl (NeZero.ne 0)
  rw [M.dirichletForcing_sub_energyFormH1_eq_sum_sub_of_ae_eq_polynomialEvalₗ hAD huh w]
  refine congrArg₂ (fun s t ↦ s - 1 / 2 * t) (Finset.sum_congr rfl fun i _ ↦ ?_)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_)
  · exact integral_congr_ae ((M.ae_restrict_domainOpens_iff.1 hw i).mono fun x hx ↦ by
      simp only [hx])
  · -- The trace of a continuous representative is its restriction to the facet.
    have hle := M.cellOpen_le_domainOpens i
    have htr := (M.cell i).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin
      ENNReal.ofNat_ne_top a
      (hv.mono ((closure_minimal (M.cell i).cellOpen_subset_closedInterior
        (M.cell i).isClosed_closedInterior).trans (M.closedInterior_subset_domain i)))
      ((W1p.value_restrictL_ae hle (w : W1p volume M.domainOpens 2)).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hle) hw))
    refine integral_congr_ae (htr.mono fun x hx ↦ ?_)
    simp only [hx, polynomialEvalₗ_normalFluxJump]

/-- **Residual representation against continuous test functions.** In the situation of
`TauCeti.SimplicialMesh.energyFormH1_sub_eq_sum_sub_of_ae_eq_polynomialEvalₗ`, on a mesh of
dimension `d ≥ 1`, let `w ∈ H¹₀(Ω)` be represented by a function `v` that is continuous on the
closed mesh domain, for instance by a Lagrange function. Then
`a(u - u_h, w) = ∑_i ∫_{K_i} (f + div(D_i ∇q_i)) v - ½ ∑_{i, a} ∫_{F_{i,a}} J_{i,a} v`, with
`J_{i,a}` the jump `TauCeti.SimplicialMesh.normalFluxJump` of the normal flux of `u_h`. -/
theorem energyFormH1_sub_eq_sum_sub_of_continuousOn {d : ℕ} [NeZero d] (M : SimplicialMesh d)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ} {q : Fin M.numCells → MvPolynomial (Fin d) ℝ}
    (hAD : ∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i)
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {u uh : W1p volume M.domainOpens 2}
    (hu : ∀ w : W1p0 volume M.domainOpens 2,
      energyFormH1 A 0 0 u (w : W1p volume M.domainOpens 2) = dirichletForcing f w)
    (huh : ∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin d) (q i))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContinuousOn v M.domain)
    {w : W1p0 volume M.domainOpens 2}
    (hw : W1p.value (w : W1p volume M.domainOpens 2) =ᵐ[volume.restrict M.domainOpens] v) :
    energyFormH1 A 0 0 (u - uh) (w : W1p volume M.domainOpens 2) =
      (∑ i, ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin d)
          (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) * v x) -
        1 / 2 * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x * v x ∂μHE[d - 1] := by
  rw [M.energyFormH1_zero_zero_sub_left hAD, hu,
    M.dirichletForcing_sub_energyFormH1_eq_sum_sub_of_continuousOn hAD huh hv hw]

end TauCeti.SimplicialMesh
