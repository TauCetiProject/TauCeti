/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space
public import TauCeti.NumericalAnalysis.FiniteElement.Residual.Estimator
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialGreen
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm

/-!
# The residual representation of the discretization error

Let `u ∈ H¹(Ω)` satisfy `∫_Ω (A ∇u) · ∇w = ∫_Ω f w` for all `w ∈ H¹₀(Ω)` on the domain `Ω` of a
simplicial mesh of dimension `d ≥ 2`, with a coefficient matrix `A` that equals a constant matrix
`D_K` on each open cell `K`, and let `u_h ∈ H¹(Ω)` be a polynomial `q_K` on each cell. Integrating
by parts cell by cell expresses the error `u - u_h` through quantities that can be computed from `f`
and `u_h`: for every Lagrange function `v` vanishing on `∂Ω`,

`∫_Ω (A ∇(u - u_h)) · ∇v = ∑_K ∫_K (f + div (D_K ∇q_K)) v - ½ ∑_K ∑_F ∫_F J_{K,F} v`,

where `J_{K,F}` is the jump of the normal flux of `u_h` over the facet `F` of `K`
(`TauCeti.SimplicialMesh.energyFormH1_sub_eq_sum_residual`). An interior facet occurs twice in the
last sum, once for each adjacent cell, and boundary facets contribute zero. No symmetry or
ellipticity of the coefficient is needed, and `u_h` need not be a Galerkin solution.

## Main results

* `TauCeti.SimplicialMesh.gradient_ae_eq_of_value_ae_eq`: the weak gradient on a cell of a function
  that is `C¹` there;
* `TauCeti.SimplicialMesh.setIntegral_domainOpens_eq_sum`: an integral over the domain is the sum of
  the integrals over the cells;
* `TauCeti.SimplicialMesh.energyFormH1_eq_sum_setIntegral`: the energy form of a piecewise constant
  coefficient;
* `TauCeti.SimplicialMesh.energyFormH1_sub_eq_sum_residual`: the residual representation.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Chapter 34.
* R. Verfürth, *A Posteriori Error Estimation Techniques for Finite Element Methods*, Oxford
  University Press, 2013, Chapter 1.
-/

public section

open MeasureTheory MvPolynomial Set TopologicalSpace TauCeti.PDE
open scoped Gradient RealInnerProductSpace Matrix

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- If a Sobolev function on the domain of a mesh agrees almost everywhere on a cell with a `C¹`
function `g`, then its weak gradient on that cell is `∇g`. -/
theorem gradient_ae_eq_of_value_ae_eq (i : Fin M.numCells) {p : ENNReal} [Fact (1 ≤ p)]
    {u : W1p volume M.domainOpens p} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    (hu : W1p.value u =ᵐ[volume.restrict (M.cell i).closedInterior] g) :
    W1p.gradient u =ᵐ[volume.restrict (M.cell i).closedInterior] ∇ g := by
  have hle := M.cellOpen_le_domainOpens i
  have hK : volume.restrict (M.cell i).closedInterior =
      volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Affine.Simplex.coe_cellOpen]
    exact (M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume
  rw [hK] at hu ⊢
  exact (W1p.gradient_restrictL_ae hle u).symm.trans (W1p.gradient_ae_eq_of_contDiffOn _
    hg.contDiffOn ((W1p.value_restrictL_ae hle u).trans hu))

/-- Lebesgue measure on a closed cell is dominated by Lebesgue measure on the open domain of the
mesh: the frontier of the cell is null. -/
theorem restrict_closedInterior_le_restrict_domainOpens (i : Fin M.numCells) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.cell i).closedInterior ≤
      volume.restrict M.domainOpens := by
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume]
  exact Measure.restrict_mono (M.interior_closedInterior_subset_domainOpens i) le_rfl

/-- A property that holds almost everywhere on the open domain of a mesh holds almost everywhere on
each closed cell. -/
theorem ae_restrict_closedInterior {P : EuclideanSpace ℝ (Fin d) → Prop}
    (h : ∀ᵐ x ∂volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))), P x)
    (i : Fin M.numCells) : ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior, P x := by
  exact ae_mono (M.restrict_closedInterior_le_restrict_domainOpens i) h

section Energy

variable [NeZero d]

/-- The integral over the open domain of a mesh is the sum of the integrals over its cells. -/
theorem setIntegral_domainOpens_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : IntegrableOn g M.domainOpens) :
    ∫ x in M.domainOpens, g x = ∑ i, ∫ x in (M.cell i).closedInterior, g x := by
  have hmeas : volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) =
      ∑ i, volume.restrict (M.cell i).closedInterior := by
    rw [M.restrict_domainOpens, M.restrict_domain, Measure.sum_fintype]
  rw [IntegrableOn, hmeas] at hg
  rw [hmeas, integral_finsetSum_measure fun i hi ↦ (integrable_finsetSum_measure.1 hg) i hi]

variable {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ}

omit [NeZero d] in
/-- For a constant matrix `B` and `u, w ∈ H¹(Ω)`, the function `∇w · B ∇u` is integrable on every
cell. -/
theorem integrableOn_dotProduct_mulVec_gradient (B : Matrix (Fin d) (Fin d) ℝ)
    (u w : W1p volume M.domainOpens 2) (i : Fin M.numCells) :
    IntegrableOn (fun x ↦ W1p.gradient w x ⬝ᵥ (B *ᵥ W1p.gradient u x))
      (M.cell i).closedInterior := by
  suffices h : IntegrableOn (fun x ↦ W1p.gradient w x ⬝ᵥ (B *ᵥ W1p.gradient u x))
      M.domainOpens from
    Integrable.mono_measure h (M.restrict_closedInterior_le_restrict_domainOpens i)
  have hu := (Matrix.toEuclideanCLM (𝕜 := ℝ) B).comp_memLp' (Lp.memLp (W1p.gradient u))
  refine (hu.integrable_inner_of_holderConjugate (Lp.memLp (W1p.gradient w))).congr
    (ae_of_all _ fun x ↦ ?_)
  simp [PiLp.inner_apply, dotProduct, Matrix.ofLp_toEuclideanCLM]

/-- **The energy form cell by cell.** If the coefficient `a` equals the constant matrix `D i` on the
open cell `i`, then the energy form without lower-order terms is `∑ᵢ ∫_{Kᵢ} ∇w · D i ∇u`. -/
theorem energyFormH1_eq_sum_setIntegral (ha : ∀ i, ∀ x ∈ (M.cell i).cellOpen, a x = D i)
    (u w : W1p volume M.domainOpens 2) :
    energyFormH1 a 0 0 u w = ∑ i, ∫ x in (M.cell i).closedInterior,
      W1p.gradient w x ⬝ᵥ (D i *ᵥ W1p.gradient u x) := by
  have hcell (i : Fin M.numCells) :
      (fun x ↦ energyIntegrand (a x) 0 0 (jetField u x) (jetField w x)) =ᵐ[
        volume.restrict (M.cell i).closedInterior]
      fun x ↦ W1p.gradient w x ⬝ᵥ (D i *ᵥ W1p.gradient u x) := by
    rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
      ← Affine.Simplex.coe_cellOpen]
    filter_upwards [ae_restrict_mem (M.cell i).cellOpen.isOpen.measurableSet] with x hx
    simp [ha i x hx]
  have hint : IntegrableOn (fun x ↦ energyIntegrand (a x) 0 0 (jetField u x) (jetField w x))
      M.domainOpens := by
    rw [IntegrableOn, M.restrict_domainOpens, M.restrict_domain, Measure.sum_fintype,
      integrable_finsetSum_measure]
    exact fun i _ ↦ (M.integrableOn_dotProduct_mulVec_gradient (D i) u w i).congr (hcell i).symm
  rw [energyFormH1_def]
  exact (M.setIntegral_domainOpens_eq_sum hint).trans
    (Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (hcell i))

end Energy

section Representation

variable [NeZero d] {D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ}
  {q : Fin M.numCells → MvPolynomial (Fin d) ℝ}

/-- **From normal fluxes to jumps.** For `v` continuous on the closed domain and zero on its
frontier, the normal fluxes over all facets of all cells, tested with `v`, sum to half the sum of
the tested jumps, since an interior facet is seen from its two cells with opposite normals. -/
theorem sum_setIntegral_normalComp_eq_sum_normalFluxJump
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContinuousOn v M.domain)
    (hv0 : EqOn v 0 (frontier M.domain)) :
    ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        normalComp (polyFlux (D i) (q i)) ((M.cell i).facetNormal a) x * v x ∂μHE[d - 1] =
      2⁻¹ * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x * v x ∂μHE[d - 1] := by
  let g (p : Fin M.numCells × Fin (d + 1)) : ℝ :=
    ∫ x in ((M.cell p.1).faceOpposite p.2).closedInterior,
      normalComp (polyFlux (D p.1) (q p.1)) ((M.cell p.1).facetNormal p.2) x * v x ∂μHE[d - 1]
  -- The flux of a facet of the frontier vanishes with `v`.
  have hg (p : Fin M.numCells × Fin (d + 1)) :
      g p = (M.neighborFacet p.1 p.2).elim 0 fun _ ↦ g p := by
    cases h : M.neighborFacet p.1 p.2 with
    | some _ => rfl
    | none =>
      refine (setIntegral_congr_fun (g := fun _ ↦ 0)
        ((M.cell p.1).faceOpposite p.2).isClosed_closedInterior.measurableSet fun x hx ↦ ?_).trans
        (by simp)
      simp [hv0 ((M.neighborFacet_eq_none_iff.1 h).closedInterior_subset_frontier hx)]
  have hint (p : Fin M.numCells × Fin (d + 1)) (s : Fin d → MvPolynomial (Fin d) ℝ)
      (n : EuclideanSpace ℝ (Fin d)) : IntegrableOn (fun x ↦ normalComp s n x * v x)
        ((M.cell p.1).faceOpposite p.2).closedInterior μHE[d - 1] := by
    have hsub := ((M.cell p.1).closedInterior_faceOpposite_subset_closedInterior p.2).trans
      (M.closedInterior_subset_domain p.1)
    have hc : Continuous fun x ↦ normalComp s n x := by
      simp only [normalComp_def]
      exact continuous_finsetSum _ fun l _ ↦
        continuous_const.mul ((s l).contDiff_polynomialEvalₗ (n := 0)).continuous
    exact memLp_one_iff_integrable.1 (((M.cell p.1).faceOpposite p.2)
      |>.memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
        (hc.continuousOn.mul (hv.mono hsub)) 1)
  have hjump (p : Fin M.numCells × Fin (d + 1)) :
      ∫ x in ((M.cell p.1).faceOpposite p.2).closedInterior,
          polynomialEvalₗ (Fin d) (M.normalFluxJump D q p.1 p.2) x * v x ∂μHE[d - 1] =
        ((M.neighborFacet p.1 p.2).elim 0 fun _ ↦ g p) +
          (M.neighborFacet p.1 p.2).elim 0 g := by
    cases h : M.neighborFacet p.1 p.2 with
    | none => simp [normalFluxJump_eq_zero D q (M.neighborFacet_eq_none_iff.1 h)]
    | some r =>
      have hn : M.neighbor p.1 p.2 = some r.1 := by rw [neighbor_def, h, Option.map_some]
      simp only [polynomialEvalₗ_normalFluxJump D q hn, sub_mul, Option.elim_some]
      rw [integral_sub (hint p _ _) (hint p _ _), sub_eq_add_neg, ← integral_neg]
      simp only [g, M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h,
        M.facetNormal_eq_neg_of_neighborFacet_eq_some h]
      simp [normalComp_def]
  have hcomm := M.sum_elim_neighborFacet_comm fun p _ ↦ g p
  rw [← Fintype.sum_prod_type' (f := fun i a ↦ g (i, a)), ← Fintype.sum_prod_type' (f := fun i a ↦
    ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x * v x ∂μHE[d - 1])]
  simp only [hjump, Finset.sum_add_distrib, ← hg]
  have hs : ∑ p : Fin M.numCells × Fin (d + 1), (M.neighborFacet p.1 p.2).elim 0 g = ∑ p, g p :=
    hcomm.symm.trans (Finset.sum_congr rfl fun p _ ↦ (hg p).symm)
  rw [hs, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]

/-- The load, tested with a function that equals `v` almost everywhere, cell by cell. -/
private theorem dirichletForcing_eq_sum_setIntegral
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {w : W1p0 volume M.domainOpens 2}
    (hw : W1p.value (w : W1p volume M.domainOpens 2) =ᵐ[volume.restrict M.domainOpens] v) :
    dirichletForcing f w = ∑ i, ∫ x in (M.cell i).closedInterior, f x * v x := by
  have hfw : IntegrableOn (fun x ↦ f x * W1p.value (w : W1p volume M.domainOpens 2) x)
      M.domainOpens :=
    (Lp.memLp f).integrable_mul (Lp.memLp (W1p.value (w : W1p volume M.domainOpens 2)))
  rw [dirichletForcing_apply_eq_setIntegral, M.setIntegral_domainOpens_eq_sum hfw]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [M.ae_restrict_closedInterior hw i] with x hx
  rw [hx]

/-- Green's formula on a cell for functions that are polynomials there. -/
private theorem setIntegral_gradient_dotProduct_eq (hd : 2 ≤ d) (B : Matrix (Fin d) (Fin d) ℝ)
    {p : MvPolynomial (Fin d) ℝ} {i : Fin M.numCells} {uh w : W1p volume M.domainOpens 2}
    (huh : W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) p)
    {m : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ M.lagrangeSpace m)
    (hw : W1p.value w =ᵐ[volume.restrict M.domainOpens] v) :
    ∫ x in (M.cell i).closedInterior, W1p.gradient w x ⬝ᵥ (B *ᵥ W1p.gradient uh x) =
      -(∫ x in (M.cell i).closedInterior,
          polynomialEvalₗ (Fin d) (polyDivergence (polyFlux B p)) x * v x) +
        ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          normalComp (polyFlux B p) ((M.cell i).facetNormal a) x * v x ∂μHE[d - 1] := by
  obtain ⟨_, hr, hvr⟩ := ((M.mem_lagrangeSpace_iff).1 hv).2 i
  obtain ⟨r, -, rfl⟩ := (mem_polynomialsDegLE_iff _).1 hr
  have hK := (M.cell i).isClosed_closedInterior.measurableSet
  have hgw := M.gradient_ae_eq_of_value_ae_eq i (r.contDiff_polynomialEvalₗ)
    ((M.ae_restrict_closedInterior hw i).and (ae_restrict_mem hK) |>.mono
      fun x hx ↦ hx.1.trans (hvr hx.2))
  have hguh := M.gradient_ae_eq_of_value_ae_eq i (p.contDiff_polynomialEvalₗ) huh
  have h := (M.cell i).setIntegral_inner_gradient_eq (Fintype.card_fin d) hd (polyFlux B p) r
  refine Eq.trans ?_ (h.trans (congrArg₂ (fun s t ↦ -s + t)
    (setIntegral_congr_fun hK fun x hx ↦ ?_) (Finset.sum_congr rfl fun a _ ↦
      setIntegral_congr_fun ((M.cell i).faceOpposite a).isClosed_closedInterior.measurableSet
        fun x hx ↦ ?_)))
  rotate_left
  · simp only [hvr hx]
  · simp only [hvr ((M.cell i).closedInterior_faceOpposite_subset_closedInterior a hx)]
  refine integral_congr_ae ?_
  filter_upwards [hgw, hguh] with x hx hx'
  rw [hx, hx', ← polynomialEvalₗ_polyFlux]
  simp only [PiLp.inner_apply, dotProduct, RCLike.inner_apply, conj_trivial]

/-- **The residual representation of the error.** Let `u ∈ H¹(Ω)` solve the weak equation
`∫_Ω (a ∇u) · ∇w = ∫_Ω f w` for all `w ∈ H¹₀(Ω)`, where `a` equals the constant matrix `D i` on the
open cell `i` of a mesh of dimension `d ≥ 2`, and let `u_h ∈ H¹(Ω)` equal the polynomial `q i` on
the cell `i`. For every Lagrange function `v` vanishing on the frontier of the domain,
`a(u - u_h, v) = ∑ᵢ ∫_{Kᵢ} (f + div (D i ∇(q i))) v - ½ ∑ᵢ ∑ₐ ∫_{F_{i,a}} J_{i,a} v`, with `J_{i,a}`
the normal flux jumps of `u_h`. The function `w` is the element of `H¹₀(Ω)` represented by `v`. -/
theorem energyFormH1_sub_eq_sum_residual (hd : 2 ≤ d)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i, ∀ x ∈ (M.cell i).cellOpen, a x = D i)
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {u uh : W1p volume M.domainOpens 2}
    (hu : ∀ w : W1p0 volume M.domainOpens 2,
      energyFormH1 a 0 0 u (w : W1p volume M.domainOpens 2) = dirichletForcing f w)
    (huh : ∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin d) (q i))
    {m : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ M.lagrangeSpace m)
    (hv0 : EqOn v 0 (frontier M.domain)) {w : W1p0 volume M.domainOpens 2}
    (hw : W1p.value (w : W1p volume M.domainOpens 2) =ᵐ[volume.restrict M.domainOpens] v) :
    energyFormH1 a 0 0 (u - uh) (w : W1p volume M.domainOpens 2) =
      (∑ i, ∫ x in (M.cell i).closedInterior,
          (f x + polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i))) x) * v x) -
        2⁻¹ * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x * v x ∂μHE[d - 1] := by
  have hload := (hu w).trans (M.dirichletForcing_eq_sum_setIntegral hw)
  have hgreen (i : Fin M.numCells) :=
    M.setIntegral_gradient_dotProduct_eq hd (D i) (huh i) hv hw
  have hcell (i : Fin M.numCells) : ∫ x in (M.cell i).closedInterior,
        W1p.gradient (w : W1p volume M.domainOpens 2) x ⬝ᵥ (D i *ᵥ W1p.gradient (u - uh) x) =
      (∫ x in (M.cell i).closedInterior,
        W1p.gradient (w : W1p volume M.domainOpens 2) x ⬝ᵥ (D i *ᵥ W1p.gradient u x)) -
      ∫ x in (M.cell i).closedInterior,
        W1p.gradient (w : W1p volume M.domainOpens 2) x ⬝ᵥ (D i *ᵥ W1p.gradient uh x) := by
    rw [← integral_sub (M.integrableOn_dotProduct_mulVec_gradient _ _ _ i)
      (M.integrableOn_dotProduct_mulVec_gradient _ _ _ i)]
    refine integral_congr_ae ?_
    filter_upwards [M.ae_restrict_closedInterior (W1p.gradient_sub_ae u uh) i] with x hx
    rw [hx]
    simp [Matrix.mulVec_sub, dotProduct_sub]
  have hvc := M.continuousOn_of_mem_lagrangeSpace m hv
  have hint (i : Fin M.numCells) : IntegrableOn (fun x ↦ f x * v x) (M.cell i).closedInterior := by
    have hf : MemLp f 2 (volume.restrict (M.cell i).closedInterior) :=
      (Lp.memLp f).mono_measure (M.restrict_closedInterior_le_restrict_domainOpens i)
    refine hf.integrable_mul (q := 2) ?_
    simpa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      (M.cell i).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
        (hvc.mono (M.closedInterior_subset_domain i)) 2
  have hint' (i : Fin M.numCells) : IntegrableOn (fun x ↦ polynomialEvalₗ (Fin d)
      (polyDivergence (polyFlux (D i) (q i))) x * v x) (M.cell i).closedInterior :=
    ((MvPolynomial.contDiff_polynomialEvalₗ (n := 0) _).continuous.continuousOn.mul
      (hvc.mono (M.closedInterior_subset_domain i))).integrableOn_compact
        (M.cell i).isCompact_closedInterior
  rw [M.energyFormH1_eq_sum_setIntegral ha] at hload ⊢
  rw [← M.sum_setIntegral_normalComp_eq_sum_normalFluxJump hvc hv0]
  have hsplit (i : Fin M.numCells) : ∫ x in (M.cell i).closedInterior,
        (f x + polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i))) x) * v x =
      (∫ x in (M.cell i).closedInterior, f x * v x) + ∫ x in (M.cell i).closedInterior,
        polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i))) x * v x := by
    simp only [add_mul]
    exact integral_add (hint i) (hint' i)
  simp only [hcell, hgreen, hsplit, Finset.sum_sub_distrib, hload, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

end Representation

end TauCeti.SimplicialMesh
