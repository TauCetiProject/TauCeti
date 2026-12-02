/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GraphPatch
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Basic
public import TauCeti.Analysis.PDE.Regularity.Hessian.Dirichlet.Regularity
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Calculus.IteratedGradient.Trace
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.OperatorNorm
import TauCeti.Analysis.PDE.Regularity.CurvedBoundary
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry

/-!
# Solvability of the `W^{2,p}` Dirichlet problem

Let `Ω ⊆ ℝ × E` be a bounded open set with `C^{1,1}` boundary, whose height functions are
differentiable with locally Lipschitz derivative, let `1 < p < ∞`, and let

`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`

with `A` continuous up to the boundary and elliptic there, `b` bounded and measurable, and `c`
bounded, measurable and `c ≤ 0`. This file proves that the Dirichlet problem `L u = f` in `Ω`,
`u = 0` on `∂Ω`, is uniquely solvable in `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` for every `f ∈ Lᵖ(Ω)`
(`TauCeti.existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq`).
This is Gilbarg–Trudinger's Theorem 9.15 for zero boundary values. The solution is a strong
solution: `u` has weak second derivatives in `Lᵖ(Ω)` and the equation holds almost everywhere.

For the Laplacian, the same holds on a bounded open `Ω ⊆ ℝ^{n+1}` with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), whose graph patches are the boundary charts of an isometric copy of
`Ω` in `ℝ × ℝⁿ` (in the `TauCeti` namespace,
`exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary`).

## The argument

* **The Laplacian in `W^{2,2}`.** An isometric copy of `Ω` in a Euclidean space carries the weak
  solution `u ∈ H¹₀` of `-Δu = -f` given by the Poincaré inequality and Lax–Milgram
  (`TauCeti.PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball`). It lies in `H²` up
  to the `C^{1,1}` boundary
  (`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph`), and
  Green's identity turns the weak equation into `tr D²u = f` almost everywhere
  (`TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff`). The trace of the Hessian is
  invariant under the isometry back to `Ω`, which carries the solvability of `Δu = f` along any
  linear isometry (in the `TauCeti` namespace,
  `exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_linearIsometryEquiv`).
* **The Laplacian in `W^{2,p}`.** For `p ≥ 2` the solution gains integrability by Lemma 9.16
  (in the `TauCeti` namespace,
  `exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq`).
  For every `p`, Lemma 9.17 bounds `Δ` below on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, so its range is
  closed; it contains the simple functions, which lie in `L^{max p 2}(Ω)`, and these are dense.
* **The method of continuity.** Along the segment `L_t = (1 - t) Δ + t L`, `t ∈ [0, 1]`, the
  coefficients `(1 - t) I + t A`, `t b` and `t c` satisfy the same hypotheses, so Lemma 9.17
  bounds each `L_t` below. Compactness of `[0, 1]` makes the bound uniform
  (`IsCompact.exists_forall_norm_le_mul_norm_apply`), and the method of continuity
  (`IsPreconnected.surjective_iff_of_forall_norm_le`) carries the surjectivity of `Δ` to `L`. The
  bound for `L` itself gives uniqueness.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity), Theorem 9.15 and Lemmas 9.16 and 9.17.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorem 4 (`H²` regularity up
  to the boundary).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Filter Module Laplacian
open scoped ENNReal NNReal Topology Distributions

namespace TauCeti

open Wkp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Omega : Opens (WithLp 2 (ℝ × E))}

/-- **The Dirichlet problem for the Laplacian along a linear isometry.** Let `g : X ≃ Y` be a
linear isometry of finite-dimensional real inner product spaces and let `U = g⁻¹(V)` for open sets
`U ⊆ X` and `V ⊆ Y`. If `tr D²u = f` is solvable in `W^{2,p}(V) ∩ W^{1,p}_0(V)` for every
`f ∈ Lᵖ(V)`, then it is solvable in `W^{2,p}(U) ∩ W^{1,p}_0(U)` for every `f ∈ Lᵖ(U)`: the
solution for `f ∘ g⁻¹` composed with `g` solves it, since the trace of the Hessian is invariant
under `g`. -/
theorem exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_linearIsometryEquiv
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (g : X ≃ₗᵢ[ℝ] Y) {U : Opens X}
    {V : Opens Y} (hUV : (U : Set X) = g ⁻¹' V)
    (h : ∀ f : Lp ℝ p ((volume : Measure Y).restrict V),
      ∃ w : Wkp (volume : Measure Y) V p 2, firstOrder 1 w ∈ w1p0Submodule volume V p ∧
        ∀ᵐ y ∂volume.restrict (V : Set Y), LinearMap.trace ℝ Y (iteratedGradient 1 w y) = f y)
    (f : Lp ℝ p ((volume : Measure X).restrict U)) :
    ∃ u : Wkp (volume : Measure X) U p 2, firstOrder 1 u ∈ w1p0Submodule volume U p ∧
      ∀ᵐ x ∂volume.restrict (U : Set X), LinearMap.trace ℝ X (iteratedGradient 1 u x) = f x := by
  have hg : MeasurePreserving g volume volume := g.measurePreserving
  have hgr : MeasurePreserving g (volume.restrict (U : Set X)) (volume.restrict (V : Set Y)) := by
    rw [hUV]
    exact hg.restrict_preimage V.isOpen.measurableSet
  have hg' : MeasurePreserving g.symm (volume.restrict (V : Set Y))
      (volume.restrict (U : Set X)) := by
    have hVU : (V : Set Y) = g.symm ⁻¹' U := by
      ext y
      rw [mem_preimage, hUV, mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    rw [hVU]
    exact g.symm.measurePreserving.restrict_preimage U.isOpen.measurableSet
  -- Solve for `f ∘ g⁻¹` on `V` and carry the solution `w` back to `U` along `g`.
  obtain ⟨w, hw0, hw⟩ := h (Lp.compMeasurePreserving g.symm hg' f)
  refine ⟨compLinearIsometryEquiv hg hUV 2 w,
    firstOrder_compLinearIsometryEquiv_mem_w1p0Submodule hg hUV hw0, ?_⟩
  filter_upwards [iteratedGradient_compLinearIsometryEquiv_ae hg hUV 1 w,
    hgr.quasiMeasurePreserving.ae hw,
    hgr.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hg')] with x h₁ h₂ h₃
  rw [h₁, LinearIsometryEquiv.trace_iteratedGradientCongr_symm_one, h₂, h₃, Function.comp_apply,
    LinearIsometryEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a bounded open set `Ω' ⊆ ℝⁿ⁺¹` with `C^{1,1}` boundary, the Dirichlet problem `Δu = f`,
`u = 0` on `∂Ω'`, is solvable in `W^{2,2}(Ω') ∩ W^{1,2}_0(Ω')` for every `f ∈ L²(Ω')`: the weak
solution in `H¹₀(Ω')` lies in `H²(Ω')`, and Green's identity makes it a strong solution. -/
private theorem exists_lowerOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_euclidean
    {n : ℕ} {Ω' : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ' : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : ∀ y ∈ frontier (Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e y = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ Differentiable ℝ γ ∧
          LocallyLipschitz (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω' ↔ γ z.snd < z.fst))
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Ω')) :
    ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Ω' 2 2,
      lowerOrder 1 w ∈ w1p0Submodule volume Ω' 2 ∧
      ∀ᵐ y ∂volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (iteratedGradient 1 w y) = f y := by
  -- The weak solution `u ∈ H¹₀(Ω')` of `-Δu = -f`, which lies in `H²(Ω')`.
  obtain ⟨R, hR⟩ := hΩ'.subset_ball 0
  obtain ⟨u, hu, -⟩ := PDE.existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hR (-f)
  obtain ⟨w, hw⟩ := PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph
    hΩ' hbdry (PDE.uniformlyEllipticOn_const_one_one _)
    (LipschitzWith.const (PDE.matrixBilinearForm
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).lipschitzOnWith MemLp.zero MemLp.zero
    u.property ((PDE.isWeakSolutionDirichlet_iff _ _).1 hu)
  refine ⟨w, hw ▸ u.property, (forall_integral_laplacian_smul_value_eq_iff w
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp f).locallyIntegrable one_le_two))).1 fun φ => ?_⟩
  -- Green's identity: `∫ Δφ w = ∫ φ f` for every test function `φ`.
  have h := (PDE.isWeakSolutionDirichlet_one_zero_zero_iff_forall_neg_setIntegral_laplacian_mul_eq
    (-f) u).1 hu φ
  have hL : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • value 2 w x =
      ∫ x in Ω', Δ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x *
        W1p.value (u : W1p volume Ω' 2) x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h' =>
        hx (φ.tsupport_subset (tsupport_laplacian_subset _ h')), zero_smul], ← hw,
      value_lowerOrder_one]
    simp_rw [smul_eq_mul]
  have hR : ∫ x, (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x • f x = ∫ x in Ω', f x * φ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (Ω' : Set (EuclideanSpace ℝ (Fin (n + 1))))) fun x hx => by
        simp [φ.zero_on_compl hx]]
    simp_rw [smul_eq_mul, mul_comm]
  have hneg : ∫ x in Ω', (-f) x * φ x = -∫ x in Ω', f x * φ x := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg f] with x hx
    rw [hx, Pi.neg_apply, neg_mul]
  rw [hL, hR]
  linarith

/-- The Dirichlet problem `Δu = f`, `u = 0` on `∂Ω`, is solvable in `W^{2,2}(Ω) ∩ W^{1,2}_0(Ω)`
for every `f ∈ L²(Ω)` on a bounded open set `Ω ⊆ ℝ × E` with `C^{1,1}` boundary, by transport from
an isometric copy of `Ω` in Euclidean space. -/
private theorem exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_two
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    (f : Lp ℝ 2 ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)) :
    ∃ u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega 2 2,
      firstOrder 1 u ∈ w1p0Submodule volume Omega 2 ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x) = f x := by
  -- A linear isometry `g` onto a Euclidean space, and the copy `Ω' = g Ω`.
  set g : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) :=
    (stdOrthonormalBasis ℝ _).equiv (stdOrthonormalBasis ℝ _) (finCongr (by simp [add_comm]))
  set Ω' : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :=
    ⟨g.symm ⁻¹' Omega, Omega.isOpen.preimage g.symm.continuous⟩
  have hΩΩ' : (Omega : Set (WithLp 2 (ℝ × E))) = g ⁻¹' Ω' := by
    ext x
    simp [Ω']
  have hΩ'b : Bornology.IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) :=
    g.symm.antilipschitzWith.isBounded_preimage hΩ
  -- The carrier of `Ω'` is `g⁻¹⁻¹(Ω)` by definition, so the charts of `Ω` transport to `Ω'`.
  refine exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_linearIsometryEquiv
    g hΩΩ' (fun f' => ?_) f
  obtain ⟨w, hw0, hw⟩ :=
    exists_lowerOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_euclidean hΩ'b
      (fun y hy => exists_affineIsometryEquiv_of_mem_frontier_preimage g.symm hbdry hy) f'
  exact ⟨w, by rwa [firstOrder_one], hw⟩

/-- The Dirichlet problem for the Laplacian in `W^{2,p}`, `2 ≤ p < ∞`: for every `f ∈ Lᵖ(Ω)` the
solution in `W^{2,2}(Ω) ∩ W^{1,2}_0(Ω)` of `Δu = f` lies in `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, by
Lemma 9.16. -/
private theorem exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq (hp : 2 ≤ p)
    (hp_top : p ≠ ⊤) (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)) :
    ∃ u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2,
      firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x) = f x := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The solution in `W^{2,2}(Ω)`, which gains integrability since `f ∈ Lᵖ(Ω)`.
  obtain ⟨u, hu0, hu⟩ := exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_two
    hΩ hbdry ((Lp.memLp f).mono_exponent hp |>.toLp f)
  obtain ⟨v, hv0, -, hv⟩ :=
    exists_firstOrder_mem_w1p0Submodule_and_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq
      ENNReal.one_lt_two ENNReal.ofNat_ne_top hΩ hbdry
      (A := fun _ => ContinuousLinearMap.id ℝ _)
      (fun _ _ => continuousWithinAt_const)
      (fun _ _ => ⟨1, one_pos, fun ξ => by simp⟩)
      (b := 0) (β := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
      (c := 0) (γ := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp) hu0
      (f := f) (by
        filter_upwards [hu, MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hp)] with x hx hfx
        simp [hx, hfx]) hp hp_top (Lp.memLp f)
  refine ⟨v, hv0, ?_⟩
  filter_upwards [hv, hu, MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hp)] with x hx hux hfx
  rw [hx, hux, hfx]

/-- The a priori estimate along the segment from the Laplacian to
`L u = tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u`: if `T₀` and `T₁` realize the two operators on `W^{2,p}(Ω)`,
then for each `t ∈ [0, 1]` the operator `(1 - t) T₀ + t T₁`, which is the operator of the same
form with coefficients `(1 - t) I + t A`, `t b` and `t c`, is bounded below on
`W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` by Lemma 9.17. -/
private theorem exists_norm_le_mul_norm_lineMap_apply (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), c x ≤ 0)
    {T₀ T₁ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      T₀ u x = LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x))
    (hT₁ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      T₁ u x = traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
        ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ u, firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_traceCLM_comp_iteratedGradient_add_inner_add_mul_eq hp
    hp_top hΩ hbdry (A := fun x => (1 - t) • ContinuousLinearMap.id ℝ _ + t • A x)
    (fun x hx => continuousWithinAt_const.add ((hcont x hx).const_smul t))
    (fun x hx => by
      obtain ⟨lam, hlam, h⟩ := hell x hx
      exact ⟨min 1 lam, lt_min one_pos hlam,
        PDE.min_one_mul_norm_sq_le_inner_smul_id_add_smul_apply ht h⟩)
    (b := fun x => t • b x) (β := β) (hb.const_smul t)
    (hbβ.mono fun x hx => by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg (b x), ht.2])
    (c := fun x => t * c x) (γ := γ) (hc.const_mul t)
    (hcγ.mono fun x hx => abs_mul_le_of_abs_le_one ((abs_of_nonneg ht.1).trans_le ht.2) hx)
    (hc0.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos ht.1 hx)
  exact ⟨C, fun u hu0 =>
    hC u _ hu0 (ae_traceCLM_comp_add_inner_add_mul_eq_lineMap_apply hT₀ hT₁ t u)⟩

/-- The Laplacian is onto `Lᵖ(Ω)` from `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` once it is bounded below there.
Its range is then closed, and it contains the simple functions: they lie in `L^q(Ω)` for
`q = max p 2`, where the Laplacian is onto, and lowering the exponent of the solution from `q`
to `p` keeps its boundary values and its Hessian. -/
private theorem surjective_comp_subtypeL_of_forall_norm_le (hp_top : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {T₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2 →L[ℝ]
      Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)}
    (hT₀ : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      T₀ u x = LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x))
    {M : Submodule ℝ (Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)} [CompleteSpace M]
    (hM : ∀ u, u ∈ M ↔ firstOrder 1 u ∈ w1p0Submodule volume Omega p) {C : ℝ}
    (hC : ∀ u : M, ‖u‖ ≤ C * ‖T₀.comp M.subtypeL u‖) :
    Function.Surjective (T₀.comp M.subtypeL) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hclosed : IsClosed (range (T₀.comp M.subtypeL)) :=
    ((T₀.comp M.subtypeL).antilipschitz_of_bound (K := ⟨max C 0, le_max_right _ _⟩) fun u =>
      (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))).isClosed_range
      (T₀.comp M.subtypeL).uniformContinuous
  have hsimple : (Lp.simpleFunc ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega) :
      Set (Lp ℝ p _)) ⊆ range (T₀.comp M.subtypeL) := fun g hg => by
    have hgq : MemLp g (max p 2) (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
      ((SimpleFunc.memLp_top _ _).ae_eq
        (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨g, hg⟩)).mono_exponent le_top
    have : Fact (1 ≤ max p 2) := ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans (le_max_left _ _)⟩
    obtain ⟨u, hu0, hu⟩ := exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq
      (le_max_right p 2) (max_ne_top hp_top ENNReal.ofNat_ne_top) hΩ hbdry (hgq.toLp g)
    -- Lower the exponent from `max p 2` to `p`.
    set v := ofExponentLEL (le_max_left p 2) 2 u
    have hv0 : firstOrder 1 v ∈ w1p0Submodule volume Omega p :=
      firstOrder_mem_w1p0Submodule_of_value_ae_eq (W1p.ofExponentLE_mem_w1p0Submodule
        (le_max_left p 2) hu0) (by
          rw [W1p.coeFn_value_ofExponentLE, value_firstOrder]
          exact (value_ofExponentLEL_ae (le_max_left p 2) 2 u).symm)
    refine ⟨⟨v, (hM v).2 hv0⟩, Lp.ext ?_⟩
    filter_upwards [hT₀ v, iteratedGradient_ofExponentLEL_ae (le_max_left p 2) 1 u, hu,
      hgq.coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, h₁, ← h₄, ← h₃]
    exact congrArg (fun M : IteratedGradient (WithLp 2 (ℝ × E)) 1 =>
      LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (M : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))) h₂
  rw [← range_eq_univ, ← hclosed.closure_eq, eq_univ_iff_forall]
  have hdense := (Lp.simpleFunc.dense (E := ℝ)
    (μ := (volume : Measure (WithLp 2 (ℝ × E))).restrict Omega) hp_top).closure_eq
  exact fun g => closure_mono hsimple (hdense ▸ mem_univ g)

/-- **The Dirichlet problem in `W^{2,p}`** (Gilbarg–Trudinger, Theorem 9.15). Let
`Ω ⊆ ℝ × E` be a bounded open set with `C^{1,1}` boundary: near each boundary point, in rigid
coordinates, `Ω` lies above the graph of a differentiable function with locally Lipschitz
derivative. Let `1 < p < ∞`. Let `A` be continuous within `Ω` and elliptic at every point of
`closure Ω`, let `b` be measurable and bounded, and let `c` be measurable, bounded and `c ≤ 0`
almost everywhere. Then for every `f ∈ Lᵖ(Ω)` there is
exactly one `u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` with `tr (A ∘ D²u) + ⟪b, ∇u⟫ + c u = f` almost
everywhere on `Ω`. -/
theorem existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (hc0 : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), c x ≤ 0)
    (f : Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega)) :
    ∃! u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2,
      firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
        traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L iteratedGradient 1 u x) +
          ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ + c x * value 2 u x = f x := by
  -- The operators `T₀ = Δ` and `T₁ = L` on `W^{2,p}(Ω)`.
  obtain ⟨T₀, hT₀⟩ :=
    exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul_of_continuousWithinAt (p := p) hΩ
      (A := fun _ => ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E)))
      (fun _ _ => continuousWithinAt_const) (b := 0) (β := 0) aestronglyMeasurable_const
      (ae_of_all _ fun _ => by simp) (c := 0) (γ := 0) aestronglyMeasurable_const
      (ae_of_all _ fun _ => by simp)
  obtain ⟨T₁, hT₁⟩ :=
    exists_continuousLinearMap_traceCLM_comp_add_inner_add_mul_of_continuousWithinAt (p := p) hΩ
      hcont hb hbβ hc hcγ
  have hT₀' : ∀ u, ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      T₀ u x = LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (iteratedGradient 1 u x) :=
    fun u => (hT₀ u).mono fun x hx => by simpa using hx
  -- The Banach space `M = W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` and the segment `t ↦ (1 - t) T₀ + t T₁` on it.
  set M := firstOrderW1p0Submodule volume Omega p 1
  have hM : ∀ u, u ∈ M ↔ firstOrder 1 u ∈ w1p0Submodule volume Omega p := fun _ =>
    mem_firstOrderW1p0Submodule
  set T : ℝ → M →L[ℝ] Lp ℝ p ((volume : Measure (WithLp 2 (ℝ × E))).restrict Omega) :=
    fun t => (AffineMap.lineMap T₀ T₁ t).comp M.subtypeL
  have hTc : Continuous T := AffineMap.lineMap_continuous.clm_comp continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_forall_norm_le_mul_norm_apply hTc.continuousOn
    fun t ht => by
      obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_lineMap_apply hp hp_top hΩ hbdry hcont hell
        hb hbβ hc hcγ hc0 hT₀' hT₁ ht
      exact ⟨C, fun u => hC u ((hM u).1 u.property)⟩
  -- The Laplacian is onto, and by the method of continuity so is `L`.
  have hsurj₀ : Function.Surjective (T 0) := by
    simpa [T] using surjective_comp_subtypeL_of_forall_norm_le hp_top hΩ hbdry hT₀' hM
      (by simpa [T] using hC 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨u, hu⟩ := (isPreconnected_Icc.surjective_iff_of_forall_norm_le hTc.continuousOn hC
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).1 hsurj₀ f
  have hTu : T₁ u = f := by simpa [T] using hu
  refine ⟨u, ⟨(hM u).1 u.property, ?_⟩, fun v ⟨hv0, hv⟩ => ?_⟩
  · exact (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ u f).1 hTu
  -- Uniqueness: `v - u ∈ M` and `T₁ (v - u) = 0`.
  have hTv : T₁ v = f := (eq_iff_ae_traceCLM_comp_add_inner_add_mul_eq hT₁ v f).2 hv
  have h := hC 1 (right_mem_Icc.2 zero_le_one) ⟨v - u, M.sub_mem ((hM v).2 hv0) u.property⟩
  simp only [T, AffineMap.lineMap_apply_one, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, map_sub, hTv, hTu, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (Subtype.ext_iff.1 (norm_le_zero_iff.1 h))

/-- **The Laplacian is onto in `W^{2,p}` on a domain with `C^{1,1}` graph boundary.** For
`1 < p < ∞` and a bounded open `Ω ⊆ ℝ^{n+1}` with `C^{1,1}` graph boundary
(`Set.HasC11GraphBoundary`), every `f ∈ Lᵖ(Ω)` is `tr D²u` for some
`u ∈ W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`. This is Gilbarg–Trudinger's Theorem 9.15 for the Laplacian,
transported from an isometric copy of `Ω` in `ℝ × ℝⁿ`, whose `C^{1,1}` boundary charts are the
graph patches of `Ω` (`Set.HasC11GraphBoundary.exists_affineIsometryEquiv_of_mem_frontier`). -/
theorem exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_hasC11GraphBoundary
    {n : ℕ} (hp : 1 < p) (hp_top : p ≠ ⊤) {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC11GraphBoundary)
    (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict Omega)) :
    ∃ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2,
      firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (iteratedGradient 1 u x) = f x := by
  -- A linear isometry `g` from `ℝ × ℝⁿ` onto `ℝ^{n+1}`, and the copy `Ω' = g⁻¹(Ω)`.
  set g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (stdOrthonormalBasis ℝ _).equiv (stdOrthonormalBasis ℝ _) (finCongr (by simp [add_comm]))
  set Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :=
    ⟨g ⁻¹' Omega, Omega.isOpen.preimage g.continuous⟩
  have hΩ'b : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) :=
    g.antilipschitzWith.isBounded_preimage hΩ
  have hΩΩ' : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      g.symm ⁻¹' (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) := by
    ext x
    simp [Ω']
  -- Solve `Δu = f` on `Ω'` by Theorem 9.15, with the graph patches of `Ω` carried along `g`.
  refine exists_firstOrder_mem_w1p0Submodule_and_trace_iteratedGradient_ae_eq_of_linearIsometryEquiv
    g.symm hΩΩ' (fun f' => ?_) f
  obtain ⟨u', ⟨hu'0, hu'⟩, -⟩ :=
    existsUnique_firstOrder_mem_w1p0Submodule_and_traceCLM_comp_add_inner_add_mul_eq hp hp_top
      hΩ'b (fun x hx => exists_affineIsometryEquiv_of_mem_frontier_preimage g (fun y hy => by
        obtain ⟨e, φ, M, h₀, r₀, hey, hh₀, hr₀, hφ0, hφ, hM, hgraph⟩ :=
          hbdry.exists_affineIsometryEquiv_of_mem_frontier finrank_euclideanSpace_fin hy
        exact ⟨e, φ, h₀, r₀, hey, hh₀, hr₀, hφ0, hφ, hM.locallyLipschitz, hgraph⟩) hx)
      (A := fun _ => ContinuousLinearMap.id ℝ _) (fun _ _ => continuousWithinAt_const)
      (fun _ _ => ⟨1, one_pos, fun ξ => by simp⟩)
      (b := 0) (β := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
      (c := 0) (γ := 0) aestronglyMeasurable_const (ae_of_all _ fun _ => by simp)
      (ae_of_all _ fun _ => le_rfl) f'
  exact ⟨u', hu'0, hu'.mono fun x hx => by simpa [traceCLM_apply] using hx⟩

end TauCeti

end
