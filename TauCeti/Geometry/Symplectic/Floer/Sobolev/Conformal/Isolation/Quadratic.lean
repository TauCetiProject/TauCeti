/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation.Parameter
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Isolation of regular rigid Floer solutions in `W^{1,2}`

Let `ρ` be a conformal weight on an open set `U` of the plane, and let `u` be a map from `U` to a
symplectic vector space whose linearized Floer operator `D_u : W^{1,2}_0(U) → L²(U)` is injective
with closed range. The Floer equation is not a differentiable section of `W^{1,2}`, which does not
embed in `C⁰`, so the inverse function theorem does not apply there. For solutions `w_k` that
converge to `u` uniformly this is not needed. If the error of the linearization is quadratic,
`‖D_u ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖` for `ξ = w_k - u`, then
`‖D_u ξ‖_{L²} ≤ A sup ‖ξ‖ ‖ξ‖_{W^{1,2}}`, and `D_u` is bounded below, so `ξ = 0` once `sup ‖ξ‖` is
small. This is the case of a one-point space of parameters of the isolation theorem for families of
data in `TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation.Parameter`, from which it is
deduced.

Injectivity, closed range and the index of `D_u` are computed on `W^{1,2}`. So this form of the
isolation of regular solutions applies directly to what the index theory gives, with no passage to
`W^{1,p}` for `p > 2`.

## Main results

* `TauCeti.SymplecticForm.exists_pos_forall_mem_norm_floerLinearization_le_mul_norm_jet`: the
  quadratic estimate for solutions of the Floer equation, on a compact subset of `U`.
* `TauCeti.SymplecticForm.eventually_eqOn_of_injective_floerConformalSobolevOperator`: isolation
  among maps that converge uniformly, have jets in `W^{1,2}_0` and satisfy the quadratic estimate.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Proposition 3.5.3, on regular solutions as zeros of a Fredholm section and on the quadratic
  estimate.
* A. Floer, *The unregularized gradient flow of the symplectic action*, Comm. Pure Appl. Math. 41
  (1988), 775–813, on the linearized operator on `W^{1,2}`.
-/

public section

open MeasureTheory Set Function Filter Topology TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- **The quadratic estimate on a compact set.** Let `J(z, x)` be `C²` and `K_s`, `K_t` be `C³` on
`U × V`, let `L ⊆ U` be compact, and let the `C¹` map `u` solve the Floer equation on `L`. Then
there are `δ > 0` and `A ≥ 0` such that for every `C¹` solution `w` on `L`, with `ξ = w - u`, and
every `z ∈ L` with `‖ξ(z)‖ ≤ δ`, one has `‖D_u ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖`. -/
theorem exists_pos_forall_mem_norm_floerLinearization_le_mul_norm_jet (hρ : IsWeight U ρ)
    {L : Set (ℝ × ℝ)} (hL : IsCompact L) (hLU : L ⊆ U)
    (hJ : ContDiffOn ℝ 2 (uncurry J) (U ×ˢ univ)) (hKs : ContDiffOn ℝ 3 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 3 (uncurry Kt) (U ×ˢ univ)) (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ L, ω.floerOperator J Ks Kt u z = 0) :
    ∃ δ > 0, ∃ A ≥ 0, ∀ w : ℝ × ℝ → V, ContDiffOn ℝ 1 w U →
      (∀ z ∈ L, ω.floerOperator J Ks Kt w z = 0) → ∀ z ∈ L, ‖(w - u) z‖ ≤ δ →
        ‖ω.floerLinearization J Ks Kt u (w - u) z‖ ≤
          A * ‖(w - u) z‖ * ‖jet ρ (w - u) z‖ := by
  have hU := hρ.isOpen
  have hnhds {z : ℝ × ℝ} (hz : z ∈ L) (x : V) : U ×ˢ univ ∈ 𝓝 (z, x) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hLU hz, mem_univ x⟩
  -- The slice defect of `u` is bounded on the compact set `L`.
  have hdef : ContinuousOn (fun z ↦ fderiv ℝ u z stdComplexLineImag -
      ω.hamiltonianVectorField (Kt z) (u z)) L := by
    refine ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hLU |>.clm_apply
      continuousOn_const).sub fun z hz ↦ ?_
    have hX := (ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1)
      ((hKt.of_le (by norm_num)).contDiffAt (hnhds hz (u z)))).continuousAt
    exact hX.comp_continuousWithinAt (f := fun z ↦ (z, u z))
      (continuousWithinAt_id.prodMk ((hu.continuousOn.mono hLU) z hz))
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn hdef
  obtain ⟨a, _, ha, hab⟩ := hρ.exists_pos_forall_le_and_le hL hLU
  obtain ⟨δ, hδ, A, hA, h⟩ :=
    ω.exists_pos_forall_norm_floerLinearization_le_of_floerOperator_eq_zero
    (hL.image_of_continuousOn (continuousOn_id.prodMk (hu.continuousOn.mono hLU)))
    (J := J) (Ks := Ks) (Kt := Kt)
    (by rintro _ ⟨z, hz, rfl⟩; exact hJ.contDiffAt (hnhds hz _))
    (by rintro _ ⟨z, hz, rfl⟩; exact hKs.contDiffAt (hnhds hz _))
    (by rintro _ ⟨z, hz, rfl⟩; exact hKt.contDiffAt (hnhds hz _)) B
  refine ⟨δ, hδ, A * (1 + (√a)⁻¹), by positivity, fun w hw hwF z hz hξ ↦ ?_⟩
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f U) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds (hLU hz))).differentiableAt one_ne_zero
  refine (h id u (w - u) z (hd hu) ((hd hw).sub (hd hu)) ⟨z, hz, rfl⟩ (hB z hz) hξ (huF z hz)
    (by rw [add_sub_cancel]; exact hwF z hz)).trans ?_
  calc _ ≤ A * ‖(w - u) z‖ * ((1 + (√a)⁻¹) * ‖jet ρ (w - u) z‖) := by
        gcongr
        rw [stdComplexLineImag_eq]
        exact norm_fderiv_zero_one_add_norm_le_mul_norm_jet _ ha (hab z hz).1
    _ = _ := by ring

/-- **Regular rigid Floer solutions are isolated in `W^{1,2}` under uniform convergence.** Let `ρ`
be a conformal weight on the open set `U` such that every `C²` map on `U` with orthonormal jet in
`L²(U, ρ ds dt)` lies in `W^{1,2}_0(U)`, as for the pair of pants with its cylindrical weight. Let
`u` be `C²` on `U`, with coefficient field essentially bounded on `U` and linearized Floer operator
`D_u : W^{1,2}_0(U) → L²(U)` injective with closed range. Let `w_k` be `C²` maps on `U` that
converge to `u` uniformly on `U`, whose differences `ξ_k = w_k - u` eventually have orthonormal jet
in `L²(U, ρ ds dt)` and satisfy
`‖D_u ξ_k(z)‖ ≤ A ‖ξ_k(z)‖ ‖(√ρ ξ_k, ∂s ξ_k, ∂t ξ_k)(z)‖` for `z ∈ U`, with one constant `A`. This
is the quadratic estimate for solutions `u`, `w_k` of the Floer equation. Then `w_k = u` on `U` for
all large `k`. -/
theorem eventually_eqOn_of_injective_floerConformalSobolevOperator (hρ : IsWeight U ρ)
    (hmem : ∀ ξ : ℝ × ℝ → V, ContDiffOn ℝ 2 ξ U →
      ∀ hj : MemLp (orthonormalJet ρ ξ) 2 (areaMeasure U ρ),
        hj.toLp (orthonormalJet ρ ξ) ∈ W1p V U ρ 2)
    (hu : ContDiffOn ℝ 2 u U)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (volume.restrict U))
    (hinj : Injective (ω.floerConformalSobolevOperator U ρ J Ks Kt u))
    (hclosed : IsClosed (range (ω.floerConformalSobolevOperator U ρ J Ks Kt u)))
    {ι : Type*} {l : Filter ι} {w : ι → ℝ × ℝ → V} (hw : ∀ k, ContDiffOn ℝ 2 (w k) U)
    (hwu : TendstoUniformlyOn w u l U)
    (hwj : ∀ᶠ k in l, MemLp (orthonormalJet ρ (w k - u)) 2 (areaMeasure U ρ)) {A : ℝ}
    (hquad : ∀ᶠ k in l, ∀ z ∈ U, ‖ω.floerLinearization J Ks Kt u (w k - u) z‖ ≤
      A * ‖(w k - u) z‖ * ‖jet ρ (w k - u) z‖) :
    ∀ᶠ k in l, EqOn (w k) u U := by
  -- This is the isolation of `((), u)` for the constant family of data over a point.
  have hop : (ω.floerConformalSobolevOperator U ρ J Ks Kt u).coprod
      (ω.floerParameterOperator U (fun _ : Unit ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) u ()) =
        (ω.floerConformalSobolevOperator U ρ J Ks Kt u).comp
          (ContinuousLinearMap.fst ℝ _ Unit) := by
    ext x <;> simp
  refine (ω.eventually_eq_and_eqOn_of_injective_floerConformalSobolevOperator_coprod
    (J := fun _ : Unit ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (p := ()) (q := fun _ ↦ ())
    (L := ∅) hρ hmem hu hM (ω.memLp_floerParameterDeriv_const J Ks Kt u () 2 _)
    ?_ ?_ hw hwj .empty (by simp) fun ε hε ↦ ?_).mono fun _ h ↦ h.2
  · rw [hop]
    exact hinj.comp Prod.fst_injective
  · rw [hop, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst',
      Prod.fst_surjective.range_comp]
    exact hclosed
  -- Uniform closeness makes the quadratic estimate a small multiple of the jet.
  filter_upwards [hquad, Metric.tendstoUniformlyOn_iff.1 hwu (ε / (|A| + 1)) (by positivity)]
    with k hq hk z hz
  have hkz : ‖(w k - u) z‖ ≤ ε / (|A| + 1) := by
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hk z hz).le
  have hA : A * ‖(w k - u) z‖ ≤ ε := by
    rw [le_div_iff₀ (by positivity)] at hkz
    nlinarith [le_abs_self A, norm_nonneg ((w k - u) z)]
  rw [ω.floerParameterDeriv_const, zero_apply, add_zero, indicator_empty, add_zero]
  exact (hq z hz).trans (by gcongr)

end TauCeti.SymplecticForm
