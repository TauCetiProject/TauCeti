/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Limit
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness of Floer solutions for families of data in a symplectic vector space

Let the perturbation `K_s ds + K_t dt` and the almost complex structures `J` on a symplectic vector
space `V` depend on a parameter `p` in a finite-dimensional space `P`, jointly smoothly on `W × V`
for an open set `W ⊆ P × (ℝ × ℝ)` of pairs `(p, z)`, with `J(p, z, x)` tamed by `ω` for every
`x ∈ V`. This file proves that solutions `u_n` of the Floer equations at parameters `p_n` in a
compact set, with values in a compact set and locally bounded energy, have a subsequence along
which `p_n` converges to some `p₀` and `u_n` converges in `C¹`, locally uniformly, to a solution at
`p₀`. This is the compactness statement behind homotopies of Floer data, in which the parameter
varies along the sequence.

* **No bubbling.** If the derivatives of the `u_n` blow up at points `z_n → z₀`, the parametric
  rescaling theorem produces a nonconstant plane of finite area with compact closure, holomorphic
  for the frozen structure `J(p₀, z₀, ·)`. There is none in a symplectic vector space
  (`TauCeti.SymplecticForm.exists_eq_const_of_isComplexLinearMap_of_lintegral_ne_top`).
* **Uniform bounds.** So the derivatives of the solutions are bounded on compact sets, uniformly in
  the parameter, and the theorem of Arzelà–Ascoli and the parametric `C¹` limit theorem
  `TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub_parametric` apply.

For data that do not depend on a parameter, tameness is only needed on the compact set containing
the values: see `TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Subsequence`. Here it is
assumed on all of `V`, as the rescaling theorem for families is stated on manifolds with tamed
structures.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `not_tendsto_norm_fderiv_atTop_of_tendsto`: the derivatives do not blow up.
* `exists_forall_norm_fderiv_le_of_isCompact_prod`: they are bounded, uniformly over a compact set
  of parameters.
* `exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_forall_mem`: the convergent subsequence.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Sections 4.2 and 4.6, on rescaling and on the absence of
  bubbling, and Appendix B.4, on elliptic bootstrapping.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on homotopies of Floer data.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TauCeti.Floer
open scoped Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- In a chart of the model space `V`, a family of almost complex structures is itself. -/
private theorem almostComplexInChartAt_model_space {Q : Type*}
    (J : Q → V → AlmostComplexStructure V) (α : V) (q : Q × V) :
    almostComplexInChartAt 𝓘(ℝ, V) α J q = (J q.1 q.2).toLinearMap.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦
    (almostComplexInChartAt_apply (I := 𝓘(ℝ, V)) (J := J) q.1 q.2 v).trans ?_
  rw [TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
  rfl

/-- In a chart of the model space `V`, the Hamiltonian vector field of the constant form `ω` is the
one of the symplectic vector space. -/
private theorem hamiltonianVectorFieldInChartAt_constSmooth (ω : SymplecticForm V) {Q : Type*}
    (K : Q → V → ℝ) (α : V) (q : Q × V) :
    ω.constSmooth.hamiltonianVectorFieldInChartAt α K q =
      ω.hamiltonianVectorField (K q.1) q.2 := by
  rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply,
    TangentBundle.continuousLinearMapAt_model_space,
    SymplecticForm.hamiltonianVectorField_constSmooth]
  rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Ks Kt : P → ℝ × ℝ → V → ℝ} {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {W : Set (P × (ℝ × ℝ))}

/-- The Hamiltonian vector fields of a `C²` family are `C¹` in all variables. -/
private theorem contDiffOn_hamiltonianVectorField_family (ω : SymplecticForm V) (hW : IsOpen W)
    {G : P → ℝ × ℝ → V → ℝ} (hG : ContDiffOn ℝ 2 (uncurry (uncurry G)) (W ×ˢ univ)) :
    ContDiffOn ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦
      ω.hamiltonianVectorField (uncurry G q.1) q.2) (W ×ˢ univ) := fun q hq ↦
  (ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1) (p := q.1) (x := q.2)
    ((hG.contDiffAt ((hW.prod isOpen_univ).mem_nhds hq)).of_le
      (by norm_num))).contDiffWithinAt

/-- **Uniform bounds of the data over a compact set of parameters.** Over a compact set of pairs
`(p, z)` and a compact set of values, the structures are uniformly tame, the Hamiltonian vector
fields are bounded, and the derivative of a solution of the Floer equation is bounded in terms of
its energy density. -/
private theorem exists_pos_forall_mem_bounds (ω : SymplecticForm V) (hW : IsOpen W)
    (hKs : ContDiffOn ℝ 2 (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry (uncurry Kt)) (W ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (htame : ∀ q ∈ W, ∀ x, ω.Tames (J q.1 q.2 x)) {K : Set V} (hK : IsCompact K)
    {Q : Set (P × (ℝ × ℝ))} (hQ : IsCompact Q) (hQW : Q ⊆ W) :
    ∃ c > 0, ∃ B, ∃ A > 0, ∀ q ∈ Q, (∀ x ∈ K, (∀ v, c * ‖v‖ ^ 2 ≤ ω v (J q.1 q.2 x v)) ∧
        ‖ω.hamiltonianVectorField (Ks q.1 q.2) x‖ ≤ B ∧
        ‖ω.hamiltonianVectorField (Kt q.1 q.2) x‖ ≤ B) ∧
      ∀ u : ℝ × ℝ → V, u q.2 ∈ K → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J q.1 q.2 (u q.2)) (ω.perturbedFDeriv (Ks q.1) (Kt q.1) u q.2 : ℝ × ℝ →ₗ[ℝ] V) →
          ‖fderiv ℝ u q.2‖ ^ 2 ≤
            A * ω.floerEnergyDensity (Ks q.1) (Kt q.1) u q.2 + 2 * (B + B) ^ 2 := by
  have hsub : Q ×ˢ K ⊆ W ×ˢ univ := prod_mono hQW (subset_univ _)
  obtain ⟨c, hc, hJc⟩ := (hQ.prod hK).exists_pos_forall_mul_norm_sq_le
    (b := fun q ↦ ((ContinuousLinearMap.compL ℝ V V ℝ).flip
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap).comp
        ω.toBilinForm.toContinuousBilinearMap)
    (((ContinuousLinearMap.compL ℝ V V ℝ).flip.continuous.comp_continuousOn
      (hJ.continuousOn.mono hsub)).clm_comp continuousOn_const)
    (fun q hq v hv ↦ by simpa using htame q.1 (hQW hq.1) q.2 v hv)
  obtain ⟨Bs, hBs⟩ := (hQ.prod hK).exists_bound_of_continuousOn
    ((ω.contDiffOn_hamiltonianVectorField_family hW hKs).continuousOn.mono hsub)
  obtain ⟨Bt, hBt⟩ := (hQ.prod hK).exists_bound_of_continuousOn
    ((ω.contDiffOn_hamiltonianVectorField_family hW hKt).continuousOn.mono hsub)
  obtain ⟨M, hM⟩ := (hQ.prod hK).exists_bound_of_continuousOn (hJ.continuousOn.mono hsub)
  refine ⟨c, hc, max Bs Bt, 2 * ((1 + |M|) ^ 2 / c), by positivity, fun q hq ↦ ⟨fun x hx ↦
    ⟨hJc (q, x) ⟨hq, hx⟩, (hBs (q, x) ⟨hq, hx⟩).trans (le_max_left _ _),
      (hBt (q, x) ⟨hq, hx⟩).trans (le_max_right _ _)⟩, fun u hu hsol ↦ ?_⟩⟩
  have hqu : (q, u q.2) ∈ Q ×ˢ K := ⟨hq, hu⟩
  have hP := ω.mul_opNorm_sq_le_of_isComplexLinearMap hc (fun a ↦ hJc _ hqu a)
    (fun a ↦ ContinuousLinearMap.le_of_opNorm_le _ ((hM _ hqu).trans (le_abs_self M)) a) hsol
  have hs := (hBs _ hqu).trans (le_max_left _ Bt)
  have ht := (hBt _ hqu).trans (le_max_right Bs _)
  have hX : ‖ω.hamiltonianOneForm (Ks q.1) (Kt q.1) q.2 (u q.2)‖ ≤ max Bs Bt + max Bs Bt := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg ((norm_nonneg _).trans hs) ((norm_nonneg _).trans ht)) fun v ↦ ?_
    rw [hamiltonianOneForm_apply, add_mul, mul_comm (max Bs Bt)]
    refine norm_add_le_of_le ?_ ?_ <;> rw [norm_smul]
    · exact mul_le_mul (norm_fst_le v) hs (norm_nonneg _) (norm_nonneg _)
    · exact mul_le_mul (norm_snd_le v) ht (norm_nonneg _) (norm_nonneg _)
  rw [← floerEnergyDensity_def] at hP
  have htri := norm_add_le (ω.perturbedFDeriv (Ks q.1) (Kt q.1) u q.2)
    (ω.hamiltonianOneForm (Ks q.1) (Kt q.1) q.2 (u q.2))
  rw [perturbedFDeriv_eq_sub, sub_add_cancel, ← perturbedFDeriv_eq_sub] at htri
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add_right hX _)) 2).trans
    (add_sq_le (a := ‖ω.perturbedFDeriv (Ks q.1) (Kt q.1) u q.2‖))
  rw [← le_div_iff₀' hc, mul_div_right_comm] at hP
  linarith

variable [FiniteDimensional ℝ P]

/-- **The bubble of a family.** Let the data be bounded over the ball of radius `r` about
`(p₀, z₀)`, as in `TauCeti.SymplecticForm.exists_pos_forall_mem_bounds`. If the energy densities of
solutions `u_n` at parameters `p_n → p₀`, of energy at most `E`, tend to infinity at points
`z_n → z₀`, then there is a nonconstant plane in `K` of finite area which is holomorphic for
`J(p₀, z₀, ·)`. This is the parametric rescaling theorem on manifolds, for the constant form `ω`. -/
private theorem exists_ne_const_of_tendsto_floerEnergyDensity_atTop (ω : SymplecticForm V)
    (hKs : ContDiffOn ℝ 2 (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry (uncurry Kt)) (W ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (htame : ∀ q ∈ W, ∀ x, ω.Tames (J q.1 q.2 x)) {K : Set V} (hK : IsCompact K) {c B : ℝ}
    (hc : 0 < c) {p₀ : P} {z₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hW : W = ball (p₀, z₀) r)
    (hb : ∀ q ∈ W, ∀ x ∈ K, (∀ v, c * ‖v‖ ^ 2 ≤ ω v (J q.1 q.2 x v)) ∧
        ‖ω.hamiltonianVectorField (Ks q.1 q.2) x‖ ≤ B ∧
        ‖ω.hamiltonianVectorField (Kt q.1 q.2) x‖ ≤ B)
    {p : ℕ → P} (hp : Tendsto p atTop (𝓝 p₀)) (hpr : ∀ n, p n ∈ ball p₀ r)
    {z : ℕ → ℝ × ℝ} (hz : Tendsto z atTop (𝓝 z₀)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (u n) (ball z₀ r)) (huK : ∀ n, MapsTo (u n) (ball z₀ r) K)
    (hsol : ∀ n, ∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) y (u n y)) (ω.perturbedFDeriv (Ks (p n)) (Kt (p n)) (u n) y : ℝ × ℝ →ₗ[ℝ] V))
    {E : ℝ} (hE : ∀ n, ∫⁻ y in ball z₀ r, ENNReal.ofReal
      (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) ≤ ENNReal.ofReal E)
    (hblow : Tendsto (fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (z n))
      atTop atTop) :
    ∃ v : ℝ × ℝ → V, ContDiff ℝ 1 v ∧ (∀ w, v w ∈ K) ∧
      (∀ w, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ z₀ (v w))
        (fderiv ℝ v w : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ w, ENNReal.ofReal
        (ω (fderiv ℝ v w stdComplexLineReal) (fderiv ℝ v w stdComplexLineImag)) ≠ ⊤ ∧
      ∀ a, v ≠ fun _ ↦ a := by
  have hWo : IsOpen W := hW ▸ isOpen_ball
  have hmem (n : ℕ) (y : ℝ × ℝ) (hy : y ∈ ball z₀ r) : (p n, y) ∈ W := by
    rw [hW, ← ball_prod_same]
    exact ⟨hpr n, hy⟩
  have hslice (n : ℕ) {G : P → ℝ × ℝ → V → ℝ}
      (hG : ContDiffOn ℝ 2 (uncurry (uncurry G)) (W ×ˢ univ)) :
      ContDiffOn ℝ 1 (uncurry (G (p n))) (ball z₀ r ×ˢ univ) :=
    (hG.of_le one_le_two).comp ((contDiff_const.prodMk contDiff_fst).prodMk
      contDiff_snd).contDiffOn fun q hq ↦ ⟨hmem n q.1 hq.1, mem_univ _⟩
  have hX {G : P → ℝ × ℝ → V → ℝ} (hG : ContDiffOn ℝ 2 (uncurry (uncurry G)) (W ×ˢ univ)) (x : V) :=
    ((ω.contDiffOn_hamiltonianVectorField_family hWo hG).mono (prod_mono subset_rfl
      (subset_univ (extChartAt 𝓘(ℝ, V) x).target))).congr fun q _ ↦
         hamiltonianVectorFieldInChartAt_constSmooth ω (uncurry G) x q
  have hω := ω.isNondegenerate_constSmooth
  obtain ⟨φ, c', ε, v, -, -, -, -, hv, hvK, -, -, hhol, hv0, -, harea⟩ :=
    hω.exists_rescale_tendstoLocallyUniformly_fderiv_extChartAt_comp_parametric
      (F := V) (e := id) hK (fun _ _ ↦ mdifferentiableAt_id) (injOn_id K) (J := J) (Ks := Ks)
      (Kt := Kt) (W := W) hWo (U := ball z₀ r) isOpen_ball (p₀ := p₀) (z₀ := z₀)
      (mem_ball_self hr) (hW ▸ mem_ball_self hr) (fun x _ ↦ ((hJ.of_le one_le_two).mono
        (prod_mono subset_rfl (subset_univ _))).congr fun q _ ↦
          almostComplexInChartAt_model_space (uncurry J) x q)
      (fun x _ ↦ hX hKs x) (fun x _ ↦ hX hKt x)
      (fun q hq x ↦ by
        rw [isNondegenerate_constSmooth_symplecticFormAt]
        exact htame q hq x) (c := c) (B := B) hc
      (fun q hq x hx v ↦ by
        rw [isNondegenerate_constSmooth_symplecticFormAt, mvfderiv_eq_fderiv_apply, fderiv_id]
        exact (hb q hq x hx).1 v)
      (fun q hq x hx ↦ by
        rw [mvfderiv_eq_fderiv_apply, fderiv_id, hamiltonianVectorField_constSmooth]
        exact (hb q hq x hx).2.1)
      (fun q hq x hx ↦ by
        rw [mvfderiv_eq_fderiv_apply, fderiv_id, hamiltonianVectorField_constSmooth]
        exact (hb q hq x hx).2.2)
      hp hmem (u := u) (z := z) (fun n ↦ (hu n).contMDiffOn) huK
      (fun n ↦ (ω.continuousOn_floerEnergyDensity isOpen_ball ((hu n).of_le (by simp))
        (hslice n hKs) (hslice n hKt)).congr fun y _ ↦ ω.floerEnergyDensity_constSmooth _ _ _ y)
      (fun n y hy ↦ by
        rw [toLinearMap_perturbedMFDeriv_constSmooth]
        exact hsol n y hy) hz (by simpa only [floerEnergyDensity_constSmooth] using hblow)
  rw [eval₂_constSmooth_mfderiv_stdComplexLine] at hv0
  simp only [eval₂_constSmooth_mfderiv_stdComplexLine, floerEnergyDensity_constSmooth] at harea
  refine ⟨v, hv.contDiff, hvK, fun w ↦ ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((harea r hr).trans (liminf_le_of_frequently_le' (.of_forall fun n ↦ hE _))), ?_⟩
  · rw [isComplexLinearMap_stdComplexLine_iff]
    have h := hhol w
    rw [mfderiv_eq_fderiv] at h
    exact h
  · rintro a rfl
    simp at hv0

/-- **No blow-up of the derivatives, for a family of data.** Let the perturbation `K_s ds + K_t dt`
and `J(p, z, x)` be `C²` on `W × V`, for an open set `W` of pairs `(p, z)` of a parameter and a
point of the plane, with `J(p, z, x)` tamed by `ω` for all `(p, z) ∈ W` and `x ∈ V`. Let `u_n` be
smooth solutions on the open set `U` of the Floer equation at parameters `p_n → p₀`, with values in
a compact set and energy at most `E`. Then the derivatives of the `u_n` do not tend to infinity at
points `z_n → z₀ ∈ U` with `(p₀, z₀) ∈ W`. -/
theorem not_tendsto_norm_fderiv_atTop_of_tendsto (ω : SymplecticForm V) (hW : IsOpen W)
    (hKs : ContDiffOn ℝ 2 (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry (uncurry Kt)) (W ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (htame : ∀ q ∈ W, ∀ x, ω.Tames (J q.1 q.2 x)) {K : Set V} (hK : IsCompact K)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p : ℕ → P} {p₀ : P} {z : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ U) (hpz₀ : (p₀, z₀) ∈ W)
    (hp : Tendsto p atTop (𝓝 p₀)) (hz : Tendsto z atTop (𝓝 z₀)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (u n) U) (huK : ∀ n, MapsTo (u n) U K)
    (hsol : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) y (u n y)) (ω.perturbedFDeriv (Ks (p n)) (Kt (p n)) (u n) y : ℝ × ℝ →ₗ[ℝ] V))
    {E : ℝ} (hE : ∀ n, ∫⁻ y in U, ENNReal.ofReal
      (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) ≤ ENNReal.ofReal E) :
    ¬ Tendsto (fun n ↦ ‖fderiv ℝ (u n) (z n)‖) atTop atTop := by
  intro hblow
  -- Shrink to a compact neighbourhood of `(p₀, z₀)`, over which the data are bounded.
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (hW.mem_nhds hpz₀) (prod_mem_nhds univ_mem (hU.mem_nhds hz₀)))
  have hCW : closedBall (p₀, z₀) r ⊆ W := fun q hq ↦ (hrW hq).1
  have hBU : ball z₀ r ⊆ U := fun y hy ↦
    (hrW (show (p₀, y) ∈ closedBall (p₀, z₀) r by
      rw [← closedBall_prod_same]
      exact ⟨mem_closedBall_self hr.le, ball_subset_closedBall hy⟩)).2.2
  obtain ⟨c, hc, B, A, hA, hb⟩ := ω.exists_pos_forall_mem_bounds hW hKs hKt hJ htame hK
    (isCompact_closedBall (p₀, z₀) r) hCW
  have hball : ball (p₀, z₀) r ⊆ closedBall (p₀, z₀) r := ball_subset_closedBall
  have hBW : ball (p₀, z₀) r ×ˢ (univ : Set V) ⊆ W ×ˢ univ := prod_mono (hball.trans hCW) subset_rfl
  -- From some index on, the parameters lie in the ball.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually (ball_mem_nhds p₀ hr))
  have hpN (n : ℕ) : p (n + N) ∈ ball p₀ r := hN _ (Nat.le_add_left N n)
  have htend := tendsto_add_atTop_nat N
  -- The energy densities blow up, as the derivatives do.
  have hblow' : Tendsto (fun n ↦ ω.floerEnergyDensity (Ks (p (n + N))) (Kt (p (n + N)))
      (u (n + N)) (z (n + N))) atTop atTop := by
    have h := tendsto_atTop_add_const_right atTop (-(2 * (B + B) ^ 2))
      (tendsto_atTop_mono' _ (((hz.comp htend).eventually (ball_mem_nhds z₀ hr)).mono fun n hn ↦
        (hb (p (n + N), z (n + N)) (hball (by rw [← ball_prod_same]; exact ⟨hpN n, hn⟩))).2
          (u (n + N)) (huK _ (hBU hn)) (hsol _ _ (hBU hn)))
        ((tendsto_pow_atTop two_ne_zero).comp (hblow.comp htend)))
    simp only [add_neg_cancel_right] at h
    exact (tendsto_const_mul_atTop_of_pos hA).1 h
  -- The bubble is a `J(p₀, z₀, ·)`-holomorphic plane of finite area, so it is constant.
  obtain ⟨v, hv, hvK, hhol, hvA, hne⟩ := ω.exists_ne_const_of_tendsto_floerEnergyDensity_atTop
    (hKs.mono hBW) (hKt.mono hBW) (hJ.mono hBW) (fun q hq ↦ htame q (hCW (hball hq))) hK hc hr rfl
    (fun q hq ↦ (hb q (hball hq)).1) (hp.comp htend) hpN (hz.comp htend)
    (fun n ↦ (hu _).mono hBU) (fun n ↦ (huK _).mono_left hBU)
    (fun n y hy ↦ hsol _ y (hBU hy)) (fun n ↦ (lintegral_mono_set hBU).trans (hE _)) hblow'
  obtain ⟨a, ha⟩ := ω.exists_eq_const_of_isComplexLinearMap_of_lintegral_ne_top hK
    (contDiffOn_univ.1 (hJ.comp ((contDiff_const (c := (p₀, z₀))).prodMk contDiff_id).contDiffOn
      fun x _ ↦ ⟨hpz₀, mem_univ x⟩)) (fun x _ ↦ htame _ hpz₀ x) hv hvK hhol hvA
  exact hne a ha

/-- **Floer solutions of bounded energy have bounded derivatives, uniformly in the parameter.** Let
the data be as in `TauCeti.SymplecticForm.not_tendsto_norm_fderiv_atTop_of_tendsto`, let `C` be a
compact set of parameters, `U` an open set with `C × U ⊆ W` and `D ⊆ U` compact. Then there is `M`
such that `‖du(z)‖ ≤ M` for every `z ∈ D` and every smooth solution `u` on `U` at a parameter in
`C`, with values in the compact set `K` and energy at most `E`. -/
theorem exists_forall_norm_fderiv_le_of_isCompact_prod (ω : SymplecticForm V) (hW : IsOpen W)
    (hKs : ContDiffOn ℝ 2 (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry (uncurry Kt)) (W ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (htame : ∀ q ∈ W, ∀ x, ω.Tames (J q.1 q.2 x)) {K : Set V} (hK : IsCompact K) {C : Set P}
    (hC : IsCompact C) {U D : Set (ℝ × ℝ)} (hU : IsOpen U) (hCU : C ×ˢ U ⊆ W) (hD : IsCompact D)
    (hDU : D ⊆ U) (E : ℝ) :
    ∃ M, ∀ p ∈ C, ∀ ⦃u : ℝ × ℝ → V⦄, ContDiffOn ℝ (⊤ : ℕ∞) u U → MapsTo u U K →
      (∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p y (u y))
        (ω.perturbedFDeriv (Ks p) (Kt p) u y : ℝ × ℝ →ₗ[ℝ] V)) →
      ∫⁻ y in U, ENNReal.ofReal (ω.floerEnergyDensity (Ks p) (Kt p) u y) ≤ ENNReal.ofReal E →
      ∀ z ∈ D, ‖fderiv ℝ u z‖ ≤ M := by
  by_contra hM
  push Not at hM
  -- Solutions `uₙ` for `pₙ ∈ C` with `‖duₙ(zₙ)‖ > n` at `zₙ ∈ D`; along a subsequence `pₙ → p₀ ∈ C`
  -- and `zₙ → z₀ ∈ D`.
  choose p hpC u hu huK hsol hE z hzD hz using fun n : ℕ ↦ hM n
  obtain ⟨⟨p₀, z₀⟩, h₀, ψ, hψ, hlim⟩ := (hC.prod hD).tendsto_subseq
    (x := fun n ↦ (p n, z n)) fun n ↦ ⟨hpC n, hzD n⟩
  refine ω.not_tendsto_norm_fderiv_atTop_of_tendsto hW hKs hKt hJ htame hK hU (hDU h₀.2)
    (hCU ⟨h₀.1, hDU h₀.2⟩) ((continuous_fst.tendsto _).comp hlim)
    ((continuous_snd.tendsto _).comp hlim)
    (fun n ↦ hu (ψ n)) (fun n ↦ huK (ψ n)) (fun n ↦ hsol (ψ n)) (fun n ↦ hE (ψ n)) ?_
  exact tendsto_atTop_mono (fun n ↦ (Nat.cast_le.2 (hψ.id_le n)).trans (hz (ψ n)).le)
    tendsto_natCast_atTop_atTop

omit [FiniteDimensional ℝ P] in
/-- The Hamiltonian one-form of a family of perturbations is smooth in all variables. -/
private theorem contDiffOn_hamiltonianOneForm_family (ω : SymplecticForm V) (hW : IsOpen W)
    {n : WithTop ℕ∞} (hKs : ContDiffOn ℝ (n + 1) (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ (n + 1) (uncurry (uncurry Kt)) (W ×ˢ univ)) :
    ContDiffOn ℝ n (fun q : (P × (ℝ × ℝ)) × V ↦
      ω.hamiltonianOneForm (Ks q.1.1) (Kt q.1.1) q.1.2 q.2) (W ×ˢ univ) := by
  have ha {m : WithTop ℕ∞} : ContDiff ℝ m fun q : P × ((ℝ × ℝ) × V) ↦ ((q.1, q.2.1), q.2.2) := by
    fun_prop
  exact (ω.contDiffOn_hamiltonianOneForm (Ks := Ks) (Kt := Kt)
    ((hW.prod isOpen_univ).preimage (ha (m := 0)).continuous)
    (hKs.comp ha.contDiffOn (mapsTo_preimage _ _))
    (hKt.comp ha.contDiffOn (mapsTo_preimage _ _))).comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)).contDiffOn fun q hq ↦ hq

omit [FiniteDimensional ℝ P] in
/-- **Elliptic regularity at one parameter.** For a smooth family of data, `C¹` solutions of the
Floer equation at a parameter are smooth. -/
private theorem contDiffOn_of_isComplexLinearMap_perturbedFDeriv_family (ω : SymplecticForm V)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) (W ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ)) {C : Set P}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hCU : C ×ˢ U ⊆ W) {p : P} (hp : p ∈ C) {f : ℝ × ℝ → V}
    (hf : ContDiffOn ℝ 1 f U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (f z))
      (ω.perturbedFDeriv (Ks p) (Kt p) f z : ℝ × ℝ →ₗ[ℝ] V)) : ContDiffOn ℝ (⊤ : ℕ∞) f U := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) fun y : (ℝ × ℝ) × V ↦ ((p, y.1), y.2) := by fun_prop
  have hm : MapsTo (fun y : (ℝ × ℝ) × V ↦ ((p, y.1), y.2)) (U ×ˢ univ) (W ×ˢ univ) :=
    fun y hy ↦ ⟨hCU ⟨hp, hy.1⟩, mem_univ _⟩
  exact ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv (J := J p) hU (hU.prod isOpen_univ)
    (hJ.comp hs.contDiffOn hm) ((hKs.comp hs.contDiffOn hm).of_le (by simp))
    ((hKt.comp hs.contDiffOn hm).of_le (by simp)) (fun _ hz ↦ ⟨hz, mem_univ _⟩) hf hfl

omit [FiniteDimensional ℝ P] in
/-- **Lower semicontinuity of the energy for a family of data.** If parameters `p_n → p₀` and `C¹`
maps `u_n → v` in `C¹`, locally uniformly on `U`, then the energy of `v` at `p₀` over a measurable
`S ⊆ U` is at most the `liminf` of the energies of `u_n` at `p_n`. -/
private theorem setLIntegral_floerEnergyDensity_le_liminf_family (ω : SymplecticForm V)
    (hW : IsOpen W) {C : Set P} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hCU : C ×ˢ U ⊆ W)
    (hKs : ContDiffOn ℝ 2 (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry (uncurry Kt)) (W ×ˢ univ)) {p : ℕ → P} (hp : ∀ n, p n ∈ C)
    {p₀ : P} (hp₀ : p₀ ∈ C) (hpp₀ : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) U) {v : ℝ × ℝ → V}
    (hconv : TendstoLocallyUniformlyOn u v atTop U)
    (hdconv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop U)
    {S : Set (ℝ × ℝ)} (hSU : S ⊆ U) (hS : MeasurableSet S) :
    ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v z) ≤
      liminf (fun n ↦ ∫⁻ z in S, ENNReal.ofReal
        (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) z)) atTop := by
  have hX := ω.contDiffOn_hamiltonianOneForm_family (Ks := Ks) (Kt := Kt) (n := 1) hW hKs hKt
  have hslice {G : P → ℝ × ℝ → V → ℝ}
      (hG : ContDiffOn ℝ 2 (uncurry (uncurry G)) (W ×ˢ univ)) {q : P} (hq : q ∈ C) :
      ContDiffOn ℝ 1 (uncurry (G q)) (U ×ˢ univ) :=
    (hG.of_le one_le_two).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun y hy ↦ ⟨hCU ⟨hq, hy.1⟩, mem_univ _⟩
  -- The energy densities converge pointwise.
  have hlim (z : ℝ × ℝ) (hz : z ∈ S) : Tendsto (fun n ↦ ENNReal.ofReal
      (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) z)) atTop
        (𝓝 (ENNReal.ofReal (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v z))) := by
    refine ENNReal.tendsto_ofReal ?_
    have hc := ω.continuousAt_apply_sub_stdComplexLine (y := (((p₀, z), v z), fderiv ℝ v z))
      (L := fun q : ((P × (ℝ × ℝ)) × V) × (ℝ × ℝ →L[ℝ] V) ↦ q.2)
      (X := (fun q : (P × (ℝ × ℝ)) × V ↦
        ω.hamiltonianOneForm (Ks q.1.1) (Kt q.1.1) q.1.2 q.2) ∘ Prod.fst) continuousAt_snd
      ((hX.continuousOn.continuousAt ((hW.prod isOpen_univ).mem_nhds
        ⟨hCU ⟨hp₀, hSU hz⟩, mem_univ _⟩)).comp_of_eq continuousAt_fst rfl)
    simpa only [floerEnergyDensity_def, perturbedFDeriv_eq_sub, Function.comp_def] using
      hc.tendsto.comp (((hpp₀.prodMk_nhds tendsto_const_nhds).prodMk_nhds
        (hconv.tendsto_at (hSU hz))).prodMk_nhds (hdconv.tendsto_at (hSU hz)))
  rw [setLIntegral_congr_fun hS fun z hz ↦ ((hlim z hz).liminf_eq).symm]
  exact lintegral_liminf_le' fun n ↦ (((ω.continuousOn_floerEnergyDensity hU (hu n)
    (hslice hKs (hp _)) (hslice hKt (hp _))).aemeasurable
      hU.measurableSet).ennreal_ofReal).mono_set hSU

/-- **Compactness of Floer solutions for a family of data.** Let the perturbation
`K_s ds + K_t dt` and `J(p, z, x)` be smooth on `W × V`, for an open set `W` of pairs `(p, z)` of a
parameter and a point of the plane, with `J(p, z, x)` tamed by `ω` for all `(p, z) ∈ W` and
`x ∈ V`. Let `C` be a compact set of parameters and `U` an open set with `C × U ⊆ W`. Let `u_n` be
`C¹` solutions on `U` of the Floer equation at parameters `p_n ∈ C`, with values in the compact set
`K` and with energies bounded on every compact subset of `U`.

Then along a subsequence the parameters converge to some `p₀ ∈ C`, and the `u_n` converge in `C¹`,
locally uniformly on `U`, to a smooth solution `v` at `p₀`, with values in `K`. The energy of `v`
over every measurable `S ⊆ U` is at most the `liminf` of the energies of the subsequence. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_forall_mem (ω : SymplecticForm V)
    (hW : IsOpen W) (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) (W ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) (W ×ˢ univ))
    (htame : ∀ q ∈ W, ∀ x, ω.Tames (J q.1 q.2 x)) {K : Set V} (hK : IsCompact K) {C : Set P}
    (hC : IsCompact C) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hCU : C ×ˢ U ⊆ W)
    {p : ℕ → P} (hp : ∀ n, p n ∈ C) {u : ℕ → ℝ × ℝ → V} (hu : ∀ n, ContDiffOn ℝ 1 (u n) U)
    (huK : ∀ n, MapsTo (u n) U K)
    (hfl : ∀ n, ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (p n) z (u n z)) (ω.perturbedFDeriv (Ks (p n)) (Kt (p n)) (u n) z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∀ D ⊆ U, IsCompact D → ∃ E : ℝ, ∀ n, ∫⁻ z in D, ENNReal.ofReal
      (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) z) ≤ ENNReal.ofReal E) :
    ∃ (φ : ℕ → ℕ) (p₀ : P) (v : ℝ × ℝ → V), StrictMono φ ∧ p₀ ∈ C ∧
      Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧ ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ MapsTo v U K ∧
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ z (v z))
        (ω.perturbedFDeriv (Ks p₀) (Kt p₀) v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      (∀ S ⊆ U, MeasurableSet S →
        ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v z) ≤
          liminf (fun n ↦ ∫⁻ z in S, ENNReal.ofReal
            (ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) z)) atTop) ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop U := by
  have hle {n : ℕ} : ((n : WithTop ℕ∞)) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hsm {q : P} (hq : q ∈ C) {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f U) :=
    ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv_family hKs hKt hJ hU hCU hq hf
  -- The derivatives are bounded on compact sets, as the energies are.
  have hbd (D : Set (ℝ × ℝ)) (hD : IsCompact D) (hDU : D ⊆ U) :
      ∃ M, ∀ n, ∀ z ∈ D, ‖fderiv ℝ (u n) z‖ ≤ M := by
    obtain ⟨L, hL, -, hDL, hLU⟩ := exists_compact_closed_between hD hU hDU
    obtain ⟨E, hE⟩ := hE L hLU hL
    obtain ⟨M, hM⟩ := ω.exists_forall_norm_fderiv_le_of_isCompact_prod hW (hKs.of_le (hle (n := 2)))
      (hKt.of_le (hle (n := 2))) (hJ.of_le (hle (n := 2))) htame hK hC isOpen_interior
      ((prod_mono subset_rfl (interior_subset.trans hLU)).trans hCU) hD hDL E
    exact ⟨M, fun n ↦ hM (p n) (hp n) ((hsm (hp n) (hu n) (hfl n)).mono (interior_subset.trans hLU))
      ((huK n).mono_left (interior_subset.trans hLU))
      (fun z hz ↦ hfl n z (hLU (interior_subset hz)))
      ((lintegral_mono_set interior_subset).trans (hE n))⟩
  -- By Arzelà–Ascoli a subsequence converges to a map `v`, and its parameters to `p₀ ∈ C`.
  obtain ⟨p₀, hp₀, φ₀, hφ₀, hpφ₀⟩ := hC.tendsto_subseq hp
  obtain ⟨φ₁, hφ₁, v, -, hconv⟩ := exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn
    hU (equicontinuousOn_of_forall_isCompact_norm_fderiv_le hU
      (fun n ↦ (hu (φ₀ n)).differentiableOn one_ne_zero)
      fun D hD hDU ↦ (hbd D hD hDU).imp fun M hM n ↦ hM (φ₀ n)) fun z hz ↦ ⟨K, hK, fun n ↦ huK _ hz⟩
  set φ : ℕ → ℕ := φ₀ ∘ φ₁
  have hpφ : Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) := hpφ₀.comp hφ₁.tendsto_atTop
  have hconv' : TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U := hconv
  have hvK : MapsTo v U K := fun z hz ↦
    hK.isClosed.mem_of_tendsto (hconv'.tendsto_at hz) (.of_forall fun n ↦ huK (φ n) hz)
  have hX := ω.contDiffOn_hamiltonianOneForm_family (Ks := Ks) (Kt := Kt) (n := 1) hW
    (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2)))
  have hvW (z : ℝ × ℝ) (hz : z ∈ U) : ((p₀, z), v z) ∈ W ×ˢ (univ : Set V) :=
    ⟨hCU ⟨hp₀, hz⟩, mem_univ _⟩
  obtain ⟨hv, hdconv, hvfl⟩ := tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub_parametric
    (hW.prod isOpen_univ) (hJ.of_le (hle (n := 1))) hX hU hpφ hvW
    (fun n ↦ hsm (hp _) (hu (φ n)) (hfl (φ n))) (fun n z _ w ↦ by simp)
    (fun n z hz ↦ (ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub
      (J := J (p (φ n)))).1 (hfl (φ n) z hz))
    (fun D hD hDU ↦ (hbd D hD hDU).imp fun M hM n ↦ hM (φ n)) fun z hz ↦ hconv'.tendsto_at hz
  have hvfl' (z : ℝ × ℝ) (hz : z ∈ U) :=
    (ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub (J := J p₀)).2
      (hvfl z hz)
  refine ⟨φ, p₀, v, hφ₀.comp hφ₁, hp₀, hpφ, hsm hp₀ hv hvfl', hvK, hvfl',
    fun S hSU hS ↦ ω.setLIntegral_floerEnergyDensity_le_liminf_family hW hU hCU
      (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2))) (fun n ↦ hp _) hp₀ hpφ
      (fun n ↦ hu (φ n)) hconv' hdconv hSU hS, hconv', hdconv⟩

end TauCeti.SymplecticForm
