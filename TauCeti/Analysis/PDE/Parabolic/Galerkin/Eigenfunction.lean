/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Basic
public import TauCeti.Analysis.PDE.Parabolic.DirichletProblem
public import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Galerkin approximations on a space spanned by eigenfunctions

Let `ι : V →L[ℝ] H` be the inclusion of a Gelfand triple `V ↪ H ↪ V*`, `A : V →L[ℝ] V*` an
energy operator and `e : F →L[ℝ] V` a finite-dimensional trial map, injective into the pivot
space `H`. The Galerkin approximation of the homogeneous equation `u' + A u = 0` is the solution
`c : ℝ → F` of

`⟪ι (e c'(t)), ι (e v)⟫ + A (e (c t)) (e v) = 0` for every `v : F`

(`TauCeti.PDE.existsUnique_galerkinSolution`). When the trial space is spanned by eigenvectors of
`A` relative to the pivot inner product, `A (e sⱼ) (e v) = κⱼ ⟪ι (e sⱼ), ι (e v)⟫`, the Galerkin
system decouples: its solution with initial value `∑ⱼ xⱼ sⱼ` at time `t₀` is

`c(t) = ∑ⱼ e^{-κⱼ (t - t₀)} xⱼ sⱼ`

(`TauCeti.PDE.galerkin_iff_eq_sum_exp_smul`). If moreover the eigenvector relation holds against
every test vector of `V`, not only those of the trial space, then the Galerkin approximation solves
the full equation `u' + A u = 0` in `V*` (`TauCeti.PDE.gelfandDual_add_eq_zero_of_galerkin`): the
Galerkin method is exact for initial data in the span of such eigenvectors.

On the interval `(a, b)`, with `V = H¹₀(a, b)`, `H = L²(a, b)` and `A` the Dirichlet energy
`∫ u' v'` of `-Δ`, the sine modes `sⱼ = sin ((j + 1) π (x - a) / (b - a))`, `j < m`, are such
eigenvectors, with eigenvalues `κⱼ = ((j + 1) π / (b - a))²`. Their span is the trial space of
the Galerkin method for the heat equation built on the Dirichlet eigenbasis, and

* the coordinates of the Galerkin approximation in the sine modes are
  `cⱼ(t) = e^{-κⱼ (t - t₀)} cⱼ(t₀)`
  (`TauCeti.PDE.galerkin_iff_apply_eq_exp_mul_intervalDomain`);
* the Galerkin approximation agrees with every weak solution of the heat equation
  `∂ₜu - Δu = 0` with zero boundary values and the same initial value
  (`TauCeti.PDE.eqOn_valueL_sum_smul_of_galerkin_intervalDomain`).

On `(0, π)` with `u₀ = sin x` and any `m ≥ 1`, the initial value is the first trial vector, and
every Galerkin approximation is the exact solution `u(t) = e^{-t} sin x`.

## Main declarations

* `TauCeti.PDE.galerkin_iff_eq_sum_exp_smul`: the Galerkin system on a span of eigenvectors.
* `TauCeti.PDE.gelfandDual_add_eq_zero_of_galerkin`: such a Galerkin approximation solves the
  full equation.
* `TauCeti.PDE.galerkin_iff_apply_eq_exp_mul_intervalDomain`,
  `TauCeti.PDE.eqOn_valueL_sum_smul_of_galerkin_intervalDomain`: the heat equation on an
  interval with the sine modes as trial vectors.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.2 (Galerkin approximations, built
  on the Dirichlet eigenbasis).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real InnerProductSpace

namespace TauCeti.PDE

section Abstract

variable {V H F J : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype J]

omit [FiniteDimensional ℝ F] in
/-- The curve `t ↦ ∑ⱼ e^{-κⱼ (t - t₀)} xⱼ sⱼ` has derivative `∑ⱼ -κⱼ e^{-κⱼ (t - t₀)} xⱼ sⱼ`. -/
private theorem hasDerivAt_sum_exp_smul (s : J → F) (κ x : J → ℝ) (t₀ t : ℝ) :
    HasDerivAt (fun t ↦ ∑ j, (Real.exp (-κ j * (t - t₀)) * x j) • s j)
      (∑ j, (-κ j * (Real.exp (-κ j * (t - t₀)) * x j)) • s j) t := by
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have h := ((((hasDerivAt_id' t).sub_const t₀).const_mul (-κ j)).exp.mul_const (x j)).smul_const
    (s j)
  convert h using 2
  ring

/-- **Galerkin approximations on a span of eigenvectors.** Let the trial vectors `sⱼ` be
eigenvectors of the energy operator relative to the pivot inner product on the trial space:
`A (e sⱼ) (e v) = κⱼ ⟪ι (e sⱼ), ι (e v)⟫` for every `v`. Then a curve `c` is the Galerkin
approximation of `u' + A u = 0` with initial value `∑ⱼ xⱼ sⱼ` at time `t₀` exactly when
`c(t) = ∑ⱼ e^{-κⱼ (t - t₀)} xⱼ sⱼ`: the Galerkin system decouples into the scalar equations
`cⱼ' = -κⱼ cⱼ`. -/
theorem galerkin_iff_eq_sum_exp_smul (ι : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V)
    (e : F →L[ℝ] V) (he : Function.Injective (ι.comp e)) {s : J → F} {κ : J → ℝ}
    (hs : ∀ j v, A (e (s j)) (e v) = κ j * ⟪ι (e (s j)), ι (e v)⟫_ℝ) (x : J → ℝ) (t₀ : ℝ)
    (c : ℝ → F) :
    (c t₀ = ∑ j, x j • s j ∧ ContDiff ℝ 1 c ∧
      ∀ t v, ⟪ι (e (deriv c t)), ι (e v)⟫_ℝ + A (e (c t)) (e v) = 0) ↔
      c = fun t ↦ ∑ j, (Real.exp (-κ j * (t - t₀)) * x j) • s j := by
  set d : ℝ → F := fun t ↦ ∑ j, (Real.exp (-κ j * (t - t₀)) * x j) • s j
  have hdsol : d t₀ = ∑ j, x j • s j ∧ ContDiff ℝ 1 d ∧
      ∀ t v, ⟪ι (e (deriv d t)), ι (e v)⟫_ℝ + A (e (d t)) (e v) = 0 := by
    refine ⟨by simp [d], by fun_prop, fun t v ↦ ?_⟩
    rw [(hasDerivAt_sum_exp_smul s κ x t₀ t).deriv]
    simp only [d, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, sum_inner, real_inner_smul_left, hs,
      smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by ring
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ hdsol⟩
  obtain ⟨_, -, huniq⟩ := existsUnique_galerkinSolution ι A e he (f := fun _ ↦ 0)
    continuous_const (∑ j, x j • s j) t₀
  refine (huniq c ⟨hc.1, hc.2.1, fun t v ↦ ?_⟩).trans (huniq d ⟨hdsol.1, hdsol.2.1, fun t v ↦ ?_⟩
    ).symm
  · simpa using hc.2.2 t v
  · simpa using hdsol.2.2 t v

/-- **Galerkin approximations on a span of eigenvectors solve the full equation.** Let the trial
vectors `sⱼ` be eigenvectors of the energy operator against every test vector:
`A (e sⱼ) w = κⱼ ⟪ι (e sⱼ), ι w⟫` for every `w : V`. Then the Galerkin approximation `c` of
`u' + A u = 0` with initial value in their span solves the equation in `V*` at every time:
`ι* ι (e c'(t)) + A (e (c t)) = 0`. -/
theorem gelfandDual_add_eq_zero_of_galerkin (ι : V →L[ℝ] H) (A : V →L[ℝ] StrongDual ℝ V)
    (e : F →L[ℝ] V) (he : Function.Injective (ι.comp e)) {s : J → F} {κ : J → ℝ}
    (hs : ∀ j w, A (e (s j)) w = κ j * ⟪ι (e (s j)), ι w⟫_ℝ) {x : J → ℝ} {t₀ : ℝ}
    {c : ℝ → F} (hc₀ : c t₀ = ∑ j, x j • s j) (hc : ContDiff ℝ 1 c)
    (heq : ∀ t v, ⟪ι (e (deriv c t)), ι (e v)⟫_ℝ + A (e (c t)) (e v) = 0) (t : ℝ) :
    ι.gelfandDual (ι (e (deriv c t))) + A (e (c t)) = 0 := by
  have hcd := (galerkin_iff_eq_sum_exp_smul ι A e he (fun j v ↦ hs j (e v)) x t₀ c).1
    ⟨hc₀, hc, heq⟩
  subst hcd
  rw [(hasDerivAt_sum_exp_smul s κ x t₀ t).deriv]
  ext w
  simp only [map_sum, map_smul, add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.gelfandDual_apply, hs, smul_eq_mul, zero_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by ring

end Abstract

section Interval

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {a b : ℝ} {m : ℕ} {s : Fin m → W1p0 volume (intervalDomain a b) 2}

/-- The trial map `x ↦ ∑ⱼ xⱼ sⱼ` of a finite family in `H¹₀(a, b)`. -/
private def trialL (s : Fin m → W1p0 volume (intervalDomain a b) 2) :
    (Fin m → ℝ) →L[ℝ] W1p0 volume (intervalDomain a b) 2 :=
  (Fintype.linearCombination ℝ s).toContinuousLinearMap

private theorem trialL_apply (x : Fin m → ℝ) : trialL s x = ∑ j, x j • s j :=
  Fintype.linearCombination_apply ℝ s x

/-- The sine modes are linearly independent in `L²(a, b)`, so the trial map is injective into the
pivot space. -/
private theorem injective_valueL_comp_trialL (hab : a < b)
    (hs : ∀ j : Fin m, W1p.value (s j : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => Real.sin ((j + 1 : ℕ) * π * (x 0 - a) / (b - a))) :
    Function.Injective ((W1p0.valueL (mu := volume) (Omega := intervalDomain a b) (p := 2)).comp
      (trialL s)) := by
  have hli : LinearIndependent ℝ fun j ↦ W1p0.valueL (s j) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun j ↦ ?_) fun i j hij ↦ ?_
    · intro h0
      have h := norm_value_sq_of_value_ae_eq_sin hab (Nat.succ_pos _) (hs j)
      rw [← W1p0.valueL_apply, h0, norm_zero] at h
      linarith [sub_pos.2 hab]
    · have hne := sq_natCast_mul_pi_div_ne hab (j := i + 1) (k := j + 1)
        (by have := Fin.val_ne_of_ne hij; omega)
      dsimp only
      rw [W1p0.valueL_apply, W1p0.valueL_apply]
      refine inner_value_eq_zero_of_energyFormH1_eq_of_ne (c := 0)
        (ae_of_all _ fun _ ↦ Matrix.isSymm_one) hne (fun w ↦ ?_) fun w ↦ ?_
      · rw [energyFormH1_eq_of_value_ae_eq_sin hab _ (hs i) w, W1p0.valueL_apply,
          W1p0.valueL_apply]
      · rw [energyFormH1_eq_of_value_ae_eq_sin hab _ (hs j) w, W1p0.valueL_apply,
          W1p0.valueL_apply]
  convert (linearIndependent_iff_injective_fintypeLinearCombination.1 hli) using 1
  ext x
  simp [trialL_apply, Fintype.linearCombination_apply]

/-- The trial vectors `sⱼ` are eigenvectors of the Dirichlet energy of `-Δ` against every test
vector of `H¹₀(a, b)`, with eigenvalues `((j + 1) π / (b - a))²`. -/
private theorem energyFormH1L0_trialL_single (hab : a < b)
    (hs : ∀ j : Fin m, W1p.value (s j : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => Real.sin ((j + 1 : ℕ) * π * (x 0 - a) / (b - a)))
    (j : Fin m) (w : W1p0 volume (intervalDomain a b) 2) :
    energyFormH1L0 (memLp_energyIntegrand_const_zero_zero 1) (trialL s (Pi.single j 1)) w =
      ((j + 1 : ℕ) * π / (b - a)) ^ 2 *
        ⟪W1p0.valueL (trialL s (Pi.single j 1)), W1p0.valueL w⟫_ℝ := by
  have hsj : trialL s (Pi.single j 1) = s j := by simp [trialL_apply, Pi.single_apply]
  rw [energyFormH1L0_apply, hsj]
  exact energyFormH1_eq_of_value_ae_eq_sin hab _ (hs j) w

/-- The Galerkin equation in the sine modes, tested against the trial space, in the form of
`TauCeti.PDE.galerkin_iff_eq_sum_exp_smul`. -/
private theorem galerkin_trialL_iff (c : ℝ → Fin m → ℝ) :
    (∀ t (v : Fin m → ℝ),
      ⟪W1p0.valueL (trialL s (deriv c t)), W1p0.valueL (trialL s v)⟫_ℝ +
        energyFormH1L0 (memLp_energyIntegrand_const_zero_zero 1) (trialL s (c t))
          (trialL s v) = 0) ↔
      ∀ t (v : Fin m → ℝ),
        ⟪W1p0.valueL (∑ j, deriv c t j • s j), W1p0.valueL (∑ j, v j • s j)⟫_ℝ +
          energyFormH1 (fun _ => 1) 0 0
            ((∑ j, c t j • s j : W1p0 volume (intervalDomain a b) 2) :
              W1p volume (intervalDomain a b) 2)
            ((∑ j, v j • s j : W1p0 volume (intervalDomain a b) 2) :
              W1p volume (intervalDomain a b) 2) = 0 := by
  simp only [trialL_apply, energyFormH1L0_apply]

/-- **The Galerkin system of the heat equation in the sine modes.** On the interval `(a, b)` let
the trial vectors `sⱼ ∈ H¹₀(a, b)`, `j < m`, be the sine modes
`sin ((j + 1) π (x - a) / (b - a))`. A curve of coordinates `c : ℝ → ℝᵐ` is a Galerkin
approximation of the heat equation `∂ₜu - Δu = 0` with zero boundary values, that is

`∫ ∂ₜuₘ v + ∫ ∂ₓuₘ ∂ₓv = 0` for every `v` in the span of the `sⱼ`, `uₘ(t) = ∑ⱼ cⱼ(t) sⱼ`,

exactly when each coordinate decays at its own rate:
`cⱼ(t) = e^{-((j + 1) π / (b - a))² (t - t₀)} cⱼ(t₀)`. -/
theorem galerkin_iff_apply_eq_exp_mul_intervalDomain (hab : a < b)
    (hs : ∀ j : Fin m, W1p.value (s j : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => Real.sin ((j + 1 : ℕ) * π * (x 0 - a) / (b - a)))
    (t₀ : ℝ) (c : ℝ → Fin m → ℝ) :
    (ContDiff ℝ 1 c ∧ ∀ t (v : Fin m → ℝ),
      ⟪W1p0.valueL (∑ j, deriv c t j • s j), W1p0.valueL (∑ j, v j • s j)⟫_ℝ +
        energyFormH1 (fun _ => 1) 0 0
          ((∑ j, c t j • s j : W1p0 volume (intervalDomain a b) 2) :
            W1p volume (intervalDomain a b) 2)
          ((∑ j, v j • s j : W1p0 volume (intervalDomain a b) 2) :
            W1p volume (intervalDomain a b) 2) = 0) ↔
      ∀ t j, c t j = Real.exp (-((j + 1 : ℕ) * π / (b - a)) ^ 2 * (t - t₀)) * c t₀ j := by
  have key := galerkin_iff_eq_sum_exp_smul W1p0.valueL _ (trialL s)
    (injective_valueL_comp_trialL hab hs) (fun j v ↦ energyFormH1L0_trialL_single hab hs j _)
    (c t₀) t₀ c
  rw [← galerkin_trialL_iff]
  refine (and_iff_right (pi_eq_sum_univ' (c t₀))).symm.trans
    (key.trans ⟨fun h t j ↦ ?_, fun h ↦ ?_⟩)
  · simpa [Finset.sum_apply, Pi.single_apply] using congr_fun (congr_fun h t) j
  · funext t j
    simp [Finset.sum_apply, Pi.single_apply, h t j]

/-- **Galerkin approximations of the heat equation in the sine modes are exact.** On the interval
`(a, b)` let the trial vectors `sⱼ ∈ H¹₀(a, b)`, `j < m`, be the sine modes
`sin ((j + 1) π (x - a) / (b - a))`, and let `uₘ(t) = ∑ⱼ cⱼ(t) sⱼ` be a Galerkin approximation of
the heat equation `∂ₜu - Δu = 0` with zero boundary values, as in
`TauCeti.PDE.galerkin_iff_apply_eq_exp_mul_intervalDomain`. Then every weak solution of the heat
equation on `(t₀, t₁) × (a, b)` with zero boundary values and initial value `uₘ(t₀)`, in the sense
of `TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, agrees with `uₘ`: its
continuous `L²(a, b)`-valued representative is `uₘ(t)` on `[t₀, t₁]`.

On `(0, π)` with initial value `sin x = s₀`, for any `m ≥ 1`, every Galerkin approximation is
therefore the exact solution `u(t) = e^{-(t - t₀)} sin x`. -/
theorem eqOn_valueL_sum_smul_of_galerkin_intervalDomain (hab : a < b)
    (hs : ∀ j : Fin m, W1p.value (s j : W1p volume (intervalDomain a b) 2)
      =ᵐ[volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => Real.sin ((j + 1 : ℕ) * π * (x 0 - a) / (b - a)))
    {t₀ t₁ : ℝ} {c : ℝ → Fin m → ℝ} (hc : ContDiff ℝ 1 c)
    (hgal : ∀ t (v : Fin m → ℝ),
      ⟪W1p0.valueL (∑ j, deriv c t j • s j), W1p0.valueL (∑ j, v j • s j)⟫_ℝ +
        energyFormH1 (fun _ => 1) 0 0
          ((∑ j, c t j • s j : W1p0 volume (intervalDomain a b) 2) :
            W1p volume (intervalDomain a b) 2)
          ((∑ j, v j • s j : W1p0 volume (intervalDomain a b) 2) :
            W1p volume (intervalDomain a b) 2) = 0)
    {u : ℝ → W1p0 volume (intervalDomain a b) 2}
    {u' : ℝ → StrongDual ℝ (W1p0 volume (intervalDomain a b) 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := volume) (Omega := intervalDomain a b) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 volume (intervalDomain a b) 2,
      u' t v + energyFormH1 (fun _ => 1) 0 0 (u t : W1p volume (intervalDomain a b) 2)
        (v : W1p volume (intervalDomain a b) 2) = 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : w t₀ = W1p0.valueL (∑ j, c t₀ j • s j)) :
    EqOn w (fun t => W1p0.valueL (∑ j, c t j • s j)) (Icc t₀ t₁) := by
  set ι := W1p0.valueL (mu := volume) (Omega := intervalDomain a b) (p := 2)
  -- The Galerkin approximation solves the heat equation in `H⁻¹(a, b)` at every time.
  have hsol := gelfandDual_add_eq_zero_of_galerkin ι
    (energyFormH1L0 (memLp_energyIntegrand_const_zero_zero 1)) (trialL s)
    (injective_valueL_comp_trialL hab hs) (energyFormH1L0_trialL_single hab hs)
    (pi_eq_sum_univ' (c t₀)) hc ((galerkin_trialL_iff c).2 hgal)
  -- It is a `C¹` curve, so its classical time derivative is its weak one.
  set L : (Fin m → ℝ) →L[ℝ] StrongDual ℝ (W1p0 volume (intervalDomain a b) 2) :=
    ι.gelfandDual.comp (ι.comp (trialL s))
  have hc' : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hcw : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩ c (deriv c) 1 :=
    hasWeakLineDerivOn_of_hasLineDerivAt (hc.continuous.locallyIntegrable.locallyIntegrableOn _)
      (hc'.locallyIntegrable.locallyIntegrableOn _) fun t _ ↦ by
        simpa using (hc.differentiable one_ne_zero t).hasDerivAt.hasFDerivAt.hasLineDerivAt 1
  -- `L ∘ c` is the composed Gelfand-dual curve `t ↦ ι* ι uₘ(t)` by the definition of `L`.
  have hweak : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (trialL s (c t)))) (fun t ↦ L (deriv c t)) 1 := by
    simpa only [L, Function.comp_def, ContinuousLinearMap.comp_apply] using
      hcw.clm_comp (G := StrongDual ℝ (W1p0 volume (intervalDomain a b) 2)) L
  have h := eqOn_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 (a := fun _ _ => 1)
    (b := fun _ => 0) (c := fun _ => 0) (f := fun _ => 0) (lam := 1) (Lam := 1) (beta := 0)
    (gamma := 0) (u₂ := fun t ↦ trialL s (c t)) (w₂ := fun t ↦ ι (trialL s (c t)))
    (ha := ae_of_all _ fun _ ↦ aestronglyMeasurable_const)
    (hb := ae_of_all _ fun _ ↦ aestronglyMeasurable_const)
    (hc := ae_of_all _ fun _ ↦ aestronglyMeasurable_const)
    (hell := ae_of_all _ fun _ ↦
      (uniformlyEllipticOn_const_one_one _).isUniformlyEllipticAE_of_ae_isSymm
        (ae_of_all _ fun _ ↦ Matrix.isSymm_one)
        (intervalDomain a b).isOpen.measurableSet.nullMeasurableSet)
    (hb_bound := ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp)
    (hc_bound := ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ by simp)
    (h₁ := hd) (h₂ := hweak) (hu₁ := hu) (hu₁' := hu')
    (hu₂ := (((trialL s).continuous.comp hc.continuous).memLp_restrict_Ioc 2).mono_measure
      (Measure.restrict_mono_set _ Ioo_subset_Ioc_self))
    (hu₂' := (Continuous.memLp_restrict_Ioc
      (E := StrongDual ℝ (W1p0 volume (intervalDomain a b) 2)) (L.continuous.comp hc') 2
      ).mono_measure (Measure.restrict_mono_set _ Ioo_subset_Ioc_self))
    (heq₁ := heq.mono fun t ht v ↦ (ht v).trans (by simp))
    (heq₂ := ae_of_all _ fun t v ↦ by
      have h := congr($(hsol t) v)
      rw [add_apply, energyFormH1L0_apply, zero_apply] at h
      -- `L (deriv c t) v` is `⟪uₘ'(t), v⟫` by the definition of `L`.
      exact h.trans (by simp))
    (hw₁ := hw) (hae₁ := hae)
    (hw₂ := (ι.continuous.comp ((trialL s).continuous.comp hc.continuous)).continuousOn)
    (hae₂ := ae_of_all _ fun _ ↦ rfl) (h₀ := by rw [h₀, trialL_apply])
  simpa only [trialL_apply] using h

end Interval

end TauCeti.PDE
