/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.Manifold
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Compactness.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.FormIntegral
import TauCeti.Order.Interval.Set.LinearOrder

/-!
# Closed two-forms over continuation cylinders of bounded energy

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `H(s, t)` and `J(s, t)` be
Floer data on the cylinder, of period one in `t`, which do not depend on `s` for `s ≤ s₀` and for
`s ≥ s₁`, such as the data of a continuation map, and such that the one-periodic orbits of
`H(s₀, ·)` and of `H(s₁, ·)` are isolated. This file shows that the energy of a solution `u`
of the Floer equation `∂ₛu + J(s, t)(u) (∂ₜu - X_{H(s, t)}(u)) = 0` on a band `(a, b) × ℝ` controls
the integral of every closed two-form `φ` along `u`: for every `E₀` there is a constant `C` with
`‖∫_{[x, y] × [0, 1]} u^* φ‖ ≤ C` for all solutions of energy at most `E₀`, on all bands, and all
heights `x ≤ y` in the band. For data `H_p`, `J_p` with fixed ends, where the Hamiltonian vector
fields `X_{H_p(s, t)}` and the almost complex structures `J_p(s, t)` are continuous in the charts of
`M` jointly in the parameter `p` in a compact set, the constant can be chosen independently of `p`.

For data independent of `s` this is
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`. Here it
applies to the parts of the band below `s₀` and above `s₁`, whose lengths are not bounded. The part
between the heights `s₀ - 1` and `s₁ + 1` lies in a fixed compact part of the cylinder, over which
the integral is bounded in terms of the energy
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`).

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_forall_norm_rectangleIntegral_le_of_floer_of_ends`: the integral of a closed two-form over
  a continuation cylinder is bounded in terms of the energy.
* `exists_forall_norm_rectangleIntegral_le_of_floer_of_ends_of_isCompact`: the same, uniformly for a
  compact family of data with fixed ends.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Sections 4.7 (long thin cylinders) and 8.1 (the energy of solutions of the inhomogeneous
  equation).
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E HM M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ω : SmoothTwoForm I M} {φ : RoughForm I M G 2}
  {P : Type*} [TopologicalSpace P] {C : Set P} {H : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {H₀ H₁ : ℝ → M → ℝ}
  {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The bound over a part in a fixed window.** Let `H_p` and `J_p` be a family of Floer data on
the cylinder such that the Hamiltonian vector fields `X_{H_p(s, t)}` and the almost complex
structures `J_p(s, t)` are continuous in the charts of `M`, jointly in `p`, `(s, t)` and the point,
over a compact set `C` of parameters. The integrals of
a continuous two-form over the parts `[x, y] × [0, 1]`, with `m ≤ x ≤ y ≤ m'`, of the solutions of
the Floer equations of `H_p` and `J_p`, `p ∈ C`, on a band, of energy at most `E₀`, are bounded. -/
private theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_mem_Icc
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 0 φ) (hC : IsCompact C)
    (hX : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry H))
      ((C ×ˢ univ) ×ˢ (extChartAt I α).target))
    (hJ : ∀ α, ContinuousOn (Floer.almostComplexInChartAt I α (uncurry J))
      ((C ×ˢ univ) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z x, (hω.symplecticFormAt x).Tames (J p z x)) (m m' E₀ : ℝ) :
    ∃ B, ∀ p ∈ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J p z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (H p) u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (H p) u z) ≤ ENNReal.ofReal E₀ →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → m ≤ x → y ≤ m' →
        ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ B := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  set D : Set (ℝ × ℝ) := Icc m m' ×ˢ Icc 0 1
  have hsub (α : M) : (C ×ˢ D) ×ˢ (extChartAt I α).target ⊆
      (C ×ˢ univ) ×ˢ (extChartAt I α).target := prod_mono_left (prod_mono_right (subset_univ D))
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ
    (hC.prod (isCompact_Icc.prod isCompact_Icc : IsCompact D)) (Ks := fun _ _ _ ↦ 0)
    (fun α ↦ (continuousOn_const (c := (0 : E))).congr fun _ _ ↦
      congrFun (hamiltonianVectorFieldInChartAt_zero ω α) _)
    (fun α ↦ (hX α).mono (hsub α)) (fun α ↦ (hJ α).mono (hsub α))
    (fun p hp x ↦ hJt p.1 hp.1 p.2 x) E₀
  refine ⟨B, fun p hp u a b hu hper hfl hE x hx y hy hxy hmx hym ↦ ?_⟩
  have hsub : Icc x y ×ˢ Icc (0 : ℝ) 1 ⊆ Ioo a b ×ˢ Icc 0 1 :=
    prod_mono (Icc_subset_Ioo hx.1 hy.2) subset_rfl
  have hband (z : ℝ × ℝ) (hz : z ∈ Icc x y ×ˢ Icc (0 : ℝ) 1) : z ∈ Ioo a b ×ˢ univ :=
    ⟨(hsub hz).1, mem_univ _⟩
  -- The part is the integral of the integrand over `[x, y] × [0, 1]`.
  obtain ⟨u', hu', -, heq⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioo_prod (n := 1)
    hx.1 hy.2 hu hper
  rw [← hφ.setIntegral_eq_rectangleIntegral_of_eqOn hu' (Prod.mk_le_mk.2 ⟨hxy, zero_le_one⟩)
    fun z hz ↦ (heq z ⟨hz.1.1, hz.2.1⟩).symm, ← Icc_prod_Icc]
  exact hB (p := p) (measurableSet_Icc.prod measurableSet_Icc)
    (fun z hz ↦ ⟨hp, Icc_subset_Icc hmx hym hz.1, hz.2⟩)
    (fun z hz ↦ (hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (hband z hz))).mdifferentiableAt one_ne_zero)
    (fun z hz ↦ hfl z (hband z hz)) ((lintegral_mono_set hsub).trans hE)

/-- **The bound over an end of a continuation cylinder.** Let `H₀(t)` and `J₀(t)` be Floer data of
period one such that the one-periodic orbits of `H₀` are isolated. Then the integrals of the closed
two-form `φ` over the parts of heights in a band `(a, b)`, of the solutions on that band of the
Floer equation of any data `H` and `J` which agree there with `H₀` and `J₀`, of energy at most `E₀`,
are bounded, whatever the length of the parts. -/
private theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_eqOn
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H₀)) (hH₀p : Periodic H₀ 1)
    (hJ₀ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J₀ z.2)
      (univ ×ˢ (extChartAt I α).target)) (hJ₀p : Periodic J₀ 1)
    (hJ₀t : ∀ t x, (hω.symplecticFormAt x).Tames (J₀ t x))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
        x' 0 = y → x' = x) (E₀ : ℝ) :
    ∃ B, ∀ ⦃H : ℝ × ℝ → M → ℝ⦄ ⦃J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, (∀ s ∈ Ioo a b, ∀ t, H (s, t) = H₀ t ∧ J (s, t) = J₀ t) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) H u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) ≤ ENNReal.ofReal E₀ →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ B := by
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_floer hφ hdφ hH₀ hH₀p hJ₀ hJ₀p
    hJ₀t hiso E₀
  refine ⟨B, fun H J u a b hS hu hper hfl hE ↦ hB hu hper (fun z hz ↦ ?_) (le_of_eq_of_le ?_ hE)⟩
  · have h := hfl z hz
    rwa [ω.perturbedMFDeriv_congr_perturbation (Kt' := fun w ↦ H₀ w.2) u rfl
      (hS z.1 hz.1 z.2).1, (hS z.1 hz.1 z.2).2] at h
  · refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Icc) fun z hz ↦ ?_
    exact congrArg ENNReal.ofReal
      (ω.floerEnergyDensity_congr_perturbation u rfl (hS z.1 hz.1 z.2).1.symm)

/-- **Closed two-forms over the continuation cylinders of a compact family.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`. Let `H_p(s, t)` and `J_p(s, t)` be Floer data on
the cylinder for the parameters `p` in a compact set `C`, such that the Hamiltonian vector fields
`X_{H_p(s, t)}` and the almost complex structures `J_p(s, t)` are continuous in the charts of `M`,
jointly in `p`, `(s, t)` and the point, and with `J_p` tamed by `ω`. Suppose that all of them are
`H₀(t)`, `J₀(t)` for `s ≤ s₀` and `H₁(t)`, `J₁(t)` for `s ≥ s₁`, where `H₀` and `H₁` are `C³` and
of period one with isolated one-periodic orbits, and `J₀` and `J₁` are `C²` in charts and of period
one. For every closed `C¹` two-form `φ` on `M` and every `E₀` there is a constant `B`
such that `‖∫_{[x, y] × [0, 1]} u^* φ‖ ≤ B` for every `p ∈ C`, every solution `u` of the Floer
equation of `H_p` and `J_p` on a band `(a, b) × ℝ`, periodic in `t` and of energy at most `E₀`, and
all heights `x ≤ y` in `(a, b)`. The constant does not depend on `p`, on the band or on the length
`y - x`. -/
theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer_of_ends_of_isCompact
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (hC : IsCompact C)
    (hX : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry H))
      ((C ×ˢ univ) ×ˢ (extChartAt I α).target))
    (hJ : ∀ α, ContinuousOn (Floer.almostComplexInChartAt I α (uncurry J))
      ((C ×ˢ univ) ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z x, (hω.symplecticFormAt x).Tames (J p z x)) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (h₀ : ∀ p ∈ C, ∀ s t, s ≤ s₀ → H p (s, t) = H₀ t ∧ J p (s, t) = J₀ t)
    (h₁ : ∀ p ∈ C, ∀ s t, s₁ ≤ s → H p (s, t) = H₁ t ∧ J p (s, t) = J₁ t)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H₀)) (hH₀p : Periodic H₀ 1)
    (hJ₀ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J₀ z.2)
      (univ ×ˢ (extChartAt I α).target)) (hJ₀p : Periodic J₀ 1)
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry H₁)) (hH₁p : Periodic H₁ 1)
    (hJ₁ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J₁ z.2)
      (univ ×ˢ (extChartAt I α).target)) (hJ₁p : Periodic J₁ 1)
    (hiso₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
        x' 0 = y → x' = x)
    (hiso₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
        x' 0 = y → x' = x) (E₀ : ℝ) :
    ∃ B, ∀ p ∈ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J p z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (H p) u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (H p) u z) ≤ ENNReal.ofReal E₀ →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ B := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨0, fun p hp ↦ absurd hp (notMem_empty p)⟩
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  obtain ⟨B₀, hB₀⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_eqOn hφ hdφ hH₀ hH₀p hJ₀ hJ₀p
    (fun t x ↦ (h₀ q hq s₀ t le_rfl).2 ▸ hJt q hq (s₀, t) x) hiso₀ E₀
  obtain ⟨B₁, hB₁⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_eqOn hφ hdφ hH₁ hH₁p hJ₁ hJ₁p
    (fun t x ↦ (h₁ q hq s₁ t le_rfl).2 ▸ hJt q hq (s₁, t) x) hiso₁ E₀
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_mem_Icc hφ₀ hC hX hJ hJt
    (s₀ - 1) (s₁ + 1) E₀
  refine ⟨max B₀ 0 + max B 0 + max B₁ 0, fun p' hp' u a b hu hper hfl hE x hx y hy hxy ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ) := hu.of_le (by norm_num)
  -- The parts over smaller bands inherit the hypotheses.
  have hsub {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : Ioo a' b' ×ˢ (univ : Set ℝ) ⊆
      Ioo a b ×ˢ univ := prod_mono (Ioo_subset_Ioo ha hb) subset_rfl
  have hEsub {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :=
    (lintegral_mono_set (μ := volume) (f := fun z ↦ ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (H p') u z)) (prod_mono (Ioo_subset_Ioo ha hb)
        (subset_refl (Icc (0 : ℝ) 1)))).trans hE
  -- A part of length zero contributes nothing.
  have hzero (s B : ℝ) : ‖rectangleIntegral φ u (s, 0) (s, 1)‖ ≤ max B 0 := by
    rw [rectangleIntegral_of_fst_eq φ u (a := (s, 0)) (b := (s, 1)) rfl, norm_zero]
    exact le_max_right _ _
  -- Cut the part at the heights `s₀ - 1` and `s₁ + 1`, if they lie in it.
  obtain ⟨p, hp, r, hr, hpr, hxp, hmid, hry⟩ :=
    exists_cut_Icc_of_le hxy (show s₀ - 1 ≤ s₁ + 1 by linarith)
  have hI : Icc x y ⊆ Ioo a b := Icc_subset_Ioo hx.1 hy.2
  refine (norm_rectangleIntegral_le_add_add hφ₀ (isOpen_Ioo.prod isOpen_univ) hu₁ (a := (x, 0))
    (b := (y, 1)) (prod_mono (uIcc_of_le hxy ▸ hI) (subset_univ _)) (c₁ := p) (c₂ := r)
    (Icc_subset_uIcc hp) (Icc_subset_uIcc hr)).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rcases hxp with rfl | hps
    · exact hzero x B₀
    exact (hB₀ (a := a) (b := min b s₀)
      (fun s hs t ↦ h₀ p' hp' s t (hs.2.trans_le (min_le_right _ _)).le)
      (hu.mono (hsub le_rfl (min_le_left _ _)))
      (fun s hs ↦ hper s (Ioo_subset_Ioo le_rfl (min_le_left _ _) hs))
      (fun z hz ↦ hfl z (hsub le_rfl (min_le_left _ _) hz)) (hEsub le_rfl (min_le_left _ _)) x
      ⟨hx.1, lt_min hx.2 (by linarith [hp.1])⟩ p ⟨(hI hp).1, lt_min (hI hp).2 (by linarith)⟩
      hp.1).trans (le_max_left _ _)
  · rcases hmid with rfl | hmid
    · exact hzero p B
    exact (hB p' hp' hu₁ hper hfl hE p (hI hp) r (hI hr) hpr hmid.1 hmid.2).trans (le_max_left _ _)
  · rcases hry with rfl | hrs
    · exact hzero r B₁
    exact (hB₁ (a := max a s₁) (b := b)
      (fun s hs t ↦ h₁ p' hp' s t ((le_max_right _ _).trans_lt hs.1).le)
      (hu.mono (hsub (le_max_left _ _) le_rfl))
      (fun s hs ↦ hper s (Ioo_subset_Ioo (le_max_left _ _) le_rfl hs))
      (fun z hz ↦ hfl z (hsub (le_max_left _ _) le_rfl hz)) (hEsub (le_max_left _ _) le_rfl) r
      ⟨max_lt (hI hr).1 (by linarith), (hI hr).2⟩ y ⟨max_lt hy.1 (by linarith [hr.2]), hy.2⟩
      hr.2).trans (le_max_left _ _)

/-- **Closed two-forms over continuation cylinders of bounded energy.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`. Let `H(s, t)` be `C³` Hamiltonians and `J(s, t)` almost complex
structures tamed by `ω` and `C²` in charts, both of period one in `t` and independent of `s` for
`s ≤ s₀` and for `s ≥ s₁`, such that the one-periodic orbits of `H(s₀, ·)` and of `H(s₁, ·)` are
isolated. For every closed `C¹` two-form `φ` on `M` and every `E₀` there is a constant `C` such that
`‖∫_{[x, y] × [0, 1]} u^* φ‖ ≤ C` for every solution `u` of the Floer equation of `H` and `J` on a
band `(a, b) × ℝ`, periodic in `t` and of energy at most `E₀`, and all heights `x ≤ y` in `(a, b)`.
The constant does not depend on the band or on the length `y - x`. -/
theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer_of_ends
    {H : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
    (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (hH₀ : ∀ s t, s ≤ s₀ → H (s, t) = H (s₀, t)) (hJ₀ : ∀ s t, s ≤ s₀ → J (s, t) = J (s₀, t))
    (hH₁ : ∀ s t, s₁ ≤ s → H (s, t) = H (s₁, t)) (hJ₁ : ∀ s t, s₁ ≤ s → J (s, t) = J (s₁, t))
    (hiso₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H (s₀, t))) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H (s₀, t))) 1,
        x' 0 = y → x' = x)
    (hiso₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H (s₁, t))) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H (s₁, t))) 1,
        x' 0 = y → x' = x) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) H u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) ≤ ENNReal.ofReal E₀ →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hHr (r : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 3 (uncurry fun t ↦ H (r, t)) :=
    hH.comp ((contDiff_const.prodMk contDiff_id).contMDiff.prodMap contMDiff_id)
  have hJr (r : ℝ) (α : M) : ContDiffOn ℝ 2
      (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (r, z.2))
      (univ ×ˢ (extChartAt I α).target) :=
    Floer.contDiffOn_almostComplexInChartAt_comp (f := fun z : ℝ × ℝ ↦ (r, z.2)) (hJ α)
      (contDiff_const.prodMk contDiff_snd) fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  -- One choice of data is a family over a point.
  obtain ⟨C, hC⟩ :=
    hω.exists_forall_norm_rectangleIntegral_le_of_floer_of_ends_of_isCompact (P := Unit)
      (H := fun _ ↦ H) (J := fun _ ↦ J) (H₀ := fun t ↦ H (s₀, t)) (H₁ := fun t ↦ H (s₁, t))
      (J₀ := fun t ↦ J (s₀, t)) (J₁ := fun t ↦ J (s₁, t)) hφ hdφ isCompact_univ
      (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const
        (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0) (U := univ)
          (fun z _ x ↦ (hH (z, x)).of_le (by norm_num)) α).continuousOn
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun α ↦ Floer.continuousOn_almostComplexInChartAt_uncurry_const (hJ α).continuousOn
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun _ _ ↦ hJt) hs (fun _ _ s t h ↦ ⟨hH₀ s t h, hJ₀ s t h⟩)
      (fun _ _ s t h ↦ ⟨hH₁ s t h, hJ₁ s t h⟩) (hHr s₀) (hHper s₀) (hJr s₀) (hJper s₀)
      (hHr s₁) (hHper s₁) (hJr s₁) (hJper s₁) hiso₀ hiso₁ E₀
  exact ⟨C, hC () (mem_univ _)⟩

end TauCeti.SmoothTwoForm
