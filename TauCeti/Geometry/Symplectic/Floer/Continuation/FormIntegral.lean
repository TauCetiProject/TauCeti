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

/-!
# Closed two-forms over continuation cylinders of bounded energy

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `H(s, t)` and `J(s, t)` be
Floer data on the cylinder, of period one in `t`, which do not depend on `s` for `s ≤ s₀` and for
`s ≥ s₁`, such as the data of a continuation map, and such that the one-periodic orbits of
`H(s₀, ·)` and of `H(s₁, ·)` are isolated. This file shows that the energy of a solution `u`
of the Floer equation `∂ₛu + J(s, t)(u) (∂ₜu - X_{H(s, t)}(u)) = 0` on a band `(a, b) × ℝ` controls
the integral of every closed two-form `φ` along `u`: for every `E₀` there is a constant `C` with
`‖∫_{[x, y] × [0, 1]} u^* φ‖ ≤ C` for all solutions of energy at most `E₀`, on all bands, and all
heights `x ≤ y` in the band.

For data independent of `s` this is
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`. Here it
applies to the parts of the band below `s₀` and above `s₁`, whose lengths are not bounded. The part
between the heights `s₀ - 1` and `s₁ + 1` lies in a fixed compact part of the cylinder, over which
the integral is bounded in terms of the energy
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`).

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer_of_ends`:
  the integral of a closed two-form over a continuation cylinder is bounded in terms of the energy.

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

/-- **Cutting an interval at a window.** An interval `[x, y]` is cut by two points `p ≤ r` into a
part below `m`, a part in `[m, m']` and a part above `m'`, each of which may be a point. -/
private theorem exists_cut_of_le {x y m m' : ℝ} (hxy : x ≤ y) (hm : m ≤ m') :
    ∃ p ∈ Icc x y, ∃ r ∈ Icc x y, p ≤ r ∧ (x = p ∨ p ≤ m) ∧ (p = r ∨ m ≤ p ∧ r ≤ m') ∧
      (r = y ∨ m' ≤ r) := by
  rcases le_total m x with hx | hx
  · rcases le_total y m' with hy | hy
    · exact ⟨x, ⟨le_rfl, hxy⟩, y, ⟨hxy, le_rfl⟩, hxy, .inl rfl, .inr ⟨hx, hy⟩, .inl rfl⟩
    rcases le_total x m' with hx' | hx'
    · exact ⟨x, ⟨le_rfl, hxy⟩, m', ⟨hx', hy⟩, hx', .inl rfl, .inr ⟨hx, le_rfl⟩, .inr le_rfl⟩
    · exact ⟨x, ⟨le_rfl, hxy⟩, x, ⟨le_rfl, hxy⟩, le_rfl, .inl rfl, .inl rfl, .inr hx'⟩
  · rcases le_total y m with hy | hy
    · exact ⟨y, ⟨hxy, le_rfl⟩, y, ⟨hxy, le_rfl⟩, le_rfl, .inr hy, .inl rfl, .inl rfl⟩
    rcases le_total y m' with hy' | hy'
    · exact ⟨m, ⟨hx, hy⟩, y, ⟨hxy, le_rfl⟩, hy, .inr le_rfl, .inr ⟨le_rfl, hy'⟩, .inl rfl⟩
    · exact ⟨m, ⟨hx, hy⟩, m', ⟨hx.trans hm, hy'⟩, hm, .inr le_rfl, .inr ⟨le_rfl, le_rfl⟩,
        .inr le_rfl⟩

variable {E HM M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ω : SmoothTwoForm I M} {φ : RoughForm I M G 2}
  {H : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The bound over a part in a fixed window.** The integrals of a continuous two-form over the
parts `[x, y] × [0, 1]`, with `m ≤ x ≤ y ≤ m'`, of the solutions of the Floer equation of `H` and
`J` on a band, of energy at most `E₀`, are bounded. -/
private theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_mem_Icc
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 0 φ)
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hJ : ∀ α, ContinuousOn (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) (m m' E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) H u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) ≤ ENNReal.ofReal E₀ →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → m ≤ x → y ≤ m' →
        ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  set D : Set (ℝ × ℝ) := Icc m m' ×ˢ Icc 0 1
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) (α : M) :=
    continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := Unit)
      (T := (univ ×ˢ D) ×ˢ (extChartAt I α).target)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0) (U := univ)
        (fun z _ x ↦ (hK (z, x)).of_le (by norm_num)) α).continuousOn
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ
    (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc : IsCompact D))
    (hX (K := fun _ _ ↦ 0) contMDiff_const) (hX hH) (J := fun (_ : Unit) ↦ J)
    (fun α ↦ Floer.continuousOn_almostComplexInChartAt_uncurry_const (hJ α)
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩) (fun p _ x ↦ hJt p.2 x) E₀
  refine ⟨C, fun u a b hu hper hfl hE x hx y hy hxy hmx hym ↦ ?_⟩
  have hsub : Icc x y ×ˢ Icc (0 : ℝ) 1 ⊆ Ioo a b ×ˢ Icc 0 1 :=
    prod_mono (Icc_subset_Ioo hx.1 hy.2) subset_rfl
  have hband (z : ℝ × ℝ) (hz : z ∈ Icc x y ×ˢ Icc (0 : ℝ) 1) : z ∈ Ioo a b ×ˢ univ :=
    ⟨(hsub hz).1, mem_univ _⟩
  -- The part is the integral of the integrand over `[x, y] × [0, 1]`.
  obtain ⟨u', hu', -, heq⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioo_prod (n := 1)
    hx.1 hy.2 hu hper
  rw [← hφ.setIntegral_eq_rectangleIntegral_of_eqOn hu' (Prod.mk_le_mk.2 ⟨hxy, zero_le_one⟩)
    fun z hz ↦ (heq z ⟨hz.1.1, hz.2.1⟩).symm, ← Icc_prod_Icc]
  exact hC (p := ()) (measurableSet_Icc.prod measurableSet_Icc)
    (fun z hz ↦ ⟨mem_univ _, Icc_subset_Icc hmx hym hz.1, hz.2⟩)
    (fun z hz ↦ (hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (hband z hz))).mdifferentiableAt one_ne_zero)
    (fun z hz ↦ hfl z (hband z hz)) ((lintegral_mono_set hsub).trans hE)

/-- **The bound over an end of a continuation cylinder.** Suppose that `H` and `J` agree on the
heights in `S` with their restrictions to the line `s = r`, and that the one-periodic orbits of
`H(r, ·)` are isolated. Then the integrals of the closed two-form `φ` over the parts of heights in a
band contained in `S`, of the solutions of the Floer equation of `H` and `J` on that band, of energy
at most `E₀`, are bounded, whatever the length of the parts. -/
private theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_Ioo_subset
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
    (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {S : Set ℝ} {r : ℝ}
    (hHS : ∀ s ∈ S, ∀ t, H (s, t) = H (r, t)) (hJS : ∀ s ∈ S, ∀ t, J (s, t) = J (r, t))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H (r, t))) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H (r, t))) 1,
        x' 0 = y → x' = x) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃a b : ℝ⦄, Ioo a b ⊆ S →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioo a b ×ˢ univ) →
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1) →
      (∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) H u z).toLinearMap) →
      ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z) ≤ ENNReal.ofReal E₀ →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → ‖rectangleIntegral φ u (x, 0) (y, 1)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_floer hφ hdφ
    (H := fun t ↦ H (r, t)) (J := fun t ↦ J (r, t))
    (hH.comp ((contDiff_const.prodMk contDiff_id).contMDiff.prodMap contMDiff_id)) (hHper r)
    (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_comp (f := fun z : ℝ × ℝ ↦ (r, z.2)) (hJ α)
      (contDiff_const.prodMk contDiff_snd) fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (hJper r) (fun t x ↦ hJt _ x) hiso E₀
  refine ⟨C, fun u a b hS hu hper hfl hE ↦ hC hu hper (fun z hz ↦ ?_) (le_of_eq_of_le ?_ hE)⟩
  · have h := hfl z hz
    rwa [ω.perturbedMFDeriv_congr_perturbation (Kt' := fun w ↦ H (r, w.2)) u rfl
      (hHS z.1 (hS hz.1) z.2), hJS z.1 (hS hz.1) z.2] at h
  · refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Icc) fun z hz ↦ ?_
    exact congrArg ENNReal.ofReal
      (ω.floerEnergyDensity_congr_perturbation u rfl (hHS z.1 (hS hz.1) z.2).symm)

/-- **Closed two-forms over continuation cylinders of bounded energy.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`. Let `H(s, t)` be `C³` Hamiltonians and `J(s, t)` almost complex
structures tamed by `ω` and `C²` in charts, both of period one in `t` and independent of `s` for
`s ≤ s₀` and for `s ≥ s₁`, such that the one-periodic orbits of `H(s₀, ·)` and of `H(s₁, ·)` are
isolated. For every closed `C¹` two-form `φ` on `M` and every `E₀` there is a constant `C` such that
`‖∫_{[x, y] × [0, 1]} u^* φ‖ ≤ C` for every solution `u` of the Floer equation of `H` and `J` on a
band `(a, b) × ℝ`, periodic in `t` and of energy at most `E₀`, and all heights `x ≤ y` in `(a, b)`.
The constant does not depend on the band or on the length `y - x`. -/
theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer_of_ends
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
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_Ioo_subset hφ hdφ hH hHper hJ
    hJper hJt (S := Iic s₀) (fun s hs t ↦ hH₀ s t hs) (fun s hs t ↦ hJ₀ s t hs) hiso₀ E₀
  obtain ⟨C₁, hC₁⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_Ioo_subset hφ hdφ hH hHper hJ
    hJper hJt (S := Ici s₁) (fun s hs t ↦ hH₁ s t hs) (fun s hs t ↦ hJ₁ s t hs) hiso₁ E₀
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_mem_Icc hφ₀
    (hH.of_le (by norm_num)) (fun α ↦ (hJ α).continuousOn) hJt (s₀ - 1) (s₁ + 1) E₀
  refine ⟨max C₀ 0 + max C 0 + max C₁ 0, fun u a b hu hper hfl hE x hx y hy hxy ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ) := hu.of_le (by norm_num)
  -- The parts over smaller bands inherit the hypotheses.
  have hsub {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : Ioo a' b' ×ˢ (univ : Set ℝ) ⊆
      Ioo a b ×ˢ univ := prod_mono (Ioo_subset_Ioo ha hb) subset_rfl
  have hEsub {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :=
    (lintegral_mono_set (μ := volume) (f := fun z ↦ ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) H u z)) (prod_mono (Ioo_subset_Ioo ha hb)
        (subset_refl (Icc (0 : ℝ) 1)))).trans hE
  -- A part of length zero contributes nothing.
  have hzero (s C : ℝ) : ‖rectangleIntegral φ u (s, 0) (s, 1)‖ ≤ max C 0 := by
    rw [rectangleIntegral_of_fst_eq φ u (a := (s, 0)) (b := (s, 1)) rfl, norm_zero]
    exact le_max_right _ _
  -- Cut the part at the heights `s₀ - 1` and `s₁ + 1`, if they lie in it.
  obtain ⟨p, hp, r, hr, hpr, hxp, hmid, hry⟩ :=
    exists_cut_of_le hxy (show s₀ - 1 ≤ s₁ + 1 by linarith)
  have hI : Icc x y ⊆ Ioo a b := Icc_subset_Ioo hx.1 hy.2
  refine (norm_rectangleIntegral_le_add_add hφ₀ (isOpen_Ioo.prod isOpen_univ) hu₁ (a := (x, 0))
    (b := (y, 1)) (prod_mono (uIcc_of_le hxy ▸ hI) (subset_univ _)) (c₁ := p) (c₂ := r)
    (Icc_subset_uIcc hp) (Icc_subset_uIcc hr)).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rcases hxp with rfl | hps
    · exact hzero x C₀
    exact (hC₀ (a := a) (b := min b s₀) (fun s hs ↦ (hs.2.trans_le (min_le_right _ _)).le)
      (hu.mono (hsub le_rfl (min_le_left _ _)))
      (fun s hs ↦ hper s (Ioo_subset_Ioo le_rfl (min_le_left _ _) hs))
      (fun z hz ↦ hfl z (hsub le_rfl (min_le_left _ _) hz)) (hEsub le_rfl (min_le_left _ _)) x
      ⟨hx.1, lt_min hx.2 (by linarith [hp.1])⟩ p ⟨(hI hp).1, lt_min (hI hp).2 (by linarith)⟩
      hp.1).trans (le_max_left _ _)
  · rcases hmid with rfl | hmid
    · exact hzero p C
    exact (hC hu₁ hper hfl hE p (hI hp) r (hI hr) hpr hmid.1 hmid.2).trans (le_max_left _ _)
  · rcases hry with rfl | hrs
    · exact hzero r C₁
    exact (hC₁ (a := max a s₁) (b := b) (fun s hs ↦ ((le_max_right _ _).trans_lt hs.1).le)
      (hu.mono (hsub (le_max_left _ _) le_rfl))
      (fun s hs ↦ hper s (Ioo_subset_Ioo (le_max_left _ _) le_rfl hs))
      (fun z hz ↦ hfl z (hsub (le_max_left _ _) le_rfl hz)) (hEsub (le_max_left _ _) le_rfl) r
      ⟨max_lt (hI hr).1 (by linarith), (hI hr).2⟩ y ⟨max_lt hy.1 (by linarith [hr.2]), hy.2⟩
      hr.2).trans (le_max_left _ _)

end TauCeti.SmoothTwoForm
