/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.DataEstimate
import TauCeti.Analysis.Holder.C2HolderBoundary.Ball
import TauCeti.Analysis.Holder.C2HolderBoundary.Chart
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables.Homothety
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.Topology.MetricSpace.Holder

/-!
# The global `C^{1,β}` estimate for the Dirichlet problem under dilations of the domain

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,α}` boundary, write `d = n + 1`, and let
`V = R Ω + p` be a dilate and translate of `Ω`, with `R > 0` and `p ∈ ℝ^d`. This file proves the
global `C^{1,β}` estimate for the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f - div G` in `V`, `u = g` on `∂V`,

with `0 ≤ c`, in its scaled form: with

`Q = (R^{2-d/q} ‖f‖_{L^q(V)} + R^{1+α} K_G) / λ + R^{1+α} K_g + R M_g + Γ ‖g‖_{L^∞(V)}`

every weak solution satisfies

`‖u - g‖_{L^∞(V)} + R ‖∇u‖_{∞; V} + R^{1+β} [∇u]_{β; V} ≤ C Q`,

where the constant `C` is the same for all `R > 0` and all `p`
(`TauCeti.PDE.exists_holderOnWith_gradient_closure_and_mul_norm_le_of_eq_image_smul_add_const`).
Here `K_G` and `K_g` are `α`-Hölder constants of `G` and `∇g`, and `M_g` bounds `|∇g|`. Besides `Ω`,
the constant depends only on `α`, `β`, `q` and on bounds for the dimensionless quantities `Λ / λ`,
`R^α K_a / λ` and `R² c / λ ≤ Γ`. Every term of the estimate scales like `u` under
`u ↦ u(R · + p)`, so the dependence on the size of the domain is explicit.

For balls this gives one constant for all centres and radii, depending on `Ω` only through the
dimension (`TauCeti.PDE.exists_holderOnWith_gradient_closedBall_and_mul_norm_le`). It is the
counterpart up to the boundary of the scaled interior estimate of
`TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled`.

Both theorems bound every weak solution. That there is exactly one, on each domain, is
`TauCeti.PDE.existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure`. They
assume that `a` is uniformly elliptic on the closure of the domain. By
`TauCeti.PDE.IsUniformlyEllipticAE.uniformlyEllipticOn_of_continuousOn` this holds, with the same
constants, for a Hölder coefficient that is inverse-coercive almost everywhere in the domain.

## The argument

The function `v z = u (R z + p)` solves on `Ω` the Dirichlet problem with the coefficients
`a (R z + p)`, `R² c (R z + p)`, the data `R² f (R z + p)`, `R G (R z + p)` and the boundary values
`g (R z + p)` (`TauCeti.PDE.energyFormH1_w1pCompL_smul_add_const_eq`). The estimate on `Ω`
(`TauCeti.PDE.existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure`) applies
to `v`, and undoing the homothety gives the powers of `R`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer 2001, Theorems 8.33 and 8.34.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- The homothety `z ↦ R z + p` is Lipschitz with constant `|R|`. -/
private theorem lipschitzWith_smul_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (p : E) : LipschitzWith ‖R‖₊ (fun z : E => R • z + p) := by
  simpa using (lipschitzWith_smul R).add (LipschitzWith.const p)

/-- A function that agrees almost everywhere with a composite `G ∘ Φ`, `Φ` a change of variables
from `U` into `V`, has essential supremum at most that of `G`. -/
private theorem eLpNorm_top_le_of_ae_eq_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U V : Opens E} {Φ : E → E} {k : ℕ} {L c : ℝ} (h : Wkp.IsChangeOfVariables k U V Φ L c)
    {F G : E → ℝ} (hFG : F =ᵐ[volume.restrict U] fun x => G (Φ x)) :
    eLpNorm F ⊤ (volume.restrict (U : Set E)) ≤ eLpNorm G ⊤ (volume.restrict (V : Set E)) := by
  rw [eLpNorm_congr_ae hFG]
  refine (eLpNorm_comp_restrict_le U.isOpen h.differentiableOn h.injOn subset_rfl
    U.isOpen.measurableSet h.pos h.le_abs_det G).trans ?_
  simpa using eLpNorm_mono_measure G (Measure.restrict_mono h.mapsTo.image_subset le_rfl)

/-- The factor of `‖f‖_{L^q}` under a homothety of ratio `R`. -/
private theorem sq_mul_inv_pow_rpow {R : ℝ} (hR : 0 < R) (d : ℕ) (q : ℝ≥0∞) :
    R ^ 2 * (R ^ d)⁻¹ ^ (1 / q).toReal = R ^ (2 - (d : ℝ) / q.toReal) := by
  rw [one_div, ENNReal.toReal_inv, Real.inv_rpow (by positivity), ← Real.rpow_natCast R d,
    ← Real.rpow_mul hR.le, Real.rpow_sub hR, Real.rpow_two, div_eq_mul_inv, div_eq_mul_inv]

/-- **Undoing the homothety in the gradient estimate.** Let `T z = R z + p`, `R > 0`, map `Ω` onto
`V`. If `∇(u ∘ T)` agrees almost everywhere on `Ω` with a function that is `β`-Hölder with constant
`X` and bounded by `X` on `closure Ω`, then `∇u` agrees almost everywhere on `V` with a function `h`
that is `β`-Hölder with constant `X R^{-(1+β)}` and satisfies `R |h| ≤ X` on `closure V`. -/
private theorem exists_holderOnWith_gradient_of_w1pCompL {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω V : Opens F} {R : ℝ} (hR : 0 < R) {p : F} (hV : (fun z => R • z + p) '' Ω = V) {L c₀ : ℝ}
    (hT : Wkp.IsChangeOfVariables 1 Ω V (fun z => R • z + p) L c₀) {u : W1p volume V 2}
    {h' : F → F} {β : ℝ≥0} {X : ℝ}
    (hgrad : ⇑(W1p.gradient (hT.w1pCompL ENNReal.ofNat_ne_top u)) =ᵐ[volume.restrict Ω] h')
    (hH : HolderOnWith X.toNNReal β h' (closure (Ω : Set F)))
    (hsup : ∀ y ∈ closure (Ω : Set F), ‖h' y‖ ≤ X) :
    ∃ h : F → F, ⇑(W1p.gradient u) =ᵐ[volume.restrict V] h ∧
      HolderOnWith (X * R ^ (-(1 + (β : ℝ)))).toNNReal β h (closure (V : Set F)) ∧
      ∀ y ∈ closure (V : Set F), R * ‖h y‖ ≤ X := by
  obtain ⟨hS, -, hTS⟩ := Wkp.IsChangeOfVariables.smul_add_const_inv (k := 1) hR hV
  have hmaps : MapsTo (fun y => R⁻¹ • y + -(R⁻¹ • p)) (closure (V : Set F)) (closure (Ω : Set F)) :=
    hS.mapsTo.closure (by fun_prop)
  refine ⟨fun y => R⁻¹ • h' (R⁻¹ • y + -(R⁻¹ • p)), ?_, ?_, fun y hy => ?_⟩
  · filter_upwards [hS.ae_comp hgrad,
      hS.ae_comp (hT.gradient_w1pCompL_smul_add_const_ae ENNReal.ofNat_ne_top u),
      ae_restrict_mem V.isOpen.measurableSet] with y h1 h2 hy
    have hy' : R • (R⁻¹ • y + -(R⁻¹ • p)) + p = y := hTS hy
    rw [← h1, h2, hy', inv_smul_smul₀ hR.ne']
  · refine ((hH.comp_lipschitzOnWith
      (lipschitzWith_smul_add_const R⁻¹ _).lipschitzOnWith hmaps).smul R⁻¹).mono_const ?_
    rw [Real.toNNReal_mul' (Real.rpow_nonneg hR.le _), mul_assoc]
    gcongr
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.rpow_nonneg hR.le _)]
    push_cast
    rw [Real.norm_of_nonneg (inv_nonneg.2 hR.le), Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
      neg_add_rev, Real.rpow_add hR, Real.rpow_neg_one]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), mul_inv_cancel_left₀ hR.ne']
    exact hsup _ (hmaps hy)

/-- **Undoing the homothety in the sup estimate.** Let `T z = R z + p`, `R > 0`, map `Ω` onto
`V`. If `u ∘ T` is essentially bounded and `|u ∘ T - g ∘ T| ≤ X` almost everywhere on `Ω`, then `u`
is essentially bounded and `|u - g| ≤ X` almost everywhere on `V`. -/
private theorem memLp_top_and_abs_sub_le_of_w1pCompL {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω V : Opens F} {R : ℝ} (hR : 0 < R) {p : F} (hV : (fun z => R • z + p) '' Ω = V) {L c₀ : ℝ}
    (hT : Wkp.IsChangeOfVariables 1 Ω V (fun z => R • z + p) L c₀) {u g : W1p volume V 2} {X : ℝ}
    (hinf : MemLp (W1p.value (hT.w1pCompL ENNReal.ofNat_ne_top u)) ⊤ (volume.restrict (Ω : Set F)))
    (hdiff : ∀ᵐ x ∂volume.restrict (Ω : Set F), |W1p.value (hT.w1pCompL ENNReal.ofNat_ne_top u) x -
      W1p.value (hT.w1pCompL ENNReal.ofNat_ne_top g) x| ≤ X) :
    MemLp (W1p.value u) ⊤ (volume.restrict (V : Set F)) ∧
      ∀ᵐ x ∂volume.restrict (V : Set F), |W1p.value u x - W1p.value g x| ≤ X := by
  obtain ⟨hS, -, hTS⟩ := Wkp.IsChangeOfVariables.smul_add_const_inv (k := 1) hR hV
  have hvu := hS.ae_comp (hT.value_w1pCompL_ae ENNReal.ofNat_ne_top u)
  have hmem := ae_restrict_mem (μ := volume) V.isOpen.measurableSet
  constructor
  · refine (hS.memLp_comp V.isOpen.measurableSet subset_rfl hS.mapsTo hinf).ae_eq ?_
    filter_upwards [hvu, hmem] with y h1 hy
    rw [h1]
    exact congrArg _ (hTS hy)
  · filter_upwards [hS.ae_comp hdiff, hvu,
      hS.ae_comp (hT.value_w1pCompL_ae ENNReal.ofNat_ne_top g), hmem] with y h1 h2 h3 hy
    have hy' : R • (R⁻¹ • y + -(R⁻¹ • p)) + p = y := hTS hy
    rwa [h2, h3, hy'] at h1

/-- **The size of the rescaled data.** Let `T z = R z + p`, `R > 0`, map `Ω` onto `V`. The data
`R² (f ∘ T)`, `R (G ∘ T)`, `g ∘ T` of the rescaled problem on `Ω`, with the Hölder constants
`R^{1+α} K_G` and `R^{1+α} K_g` and the bound `R M_g`, have the size of the data of the problem on
`V`, weighted by powers of `R`. -/
private theorem data_le {Ω V : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {R : ℝ} (hR : 0 < R)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hV : (fun z => R • z + p) '' Ω = V)
    (hT : Wkp.IsChangeOfVariables 1 Ω V (fun z => R • z + p) R
      (R ^ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {q : ℝ≥0∞} (hf : MemLp f q (volume.restrict V))
    (g : W1p volume V 2) {α KG Kg Mg Γ : ℝ≥0} {lam : ℝ} (hlam : 0 < lam) :
    (((KG * ‖R‖₊ ^ (α : ℝ) * ‖R‖₊ : ℝ≥0) : ℝ) + (eLpNorm (fun z => R ^ 2 * f (R • z + p)) q
        (volume.restrict (Ω : Set _))).toReal) / lam + ((Kg * ‖R‖₊ ^ (α : ℝ) * ‖R‖₊ : ℝ≥0) : ℝ) +
        ((‖R‖₊ * Mg : ℝ≥0) : ℝ) +
        Γ * (eLpNorm (W1p.value (hT.w1pCompL ENNReal.ofNat_ne_top g)) ⊤
          (volume.restrict (Ω : Set _))).toReal ≤
      (R ^ (2 - ((n : ℝ) + 1) / q.toReal) * (eLpNorm f q (volume.restrict (V : Set _))).toReal +
        R ^ (1 + (α : ℝ)) * KG) / lam + R ^ (1 + (α : ℝ)) * Kg + R * Mg +
        Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (V : Set _))).toReal := by
  obtain ⟨hS, -, hTS⟩ := Wkp.IsChangeOfVariables.smul_add_const_inv (k := 1) hR hV
  have hval := hT.value_w1pCompL_ae ENNReal.ofNat_ne_top g
  -- The essential supremum of `g` does not change.
  have hg : eLpNorm (W1p.value (hT.w1pCompL ENNReal.ofNat_ne_top g)) ⊤
      (volume.restrict (Ω : Set _)) = eLpNorm (W1p.value g) ⊤ (volume.restrict (V : Set _)) := by
    refine le_antisymm (eLpNorm_top_le_of_ae_eq_comp hT hval) (eLpNorm_top_le_of_ae_eq_comp hS ?_)
    filter_upwards [hS.ae_comp hval, ae_restrict_mem V.isOpen.measurableSet] with y h1 hy
    rw [h1]
    exact congrArg _ (hTS hy).symm
  have hfle : (eLpNorm (fun z => R ^ 2 * f (R • z + p)) q (volume.restrict (Ω : Set _))).toReal ≤
      R ^ (2 - ((n : ℝ) + 1) / q.toReal) *
        (eLpNorm f q (volume.restrict (V : Set _))).toReal := by
    have h := hT.lpNorm_le_of_ae_le_mul_comp Ω.isOpen.measurableSet subset_rfl hT.mapsTo
      (sq_nonneg R) ((hT.memLp_comp Ω.isOpen.measurableSet subset_rfl hT.mapsTo
        hf).const_mul (R ^ 2)).aestronglyMeasurable hf
      (ae_of_all _ fun z => (by rw [norm_mul, Real.norm_of_nonneg (sq_nonneg R)]))
    rw [← mul_assoc, sq_mul_inv_pow_rpow hR, finrank_euclideanSpace_fin, ← toReal_eLpNorm,
      ← toReal_eLpNorm] at h
    exact_mod_cast h
  have hpow : R ^ (1 + (α : ℝ)) = R ^ (α : ℝ) * R := by
    rw [add_comm, Real.rpow_add hR, Real.rpow_one]
  rw [hg, hpow]
  push_cast
  rw [Real.norm_of_nonneg hR.le]
  calc _ ≤ (KG * R ^ (α : ℝ) * R + R ^ (2 - ((n : ℝ) + 1) / q.toReal) *
          (eLpNorm f q (volume.restrict (V : Set _))).toReal) / lam + Kg * R ^ (α : ℝ) * R +
          R * Mg + Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (V : Set _))).toReal := by gcongr
    _ = _ := by ring

/-- **The global `C^{1,β}` estimate for the Dirichlet problem, in scaled form.** Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,α}` boundary, in the sense of
`TauCeti.PDE.existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure`, and write
`d = n + 1`. Let `0 < β < 1` with `β ≤ α`, let `q > 0` with `β ≤ 1 - d / q`, where `d / ∞ = 0`, and
fix `ratio`, `M` and `Γ ≥ 0`. Then there is a constant `C ≥ 0`, depending only on these data, with
the following property for all `R > 0` and `p ∈ ℝ^d`, on the domain `V = R Ω + p`.

Let `a` be uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ` and `α`-Hölder with constant `K_a`
on `closure V`, where `R^α K_a ≤ M λ`. Let `c` be measurable with `0 ≤ c` and `R² c ≤ Γ λ` on `V`,
let `G` be `α`-Hölder with constant `K_G` on `closure V`, and let `f ∈ L^q(V)`. Let `g ∈ H¹(V)` have
a gradient that agrees almost everywhere on `V` with a function `Dg` that is `α`-Hölder with
constant `K_g` and bounded by `M_g` on `closure V`. Let `u ∈ H¹(V)` with `u - g ∈ H¹₀(V)` be a
weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f - div G` in `V`, tested against `H¹₀(V)`. With

`Q = (R^{2-d/q} ‖f‖_{L^q(V)} + R^{1+α} K_G) / λ + R^{1+α} K_g + R M_g + Γ ‖g‖_{L^∞(V)}`

the solution is essentially bounded, `|u - g| ≤ C Q` almost everywhere in `V`, and `∇u` agrees
almost everywhere on `V` with a function `h` that is `β`-Hölder on `closure V` with constant
`C R^{-(1+β)} Q` and satisfies `R |h| ≤ C Q` there. -/
theorem exists_holderOnWith_gradient_closure_and_mul_norm_le_of_eq_image_smul_add_const
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β)
    (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ {p : EuclideanSpace ℝ (Fin (n + 1))}
      {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, (V : Set _) = (fun z => R • z + p) '' Ω →
      ∀ {u g : W1p volume V 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (V : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (V : Set _)) →
      (Ka : ℝ) * R ^ (α : ℝ) ≤ M * lam → AEStronglyMeasurable c (volume.restrict (V : Set _)) →
      (∀ x ∈ (V : Set _), 0 ≤ c x) → (∀ x ∈ (V : Set _), R ^ 2 * c x ≤ Γ * lam) →
      HolderOnWith KG α G (closure (V : Set _)) → MemLp f q (volume.restrict (V : Set _)) →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict V] Dg →
      HolderOnWith Kg α Dg (closure (V : Set _)) → (∀ y ∈ closure (V : Set _), ‖Dg y‖ ≤ Mg) →
      u - g ∈ w1p0Submodule volume V 2 →
      (∀ v : W1p0 volume V 2, energyFormH1 a 0 c u (v : W1p volume V 2) =
        (∫ x in V, ⟪G x, W1p.gradient (v : W1p volume V 2) x⟫_ℝ) +
          ∫ x in V, f x * W1p.value (v : W1p volume V 2) x) →
      MemLp (W1p.value u) ⊤ (volume.restrict (V : Set _)) ∧
      (∀ᵐ x ∂volume.restrict (V : Set _), |W1p.value u x - W1p.value g x| ≤
        C * ((R ^ (2 - ((n : ℝ) + 1) / q.toReal) *
            (eLpNorm f q (volume.restrict (V : Set _))).toReal +
          R ^ (1 + (α : ℝ)) * KG) / lam + R ^ (1 + (α : ℝ)) * Kg + R * Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (V : Set _))).toReal)) ∧
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict V] h ∧
        HolderOnWith (C * R ^ (-(1 + (β : ℝ))) *
          ((R ^ (2 - ((n : ℝ) + 1) / q.toReal) *
            (eLpNorm f q (volume.restrict (V : Set _))).toReal +
          R ^ (1 + (α : ℝ)) * KG) / lam + R ^ (1 + (α : ℝ)) * Kg + R * Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (V : Set _))).toReal)).toNNReal
          β h (closure (V : Set _)) ∧
        ∀ y ∈ closure (V : Set _), R * ‖h y‖ ≤
          C * ((R ^ (2 - ((n : ℝ) + 1) / q.toReal) *
            (eLpNorm f q (volume.restrict (V : Set _))).toReal +
          R ^ (1 + (α : ℝ)) * KG) / lam + R ^ (1 + (α : ℝ)) * Kg + R * Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (V : Set _))).toReal) := by
  obtain ⟨C, hC, H⟩ := existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure
    hβ hβ1 hβα hq hβq hΩ hchart ratio M Γ
  refine ⟨C, hC, fun {R} hR {p V} hV {u g a c f G Dg Ka KG Kg Mg lam Lam} hell hratio hKa hKaM hc
    hc0 hcΓ hG hf hgD hDg hMg hug hu => ?_⟩
  have hT : Wkp.IsChangeOfVariables 1 Ω V (fun z => R • z + p) R
      (R ^ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :=
    .smul_add_const hR p (hV ▸ mapsTo_image _ _)
  obtain ⟨hS, hST, -⟩ := Wkp.IsChangeOfVariables.smul_add_const_inv (k := 1) hR hV.symm
  have hcl : MapsTo (fun z => R • z + p) (closure (Ω : Set _)) (closure (V : Set _)) :=
    hT.mapsTo.closure (by fun_prop)
  have hLip := (lipschitzWith_smul_add_const R p).lipschitzOnWith (s := closure (Ω : Set _))
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  -- The rescaled problem on `Ω`, solved by `u ∘ T` with boundary values `g ∘ T`.
  obtain ⟨-, H⟩ := H (g := hT.w1pCompL hp g) (a := fun z => a (R • z + p))
    (c := fun z => R ^ 2 * c (R • z + p)) (f := fun z => R ^ 2 * f (R • z + p))
    (G := fun z => R • G (R • z + p)) (Dg := fun z => R • Dg (R • z + p))
    (Mg := ‖R‖₊ * Mg) (hell.comp hcl)
    hratio (hKa.comp_lipschitzOnWith hLip hcl) (by simpa [abs_of_pos hR] using hKaM)
    (((hc.mono_ac (Measure.absolutelyContinuous_of_le_smul
      (hT.map_restrict_le volume))).comp_aemeasurable hT.aemeasurable).const_mul _)
    (fun z hz => mul_nonneg (sq_nonneg R) (hc0 _ (hT.mapsTo hz)))
    (fun z hz => hcΓ _ (hT.mapsTo hz)) ((hG.comp_lipschitzOnWith hLip hcl).smul R)
    ((hT.memLp_comp Ω.isOpen.measurableSet subset_rfl hT.mapsTo hf).const_mul _)
    ((hT.gradient_w1pCompL_smul_add_const_ae hp g).trans
      ((hT.ae_comp hgD).mono fun z hz => congrArg (R • ·) hz))
    ((hDg.comp_lipschitzOnWith hLip hcl).smul R)
    (fun z hz => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hMg _ (hcl hz)) (norm_nonneg R))
  obtain ⟨hinf, hdiff, -, h', hgrad, hH, hsup⟩ := H (hT.w1pCompL hp u)
    (by
      rw [← map_sub]
      exact hT.w1pCompL_mem_w1p0Submodule_of_leftInvOn hp hS.differentiableOn.continuousOn
        hS.mapsTo hST hug)
    fun φ => by
      simpa only [Pi.zero_apply, smul_zero] using!
        energyFormH1_w1pCompL_smul_add_const_eq hR hV.symm hT hu φ
  have hQ := mul_le_mul_of_nonneg_left
    (data_le hR hV.symm hT hf g (α := α) (KG := KG) (Kg := Kg) (Mg := Mg) (Γ := Γ) hell.pos) hC
  -- Undo the homothety.
  obtain ⟨hinfV, hdiffV⟩ := memLp_top_and_abs_sub_le_of_w1pCompL hR hV.symm hT hinf
    (hdiff.mono fun x hx => hx.trans hQ)
  refine ⟨hinfV, hdiffV, ?_⟩
  rw [mul_right_comm C (R ^ (-(1 + (β : ℝ))))]
  exact exists_holderOnWith_gradient_of_w1pCompL hR hV.symm hT hgrad
    (hH.mono_const (Real.toNNReal_le_toNNReal hQ)) fun y hy => (hsup y hy).trans hQ

/-- **The global `C^{1,β}` estimate for the Dirichlet problem on balls, with a universal constant.**
Let `0 < β < 1` with `β ≤ α ≤ 1`, let `q > 0` with `β ≤ 1 - d / q`, where `d = n + 1` and
`d / ∞ = 0`, and fix `ratio`, `M` and `Γ ≥ 0`. There is a constant `C ≥ 0`, depending only on these
data and on `n`, such that the estimate of
`TauCeti.PDE.exists_holderOnWith_gradient_closure_and_mul_norm_le_of_eq_image_smul_add_const` holds
with this `C` on every ball `B(x₀, R) ⊆ ℝ^{n+1}`, `R > 0`: if `u` is a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f - div G` in `B(x₀, R)` with `u - g ∈ H¹₀(B(x₀, R))`, under the hypotheses on
`a`, `c`, `f`, `G` and `g` made there, and

`Q = (R^{2-d/q} ‖f‖_{L^q(B(x₀, R))} + R^{1+α} K_G) / λ + R^{1+α} K_g + R M_g`
`      + Γ ‖g‖_{L^∞(B(x₀, R))}`,

then `u` is essentially bounded, `|u - g| ≤ C Q` almost everywhere in the ball, and `∇u` agrees
almost everywhere with a function `h` that is `β`-Hölder on the closed ball with constant
`C R^{-(1+β)} Q` and satisfies `R |h| ≤ C Q` there. -/
theorem exists_holderOnWith_gradient_closedBall_and_mul_norm_le {α β : ℝ≥0} (hβ : 0 < β)
    (hβ1 : β < 1) (hβα : β ≤ α) (hα1 : α ≤ 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) (ratio M : ℝ) (Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}, 0 < R →
      ∀ {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}, (B : Set _) = ball x₀ R →
      ∀ {u g : W1p volume B 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closedBall x₀ R) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closedBall x₀ R) →
      (Ka : ℝ) * R ^ (α : ℝ) ≤ M * lam → AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
      (∀ x ∈ ball x₀ R, 0 ≤ c x) → (∀ x ∈ ball x₀ R, R ^ 2 * c x ≤ Γ * lam) →
      HolderOnWith KG α G (closedBall x₀ R) → MemLp f q (volume.restrict (ball x₀ R)) →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict B] Dg →
      HolderOnWith Kg α Dg (closedBall x₀ R) → (∀ y ∈ closedBall x₀ R, ‖Dg y‖ ≤ Mg) →
      u - g ∈ w1p0Submodule volume B 2 →
      (∀ v : W1p0 volume B 2, energyFormH1 a 0 c u (v : W1p volume B 2) =
        (∫ x in B, ⟪G x, W1p.gradient (v : W1p volume B 2) x⟫_ℝ) +
          ∫ x in B, f x * W1p.value (v : W1p volume B 2) x) →
      MemLp (W1p.value u) ⊤ (volume.restrict (B : Set _)) ∧
      (∀ᵐ x ∂volume.restrict (B : Set _), |W1p.value u x - W1p.value g x| ≤
        C * ((R ^ (2 - ((n : ℝ) + 1) / q.toReal) *
            (eLpNorm f q (volume.restrict (ball x₀ R))).toReal +
          R ^ (1 + (α : ℝ)) * KG) / lam + R ^ (1 + (α : ℝ)) * Kg + R * Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (B : Set _))).toReal)) ∧
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict B] h ∧
        HolderOnWith (C * R ^ (-(1 + (β : ℝ))) *
          ((R ^ (2 - ((n : ℝ) + 1) / q.toReal) *
            (eLpNorm f q (volume.restrict (ball x₀ R))).toReal +
          R ^ (1 + (α : ℝ)) * KG) / lam + R ^ (1 + (α : ℝ)) * Kg + R * Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (B : Set _))).toReal)).toNNReal
          β h (closedBall x₀ R) ∧
        ∀ y ∈ closedBall x₀ R, R * ‖h y‖ ≤
          C * ((R ^ (2 - ((n : ℝ) + 1) / q.toReal) *
            (eLpNorm f q (volume.restrict (ball x₀ R))).toReal +
          R ^ (1 + (α : ℝ)) * KG) / lam + R ^ (1 + (α : ℝ)) * Kg + R * Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (B : Set _))).toReal) := by
  -- The unit ball has `C^{1,α}` boundary charts, and every ball is a homothetic image of it.
  obtain ⟨C, hC, H⟩ :=
    exists_holderOnWith_gradient_closure_and_mul_norm_le_of_eq_image_smul_add_const
      hβ hβ1 hβα hq hβq (Ω := ⟨ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, isOpen_ball⟩)
      isBounded_ball (fun x hx => (hasC2HolderBoundary_ball _ 1 hα1).exists_chart_of_mem_frontier
        finrank_euclideanSpace_fin hα1 hx) ratio M Γ
  refine ⟨C, hC, fun {x₀ R} hR {B} hB => ?_⟩
  have himage : (B : Set _) =
      (fun z => R • z + x₀) '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    simpa [hB] using (OpenPartialHomeomorph.unitBallBall x₀ R hR).image_source_eq_target.symm
  have hcl : closure (B : Set _) = closedBall x₀ R := by rw [hB, closure_ball x₀ hR.ne']
  rw [← hcl, ← hB]
  exact fun {u g a c f G Dg Ka KG Kg Mg lam Lam} => H hR himage

end PDE

end TauCeti
