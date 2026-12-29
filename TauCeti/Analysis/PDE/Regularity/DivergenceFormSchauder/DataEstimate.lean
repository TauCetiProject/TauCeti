/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Normalized
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
import TauCeti.Analysis.PDE.EnergyForm.SmallDrift
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.ZeroBoundary
import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Data.ENNReal.ExponentAboveDimension
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Global `C^{1,β}` well-posedness for divergence-form equations, with bounds by the data

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,α}` boundary, given by rigid graph charts at its
frontier points, and consider the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f - div G` in `Ω`, `u = g` on `∂Ω`,

with `a` uniformly elliptic and `α`-Hölder on `closure Ω`, `0 ≤ c`, `G` and the gradient of `g`
`α`-Hölder on `closure Ω`, and `f ∈ L^q(Ω)`. The global Schauder estimates of
`TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Normalized` bound the Hölder norm of `∇u` by
the data and by two norms of the solution, `‖u - g‖_{H¹(Ω)}` and `‖u‖_{L^∞(Ω)}`. For `c ≥ 0` this
file removes the solution from the right-hand side.

* **Well-posedness** (Gilbarg–Trudinger, Theorem 8.34, with the estimate of Theorem 8.33).
  For `0 < β < 1` with `β ≤ α` and `β ≤ 1 - (n + 1) / q` there is exactly one weak solution
  `u ∈ H¹(Ω)`. It is essentially bounded, and `|u - g|`, `‖u - g‖_{H¹(Ω)}`, the supremum of `∇u` and
  its `β`-Hölder constant on `closure Ω` are all at most

  `C ((K_G + ‖f‖_{L^q(Ω)}) / λ + K_g + M_g + Γ ‖g‖_{L^∞(Ω)})`.

  Here `K_G` and `K_g` are Hölder constants of `G` and `∇g`, `M_g` bounds `|∇g|`, and
  `0 ≤ c ≤ Γ λ`. The constant depends on `λ`, `Λ` only through a bound for `Λ / λ`, and on the
  Hölder constant `K_a` of `a` only through a bound for `K_a / λ`
  (`TauCeti.PDE.existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure`).
* **Inverse-coercive coefficients.** The same with the almost-everywhere inverse-coercive hypothesis
  `TauCeti.PDE.IsUniformlyEllipticAE` on `Ω`, with the same constants `λ`, `Λ`: this is the theorem
  above with the suffix `_of_isUniformlyEllipticAE`.

The problem is linear, so the estimate applied to a difference of two solutions with the same
coefficients gives Lipschitz dependence of the solution on `(f, G, g)`.

For `Γ = 0`, that is without zero-order term, only the gradient of `g` enters: adding a constant to
`g` adds it to `u`. For `Γ > 0` the supremum of `g` cannot be dropped: for `f = 0`, `G = 0` and
`g = 1` the other terms vanish, while `u = 1` is the solution only if `c = 0`.

## The argument

The difference `w = u - g ∈ H¹₀(Ω)` solves

`-∂ᵢ(aⁱʲ ∂ⱼw) + c w = (f - c g) - div (G - G(x₀) - a ∇g)`

for any point `x₀`, since a constant field pairs to zero with the gradients of `H¹₀(Ω)` on a bounded
set (`TauCeti.W1p0.setIntegral_inner_gradient_eq_zero`). On `Ω` the field `G - G(x₀)` is bounded by
`K_G (diam Ω)^α` and `a ∇g` by `Λ M_g`, and `g` is bounded because `Ω` is a bounded Lipschitz
domain. So the bound for zero boundary values
(`TauCeti.PDE.exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule`), which combines
Stampacchia's supremum bound with the energy estimate, applied at an exponent `r > max 2 (n + 1)`
with `r / 2 ≤ q` (`ENNReal.exists_two_lt_and_natCast_lt_and_div_two_le`), controls `|w|` and
`‖w‖_{H¹(Ω)}` by the data, hence also `‖u‖_{L^∞(Ω)}`, and the global Schauder estimate does the
rest.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer 2001, Theorems 8.16, 8.33 and 8.34.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Gradient InnerProductSpace Distributions

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- On a bounded set a Hölder function differs from a suitable constant by at most its Hölder
constant times a power of the diameter. The set may be empty. -/
private theorem exists_forall_norm_sub_le {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] {s : Set X} (hs : Bornology.IsBounded s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {G : X → F} {K α : ℝ≥0}, HolderOnWith K α G s →
      ∃ e : F, ∀ x ∈ s, ‖G x - e‖ ≤ K * D ^ (α : ℝ) := by
  refine ⟨diam s, diam_nonneg, fun {G K α} hG => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨0, by simp⟩
  · exact ⟨G y, fun x hx => by
      rw [← dist_eq_norm]
      exact hG.dist_le_of_le hx hy (dist_le_diam_of_mem hs hx hy)⟩

/-- **Lifting the boundary values.** Let `u` satisfy the weak form of
`-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f - div G` against one `v ∈ H¹₀(Ω)`, and let `∇g` agree almost everywhere on
`Ω` with a field `Dg`. Then `u - g` satisfies the weak form of
`-∂ᵢ(aⁱʲ ∂ⱼw) + c w = (f - c g) + div (H - (G - e))` against `v`, where `H(x)` is the vector
`a(x) Dg(x)`, written as the Riesz representative of `η ↦ ⟨a(x) Dg(x), η⟩`, and `e` is any constant
vector. -/
private theorem energyFormH1_sub_eq_of_forall_w1p0 {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {u g : W1p volume Ω 2}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (hac : MemLp (fun x => energyIntegrand (a x) 0 (c x)) ⊤ (volume.restrict Ω))
    (hc : MemLp c ⊤ (volume.restrict Ω)) (hG : MemLp G ⊤ (volume.restrict Ω))
    (hH : MemLp (fun x => continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x)) ⊤
      (volume.restrict Ω))
    (hgD : ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg) (e : EuclideanSpace ℝ (Fin (n + 1)))
    {v : W1p volume Ω 2} (hv : v ∈ w1p0Submodule volume Ω 2)
    (hfv : Integrable (fun x => f x * W1p.value v x) (volume.restrict Ω))
    (hu : energyFormH1 a 0 c u v = (∫ x in Ω, ⟪G x, W1p.gradient v x⟫_ℝ) +
      ∫ x in Ω, f x * W1p.value v x) :
    energyFormH1 a 0 c (u - g) v =
      (∫ x in Ω, (f x - c x * W1p.value g x) * W1p.value v x) -
        ∫ x in Ω, ⟪continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x) - (G x - e),
          W1p.gradient v x⟫_ℝ := by
  have hint : ∀ {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))},
      MemLp F ⊤ (volume.restrict Ω) →
        Integrable (fun x => ⟪F x, W1p.gradient v x⟫_ℝ) (volume.restrict Ω) := fun hF =>
    (memLp_inner_gradient hF v).integrable one_le_two
  have hg : energyFormH1 a 0 0 g v =
      ∫ x in Ω, ⟪continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x),
        W1p.gradient v x⟫_ℝ := by
    rw [energyFormH1_def]
    refine integral_congr_ae (hgD.mono fun x hx => ?_)
    simp only [continuousLinearMapOfBilin_apply, ContinuousLinearMap.flip_apply]
    simp [energyIntegrand_apply, jetField_apply, hx]
  have hcg : Integrable (fun x => c x * W1p.value g x * W1p.value v x) (volume.restrict Ω) :=
    (hc.fun_mul (Lp.memLp _) : MemLp (fun x => c x * W1p.value g x) 2 _).integrable_mul (Lp.memLp _)
  have he : ∫ x in Ω, ⟪e, W1p.gradient v x⟫_ℝ = 0 := by
    simpa only [real_inner_comm] using W1p0.setIntegral_inner_gradient_eq_zero hΩ ⟨v, hv⟩ e
  have hconst : MemLp (fun _ => e) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    memLp_top_const e
  have hGe : Integrable (fun x => ⟪G x, W1p.gradient v x⟫_ℝ - ⟪e, W1p.gradient v x⟫_ℝ)
      (volume.restrict Ω) := (hint hG).sub (hint hconst)
  simp_rw [inner_sub_left, sub_mul]
  rw [integral_sub hfv hcg, integral_sub (hint hH) hGe,
    integral_sub (hint hG) (hint hconst), he, energyFormH1_sub_left (b := 0) hac, hu,
    energyFormH1_eq_energyFormH1_zero_add_setIntegral (b := 0) ha hc g v, hg]
  ring

/-- The hypotheses on the coefficients `a`, `c` and the data `f`, `G`, `g` of the Dirichlet problem
in this file, collected for the private lemmas below. The constants are normalized by `λ`:
`Λ ≤ ratio · λ`, `K_a ≤ M λ` and `0 ≤ c ≤ Γ λ`. -/
private structure IsDirichletDatum {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (α : ℝ≥0)
    (q : ℝ≥0∞) (ratio M : ℝ) (Γ : ℝ≥0) (g : W1p volume Ω 2)
    (a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (Ka KG Kg Mg : ℝ≥0) (lam Lam : ℝ) : Prop where
  ell : UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) a lam Lam
  le_ratio : Lam ≤ ratio * lam
  holder_a : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _))
  Ka_le : (Ka : ℝ) ≤ M * lam
  meas_c : AEStronglyMeasurable c (volume.restrict (Ω : Set _))
  c_nonneg : ∀ x ∈ (Ω : Set _), 0 ≤ c x
  c_le : ∀ x ∈ (Ω : Set _), c x ≤ Γ * lam
  holder_G : HolderOnWith KG α G (closure (Ω : Set _))
  memLp_f : MemLp f q (volume.restrict (Ω : Set _))
  grad_g : ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg
  holder_Dg : HolderOnWith Kg α Dg (closure (Ω : Set _))
  Dg_le : ∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg

namespace IsDirichletDatum

variable {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {α : ℝ≥0} {q : ℝ≥0∞} {ratio M : ℝ} {Γ : ℝ≥0}
  {u g : W1p volume Ω 2} {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ}

/-- The mass coefficient is bounded by `Γ λ` in absolute value. -/
private theorem norm_c_le (h : IsDirichletDatum α q ratio M Γ g a c f G Dg Ka KG Kg Mg lam Lam) :
    ∀ x ∈ (Ω : Set _), ‖c x‖ ≤ Γ * lam := fun x hx => by
  rw [Real.norm_of_nonneg (h.c_nonneg x hx)]
  exact h.c_le x hx

/-- The field `a ∇g` is essentially bounded on `Ω`, by `Λ M_g`. -/
private theorem memLp_flux_and_norm_le
    (h : IsDirichletDatum α q ratio M Γ g a c f G Dg Ka KG Kg Mg lam Lam) (hα : 0 < α)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    MemLp (fun x => continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x)) ⊤
        (volume.restrict (Ω : Set _)) ∧
      ∀ x ∈ (Ω : Set _),
        ‖continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x)‖ ≤ Lam * Mg := by
  obtain ⟨hH, hle⟩ := holderOnWith_and_norm_le_continuousLinearMapOfBilin_flip_matrixBilinearForm
    h.ell h.holder_a h.holder_Dg h.Dg_le
  refine ⟨hH.memLp_top hα hΩ.closure Ω.isOpen.measurableSet subset_closure, fun x hx => ?_⟩
  simpa [Real.coe_toNNReal _ h.ell.upper_nonneg] using hle x (subset_closure hx)

/-- The lifted field `a ∇g - (G - e)` is essentially bounded on `Ω`, by `|ratio| λ M_g + K_G D^α`
when `G` is within `K_G D^α` of the vector `e` on `closure Ω`. -/
private theorem memLp_flux_sub_and_toReal_eLpNorm_le
    (h : IsDirichletDatum α q ratio M Γ g a c f G Dg Ka KG Kg Mg lam Lam) (hα : 0 < α)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) {D : ℝ} (hD : 0 ≤ D)
    {e : EuclideanSpace ℝ (Fin (n + 1))}
    (he : ∀ x ∈ closure (Ω : Set _), ‖G x - e‖ ≤ KG * D ^ (α : ℝ)) :
    MemLp (fun x => continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x) - (G x - e)) ⊤
        (volume.restrict (Ω : Set _)) ∧
      (eLpNorm (fun x => continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x) -
        (G x - e)) ⊤ (volume.restrict (Ω : Set _))).toReal ≤
          |ratio| * lam * Mg + KG * D ^ (α : ℝ) := by
  have hlam := h.ell.pos
  obtain ⟨hH, hHle⟩ := h.memLp_flux_and_norm_le hα hΩ
  have hF := hH.sub ((h.holder_G.memLp_top (μ := volume) hα hΩ.closure Ω.isOpen.measurableSet
    subset_closure).sub (memLp_top_const e))
  refine ⟨hF, (toReal_eLpNorm_top_le_max_of_ae_bound hF.aestronglyMeasurable
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => (norm_sub_le _ _).trans ?_)).trans_eq
      (max_eq_left (by positivity))⟩
  refine add_le_add ((hHle x hx).trans ?_) (he x (subset_closure hx))
  gcongr
  exact h.le_ratio.trans (by gcongr; exact le_abs_self _)

/-- The size of the lifted data `f - c g` and `a ∇g - (G - G(x₀))`, divided by `λ`, in terms of the
original data. -/
private theorem bookkeeping {KG Nf Γ Ng Mg lam V P ratio : ℝ} (hKG : 0 ≤ KG) (hNf : 0 ≤ Nf)
    (hΓ : 0 ≤ Γ) (hNg : 0 ≤ Ng) (hMg : 0 ≤ Mg) (hlam : 0 < lam) (hV : 0 ≤ V) (hP : 0 ≤ P)
    (hratio : 0 ≤ ratio) :
    (Nf + Γ * lam * V * Ng + (ratio * lam * Mg + KG * P)) / lam ≤
      (1 + V + P + ratio) * ((KG + Nf) / lam + Mg + Γ * Ng) := by
  have h₁ : (Nf + Γ * lam * V * Ng + (ratio * lam * Mg + KG * P)) / lam =
      Nf / lam + V * (Γ * Ng) + ratio * Mg + P * (KG / lam) := by
    field_simp
    ring
  rw [h₁, add_div]
  have : 0 ≤ KG / lam := by positivity
  have : 0 ≤ Nf / lam := by positivity
  have : 0 ≤ Γ * Ng := by positivity
  set A := KG / lam
  set B := Nf / lam
  set N := Γ * Ng
  have : 0 ≤ V * (A + B + Mg) + P * (B + Mg + N) + ratio * (A + B + N) + (A + Mg + N) := by
    positivity
  linarith

end IsDirichletDatum

/-- Passing from the norms `A, B` to the norms `A' ≤ k₁ A` and `B' ≤ k₂ B` of the same data. -/
private theorem add_div_le_add_mul {k₁ k₂ A B A' B' lam X : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 < lam) (hA' : A' ≤ k₁ * A) (hB' : B' ≤ k₂ * B)
    (hX : (A + B) / lam ≤ X) : (A' + B') / lam ≤ (k₁ + k₂) * X :=
  calc (A' + B') / lam ≤ (k₁ + k₂) * ((A + B) / lam) := by
        rw [← mul_div_assoc]
        gcongr
        nlinarith [mul_nonneg hk₁ hB, mul_nonneg hk₂ hA]
    _ ≤ (k₁ + k₂) * X := by gcongr

/-- The supremum and the `H¹` norm of `u - g` are bounded by the data. No regularity of the boundary
is used beyond the boundedness of `g`. -/
private theorem exists_ae_abs_value_sub_le_and_norm_sub_le {α : ℝ≥0} (hα : 0 < α) {q : ℝ≥0∞}
    (hnq : (n : ℝ≥0∞) + 1 < q) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (ratio : ℝ) (Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : ℝ} {u g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      IsDirichletDatum α q ratio M Γ g a c f G Dg Ka KG Kg Mg lam Lam →
      MemLp (W1p.value g) ⊤ (volume.restrict (Ω : Set _)) →
      u - g ∈ w1p0Submodule volume Ω 2 →
      (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 c u (v : W1p volume Ω 2) =
        (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
          ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value (u - g) x| ≤
        C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)) ∧
      ‖u - g‖ ≤ C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Mg +
        Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The bound for zero boundary values at an exponent `r > max 2 (n + 1)` with `r / 2 ≤ q`.
  obtain ⟨r, hr2, hrn, hrq⟩ := ENNReal.exists_two_lt_and_natCast_lt_and_div_two_le (d := n + 1)
    le_add_self (by exact_mod_cast hnq)
  obtain ⟨C₀, hC₀, H₀⟩ := exists_ae_abs_value_le_and_norm_le_of_mem_w1p0Submodule (mu := volume)
    (ι := Fin (n + 1)) hr2 (by simpa using hrn) hΩ.measure_lt_top.ne
  obtain ⟨k₁, hk₁⟩ := exists_memLp_and_toReal_eLpNorm_le (E := ℝ)
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) hrq
  obtain ⟨k₂, hk₂⟩ := exists_memLp_and_toReal_eLpNorm_le (E := EuclideanSpace ℝ (Fin (n + 1)))
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (le_top (a := (r : ℝ≥0∞)))
  obtain ⟨D, hD, hosc⟩ := exists_forall_norm_sub_le (F := EuclideanSpace ℝ (Fin (n + 1)))
    hΩ.closure
  set V := ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) univ).toReal ^ q.toReal⁻¹
  refine ⟨C₀ * (k₁ + k₂) * (1 + V + D ^ (α : ℝ) + |ratio|), by positivity,
    fun {M u g a c f G Dg Ka KG Kg Mg lam Lam} h hg hug hu => ?_⟩
  have hlam := h.ell.pos
  have hellΩ := h.ell.mono_set subset_closure
  have ha := aestronglyMeasurable_of_holderOnWith_matrixBilinearForm (mu := volume)
    Ω.isOpen.measurableSet subset_closure hα h.holder_a
  have hmem := ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet
  have hc := memLp_top_of_bound h.meas_c _ (hmem.mono h.norm_c_le)
  have hG := h.holder_G.memLp_top (μ := volume) hα hΩ.closure Ω.isOpen.measurableSet subset_closure
  obtain ⟨hH, -⟩ := h.memLp_flux_and_norm_le hα hΩ
  obtain ⟨e, he⟩ := hosc h.holder_G
  obtain ⟨hf', hf'le⟩ := memLp_sub_mul_and_toReal_eLpNorm_le (le_add_self.trans hnq.le)
    h.memLp_f h.meas_c (hmem.mono h.norm_c_le) hg
  obtain ⟨hF, hFle⟩ := h.memLp_flux_sub_and_toReal_eLpNorm_le hα hΩ hD he
  have hfv := fun v : W1p0 volume Ω 2 => W1p0.integrable_mul_value_of_memLp
    hΩ.measure_lt_top.ne (r := n + 1) (by simp) (by
      rw [finrank_euclideanSpace_fin]; push_cast; nlinarith [n.cast_nonneg (α := ℝ)])
    (h.memLp_f.mono_exponent (by push_cast; exact hnq.le)) v
  obtain ⟨hsup, hnorm⟩ := H₀ (F := fun x =>
      continuousLinearMapOfBilin (matrixBilinearForm (a x)).flip (Dg x) - (G x - e))
    hellΩ ha h.meas_c h.norm_c_le h.c_nonneg (hk₁ hf').1 (hk₂ hF).1 hug fun v =>
      energyFormH1_sub_eq_of_forall_w1p0 hΩ
        (hellΩ.memLp_energyIntegrand_zero_drift ha aestronglyMeasurable_zero (gamma := 0) (by simp))
        (hellΩ.memLp_energyIntegrand_zero_drift ha h.meas_c h.norm_c_le) hc hG hH h.grad_g e
        v.property (hfv v) (hu v)
  have key := (div_le_div_of_nonneg_right (add_le_add hf'le hFle) hlam.le).trans
    (IsDirichletDatum.bookkeeping KG.coe_nonneg ENNReal.toReal_nonneg Γ.coe_nonneg
      ENNReal.toReal_nonneg Mg.coe_nonneg hlam (by positivity) (by positivity) (abs_nonneg ratio))
  have key' := mul_le_mul_of_nonneg_left (add_div_le_add_mul k₁.coe_nonneg k₂.coe_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hlam (hk₁ hf').2 (hk₂ hF).2 key) hC₀
  rw [← mul_assoc, ← mul_assoc] at key'
  exact ⟨hsup.mono fun x hx => hx.trans key', hnorm.trans key'⟩

/-- For `Γ > 0` a quantity `U` may be weighted by `Γ`, at the cost of a factor `1 + Γ⁻¹`. -/
private theorem mul_add_le_mul_one_add_inv_mul {C Γ S U : ℝ} (hC : 0 ≤ C) (hΓ : 0 < Γ)
    (hS : 0 ≤ S) (hU : 0 ≤ U) : C * (S + U) ≤ C * (1 + Γ⁻¹) * (S + Γ * U) := by
  have h : (1 + Γ⁻¹) * (S + Γ * U) = S + U + (Γ⁻¹ * S + Γ * U) := by
    field_simp
    ring
  have : 0 ≤ Γ⁻¹ * S + Γ * U := by positivity
  rw [mul_assoc, h]
  exact mul_le_mul_of_nonneg_left (by linarith) hC

/-- The normalized global Schauder estimate with the supremum of `u` weighted by `Γ`. For `Γ = 0` it
is the estimate without zero-order term, and for `Γ > 0` the one with it. -/
private theorem exists_holderOnWith_gradient_closure_of_isDirichletDatum {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α) {q : ℝ≥0∞} (hq : q ≠ 0) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      IsDirichletDatum α q ratio M Γ g a c f G Dg Ka KG Kg Mg lam Lam →
      u - g ∈ w1p0Submodule volume Ω 2 →
      (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 c u (v : W1p volume Ω 2) =
        (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
          ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) →
      MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _)) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith
          (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + ‖u - g‖ + Kg +
            Mg + Γ * (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal)).toNNReal
          β h (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _), ‖h y‖ ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + ‖u - g‖ + Kg +
            Mg + Γ * (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  rcases eq_or_ne Γ 0 with rfl | hΓ
  · -- For `Γ = 0` the zero-order term vanishes.
    obtain ⟨C, hC, H⟩ := exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_le_mul
      hβ hβ1 hβα hq hβq hΩ hchart ratio M
    refine ⟨C, hC, fun {u g a c f G Dg Ka KG Kg Mg lam Lam} h hug hu _ => ?_⟩
    have hc : c =ᵐ[volume.restrict (Ω : Set _)] 0 :=
      (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => by simpa using h.norm_c_le x hx
    simpa only [NNReal.coe_zero, zero_mul, add_zero] using
      H h.ell h.le_ratio h.holder_a h.Ka_le h.holder_G h.memLp_f hug h.grad_g h.holder_Dg h.Dg_le
        fun φ => (energyFormH1_congr_ae .rfl .rfl hc.symm _ _).trans
          (energyFormH1_ofTestFunctionₗ_eq_add_of_forall_w1p0 hu φ)
  · obtain ⟨C, hC, H⟩ :=
      exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass_of_le_mul
        hβ hβ1 hβα hq hβq hΩ hchart ratio M Γ
    refine ⟨C * (1 + (Γ : ℝ)⁻¹), by positivity,
      fun {u g a c f G Dg Ka KG Kg Mg lam Lam} h hug hu huinf => ?_⟩
    obtain ⟨d, hd, hK, hM⟩ := H h.ell h.le_ratio h.holder_a h.Ka_le h.meas_c h.norm_c_le h.holder_G
      h.memLp_f hug h.grad_g h.holder_Dg h.Dg_le huinf
      (energyFormH1_ofTestFunctionₗ_eq_add_of_forall_w1p0 hu)
    have hlam := h.ell.pos
    have key := mul_add_le_mul_one_add_inv_mul
      (S := (KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + ‖u - g‖ + Kg + Mg)
      (U := (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal)
      hC (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΓ)) (by positivity) ENNReal.toReal_nonneg
    exact ⟨d, hd, hK.mono_const (Real.toNNReal_le_toNNReal key), fun y hy => (hM y hy).trans key⟩

/-- A boundary datum with bounded gradient is essentially bounded: `Ω` is a bounded Lipschitz
domain. -/
private theorem memLp_value_top_of_frontier_charts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    {g : W1p volume Ω 2} {Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {Mg : ℝ} (hgD : ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg)
    (hMg : ∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) :
    MemLp (W1p.value g) ⊤ (volume.restrict (Ω : Set _)) := by
  have hΩL : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E :=
    isLipschitzDomain_of_contDiffAt fun x hx => by
      obtain ⟨e, γ, h₀, r₀, -, hex, hh₀, hr₀, hγ0, hγ, -, hgraph⟩ := hchart x hx
      exact ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ.contDiffAt, hgraph⟩
  refine W1p.memLp_value_top_of_memLp_gradient_top_of_isLipschitzDomain hΩL hΩ
    (memLp_top_of_bound (Lp.aestronglyMeasurable _) Mg ?_)
  filter_upwards [hgD, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  rw [hx]
  exact hMg x (subset_closure hxΩ)

/-- The bookkeeping of the constants: with `W = ‖u - g‖_{H¹}` and `U = ‖u‖_∞` bounded by the data,
so is the right-hand side of the Schauder estimate. -/
private theorem combined_constant_bounds {C₁ C₂ Γ B Kg Mg Ng W U : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hΓ : 0 ≤ Γ) (hB : 0 ≤ B) (hKg : 0 ≤ Kg) (hMg : 0 ≤ Mg) (hNg : 0 ≤ Ng)
    (hW : W ≤ C₁ * (B + Mg + Γ * Ng)) (hU : U ≤ C₁ * (B + Mg + Γ * Ng) + Ng) :
    C₁ * (B + Mg + Γ * Ng) ≤ (C₁ + C₂ * (1 + C₁ + Γ * C₁)) * (B + Kg + Mg + Γ * Ng) ∧
      C₂ * (B + W + Kg + Mg + Γ * U) ≤
        (C₁ + C₂ * (1 + C₁ + Γ * C₁)) * (B + Kg + Mg + Γ * Ng) := by
  have hle : C₁ * (B + Mg + Γ * Ng) ≤ C₁ * (B + Kg + Mg + Γ * Ng) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₁
  have : 0 ≤ Γ * Ng := mul_nonneg hΓ hNg
  have hQ : 0 ≤ B + Kg + Mg + Γ * Ng := by positivity
  have h₁ : 0 ≤ C₁ * (B + Kg + Mg + Γ * Ng) := mul_nonneg hC₁ hQ
  have h₂ : 0 ≤ C₂ * (1 + C₁ + Γ * C₁) * (B + Kg + Mg + Γ * Ng) := by positivity
  rw [add_mul C₁]
  refine ⟨by linarith, ?_⟩
  have h₃ : B + W + Kg + Mg + Γ * U ≤
      (1 + C₁ + Γ * C₁) * (B + Kg + Mg + Γ * Ng) := by
    linarith [mul_le_mul_of_nonneg_left (hU.trans (add_le_add_left hle Ng)) hΓ]
  linarith [mul_le_mul_of_nonneg_left h₃ hC₂]

/-- The estimates by the data for every weak solution. -/
private theorem exists_estimates_of_isDirichletDatum {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α) {q : ℝ≥0∞} (hq : q ≠ 0) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      IsDirichletDatum α q ratio M Γ g a c f G Dg Ka KG Kg Mg lam Lam →
      u - g ∈ w1p0Submodule volume Ω 2 →
      (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 c u (v : W1p volume Ω 2) =
        (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
          ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) →
      MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _)) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value u x - W1p.value g x| ≤
        C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
        Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)) ∧
      ‖u - g‖ ≤ C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
        Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) ∧
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith
          (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
            Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)).toNNReal
          β h (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _), ‖h y‖ ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
        Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  have hα := hβ.trans_le hβα
  obtain ⟨C₁, hC₁, H₁⟩ := exists_ae_abs_value_sub_le_and_norm_sub_le hα
    (ENNReal.natCast_add_one_lt_of_le_one_sub_div n (NNReal.coe_pos.2 hβ) hq hβq) hΩ ratio Γ
  obtain ⟨C₂, hC₂, H₂⟩ := exists_holderOnWith_gradient_closure_of_isDirichletDatum hβ hβ1 hβα hq
    hβq hΩ hchart ratio M Γ
  refine ⟨C₁ + C₂ * (1 + C₁ + Γ * C₁), by positivity,
    fun {u g a c f G Dg Ka KG Kg Mg lam Lam} h hug hu => ?_⟩
  have hlam := h.ell.pos
  have hg := memLp_value_top_of_frontier_charts hΩ hchart h.grad_g h.Dg_le
  obtain ⟨hsup, hnorm⟩ := H₁ h hg hug hu
  have hdiff := hsup.mp ((W1p.value_sub_ae u g).mono fun x hsub hx => by
    rwa [hsub, Pi.sub_apply] at hx)
  obtain ⟨huinf, hU⟩ := memLp_top_and_toReal_eLpNorm_top_le_of_ae_norm_sub_le
    (Lp.aestronglyMeasurable (W1p.value u)) hg (by positivity)
    (hdiff.mono fun x hx => (Real.norm_eq_abs _).trans_le hx)
  obtain ⟨d, hd, hK, hM⟩ := H₂ h hug hu huinf
  obtain ⟨hle, key⟩ := combined_constant_bounds hC₁ hC₂ Γ.coe_nonneg (by positivity) Kg.coe_nonneg
    Mg.coe_nonneg ENNReal.toReal_nonneg hnorm hU
  exact ⟨huinf, hdiff.mono fun x hx => hx.trans hle, hnorm.trans hle, d, hd,
    hK.mono_const (Real.toNNReal_le_toNNReal key), fun y hy => (hM y hy).trans key⟩

/-- **The Dirichlet problem for `c ≥ 0` on a `C^{1,α}` domain is well posed in `C^{1,β}`, with
bounds by the data** (Gilbarg–Trudinger, Theorems 8.33 and 8.34). Let `Ω ⊆ ℝ^{n+1}`
be a bounded open set with `C^{1,α}` boundary: for every frontier point `x` there are rigid
coordinates `e` with `e x = 0` and a `C¹` function `γ` with `γ 0 = 0` and `α`-Hölder derivative such
that, inside a normal cylinder, `Ω` is the region above the graph of `γ`. Let `0 < β < 1` with
`β ≤ α`, let `q > 0` with `β ≤ 1 - (n + 1) / q`, where `(n + 1) / ∞ = 0`, and fix `ratio`, `M` and
`Γ ≥ 0`. Then there is a constant `C ≥ 0`, depending only on these data, with the following
property.

Let `a` be uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ` and `α`-Hölder with constant
`K_a ≤ M λ` on `closure Ω`, let `c` be measurable with `0 ≤ c ≤ Γ λ` on `Ω`, let `G` be `α`-Hölder
with constant `K_G` on `closure Ω`, and let `f ∈ L^q(Ω)`. Let `g ∈ H¹(Ω)` have a gradient that
agrees almost everywhere on `Ω` with a function `Dg` that is `α`-Hölder with constant `K_g` and
bounded by `M_g` on `closure Ω`. Then there is exactly one `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and

`∫_Ω ⟨a ∇u, ∇v⟩ + ∫_Ω c u v = ∫_Ω ⟨G, ∇v⟩ + ∫_Ω f v` for every `v ∈ H¹₀(Ω)`,

the weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f - div G` in `Ω`, `u = g` on `∂Ω`. With

`Q = (K_G + ‖f‖_{L^q(Ω)}) / λ + K_g + M_g + Γ ‖g‖_{L^∞(Ω)}`

it is essentially bounded, it satisfies `|u - g| ≤ C Q` almost everywhere in `Ω` and
`‖u - g‖_{H¹(Ω)} ≤ C Q`, and `∇u` agrees almost everywhere on `Ω` with a function that is
`β`-Hölder on `closure Ω`, with Hölder constant and supremum at most `C Q`.

Compare
`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass_of_le_mul`, which
needs no sign of `c` and has `‖u - g‖_{H¹(Ω)}` and `‖u‖_{L^∞(Ω)}` in the bound. Without a sign
condition no bound by the data alone holds: `t sin x` solves `-u'' - u = 0` on `(0, π)` with zero
boundary values for every `t`. The equation without zero-order term is the case `Γ = 0`, `c = 0`. -/
theorem existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α) {q : ℝ≥0∞} (hq : q ≠ 0) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) (Γ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → AEStronglyMeasurable c (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), 0 ≤ c x) → (∀ x ∈ (Ω : Set _), c x ≤ Γ * lam) →
      HolderOnWith KG α G (closure (Ω : Set _)) → MemLp f q (volume.restrict (Ω : Set _)) →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      (∃! u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 ∧
        ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 c u (v : W1p volume Ω 2) =
          (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) ∧
      ∀ u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 →
        (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 c u (v : W1p volume Ω 2) =
          (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) →
        MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _)) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value u x - W1p.value g x| ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)) ∧
        ‖u - g‖ ≤ C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) ∧
        ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
          ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
          HolderOnWith
            (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
              Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)).toNNReal
            β h (closure (Ω : Set _)) ∧
          ∀ y ∈ closure (Ω : Set _), ‖h y‖ ≤
            C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  obtain ⟨C, hC, H⟩ :=
    exists_estimates_of_isDirichletDatum hβ hβ1 hβα hq hβq hΩ hchart ratio M Γ
  refine ⟨C, hC, fun {g a c f G Dg Ka KG Kg Mg lam Lam} hell hratio hKa hKaM hc hc0 hcΓ hG hf hgD
    hDg hMg => ?_⟩
  have h : IsDirichletDatum α q ratio M Γ g a c f G Dg Ka KG Kg Mg lam Lam :=
    ⟨hell, hratio, hKa, hKaM, hc, hc0, hcΓ, hG, hf, hgD, hDg, hMg⟩
  have hα := hβ.trans_le hβα
  -- `β > 0` forces `n + 1 < q`, so `f` acts continuously on `H¹₀(Ω)`.
  have hnq := ENNReal.natCast_add_one_lt_of_le_one_sub_div n (NNReal.coe_pos.2 hβ) hq hβq
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hellΩ := hell.mono_set (subset_closure (s := (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
  exact ⟨hellΩ.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_isBounded
    (le_add_self.trans hnq.le) (by
      rw [mul_comm]
      exact ENNReal.mul_lt_mul hnq (by norm_cast; omega)) hΩ
    (aestronglyMeasurable_of_holderOnWith_matrixBilinearForm Ω.isOpen.measurableSet subset_closure
      hα hKa) hc h.norm_c_le hc0 hf
    ((hG.memLp_top hα hΩ.closure Ω.isOpen.measurableSet subset_closure).mono_exponent le_top) g,
    fun u hug hu => H h hug hu⟩

/-- **Well-posedness in `C^{1,β}` for inverse-coercive coefficients.** This is
`TauCeti.PDE.existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure`
with the ellipticity hypothesis of the divergence-form theory: `a` satisfies
`λ|ξ|² ≤ ⟨a(x)ξ, ξ⟩` and `Λ⁻¹|ξ|² ≤ ⟨a(x)⁻¹ξ, ξ⟩` for almost every `x ∈ Ω`. The constant `C` depends
only on `Ω`, `n`, `α`, `β`, `q`, `Γ`, a bound `M` for `K_a / λ`, and a bound `ratio` for `Λ / λ`.

The coefficient is Hölder on `closure Ω`, so by
`TauCeti.PDE.IsUniformlyEllipticAE.uniformlyEllipticOn_of_continuousOn` it is uniformly elliptic at
every point of `closure Ω`, with the same constants. -/
theorem
existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure_of_isUniformlyEllipticAE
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      IsUniformlyEllipticAE volume (Ω : Set _) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → AEStronglyMeasurable c (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), 0 ≤ c x) → (∀ x ∈ (Ω : Set _), c x ≤ Γ * lam) →
      HolderOnWith KG α G (closure (Ω : Set _)) → MemLp f q (volume.restrict (Ω : Set _)) →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      (∃! u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 ∧
        ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 c u (v : W1p volume Ω 2) =
          (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) ∧
      ∀ u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 →
        (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 c u (v : W1p volume Ω 2) =
          (∫ x in Ω, ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) +
            ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x) →
        MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _)) ∧
        (∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value u x - W1p.value g x| ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)) ∧
        ‖u - g‖ ≤ C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) ∧
        ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
          ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
          HolderOnWith
            (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
              Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal)).toNNReal
            β h (closure (Ω : Set _)) ∧
          ∀ y ∈ closure (Ω : Set _), ‖h y‖ ≤
            C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + Kg + Mg +
          Γ * (eLpNorm (W1p.value g) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  obtain ⟨C, hC, H⟩ :=
    existsUnique_energyFormH1_eq_and_norm_le_and_holderOnWith_gradient_closure
      hβ hβ1 hβα hq hβq hΩ hchart ratio M Γ
  exact ⟨C, hC, fun {g a c f G Dg Ka KG Kg Mg lam Lam} hell hratio hKa =>
    H (hell.uniformlyEllipticOn_of_continuousOn Ω.isOpen subset_closure subset_rfl
      (hKa.continuousOn (hβ.trans_le hβα))) hratio hKa⟩

end PDE

end TauCeti
