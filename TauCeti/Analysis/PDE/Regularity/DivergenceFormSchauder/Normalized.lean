/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.ZeroOrder
import TauCeti.Topology.MetricSpace.Holder

/-!
# The global Schauder estimates for divergence-form equations, normalized by `λ`

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,α}` boundary, given by rigid graph charts at its
frontier points, and consider weak solutions of

`-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f - div G` in `Ω`

with `a` uniformly elliptic and `α`-Hölder on `closure Ω`, `G` `α`-Hölder on `closure Ω` and
`f ∈ L^q(Ω)`. The global `C^{1,β}` estimates
(`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded` for zero boundary values,
`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule` with boundary values,
and `TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass` with a
zero-order term) have constants depending on the ellipticity constants `λ`, `Λ`, on a bound `M`
for the Hölder constant `K_a` of `a` and on a bound `Γ` for `|c|` separately.

Dividing `a`, `c`, `f` and `G` by `λ > 0` does not change the weak solutions, and turns the
ellipticity constants into `1` and `Λ / λ`. So the estimates are invariant under `a ↦ a / λ`: they
hold with a constant depending on `λ` and `Λ` only through a bound `ratio` for `Λ / λ`, once the
coefficients and the data are measured relative to `λ`, that is, `K_a ≤ M λ`, `|c| ≤ Γ λ`, and
`K_G` and `‖f‖_{L^q(Ω)}` enter divided by `λ`. With `Q = (K_G + ‖f‖_{L^q(Ω)}) / λ`, the gradient
of a solution agrees almost everywhere with a function `β`-Hölder on `closure Ω`, with Hölder
constant and supremum at most

* `C (Q + ‖u‖_{H¹(Ω)})` for `u ∈ H¹₀(Ω)` and `c = 0`
  (`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded_of_le_mul`);
* `C (Q + ‖u - g‖_{H¹(Ω)} + K_g + M_g)` for `u - g ∈ H¹₀(Ω)` and `c = 0`, where `∇g` agrees
  almost everywhere with a field `α`-Hölder with constant `K_g` and bounded by `M_g` on
  `closure Ω`
  (`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_le_mul`);
* `C (Q + ‖u - g‖_{H¹(Ω)} + K_g + M_g + ‖u‖_{L^∞(Ω)})` with a bounded measurable zero-order term
  `c`, for essentially bounded `u`
  (`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass_of_le_mul`).

The boundary datum `g` is not divided by `λ`: it is part of the solution, not of the equation, and
its terms scale like `u`. The interior estimate has the same normalized form
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_le_mul`).

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.33 (the global `C^{1,α}` estimate).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Gradient InnerProductSpace Distributions

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- The hypotheses of the global estimates for `(a, c, f, G)` with ellipticity constants
`λ ≤ Λ ≤ ratio · λ`, `K_a ≤ M λ` and `|c| ≤ Γ λ` give those for `(λ⁻¹ a, λ⁻¹ c, λ⁻¹ f, λ⁻¹ G)`
with constants `1`, `ratio`, `M` and `Γ`, and the data term `K_G + ‖f‖_{L^q(Ω)}` of the normalized
equation is that of the original one divided by `λ`. -/
private theorem normalized_hypotheses {α : ℝ≥0} {q : ℝ≥0∞} {ratio M Γ lam Lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p volume Ω 2}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {Ka KG : ℝ≥0}
    (h : UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) a lam Lam)
    (hratio : Lam ≤ ratio * lam)
    (hKa : HolderOnWith Ka α (fun x => matrixBilinearForm (a x))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hKaM : (Ka : ℝ) ≤ M * lam)
    (hcΓ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ Γ * lam)
    (hKG : HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hf : MemLp f q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Ω, f x * φ x) :
    UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (lam⁻¹ • a) 1
        ratio ∧
      HolderOnWith (Ka * ‖lam⁻¹‖₊) α (fun x => matrixBilinearForm ((lam⁻¹ • a) x))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
      ((Ka * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) ≤ M ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖(lam⁻¹ • c) x‖ ≤ Γ) ∧
      HolderOnWith (KG * ‖lam⁻¹‖₊) α (lam⁻¹ • G)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
      MemLp (lam⁻¹ • f) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
      (∀ φ : 𝓓(Ω, ℝ),
        energyFormH1 (lam⁻¹ • a) 0 (lam⁻¹ • c) u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
          (∫ x in Ω, ⟪(lam⁻¹ • G) x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in Ω, (lam⁻¹ • f) x * φ x) ∧
      ((KG * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) + (eLpNorm (lam⁻¹ • f) q
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))).toReal =
        (KG + (eLpNorm f q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))).toReal) /
          lam := by
  have hlam := h.pos
  have hnorm : ‖lam⁻¹‖ = lam⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hlam.le)
  refine ⟨?_, ?_, ?_, fun x hx => ?_, hKG.smul lam⁻¹, hf.const_smul lam⁻¹, fun φ => ?_, ?_⟩
  · have hell := h.const_smul (inv_pos.2 hlam)
    rw [inv_mul_cancel₀ hlam.ne'] at hell
    exact hell.mono_constants one_pos le_rfl ((inv_mul_le_iff₀ hlam).2 (by linarith))
  -- The bilinear forms of `λ⁻¹ a` are those of `a` scaled by `λ⁻¹`, bounded through the operator
  -- norm, since the generic scalar-multiplication classes on bilinear maps are slow to infer.
  · refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    have hxy := hKa.dist_le hx hy
    rw [dist_eq_norm, ← matrixBilinearForm_sub] at hxy
    calc _ = ‖lam⁻¹ • matrixBilinearForm (a x - a y)‖ := by
          rw [dist_eq_norm, Pi.smul_apply, Pi.smul_apply, ← matrixBilinearForm_sub, ← smul_sub,
            matrixBilinearForm_smul]
      _ ≤ ‖lam⁻¹‖ * ‖matrixBilinearForm (a x - a y)‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖lam⁻¹‖ * (Ka * dist x y ^ (α : ℝ)) := by
          gcongr
      _ = ((Ka * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          rw [NNReal.coe_mul, coe_nnNorm]
          ring
  · rw [NNReal.coe_mul, coe_nnNorm, hnorm, ← div_eq_mul_inv, div_le_iff₀ hlam]
    exact hKaM
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, hnorm, inv_mul_le_iff₀ hlam, mul_comm]
    exact hcΓ x hx
  · have hscale := energyFormH1_smul_coefficients a 0 c lam⁻¹ u (W1p.ofTestFunctionₗ volume Ω 2 φ)
    rw [smul_zero] at hscale
    rw [hscale, hu φ]
    simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
      mul_add]
  · rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, NNReal.coe_mul, coe_nnNorm, hnorm]
    field_simp

/-- **The global Schauder estimate for divergence-form equations, normalized by the ellipticity
constant.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,α}` boundary: for every frontier
point `x` there are rigid coordinates `e` with `e x = 0` in which, inside a normal cylinder, `Ω` is
the region above the graph of a `C¹` function `γ` with `γ 0 = 0` and `α`-Hölder derivative. Let
`0 < β < 1` with `β ≤ α`, let `2 ≤ q ≤ ∞` and `β ≤ 1 - (n + 1) / q`, and fix `ratio` and `M`.
There is a constant `C`, depending only on `Ω`, its charts, `n`, `α`, `β`, `q`, `ratio` and `M`,
with the following property.

Let `a` be uniformly elliptic on `closure Ω` with constants `λ ≤ Λ ≤ ratio · λ` and `α`-Hölder
there with constant `K_a ≤ M λ`, let `G` be `α`-Hölder on `closure Ω` with constant `K_G`, let
`f ∈ L^q(Ω)`, and let `u ∈ H¹₀(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G`, that is
`∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ`. Then `∇u` agrees almost
everywhere on `Ω` with a function that is `β`-Hölder on `closure Ω` with constant `C Q` and
bounded there by `C Q`, where `Q = (K_G + ‖f‖_{L^q(Ω)}) / λ + ‖u‖_{H¹(Ω)}`.

Compare `TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded`, whose constant depends
on `λ`, `Λ` and a bound for `K_a` separately. -/
theorem exists_holderOnWith_gradient_closure_of_isBounded_of_le_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : W1p0 volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2)
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        (W1p.gradient (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (Ω : Set _)] g ∧
        HolderOnWith (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam +
          ‖u‖)).toNNReal β g (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _),
          ‖g y‖ ≤ C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + ‖u‖) := by
  obtain ⟨C, hC, H⟩ :=
    exists_holderOnWith_gradient_closure_of_isBounded hβ hβ1 hβα hq hβq hΩ hchart 1 ratio M
  refine ⟨C, hC, fun {u a G f Ka KG lam Lam} hell hratio hKa hKaM hKG hf hu => ?_⟩
  obtain ⟨hell', hKa', hKaM', -, hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses (Γ := 0) hell hratio hKa hKaM (fun _ _ => by simp) hKG hf hu
  rw [smul_zero] at hu'
  obtain ⟨g, hg, hK, hM⟩ := H hell' hKa' hKaM' hKG' hf' hu'
  rw [hQ] at hK hM
  exact ⟨g, hg, hK, hM⟩

/-- **The global `C^{1,β}` estimate with boundary values, normalized by the ellipticity
constant.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,α}` boundary, given by rigid graph
charts at its frontier points as in
`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded_of_le_mul`, let `0 < β < 1` with
`β ≤ α`, let `2 ≤ q` with `β ≤ 1 - (n + 1) / q`, and fix `ratio` and `M`. There is a constant
`C`, depending only on `Ω`, its charts, `n`, `α`, `β`, `q`, `ratio` and `M`, with the following
property.

Let `u, g ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and let `u` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` weakly in
`Ω`, tested against test functions. Suppose that on `closure Ω` the coefficient `a` is uniformly
elliptic with constants `λ ≤ Λ ≤ ratio · λ` and `α`-Hölder with constant `K_a ≤ M λ`, `G` is
`α`-Hölder with constant `K_G`, and `∇g` agrees almost everywhere on `Ω` with a field `Dg` that is
`α`-Hölder with constant `K_g` and bounded by `M_g`; let `f ∈ L^q(Ω)`. Then `∇u` agrees almost
everywhere on `Ω` with a function that is `β`-Hölder on `closure Ω`, with Hölder constant and
supremum at most `C ((K_G + ‖f‖_{L^q(Ω)}) / λ + ‖u - g‖_{H¹(Ω)} + K_g + M_g)`.

Compare `TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule`, whose
constant depends on `λ`, `Λ` and a bound for `K_a` separately. -/
theorem exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_le_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      u - g ∈ w1p0Submodule volume Ω 2 →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam +
          ‖u - g‖ + Kg + Mg)).toNNReal β h (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _), ‖h y‖ ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + ‖u - g‖ + Kg +
            Mg) := by
  obtain ⟨C, hC, H⟩ := exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule hβ hβ1 hβα
    hq hβq hΩ hchart 1 ratio M
  refine ⟨C, hC, fun {u g a G Dg f Ka KG Kg Mg lam Lam} hell hratio hKa hKaM hKG hf hug hDg hDgK
    hDgM hu => ?_⟩
  obtain ⟨hell', hKa', hKaM', -, hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses (Γ := 0) hell hratio hKa hKaM (fun _ _ => by simp) hKG hf hu
  rw [smul_zero] at hu'
  obtain ⟨h, hh, hK, hM⟩ := H hell' hKa' hKaM' hKG' hf' hug hDg hDgK hDgM hu'
  rw [hQ] at hK hM
  exact ⟨h, hh, hK, hM⟩

/-- **The global `C^{1,β}` estimate with a zero-order term, normalized by the ellipticity
constant.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{1,α}` boundary, given by rigid graph
charts at its frontier points as in
`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded_of_le_mul`, let `0 < β < 1` with
`β ≤ α`, let `2 ≤ q` with `β ≤ 1 - (n + 1) / q`, and fix `ratio`, `M` and `Γ`. There is a
constant `C`, depending only on `Ω`, its charts, `n`, `α`, `β`, `q`, `ratio`, `M` and `Γ`, with
the following property.

Let `u, g ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and let `u` solve `-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f - div G` weakly
in `Ω`, tested against test functions. Suppose that on `closure Ω` the coefficient `a` is uniformly
elliptic with constants `λ ≤ Λ ≤ ratio · λ` and `α`-Hölder with constant `K_a ≤ M λ`, `G` is
`α`-Hölder with constant `K_G`, and `∇g` agrees almost everywhere on `Ω` with a field `Dg` that is
`α`-Hölder with constant `K_g` and bounded by `M_g`; let `c` be measurable with `|c| ≤ Γ λ` on `Ω`,
let `f ∈ L^q(Ω)`, and let `u` be essentially bounded. Then `∇u` agrees almost everywhere on `Ω`
with a function that is `β`-Hölder on `closure Ω`, with Hölder constant and supremum at most
`C ((K_G + ‖f‖_{L^q(Ω)}) / λ + ‖u - g‖_{H¹(Ω)} + K_g + M_g + ‖u‖_{L^∞(Ω)})`.

No sign condition on `c` is needed. Compare
`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass`, whose
constant depends on `λ`, `Λ`, a bound for `K_a` and a bound for `|c|` separately. -/
theorem exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass_of_le_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β)
    (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M Γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → AEStronglyMeasurable c (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), ‖c x‖ ≤ Γ * lam) → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      u - g ∈ w1p0Submodule volume Ω 2 →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _)) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam +
          ‖u - g‖ + Kg + Mg +
            (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal)).toNNReal β h
          (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _), ‖h y‖ ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + ‖u - g‖ + Kg +
            Mg + (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  obtain ⟨C, hC, H⟩ := exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass hβ
    hβ1 hβα hq hβq hΩ hchart 1 ratio M Γ
  refine ⟨C, hC, fun {u g a c f G Dg Ka KG Kg Mg lam Lam} hell hratio hKa hKaM hc hcΓ hKG hf hug
    hDg hDgK hDgM huinf hu => ?_⟩
  obtain ⟨hell', hKa', hKaM', hcΓ', hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses hell hratio hKa hKaM hcΓ hKG hf hu
  obtain ⟨h, hh, hK, hM⟩ :=
    H hell' hKa' hKaM' (hc.const_smul lam⁻¹) hcΓ' hKG' hf' hug hDg hDgK hDgM huinf hu'
  rw [hQ] at hK hM
  exact ⟨h, hh, hK, hM⟩

end PDE

end TauCeti
