/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.LowerRange

/-!
# Global `W^{1,p}` estimates on a `C¹` domain for VMO coefficients, normalized by `λ`

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`), and
let `a` be a measurable coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`,
neither symmetric nor continuous. The global gradient estimates for the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` in `Ω`, `u = 0` on `∂Ω`,

uniformly in the VMO modulus of `a`, are proved in
`TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.Regularity` for
`2 < p < ∞` and in
`TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.LowerRange` for
`1 < p ≤ 2`, with constants and a smallness threshold that depend on `λ` and `Λ` separately.
This file states them in normalized form: the constant `C` and the threshold `δ > 0` depend only on
`n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`, the smallness condition on the VMO
modulus of `a` at the scale `r₀` reads `η_a(r₀) ≤ λ δ`, and the datum is measured relative to `λ`:

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖G‖_{Lᵖ(Ω)} / λ`,

where the radius `R > 0` depends moreover on `Ω`. The factor `1 / λ` cannot be dropped:
for `a = λ I` the solution of `-λ Δu = -div G` is `λ⁻¹` times that of `-Δu = -div G`.

The equation is invariant under dividing `a` and `G` by `λ`. The coefficient field `a / λ` is
uniformly elliptic with constants `1` and `ratio`
(`TauCeti.PDE.UniformlyEllipticOn.inv_smul_of_le_mul`), and its VMO modulus is `η_a / λ`
(`TauCeti.vmoModulus_const_smul`), so each statement is the corresponding uniform estimate at the
ellipticity constants `1, ratio`, applied to `a / λ` and `G / λ`.

## Main declarations

* `TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph_of_le_mul`:
  global `W^{1,p}` regularity of `H¹₀` solutions for `2 < p < ∞`.
* `TauCeti.PDE.exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two_of_le_mul`:
  the estimate for `1 < p ≤ 2`, for `W^{1,p}_0` solutions tested against `H¹₀` functions whose
  gradient lies in the conjugate space `L^q`.
* In the `TauCeti.PDE` namespace,
  `exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_le_mul` and
  `exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_le_mul`: for
  `1 < p ≤ 2`, the estimate for solutions tested against `W^{1,q}_0(Ω)`, and existence of such a
  solution obeying it, for every datum in `Lᵖ`.

## References

* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm. Pure
  Appl. Math. **57** (2004), 1283–1310, Theorem 1.5.
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Unione Mat. Ital. Sez. B (8) **5** (2002), 487–509.
-/

public section

open MeasureTheory Metric Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- If the VMO modulus of the field of operators of a matrix field is at most `λ δ` at a radius,
then that of the field divided by `λ > 0` is at most `δ` there. -/
private theorem vmoModulus_toEuclideanCLM_inv_smul_le {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam δ r : ℝ} (hlam : 0 < lam)
    (h : vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r ≤
      ENNReal.ofReal (lam * δ)) :
    vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) ((lam⁻¹ • a) x)) volume r ≤ ENNReal.ofReal δ := by
  have hfun : (fun x => toEuclideanCLM (𝕜 := ℝ) ((lam⁻¹ • a) x)) =
      lam⁻¹ • fun x => toEuclideanCLM (𝕜 := ℝ) (a x) := by
    funext x
    simp only [Pi.smul_apply, map_smul]
  rw [hfun, vmoModulus_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le]
  calc ENNReal.ofReal lam⁻¹ * vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r
      ≤ ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (lam * δ) := by gcongr
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_mul (inv_pos.2 hlam).le, inv_mul_cancel_left₀ hlam.ne']

/-- Multiplying the coefficients and the datum of a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G`,
tested against test functions, by `c` gives a weak solution of the multiplied equation. -/
private theorem forall_energyFormH1_smul_eq {Ω : Opens E} {u : W1p volume Ω 2}
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {G : E → E}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) (c : ℝ) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (c • a) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪(c • G) x, ∇ (φ : E → ℝ) x⟫_ℝ := by
  have h := energyFormH1_smul_coefficients a 0 0 c u (W1p.ofTestFunctionₗ volume Ω 2 φ)
  rw [smul_zero, smul_zero] at h
  simp only [h, hu φ, Pi.smul_apply, real_inner_smul_left, integral_const_mul]

/-- Multiplying the coefficients and the datum of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`, tested against `H¹₀`
functions with gradient in `L^q`, by `c` gives a solution of the multiplied equation. -/
private theorem forall_integral_matrixBilinearForm_smul_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Opens E}
    {u : W1p0 volume Ω p} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
    (hu : ∀ v : W1p0 volume Ω 2,
      MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω) →
      ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω 2) x)
        (W1p.gradient (u : W1p volume Ω p) x) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) (c : ℝ)
    (v : W1p0 volume Ω 2) (hv : MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω)) :
    ∫ x in Ω, matrixBilinearForm ((c • a) x) (W1p.gradient (v : W1p volume Ω 2) x)
      (W1p.gradient (u : W1p volume Ω p) x) =
        -∫ x in Ω, ⟪(c • F) x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ := by
  simp only [Pi.smul_apply, matrixBilinearForm_smul_apply, real_inner_smul_left,
    integral_const_mul, hu v hv, mul_neg]

/-- Multiplying the coefficients and the datum of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`, tested against
`W^{1,q}_0(Ω)`, by `c` gives a solution of the multiplied equation. -/
private theorem forall_energyFormIntegral_smul_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {Ω : Opens E}
    {u : W1p0 volume Ω p} {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {F : E → E}
    (hu : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) (c : ℝ) (v : W1p0 volume Ω q) :
    energyFormIntegral (volume.restrict Ω) (c • a) 0 0
        (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪(c • F) x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ := by
  have h := energyFormIntegral_smul (volume.restrict (Ω : Set E)) a 0 0
    (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) c
  simp only [Pi.zero_apply, smul_zero, mul_zero] at h
  simp only [← Pi.smul_def, ← Pi.zero_def] at h
  simp only [h, hu v, Pi.smul_apply, real_inner_smul_left, integral_const_mul, mul_neg]

/-- **Global `W^{1,p}` regularity on a bounded `C¹` domain for coefficients of small VMO modulus,
normalized by the ellipticity constant.** Let `2 < p < ∞`. There are constants `C` and `δ > 0`,
depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`, with the following
property. Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`). Then there is a radius `R > 0` such that for every scale `r₀ > 0` and
every measurable coefficient matrix `a` on `ℝ^{n+1}`, uniformly elliptic with constants
`λ ≤ Λ ≤ ratio · λ`, neither symmetric nor continuous, whose operators `a(x)` have VMO modulus at
most `λ δ` at the scale `r₀`, every `u ∈ H¹₀(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = -div G` weakly in `Ω`, that
is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩` for every test function `φ`, with `G ∈ Lᵖ(Ω)`, has
`∇u ∈ Lᵖ(Ω)` and

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖G‖_{Lᵖ(Ω)} / λ`.

Compare `TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`,
whose constants depend on `λ` and `Λ` separately. -/
theorem exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph_of_le_mul
    {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ (u : W1p volume Ω 2) (G : E → E), u ∈ w1p0Submodule volume Ω 2 →
            (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
              ∫ x in Ω, ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ) →
            MemLp G p (volume.restrict Ω) →
            MemLp (W1p.gradient u) p (volume.restrict Ω) ∧
              eLpNorm (W1p.gradient u) p (volume.restrict Ω) ≤
                C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                  (ENNReal.ofReal lam⁻¹ * eLpNorm G p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph (n := n) hp hp_top
      1 ratio
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham hell hratio hη u G hu0 hu hG => ?_⟩
  have hlam := hell.pos
  -- The estimate at the ellipticity constants `1, ratio`, for `a / λ` and `G / λ`.
  have key := hest hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) u (lam⁻¹ • G) hu0
    (forall_energyFormH1_smul_eq hu lam⁻¹) (hG.const_smul lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le] at key

/-- **The global `W^{1,p}` estimate on a bounded `C¹` domain for coefficients of small VMO modulus,
`1 < p ≤ 2`, normalized by the ellipticity constant.** Let `1 < p ≤ 2` with conjugate exponent `q`.
There are constants `C` and `δ > 0`, depending only on `n`, `p` and a bound `ratio` for the
ellipticity ratio `Λ / λ`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be a bounded open set
with `C¹` graph boundary (`Set.HasC1GraphBoundary`). Then there is a radius `R > 0` such that for
every scale `r₀ > 0` and every measurable coefficient matrix `a` on `ℝ^{n+1}`, uniformly elliptic
with constants `λ ≤ Λ ≤ ratio · λ`, neither symmetric nor continuous, whose operators `a(x)` have
VMO modulus at most `λ δ` at the scale `r₀`, every `u ∈ W^{1,p}_0(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`
with `∇v ∈ L^q(Ω)` satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖F‖_{Lᵖ(Ω)} / λ`.

The datum `F` need not be square integrable. Compare
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two`, whose
constants depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two_of_le_mul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ (u : W1p0 volume Ω p) (F : E → E),
            (∀ v : W1p0 volume Ω 2,
              MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω) →
              ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω 2) x)
                (W1p.gradient (u : W1p volume Ω p) x) =
                  -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
            eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
              C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                (ENNReal.ofReal lam⁻¹ * eLpNorm F p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_eLpNorm_gradient_le_of_vmoModulus_le_of_contDiff_graph_of_le_two (n := n) (q := q) hp
      hp2 1 ratio
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham hell hratio hη u F hu => ?_⟩
  have hlam := hell.pos
  -- The estimate at the ellipticity constants `1, ratio`, for `a / λ` and `F / λ`.
  have key := hest hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) u (lam⁻¹ • F)
    (forall_integral_matrixBilinearForm_smul_eq hu lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le] at key

/-- **The global `W^{1,p}` estimate on a bounded `C¹` domain for coefficients of small VMO modulus,
`1 < p ≤ 2`, against `W^{1,q}_0` test functions, normalized by the ellipticity constant.** Let
`1 < p ≤ 2` with conjugate exponent `q`. There are constants `C` and `δ > 0`, depending only on
`n`, `p` and a bound `ratio` for the ellipticity ratio `Λ / λ`, with the following property. Let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`). Then there
is a radius `R > 0` such that for every scale `r₀ > 0` and every measurable coefficient matrix `a`
on `ℝ^{n+1}`, uniformly elliptic with constants `λ ≤ Λ ≤ ratio · λ`, whose operators `a(x)` have
VMO modulus at most `λ δ` at the scale `r₀`, every `u ∈ W^{1,p}_0(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`
satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖F‖_{Lᵖ(Ω)} / λ`.

Compare
`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_contDiff_graph`
in the `TauCeti.PDE` namespace, whose constants depend on `λ` and `Λ` separately. -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_le_mul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ (u : W1p0 volume Ω p) (F : E → E),
            (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
                (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
              -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) →
            eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
              C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                (ENNReal.ofReal lam⁻¹ * eLpNorm F p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_vmoModulus_le_of_contDiff_graph
      (n := n) (q := q) hp hp2 1 ratio
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hest⟩ := hunif hΩ hbdry
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham hell hratio hη u F hu => ?_⟩
  have hlam := hell.pos
  -- The estimate at the ellipticity constants `1, ratio`, for `a / λ` and `F / λ`.
  have key := hest hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) u (lam⁻¹ • F)
    (forall_energyFormIntegral_smul_eq hu lam⁻¹)
  rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le] at key

/-- **The Dirichlet problem on a bounded `C¹` domain with `Lᵖ` divergence data, `1 < p ≤ 2`,
normalized by the ellipticity constant.** Let `1 < p ≤ 2` with conjugate exponent `q`. There are
constants `C` and `δ > 0`, depending only on `n`, `p` and a bound `ratio` for the ellipticity ratio
`Λ / λ`, with the following property. Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph
boundary (`Set.HasC1GraphBoundary`). Then there is a radius `R > 0` such that for every scale
`r₀ > 0` and every measurable coefficient matrix `a` on `ℝ^{n+1}`, uniformly elliptic with constants
`λ ≤ Λ ≤ ratio · λ`, whose operators `a(x)` have VMO modulus at most `λ δ` at the scale `r₀`, and
every `F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need not be square integrable, the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ`
in `Ω`, `u = 0` on `∂Ω`, has a solution `u ∈ W^{1,p}_0(Ω)` in the sense that
`a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`, with

`‖∇u‖_{Lᵖ(Ω)} ≤ C (1 + (|Ω| / |B(0, min r₀ R)|)^(1/2)) ‖F‖_{Lᵖ(Ω)} / λ`.

Compare
`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph`
in the `TauCeti.PDE` namespace, whose constants depend on `λ` and `Λ` separately. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_le_mul
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    (ratio : ℝ) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Opens E}, Bornology.IsBounded (Ω : Set E) →
      (Ω : Set E).HasC1GraphBoundary → ∃ R : ℝ, 0 < R ∧
        ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ lam Lam : ℝ}, 0 < r₀ →
          AEStronglyMeasurable a volume → UniformlyEllipticOn univ a lam Lam →
          Lam ≤ ratio * lam →
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r₀ ≤
            ENNReal.ofReal (lam * δ) →
          ∀ F : E → E, MemLp F p (volume.restrict Ω) →
            ∃ u : W1p0 volume Ω p,
              (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
                  (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
                -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) ∧
              eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
                C * (1 + (volume (Ω : Set E) / volume (ball (0 : E) (min r₀ R))) ^ (2⁻¹ : ℝ)) *
                  (ENNReal.ofReal lam⁻¹ * eLpNorm F p (volume.restrict Ω)) := by
  obtain ⟨C, δ, hδ, hunif⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_le_of_vmoModulus_le_of_contDiff_graph
      (n := n) (q := q) hp hp2 1 ratio
  refine ⟨C, δ, hδ, fun {Ω} hΩ hbdry => ?_⟩
  obtain ⟨R, hR, hex⟩ := hunif hΩ hbdry
  refine ⟨R, hR, fun {a r₀ lam Lam} hr₀ ham hell hratio hη F hF => ?_⟩
  have hlam := hell.pos
  -- A solution for `a / λ` and `F / λ` at the ellipticity constants `1, ratio`.
  obtain ⟨u, hu, hle⟩ := hex hr₀ (ham.const_smul lam⁻¹) (hell.inv_smul_of_le_mul hratio)
    (vmoModulus_toEuclideanCLM_inv_smul_le hlam hη) (lam⁻¹ • F) (hF.const_smul lam⁻¹)
  refine ⟨u, fun v => ?_, ?_⟩
  · -- Multiplying back by `λ` recovers the equation for `a` and `F`.
    simpa only [smul_inv_smul₀ hlam.ne'] using forall_energyFormIntegral_smul_eq hu lam v
  · rwa [eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_pos.2 hlam).le] at hle

end PDE

end TauCeti
