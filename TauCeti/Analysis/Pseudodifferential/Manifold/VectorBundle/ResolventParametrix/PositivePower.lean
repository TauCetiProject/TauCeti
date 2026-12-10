/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev.DifferentialOperator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.NegativePower
import TauCeti.Analysis.Pseudodifferential.Composition.Classical
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev.Complexification

/-!
# The positive powers of an operator of Laplace type on a vector bundle

Let `V` be a real vector bundle over a compact manifold `M` modelled on `ℝⁿ`, with a smooth
Riemannian metric `g`, and let `P : Γ(V) → Γ(V)` be a real differential operator of order at most
`2` whose geometric principal symbol is a negative scalar at every nonzero covector, such as an
operator of Laplace type `1 + ∇*∇`. It acts on the sections of the complexification `ℂ ⊗ V` by
complexification. Give the fibres of `ℂ ⊗ V` the Hermitian metric of the complexification of `g`,
let `μ` be a finite measure on `M` with a smooth positive density, and let `A` be the realization of
`P` in `L²(ℂ ⊗ V, μ)` with domain `H²(M; ℂ ⊗ V)` (`TauCeti.sectionChartSobolevRealization`),
assumed self-adjoint, strictly positive and with compact resolvent. For every real `σ ≥ 0` this file
shows that the positive power `A^σ`, whose domain contains `H^{2 σ}(M; ℂ ⊗ V)`, is patched from
classical pseudodifferential operators of order `2 σ` in the charts, with principal symbols the
powers `q ^ σ` of the principal symbol of `P`, modulo an operator mapping `H^{2 σ}(M; ℂ ⊗ V)` into
every `H^{2 s}(M; ℂ ⊗ V)`
(`TauCeti.exists_posPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`):

`A^σ = ∑ᵢ θᵢ Op(dᵢ) φᵢ - S` on `H^{2 σ}(M; ℂ ⊗ V)`.

It is the bundle form of
`TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub` for
functions, and it follows that proof. Write `σ = τ + k` with `0 ≤ τ < 1` and `k` a natural number.

**The powers `0 < σ < 1`.** By
`TauCeti.exists_negPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`,
`A^{-(1 - σ)} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S'` with classical matrix symbols `cᵢ` of order `-2 (1 - σ)` and
principal symbols `ψᵢ q ^ (-(1 - σ))`, vanishing outside the supports of cutoffs `ψᵢ` on which
`θᵢ = 1`. Since `A^σ = A A^{-(1 - σ)}` (`LinearPMap.posPow_apply_eq_apply_negPow`), it remains to
apply `P` to these chart quantizations.

**The power `0`.** `A^0` is the identity, and so is the chart quantization `∑ᵢ θᵢ Op(ψᵢ) φᵢ` of the
symbols `ψᵢ(x) • id` of order `0`
(`TauCeti.sectionChartSobolevQuantization_map_eq_sectionChartSobolevInclusion`).

**From `σ` to `σ + 1`.** On `H^{2 (σ + 1)}(M; ℂ ⊗ V)`, `A^σ = ∑ᵢ θᵢ Op(dᵢ) φᵢ - S` takes values in
`H²(M; ℂ ⊗ V)`, the domain of `A`, and `A^{σ + 1} = A A^σ`
(`LinearPMap.posPow_add_one_apply_eq_apply_posPow`). So again it remains to apply `P`.

**Composing with `P` in a chart.** Near the support of `ψᵢ`, `P` reads in the chart `eᵢ` and the
frame `tᵢ` as the differential operator on `ℝⁿ` with matrix symbol `p'ᵢ`, a polynomial of degree `2`
in the frequency whose summands of order `2` make up `qᵢ • id`. For a symbol `cᵢ` vanishing outside
the support of `ψᵢ`, `P ∘ ∑ᵢ θᵢ Op(cᵢ) φᵢ` is the chart quantization of the compositions `p'ᵢ # cᵢ`
(`TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevQuantization`). If `cᵢ` is classical
of order `a` with principal symbol `ψᵢ qᵢ ^ r • id`, these are classical of order `a + 2`, with
principal symbol `qᵢ ψᵢ qᵢ ^ r • id = ψᵢ qᵢ ^ (r + 1) • id`
(`TauCeti.ClassicalSymbol.principal_sharp`).
The two steps that use the realization `A` hold for any classical pseudodifferential operator of
order `2` on a Hermitian bundle whose realization is self-adjoint, strictly positive and has compact
resolvent; they are proved in that generality.

## Main results

* `TauCeti.exists_posPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`: for
  every `σ ≥ 0`, the positive power `A^σ` of an operator of Laplace type on a vector bundle is, on
  `H^{2 σ}(M; ℂ ⊗ V)`, the chart quantization of classical matrix symbols of order `2 σ` with
  principal symbol `ψᵢ qᵢ ^ σ • id`, modulo an operator mapping `H^{2 σ}(M; ℂ ⊗ V)` into every
  `H^{2 s}(M; ℂ ⊗ V)`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers and their symbols).
-/

public section

noncomputable section

open Bundle Filter Finset Set TopologicalSpace OpenPartialHomeomorph MeasureTheory TauCeti
open scoped ContDiff Manifold Topology NNReal Distributions SchwartzMap TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F)
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2}

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr
    b.complexification.equivFunL.symm b.complexification.equivFunL.symm :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

namespace TauCeti

/-! ### The symbols of the positive powers in a chart -/

section Symbol

variable {κ' : Type*} {k' : κ' → ℕ} {s' : Finset κ'} {v' : ∀ α, Fin (k' α) → CoordinateSpace n}
  {b' : κ' → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ)} (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α))
  (hk' : ∀ α ∈ s', k' α ≤ 2)

omit [DecidableEq ι] in
/-- **In one chart.** Let `p'` be the classical matrix symbol of a differential operator of order at
most `2` on `ℝⁿ` whose summands of order `2` make up `q • id`, with `q (x, ξ) > 0` for `ξ ≠ 0`, and
let `c` be a classical matrix symbol of order `a`, vanishing at the positions outside the support of
`ψ`, with principal symbol `ψ(x) q(x, ξ) ^ r • id` at nonzero frequencies. Then the composition
`p' # c` is a classical symbol `d` of order `a + 2`, vanishing at the positions outside the support
of `ψ`, with principal symbol `ψ(x) q(x, ξ) ^ (r + 1) • id` at nonzero frequencies. -/
private theorem exists_classicalSymbol_coefficient_eq_sharp
    {q : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ x ξ, ξ ≠ 0 → 0 < q (x, ξ))
    (hpq : ∀ x ξ, differentialSymbol {α ∈ s' | k' α = 2} v' b' (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ))
    {ψ : CoordinateSpace n → ℝ} {a m r r' : ℝ} (ham : 2 + a = m) (hr : r + 1 = r')
    (c : ClassicalSymbol n (ι → ℂ) (ι → ℂ) a) (hc : c.toSymbol.HasCompactSpatialSupport)
    (hcψ : ∀ x ∉ tsupport ψ, ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0)
    (hprin : ∀ x ξ, ξ ≠ 0 → c.principal.coefficient (x, ξ) =
      (ψ x * q (x, ξ) ^ r) • ContinuousLinearMap.id ℂ (ι → ℂ)) :
    ∃ d : ClassicalSymbol n (ι → ℂ) (ι → ℂ) m,
      (∀ p, d.toSymbol.coefficient p = ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb'
        hk').toSymbol.sharp c.toSymbol hc).coefficient p) ∧
      (∀ x ∉ tsupport ψ, ∀ ξ, d.toSymbol.coefficient (x, ξ) = 0) ∧
      (∀ x ξ, ξ ≠ 0 → d.principal.coefficient (x, ξ) =
        (ψ x * q (x, ξ) ^ r') • ContinuousLinearMap.id ℂ (ι → ℂ)) := by
  have hord : ((2 : ℕ) : ℝ) + a = m - ((0 : ℕ) : ℝ) := by
    push_cast
    linarith
  refine ⟨ClassicalSymbol.inclusion 0 hord
    ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb' hk').sharp c hc), fun p ↦ by simp,
    fun x hx ξ ↦ ?_, fun x ξ hξ0 ↦ ?_⟩
  · simp only [ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
      ClassicalSymbol.toSymbol_sharp]
    exact ClassicalSymbol.coefficient_ofDifferentialSymbol_sharp_eq_zero_of_notMem hb' hk' hc
      (isClosed_tsupport ψ) hcψ hx ξ
  · -- The principal symbol is `q · ψ q ^ r = ψ q ^ (r + 1)`.
    have hpow : q (x, ξ) * q (x, ξ) ^ r = q (x, ξ) ^ r' := by
      rw [← hr, Real.rpow_add (hq x ξ hξ0), Real.rpow_one, mul_comm]
    simp only [ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_inclusion_zero,
      HomogeneousSymbol.coefficient_castDegree]
    rw [← ClassicalSymbol.coefficient_principal, ClassicalSymbol.principal_sharp,
      HomogeneousSymbol.coefficient_comp,
      ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ0, hpq,
      hprin x ξ hξ0, ← hpow]
    ext1 z
    funext j
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring

end Symbol

/-! ### Applying the realization after a positive power -/

section Abstract

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {E : M → Type*} [TopologicalSpace (TotalSpace W E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle W E] [VectorBundle ℝ W E] [VectorBundle ℂ W E]
  [ContMDiffVectorBundle ∞ W E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W E]
  {ν ν' : Type*} [Fintype ν] [Fintype ν'] {e₁ : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₁ : ∀ i, e₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₁ : ∀ i, 𝓓(⟨(e₁ i).target, (e₁ i).open_target⟩, ℝ)}
  {t₁ : ν → Trivialization W (π W E)} [∀ i, MemTrivializationAtlas (t₁ i)]
  {ρ₁ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t₁ i).baseSet}
  {b₁ : Module.Basis ν' ℂ W}
  {hφ₁ : ∀ x, ∑ i, (e₁ i).cutoffPullback (he₁ i) (φ₁ i) 1 x = 1}
  {hρ₁φ₁ : ∀ i, ∀ y ∈ tsupport (φ₁ i), ρ₁ i ((e₁ i).symm y) = 1}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, E⟯}

/-- The realization of `Q` in `L²(E, μ)`, with domain `H²(M; E)`. -/
local notation "𝒜₁" => sectionChartSobolevRealization hμ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ he₁ φ₁ t₁
  ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ Q (zero_le_two : (0 : ℝ) ≤ 2)

/-- The Sobolev space `H^r(M; E)`. -/
local notation "ℋ[" r "]" => sectionChartSobolevSpace he₁ φ₁ t₁ ρ₁ hρ₁ b₁ r

/-- The inclusion of Sobolev spaces of `E` for the inequality of orders `h`. -/
local notation "ℐ[" h "]" => sectionChartSobolevInclusion he₁ φ₁ t₁ ρ₁ hρ₁ b₁ h

/-- The inclusion `H^r(M; E) ⊆ L²(E, μ)` for `h : 0 ≤ r`. -/
local notation "𝒥[" h "]" => sectionChartSobolevToLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁ hρ₁φ₁ h

/-- The extension `H^s(M; E) → H^q(M; E)` of `Q`. -/
local notation "𝒫[" s ", " q "]" => sectionChartSobolevExtension he₁ φ₁ t₁ ρ₁ hρ₁ b₁ he₁ φ₁ t₁ ρ₁
  hρ₁ b₁ Q s q

/-- **Applying the realization to a difference.** Let `w ∈ H^r(M; E)` and `v ∈ H^s(M; E)`, with
`r, s ≥ 2`, and suppose that the extension `H² → H⁰` of `Q` sends `w` to `u ∈ H^q(M; E)`. Then the
element `w - v` of `H²(M; E)` lies in the domain of the realization `A` of `Q`, and
`A (w - v) = u - Q v`, with the extension `Q : H^s(M; E) → H^{q'}(M; E)`, `q' ≤ s - 2`. -/
private theorem sectionChartSobolevRealization_sub_eq
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 2) {r s q q' : ℝ} (hr : 2 ≤ r)
    (hs : 2 ≤ s) (hq : 0 ≤ q) (hq' : 0 ≤ q') (hqs : q' ≤ s - 2) {w : ℋ[r]} {u : ℋ[q]}
    (hw : 𝒫[2, 0] (ℐ[hr] w) = ℐ[hq] u) (v : ℋ[s]) {f : (𝒜₁).domain}
    (hf : 𝒥[zero_le_two] (ℐ[hr] w - ℐ[hs] v) = f) :
    𝒜₁ f = 𝒥[hq] u - 𝒥[hq'] (𝒫[s, q'] v) := by
  have hv := DFunLike.congr_fun
    (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (he' := he₁) (φ := φ₁)
      (t' := t₁) (hχ := hρ₁) (b' := b₁) hQ hφ₁ hρ₁φ₁ hs hq' (by norm_num) hqs) v
  simp only [ContinuousLinearMap.comp_apply] at hv
  rw [sectionChartSobolevRealization_apply hμ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁
    hρ₁φ₁ Q zero_le_two hf, map_sub, map_sub, hw, hv, sectionChartSobolevToLpSection_apply,
    sectionChartSobolevToLpSection_apply]

/-- **From the negative to the positive power.** Let `σ ≤ 1`, and suppose that
`A^{-(1 - σ)} = T - S` on `L²(E, μ) = H⁰(M; E)`, for operators `T : H⁰(M; E) → H^{-a}(M; E)` and
`S : L²(E, μ) → H^s(M; E)`, `s ≥ 2`. Let `T₁ : H^r(M; E) → H^{r - a}(M; E)`, `r - a ≥ 2`, agree with
`T` on `H^r(M; E)`, and let `Q T₁ = U` for an operator `U : H^r(M; E) → H^q(M; E)`. Then every
`x ∈ H^r(M; E)` lies in the domain of `A^σ`, and `A^σ x = U x - Q S x`: indeed `A^{-(1 - σ)} x`
is `T₁ x - S x ∈ H²(M; E)`, and `A^σ = A A^{-(1 - σ)}`. -/
private theorem exists_posPow_eq_sub_of_negPow_eq_sub
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 2) (hA : IsSelfAdjoint 𝒜₁)
    (h : (𝒜₁).HasCompactResolvent)
    (hpos : ∀ u : (𝒜₁).domain, 0 ≤ RCLike.re (inner ℂ (𝒜₁ u) (u : LpSection ℂ W E 2 μ)))
    (hker : (𝒜₁).ker = ⊥) {σ : ℝ≥0} (hσ1 : σ ≤ 1) {a r q s q' : ℝ} (ha : 0 ≤ 0 - a)
    (hr : 0 ≤ r) (hra : 2 ≤ r - a) (hq : 0 ≤ q) (hs : 2 ≤ s) (hq' : 0 ≤ q') (hqs : q' ≤ s - 2)
    {T : ℋ[0] →L[ℂ] ℋ[0 - a]} {T₁ : ℋ[r] →L[ℂ] ℋ[r - a]} {U : ℋ[r] →L[ℂ] ℋ[q]}
    {S : LpSection ℂ W E 2 μ →L[ℂ] ℋ[s]}
    (hS : (𝒜₁).negPow hA h (1 - σ) =
      𝒥[ha] ∘L T ∘L ((sectionChartSobolevSpaceZeroEquivLpSection μ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hμ hφ₁
        hρ₁φ₁).symm : LpSection ℂ W E 2 μ →L[ℂ] ℋ[0]) - 𝒥[(by linarith)] ∘L S)
    (hT₁ : T ∘L ℐ[hr] = ℐ[(by linarith : 0 - a ≤ r - a)] ∘L T₁)
    (hU : 𝒫[2, 0] ∘L ℐ[hra] ∘L T₁ = ℐ[hq] ∘L U) (x : ℋ[r]) :
    ∃ hx : 𝒥[hr] x ∈ ((𝒜₁).posPow hA h σ).domain,
      (𝒜₁).posPow hA h σ ⟨_, hx⟩ = 𝒥[hq] (U x) - 𝒥[hq'] (𝒫[s, q'] (S (𝒥[hr] x))) := by
  -- `A^{-(1 - σ)} x` is the image of `y = T₁ x - S x ∈ H²(M; E)`.
  have hT := DFunLike.congr_fun hT₁ x
  simp only [ContinuousLinearMap.comp_apply] at hT
  have hy : 𝒥[zero_le_two] (ℐ[hra] (T₁ x) - ℐ[hs] (S (𝒥[hr] x))) =
      (𝒜₁).negPow hA h (1 - σ) (𝒥[hr] x) := by
    rw [hS]
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, map_sub,
      sectionChartSobolevToLpSection_sectionChartSobolevInclusion]
    rw [sectionChartSobolevToLpSection_apply _ _ _ _ _ _ _ _ _ hr x,
      ContinuousLinearEquiv.symm_apply_apply, hT,
      sectionChartSobolevToLpSection_sectionChartSobolevInclusion]
  have hdom := hy ▸ sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he₁
    φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ Q zero_le_two _
  -- So `A^σ x = A A^{-(1 - σ)} x = U x - Q S x`.
  obtain ⟨hx, hpow⟩ := LinearPMap.posPow_apply_eq_apply_negPow hpos hker hσ1 hdom
  have hUx := DFunLike.congr_fun hU x
  simp only [ContinuousLinearMap.comp_apply] at hUx
  exact ⟨hx, hpow.trans (sectionChartSobolevRealization_sub_eq hQ hra hs hq hq' hqs hUx _ hy)⟩

/-- **From `σ` to `σ + 1`.** Suppose that every `x ∈ H^{r₀}(M; E)` lies in the domain of `A^σ`, with
`A^σ x = T x - S x` for operators `T : H^{r₀}(M; E) → H^{q₀}(M; E)` and
`S : L²(E, μ) → H^s(M; E)`, `s ≥ 2`. Let `T₁ : H^r(M; E) → H^{r₁}(M; E)`, `r ≥ r₀` and `r₁ ≥ 2`,
agree with `T` on `H^r(M; E)`, and let `Q T₁ = U` for an operator `U : H^r(M; E) → H^q(M; E)`.
Then every `x ∈ H^r(M; E)` lies in the domain of `A^{σ + 1}`, and `A^{σ + 1} x = U x - Q S x`:
indeed `A^σ x = T₁ x - S x ∈ H²(M; E)`, and `A^{σ + 1} = A A^σ`. -/
private theorem exists_posPow_add_one_eq_sub
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 2) {hA : IsSelfAdjoint 𝒜₁}
    {h : (𝒜₁).HasCompactResolvent}
    (hpos : ∀ u : (𝒜₁).domain, 0 ≤ RCLike.re (inner ℂ (𝒜₁ u) (u : LpSection ℂ W E 2 μ)))
    (hker : (𝒜₁).ker = ⊥) {σ : ℝ≥0} {r₀ q₀ r r₁ q s q' : ℝ} (hr₀ : 0 ≤ r₀) (hq₀ : 0 ≤ q₀)
    (hr : r₀ ≤ r) (hqr : q₀ ≤ r₁) (hr₁ : 2 ≤ r₁) (hq : 0 ≤ q) (hs : 2 ≤ s) (hq' : 0 ≤ q')
    (hqs : q' ≤ s - 2) {T : ℋ[r₀] →L[ℂ] ℋ[q₀]} {T₁ : ℋ[r] →L[ℂ] ℋ[r₁]} {U : ℋ[r] →L[ℂ] ℋ[q]}
    {S : LpSection ℂ W E 2 μ →L[ℂ] ℋ[s]}
    (hS : ∀ x : ℋ[r₀], ∃ hx : 𝒥[hr₀] x ∈ ((𝒜₁).posPow hA h σ).domain,
      (𝒜₁).posPow hA h σ ⟨_, hx⟩ = 𝒥[hq₀] (T x) - 𝒥[(by linarith)] (S (𝒥[hr₀] x)))
    (hT₁ : T ∘L ℐ[hr] = ℐ[hqr] ∘L T₁) (hU : 𝒫[2, 0] ∘L ℐ[hr₁] ∘L T₁ = ℐ[hq] ∘L U)
    (x : ℋ[r]) :
    ∃ hx : 𝒥[hr₀.trans hr] x ∈ ((𝒜₁).posPow hA h (σ + 1)).domain,
      (𝒜₁).posPow hA h (σ + 1) ⟨_, hx⟩ =
        𝒥[hq] (U x) - 𝒥[hq'] (𝒫[s, q'] (S (𝒥[hr₀.trans hr] x))) := by
  rw [← sectionChartSobolevToLpSection_sectionChartSobolevInclusion _ _ _ _ _ _ _ _ _ hr₀ hr x]
  -- On `H^r(M; E) ⊆ H^{r₀}(M; E)`, `A^σ x` is the image of `y = T₁ x - S x ∈ H²(M; E)`.
  obtain ⟨hx, hσx⟩ := hS (ℐ[hr] x)
  have hT := DFunLike.congr_fun hT₁ x
  simp only [ContinuousLinearMap.comp_apply] at hT
  have hy : 𝒥[zero_le_two] (ℐ[hr₁] (T₁ x) - ℐ[hs] (S (𝒥[hr₀] (ℐ[hr] x)))) =
      (𝒜₁).posPow hA h σ ⟨_, hx⟩ := by
    rw [hσx, hT]
    simp only [map_sub, sectionChartSobolevToLpSection_sectionChartSobolevInclusion]
  have hdom := hy ▸ sectionChartSobolevToLpSection_mem_domain_sectionChartSobolevRealization hμ he₁
    φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ he₁ φ₁ t₁ ρ₁ hρ₁ b₁ hφ₁ hρ₁φ₁ Q zero_le_two _
  -- So `A^{σ + 1} x = A A^σ x = U x - Q S x`.
  obtain ⟨hx', hpow⟩ := LinearPMap.posPow_add_one_apply_eq_apply_posPow hpos hker σ ⟨_, hx⟩ hdom
  have hUx := DFunLike.congr_fun hU x
  simp only [ContinuousLinearMap.comp_apply] at hUx
  exact ⟨hx', hpow.trans (sectionChartSobolevRealization_sub_eq hQ hr₁ hs hq hq' hqs hUx _ hy)⟩

/-- **The power `0`.** `A^0` is the identity: if `T : H^r(M; E) → H^q(M; E)` is the inclusion, then
every `x ∈ H^r(M; E)` lies in the domain of `A^0`, and `A^0 x = T x`. -/
private theorem exists_posPow_zero_eq_sub {hA : IsSelfAdjoint 𝒜₁} {h : (𝒜₁).HasCompactResolvent}
    (hpos : ∀ u : (𝒜₁).domain, 0 ≤ RCLike.re (inner ℂ (𝒜₁ u) (u : LpSection ℂ W E 2 μ)))
    (hker : (𝒜₁).ker = ⊥) {r q s : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hs : 0 ≤ s) (hqr : q ≤ r)
    {T : ℋ[r] →L[ℂ] ℋ[q]} (hT : T = ℐ[hqr]) (x : ℋ[r]) :
    ∃ hx : 𝒥[hr] x ∈ ((𝒜₁).posPow hA h 0).domain,
      (𝒜₁).posPow hA h 0 ⟨_, hx⟩ =
        𝒥[hq] (T x) - 𝒥[hs] ((0 : LpSection ℂ W E 2 μ →L[ℂ] ℋ[s]) (𝒥[hr] x)) := by
  -- `A^{-0} = 1`, so `A^0` is the identity.
  obtain ⟨hx, hpow⟩ := LinearPMap.posPow_apply_of_negPow_apply_eq (hA := hA) (h := h) (s := 0)
    hpos hker (f := 𝒥[hr] x) (by rw [LinearPMap.negPow_zero hpos, one_apply_eq_self])
  refine ⟨hx, hpow.trans ?_⟩
  rw [hT, zero_apply, map_zero, sub_zero,
    sectionChartSobolevToLpSection_sectionChartSobolevInclusion]

end Abstract

/-! ### The positive powers on a vector bundle -/

section Realization

variable {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
  (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : γ → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  {ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- The Sobolev space `H^r(M; ℂ ⊗ V)`. -/
local notation "ℋ[" r "]" => sectionChartSobolevSpace he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification r

/-- The inclusion of Sobolev spaces of `ℂ ⊗ V` for the inequality of orders `h`. -/
local notation "ℐ[" h "]" => sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification h

/-- The extension `H^s(M; ℂ ⊗ V) → H^q(M; ℂ ⊗ V)` of the complexification of `P`. -/
local notation "𝒫[" s ", " q "]" => sectionChartSobolevExtension he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
  he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification (ContMDiffSection.complexifyLinearMap P.val) s q

/-- The chart quantization `H^r(M; ℂ ⊗ V) → H^{r - m}(M; ℂ ⊗ V)` of symbols `cᵢ` of order `m` on
`F_ℂ`, through the cutoffs `θᵢ`, `φᵢ` in the charts `eᵢ` and the complexified frames `tᵢ`. -/
local notation "𝒬[" c ", " hc ", " r "]" => sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀
  b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ φ
  (fun i ↦ Trivialization.complexification (t i)) ρ
  (Trivialization.subset_baseSet_complexification t hρ)
  (fun i ↦ Trivialization.complexification (t i)) ρ
  (Trivialization.subset_baseSet_complexification t hρ) c hc r

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- If `ψ = 1` near the support of `φ` and `θ = 1` on the support of `ψ`, then the support of `φ`
lies in that of `θ`, on which `θ = 1`. -/
private theorem mem_tsupport_and_eq_one_of_mem_tsupport {φ ψ θ : CoordinateSpace n → ℝ}
    (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1) (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    {y : CoordinateSpace n} (hy : y ∈ tsupport φ) : y ∈ tsupport θ ∧ θ y = 1 := by
  have hψy : ψ y = 1 := hφψ.self_of_nhdsSet y hy
  have hθy : θ y = 1 :=
    hθψ y (subset_tsupport _ (by rw [Function.mem_support, hψy]; exact one_ne_zero))
  exact ⟨subset_tsupport _ (by rw [Function.mem_support, hθy]; exact one_ne_zero), hθy⟩

include hφ₀ hρ₀φ₀ in
/-- **`P` after a chart quantization, with the symbols of the compositions.** Let `cᵢ` be matrix
symbols of order `a`, vanishing outside the supports of the `ψᵢ`, and `dᵢ` symbols of order
`m' ≥ a + 2` with the coefficients of the compositions `p'ᵢ # cᵢ`. For `r - a ≥ 2` and `r ≥ m'`,
the extension `H²(M; ℂ ⊗ V) → H⁰(M; ℂ ⊗ V)` of `P`, after the chart quantization of the `cᵢ` on
`H^r(M; ℂ ⊗ V)`, is the chart quantization of the `dᵢ`. -/
private theorem sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_eq
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1)
    (hρφ : ∀ i, ∀ y ∈ tsupport (φ i), ρ i ((e i).symm y) = 1)
    {κ' : Type*} {k' : γ → κ' → ℕ} {s' : γ → Finset κ'}
    {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
    {b' : γ → κ' → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ)}
    (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
      differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2
            P).toSymbol.coefficient (x, ξ))
    {a m' r : ℝ} (ham : 2 + a ≤ m') (hra : 2 ≤ r - a) (hrm : 0 ≤ r - m')
    {c : γ → Symbol n (ι → ℂ) (ι → ℂ) a} (hc : ∀ i, (c i).HasCompactSpatialSupport)
    (hcψ : ∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).coefficient (x, ξ) = 0)
    {d : γ → Symbol n (ι → ℂ) (ι → ℂ) m'} (hd : ∀ i, ((d i).map Φ).HasCompactSpatialSupport)
    (hdc : ∀ i p, (d i).coefficient p = ((ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i)
      (b' i) (hb' i) (hk' i)).toSymbol.sharp (c i) (hc i)).coefficient p) :
    𝒫[2, 0] ∘L ℐ[hra] ∘L 𝒬[fun i ↦ (c i).map Φ, fun i ↦ (hc i).map Φ, r] =
      ℐ[hrm] ∘L 𝒬[fun i ↦ (d i).map Φ, hd, r] := by
  -- `P ∘ ∑ᵢ θᵢ Op(cᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # cᵢ) φᵢ`, and `p'ᵢ # cᵢ` is `dᵢ` of a larger order.
  have hPQ := sectionChartSobolevExtension_comp_sectionChartSobolevQuantization b he₀ hρ₀ he ht hρ
    hφ₀ hρ₀φ₀ hθψ hρθ hρφ hb' hk' heq hc hcψ (r := r) hra (q := 0) (by norm_num)
  have hT (i : γ) := ClassicalSymbol.hasCompactSpatialSupport_ofDifferentialSymbol_sharp
    (v := v' i) (hb' i) (hk' i) (hc i) (ψ i).hasCompactSupport.isCompact (hcψ i)
  have ham' : ((2 : ℕ) : ℝ) + a ≤ m' := by
    push_cast
    exact ham
  have hsum : (fun i ↦ Symbol.inclusion ham' (((ClassicalSymbol.ofDifferentialSymbol 2 (s' i)
      (v' i) (b' i) (hb' i) (hk' i)).toSymbol.sharp (c i) (hc i)).map Φ)) =
      fun i ↦ (d i).map Φ :=
    funext fun i ↦ Symbol.ext (funext fun p ↦ by
      simp only [Symbol.coefficient_inclusion, Symbol.coefficient_map, hdc])
  have hQd := sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀
    b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ φ
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ) ham'
    _ (fun i ↦ (hT i).map Φ) (fun i ↦ (congrFun hsum i).symm ▸ hd i) r
  simp only [hsum] at hQd
  rw [hPQ, ← sectionChartSobolevInclusion_comp_sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀
    b.complexification (sub_le_sub_left ham' r) hrm, ContinuousLinearMap.comp_assoc, hQd]

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)

-- The Hermitian metric of `ℂ ⊗ V` from `g`, the real structures `NormedSpace.complexToReal` on its
-- fibres and model fibre with the real and smooth vector bundle structures for them, and the
-- continuity of its fibre norm, installed in the statements and proofs below, as for the negative
-- powers (in the namespace `TauCeti`,
-- `exists_negPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub`).
local macro "withComplexifiedMetric " F:term:max V:term:max n:term:max g:term:max " in "
    t:term : term =>
  `(letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] $V x) := ($g).complexificationNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (ℂ ⊗[ℝ] $V x) := ($g).complexificationInnerProductSpace
    letI : ∀ x, Module ℝ (ℂ ⊗[ℝ] $V x) := fun _ ↦ NormedSpace.complexToReal.toModule
    letI : NormedSpace ℝ (Complexification $F) := NormedSpace.complexToReal
    letI : VectorBundle ℝ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) :=
      instVectorBundleRealComplexification $F $V
    letI : ContMDiffVectorBundle ∞ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x)
        𝓘(ℝ, CoordinateSpace $n) :=
      instContMDiffVectorBundleComplexification
    haveI := ($g).continuousFiberNorm_complexification
    $t)

/-- The realization of the complexification of `P` in `L²(ℂ ⊗ V, μ)`, with domain `H²(M; ℂ ⊗ V)`
read through the chart and frame data `e₀`, `φ₀`, `t₀`, `ρ₀` and the complexified basis `b_ℂ`. -/
local notation "𝒜" => sectionChartSobolevRealization hμ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀
  hρ₀φ₀ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hφ₀ hρ₀φ₀ (ContMDiffSection.complexifyLinearMap P.val)
  (zero_le_two : (0 : ℝ) ≤ 2)

/-- The space `L²(ℂ ⊗ V, μ)`. -/
local notation "ℒ²" => LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ

/-- The inclusion `H^r(M; ℂ ⊗ V) ⊆ L²(ℂ ⊗ V, μ)` for `h : 0 ≤ r`. -/
local notation "𝒥[" h "]" => sectionChartSobolevToLpSection μ he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
  hμ hφ₀ hρ₀φ₀ h

variable (P φ ψ θ) in
/-- The conclusion of
`TauCeti.exists_posPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub` for the
power `σ`: if the realization `A` is self-adjoint, strictly positive and has compact resolvent,
then there are chart symbols `p'ᵢ` of `P` with principal symbols `qᵢ • id`, `qᵢ(x, ξ) ≥ μ' ‖ξ‖²`,
and classical matrix symbols `dᵢ` of order `2 σ`, vanishing outside the supports of the `ψᵢ`, with
principal symbols `ψᵢ(x) qᵢ(x, ξ) ^ σ • id` at nonzero frequencies, such that for every `s ≥ 0`
there is a bounded operator `S : L²(ℂ ⊗ V, μ) → H^{2 s}(M; ℂ ⊗ V)` with
`A^σ x = ∑ᵢ θᵢ Op(dᵢ) φᵢ x - S x` for every `x ∈ H^{2 σ}(M; ℂ ⊗ V)`. -/
private def PosPowChartQuantization (σ : ℝ≥0) : Prop :=
  withComplexifiedMetric F V n g in
  ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
    (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : ℒ²)))
    (_ : (𝒜).ker = ⊥),
  ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : γ → (Fin n → ℕ) ⊕ Fin n → ℕ)
    (s' : γ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
    (b' : γ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
    (_ : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (_ : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
    (q : γ → CoordinateSpace n × CoordinateSpace n → ℝ),
    (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
    (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
      (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
    (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
        (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
          (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
        ).toSymbol.coefficient (x, ξ)) ∧
    ∃ (d : γ → ClassicalSymbol n (ι → ℂ) (ι → ℂ) (2 * σ))
      (hd : ∀ i, ((d i).toSymbol.map Φ).HasCompactSpatialSupport),
      (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (d i).toSymbol.coefficient (x, ξ) = 0) ∧
      (∀ i x ξ, ξ ≠ 0 → (d i).principal.coefficient (x, ξ) =
        (ψ i x * q i (x, ξ) ^ (σ : ℝ)) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      ∀ s : ℝ≥0, ∃ S : ℒ² →L[ℂ] ℋ[s * 2], ∀ x : ℋ[2 * σ],
        ∃ hx : 𝒥[(by positivity)] x ∈ ((𝒜).posPow hA h σ).domain,
          (𝒜).posPow hA h σ ⟨_, hx⟩ =
            𝒥[(sub_self _).ge] (𝒬[fun i ↦ (d i).toSymbol.map Φ, hd, 2 * σ] x) -
              𝒥[(by positivity)] (S (𝒥[(by positivity)] x))

/-- **The powers `0 < σ < 1`.** -/
private theorem posPowChartQuantization_of_lt_one
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {σ : ℝ≥0} (hσ : 0 < σ)
    (hσ1 : σ < 1) :
    PosPowChartQuantization b P he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ φ ψ θ hμ g σ := by
  intro hA h hpos hker
  have hσ0' : 0 < (1 - σ : ℝ≥0) := tsub_pos_of_lt hσ1
  have hσ1' : (1 - σ : ℝ≥0) < 1 := tsub_lt_self one_pos hσ
  have hcoe : ((1 - σ : ℝ≥0) : ℝ) = 1 - σ := by rw [NNReal.coe_sub hσ1.le, NNReal.coe_one]
  -- `A^{-(1 - σ)} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S'`.
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, c, hc, hcψ, hprin, hS⟩ :=
    exists_negPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub hμ b he₀ hρ₀
      hφ₀ hρ₀φ₀ he ht hρ g hP hφ hφψ hθψ hρθ hσ0' hσ1' hA h hpos hker
  have hq0 (i : γ) (x ξ : CoordinateSpace n) (hξ : ξ ≠ 0) : 0 < q i (x, ξ) :=
    (mul_pos hμ' (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hq i x ξ)
  have hc0 (i : γ) : (c i).toSymbol.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hcψ i⟩
  -- In the chart `eᵢ`, `dᵢ` is the composition `p'ᵢ # cᵢ` of the symbol `p'ᵢ` of `P` there.
  choose d hdc hdψ hprin_d using fun i ↦ exists_classicalSymbol_coefficient_eq_sharp (hb' i)
    (hk' i) (hq0 i) (hpq i) (m := 2 * σ) (r' := σ) (by rw [hcoe]; ring) (by rw [hcoe]; ring)
    (c i) (hc0 i) (hcψ i) (hprin i)
  have hd (i : γ) : ((d i).toSymbol.map Φ).HasCompactSpatialSupport :=
    (Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hdψ i⟩).map Φ
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, d, hd, hdψ, hprin_d, fun s ↦ ?_⟩
  obtain ⟨S, hS⟩ := hS (s + 1)
  have hρφ (i : γ) (y : CoordinateSpace n) (hy : y ∈ tsupport (φ i)) : ρ i ((e i).symm y) = 1 :=
    hρθ i y (mem_tsupport_and_eq_one_of_mem_tsupport (hφψ i) (hθψ i) hy).1
  have hra : (2 : ℝ) ≤ 2 * σ - (-2 - 2 * ((1 - σ : ℝ≥0) : ℝ) + 2) := by
    rw [hcoe]
    linarith
  have hU := sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_eq b he₀ hρ₀ hφ₀
    hρ₀φ₀ he ht hρ hθψ hρθ hρφ hb' hk' heq (by rw [hcoe]; linarith) hra (sub_self _).ge hc0 hcψ
    hd hdc
  have hT₁ := sectionChartSobolevQuantization_comp_sectionChartSobolevInclusion he₀ t₀ hρ₀
    b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ φ
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
    hφ₀ hρ₀φ₀ (fun i ↦ (c i).toSymbol.map Φ) hc (by positivity : (0 : ℝ) ≤ 2 * σ)
  refine withComplexifiedMetric F V n g in ?_
  have hσ1r : (σ : ℝ) ≤ 1 := by exact_mod_cast hσ1.le
  exact ⟨𝒫[((s + 1 : ℝ≥0) : ℝ) * 2, s * 2] ∘L S, exists_posPow_eq_sub_of_negPow_eq_sub
    (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property) hA h hpos hker
    hσ1.le (by rw [hcoe]; linarith) (by positivity) hra (sub_self _).ge
    (by push_cast; linarith [s.coe_nonneg]) (by positivity) (by push_cast; linarith) hS hT₁ hU⟩

/-- **The power `0`.** `A^0` is the identity, the chart quantization of the symbols `ψᵢ(x) • id` of
order `0`, whose principal symbols are `ψᵢ qᵢ ^ 0 • id`, with remainder `0`. -/
private theorem posPowChartQuantization_zero
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) :
    PosPowChartQuantization b P he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ φ ψ θ hμ g 0 := by
  intro hA h hpos hker
  -- Only the chart symbols of `P` are needed.
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, -⟩ :=
    exists_sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_sub_smul_eq_add b he₀
      hρ₀ he ht hρ hP hφ₀ hρ₀φ₀ hφ hφψ hθψ hρθ
  have hord : (0 : ℝ) = 2 * ((0 : ℝ≥0) : ℝ) - ((0 : ℕ) : ℝ) := by simp
  let d : γ → ClassicalSymbol n (ι → ℂ) (ι → ℂ) (2 * ((0 : ℝ≥0) : ℝ)) := fun i ↦
    ClassicalSymbol.inclusion 0 hord (ClassicalSymbol.ofSpatial
      (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ)) ((ψ i).contDiff.smul contDiff_const))
  have hdc (i : γ) (x ξ : CoordinateSpace n) :
      (d i).toSymbol.coefficient (x, ξ) = ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ) := by
    simp only [d, ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
      ClassicalSymbol.toSymbol_ofSpatial, Symbol.coefficient_ofSpatial]
  have hdψ (i : γ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i)) (ξ : CoordinateSpace n) :
      (d i).toSymbol.coefficient (x, ξ) = 0 := by
    rw [hdc, image_eq_zero_of_notMem_tsupport hx]
    simp
  have hd (i : γ) : (d i).toSymbol.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hdψ i⟩
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, d, fun i ↦ (hd i).map Φ, hdψ,
    fun i x ξ hξ ↦ ?_, fun s ↦ ⟨0, fun x ↦ ?_⟩⟩
  · simp only [d, ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_inclusion_zero,
      HomogeneousSymbol.coefficient_castDegree]
    rw [← ClassicalSymbol.coefficient_principal,
      ClassicalSymbol.coefficient_principal_ofSpatial _ _ hξ]
    simp
  · -- `ψᵢ` and `θᵢ` are `1` on the support of `φᵢ`, so the chart quantization is the inclusion.
    have hφψθ (i : γ) (y : CoordinateSpace n) (hy : y ∈ tsupport (φ i)) :=
      mem_tsupport_and_eq_one_of_mem_tsupport (hφψ i) (hθψ i) hy
    have hT := sectionChartSobolevQuantization_map_eq_sectionChartSobolevInclusion b he₀ hρ₀ he t ht
      ρ hρ hφ₀ hρ₀φ₀ hφ hρθ (fun i y hy ↦ hρθ i y (hφψθ i y hy).1)
      (fun i y hy ↦ (hφψ i).self_of_nhdsSet y hy) (fun i y hy ↦ (hφψθ i y hy).2)
      (by simp : (0 : ℝ) ≤ 2 * ((0 : ℝ≥0) : ℝ)) (fun i ↦ (hd i)) hdc (2 * ((0 : ℝ≥0) : ℝ))
    refine withComplexifiedMetric F V n g in ?_
    exact exists_posPow_zero_eq_sub hpos hker _ (sub_self _).ge (by positivity) _ hT x

/-- **From `σ` to `σ + 1`.** If `A^σ` is, on `H^{2 σ}(M; ℂ ⊗ V)`, the chart quantization of
classical symbols `dᵢ` of order `2 σ` with principal symbols `ψᵢ qᵢ ^ σ • id` modulo smoothing
remainders, then `A^{σ + 1} = A A^σ` is, on `H^{2 (σ + 1)}(M; ℂ ⊗ V)`, the chart quantization of the
classical symbols `p'ᵢ # dᵢ` of order `2 (σ + 1)` with principal symbols `ψᵢ qᵢ ^ (σ + 1) • id`,
modulo the remainders `P S`. -/
private theorem PosPowChartQuantization.add_one
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {σ : ℝ≥0}
    (H : PosPowChartQuantization b P he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ φ ψ θ hμ g σ) :
    PosPowChartQuantization b P he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ φ ψ θ hμ g (σ + 1) := by
  unfold PosPowChartQuantization at H ⊢
  intro hA h hpos hker
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, d, hd₀, hdψ, hprin, hS⟩ :=
    H hA h hpos hker
  have hq0 (i : γ) (x ξ : CoordinateSpace n) (hξ : ξ ≠ 0) : 0 < q i (x, ξ) :=
    (mul_pos hμ' (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hq i x ξ)
  have hd (i : γ) : (d i).toSymbol.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hdψ i⟩
  -- In the chart `eᵢ`, the new symbol is the composition `p'ᵢ # dᵢ`.
  choose d' hd'c hd'ψ hprin' using fun i ↦ exists_classicalSymbol_coefficient_eq_sharp (hb' i)
    (hk' i) (hq0 i) (hpq i) (m := 2 * ((σ + 1 : ℝ≥0) : ℝ)) (r' := ((σ + 1 : ℝ≥0) : ℝ))
    (by push_cast; ring) (by push_cast; ring) (d i) (hd i) (hdψ i) (hprin i)
  have hd' (i : γ) : ((d' i).toSymbol.map Φ).HasCompactSpatialSupport :=
    (Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hd'ψ i⟩).map Φ
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, d', hd', hd'ψ, hprin', fun s ↦ ?_⟩
  obtain ⟨S, hS⟩ := hS (s + 1)
  have hρφ (i : γ) (y : CoordinateSpace n) (hy : y ∈ tsupport (φ i)) : ρ i ((e i).symm y) = 1 :=
    hρθ i y (mem_tsupport_and_eq_one_of_mem_tsupport (hφψ i) (hθψ i) hy).1
  have h2σ : 2 * (σ : ℝ) ≤ 2 * ((σ + 1 : ℝ≥0) : ℝ) := by
    push_cast
    linarith
  have hra : (2 : ℝ) ≤ 2 * ((σ + 1 : ℝ≥0) : ℝ) - 2 * σ := by
    push_cast
    linarith
  have hU := sectionChartSobolevExtension_comp_sectionChartSobolevQuantization_eq b he₀ hρ₀ hφ₀
    hρ₀φ₀ he ht hρ hθψ hρθ hρφ hb' hk' heq (by push_cast; linarith) hra (sub_self _).ge hd hdψ
    hd' hd'c
  have hT₁ := sectionChartSobolevQuantization_comp_sectionChartSobolevInclusion he₀ t₀ hρ₀
    b.complexification he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he θ φ
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
    (fun i ↦ (t i).complexification) ρ (Trivialization.subset_baseSet_complexification t hρ)
    hφ₀ hρ₀φ₀ (fun i ↦ (d i).toSymbol.map Φ) (fun i ↦ (hd i).map Φ) h2σ
  refine withComplexifiedMetric F V n g in ?_
  exact ⟨𝒫[((s + 1 : ℝ≥0) : ℝ) * 2, s * 2] ∘L S, exists_posPow_add_one_eq_sub
    (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property) hpos hker
    (by positivity) (sub_self _).ge h2σ _ hra (sub_self _).ge
    (by push_cast; linarith [s.coe_nonneg]) (by positivity) (by push_cast; linarith) hS hT₁ hU⟩

/-- **From `σ - ⌊σ⌋` to `σ`.** If the conclusion holds for the fractional part `σ - ⌊σ⌋` of `σ`,
then raising the power by one `⌊σ⌋` times (`PosPowChartQuantization.add_one`) gives it for `σ`. -/
private theorem PosPowChartQuantization.of_tsub_floor
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) {σ : ℝ≥0}
    (H : PosPowChartQuantization b P he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ φ ψ θ hμ g (σ - ⌊σ⌋₊)) :
    PosPowChartQuantization b P he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ φ ψ θ hμ g σ := by
  have hk (k : ℕ) :
      PosPowChartQuantization b P he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ φ ψ θ hμ g (σ - ⌊σ⌋₊ + k) := by
    induction k with
    | zero => simpa using H
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.add_one b he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ hμ g hφψ hθψ hρθ
  have hσ : σ - ⌊σ⌋₊ + ⌊σ⌋₊ = σ := tsub_add_cancel_of_le (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ σ))
  exact hσ ▸ hk ⌊σ⌋₊

/-- **The positive powers of an operator of Laplace type on a vector bundle are chart quantizations
of classical symbols.** Let `P` be a real differential operator of order at most `2` on the
sections of `V` whose geometric principal symbol is a negative scalar at every nonzero covector,
such as `1 + ∇*∇`. Read the Sobolev spaces `H^r(M; ℂ ⊗ V)` through chart and frame data whose
cutoffs add up to `1`, with the complexified basis `b_ℂ`, and let the realization `A` of the
complexification of `P` in `L²(ℂ ⊗ V, μ)`, for the Hermitian metric of the complexification of `g`,
be self-adjoint, strictly positive and with compact resolvent. Let `eᵢ` be charts over whose sources
`V` has frames `tᵢ`, with cutoffs `φᵢ` adding up to `1`, `ψᵢ = 1` near the support of `φᵢ` and
`θᵢ = 1` on that of `ψᵢ`, and `ρᵢ` supported in the base set of `tᵢ` and equal to `1` on
`eᵢ⁻¹(supp θᵢ)`, and let `σ ≥ 0`. Then, with `qᵢ` the principal symbol of `P` read in the chart
`eᵢ`, there are classical matrix symbols `dᵢ` of order `2 σ` on `ℂ^ι`, vanishing at the positions
outside the support of `ψᵢ`, with principal symbol `ψᵢ(x) qᵢ(x, ξ) ^ σ • id` at every nonzero
frequency, such that for every `s ≥ 0` there is a bounded operator
`S : L²(ℂ ⊗ V, μ) → H^{2 s}(M; ℂ ⊗ V)` with

`A^σ x = ∑ᵢ θᵢ Op(dᵢ) φᵢ x - S x`

for every `x ∈ H^{2 σ}(M; ℂ ⊗ V)`, read in `L²(ℂ ⊗ V, μ)`; in particular `x` lies in the domain of
`A^σ`. Here `∑ᵢ θᵢ Op(dᵢ) φᵢ` is the chart quantization `H^{2 σ}(M; ℂ ⊗ V) → H⁰(M; ℂ ⊗ V)` of the
`dᵢ`, the matrices on `ℂ^ι` acting on the model fibre through the coordinates along `b_ℂ`. The
symbols `dᵢ` do not depend on `s`, so `A^σ - ∑ᵢ θᵢ Op(dᵢ) φᵢ` maps `H^{2 σ}(M; ℂ ⊗ V)` into every
`H^{2 s}(M; ℂ ⊗ V)`. This is the bundle form of
`TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`. -/
theorem exists_posPow_sectionChartSobolevRealization_eq_quantization_classicalSymbol_sub
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1) (σ : ℝ≥0) :
    withComplexifiedMetric F V n g in
    ∀ (hA : IsSelfAdjoint 𝒜) (h : (𝒜).HasCompactResolvent)
      (_ : ∀ u : (𝒜).domain, 0 ≤ RCLike.re (inner ℂ (𝒜 u) (u : ℒ²)))
      (_ : (𝒜).ker = ⊥),
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : γ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : γ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : γ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (_ : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (_ : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : γ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∃ (d : γ → ClassicalSymbol n (ι → ℂ) (ι → ℂ) (2 * σ))
        (hd : ∀ i, ((d i).toSymbol.map Φ).HasCompactSpatialSupport),
        (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (d i).toSymbol.coefficient (x, ξ) = 0) ∧
        (∀ i x ξ, ξ ≠ 0 → (d i).principal.coefficient (x, ξ) =
          (ψ i x * q i (x, ξ) ^ (σ : ℝ)) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
        ∀ s : ℝ≥0, ∃ S : ℒ² →L[ℂ] ℋ[s * 2], ∀ x : ℋ[2 * σ],
          ∃ hx : 𝒥[(by positivity)] x ∈ ((𝒜).posPow hA h σ).domain,
            (𝒜).posPow hA h σ ⟨_, hx⟩ =
              𝒥[(sub_self _).ge] (𝒬[fun i ↦ (d i).toSymbol.map Φ, hd, 2 * σ] x) -
                𝒥[(by positivity)] (S (𝒥[(by positivity)] x)) := by
  -- Write `σ = τ + k` with `0 ≤ τ < 1` and `k = ⌊σ⌋`.
  have hτ1 : σ - ⌊σ⌋₊ < 1 := (tsub_lt_iff_left (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ σ))).2
    (Nat.lt_floor_add_one σ)
  refine PosPowChartQuantization.of_tsub_floor b he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ hμ g hφψ hθψ hρθ ?_
  rcases eq_zero_or_pos (σ - ⌊σ⌋₊) with hτ | hτ
  · rw [hτ]
    exact posPowChartQuantization_zero b he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ hμ g hP hφ hφψ hθψ hρθ
  · exact posPowChartQuantization_of_lt_one b he₀ hρ₀ hφ₀ hρ₀φ₀ he ht hρ hμ g hP hφ hφψ hθψ hρθ hτ
      hτ1

end Realization

end TauCeti
