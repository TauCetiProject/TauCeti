/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.W1p
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Bilinear products in the Sobolev spaces `W^{1,p}` of the strip, for `p > 2`

Let `B : V →L[ℝ] V' →L[ℝ] W` be a continuous bilinear map. The product `z ↦ B (ξ z) (η z)` of two
sections over the strip `ℝ × [0, 1]` has jet given by the Leibniz rule
(`TauCeti.StripSobolev.jet_bilin`): in terms of the jets `a = (ξ, ξ_s, ξ_t)` and
`b = (η, η_s, η_t)` it is

`TauCeti.StripSobolev.jetBilin B a b = (B(ξ, η), B(ξ_s, η) + B(ξ, η_s), B(ξ_t, η) + B(ξ, η_t))`.

Each derivative term pairs a derivative of one factor with the value of the other, so a bound on
the values in the supremum norm bounds the product in `W^{1,p}`. For spaces `S`, `S'` and `T` of
sections with jets in `Lᵖ`, such that `B` maps `S × S'` into `T` and the elements of `S` and `S'`
are bounded on the strip by constants `C` and `C'` times the `Lᵖ` norms of their jets, the
product satisfies

`‖B(ξ, η)‖_{W^{1,p}} ≤ ‖B‖ (C + C') ‖ξ‖_{W^{1,p}} ‖η‖_{W^{1,p}}`

(`TauCeti.StripSobolev.norm_toJetClosure_bilin_le`), so it extends to a continuous bilinear map
`TauCeti.StripSobolev.bilinL B hB hS hS'` from `jetClosure p S × jetClosure p S'` to
`jetClosure p T`, the closures of the `Lᵖ` jets. It sends jets of sections to the jet of their
product (`TauCeti.StripSobolev.bilinL_toJetClosure`), and on all of
`jetClosure p S × jetClosure p S'` it is the Leibniz rule applied to the `Lᵖ` jets, almost
everywhere on the strip
(`TauCeti.StripSobolev.coeFn_bilinL`). Since the norm of `jetClosure p S` is translation
invariant, the constant is uniform along the strip, and when `S`, `S'` and `T` are invariant
under translation in `s` the product commutes with translation
(`TauCeti.StripSobolev.translate_bilinL`).

The test sections of the strip with boundary values in subspaces `F₀`, `F₁` of `V` and `F₀'`,
`F₁'` of `V'` are mapped by `B` into the test sections with boundary values in `G₀` and `G₁`,
whenever `B` maps `F₀ × F₀'` into `G₀` and `F₁ × F₁'` into `G₁`
(`TauCeti.StripSobolev.bilin_mem_testSection`); for instance the product of two maps with values in
`ℂ` and boundary values in the totally real line `ℝ ⊂ ℂ` has boundary values in `ℝ`. For
`2 < p < ∞`, Morrey's estimate bounds the test sections on the strip by their `W^{1,p}` norms
(`TauCeti.StripSobolev.exists_ae_norm_le_mul_norm_toW1p`), so `bilinL` is a continuous bilinear
map

`W^{1,p}_F(ℝ × [0, 1], V) × W^{1,p}_{F'}(ℝ × [0, 1], V') → W^{1,p}_G(ℝ × [0, 1], W)`,

and the continuous representative of the product is the product of the continuous representatives
(`TauCeti.StripSobolev.continuousValue_bilinL`).

These products, with constants uniform along the strip and respecting the boundary conditions,
are the nonlinear estimates used to set up the Cauchy–Riemann operator on increments of
holomorphic strips with boundary on Lagrangian submanifolds.

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.39.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces and the resulting products.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology unitInterval
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.StripSobolev

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W] (B : V →L[ℝ] V' →L[ℝ] W)

/-! ### The Leibniz rule on jets -/

/-- The **Leibniz rule on jets**: the jet of `z ↦ B (ξ z) (η z)` in terms of the jets
`a = (ξ, ξ_s, ξ_t)` and `b = (η, η_s, η_t)`, that is,
`(B(ξ, η), B(ξ_s, η) + B(ξ, η_s), B(ξ_t, η) + B(ξ, η_t))` (`TauCeti.StripSobolev.jet_bilin`). -/
def jetBilin (a : V × V × V) (b : V' × V' × V') : W × W × W :=
  (B a.1 b.1, B a.2.1 b.1 + B a.1 b.2.1, B a.2.2 b.1 + B a.1 b.2.2)

theorem jetBilin_def (a : V × V × V) (b : V' × V' × V') :
    jetBilin B a b = (B a.1 b.1, B a.2.1 b.1 + B a.1 b.2.1, B a.2.2 b.1 + B a.1 b.2.2) :=
  (rfl)

/-- The Leibniz rule on jets is jointly continuous. -/
theorem continuous_jetBilin :
    Continuous fun ab : (V × V × V) × (V' × V' × V') ↦ jetBilin B ab.1 ab.2 := by
  simp only [jetBilin_def]
  fun_prop

/-- Each component of the jet of a product pairs a component of one jet with the value of the
other factor. -/
theorem norm_jetBilin_le (a : V × V × V) (b : V' × V' × V') :
    ‖jetBilin B a b‖ ≤ ‖B‖ * (‖a.1‖ * ‖b‖ + ‖a‖ * ‖b.1‖) := by
  have hB (x : V) (y : V') : ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ := B.le_opNorm₂ x y
  have ha₂ : ‖a.2.1‖ ≤ ‖a‖ := (norm_fst_le a.2).trans (norm_snd_le a)
  have ha₃ : ‖a.2.2‖ ≤ ‖a‖ := (norm_snd_le a.2).trans (norm_snd_le a)
  have hb₁ : ‖b.1‖ ≤ ‖b‖ := norm_fst_le b
  have hb₂ : ‖b.2.1‖ ≤ ‖b‖ := (norm_fst_le b.2).trans (norm_snd_le b)
  have hb₃ : ‖b.2.2‖ ≤ ‖b‖ := (norm_snd_le b.2).trans (norm_snd_le b)
  have hterm {x x' : V} {y y' : V'} (hx : ‖x‖ ≤ ‖a‖) (hy : ‖y‖ ≤ ‖b‖) (hx' : ‖x'‖ = ‖a.1‖)
      (hy' : ‖y'‖ = ‖b.1‖) :
      ‖B x y' + B x' y‖ ≤ ‖B‖ * (‖a.1‖ * ‖b‖ + ‖a‖ * ‖b.1‖) :=
    calc ‖B x y' + B x' y‖ ≤ ‖B x y'‖ + ‖B x' y‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖x‖ * ‖y'‖ + ‖B‖ * ‖x'‖ * ‖y‖ := add_le_add (hB _ _) (hB _ _)
      _ = ‖B‖ * (‖a.1‖ * ‖y‖ + ‖x‖ * ‖b.1‖) := by rw [hx', hy']; ring
      _ ≤ ‖B‖ * (‖a.1‖ * ‖b‖ + ‖a‖ * ‖b.1‖) := by gcongr
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · calc ‖B a.1 b.1‖ ≤ ‖B‖ * ‖a.1‖ * ‖b.1‖ := hB _ _
      _ ≤ ‖B‖ * (‖a.1‖ * ‖b‖ + ‖a‖ * ‖b.1‖) := by
        rw [mul_assoc]
        gcongr
        exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · exact hterm ha₂ hb₂ rfl rfl
  · exact hterm ha₃ hb₃ rfl rfl

/-- **The Leibniz rule.** The jet of the product `z ↦ B (ξ z) (η z)` of two maps differentiable at
`z` is `TauCeti.StripSobolev.jetBilin B` of their jets. -/
theorem jet_bilin {ξ : ℝ × ℝ → V} {η : ℝ × ℝ → V'} {z : ℝ × ℝ} (hξ : DifferentiableAt ℝ ξ z)
    (hη : DifferentiableAt ℝ η z) :
    jet (fun z ↦ B (ξ z) (η z)) z = jetBilin B (jet ξ z) (jet η z) := by
  simp [jet_apply, jetBilin_def, B.fderiv_of_bilinear hξ hη, add_comm]

/-- **The pointwise product estimate.** The jet of the product `z ↦ B (ξ z) (η z)` of two maps
differentiable at `z` is bounded by `‖B‖` times the value of each factor times the jet of the
other. -/
theorem norm_jet_bilin_le {ξ : ℝ × ℝ → V} {η : ℝ × ℝ → V'} {z : ℝ × ℝ}
    (hξ : DifferentiableAt ℝ ξ z) (hη : DifferentiableAt ℝ η z) :
    ‖jet (fun z ↦ B (ξ z) (η z)) z‖ ≤ ‖B‖ * (‖ξ z‖ * ‖jet η z‖ + ‖jet ξ z‖ * ‖η z‖) := by
  rw [jet_bilin B hξ hη]
  simpa only [jet_apply] using norm_jetBilin_le B (jet ξ z) (jet η z)

/-! ### Products in the closures of `Lᵖ` jets -/

section JetClosure

variable [CompleteSpace W] {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Submodule ℝ (ℝ × ℝ → V)}
  {S' : Submodule ℝ (ℝ × ℝ → V')} {T : Submodule ℝ (ℝ × ℝ → W)} [HasLpJets p S] [HasLpJets p S']
  [HasLpJets p T]

variable {B}

omit [CompleteSpace W] in
/-- **The product estimate.** If `B` maps `S × S'` into `T`, and the elements of `S` and `S'` are
bounded almost everywhere on the strip by `C` and `C'` times the `Lᵖ` norms of their jets, then
the `Lᵖ` norm of the jet of a product is at most `‖B‖ (C + C')` times the product of the `Lᵖ`
norms of the jets of the factors. -/
theorem norm_toJetClosure_bilin_le (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T)
    {C C' : ℝ≥0}
    (hC : ∀ ξ : S, ∀ᵐ z ∂stripMeasure, ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (hC' : ∀ η : S', ∀ᵐ z ∂stripMeasure, ‖(η : ℝ × ℝ → V') z‖ ≤ C' * ‖toJetClosure p S' η‖)
    (ξ : S) (η : S') :
    ‖toJetClosure p T ⟨_, hB _ ξ.property _ η.property⟩‖ ≤
      ‖B‖ * (C + C') * ‖toJetClosure p S ξ‖ * ‖toJetClosure p S' η‖ := by
  set a := ‖toJetClosure p S ξ‖
  set b := ‖toJetClosure p S' η‖
  have hξ := HasLpJets.memLp_jet (p := p) _ ξ.property
  have hη := HasLpJets.memLp_jet (p := p) _ η.property
  -- Pointwise, each term of the Leibniz rule is bounded by a value, bounded by the `Lᵖ` norm of
  -- its jet, times the other jet.
  have hpt : ∀ᵐ z ∂stripMeasure, ‖jet (fun z ↦ B ((ξ : ℝ × ℝ → V) z) ((η : ℝ × ℝ → V') z)) z‖ ≤
      (‖B‖ * C * a) • ‖jet (η : ℝ × ℝ → V') z‖ + (‖B‖ * C' * b) • ‖jet (ξ : ℝ × ℝ → V) z‖ := by
    filter_upwards [hC ξ, hC' η] with z hz hz'
    refine (norm_jet_bilin_le B (HasLpJets.differentiable p _ ξ.property z)
      (HasLpJets.differentiable p _ η.property z)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hz (norm_nonneg (jet (η : ℝ × ℝ → V') z))
    have h₂ := mul_le_mul_of_nonneg_left hz' (norm_nonneg (jet (ξ : ℝ × ℝ → V) z))
    rw [smul_eq_mul, smul_eq_mul]
    nlinarith [norm_nonneg B]
  have hBC : 0 ≤ ‖B‖ * C * a := by positivity
  have hBC' : 0 ≤ ‖B‖ * C' * b := by positivity
  -- Integrating, by the triangle inequality in `Lᵖ`.
  have h := (eLpNorm_mono_ae_real
    (HasLpJets.memLp_jet (p := p) _ (hB _ ξ.property _ η.property)).aestronglyMeasurable hpt).trans
    (eLpNorm_add_le (f := (‖B‖ * C * a) • fun z ↦ ‖jet (η : ℝ × ℝ → V') z‖)
      (g := (‖B‖ * C' * b) • fun z ↦ ‖jet (ξ : ℝ × ℝ → V) z‖) (Fact.out : 1 ≤ p))
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_norm _ hη.aestronglyMeasurable,
    eLpNorm_norm _ hξ.aestronglyMeasurable, Real.eNorm_eq_ofReal hBC,
    Real.eNorm_eq_ofReal hBC'] at h
  have h' := ENNReal.toReal_mono (by finiteness [hξ.eLpNorm_ne_top, hη.eLpNorm_ne_top]) h
  rw [ENNReal.toReal_add (by finiteness [hη.eLpNorm_ne_top]) (by finiteness [hξ.eLpNorm_ne_top]),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hBC,
    ENNReal.toReal_ofReal hBC', ← norm_toJetClosure, ← norm_toJetClosure] at h'
  rw [norm_toJetClosure]
  exact h'.trans_eq (by ring)

variable (B p) in
/-- The product with a fixed element `ξ` of `S`, `η ↦ B (ξ, η)`, from `S'` to `jetClosure p T`. -/
private def bilinRightₗ (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T) (ξ : S) :
    S' →ₗ[ℝ] jetClosure p T where
  toFun η := toJetClosure p T ⟨_, hB _ ξ.property _ η.property⟩
  map_add' η η' := by
    rw [← map_add]
    congr 1
    ext z
    simp
  map_smul' c η := by
    rw [← map_smul]
    congr 1
    ext z
    simp

variable (p B) in
/-- The product with a fixed element `ξ` of `S`, extended by continuity to `jetClosure p S'`. -/
private def bilinRight (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T) (ξ : S) :
    jetClosure p S' →L[ℝ] jetClosure p T :=
  (bilinRightₗ B p hB ξ).extendOfNorm (toJetClosure p S')

private theorem bilinRight_toJetClosure (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T)
    (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (hS' : ∃ C : ℝ≥0, ∀ η : S', ∀ᵐ z ∂stripMeasure,
      ‖(η : ℝ × ℝ → V') z‖ ≤ C * ‖toJetClosure p S' η‖) (ξ : S) (η : S') :
    bilinRight B p hB ξ (toJetClosure p S' η) =
      toJetClosure p T ⟨_, hB _ ξ.property _ η.property⟩ := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨C', hC'⟩ := hS'
  have hd : DenseRange (toJetClosure p S') := denseRange_toJetClosure p S'
  exact LinearMap.extendOfNorm_eq (f := bilinRightₗ B p hB ξ) hd
    ⟨‖B‖ * (C + C') * ‖toJetClosure p S ξ‖, norm_toJetClosure_bilin_le hB hC hC' ξ⟩ η

private theorem norm_bilinRight_le (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T)
    {C C' : ℝ≥0}
    (hC : ∀ ξ : S, ∀ᵐ z ∂stripMeasure, ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (hC' : ∀ η : S', ∀ᵐ z ∂stripMeasure, ‖(η : ℝ × ℝ → V') z‖ ≤ C' * ‖toJetClosure p S' η‖)
    (ξ : S) : ‖bilinRight B p hB ξ‖ ≤ ‖B‖ * (C + C') * ‖toJetClosure p S ξ‖ :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_toJetClosure p S') (by positivity)
    fun η ↦ norm_toJetClosure_bilin_le hB hC hC' ξ η

variable (B) in
/-- The product with a fixed element `y` of `jetClosure p S'`, `ξ ↦ B (ξ, y)`, from `S` to
`jetClosure p T`. -/
private def bilinLeftₗ (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T)
    (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (hS' : ∃ C : ℝ≥0, ∀ η : S', ∀ᵐ z ∂stripMeasure,
      ‖(η : ℝ × ℝ → V') z‖ ≤ C * ‖toJetClosure p S' η‖) (y : jetClosure p S') :
    S →ₗ[ℝ] jetClosure p T where
  toFun ξ := bilinRight B p hB ξ y
  map_add' ξ ξ' := by
    refine (denseRange_toJetClosure p S').induction_on y
      (isClosed_eq (by fun_prop) (by fun_prop)) fun η ↦ ?_
    rw [bilinRight_toJetClosure hB hS hS', bilinRight_toJetClosure hB hS hS',
      bilinRight_toJetClosure hB hS hS', ← map_add]
    congr 1
    ext z
    simp
  map_smul' c ξ := by
    refine (denseRange_toJetClosure p S').induction_on y
      (isClosed_eq (by fun_prop) (by fun_prop)) fun η ↦ ?_
    rw [RingHom.id_apply, bilinRight_toJetClosure hB hS hS', bilinRight_toJetClosure hB hS hS',
      ← map_smul]
    congr 1
    ext z
    simp

variable (B) in
/-- The product with a fixed element `y` of `jetClosure p S'`, extended by continuity to
`jetClosure p S`. -/
private def bilinLeft (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T)
    (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (hS' : ∃ C : ℝ≥0, ∀ η : S', ∀ᵐ z ∂stripMeasure,
      ‖(η : ℝ × ℝ → V') z‖ ≤ C * ‖toJetClosure p S' η‖) (y : jetClosure p S') :
    jetClosure p S →L[ℝ] jetClosure p T :=
  (bilinLeftₗ B hB hS hS' y).extendOfNorm (toJetClosure p S)

private theorem bilinLeft_toJetClosure (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T)
    {C C' : ℝ≥0}
    (hC : ∀ ξ : S, ∀ᵐ z ∂stripMeasure, ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (hC' : ∀ η : S', ∀ᵐ z ∂stripMeasure, ‖(η : ℝ × ℝ → V') z‖ ≤ C' * ‖toJetClosure p S' η‖)
    (y : jetClosure p S') (ξ : S) :
    bilinLeft B hB ⟨C, hC⟩ ⟨C', hC'⟩ y (toJetClosure p S ξ) = bilinRight B p hB ξ y := by
  have hd : DenseRange (toJetClosure p S) := denseRange_toJetClosure p S
  refine LinearMap.extendOfNorm_eq (f := bilinLeftₗ B hB ⟨C, hC⟩ ⟨C', hC'⟩ y) hd
    ⟨‖B‖ * (C + C') * ‖y‖, fun ξ ↦ ?_⟩ ξ
  calc ‖bilinRight B p hB ξ y‖ ≤ ‖bilinRight B p hB ξ‖ * ‖y‖ := (bilinRight B p hB ξ).le_opNorm y
    _ ≤ ‖B‖ * (C + C') * ‖toJetClosure p S ξ‖ * ‖y‖ := by
      gcongr
      exact norm_bilinRight_le hB hC hC' ξ
    _ = _ := by ring

private theorem norm_bilinLeft_apply_le (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T)
    {C C' : ℝ≥0}
    (hC : ∀ ξ : S, ∀ᵐ z ∂stripMeasure, ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (hC' : ∀ η : S', ∀ᵐ z ∂stripMeasure, ‖(η : ℝ × ℝ → V') z‖ ≤ C' * ‖toJetClosure p S' η‖)
    (y : jetClosure p S') (x : jetClosure p S) :
    ‖bilinLeft B hB ⟨C, hC⟩ ⟨C', hC'⟩ y x‖ ≤ ‖B‖ * (C + C') * ‖x‖ * ‖y‖ := by
  refine (denseRange_toJetClosure p S).induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) fun ξ ↦ ?_
  rw [bilinLeft_toJetClosure hB hC hC']
  refine (denseRange_toJetClosure p S').induction_on y
    (isClosed_le (by fun_prop) (by fun_prop)) fun η ↦ ?_
  rw [bilinRight_toJetClosure hB ⟨C, hC⟩ ⟨C', hC'⟩]
  exact norm_toJetClosure_bilin_le hB hC hC' ξ η

variable (B) in
/-- **The product of `W^{1,p}` sections of the strip.** For a continuous bilinear map `B` mapping
`S × S'` into `T`, where the elements of `S` and `S'` are bounded almost everywhere on the strip by
constants times the `Lᵖ` norms of their jets, the continuous bilinear map
`jetClosure p S →L[ℝ] jetClosure p S' →L[ℝ] jetClosure p T` extending
`(ξ, η) ↦ (z ↦ B (ξ z) (η z))` (`TauCeti.StripSobolev.bilinL_toJetClosure`). Its norm is at most
`‖B‖ (C + C')` for the bounding constants `C` and `C'`
(`TauCeti.StripSobolev.norm_bilinL_apply_apply_le`), and it is the Leibniz rule
`TauCeti.StripSobolev.jetBilin B` applied to the `Lᵖ` jets almost everywhere on the strip
(`TauCeti.StripSobolev.coeFn_bilinL`). -/
def bilinL (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T)
    (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (hS' : ∃ C : ℝ≥0, ∀ η : S', ∀ᵐ z ∂stripMeasure,
      ‖(η : ℝ × ℝ → V') z‖ ≤ C * ‖toJetClosure p S' η‖) :
    jetClosure p S →L[ℝ] jetClosure p S' →L[ℝ] jetClosure p T :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y ↦ bilinLeft B hB hS hS' y x)
      (fun x x' y ↦ map_add _ x x') (fun c x y ↦ map_smul _ c x)
      (fun x y y' ↦ by
        obtain ⟨C, hC⟩ := hS
        obtain ⟨C', hC'⟩ := hS'
        refine (denseRange_toJetClosure p S).induction_on x
          (isClosed_eq (by fun_prop) (by fun_prop)) fun ξ ↦ ?_
        simp only [bilinLeft_toJetClosure hB hC hC', map_add])
      (fun c x y ↦ by
        obtain ⟨C, hC⟩ := hS
        obtain ⟨C', hC'⟩ := hS'
        refine (denseRange_toJetClosure p S).induction_on x
          (isClosed_eq (by fun_prop) (by fun_prop)) fun ξ ↦ ?_
        simp only [bilinLeft_toJetClosure hB hC hC', map_smul]))
    (‖B‖ * (hS.choose + hS'.choose)) fun x y ↦ by
      rw [LinearMap.mk₂_apply]
      exact norm_bilinLeft_apply_le hB hS.choose_spec hS'.choose_spec y x

variable (hB : ∀ ξ ∈ S, ∀ η ∈ S', (fun z ↦ B (ξ z) (η z)) ∈ T)
  (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure, ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
  (hS' : ∃ C : ℝ≥0, ∀ η : S', ∀ᵐ z ∂stripMeasure,
    ‖(η : ℝ × ℝ → V') z‖ ≤ C * ‖toJetClosure p S' η‖)

private theorem bilinL_apply_apply (x : jetClosure p S) (y : jetClosure p S') :
    bilinL B hB hS hS' x y = bilinLeft B hB hS hS' y x :=
  (rfl)

/-- The product of the jets of two sections is the jet of their product. -/
@[simp]
theorem bilinL_toJetClosure (ξ : S) (η : S') :
    bilinL B hB hS hS' (toJetClosure p S ξ) (toJetClosure p S' η) =
      toJetClosure p T ⟨_, hB _ ξ.property _ η.property⟩ := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨C', hC'⟩ := hS'
  rw [bilinL_apply_apply, bilinLeft_toJetClosure hB hC hC',
    bilinRight_toJetClosure hB ⟨C, hC⟩ ⟨C', hC'⟩]

/-- The product is jointly continuous. -/
theorem continuous_bilinL :
    Continuous fun xy : jetClosure p S × jetClosure p S' ↦ bilinL B hB hS hS' xy.1 xy.2 :=
  (bilinL B hB hS hS').continuous₂

/-- **The product estimate in `W^{1,p}`**: the norm of the product is at most `‖B‖ (C + C')` times
the product of the norms of the factors, for constants `C` and `C'` bounding the elements of `S`
and `S'` almost everywhere on the strip by the `Lᵖ` norms of their jets. -/
theorem norm_bilinL_apply_apply_le {C C' : ℝ≥0}
    (hC : ∀ ξ : S, ∀ᵐ z ∂stripMeasure, ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (hC' : ∀ η : S', ∀ᵐ z ∂stripMeasure, ‖(η : ℝ × ℝ → V') z‖ ≤ C' * ‖toJetClosure p S' η‖)
    (x : jetClosure p S) (y : jetClosure p S') :
    ‖bilinL B hB hS hS' x y‖ ≤ ‖B‖ * (C + C') * ‖x‖ * ‖y‖ := by
  have hc := continuous_bilinL hB hS hS'
  refine ((denseRange_toJetClosure p S).prodMap (denseRange_toJetClosure p S')).induction_on
    (p := fun xy ↦ ‖bilinL B hB hS hS' xy.1 xy.2‖ ≤ ‖B‖ * (C + C') * ‖xy.1‖ * ‖xy.2‖) (x, y)
    (isClosed_le (continuous_norm.comp hc) (by fun_prop)) fun ⟨ξ, η⟩ ↦ ?_
  simp only [Prod.map_apply, bilinL_toJetClosure]
  exact norm_toJetClosure_bilin_le hB hC hC' ξ η

/-- **The Leibniz rule in `W^{1,p}`.** Almost everywhere on the strip, the `Lᵖ` jet of the product
of two elements of `jetClosure p S` and `jetClosure p S'` is the Leibniz rule
`TauCeti.StripSobolev.jetBilin B` applied to their `Lᵖ` jets. -/
theorem coeFn_bilinL (x : jetClosure p S) (y : jetClosure p S') :
    (bilinL B hB hS hS' x y : Lp (W × W × W) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ jetBilin B ((x : Lp (V × V × V) p stripMeasure) z)
        ((y : Lp (V' × V' × V') p stripMeasure) z) := by
  obtain ⟨ξ, hξ⟩ := exists_seq_tendsto_toJetClosure x
  obtain ⟨η, hη⟩ := exists_seq_tendsto_toJetClosure y
  -- The jets of `ξ` converge to `x` in `Lᵖ`, so almost everywhere along a subsequence `n₁`; the
  -- jets of `η` along `n₁` converge to `y` almost everywhere along a further subsequence `n₂`;
  -- the products converge in `Lᵖ`, so almost everywhere along a further subsequence `n₃`.
  obtain ⟨n₁, hn₁, hx⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_subtypeVal.tendsto x).comp hξ)).exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, hy⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_subtypeVal.tendsto y).comp (hη.comp hn₁.tendsto_atTop))).exists_seq_tendsto_ae
  have hξ' : Tendsto (fun n ↦ toJetClosure p S (ξ (n₁ (n₂ n)))) atTop (𝓝 x) :=
    (hξ.comp hn₁.tendsto_atTop).comp hn₂.tendsto_atTop
  have hη' : Tendsto (fun n ↦ toJetClosure p S' (η (n₁ (n₂ n)))) atTop (𝓝 y) :=
    (hη.comp hn₁.tendsto_atTop).comp hn₂.tendsto_atTop
  have hprod := ((continuous_bilinL hB hS hS').tendsto (x, y)).comp (hξ'.prodMk_nhds hη')
  obtain ⟨n₃, hn₃, hxy⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_subtypeVal.tendsto _).comp hprod)).exists_seq_tendsto_ae
  have hjet (n : ℕ) : (bilinL B hB hS hS' (toJetClosure p S (ξ n)) (toJetClosure p S' (η n)) :
      Lp (W × W × W) p stripMeasure) =ᵐ[stripMeasure] fun z ↦
        jetBilin B ((toJetClosure p S (ξ n) : Lp (V × V × V) p stripMeasure) z)
          ((toJetClosure p S' (η n) : Lp (V' × V' × V') p stripMeasure) z) := by
    rw [bilinL_toJetClosure, coe_toJetClosure]
    filter_upwards [coeFn_jetLp p (ξ n), coeFn_jetLp p (η n),
      coeFn_jetLp p (⟨_, hB _ (ξ n).property _ (η n).property⟩ : T)] with z h₁ h₂ h₃
    rw [coe_toJetClosure, coe_toJetClosure, h₁, h₂, h₃,
      jet_bilin B (HasLpJets.differentiable p _ (ξ n).property z)
        (HasLpJets.differentiable p _ (η n).property z)]
  filter_upwards [hx, hy, hxy, ae_all_iff.2 hjet] with z hz₁ hz₂ hz₃ hz₄
  refine tendsto_nhds_unique hz₃ ?_
  have h₁ := (hz₁.comp hn₂.tendsto_atTop).comp hn₃.tendsto_atTop
  have h₂ := hz₂.comp hn₃.tendsto_atTop
  refine (((continuous_jetBilin B).tendsto _).comp (h₁.prodMk_nhds h₂)).congr fun n ↦ ?_
  exact (hz₄ _).symm


/-- **The product commutes with translation** in the `s` direction, when `S`, `S'` and `T` are
invariant under it. -/
theorem translate_bilinL [IsTranslationInvariant S] [IsTranslationInvariant S']
    [IsTranslationInvariant T] (a : ℝ) (x : jetClosure p S) (y : jetClosure p S') :
    translate p T a (bilinL B hB hS hS' x y) =
      bilinL B hB hS hS' (translate p S a x) (translate p S' a y) := by
  have hc₁ : Continuous fun xy : jetClosure p S × jetClosure p S' ↦
      translate p T a (bilinL B hB hS hS' xy.1 xy.2) :=
    (translate p T a).continuous.comp (continuous_bilinL hB hS hS')
  have hc₂ : Continuous fun xy : jetClosure p S × jetClosure p S' ↦
      bilinL B hB hS hS' (translate p S a xy.1) (translate p S' a xy.2) :=
    (continuous_bilinL hB hS hS').comp (f := fun xy : jetClosure p S × jetClosure p S' ↦
      (translate p S a xy.1, translate p S' a xy.2)) (by fun_prop)
  refine ((denseRange_toJetClosure p S).prodMap (denseRange_toJetClosure p S')).induction_on
    (p := fun xy ↦ translate p T a (bilinL B hB hS hS' xy.1 xy.2) =
      bilinL B hB hS hS' (translate p S a xy.1) (translate p S' a xy.2)) (x, y)
    (isClosed_eq hc₁ hc₂) fun ⟨ξ, η⟩ ↦ ?_
  simp only [Prod.map_apply, bilinL_toJetClosure, translate_toJetClosure]

end JetClosure

/-! ### Products of `W^{1,p}` sections of the strip with boundary conditions -/

section Strip

variable {F₀ F₁ : Submodule ℝ V} {F₀' F₁' : Submodule ℝ V'} {G₀ G₁ : Submodule ℝ W}

variable {B} in
/-- **Products respect the boundary conditions.** If `B` maps `F₀ × F₀'` into `G₀` and
`F₁ × F₁'` into `G₁`, it maps test sections with boundary values in `F₀`, `F₁` and in `F₀'`,
`F₁'` to a test section with boundary values in `G₀`, `G₁`. -/
theorem bilin_mem_testSection (h₀ : ∀ a ∈ F₀, ∀ b ∈ F₀', B a b ∈ G₀)
    (h₁ : ∀ a ∈ F₁, ∀ b ∈ F₁', B a b ∈ G₁) {ξ : ℝ × ℝ → V} {η : ℝ × ℝ → V'}
    (hξ : ξ ∈ testSection F₀ F₁) (hη : η ∈ testSection F₀' F₁') :
    (fun z ↦ B (ξ z) (η z)) ∈ testSection G₀ G₁ := by
  obtain ⟨hξ2, hξ₀, hξ₁, R, hR⟩ := mem_testSection_iff.1 hξ
  obtain ⟨hη2, hη₀, hη₁, -⟩ := mem_testSection_iff.1 hη
  refine mem_testSection_iff.2 ⟨B.isBoundedBilinearMap.contDiff.comp (hξ2.prodMk hη2),
    fun s ↦ h₀ _ (hξ₀ s) _ (hη₀ s), fun s ↦ h₁ _ (hξ₁ s) _ (hη₁ s), R, fun s t hs ↦ ?_⟩
  simp [hR s t hs]

variable [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Morrey's estimate on the strip**, for `2 < p < ∞`: the test sections are bounded on the
strip by a constant times the `W^{1,p}` norms of their jets. This is the boundedness hypothesis of
`TauCeti.StripSobolev.bilinL` for the Sobolev spaces `W1p F₀ F₁ p`. -/
theorem exists_ae_norm_le_mul_norm_toW1p (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ ξ : testSection F₀ F₁, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toW1p F₀ F₁ p ξ‖ := by
  obtain ⟨C, hC⟩ := exists_norm_testSectionToBCF_le (F₀ := F₀) (F₁ := F₁) hp hpt
  refine ⟨C.toNNReal, fun ξ ↦ ?_⟩
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  have h := (testSectionToBCF ξ).norm_coe_le_norm (z.1, ⟨z.2, hz.2⟩)
  rw [testSectionToBCF_apply] at h
  exact h.trans ((hC ξ).trans (by gcongr; exact Real.le_coe_toNNReal C))

variable (hB : ∀ ξ ∈ testSection F₀ F₁, ∀ η ∈ testSection F₀' F₁',
    (fun z ↦ B (ξ z) (η z)) ∈ testSection G₀ G₁)
  (hS : ∃ C : ℝ≥0, ∀ ξ : testSection F₀ F₁, ∀ᵐ z ∂stripMeasure,
    ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toW1p F₀ F₁ p ξ‖)
  (hS' : ∃ C : ℝ≥0, ∀ η : testSection F₀' F₁', ∀ᵐ z ∂stripMeasure,
    ‖(η : ℝ × ℝ → V') z‖ ≤ C * ‖toW1p F₀' F₁' p η‖)

/-- **The continuous representative of a product** of elements of `W^{1,p}` of the strip, for
`2 < p < ∞`, is the product of their continuous representatives, at every point of the closed
strip. -/
theorem continuousValue_bilinL [CompleteSpace V'] [CompleteSpace W] (hp : 2 < p) (hpt : p ≠ ∞)
    (x : W1p F₀ F₁ p) (y : W1p F₀' F₁' p) (z : ℝ × I) :
    continuousValue G₀ G₁ p (bilinL B hB hS hS' x y) z =
      B (continuousValue F₀ F₁ p x z) (continuousValue F₀' F₁' p y z) := by
  have hc₁ : Continuous fun xy : W1p F₀ F₁ p × W1p F₀' F₁' p ↦
      continuousValue G₀ G₁ p (bilinL B hB hS hS' xy.1 xy.2) z :=
    (BoundedContinuousFunction.evalCLM ℝ z).continuous.comp
      ((continuousValue G₀ G₁ p).continuous.comp (continuous_bilinL hB hS hS'))
  have hc₂ : Continuous fun xy : W1p F₀ F₁ p × W1p F₀' F₁' p ↦
      B (continuousValue F₀ F₁ p xy.1 z) (continuousValue F₀' F₁' p xy.2 z) :=
    B.continuous₂.comp
      ((((BoundedContinuousFunction.evalCLM ℝ z).continuous.comp
        (continuousValue F₀ F₁ p).continuous).comp continuous_fst).prodMk
      (((BoundedContinuousFunction.evalCLM ℝ z).continuous.comp
        (continuousValue F₀' F₁' p).continuous).comp continuous_snd))
  refine ((denseRange_toJetClosure p _).prodMap (denseRange_toJetClosure p _)).induction_on
    (p := fun xy : W1p F₀ F₁ p × W1p F₀' F₁' p ↦
      continuousValue G₀ G₁ p (bilinL B hB hS hS' xy.1 xy.2) z =
        B (continuousValue F₀ F₁ p xy.1 z) (continuousValue F₀' F₁' p xy.2 z)) (x, y)
    (isClosed_eq hc₁ hc₂) fun ⟨ξ, η⟩ ↦ ?_
  simp only [Prod.map_apply, bilinL_toJetClosure]
  rw [continuousValue_toW1p_apply hp hpt, continuousValue_toW1p_apply hp hpt,
    continuousValue_toW1p_apply hp hpt]

end Strip

end TauCeti.StripSobolev
