/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Basic
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.CoordinateChange
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Restrict
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Weakly parametric pseudodifferential operators from charts

Weakly parametric pseudodifferential operators on a manifold `M`
(`TauCeti.weakParameterPseudodifferentialOperators`) are defined by their compressions to every
chart of the maximal atlas. This file constructs them from symbols in finitely many charts, and
shows that they can be recognized in the charts of one covering atlas.

**Quantization in charts.** Let `eᵢ` be finitely many charts with cutoffs `φᵢ`, `θᵢ`, and `Aᵢ`
weakly parameter-dependent symbols of frequency order `m` and anisotropy `d` on open sets `Rᵢ` of
parameters. On every open set of parameters contained in all the `Rᵢ`, the family

`u ↦ ∑ᵢ (θᵢ · Op(Aᵢ(r)) (φᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ`

(`TauCeti.patchedSymbolQuantization`) is a weakly parametric pseudodifferential operator with the
same orders (`TauCeti.patchedSymbolQuantization_mem_weakParameterPseudodifferentialOperators`). Its
compression to another chart `e'` is, for each `i`, a change of coordinates by the transition map
`eᵢ ∘ e'⁻¹`, under which the class of symbols is invariant
(`TauCeti.WeakParameterSymbol.coordinateChange`).

**One atlas.** Let `A` be a set of charts of the maximal atlas whose sources cover `M`. A uniformly
properly supported family `P` is a weakly parametric pseudodifferential operator exactly when

* for compactly supported smooth `f`, `g` with disjoint supports, the family `u ↦ f · P(r) (g u)`
  has every frequency order, with anisotropy `d`; and
* in every chart of `A`, the chart compressions of `P(r)` are the quantizations of a weakly
  parameter-dependent symbol of frequency order `m` and anisotropy `d`

(`TauCeti.mem_weakParameterPseudodifferentialOperators_iff_atlas`). The proof is that of the
classical case (`TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas`): near a compact set,
write `∑ᵢ ρᵢ = 1` with `ρᵢ` supported in a chart `eᵢ ∈ A`, take `χᵢ = 1` near the support of `ρᵢ`,
and split `(∑ᵢ ρᵢ) P = ∑ᵢ ρᵢ P χᵢ + ∑ᵢ ρᵢ P (1 - χᵢ)`. The first sum is a quantization in charts,
and the second has every frequency order by the first condition.

## Main results

* `TauCeti.patchedSymbolQuantization_mem_weakParameterPseudodifferentialOperators`: quantizations in
  finitely many charts of weakly parameter-dependent symbols are weakly parametric
  pseudodifferential operators.
* `TauCeti.mem_weakParameterPseudodifferentialOperators_of_atlas`,
  `TauCeti.mem_weakParameterPseudodifferentialOperators_iff_atlas`: the class through the charts of
  one covering atlas.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.17
  and Definition 18.1.20.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {R : Opens ℂ} {d m : ℝ}

/-! ### Quantization in charts -/

section Local

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

/-- The compression to a chart `e'` of the local quantization
`u ↦ (θ · Op(A(r)) (φ · (u ∘ e⁻¹))) ∘ e` of a weakly parameter-dependent symbol `A` is the
quantization of the change of coordinates of `A` by the transition map `e ∘ e'⁻¹`. -/
private theorem exists_quantizeSchwartzValue_eq_smul_complexCutoffPullback
    {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (φ' ψ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (A : WeakParameterSymbol n R ℂ ℂ d m) :
    ∃ b : WeakParameterSymbol n R ℂ ℂ d m,
      ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
        quantizeSchwartzValue (b.toSymbol r.property).coefficient u x =
          φ' x • e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
            (quantizeSchwartzValue (A.toSymbol r.property).coefficient
              (e.cutoffPushforwardSchwartz he φ (e'.complexCutoffPullback he' ψ'
                (ContMDiffMap.ofContDiff u (u.smooth ⊤)))))
            (Symbol.contDiff_quantizeSchwartzValue _ _)) (e'.symm x) := by
  set κ := e'.symm.trans e
  have hκ : ContDiffOn ℝ ∞ κ κ.source := contDiffOn_symm_trans_of_mem_maximalAtlas he' he
  have hκ' : ContDiffOn ℝ ∞ κ.symm κ.target := fun _ hz ↦
    (contDiffAt_symm_trans_symm_of_mem_maximalAtlas he' he hz).contDiffWithinAt
  obtain ⟨hΦ, hΦc, hΦs⟩ := OpenPartialHomeomorph.overlapCutoff_spec he he' φ' θ
  obtain ⟨hΨ, hΨc, hΨs⟩ := OpenPartialHomeomorph.overlapCutoff_spec he he' ψ' φ
  refine ⟨WeakParameterSymbol.coordinateChange hκ hκ' ⟨_, hΦ, hΦc, hΦs⟩ ⟨_, hΨ, hΨc, hΨs⟩ A,
    fun r u x ↦ ?_⟩
  rw [← WeakParameterSymbol.eval_eq_toSymbol _ r.property,
    WeakParameterSymbol.quantizeSchwartzValue_coordinateChange hκ hκ' _ _ A r
      (v := e.cutoffPushforwardSchwartz he φ (e'.complexCutoffPullback he' ψ'
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)))) (fun y hy ↦ ?_) (fun z hz ↦ ?_),
    WeakParameterSymbol.eval_eq_toSymbol _ r.property, TestFunction.coe_mk]
  · by_cases hx : e'.symm x ∈ e.source
    · rw [OpenPartialHomeomorph.overlapCutoff_apply_of_mem he he' φ' θ hx,
        e.complexCutoffPullback_apply_of_mem he _ _ hx, ContMDiffMap.coe_ofContDiff, mul_smul,
        OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    · rw [OpenPartialHomeomorph.overlapCutoff_apply_of_notMem he he' φ' θ fun h ↦ hx h.2,
        e.complexCutoffPullback_apply_of_notMem he _ _ hx, zero_smul, smul_zero]
  · -- On the overlap the input of `Op(A(r))`, read through `κ`, is `ψ' · (φ ∘ κ) · u`.
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
    rw [TestFunction.coe_mk, OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply,
      OpenPartialHomeomorph.overlapCutoff_apply_of_mem he he' ψ' φ hy.2,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply, e.left_inv hy.2,
      e'.complexCutoffPullback_apply_of_mem he' _ _ (e'.map_target hy.1), e'.right_inv hy.1,
      ContMDiffMap.coe_ofContDiff, smul_smul, mul_comm]
  · -- Off the overlap it vanishes.
    rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply]
    by_cases hz' : z ∈ e.target
    · rw [e'.complexCutoffPullback_apply_of_notMem he' _ _ fun h ↦ hz ⟨hz', h⟩, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz' (φ.tsupport_subset h), zero_smul]

/-- **Localization.** Let `a` be the symbol of the chart compression of `P` by `φ` and `ψ`. For
cutoffs `θ` and `ψ₁` equal to `1` on the supports of `φ` and `ψ`, the local quantization of `a` by
`ψ₁` and `θ` is `u ↦ φ · P (ψ u)`, with `φ` and `ψ` read on `M`. -/
private theorem complexCutoffPullback_quantizeSchwartzValue_eq_mul
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {φ ψ θ ψ₁ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθ : ∀ y ∈ tsupport φ, θ y = 1)
    (hψ₁ : ∀ y ∈ tsupport ψ, ψ₁ y = 1) {a : Symbol n ℂ ℂ m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u x =
        e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    e.complexCutoffPullback he θ (ContMDiffMap.ofContDiff
        (quantizeSchwartzValue a.coefficient (e.cutoffPushforwardSchwartz he ψ₁ u))
        (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      e.complexCutoffPullback he φ 1 * P (e.complexCutoffPullback he ψ 1 * u) := by
  ext p
  by_cases hp : p ∈ e.source
  · rw [e.complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_ofContDiff, ha,
      e.complexChartCompression_apply, e.left_inv hp,
      e.complexCutoffPullback_cutoffPushforwardSchwartz he hψ₁, smul_smul,
      mul_eq_right_of_ne_zero_imp_eq_one fun h ↦ hθ _ (subset_tsupport _ h),
      ContMDiffMap.coe_mul, Pi.mul_apply, e.complexCutoffPullback_apply_of_mem he _ _ hp,
      ContMDiffMap.coe_one, Pi.one_apply, smul_one_mul]
  · simp [e.complexCutoffPullback_apply_of_notMem he _ _ hp]

end Local

section Patched

variable {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-- **Patched quantizations are uniformly properly supported**, for any family of symbols: the
compact set `K' = ⋃ᵢ eᵢ⁻¹(supp θᵢ) ∪ eᵢ⁻¹(supp φᵢ)` works for all symbols and every `K`. -/
theorem isUniformlyProperlySupported_patchedSymbolQuantization {κ : Type*}
    (T : κ → ι → Symbol n ℂ ℂ m) :
    IsUniformlyProperlySupported fun k ↦ patchedSymbolQuantization he φ θ (T k) := by
  have hK' : IsCompact (⋃ i, ((e i).symm '' tsupport (θ i) ∪ (e i).symm '' tsupport (φ i))) :=
    isCompact_iUnion fun i ↦ ((e i).isCompact_symm_image_tsupport (θ i)).union
      ((e i).isCompact_symm_image_tsupport (φ i))
  refine isUniformlyProperlySupported_iff.2 fun _ _ ↦
    ⟨_, hK', fun k u _ ↦ ?_, fun k u hu x _ ↦ ?_⟩
  · refine closure_minimal (fun x hx ↦ ?_) hK'.isClosed
    rw [Function.mem_support, patchedSymbolQuantization_apply, ContMDiffMap.coe_sum,
      Finset.sum_apply] at hx
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact mem_iUnion.2 ⟨i, Or.inl
      ((e i).tsupport_complexCutoffPullback_subset (he i) _ _ (subset_tsupport _ hi))⟩
  · -- Every reading `φᵢ · (u ∘ eᵢ⁻¹)` vanishes.
    have h0 (i : ι) : (e i).cutoffPushforwardSchwartz (he i) (φ i) u = 0 := by
      ext y
      rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply, zero_apply]
      by_cases hy : y ∈ tsupport (φ i)
      · rw [hu.self_of_nhdsSet _ (mem_iUnion.2 ⟨i, Or.inr (mem_image_of_mem _ hy)⟩), smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    rw [patchedSymbolQuantization_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hx : x ∈ (e i).source
    · rw [(e i).complexCutoffPullback_apply_of_mem (he i) _ _ hx, ContMDiffMap.coe_ofContDiff,
        h0, quantizeSchwartzValue_zero_right, smul_zero]
    · exact (e i).complexCutoffPullback_apply_of_notMem (he i) _ _ hx

/-- **Quantizations in charts are weakly parametric pseudodifferential operators.** Let `Aᵢ` be
weakly parameter-dependent symbols of frequency order `m` and anisotropy `d` on open sets `Rᵢ`, for
finitely many charts `eᵢ` with cutoffs `φᵢ` and `θᵢ`. On every open set `R` of parameters contained
in all the `Rᵢ`, the patched quantization
`u ↦ ∑ᵢ (θᵢ · Op(Aᵢ(r)) (φᵢ · (u ∘ eᵢ⁻¹))) ∘ eᵢ` is a weakly parametric pseudodifferential operator
of frequency order `m` and anisotropy `d`. -/
theorem patchedSymbolQuantization_mem_weakParameterPseudodifferentialOperators
    {R' : ι → Opens ℂ} (hR : ∀ i, R ≤ R' i) (A : ∀ i, WeakParameterSymbol n (R' i) ℂ ℂ d m) :
    (fun r : R ↦ patchedSymbolQuantization he φ θ fun i ↦ (A i).toSymbol (hR i r.property)) ∈
      weakParameterPseudodifferentialOperators R d m := by
  refine mem_weakParameterPseudodifferentialOperators_iff.2
    ⟨isUniformlyProperlySupported_patchedSymbolQuantization he φ θ _, fun e' he' φ' ψ' ↦ ?_⟩
  choose b hb using fun i ↦ exists_quantizeSchwartzValue_eq_smul_complexCutoffPullback (he i) he'
    (φ i) (θ i) φ' ψ' ((A i).restrict (hR i))
  refine ⟨∑ i, b i, fun r u x ↦ ?_⟩
  rw [WeakParameterSymbol.toSymbol_sum, Symbol.quantizeSchwartzValue_sum_left,
    OpenPartialHomeomorph.complexChartCompression_apply, patchedSymbolQuantization_apply,
    ContMDiffMap.coe_sum, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hb, WeakParameterSymbol.toSymbol_restrict]

end Patched

/-! ### The class through one atlas -/

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {P : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- For a uniformly properly supported family `P`, if `f P g` has frequency order `m` whenever `f`
and `g` are compactly supported with disjoint supports, then it does as soon as `f` is compactly
supported and the supports are disjoint. -/
private theorem mulLeft_comp_comp_mulLeft_mem_of_hasCompactSupport
    (hP : IsUniformlyProperlySupported P)
    (hoff : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
        (fun r ↦ LinearMap.mulLeft ℂ f ∘ₗ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈
          weakParameterPseudodifferentialOperators R d m)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hfg : Disjoint (tsupport f) (tsupport g)) :
    (fun r ↦ LinearMap.mulLeft ℂ f ∘ₗ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈
      weakParameterPseudodifferentialOperators R d m := by
  -- `f P θ = f P` for one compactly supported `θ`, so `f P g = f P (θ g)`.
  obtain ⟨θ, hθc, hθ⟩ := hP.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq hf
  convert hoff f (θ * g) hf (by rw [ContMDiffMap.coe_mul]; exact hθc.mul_right)
    (hfg.mono_right (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_right)) using 1
  funext r
  ext u x
  have h := congrArg (fun T ↦ T (g * u) x) (hθ r)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h ⊢
  rw [← h, mul_assoc]

/-- **Weakly parametric pseudodifferential operators from one atlas.** Let `A` be a set of charts of
the maximal atlas whose sources cover `M`, and `P` a uniformly properly supported family of
operators such that

* for compactly supported smooth `f`, `g` with disjoint supports, `u ↦ f · P(r) (g u)` is a weakly
  parametric pseudodifferential operator of frequency order `m` and anisotropy `d`;
* for every chart `e ∈ A` and all cutoffs `φ`, `ψ` in its target, there is a weakly
  parameter-dependent symbol of frequency order `m` and anisotropy `d` whose quantizations are the
  chart compressions of the `P(r)` by `φ` and `ψ`.

Then `P` is a weakly parametric pseudodifferential operator of frequency order `m` and
anisotropy `d`. -/
theorem mem_weakParameterPseudodifferentialOperators_of_atlas
    {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
    (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) (hP : IsUniformlyProperlySupported P)
    (hoff : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
        (fun r ↦ LinearMap.mulLeft ℂ f ∘ₗ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈
          weakParameterPseudodifferentialOperators R d m)
    (hchart : ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : WeakParameterSymbol n R ℂ ℂ d m,
        ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
          quantizeSchwartzValue (a.toSymbol r.property).coefficient u x =
            e.complexChartCompression (hA he) φ ψ (P r)
              (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x) :
    P ∈ weakParameterPseudodifferentialOperators R d m := by
  refine mem_weakParameterPseudodifferentialOperators_of_forall_mulLeft_comp_mem hP fun K hK ↦ ?_
  -- Finitely many cutoffs `ρᵢ` in the targets of charts `eᵢ ∈ A` whose pullbacks add up to `1` on
  -- `K`, cutoffs `χᵢ` equal to `1` near the supports of the `ρᵢ`, and `χ'ᵢ` near those of the `χᵢ`.
  choose c hcA hc using hAM
  obtain ⟨N, p, ρ, -, hρ⟩ := hK.exists_sum_cutoffPullback_eq_one_of_mem_source c
    (fun x ↦ hA (hcA x)) (fun x _ ↦ hc x) (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  set e := fun i ↦ c (p i)
  have he (i : Fin N) : e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := hA (hcA _)
  choose χ hχ _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (ρ i).hasCompactSupport.isCompact (ρ i).tsupport_subset
  choose χ' hχ' _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (χ i).hasCompactSupport.isCompact (χ i).tsupport_subset
  choose a ha using fun i ↦ hchart (e i) (hcA _) (ρ i) (χ i)
  set g := fun i ↦ (e i).complexCutoffPullback (he i) (ρ i) 1
  set h := fun i ↦ (e i).complexCutoffPullback (he i) (χ i) 1
  refine ⟨∑ i, g i, fun x hx ↦ ?_, ?_⟩
  · simp [g, OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← Complex.ofReal_sum, e,
      hρ x hx]
  -- `(∑ᵢ ρᵢ) P` is the patched quantization of the `aᵢ` plus `∑ᵢ ρᵢ P (1 - χᵢ)`.
  have hsum : (fun r ↦ LinearMap.mulLeft ℂ (∑ i, g i) ∘ₗ P r) =
      (fun r : R ↦ patchedSymbolQuantization he χ' χ fun i ↦ (a i).toSymbol r.property) +
        ∑ i, fun r ↦ LinearMap.mulLeft ℂ (g i) ∘ₗ P r ∘ₗ LinearMap.mulLeft ℂ (1 - h i) := by
    funext r
    refine LinearMap.ext fun u ↦ ?_
    simp only [Pi.add_apply, Finset.sum_apply, LinearMap.add_apply, LinearMap.sum_apply,
      patchedSymbolQuantization_apply]
    rw [← Finset.sum_add_distrib, LinearMap.comp_apply, LinearMap.mulLeft_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [complexCutoffPullback_quantizeSchwartzValue_eq_mul (he i)
      (fun y hy ↦ (hχ i).self_of_nhdsSet y hy) (fun y hy ↦ (hχ' i).self_of_nhdsSet y hy)
      (ha i r) u, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, sub_mul, one_mul, map_sub, mul_sub, add_sub_cancel]
  rw [hsum]
  exact add_mem (patchedSymbolQuantization_mem_weakParameterPseudodifferentialOperators he χ' χ
    (fun _ ↦ le_rfl) a) (Submodule.sum_mem _ fun i _ ↦
      mulLeft_comp_comp_mulLeft_mem_of_hasCompactSupport hP hoff
        ((e i).hasCompactSupport_complexCutoffPullback (he i) _ _)
        ((e i).disjoint_tsupport_complexCutoffPullback_one_sub (he i) (hχ i)))

/-- **The weakly parametric pseudodifferential operators, through one atlas.** Let `A` be a set of
charts of the maximal atlas whose sources cover `M`. A family `P` is a weakly parametric
pseudodifferential operator of frequency order `m` and anisotropy `d` exactly when it is uniformly
properly supported, `u ↦ f · P(r) (g u)` has every frequency order `m'`, with anisotropy `d`, for
compactly supported smooth `f`, `g` with disjoint supports, and in every chart of `A` the chart
compressions of the `P(r)` are the quantizations of a weakly parameter-dependent symbol of
frequency order `m` and anisotropy `d`. -/
theorem mem_weakParameterPseudodifferentialOperators_iff_atlas
    {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
    (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) :
    P ∈ weakParameterPseudodifferentialOperators R d m ↔ IsUniformlyProperlySupported P ∧
      (∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → Disjoint (tsupport f) (tsupport g) → ∀ m' : ℝ,
          (fun r ↦ LinearMap.mulLeft ℂ f ∘ₗ P r ∘ₗ LinearMap.mulLeft ℂ g) ∈
            weakParameterPseudodifferentialOperators R d m') ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : WeakParameterSymbol n R ℂ ℂ d m,
          ∀ (r : R) (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue (a.toSymbol r.property).coefficient u x =
              e.complexChartCompression (hA he) φ ψ (P r)
                (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  ⟨fun hP ↦ ⟨(mem_weakParameterPseudodifferentialOperators_iff.1 hP).1,
      fun _ _ _ _ hfg m' ↦
        mulLeft_comp_comp_mulLeft_mem_weakParameterPseudodifferentialOperators hP hfg m',
      fun e he φ ψ ↦ (mem_weakParameterPseudodifferentialOperators_iff.1 hP).2 e (hA he) φ ψ⟩,
    fun ⟨hP, hoff, hchart⟩ ↦ mem_weakParameterPseudodifferentialOperators_of_atlas hA hAM hP
      (fun f g hf hg hfg ↦ hoff f g hf hg hfg m) hchart⟩

end TauCeti
