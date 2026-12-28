/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Representation
public import TauCeti.Geometry.Manifold.VectorBundle.IsometricAction
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Continuous.ContinuousVectors
public import TauCeti.RepresentationTheory.Continuous.LinHom
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Averaging
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.NormContinuity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Equivariant
import TauCeti.Geometry.Diffeomorphism.Action
import TauCeti.Geometry.Manifold.VectorBundle.Section.IsometricAction
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.RepresentationTheory.Continuous.Average

/-!
# Group averages in the norm closure of the operators of order `m`

Let a group `G` act smoothly on a compact manifold `M` modelled on `ℝⁿ`, and by linear isometries
`Φ_g(x) : E_{g⁻¹x} → E_x` and `Ψ_g(x) : F_{g⁻¹x} → F_x` on complex vector bundles `E` and `F` over
`M`. Write `σ` and `τ` for the representations of `G` on the smooth sections of `E` and `F`, and
also for their extensions to the Sobolev spaces `H^s(M; E)` and `H^{s - m}(M; F)`. Let `𝒫^m_s` be
the closure, in the operator norm, of the classical pseudodifferential operators of order `m` as
operators `H^s(M; E) → H^{s - m}(M; F)`. The principal symbol extends to `𝒫^m_s`, with values in the
continuous positively homogeneous symbols of degree `m`
(`TauCeti.sectionClassicalClosurePrincipalSymbol`); write `σ_m(T)` for the symbol of `T`. This file
describes how it behaves under the action of `G` and under averaging.

The conjugates `g · T = τ g ∘ T ∘ σ g⁻¹` of an operator `T` in `𝒫^m_s` lie in `𝒫^m_s`, and

`Ψ_g(x) ∘ σ_m(T)(g⁻¹x, ξ ∘ dg) = σ_m(g · T)(x, ξ) ∘ Φ_g(x)`.

Since the kernel of the symbol consists of the compact operators, the symbol of `T` is invariant
under `g` exactly when `g · T - T` is compact.

An average `∫ g · T dμ(g)`, a Bochner integral of operators, lies in `𝒫^m_s`, and its symbol is the
average of the symbol of `T` whenever `g ↦ g · T` is integrable. This is the case for every finite
measure on a compact Lie group `G` when `M` has positive dimension. The symbol of `T` is then
invariant exactly when the Haar average differs from `T` by a compact operator. Averaging an
operator with a given invariant symbol shows that the symbols of the operators in `𝒫^m_s` which
commute with `G` are exactly the invariant continuous homogeneous symbols: the symbol sequence of
`𝒫^m_s` remains exact on the right after passing to invariants.

For the normalized Haar measure of a compact group, strongly continuous representations, and an
operator `T` whose conjugates `g · T` depend continuously on `g` in the operator norm, the Bochner
integral is `ContRepresentation.averageOperator`, by
`ContRepresentation.averageOperator_eq_integral_linHom`. Every `T` in `𝒫^m_s` has such conjugates
when `G` is a compact Lie group acting smoothly on `M`, `E` and `F`, and `M` has positive dimension
(`TauCeti.mem_continuousVectors_linHom_of_mem_sectionClassicalPseudodifferentialOperatorClosure`).

## Main results

* `TauCeti.linHom_mem_sectionClassicalPseudodifferentialOperatorClosure`,
  `TauCeti.integral_linHom_mem_sectionClassicalPseudodifferentialOperatorClosure`: conjugates and
  averages of operators in `𝒫^m_s` lie in `𝒫^m_s`.
* `TauCeti.apply_sectionClassicalClosurePrincipalSymbol_eq_linHom`: the symbol of a conjugate.
* `TauCeti.isCompactOperator_linHom_sub_iff`: the symbol of `T` is invariant under `g` exactly when
  `g · T - T` is compact.
* `TauCeti.integral_linHom_comp_sectionChartSobolevRepresentation`: averages against a
  left-invariant measure commute with `G`.
* `TauCeti.mem_continuousVectors_linHom_of_mem_sectionClassicalPseudodifferentialOperatorClosure`:
  the conjugates of an operator in `𝒫^m_s` by a compact Lie group depend continuously on the group
  element in the operator norm.
* `TauCeti.sectionClassicalClosurePrincipalSymbol_apply_eq_integral_of_integrable`,
  `TauCeti.sectionClassicalClosurePrincipalSymbol_apply_eq_integral`: the symbol of an average, for
  an integrable family of conjugates and for a finite measure on a compact Lie group.
* `TauCeti.isCompactOperator_integral_linHom_sub_iff`: averaging changes `T` by a compact operator
  exactly when the symbol of `T` is invariant.
* `TauCeti.exists_comp_eq_and_sectionClassicalClosurePrincipalSymbol_eq_iff`: the symbols of the
  equivariant operators in `𝒫^m_s` are the invariant symbols.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, (5.2) and (5.5)–(5.6), pp. 516–517 (the closure of the pseudodifferential operators,
  its symbol sequence, and averaging over a compact group).
-/

public section

noncomputable section

open Bundle ContRepresentation MeasureTheory Set
open scoped ContDiff Manifold Distributions

namespace TauCeti

/-! ### Conjugation -/

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {G : Type*} [Group G] [MulAction G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {σ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {τ : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  (hσΦ : ∀ g u x, σ g u x = Φ g x (u (g⁻¹ • x))) (hτΨ : ∀ g v x, τ g v x = Ψ g x (v (g⁻¹ • x)))
  {a a' : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  (hσ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u,
    σ g (f • u) = (a g).compRightComplexAlgEquiv f • σ g u)
  (hτ : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) v,
    τ g (f • v) = (a' g).compRightComplexAlgEquiv f • τ g v)
  {m s q : ℝ} (hq : q = s - m)

section ConstSMul

variable [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M]

include hσΦ hτΨ

omit [CompactSpace M] in
/-- The conjugate `τ g ∘ P ∘ σ g⁻¹` of a classical operator of order `m` is one. -/
private theorem comp_comp_mem {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (g : G) :
    τ g ∘ₗ P ∘ₗ σ g⁻¹ ∈ sectionClassicalPseudodifferentialOperators m := by
  rw [← Representation.linHom_apply]
  exact (linHom_apply_mem_sectionClassicalPseudodifferentialOperators_iff
    (fun g ↦ Φ.map_smul_eq_compRightComplexAlgEquiv_smul (Diffeomorph.smulMonoidHom_symm_apply g)
      (hσΦ g))
    (fun g ↦ Ψ.map_smul_eq_compRightComplexAlgEquiv_smul (Diffeomorph.smulMonoidHom_symm_apply g)
      (hτΨ g)) g).2 hP

omit [CompactSpace M] in
/-- **Conjugation preserves the closure of the operators of order `m`.** Let a group `G` act
smoothly on `M` and by linear isometries of the fibres on `E` and `F`, with representations `σ` and
`τ` on the smooth sections. If `T : H^s(M; E) → H^q(M; F)`, `q = s - m`, is a limit in the operator
norm of classical pseudodifferential operators of order `m`, then so is `τ g ∘ T ∘ σ g⁻¹`. -/
theorem linHom_mem_sectionClassicalPseudodifferentialOperatorClosure (g : G)
    {T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q}
    (hT : T ∈ sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ
      hρψ m s hq) :
    linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
      (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g T ∈
      sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq := by
  refine LinearMap.mem_of_mem_rangeClosure_of_forall _
    (S := linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
      (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g ⁻¹'
      (sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq : Set _))
    ((LinearMap.isClosed_rangeClosure _).preimage (ContinuousLinearMap.continuous _))
    (fun P ↦ ?_) hT
  rw [mem_preimage, sectionChartSobolevExtensionLinearMap_apply,
    linHom_sectionChartSobolevExtension hψ hρψ hφ hχφ hσ hτ P.property hq.le]
  exact sectionChartSobolevExtensionLinearMap_apply he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le
    ⟨_, comp_comp_mem hσΦ hτΨ P.property g⟩ ▸ LinearMap.apply_mem_rangeClosure _ _

omit [CompactSpace M] in
/-- **Averaging preserves the closure of the operators of order `m`.** For an operator `T` in the
closure of the operators of order `m`, the Bochner integral `∫ τ g ∘ T ∘ σ g⁻¹ dμ(g)` against any
measure `μ` on `G`, such as the normalized Haar measure of a compact group, lies in the closure. -/
theorem integral_linHom_mem_sectionClassicalPseudodifferentialOperatorClosure [MeasurableSpace G]
    (μ : Measure G)
    {T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q}
    (hT : T ∈ sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ
      hρψ m s hq) :
    ∫ g, linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g T ∂μ ∈
      sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq :=
  integral_mem_of_isClosed (LinearMap.isClosed_rangeClosure _) (.of_forall fun g ↦
    linHom_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq g
      hT)

/-- **The principal symbol of a conjugate.** Let `T` lie in the closure of the operators of order
`m`. The symbols of `T` and of its conjugate `g · T = τ g ∘ T ∘ σ g⁻¹` are related, for every
covector `ξ` at `x`, by `Ψ_g(x) ∘ σ_m(T)(g⁻¹x, ξ ∘ dg) = σ_m(g · T)(x, ξ) ∘ Φ_g(x)`. -/
theorem apply_sectionClassicalClosurePrincipalSymbol_eq_linHom (g : G)
    (T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E (g⁻¹ • x)) :
    Ψ g x ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
        hq T).val (g⁻¹ • x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
          (g • · : M → M) (g⁻¹ • x))) w) =
      (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
        hq ⟨_, linHom_mem_sectionClassicalPseudodifferentialOperatorClosure
          hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq g T.property⟩).val x ξ (Φ g x w) := by
  refine (LinearMap.denseRange_toRangeClosure _).induction_on T (isClosed_eq ?_ ?_) fun P ↦ ?_
  · exact (Ψ g x).continuous.comp (continuous_apply_sectionClassicalClosurePrincipalSymbol _ _ _ _ _
      _ _ _ _ _ _ _ hψ hρψ hφ hχφ m s hq _ _ (LinearMap.applyₗ w))
  · exact (continuous_apply_sectionClassicalClosurePrincipalSymbol _ _ _ _ _ _ _ _ _ _ _ _ hψ hρψ
      hφ hχφ m s hq x ξ (LinearMap.applyₗ (Φ g x w))).comp
      (((ContinuousLinearMap.continuous _).comp continuous_subtypeVal).subtype_mk _)
  · have hP' := comp_comp_mem hσΦ hτΨ P.property g
    have hP₀ : (LinearMap.toRangeClosure (𝕜 := ℂ)
        (H := sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
          sectionChartSobolevSpace he' φ t' χ hχ b' q)
        (sectionChartSobolevExtensionLinearMap he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq.le)
          P).val = sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P.val s q := by
      rw [LinearMap.coe_toRangeClosure, sectionChartSobolevExtensionLinearMap_apply]
    have hgP := linHom_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b) (t' := t')
      (hχ := hχ) (b' := b') hψ hρψ hφ hχφ hσ hτ P.property hq.le g
    rw [← hP₀] at hgP
    rw [coe_sectionClassicalClosurePrincipalSymbol_toRangeClosure,
      show (⟨_, linHom_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ hφ hχφ hσΦ hτΨ
          hσ hτ hq g (Subtype.property _)⟩ : sectionClassicalPseudodifferentialOperatorClosure he ψ
          t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s hq) = LinearMap.toRangeClosure _ ⟨_, hP'⟩ from
        Subtype.ext (hgP.trans ((LinearMap.coe_toRangeClosure _ _).trans
          (sectionChartSobolevExtensionLinearMap_apply he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ m s
            hq.le ⟨_, hP'⟩)).symm),
      coe_sectionClassicalClosurePrincipalSymbol_toRangeClosure]
    refine apply_sectionClassicalPrincipalSymbol_eq_of_translate Φ Ψ g (fun u ↦ ⟨σ g u, hσΦ g u⟩)
      (fun u ↦ ⟨τ g u, hτΨ g u⟩) P.property hP' (fun u v huv y ↦ ?_) x ξ w
    obtain rfl : v = σ g u := ContMDiffSection.ext fun y ↦ (huv y).trans (hσΦ g u y).symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, σ.inv_self_apply, hτΨ]

/-- **Operators whose symbol is invariant under a group element.** For an operator `T` in the
closure of the operators of order `m`, the conjugate `τ g ∘ T ∘ σ g⁻¹` differs from `T` by a compact
operator exactly when the symbol of `T` is invariant under `g`. -/
theorem isCompactOperator_linHom_sub_iff (g : G)
    (T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq) :
    IsCompactOperator (linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g T.val - T.val) ↔
      ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E (g⁻¹ • x)),
        Ψ g x ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ
          hχφ m s hq T).val (g⁻¹ • x)
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
            (g • · : M → M) (g⁻¹ • x))) w) =
        (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
          hq T).val x ξ (Φ g x w) := by
  rw [← sectionClassicalClosurePrincipalSymbol_eq_iff hψ hρψ hφ hχφ m s hq (T := ⟨_,
    linHom_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq g
      T.property⟩)]
  simp only [apply_sectionClassicalClosurePrincipalSymbol_eq_linHom hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq
    g T]
  refine ⟨fun h x ξ w ↦ by rw [h], fun h ↦ Subtype.ext <| funext fun x ↦ funext fun ξ ↦
    LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨w, rfl⟩ := Φ.surjective g x v
  exact h x ξ w

/-- **The principal symbol of an equivariant limit is invariant.** If an operator `T` in the closure
of the operators of order `m` commutes with `g`, then its symbol is invariant under `g`:
`Ψ_g(x) ∘ σ_m(T)(g⁻¹x, ξ ∘ dg) = σ_m(T)(x, ξ) ∘ Φ_g(x)`. -/
theorem apply_sectionClassicalClosurePrincipalSymbol_eq_of_comp_eq {g : G}
    {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq}
    (hT : T.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T.val)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E (g⁻¹ • x)) :
    Ψ g x ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
        hq T).val (g⁻¹ • x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
          (g • · : M → M) (g⁻¹ • x))) w) =
      (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
        hq T).val x ξ (Φ g x w) := by
  refine (isCompactOperator_linHom_sub_iff hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq g T).1 ?_ x ξ w
  rw [linHom_apply, ← ContinuousLinearMap.comp_assoc, ← hT, ContinuousLinearMap.comp_assoc,
    comp_inv_self, ContinuousLinearMap.comp_id, sub_self]
  exact isCompactOperator_zero

/-- **The principal symbol of an average.** Let `T` lie in the closure of the operators of order
`m`, let `μ` be a measure on `G` for which the conjugates `τ g ∘ T ∘ σ g⁻¹` are integrable, and let
`A = ∫ τ g ∘ T ∘ σ g⁻¹ dμ(g)`, which also lies in the closure
(`TauCeti.integral_linHom_mem_sectionClassicalPseudodifferentialOperatorClosure`). Then the symbol
of `A` is the average of that of `T`:
`σ_m(A)(x, ξ) v = ∫ Ψ_g(x) (σ_m(T)(g⁻¹x, ξ ∘ dg) (Φ_g(x)⁻¹ v)) dμ(g)`. -/
theorem sectionClassicalClosurePrincipalSymbol_apply_eq_integral_of_integrable [MeasurableSpace G]
    {μ : Measure G}
    {T A : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq}
    (hT : Integrable (fun g ↦ linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g T.val) μ)
    (hA : A.val = ∫ g, linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g T.val ∂μ)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v : E x) :
    (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
        hq A).val x ξ v =
      ∫ g, Ψ g x ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ
        hχφ m s hq T).val (g⁻¹ • x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
          (g • · : M → M) (g⁻¹ • x)))
        ((Φ.linearIsometryEquiv g x).symm v)) ∂μ := by
  have : FiniteDimensional ℂ (F x) := VectorBundle.finiteDimensional ℂ W F x
  have : CompleteSpace (F x) := FiniteDimensional.completeSpace ℂ (F x)
  simp only [apply_sectionClassicalClosurePrincipalSymbol_eq_linHom hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq,
    IsometricBundleAction.apply_linearIsometryEquiv_symm_apply]
  -- The value of the symbol at `(x, ξ)` and `v` is a continuous linear map on the closure.
  rw [show A = ⟨_, integral_linHom_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ hφ
    hχφ hσΦ hτΨ hσ hτ hq μ T.property⟩ from Subtype.ext hA]
  exact apply_integral_of_isClosed (LinearMap.isClosed_rangeClosure _) hT
    _ ⟨LinearMap.applyₗ v ∘ₗ LinearMap.proj ξ ∘ₗ LinearMap.proj x ∘ₗ Submodule.subtype _ ∘ₗ
      sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq,
      continuous_apply_sectionClassicalClosurePrincipalSymbol _ _ _ _ _ _ _ _ _ _ _ _ hψ hρψ hφ hχφ
        m s hq x ξ (LinearMap.applyₗ v)⟩

end ConstSMul

omit [CompactSpace M] [MulAction G M] in
/-- **The average is equivariant.** For a left-invariant measure `μ` on `G`, such as the normalized
Haar measure of a compact group, the average `∫ τ g ∘ T ∘ σ g⁻¹ dμ(g)` of any operator
`T : H^s(M; E) → H^q(M; F)` commutes with `G`. -/
theorem integral_linHom_comp_sectionChartSobolevRepresentation [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q)
    (h : G) :
    (∫ g, linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g T ∂μ) ∘L
        sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s h =
      sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q h ∘L
        ∫ g, linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
          (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g T ∂μ :=
  (mem_linHom_invariants_iff_isIntertwining _ _ _).1 (integral_apply_mem_invariants μ
    (linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
      (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q)) T) h

/-! ### Haar averages -/

section Average

variable [NeZero n]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
  (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)

include hΦ hΨ hσΦ hτΨ

omit [CompactSpace M] [IsTopologicalGroup G] in
/-- **Conjugation is norm continuous on the closure of the operators of order `m`.** Let a compact
Lie group `G` act smoothly on a compact manifold `M` of positive dimension, and by smooth isometric
actions on `E` and `F`. For an operator `T` in the closure of the operators of order `m`, the
conjugates `τ g ∘ T ∘ σ g⁻¹` depend continuously on `g` in the operator norm: `T` is a continuous
vector of the representation of `G` by conjugation. This is the hypothesis on `T` in
`ContRepresentation.averageOperator_eq_integral_linHom`. -/
theorem mem_continuousVectors_linHom_of_mem_sectionClassicalPseudodifferentialOperatorClosure
    {T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q}
    (hT : T ∈ sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ
      hρψ m s hq) :
    T ∈ (linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
      (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q)).continuousVectors := by
  refine closure_sectionChartSobolevExtension_subset_continuousVectors_linHom hψ hρψ hφ hχφ hΦ hΨ
    hσΦ hτΨ hσ hτ hq.le (closure_mono ?_ ((LinearMap.mem_rangeClosure_iff _).1 hT))
  rintro _ ⟨P, rfl⟩
  exact ⟨P, P.property, (sectionChartSobolevExtensionLinearMap_apply ..).symm⟩

variable [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] in
/-- **The principal symbol of an average over a compact Lie group.** Let a compact Lie group `G` act
smoothly on a compact manifold `M` of positive dimension, and by smooth isometric actions on `E` and
`F`. Let `T` lie in the closure of the operators of order `m`, and let
`A = ∫ τ g ∘ T ∘ σ g⁻¹ dμ(g)` be its average against a finite measure `μ`, such as the normalized
Haar measure. Then the symbol of `A` is the average of that of `T`:
`σ_m(A)(x, ξ) v = ∫ Ψ_g(x) (σ_m(T)(g⁻¹x, ξ ∘ dg) (Φ_g(x)⁻¹ v)) dμ(g)`. -/
theorem sectionClassicalClosurePrincipalSymbol_apply_eq_integral {μ : Measure G} [IsFiniteMeasure μ]
    {T A : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq}
    (hA : A.val = ∫ g, linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g T.val ∂μ)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v : E x) :
    (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
        hq A).val x ξ v =
      ∫ g, Ψ g x ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ
        hχφ m s hq T).val (g⁻¹ • x)
        (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
          (g • · : M → M) (g⁻¹ • x)))
        ((Φ.linearIsometryEquiv g x).symm v)) ∂μ := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M := ContMDiffSMul.contMDiffConstSMul IG
  have hc : Continuous fun g ↦
      linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g T.val :=
    mem_continuousVectors.1
      (mem_continuousVectors_linHom_of_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ
        hφ hχφ hσΦ hτΨ hσ hτ hq hΦ hΨ T.property)
  have hT := hc.continuousOn.integrableOn_compact' (μ := μ) isCompact_univ MeasurableSet.univ
  exact sectionClassicalClosurePrincipalSymbol_apply_eq_integral_of_integrable hψ hρψ hφ hχφ hσΦ hτΨ
    hσ hτ hq (integrableOn_univ.1 hT) hA x ξ v

/-- **Averaging and invariant symbols.** For smooth isometric actions of a compact Lie group `G`
as in `TauCeti.sectionClassicalClosurePrincipalSymbol_apply_eq_integral`, the Haar average of an
operator `T` in the closure of the operators of order `m` differs from `T` by a compact operator
exactly when the symbol of `T` is invariant under `G`. -/
theorem isCompactOperator_integral_linHom_sub_iff
    (T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq) :
    IsCompactOperator ((∫ g, linHom (sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s)
        (sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q) g T.val
          ∂haarProb G) - T.val) ↔
      ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E (g⁻¹ • x)),
        Ψ g x ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ
          hχφ m s hq T).val (g⁻¹ • x)
          (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
            (g • · : M → M) (g⁻¹ • x))) w) =
        (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
          hq T).val x ξ (Φ g x w) := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M := ContMDiffSMul.contMDiffConstSMul IG
  rw [← sectionClassicalClosurePrincipalSymbol_eq_iff hψ hρψ hφ hχφ m s hq (T := ⟨_,
    integral_linHom_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ hφ hχφ hσΦ hτΨ hσ
      hτ hq _ T.property⟩)]
  refine ⟨fun h g x ξ w ↦ ?_, fun h ↦ Subtype.ext <| funext fun x ↦ funext fun ξ ↦
    LinearMap.ext fun v ↦ ?_⟩
  · rw [← h]
    exact apply_sectionClassicalClosurePrincipalSymbol_eq_of_comp_eq hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq
      (integral_linHom_comp_sectionChartSobolevRepresentation hψ hρψ hφ hχφ hσ hτ _ T.val g) x ξ w
  · have : CompleteSpace (F x) :=
      have := VectorBundle.finiteDimensional ℂ W F x
      FiniteDimensional.completeSpace ℂ (F x)
    rw [sectionClassicalClosurePrincipalSymbol_apply_eq_integral hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq hΦ
      hΨ (T := T) rfl]
    simp [h]

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]

/-- **The symbols of equivariant limits are the invariant symbols.** Let a compact Lie group `G` act
smoothly on a compact manifold `M` of positive dimension, and by smooth isometric actions on `E` and
`F`. A continuous positively homogeneous symbol `S` of degree `m` from `E` to `F` is the principal
symbol of an operator `H^s(M; E) → H^q(M; F)`, `q = s - m`, that commutes with `G` and is a limit in
the operator norm of classical pseudodifferential operators of order `m`, exactly when `S` is
invariant: `Ψ_g(x) ∘ S(g⁻¹x, ξ ∘ dg) = S(x, ξ) ∘ Φ_g(x)`. Such an operator is even a limit of
classical operators that commute with `G`, by
`TauCeti.closure_sectionChartSobolevExtension_inter_intertwining`. -/
theorem exists_comp_eq_and_sectionClassicalClosurePrincipalSymbol_eq_iff
    {S : continuousSectionHomogeneousCotangentSymbols n V E W F m} :
    (∃ T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
        m s hq,
      (∀ g, T.val ∘L sectionChartSobolevRepresentation he ψ t ρ hρ b hψ hρψ σ hσ s g =
        sectionChartSobolevRepresentation he' φ t' χ hχ b' hφ hχφ τ hτ q g ∘L T.val) ∧
      sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
        hq T = S) ↔
      ∀ g x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (w : E (g⁻¹ • x)),
        Ψ g x (S.val (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
          (g • · : M → M) (g⁻¹ • x))) w) =
          S.val x ξ (Φ g x w) := by
  borelize G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M := ContMDiffSMul.contMDiffConstSMul IG
  refine ⟨?_, fun hS ↦ ?_⟩
  · rintro ⟨T, hT, rfl⟩ g x ξ w
    exact apply_sectionClassicalClosurePrincipalSymbol_eq_of_comp_eq hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq
      (hT g) x ξ w
  · obtain ⟨T, rfl⟩ := sectionClassicalClosurePrincipalSymbol_surjective (t := t) (hρ := hρ)
      (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hq S
    exact ⟨⟨_, integral_linHom_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ hφ hχφ
        hσΦ hτΨ hσ hτ hq _ T.property⟩,
      integral_linHom_comp_sectionChartSobolevRepresentation hψ hρψ hφ hχφ hσ hτ _ T.val,
      (sectionClassicalClosurePrincipalSymbol_eq_iff hψ hρψ hφ hχφ m s hq).2
        ((isCompactOperator_integral_linHom_sub_iff hψ hρψ hφ hχφ hσΦ hτΨ hσ hτ hq hΦ hΨ T).2 hS)⟩

end Average

end TauCeti
