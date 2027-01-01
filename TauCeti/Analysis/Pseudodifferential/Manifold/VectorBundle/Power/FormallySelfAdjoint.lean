/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rpow
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Group
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ModelFiber
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# The real powers of a formally self-adjoint elliptic operator on smooth sections

Let `E` be a smooth complex vector bundle of finite rank with a smooth Hermitian metric over a
compact manifold `M` of positive dimension, `μ` a finite measure on `M` with a smooth positive
density, and `P : Γ(E) → Γ(E)` an elliptic classical pseudodifferential operator of order `d > 0`
which is formally self-adjoint, nonnegative and injective on smooth sections:

`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, P v⟫ dμ`, `0 ≤ re ∫ ⟪P u, u⟫ dμ`, and `P u = 0` only for `u = 0`.

This file constructs the real powers of `P` from these hypotheses on smooth sections alone: a
homomorphism `z ↦ P^z` from the additive group of real numbers to the invertible operators on
`Γ(E)`, with `P^1 = P` and `P^z` elliptic classical of order `d z` with principal symbol
`σ_d(P)(x, ξ) ^ z`
(`TauCeti.IsSectionClassicalElliptic.exists_monoidHom_rpow_of_forall_integral_inner_eq`).
The statement mentions no charts, frames or unbounded operators in `L²(E, μ)`, and the norm of the
model fibre is arbitrary.

**What determines the powers.** Every `P^z` is formally self-adjoint, and `P^z u = λ^z u` whenever
`P u = λ u`. These two properties determine `P^z`, since `L²(E, μ)` has a Hilbert basis of smooth
eigensections of `P`: if `S` and `T` have formal adjoints `S'` and `T'` that agree on the
eigensections of `P`, then `S u` and `T u` have the same coefficients in the eigenbasis, for every
smooth section `u` (`TauCeti.IsSectionClassicalElliptic.eq_of_forall_apply_eq_of_apply_eq_smul`).
So the powers inherit the symmetries of `P`: conjugating them by a unitary or antiunitary operator
that commutes with `P` gives formally self-adjoint operators with the same action on eigensections.

**The construction.** The realization `A` of `P` in `L²(E, μ)` with domain `H^d(M; E)` is
self-adjoint with compact resolvent. Nonnegativity passes to `A`, as the smooth sections are dense
in `H^d(M; E)`, and so does injectivity, as the kernel of `A` consists of smooth sections. So `A`
has spectral powers, which give the group on smooth sections
(`TauCeti.IsSectionClassicalElliptic.exists_monoidHom_rpow`) when the model fibre of `E` is a
complex inner product space. In general `E` is also a bundle with a Euclidean model fibre, with the
same smooth sections and the same smooth metric
(`IsContMDiffRiemannianBundle.exists_euclideanSpace_modelFiber`). The identification of the two
spaces of sections is an invertible operator of order `0` with symbol the identity, so the powers
constructed for the Euclidean model fibre serve for the original one.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_monoidHom_rpow_of_forall_integral_inner_eq`: the group
  of real powers of `P`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (the eigenbasis) and Chapter II, §§10–11 (the complex powers).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions NNReal InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] {d : ℝ}
  {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

namespace IsSectionClassicalElliptic

/-- The real powers of `P` for a bundle whose model fibre is a complex inner product space: the
powers of the realization of `P` in `L²(E, μ)`. -/
private theorem exists_monoidHom_rpow_of_innerProductSpace [NeZero n]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hd : 0 < d) (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
    (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ)) (hker : Function.Injective P) :
    ∃ Λ : Multiplicative ℝ →* (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ,
      (Λ (.ofAdd 1)).val = P ∧
      (∀ z : ℝ, (Λ (.ofAdd z)).val ∈ sectionClassicalPseudodifferentialOperators (d * z) ∧
        IsSectionClassicalElliptic (d * z) (Λ (.ofAdd z)).val ∧
        ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
          sectionClassicalPrincipalSymbol (d * z) (Λ (.ofAdd z)).val x ξ =
            sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) z x ξ) ∧
      (∀ (z : ℝ) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        ∫ x, ⟪(Λ (.ofAdd z)).val u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, (Λ (.ofAdd z)).val v x⟫_ℂ ∂μ) ∧
      ∀ (z lam : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯), P u = (lam : ℂ) • u →
        (Λ (.ofAdd z)).val u = ((lam ^ z : ℝ) : ℂ) • u := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hE
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Chart and frame data of `E`, defining the realization of `P` in `L²(E, μ)`.
  obtain ⟨_, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  have hc i := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (c i)
  have hA := hPe.isSelfAdjoint_sectionChartSobolevRealization hμ hc ψ _ ρ hρ (Module.finBasis ℂ V)
    hψ hρψ hd.le hE hP hPP
  have h := hPe.hasCompactResolvent_sectionChartSobolevRealization hμ hc ψ _ ρ hρ
    (Module.finBasis ℂ V) hψ hρψ hE hP hd hPP
  have hpos := re_inner_sectionChartSobolevRealization_nonneg (hμ := hμ) (he := hc) (hψ := hψ)
    (hρψ := hρψ) (hρ := hρ) (b := Module.finBasis ℂ V) hd.le hP hPnn
  have hker' := hPe.ker_sectionChartSobolevRealization_eq_map hμ hc ψ _ ρ hρ (Module.finBasis ℂ V)
    hψ hρψ hc ψ _ ρ hρ (Module.finBasis ℂ V) hψ hρψ hP hd.le
  rw [LinearMap.ker_eq_bot.2 hker, Submodule.map_bot] at hker'
  obtain ⟨Λ, h1, hΛ, hneg, hposP⟩ := hPe.exists_monoidHom_rpow hE hP hd hA h hpos hker'
  have hz (z : ℝ) : ∃ σ : ℝ≥0, z = σ ∨ z = -σ := (le_total 0 z).elim
    (fun hz ↦ ⟨⟨z, hz⟩, .inl rfl⟩) fun hz ↦ ⟨⟨-z, neg_nonneg.2 hz⟩, .inr (neg_neg z).symm⟩
  refine ⟨Λ, h1, hΛ, fun z u v ↦ ?_, fun z lam u hu ↦ ?_⟩
  · rw [← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp]
    obtain ⟨σ, rfl | rfl⟩ := hz z
    · -- The positive powers of the realization are self-adjoint.
      obtain ⟨hu, hu'⟩ := hposP σ u
      obtain ⟨hv, hv'⟩ := hposP σ v
      rw [← hu', ← hv']
      exact (LinearPMap.isSelfAdjoint_posPow (hA := hA) (h := h) hpos hker' σ).isFormalAdjoint
        ⟨_, hu⟩ ⟨_, hv⟩
    · rw [← hneg, ← hneg]
      exact (LinearPMap.isSelfAdjoint_negPow σ).isSymmetric _ _
  · -- An eigensection of `P` is an eigenvector of the realization, with the same eigenvalue.
    let e i := trivializationAt V E (c i)
    have hdom := toLp_mem_domain_sectionChartSobolevRealization hμ hc ψ e ρ hρ
      (Module.finBasis ℂ V) hψ hρψ hc ψ e ρ hρ (Module.finBasis ℂ V) hψ hρψ P hd.le u
    have hu' := sectionChartSobolevRealization_toLp_of_eq_smul hμ hc ψ e ρ hρ (Module.finBasis ℂ V)
      hψ hρψ hd.le hP hu
    refine ContMDiffSection.toLp_injective 2 μ ?_
    obtain ⟨σ, rfl | rfl⟩ := hz z
    · obtain ⟨_, hσ⟩ := hposP σ u
      obtain ⟨_, hσ'⟩ := LinearPMap.posPow_apply_of_apply_eq_smul hpos hker' σ ⟨_, hdom⟩ hu'
      rw [← hσ, map_smul]
      exact hσ'
    · rw [← hneg, map_smul]
      exact LinearPMap.negPow_apply_of_apply_eq_smul hpos σ ⟨_, hdom⟩ hu'

/-- **The group of real powers of a formally self-adjoint elliptic operator.** Let `E` be a smooth
complex vector bundle of finite rank with a smooth Hermitian metric over a compact manifold of
positive dimension, let `μ` be a finite measure with a smooth positive density, and let
`P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `d > 0` which is
formally self-adjoint, nonnegative and injective on smooth sections. Then there is a homomorphism
`z ↦ P^z` from the additive group of real numbers to the invertible operators on `Γ(E)` such that

* `P^1 = P`;
* for every real `z`, `P^z` is an elliptic classical pseudodifferential operator of order `d z`,
  with principal symbol `σ_d(P)(x, ξ) ^ z`;
* every `P^z` is formally self-adjoint;
* if `P u = λ u` with `λ` real, then `P^z u = λ ^ z u`.

By `TauCeti.IsSectionClassicalElliptic.eq_of_forall_apply_eq_of_apply_eq_smul` the last two
properties determine the homomorphism. -/
theorem exists_monoidHom_rpow_of_forall_integral_inner_eq [NeZero n]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hd : 0 < d) (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
    (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ)) (hker : Function.Injective P) :
    ∃ Λ : Multiplicative ℝ →* (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ,
      (Λ (.ofAdd 1)).val = P ∧
      (∀ z : ℝ, (Λ (.ofAdd z)).val ∈ sectionClassicalPseudodifferentialOperators (d * z) ∧
        IsSectionClassicalElliptic (d * z) (Λ (.ofAdd z)).val ∧
        ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
          sectionClassicalPrincipalSymbol (d * z) (Λ (.ofAdd z)).val x ξ =
            sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) z x ξ) ∧
      (∀ (z : ℝ) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        ∫ x, ⟪(Λ (.ofAdd z)).val u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, (Λ (.ofAdd z)).val v x⟫_ℂ ∂μ) ∧
      ∀ (z lam : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯), P u = (lam : ℂ) • u →
        (Λ (.ofAdd z)).val u = ((lam ^ z : ℝ) : ℂ) • u := by
  obtain ⟨_, _, _, _, _, S, hE', hS⟩ := hE.exists_euclideanSpace_modelFiber
  have hS' u x : S.symm u x = u x := by rw [← hS, LinearEquiv.apply_symm_apply]
  have hPS u x : S.symm.conj P u x = P (S u) x := by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, hS']
  -- `S` and its inverse act by the identity of the fibres: they have order `0`, and conjugating by
  -- them does not change principal symbols.
  have hS₀ := mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq
    (G := S.toLinearMap) (Φ := fun _ ↦ .id) hS
  have hS₀' := mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq
    (G := S.symm.toLinearMap) (Φ := fun _ ↦ .id) hS'
  have hQ := conj_mem_sectionClassicalPseudodifferentialOperators hP S.symm hS₀' hS₀
  have hQe := hPe.conj hP S.symm hS₀' hS₀
  have hσ x ξ : sectionClassicalPrincipalSymbol d (S.symm.conj P) x ξ =
      sectionClassicalPrincipalSymbol d P x ξ :=
    sectionClassicalPrincipalSymbol_conj_of_apply_eq hP (L := fun x ↦ .refl ℂ (E x)) hS' x ξ
  obtain ⟨Λ, h1, hΛ, hsymm, heig⟩ := hQe.exists_monoidHom_rpow_of_innerProductSpace hμ hE' hQ hd
    (fun u v ↦ by simpa only [hPS, hS] using hPP (S u) (S v))
    (fun u ↦ by simpa only [hPS, hS] using hPnn (S u))
    (fun u v huv ↦ S.injective <| hker <| S.symm.injective <| by
      simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm] using huv)
  have hΛS z u x : S.conj (Λ z).val u x = (Λ z).val (S.symm u) x := by
    rw [LinearEquiv.conj_apply_apply, hS]
  -- The witness is `Λ` conjugated by `S`, at the level of units.
  let Λ' := (LinearMap.GeneralLinearGroup.congrLinearEquiv S).toMonoidHom.comp Λ
  have hval z : (Λ' z).val = S.conj (Λ z).val := LinearMap.ext fun u ↦ by
    simp [Λ', LinearEquiv.conj_apply_apply]
  refine ⟨Λ', ?_, fun z ↦ ?_, fun z u v ↦ ?_, fun z lam u hu ↦ ?_⟩ <;> simp only [hval]
  · refine LinearMap.ext fun u ↦ ContMDiffSection.ext fun x ↦ (hΛS _ u x).trans ?_
    rw [h1, hPS, LinearEquiv.apply_symm_apply]
  · obtain ⟨hz, hze, hzσ⟩ := hΛ z
    refine ⟨conj_mem_sectionClassicalPseudodifferentialOperators hz S hS₀ hS₀',
      hze.conj hz S hS₀ hS₀', fun x ξ ↦ (sectionClassicalPrincipalSymbol_conj_of_apply_eq hz
        (L := fun x ↦ .refl ℂ (E x)) hS x ξ).trans ((hzσ x ξ).trans ?_)⟩
    obtain rfl | hξ := eq_or_ne ξ 0
    · simp
    have := VectorBundle.finiteDimensional ℂ V E x
    rw [sectionSymbolRpow_of_ne_zero z hξ, sectionSymbolRpow_of_ne_zero z hξ, hσ]
  · have h := hsymm z (S.symm u) (S.symm v)
    simp only [← hΛS, hS'] at h
    exact h
  · have h := heig z lam (S.symm u) (by
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, hu,
        map_smul])
    exact (LinearEquiv.conj_apply_apply S _ u).trans
      (by rw [h, map_smul, LinearEquiv.apply_symm_apply])

end IsSectionClassicalElliptic

end TauCeti
