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
(`IsContMDiffRiemannianBundle.ofModelFiberContinuousLinearEquiv`). The identification of the two
spaces of sections is an invertible operator of order `0` with symbol the identity, so the powers
constructed for the Euclidean model fibre serve for the original one.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_monoidHom_rpow_of_forall_integral_inner_eq`: the group
  of real powers of `P`.
* `TauCeti.IsSectionClassicalElliptic.eq_of_forall_apply_eq_of_apply_eq_smul`: operators on smooth
  sections are determined by the action of their formal adjoints on the eigensections of `P`.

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

/-- **Operators with formal adjoints are determined by the eigensections of `P`.** Let
`P : Γ(E) → Γ(E)` be a formally self-adjoint elliptic classical pseudodifferential operator of order
`d > 0` on a bundle with a smooth Hermitian metric over a compact manifold. If `S` and `T` are
linear operators on `Γ(E)` with formal adjoints `S'` and `T'`, and `S'` and `T'` agree on the
eigensections of `P` with real eigenvalues, then `S = T`. In particular a formally self-adjoint
operator is determined by its action on the eigensections of `P`. -/
theorem eq_of_forall_apply_eq_of_apply_eq_smul (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hd : 0 < d) (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
    {S S' T T' : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hS : ∀ u v, ∫ x, ⟪S u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, S' v x⟫_ℂ ∂μ)
    (hT : ∀ u v, ∫ x, ⟪T u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, T' v x⟫_ℂ ∂μ)
    (h : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (lam : ℝ), P u = (lam : ℂ) • u →
      S' u = T' u) : S = T := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hE
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- `S u` and `T u` have the same coefficients in the eigenbasis of `P`.
  obtain ⟨κ, B, w, lam, hB, -⟩ := hPe.exists_hilbertBasis_toLp_eq hμ hE hP hd hPP
  refine LinearMap.ext fun u ↦ ContMDiffSection.toLp_injective 2 μ <| B.repr.injective <|
    lp.ext <| funext fun k ↦ ?_
  rw [B.repr_apply_apply, B.repr_apply_apply, (hB k).1, ← inner_conj_symm,
    ← inner_conj_symm _ (ContMDiffSection.toLp 2 μ (T u)), ContMDiffSection.inner_toLp,
    ContMDiffSection.inner_toLp, hS, hT, h _ _ (hB k).2]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- An eigenvalue of a nonnegative injective operator for a nonzero smooth section is positive. -/
private theorem pos_of_apply_eq_smul [ContinuousFiberNorm V E] [SecondCountableTopology M]
    [μ.IsOpenPosMeasure] (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ))
    (hker : Function.Injective P) {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} (hu0 : u ≠ 0)
    {lam : ℝ} (hu : P u = (lam : ℂ) • u) : 0 < lam := by
  have h0 : 0 < ‖ContMDiffSection.toLp 2 μ u‖ ^ 2 := by
    have := (map_ne_zero_iff _ (ContMDiffSection.toLp_injective (F := V) (E := E)
      (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ)).2 hu0
    positivity
  have h := hPnn u
  rw [← ContMDiffSection.inner_toLp, hu, map_smul, inner_smul_left, Complex.conj_ofReal,
    RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at h
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left h h0) fun hlam ↦ hu0 (hker ?_)
  rw [hu, ← hlam, Complex.ofReal_zero, map_zero]
  exact zero_smul ℂ u

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [BorelSpace M]
  [IsFiniteMeasure μ] [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  in
/-- Formal self-adjointness and the action on the eigensections of `P` pass from the negative
exponents to all exponents of a group of operators, since the eigenvalues of `P` are positive. -/
private theorem forall_real_of_forall_neg
    {Λ : Multiplicative ℝ →* (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ}
    (hpos : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, u ≠ 0 →
      ∀ lam : ℝ, P u = (lam : ℂ) • u → 0 < lam)
    (hsymm : ∀ (σ : ℝ≥0) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∫ x, ⟪(Λ (.ofAdd (-(σ : ℝ)))).val u x, v x⟫_ℂ ∂μ =
        ∫ x, ⟪u x, (Λ (.ofAdd (-(σ : ℝ)))).val v x⟫_ℂ ∂μ)
    (heig : ∀ (σ : ℝ≥0) (lam : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯), P u = (lam : ℂ) • u →
      (Λ (.ofAdd (-(σ : ℝ)))).val u = ((lam ^ (-(σ : ℝ)) : ℝ) : ℂ) • u) :
    (∀ (z : ℝ) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∫ x, ⟪(Λ (.ofAdd z)).val u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, (Λ (.ofAdd z)).val v x⟫_ℂ ∂μ) ∧
    ∀ (z lam : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯), P u = (lam : ℂ) • u →
      (Λ (.ofAdd z)).val u = ((lam ^ z : ℝ) : ℂ) • u := by
  -- `Λ z` and `Λ (-z)` are inverse to each other.
  have hinv (z : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      (Λ (.ofAdd z)).val ((Λ (.ofAdd (-z))).val u) = u := by
    rw [← mul_apply_eq_comp, ofAdd_neg, map_inv, Units.mul_inv, one_apply_eq_self]
  have hz (z : ℝ) : ∃ σ : ℝ≥0, z = σ ∨ z = -σ := by
    rcases le_total 0 z with hz | hz
    · exact ⟨⟨z, hz⟩, .inl rfl⟩
    · exact ⟨⟨-z, neg_nonneg.2 hz⟩, .inr (neg_neg z).symm⟩
  refine ⟨fun z u v ↦ ?_, fun z lam u hu ↦ ?_⟩ <;> obtain ⟨σ, rfl | rfl⟩ := hz z
  · have hinv' := hinv (-σ)
    rw [neg_neg] at hinv'
    simpa only [hinv'] using
      (hsymm σ ((Λ (.ofAdd (σ : ℝ))).val u) ((Λ (.ofAdd (σ : ℝ))).val v)).symm
  · exact hsymm σ u v
  · obtain rfl | hu0 := eq_or_ne u 0
    · rw [map_zero]
      exact (smul_zero _).symm
    have hlam := hpos u hu0 lam hu
    have h := hinv σ u
    rw [heig σ lam u hu, map_smul, Real.rpow_neg hlam.le, Complex.ofReal_inv] at h
    exact (inv_smul_eq_iff₀ (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hlam _).ne')).1 h
  · exact heig σ lam u hu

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
  obtain ⟨Λ, h1, hΛ, hneg, -⟩ := hPe.exists_monoidHom_rpow hE hP hd hA h hpos hker'
  refine ⟨Λ, h1, hΛ, forall_real_of_forall_neg (fun u hu0 lam ↦ pos_of_apply_eq_smul hPnn hker hu0)
    (fun σ u v ↦ ?_) fun σ lam u hu ↦ ContMDiffSection.toLp_injective 2 μ ?_⟩
  · rw [← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp, ← hneg, ← hneg]
    exact (LinearPMap.isSelfAdjoint_negPow σ).isSymmetric _ _
  · rw [← hneg, map_smul]
    exact LinearPMap.negPow_apply_of_apply_eq_smul hpos σ
      ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ hc ψ _ ρ hρ _ hψ hρψ hc ψ _ ρ hρ _ hψ
        hρψ P hd.le u⟩
      (sectionChartSobolevRealization_toLp_of_eq_smul hμ hc ψ _ ρ hρ _ hψ hρψ hd.le hP hu)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- **A Euclidean model fibre.** A bundle `E` with a smooth Hermitian metric and model fibre `V` is
also a bundle with a smooth Hermitian metric for a model fibre `G` which is a complex inner product
space. The smooth sections are the same; `S` is their identification. -/
private theorem exists_innerProductSpace_modelFiber
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G)
      (_ : FiniteDimensional ℂ G) (_ : TopologicalSpace (TotalSpace G E)) (_ : FiberBundle G E)
      (_ : VectorBundle ℝ G E) (_ : VectorBundle ℂ G E)
      (_ : ContMDiffVectorBundle ∞ G E 𝓘(ℝ, CoordinateSpace n))
      (S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
       IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ G E) ∧ ∀ u x, S u x = u x := by
  obtain ⟨G, _, _, _, ⟨L⟩⟩ : ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G),
      FiniteDimensional ℂ G ∧ Nonempty (V ≃L[ℂ] G) :=
    ⟨EuclideanSpace ℂ (Fin (Module.finrank ℂ V)), inferInstance, inferInstance, inferInstance,
      ⟨.ofFinrankEq (by simp)⟩⟩
  have : FiniteDimensional ℝ V := .complexToReal V
  -- `L` as a real equivalence. Unlike `ContinuousLinearEquiv.restrictScalars'`, this has the
  -- underlying map of `L` by definition, so both give the same fibre bundle structure.
  let L' : V ≃L[ℝ] G := (L.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  let := totalSpaceModelFiberInduced V G E
  have hi := isInducing_totalSpaceModelFiberInduced V G E
  let : FiberBundle G E := .ofModelFiberHomeomorph V L.toHomeomorph hi
  have : VectorBundle ℝ G E :=
    VectorBundle.ofModelFiberContinuousLinearEquiv V L' hi
  have : VectorBundle ℂ G E :=
    VectorBundle.ofModelFiberContinuousLinearEquiv V L hi
  have hsmooth (u : ∀ x, E x) := contMDiff_modelFiber_section_iff (J := 𝓘(ℝ, CoordinateSpace n))
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) L' hi (f := id) (s := u)
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    ContMDiffVectorBundle.ofModelFiberContinuousLinearEquiv L' hi,
    { toFun u := ⟨u, (hsmooth u).1 u.contMDiff⟩
      invFun u := ⟨u, (hsmooth u).2 u.contMDiff⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl },
    (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
     IsContMDiffRiemannianBundle.ofModelFiberContinuousLinearEquiv L' hi), fun _ _ ↦ rfl⟩

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Classical operators on `Γ(E)`, their ellipticity and their principal symbols do not depend on
the model fibre of `E`: they are preserved by the identification `S` of the smooth sections for two
model fibres. -/
private theorem conj_of_apply_eq
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℝ G E] [VectorBundle ℂ G E]
    [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, CoordinateSpace n)]
    (S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E⟯)
    (hS : ∀ u x, S u x = u x) {m : ℝ} (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    S.conj P ∈ sectionClassicalPseudodifferentialOperators m ∧
      IsSectionClassicalElliptic m (S.conj P) ∧
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        sectionClassicalPrincipalSymbol m (S.conj P) x ξ =
          sectionClassicalPrincipalSymbol m P x ξ := by
  -- `S` and its inverse are linear over the smooth functions: they have order `0`, and symbol the
  -- identity.
  have hS' u x : S.symm u x = u x := by rw [← hS, LinearEquiv.apply_symm_apply]
  have hSf (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u :
      S.toLinearMap (f • u) = f • S.toLinearMap u := ContMDiffSection.ext fun x ↦ by simp [hS]
  have hSf' (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u :
      S.symm.toLinearMap (f • u) = f • S.symm.toLinearMap u :=
    ContMDiffSection.ext fun x ↦ by simp [hS']
  have hS₀ := mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul hSf
  have hS₀' := mem_sectionClassicalPseudodifferentialOperators_zero_of_map_smul hSf'
  refine ⟨conj_mem_sectionClassicalPseudodifferentialOperators hP S hS₀ hS₀',
    hPe.conj hP S hS₀ hS₀', fun x ξ ↦
      (sectionClassicalPrincipalSymbol_comp_comp hS₀ hP hS₀' x ξ).trans ?_⟩
  obtain rfl | hξ := eq_or_ne ξ 0
  · simp
  rw [sectionClassicalPrincipalSymbol_eq_of_map_smul (L := .id) hSf hξ fun u ↦ hS u x,
    sectionClassicalPrincipalSymbol_eq_of_map_smul (L := .id) hSf' hξ fun u ↦ hS' u x,
    LinearMap.id_comp, LinearMap.comp_id]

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
  obtain ⟨G, _, _, _, _, _, _, _, _, S, hE', hS⟩ := exists_innerProductSpace_modelFiber hE
  have hS' u x : S.symm u x = u x := by rw [← hS, LinearEquiv.apply_symm_apply]
  have hPS u x : S.symm.conj P u x = P (S u) x := hS' _ _
  obtain ⟨hQ, hQe, hσ⟩ := conj_of_apply_eq S.symm hS' hP hPe
  obtain ⟨Λ, h1, hΛ, hsymm, heig⟩ := hQe.exists_monoidHom_rpow_of_innerProductSpace hμ hE' hQ hd
    (fun u v ↦ by simpa only [hPS, hS] using hPP (S u) (S v))
    (fun u ↦ by simpa only [hPS, hS] using hPnn (S u))
    (S.symm.injective.comp (hker.comp S.injective))
  have hΛS z u x : S.conj (Λ z).val u x = (Λ z).val (S.symm u) x := hS _ _
  refine ⟨(LinearMap.GeneralLinearGroup.congrLinearEquiv S).toMonoidHom.comp Λ, ?_, fun z ↦ ?_,
    fun z u v ↦ ?_, fun z lam u hu ↦ ?_⟩
  · refine LinearMap.ext fun u ↦ ContMDiffSection.ext fun x ↦ (hΛS _ u x).trans ?_
    rw [h1, hPS, LinearEquiv.apply_symm_apply]
  · obtain ⟨hz, hze, hzσ⟩ := hΛ z
    obtain ⟨hz', hze', hzσ'⟩ := conj_of_apply_eq S hS hz hze
    refine ⟨hz', hze', fun x ξ ↦ (hzσ' x ξ).trans ((hzσ x ξ).trans ?_)⟩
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
