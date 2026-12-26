/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.ClassicalOperator
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Inverse
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# The one-parameter group of real powers of a positive elliptic operator on a bundle

Let `E` be a smooth complex vector bundle with a smooth Hermitian metric over a compact manifold
`M` of positive dimension, `μ` a finite measure on `M` with a smooth positive density, and
`P : Γ(E) → Γ(E)` an elliptic classical pseudodifferential operator of order `d > 0`. Suppose that
the realization `A` of `P` in `L²(E, μ)` with domain `H^d(M; E)` is self-adjoint, strictly positive
and has compact resolvent. Its spectral powers `A^{-σ}` (`LinearPMap.negPow`) and `A^σ`
(`LinearPMap.posPow`), `σ ≥ 0`, are given on smooth sections by classical pseudodifferential
operators of orders `-d σ` and `d σ`. This file assembles them into the **real powers** of `P` on
the smooth sections: a homomorphism `z ↦ P^z` from the additive group of real numbers to the
invertible operators on `Γ(E)`, with

* `P^1 = P`;
* `P^z` elliptic classical of order `d z`, with principal symbol `σ_d(P)(x, ξ) ^ z`
  (`TauCeti.sectionSymbolRpow`), for every real `z`;
* `P^z = A^z` on smooth sections, for both signs of `z`.

So `P^z P^w = P^{z + w}` and `(P^z)⁻¹ = P^{-z}` hold for all real `z` and `w`, as identities between
operators on `Γ(E)`, whereas in `L²(E, μ)` they only hold on the domains of the unbounded powers.

The powers `T_σ` and `S_σ` of exponents `-σ` and `σ` on smooth sections inherit
`T_{σ + τ} = T_σ T_τ` and `S_σ T_σ = T_σ S_σ = 1` from the spectral powers, since a smooth section
is determined by its class in `L²(E, μ)`. Hence `σ ↦ S_σ` is a homomorphism from the additive monoid
of nonnegative reals to the invertible operators, and it extends uniquely to all reals by
`P^z = S_{z⁺} (S_{z⁻})⁻¹`. An invertible classical operator whose inverse has the opposite order is
elliptic
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_neg_iff_isSectionClassicalElliptic`).

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_monoidHom_rpow`: the group of real powers of `P`.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers of an elliptic operator and their symbols).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions NNReal InnerProductSpace

namespace TauCeti

/-- A homomorphism from the additive monoid of nonnegative reals to a group extends to the
additive group of real numbers. -/
private theorem exists_monoidHom_real_eq {G : Type*} [Group G] (U : Multiplicative ℝ≥0 →* G) :
    ∃ Λ : Multiplicative ℝ →* G, ∀ σ : ℝ≥0, Λ (.ofAdd (σ : ℝ)) = U (.ofAdd σ) := by
  have hU (σ τ : ℝ≥0) : U (.ofAdd σ) * U (.ofAdd τ) = U (.ofAdd (σ + τ)) := by
    rw [ofAdd_add, map_mul]
  have hc (σ τ : ℝ≥0) : Commute (U (.ofAdd σ)) (U (.ofAdd τ))⁻¹ :=
    Commute.inv_right (by rw [Commute, SemiconjBy, hU, hU, add_comm])
  -- `U σ (U τ)⁻¹` only depends on `σ - τ`.
  have hwd {σ τ σ' τ' : ℝ≥0} (h : σ + τ' = σ' + τ) :
      U (.ofAdd σ) * (U (.ofAdd τ))⁻¹ = U (.ofAdd σ') * (U (.ofAdd τ'))⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← (hc τ τ').eq, ← mul_assoc, hU, ← h, ← hU,
      mul_inv_cancel_right]
  have hz (z : ℝ) : (z.toNNReal : ℝ) - (-z).toNNReal = z := by simp
  refine ⟨.mk' (fun z ↦ U (.ofAdd z.toAdd.toNNReal) * (U (.ofAdd (-z.toAdd).toNNReal))⁻¹)
    fun z w ↦ ?_, fun σ ↦ ?_⟩
  · set a := z.toAdd
    set b := w.toAdd
    have key : (a + b).toNNReal + ((-b).toNNReal + (-a).toNNReal) =
        a.toNNReal + b.toNNReal + (-(a + b)).toNNReal := by
      apply NNReal.coe_injective
      push_cast
      linarith [hz a, hz b, hz (a + b)]
    rw [toAdd_mul, hwd key, ← hU, ← hU, mul_inv_rev, mul_assoc, mul_assoc,
      ← mul_assoc (U (.ofAdd b.toNNReal)), (hc _ _).eq, mul_assoc]
  · simp [Real.toNNReal_of_nonpos]

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E] {d : ℝ}
  {P : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}

/-- The realization of `P` in `L²(E, μ)`, with domain `H^d(M; E)` read through the chart and frame
data `e`, `ψ`, `t`, `ρ`, `b`. -/
local notation "𝒜" hd:max => sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b
  hψ hρψ P hd

namespace IsSectionClassicalElliptic

/-- **The operators `A^{-σ}` and `A^σ` on smooth sections, with their algebra.** There are classical
operators `T σ` of order `-d σ` and `S σ` of order `d σ` which are `A^{-σ}` and `A^σ` on smooth
sections, and they satisfy `T 0 = 1`, `T (σ + τ) = T σ T τ` and `S σ T σ = T σ S σ = 1`. -/
private theorem exists_negPow_posPow_mul_eq_one
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hd : 0 < d) (hA : IsSelfAdjoint (𝒜 hd.le)) (h : (𝒜 hd.le).HasCompactResolvent)
    (hpos : ∀ u : (𝒜 hd.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hd.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hd.le).ker = ⊥) :
    ∃ T S : ℝ≥0 → Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ σ : ℝ≥0, T σ ∈ sectionClassicalPseudodifferentialOperators (-(d * σ)) ∧
        S σ ∈ sectionClassicalPseudodifferentialOperators (d * σ)) ∧
      (∀ σ u, (𝒜 hd.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ (T σ u)) ∧
      (∀ σ u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 hd.le).posPow hA h σ).domain,
        (𝒜 hd.le).posPow hA h σ ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ (S σ u)) ∧
      T 0 = 1 ∧ (∀ σ τ, T (σ + τ) = T σ * T τ) ∧ (∀ σ, S σ * T σ = 1) ∧ ∀ σ, T σ * S σ = 1 := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨_, _, he₀, _, _, -, hc, hφ₀, -⟩ :=
    exists_sum_cutoffPullback_eq_one_and_source_subset_baseSet (EM := CoordinateSpace n) (M := M)
      V E
  choose T hT hTA using hPe.exists_mem_sectionClassicalPseudodifferentialOperators_negPow hμ hψ hρψ
    he₀ hc hφ₀ hE hP hd hA h hpos hker
  choose S hS hSA using hPe.exists_mem_sectionClassicalPseudodifferentialOperators_posPow hμ hψ hρψ
    he₀ hc hφ₀ hE hP hd hA h hpos hker
  have hinj := ContMDiffSection.toLp_injective (F := V) (E := E)
    (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ
  refine ⟨T, S, fun σ ↦ ⟨hT σ, hS σ⟩, hTA, hSA, LinearMap.ext fun u ↦ hinj ?_,
    fun σ τ ↦ LinearMap.ext fun u ↦ hinj ?_, fun σ ↦ LinearMap.ext fun u ↦ hinj ?_,
    fun σ ↦ LinearMap.ext fun u ↦ hinj ?_⟩
  · rw [← hTA, LinearPMap.negPow_zero hpos]
    simp
  · rw [← hTA, LinearPMap.negPow_add hpos, mul_apply_eq_comp, mul_apply_eq_comp, ← hTA, ← hTA]
  · obtain ⟨hu, hSu⟩ := hSA σ (T σ u)
    rw [mul_apply_eq_comp, ← hSu, one_apply_eq_self]
    exact (LinearPMap.posPow_apply_eq_iff hpos hker σ _ _).2 (hTA σ u).symm
  · obtain ⟨hu, hSu⟩ := hSA σ u
    rw [mul_apply_eq_comp, ← hTA, ← hSu, one_apply_eq_self]
    exact LinearPMap.negPow_posPow hpos hker σ ⟨_, hu⟩

/-- **The group of real powers of a positive elliptic operator on a bundle.** Let `E` carry a
Hermitian metric whose real part is a smooth Riemannian metric, over a compact manifold of positive
dimension, let `μ` be a finite measure with a smooth positive density, and let `P : Γ(E) → Γ(E)` be
an elliptic classical pseudodifferential operator of order `d > 0` whose realization `A` in
`L²(E, μ)` with domain `H^d(M; E)` is self-adjoint, strictly positive and has compact resolvent.
Then there is a homomorphism `z ↦ P^z` from the additive group of real numbers to the invertible
operators on `Γ(E)` such that

* `P^1 = P`;
* for every real `z`, `P^z` is an elliptic classical pseudodifferential operator of order `d z`,
  with principal symbol `σ_d(P)(x, ξ) ^ z`;
* for every real `σ ≥ 0`, `P^{-σ}` is the spectral power `A^{-σ}` on smooth sections, every smooth
  section lies in the domain of `A^σ`, and `P^σ` is `A^σ` there. -/
theorem exists_monoidHom_rpow
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d) (hPe : IsSectionClassicalElliptic d P)
    (hd : 0 < d) (hA : IsSelfAdjoint (𝒜 hd.le)) (h : (𝒜 hd.le).HasCompactResolvent)
    (hpos : ∀ u : (𝒜 hd.le).domain, 0 ≤ RCLike.re ⟪(𝒜 hd.le) u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (𝒜 hd.le).ker = ⊥) :
    ∃ Λ : Multiplicative ℝ →* (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ,
      (Λ (.ofAdd 1)).val = P ∧
      (∀ z : ℝ, (Λ (.ofAdd z)).val ∈ sectionClassicalPseudodifferentialOperators (d * z) ∧
        IsSectionClassicalElliptic (d * z) (Λ (.ofAdd z)).val ∧
        ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
          sectionClassicalPrincipalSymbol (d * z) (Λ (.ofAdd z)).val x ξ =
            sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) z x ξ) ∧
      (∀ (σ : ℝ≥0) u, (𝒜 hd.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) =
        ContMDiffSection.toLp 2 μ ((Λ (.ofAdd (-(σ : ℝ)))).val u)) ∧
      ∀ (σ : ℝ≥0) u, ∃ hu : ContMDiffSection.toLp 2 μ u ∈ ((𝒜 hd.le).posPow hA h σ).domain,
        (𝒜 hd.le).posPow hA h σ ⟨_, hu⟩ =
          ContMDiffSection.toLp 2 μ ((Λ (.ofAdd (σ : ℝ))).val u) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  obtain ⟨_, _, he₀, _, _, -, hc, hφ₀, -⟩ :=
    exists_sum_cutoffPullback_eq_one_and_source_subset_baseSet (EM := CoordinateSpace n) (M := M)
      V E
  obtain ⟨T, S, hTS, hTA, hSA, hT0, hTadd, hST, hTS1⟩ :=
    hPe.exists_negPow_posPow_mul_eq_one hE hP hd hA h hpos hker
  -- `σ ↦ (S σ, T σ)` is a homomorphism to the invertible operators.
  let U : Multiplicative ℝ≥0 →* (Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)ˣ :=
    { toFun σ := ⟨S σ.toAdd, T σ.toAdd, hST _, hTS1 _⟩
      map_one' := inv_injective <| Units.ext <| by simpa using hT0
      map_mul' σ τ := inv_injective <| Units.ext <| by
        simpa [add_comm] using hTadd τ.toAdd σ.toAdd }
  obtain ⟨Λ, hΛ⟩ := exists_monoidHom_real_eq U
  have hΛS (σ : ℝ≥0) : (Λ (.ofAdd (σ : ℝ))).val = S σ := by rw [hΛ]; rfl
  have hΛT (σ : ℝ≥0) : (Λ (.ofAdd (-(σ : ℝ)))).val = T σ := by rw [ofAdd_neg, map_inv, hΛ]; rfl
  -- Order and symbol, for the two signs of the exponent.
  have hΛz (z : ℝ) : (Λ (.ofAdd z)).val ∈ sectionClassicalPseudodifferentialOperators (d * z) ∧
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
        sectionClassicalPrincipalSymbol (d * z) (Λ (.ofAdd z)).val x ξ =
          sectionSymbolRpow V (sectionClassicalPrincipalSymbol d P) z x ξ := by
    obtain ⟨σ, rfl | rfl⟩ : ∃ σ : ℝ≥0, z = σ ∨ z = -σ := by
      rcases le_total 0 z with hz | hz
      · exact ⟨⟨z, hz⟩, .inl rfl⟩
      · exact ⟨⟨-z, neg_nonneg.2 hz⟩, .inr (neg_neg z).symm⟩
    · rw [hΛS]
      exact ⟨(hTS σ).2, hPe.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_of_posPow hμ hψ hρψ
        he₀ hc hφ₀ hE hP hd hA h hpos hker (hSA σ)⟩
    · rw [hΛT, mul_neg]
      exact ⟨(hTS σ).1, hPe.sectionClassicalPrincipalSymbol_eq_sectionSymbolRpow_neg_of_negPow hμ hψ
        hρψ he₀ hc hφ₀ hE hP hd hA h hpos hker (hTA σ)⟩
  refine ⟨Λ, LinearMap.ext fun u ↦ ContMDiffSection.toLp_injective 2 μ ?_, fun z ↦
    ⟨(hΛz z).1, ?_, (hΛz z).2⟩, fun σ u ↦ by rw [hTA, hΛT], fun σ u ↦ by rw [hΛS]; exact hSA σ u⟩
  · -- `A^1 = A`, and `A` is `P` on smooth sections.
    obtain ⟨hu, hSu⟩ := hSA 1 u
    rw [← NNReal.coe_one, hΛS, ← hSu,
      ← sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hd.le hP]
    apply (LinearPMap.ext_iff.1 (LinearPMap.posPow_one hpos hker)).2
  · -- The inverse `P^{-z}` has the opposite order.
    refine (mem_sectionClassicalPseudodifferentialOperators_neg_iff_isSectionClassicalElliptic rfl
      (hΛz z).1 (Q := (Λ (.ofAdd (-z))).val) ?_).1 (by simpa using (hΛz (-z)).1)
    rw [← Module.End.mul_eq_comp, ← Units.val_mul, ← map_mul, ← ofAdd_add, neg_add_cancel,
      ofAdd_zero, map_one, Units.val_one, Module.End.one_eq_id]

end IsSectionClassicalElliptic

end TauCeti
