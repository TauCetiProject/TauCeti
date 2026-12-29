/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Classical
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Smoothing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.HaarAverage

/-!
# Haar averages of operators between bundles are equivariant

Let a compact group `G` which is a manifold, for instance a compact Lie group, act on a compact
manifold `M` of positive dimension, preserving a measure `μ` with smooth nonvanishing densities in
the charts, and on smooth complex vector bundles `E` and `F` of finite rank over `M` by linear
isometries of the fibres covering this action (`TauCeti.IsometricBundleAction`), written
`Φ g y : E_{g⁻¹ y} → E_y` and `Ψ g y : F_{g⁻¹ y} → F_y`. For an operator `P : Γ(E) → Γ(F)` of
order `-∞` the Haar average `∫ g ∘ P ∘ g⁻¹ dν(g)`, for a finite measure `ν` on `G`, is an operator
of order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral`). This
file shows that for a left-invariant `ν`, such as the Haar measure, it is moreover **equivariant**:
it commutes with the actions of `G` on the sections of `E` and `F`
(`exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq` in
`TauCeti`). This is how an operator of order `-∞` between bundles is made equivariant, in the form
of equivariance from which the realizations of equivariant elliptic operators in `L²` commute
with the unitary representations of `G`
(`TauCeti.IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization`).

The same holds for classical pseudodifferential operators of every order `m`, when `G` is
boundaryless and acts on `M` through a group homomorphism `g ↦ ρ g` into the diffeomorphisms, as a
compact Lie group does: the average of an operator of order `m` is an equivariant operator of order
`m` (`exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq`
in `TauCeti`). Here `M` need not be compact, and no measure on `M` is needed. This is the form in
which averaging makes a quantization of an invariant symbol equivariant.

The averaging theorem moves operators through diffeomorphisms `ρ g` of `M` and fibre maps
`Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x`, which are asked to be smooth in trivializations jointly in `g` and
the point. Here these are the action of `g`: `ρ g` acts on `M` as `g` does and
`Φ_g(x) (t ((ρ g)⁻¹ x)) = Ψ g x (t (g⁻¹ x))` for every smooth section `t` of `F`. The average then
has the form to which the equivariance of Haar averages
(`TauCeti.IsometricBundleAction.apply_eq_apply_inv_smul_of_forall_apply_eq_integral`) applies.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [NeZero n]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  [T2Space G] [IsManifold IG ∞ G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [Group G] [MulAction G M] [MeasurableMul G] (ν : Measure G) [IsFiniteMeasure ν]
  [ν.IsMulLeftInvariant]

/-- **The Haar average of an operator of order `-∞` between bundles is an equivariant operator of
order `-∞`.** Let a compact manifold `G` with a group structure act on a compact manifold `M` of
positive dimension, preserving a measure `μ` with smooth nonvanishing densities in the charts, and
on the bundles `E` and `F` by linear isometries `Φa` and `Ψa` of the fibres. Read this action
through diffeomorphisms `ρ g` of `M` and fibre maps `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` smooth in trivializations jointly in `g` and the point, with
`Φ_g(x) (t ((ρ g)⁻¹ x)) = Ψa g x (t (g⁻¹ • x))` for smooth sections `t` of `F`, and let `σ g` move
smooth sections of `E` by `g⁻¹`. For a finite left-invariant measure `ν` on `G` and an operator `P`
of order `-∞`, there is an operator `Q` of order `-∞` which is the average of the moved operators,
`φ (Q s x) = ∫ φ (Ψa g x (P (σ g s) (g⁻¹ • x))) dν(g)` for every continuous linear functional `φ`
on `F_x`, and which commutes with the actions: if `v y = Φa h y (u (h⁻¹ • y))` for all `y`, then
`Q v y = Ψa h y (Q u (h⁻¹ • y))`. -/
theorem
    exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq
    [CompactSpace M]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    {ρ : G → (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
    (hμρ : ∀ g, MeasurePreserving (ρ g) μ μ)
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    (Φa : IsometricBundleAction ℂ V E G) (Ψa : IsometricBundleAction ℂ W F G)
    (hΦa : ∀ g (t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      Φ g x (t ((ρ g).symm x)) = Ψa g x (t (g⁻¹ • x)))
    (hσa : ∀ g s y, σ g s y = Φa g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧
      (∀ s x (φ : F x →L[ℂ] ℂ), φ (Q s x) = ∫ g, φ (Ψa g x (P (σ g s) (g⁻¹ • x))) ∂ν) ∧
      ∀ (h : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φa h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψa h y (Q u (h⁻¹ • y)) := by
  obtain ⟨Q, hQ, hQν⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral ν hμ hμρ hρ
      hΦ hΨ σ hσ hP
  -- The moved operators of the averaging theorem are those of the actions `Φa` and `Ψa`.
  have hQa (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) :
      φ (Q s x) = ∫ g, φ (Ψa g x (P (σ g s) (g⁻¹ • x))) ∂ν := by
    simp only [hQν, hΦa]
  exact ⟨Q, hQ, hQa, fun h u v hv y ↦
    IsometricBundleAction.apply_eq_apply_inv_smul_of_forall_apply_eq_integral (P := ⇑P)
      (Q := ⇑Q) hσa hQa h hv y⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The Haar average of a classical pseudodifferential operator between bundles is an
equivariant classical operator of the same order.** Let a compact boundaryless manifold `G` with a
group structure act on a manifold `M` of positive dimension by diffeomorphisms `ρ g`, with
`(g, x) ↦ (ρ g)⁻¹ x` smooth, and on the bundles `E` and `F` by linear isometries `Φa` and `Ψa` of
the fibres. Read this action through fibre maps `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}` smooth in trivializations jointly in `g` and the point, with
`Φ_g(x) (t ((ρ g)⁻¹ x)) = Ψa g x (t (g⁻¹ • x))` for smooth sections `t` of `F`, and let `σ g` move
smooth sections of `E` by `g⁻¹`. For a finite left-invariant measure `ν` on `G` and a classical
pseudodifferential operator `P` of order `m`, there is a classical pseudodifferential operator `Q`
of order `m` which is the average of the moved operators,
`φ (Q s x) = ∫ φ (Ψa g x (P (σ g s) (g⁻¹ • x))) dν(g)` with integrable integrand for every
continuous linear functional `φ` on `F_x`, and which commutes with the actions: if
`v y = Φa h y (u (h⁻¹ • y))` for all `y`, then `Q v y = Ψa h y (Q u (h⁻¹ • y))`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq
    [FiniteDimensional ℝ EG] [IG.Boundaryless]
    {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
    (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
      fun p : G × M ↦ (ρ p.1).symm p.2)
    {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
    (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
      (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
            (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
          {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
    {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
    (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
      (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
        ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
          (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
            (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
          {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
    (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))
    (Φa : IsometricBundleAction ℂ V E G) (Ψa : IsometricBundleAction ℂ W F G)
    (hΦa : ∀ g (t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) x,
      Φ g x (t ((ρ g).symm x)) = Ψa g x (t (g⁻¹ • x)))
    (hσa : ∀ g s y, σ g s y = Φa g⁻¹ y (s (g⁻¹⁻¹ • y))) {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧
      (∀ s x (φ : F x →L[ℂ] ℂ),
        Integrable (fun g ↦ φ (Ψa g x (P (σ g s) (g⁻¹ • x)))) ν ∧
          φ (Q s x) = ∫ g, φ (Ψa g x (P (σ g s) (g⁻¹ • x))) ∂ν) ∧
      ∀ (h : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φa h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψa h y (Q u (h⁻¹ • y)) := by
  obtain ⟨Q, hQ, hQν⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral ν hρ hΦ hΨ σ
      hσ hP
  -- The moved operators of the averaging theorem are those of the actions `Φa` and `Ψa`.
  have hQa (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) (φ : F x →L[ℂ] ℂ) :
      Integrable (fun g ↦ φ (Ψa g x (P (σ g s) (g⁻¹ • x)))) ν ∧
        φ (Q s x) = ∫ g, φ (Ψa g x (P (σ g s) (g⁻¹ • x))) ∂ν := by
    simpa only [hΦa] using hQν s x φ
  exact ⟨Q, hQ, hQa, fun h u v hv y ↦
    IsometricBundleAction.apply_eq_apply_inv_smul_of_forall_apply_eq_integral (P := ⇑P)
      (Q := ⇑Q) hσa (fun s x φ ↦ (hQa s x φ).2) h hv y⟩

end TauCeti
