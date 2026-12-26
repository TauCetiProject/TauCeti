/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CharacteristicSet
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Transpose

/-!
# Ellipticity and characteristic sets of transposes and formal adjoints

Let `M` be a manifold modelled on `ℝⁿ` with a measure `μ` of smooth positive density, and let `E`,
`F`, `E'`, `F'` be smooth complex vector bundles of finite rank over `M`, with fibrewise
nondegenerate complex-bilinear pairings `βE` of `E` with `E'` and `β` of `F` with `F'`. Let
`P : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` and `Q : Γ(F') → Γ(E')` a
properly supported transpose of `P`:

`∫ β (P u) v dμ = ∫ βE u (Q v) dμ`

for all compactly supported smooth sections `u` and `v`. The principal symbol of `Q` at a covector
`ξ` is the transpose of that of `P` at `-ξ`
(`TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_forall_integral_eq`), so one is bijective
exactly when the other is
(`TauCeti.bijective_sectionClassicalPrincipalSymbol_iff_of_forall_integral_eq`). Hence:

* `TauCeti.mem_sectionClassicalCharacteristicSet_iff_of_forall_integral_eq`: the characteristic set
  of `Q` is the reflection `-Char(P)` of that of `P`: `ξ ∈ Char(Q)` exactly when `-ξ ∈ Char(P)`;
* `TauCeti.isSectionClassicalEllipticAt_iff_of_forall_integral_eq` and
  `TauCeti.isSectionClassicalElliptic_iff_of_forall_integral_eq`: `Q` is elliptic, at a point or
  everywhere, exactly when `P` is;
* `IsSectionClassicalElliptic.exists_isSectionClassicalElliptic_forall_isCompact_integral_eq`, in
  the namespace `TauCeti`: on a σ-compact manifold of positive dimension an elliptic operator has
  an elliptic transpose.

The statements on ellipticity are the bundle forms of the scalar
`TauCeti.isClassicalEllipticAt_iff_of_forall_integral_mul_eq` and
`TauCeti.isClassicalElliptic_iff_of_forall_integral_mul_eq`.

For a formal adjoint `Q : Γ(F) → Γ(E)` of `P`, the principal symbol at `ξ` is the adjoint of that of
`P` at the same covector, and there is no reflection: `Char(Q) = Char(P)`
(`TauCeti.sectionClassicalCharacteristicSet_eq_of_isFormalAdjoint`).

The transpose is the operation by which `P` acts on distributional sections, `P T = T ∘ Q`
(`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`). The reflection is therefore part of any
statement comparing the wave front sets of `T` and `P T` with the characteristic set of `P`. The
characteristic set need not be symmetric: on the trivial line bundle over the circle, the projection
onto the nonnegative Fourier modes is characteristic exactly at the negative covectors, and its
transpose, the projection onto the nonpositive modes, exactly at the positive ones.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (transposes and adjoints of operators between bundles, characteristic sets).
-/

public section

open Bundle Set MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

/-! ### Transposes -/

section Transpose

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℝ (E' x)] [∀ x, Module ℂ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [FiberBundle V' E'] [VectorBundle ℝ V' E'] [VectorBundle ℂ V' E']
  [ContMDiffVectorBundle ∞ V' E' 𝓘(ℝ, CoordinateSpace n)]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
  {F' : M → Type*} [TopologicalSpace (TotalSpace W' F')] [∀ x, AddCommGroup (F' x)]
  [∀ x, Module ℝ (F' x)] [∀ x, Module ℂ (F' x)]
  [∀ x, TopologicalSpace (F' x)] [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
  [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯}
  {m : ℝ} {β : ∀ x, F x →ₗ[ℂ] F' x →ₗ[ℂ] ℂ} {βE : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ}
  (hβ : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
    ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x))
  (hβE : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (s' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯),
    ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞ fun x ↦ βE x (s x) (s' x))
  [MeasurableSpace M] {μ : Measure M}

include hβ hβE

/-- **The principal symbol of a transpose is bijective where that of `P` is, up to reflection.** Let
`P` be a classical pseudodifferential operator of order `m` and `Q` a properly supported transpose
of `P` for fibrewise nondegenerate pairings `βE` and `β`. The principal symbol `σ_m(Q)(x, ξ)` is
bijective exactly when `σ_m(P)(x, -ξ)` is, since it is its transpose
(`TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_forall_integral_eq`). -/
theorem bijective_sectionClassicalPrincipalSymbol_iff_of_forall_integral_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hβEb : ∀ x, Function.Bijective (βE x)) (hβb : ∀ x, Function.Bijective (β x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    Function.Bijective (sectionClassicalPrincipalSymbol m Q x ξ) ↔
      Function.Bijective (sectionClassicalPrincipalSymbol m P x (-ξ)) := by
  -- The dual map of `σ_m(Q)(x, ξ)` is `σ_m(P)(x, -ξ)`, read through the pairings.
  have h : (sectionClassicalPrincipalSymbol m Q x ξ).dualMap ∘ βE x =
      β x ∘ sectionClassicalPrincipalSymbol m P x (-ξ) :=
    funext fun u ↦ LinearMap.ext fun w ↦
      apply_sectionClassicalPrincipalSymbol_eq_of_forall_integral_eq hβ hβE hμ hβEb hP hQ hPQ x ξ
        u w
  rw [← LinearMap.dualMap_bijective_iff, ← Function.Bijective.of_comp_iff _ (hβEb x), h,
    Function.Bijective.of_comp_iff' (hβb x)]

/-- **The characteristic set of a transpose is the reflected characteristic set.** Let `P` be a
classical pseudodifferential operator of order `m` and `Q` a properly supported transpose of `P` for
fibrewise nondegenerate pairings `βE` and `β`. A covector `ξ` is characteristic for `Q` exactly when
`-ξ` is characteristic for `P`. -/
theorem mem_sectionClassicalCharacteristicSet_iff_of_forall_integral_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hβEb : ∀ x, Function.Bijective (βE x)) (hβb : ∀ x, Function.Bijective (β x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ)
    {p : CotangentBundle 𝓘(ℝ, CoordinateSpace n) M} :
    p ∈ sectionClassicalCharacteristicSet m Q ↔
      TotalSpace.mk p.proj (-p.snd) ∈ sectionClassicalCharacteristicSet m P := by
  rw [mem_sectionClassicalCharacteristicSet_iff, mem_sectionClassicalCharacteristicSet_iff,
    bijective_sectionClassicalPrincipalSymbol_iff_of_forall_integral_eq hβ hβE hμ hβEb hβb hP hQ
      hPQ]
  exact and_congr_left fun _ ↦ neg_ne_zero.symm

/-- **The transpose of an elliptic operator is elliptic**, at a point. For fibrewise nondegenerate
pairings `βE` and `β`, a properly supported transpose `Q` of a classical pseudodifferential operator
`P` is elliptic at `x` exactly when `P` is. -/
theorem isSectionClassicalEllipticAt_iff_of_forall_integral_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hβEb : ∀ x, Function.Bijective (βE x)) (hβb : ∀ x, Function.Bijective (β x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ) (x : M) :
    IsSectionClassicalEllipticAt m Q x ↔ IsSectionClassicalEllipticAt m P x := by
  simp only [isSectionClassicalEllipticAt_iff_forall_notMem_sectionClassicalCharacteristicSet,
    mem_sectionClassicalCharacteristicSet_iff_of_forall_integral_eq hβ hβE hμ hβEb hβb hP hQ hPQ]
  exact ⟨fun h ξ ↦ by simpa using h (-ξ), fun h ξ ↦ h (-ξ)⟩

/-- **The transpose of an elliptic operator is elliptic.** For fibrewise nondegenerate pairings `βE`
and `β`, a properly supported transpose `Q` of a classical pseudodifferential operator `P` is
elliptic exactly when `P` is. -/
theorem isSectionClassicalElliptic_iff_of_forall_integral_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hβEb : ∀ x, Function.Bijective (βE x)) (hβb : ∀ x, Function.Bijective (β x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯), IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ) :
    IsSectionClassicalElliptic m Q ↔ IsSectionClassicalElliptic m P := by
  simp only [isSectionClassicalElliptic_iff,
    isSectionClassicalEllipticAt_iff_of_forall_integral_eq hβ hβE hμ hβEb hβb hP hQ hPQ]

/-- **Elliptic operators have elliptic transposes.** On a σ-compact manifold of positive dimension,
with `μ` finite on compact sets and fibrewise nondegenerate pairings `βE` and `β`, every elliptic
classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` has a transpose
`Q : Γ(F') → Γ(E')` which is an elliptic classical pseudodifferential operator of order `m`. The
transpose identity holds for all smooth sections `u` and all compactly supported `v`. -/
theorem IsSectionClassicalElliptic.exists_isSectionClassicalElliptic_forall_isCompact_integral_eq
    [SigmaCompactSpace M] [NeZero n] [BorelSpace M] [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hβEb : ∀ x, Function.Bijective (βE x)) (hβb : ∀ x, Function.Bijective (β x))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V', E'⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧ IsSectionClassicalElliptic m Q ∧
        ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W', F'⟯),
          IsCompact v.tsupport → ∫ x, β x (P u x) (v x) ∂μ = ∫ x, βE x (u x) (Q v x) ∂μ := by
  obtain ⟨Q, hQ, hPQ⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_isCompact_integral_eq hβ hβE hμ
      hβEb hP
  exact ⟨Q, hQ, (isSectionClassicalElliptic_iff_of_forall_integral_eq hβ hβE hμ hβEb hβb hP
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1 fun u v _ hv ↦ hPQ u v hv).2 hPe,
    hPQ⟩

end Transpose

/-! ### Formal adjoints -/

section Adjoint

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- **A formal adjoint has the characteristic set of the operator.** Under the hypotheses of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`, the formal adjoint
`Q` of `P` is characteristic at exactly the same covectors as `P`, since its principal symbol is the
adjoint of that of `P` at the same covector. -/
theorem sectionClassicalCharacteristicSet_eq_of_isFormalAdjoint
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) :
    sectionClassicalCharacteristicSet m Q = sectionClassicalCharacteristicSet m P := by
  ext p
  rw [mem_sectionClassicalCharacteristicSet_iff, mem_sectionClassicalCharacteristicSet_iff,
    bijective_sectionClassicalPrincipalSymbol_iff_of_isFormalAdjoint hμ hE hF hP hQ hPQ]

end Adjoint

end TauCeti
