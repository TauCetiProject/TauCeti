/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.Measure.PositiveDensity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner

/-!
# Laplacians of elliptic complexes of pseudodifferential operators between bundles

Let `M` be a manifold modelled on `ℝⁿ`, let `E`, `F`, `G` be smooth complex vector bundles of
finite rank over `M` whose fibres carry smooth real inner products invariant under multiplication
by `i`, the real parts of Hermitian metrics, and let `μ` be a measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`). Consider two classical pseudodifferential operators
of a common order `m` (`TauCeti.sectionClassicalPseudodifferentialOperators`)

`Γ(E) --P--> Γ(F) --Q--> Γ(G)`

and properly supported formal adjoints `P' : Γ(F) → Γ(E)` and `Q' : Γ(G) → Γ(F)` of `P` and `Q`
for `μ` and the fibre inner products (`LinearMap.IsFormalAdjoint`). The **Laplacian** of this
piece of a complex at `F` is

`Δ = P P' + Q' Q : Γ(F) → Γ(F)`,

the operator `d d* + d* d` of the Hodge theory of elliptic complexes (Atiyah–Singer I, §7). This
file relates its ellipticity to the exactness of the symbol sequence.

**Order and principal symbol.** `Δ` is a classical pseudodifferential operator of order `2m`
(`TauCeti.comp_add_comp_mem_sectionClassicalPseudodifferentialOperators`), with principal symbol
`σ(P) σ(P') + σ(Q') σ(Q)` (`TauCeti.sectionClassicalPrincipalSymbol_comp_add_comp`). Since the
principal symbol of a formal adjoint is the adjoint of the principal symbol
(`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`), at every covector
`ξ ∈ T*ₓM` the principal symbol of `Δ` is the Laplacian `a a† + b† b` of the real-linear maps
`a = σ_m(P)(x, ξ) : E_x → F_x` and `b = σ_m(Q)(x, ξ) : F_x → G_x` between the fibres.

**Ellipticity.** The fibrewise linear algebra of `TauCeti.Analysis.InnerProductSpace.HodgeLaplacian`
then gives:

* if the symbol sequence `E_x → F_x → G_x` is exact at every nonzero covector `ξ ∈ T*ₓM`, then
  `Δ` is elliptic at `x` (`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`);
* if `Q ∘ P` has order `2m - 1`, for instance if `Q ∘ P = 0`, so that the principal symbols form a
  complex, then `Δ` is elliptic at `x` exactly when the symbol sequence is exact at every nonzero
  covector at `x` (`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`), and `Δ` is
  elliptic exactly when the complex is elliptic
  (`TauCeti.isSectionClassicalElliptic_comp_add_comp_iff`).

**Harmonic sections.** On a compact manifold the smooth sections killed by `Δ` are those killed by
`P'` and by `Q` (`TauCeti.ker_comp_add_comp_eq_inf_ker`), since
`∫ ⟪Δ u, u⟫ dμ = ∫ ‖P' u‖² dμ + ∫ ‖Q u‖² dμ`. For an elliptic complex these **harmonic sections**
form a finite-dimensional space (`TauCeti.finiteDimensional_ker_inf_ker_of_exact`), as for the
kernel of any elliptic operator on a compact manifold. Identifying them with the cohomology
`ker Q / range P` needs in addition the Hodge decomposition, from a Green operator of `Δ` on the
orthogonal complement of its kernel.

On a compact manifold of positive dimension the formal adjoints `P'` and `Q'` exist, and are
classical pseudodifferential operators of order `m`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`). The symbol-level
statement, for homogeneous symbols, is `TauCeti.HomogeneousSymbol.isElliptic_hodgeLaplacian_iff`.

## Main results

* `TauCeti.comp_add_comp_mem_sectionClassicalPseudodifferentialOperators`,
  `TauCeti.sectionClassicalPrincipalSymbol_comp_add_comp`: the order and principal symbol of
  `P P' + Q' Q`.
* `TauCeti.sectionClassicalPrincipalSymbol_comp_eq_zero_of_mem`: if `Q ∘ P` has order
  `m' + m - 1`, the principal symbols form a complex.
* `TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`: an exact symbol sequence gives an
  elliptic Laplacian.
* `TauCeti.exact_of_isSectionClassicalEllipticAt_comp_add_comp`,
  `TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`,
  `TauCeti.isSectionClassicalElliptic_comp_add_comp_iff`: for a complex, the Laplacian is elliptic
  exactly when the symbol sequence is exact at every nonzero covector.
* `TauCeti.ker_comp_add_comp_eq_inf_ker`: on a compact manifold, `ker Δ = ker P' ⊓ ker Q`.
* `TauCeti.finiteDimensional_ker_inf_ker_of_exact`: the harmonic sections of an elliptic complex
  on a compact manifold form a finite-dimensional space.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes, their Laplacians and harmonic sections).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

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
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
  [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ U G]
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-! ### Order and principal symbol of the Laplacian -/

section PrincipalSymbol

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ U G]

omit [FiniteDimensional ℂ W] in
/-- **The Laplacian has order `2m`.** If `P : Γ(E) → Γ(F)`, `P' : Γ(F) → Γ(E)`,
`Q : Γ(F) → Γ(G)` and `Q' : Γ(G) → Γ(F)` are classical pseudodifferential operators of order `m`,
then so is `P P' + Q' Q : Γ(F) → Γ(F)`, of order `2m`. -/
theorem comp_add_comp_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m) :
    P ∘ₗ P' + Q' ∘ₗ Q ∈ sectionClassicalPseudodifferentialOperators (2 * m) := by
  rw [two_mul]
  exact add_mem (comp_mem_sectionClassicalPseudodifferentialOperators hP hP')
    (comp_mem_sectionClassicalPseudodifferentialOperators hQ' hQ)

/-- **The principal symbol of the Laplacian.** Under the hypotheses of
`TauCeti.comp_add_comp_mem_sectionClassicalPseudodifferentialOperators`, at every covector
`ξ ∈ T*ₓM` the principal symbol of order `2m` of `P P' + Q' Q` is
`σ_m(P)(x, ξ) σ_m(P')(x, ξ) + σ_m(Q')(x, ξ) σ_m(Q)(x, ξ)`. -/
theorem sectionClassicalPrincipalSymbol_comp_add_comp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) x ξ =
      sectionClassicalPrincipalSymbol m P x ξ ∘ₗ sectionClassicalPrincipalSymbol m P' x ξ +
        sectionClassicalPrincipalSymbol m Q' x ξ ∘ₗ sectionClassicalPrincipalSymbol m Q x ξ := by
  rw [two_mul, sectionClassicalPrincipalSymbol_add
      (comp_mem_sectionClassicalPseudodifferentialOperators hP hP')
      (comp_mem_sectionClassicalPseudodifferentialOperators hQ' hQ),
    sectionClassicalPrincipalSymbol_comp hP hP', sectionClassicalPrincipalSymbol_comp hQ' hQ]

/-- **Complexes have complexes of principal symbols.** If `P : Γ(E) → Γ(F)` has order `m`,
`Q : Γ(F) → Γ(G)` has order `m'` and `Q ∘ P` has order `m' + m - 1`, for instance if `Q ∘ P = 0`,
then `σ_{m'}(Q)(x, ξ) ∘ σ_m(P)(x, ξ) = 0` at every covector. -/
theorem sectionClassicalPrincipalSymbol_comp_eq_zero_of_mem {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hQP : Q ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (m' + m - 1)) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m' Q x ξ ∘ₗ sectionClassicalPrincipalSymbol m P x ξ = 0 := by
  rw [← sectionClassicalPrincipalSymbol_comp hQ hP,
    sectionClassicalPrincipalSymbol_eq_zero_of_mem_sub_one hQP]

end PrincipalSymbol

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The fibres of a complex vector bundle with finite-dimensional model fibre are
finite-dimensional real vector spaces. -/
private theorem finiteDimensional_real_fiber {V₀ : Type*} [NormedAddCommGroup V₀]
    [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀] {E₀ : M → Type*}
    [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, AddCommGroup (E₀ x)] [∀ x, Module ℝ (E₀ x)]
    [∀ x, Module ℂ (E₀ x)] [∀ x, IsScalarTower ℝ ℂ (E₀ x)] [∀ x, TopologicalSpace (E₀ x)]
    [FiberBundle V₀ E₀] [VectorBundle ℂ V₀ E₀] (x : M) : FiniteDimensional ℝ (E₀ x) :=
  have := ((trivializationAt V₀ E₀ x).continuousLinearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt V₀ E₀ x)).toLinearEquiv.symm.finiteDimensional
  Module.Finite.trans ℂ (E₀ x)

/-! ### Ellipticity of the Laplacian -/

section Elliptic

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]

/-- At a covector `ξ ∈ T*ₓM`, the principal symbol of `P P' + Q' Q` is the Laplacian `a a† + b† b`
of the real-linear maps `a = σ_m(P)(x, ξ)` and `b = σ_m(Q)(x, ξ)` for the fibre inner products,
since the principal symbols of the formal adjoints are the adjoints. -/
private theorem coe_sectionClassicalPrincipalSymbol_comp_add_comp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ) {x : M}
    [FiniteDimensional ℝ (E x)] [FiniteDimensional ℝ (F x)] [FiniteDimensional ℝ (G x)]
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    ⇑(sectionClassicalPrincipalSymbol (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) x ξ) =
      ⇑((sectionClassicalPrincipalSymbol m P x ξ).restrictScalars ℝ ∘ₗ
          ((sectionClassicalPrincipalSymbol m P x ξ).restrictScalars ℝ).adjoint +
        ((sectionClassicalPrincipalSymbol m Q x ξ).restrictScalars ℝ).adjoint ∘ₗ
          (sectionClassicalPrincipalSymbol m Q x ξ).restrictScalars ℝ) := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP hP's
    hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hF hG hQ hQ's
    hQQ'
  -- The principal symbols of the formal adjoints are the adjoints for the fibre inner products.
  have hadjP : (sectionClassicalPrincipalSymbol m P' x ξ).restrictScalars ℝ =
      ((sectionClassicalPrincipalSymbol m P x ξ).restrictScalars ℝ).adjoint :=
    (LinearMap.eq_adjoint_iff _ _).2 fun w u ↦ by
      simpa [real_inner_comm] using
        (inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint hμ hE hF hP hP's hPP' x ξ u
          w).symm
  have hadjQ : (sectionClassicalPrincipalSymbol m Q' x ξ).restrictScalars ℝ =
      ((sectionClassicalPrincipalSymbol m Q x ξ).restrictScalars ℝ).adjoint :=
    (LinearMap.eq_adjoint_iff _ _).2 fun w u ↦ by
      simpa [real_inner_comm] using
        (inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint hμ hF hG hQ hQ's hQQ' x ξ u
          w).symm
  rw [sectionClassicalPrincipalSymbol_comp_add_comp hP hP' hQ hQ', ← hadjP, ← hadjQ]
  ext v
  simp

/-- **Exact symbol sequences give elliptic Laplacians.** Let `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(G)` be classical pseudodifferential operators of order `m` with properly supported
formal adjoints `P'` and `Q'`, for fibre inner products invariant under multiplication by `i` and
a measure `μ` with a smooth positive density. If the symbol sequence
`σ_m(P)(x, ξ) : E_x → F_x`, `σ_m(Q)(x, ξ) : F_x → G_x` is exact at every nonzero covector
`ξ ∈ T*ₓM`, then the Laplacian `P P' + Q' Q` is elliptic of order `2m` at `x`. -/
theorem isSectionClassicalEllipticAt_comp_add_comp_of_exact
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ) {x : M}
    (hexact : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    IsSectionClassicalEllipticAt (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) x := by
  have := finiteDimensional_real_fiber (V₀ := V) (E₀ := E) x
  have := finiteDimensional_real_fiber (V₀ := W) (E₀ := F) x
  have := finiteDimensional_real_fiber (V₀ := U) (E₀ := G) x
  refine isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_
  rw [coe_sectionClassicalPrincipalSymbol_comp_add_comp hμ hE hF hG hP hQ hP's hQ's hPP' hQQ' ξ]
  exact LinearMap.bijective_comp_adjoint_add_adjoint_comp_of_exact (hexact ξ hξ)

/-- **Elliptic Laplacians of complexes give exact symbol sequences.** Under the hypotheses of
`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`, suppose moreover that `Q ∘ P` has
order `2m - 1`, for instance that `Q ∘ P = 0`. If the Laplacian `P P' + Q' Q` is elliptic of order
`2m` at `x`, then the symbol sequence `σ_m(P)(x, ξ)`, `σ_m(Q)(x, ξ)` is exact at every nonzero
covector `ξ ∈ T*ₓM`. -/
theorem exact_of_isSectionClassicalEllipticAt_comp_add_comp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hQP : Q ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (2 * m - 1)) {x : M}
    (hΔ : IsSectionClassicalEllipticAt (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) x)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
      (sectionClassicalPrincipalSymbol m Q x ξ) := by
  have := finiteDimensional_real_fiber (V₀ := V) (E₀ := E) x
  have := finiteDimensional_real_fiber (V₀ := W) (E₀ := F) x
  have := finiteDimensional_real_fiber (V₀ := U) (E₀ := G) x
  have hba : (sectionClassicalPrincipalSymbol m Q x ξ).restrictScalars ℝ ∘ₗ
      (sectionClassicalPrincipalSymbol m P x ξ).restrictScalars ℝ = 0 := by
    rw [two_mul] at hQP
    ext u
    simpa using congr($(sectionClassicalPrincipalSymbol_comp_eq_zero_of_mem hP hQ hQP x ξ) u)
  have h := isSectionClassicalEllipticAt_iff.1 hΔ ξ hξ
  rw [coe_sectionClassicalPrincipalSymbol_comp_add_comp hμ hE hF hG hP hQ hP's hQ's hPP' hQQ'
    ξ] at h
  exact (LinearMap.exact_iff_bijective_comp_adjoint_add_adjoint_comp hba).2 h

/-- **Laplacians of complexes are elliptic exactly when the symbol sequence is exact.** Under the
hypotheses of `TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`, suppose moreover that
`Q ∘ P` has order `2m - 1`, for instance that `Q ∘ P = 0`. Then the Laplacian `P P' + Q' Q` is
elliptic of order `2m` at `x` exactly when the symbol sequence `σ_m(P)(x, ξ)`, `σ_m(Q)(x, ξ)` is
exact at every nonzero covector `ξ ∈ T*ₓM`. -/
theorem isSectionClassicalEllipticAt_comp_add_comp_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hQP : Q ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (2 * m - 1)) (x : M) :
    IsSectionClassicalEllipticAt (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) x ↔
      ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
        Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
          (sectionClassicalPrincipalSymbol m Q x ξ) :=
  ⟨fun hΔ _ hξ ↦ exact_of_isSectionClassicalEllipticAt_comp_add_comp hμ hE hF hG hP hQ hP's hQ's
      hPP' hQQ' hQP hΔ hξ,
    isSectionClassicalEllipticAt_comp_add_comp_of_exact hμ hE hF hG hP hQ hP's hQ's hPP' hQQ'⟩

/-- **The Laplacian of a complex is elliptic exactly when the complex is.** Under the hypotheses
of `TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`, the Laplacian `P P' + Q' Q` is
elliptic of order `2m` exactly when the symbol sequence `σ_m(P)(x, ξ)`, `σ_m(Q)(x, ξ)` is exact at
every nonzero covector `ξ ∈ T*ₓM` of every point `x`. -/
theorem isSectionClassicalElliptic_comp_add_comp_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hQP : Q ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (2 * m - 1)) :
    IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) ↔
      ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
        Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
          (sectionClassicalPrincipalSymbol m Q x ξ) :=
  isSectionClassicalElliptic_iff.trans <| forall_congr' fun x ↦
    isSectionClassicalEllipticAt_comp_add_comp_iff hμ hE hF hG hP hQ hP's hQ's hPP' hQQ' hQP x

end Elliptic

/-! ### Harmonic sections -/

section Harmonic

variable [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]

section Helpers

variable {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] {E₀ : M → Type*}
  [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℝ (E₀ x)] [FiberBundle V₀ E₀] [VectorBundle ℝ V₀ E₀]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M] in
/-- The pointwise inner product of two smooth sections of a smooth Riemannian bundle is
continuous. -/
private theorem continuous_inner_section (s t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) :
    Continuous fun x ↦ ⟪s x, t x⟫ :=
  (ContMDiffSection.innerSection t s).contMDiff.continuous.congr
    (ContMDiffSection.innerSection_apply t s)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- On a compact manifold, the pointwise inner product of two smooth sections of a smooth
Riemannian bundle is integrable for a finite measure. -/
private theorem integrable_inner_section (s t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) :
    Integrable (fun x ↦ ⟪s x, t x⟫) μ :=
  (continuous_inner_section s t).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- A smooth section `s` of a smooth Riemannian bundle over a compact manifold with
`∫ ‖s‖² dμ = 0`, for a finite measure positive on nonempty open sets, vanishes. -/
private theorem eq_zero_of_integral_inner_self_eq_zero [μ.IsOpenPosMeasure]
    {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯} (h : ∫ x, ⟪s x, s x⟫ ∂μ = 0) : s = 0 := by
  ext x
  by_contra hx
  exact ((continuous_inner_section s s).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := μ) (x := x) (.of_compactSpace _) (fun _ ↦ real_inner_self_nonneg)
    (by simpa using hx)).ne' h

end Helpers

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ U]
  [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)] in
/-- **Harmonic sections.** Let `P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(G)` be linear operators on the
smooth sections of Riemannian bundles over a compact manifold, with formal adjoints `P'` and `Q'`
for a finite measure `μ` positive on nonempty open sets. Then the smooth sections killed by the
Laplacian `P P' + Q' Q` are those killed by both `P'` and `Q`, since
`∫ ⟪(P P' + Q' Q) u, u⟫ dμ = ∫ ‖P' u‖² dμ + ∫ ‖Q u‖² dμ`. -/
theorem ker_comp_add_comp_eq_inf_ker [μ.IsOpenPosMeasure]
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ) :
    LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q) = LinearMap.ker P' ⊓ LinearMap.ker Q := by
  ext u
  simp only [LinearMap.mem_ker, Submodule.mem_inf, LinearMap.add_apply, LinearMap.comp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h.1, h.2]⟩
  -- Every section has compact support, so the adjoint identities give
  -- `∫ ⟪P P' u, u⟫ = ∫ ‖P' u‖²` and `∫ ⟪Q' Q u, u⟫ = ∫ ‖Q u‖²`.
  have h₁ : ∫ x, ⟪P (P' u) x, u x⟫ ∂μ = ∫ x, ⟪P' u x, P' u x⟫ ∂μ :=
    LinearMap.isFormalAdjoint_iff.1 hPP' (P' u) u (.inl (P' u).isClosed_tsupport.isCompact)
  have h₂ : ∫ x, ⟪Q' (Q u) x, u x⟫ ∂μ = ∫ x, ⟪Q u x, Q u x⟫ ∂μ := by
    simpa only [real_inner_comm (u _), LinearMap.restrictScalars_apply] using
      (LinearMap.isFormalAdjoint_iff.1 hQQ' u (Q u) (.inl u.isClosed_tsupport.isCompact)).symm
  have h0 : ∫ x, ⟪P' u x, P' u x⟫ ∂μ + ∫ x, ⟪Q u x, Q u x⟫ ∂μ = 0 := by
    rw [← h₁, ← h₂, ← integral_add (integrable_inner_section _ _) (integrable_inner_section _ _)]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    simpa [inner_add_left] using congr(⟪$h x, u x⟫)
  have hP'u : 0 ≤ ∫ x, ⟪P' u x, P' u x⟫ ∂μ := integral_nonneg fun _ ↦ real_inner_self_nonneg
  have hQu : 0 ≤ ∫ x, ⟪Q u x, Q u x⟫ ∂μ := integral_nonneg fun _ ↦ real_inner_self_nonneg
  exact ⟨eq_zero_of_integral_inner_self_eq_zero (by linarith),
    eq_zero_of_integral_inner_self_eq_zero (by linarith)⟩

omit [OpensMeasurableSpace M] in
/-- **The harmonic sections of an elliptic complex are finite-dimensional.** Let `M` be a compact
manifold, `μ` a finite measure on `M` with a smooth positive density, and
`P : Γ(E) → Γ(F)`, `Q : Γ(F) → Γ(G)` classical pseudodifferential operators of order `m` with formal
adjoints `P'` and `Q'`, for fibre inner products invariant under multiplication by `i`. If the
symbol sequence `σ_m(P)(x, ξ)`, `σ_m(Q)(x, ξ)` is exact at every nonzero covector, then the
smooth sections `u` with `P' u = 0` and `Q u = 0` form a finite-dimensional complex vector space:
they are the kernel of the elliptic Laplacian `P P' + Q' Q`
(`TauCeti.ker_comp_add_comp_eq_inf_ker`). -/
theorem finiteDimensional_ker_inf_ker_of_exact [BorelSpace M]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    FiniteDimensional ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace P') hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hF hG hQ
    (.of_compactSpace Q') hQQ'
  have hΔ := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  have hΔe : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) :=
    isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_comp_add_comp_of_exact
      hμ hE hF hG hP hQ (.of_compactSpace P') (.of_compactSpace Q') hPP' hQQ' (hexact x)
  -- The kernel of the elliptic Laplacian is finite-dimensional, by its parametrix.
  obtain ⟨R, -, hR⟩ :=
    hΔe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hΔ
  have := finiteDimensional_ker_of_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators
    (hR 1).2 (by norm_num)
  rwa [ker_comp_add_comp_eq_inf_ker hPP' hQQ'] at this

end Harmonic

end TauCeti
