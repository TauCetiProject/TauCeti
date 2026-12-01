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
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.MeasureTheory.Function.LpSection.Dense
import TauCeti.Topology.VectorBundle.FiniteDimensional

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
(`TauCeti.restrictScalars_sectionClassicalPrincipalSymbol_eq_adjoint_of_isFormalAdjoint`), at every
covector `ξ ∈ T*ₓM` the principal symbol of `Δ` is the Laplacian `a a† + b† b` of the real-linear
maps `a = σ_m(P)(x, ξ) : E_x → F_x` and `b = σ_m(Q)(x, ξ) : F_x → G_x` between the fibres.

**Ellipticity.** The fibrewise linear algebra of `TauCeti.Analysis.InnerProductSpace.HodgeLaplacian`
then gives:

* if the symbol sequence `E_x → F_x → G_x` is exact at every nonzero covector `ξ ∈ T*ₓM`, then
  `Δ` is elliptic at `x` (`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`, and
  `TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact` over all of `M`), for any `Q ∘ P`;
* if `Q ∘ P` has order `2m - 1`, for instance if `Q ∘ P = 0`, so that the principal symbols form a
  complex, then `Δ` is elliptic at `x` exactly when the symbol sequence is exact at every nonzero
  covector at `x` (`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`), and `Δ` is
  elliptic exactly when the complex is elliptic
  (`TauCeti.isSectionClassicalElliptic_comp_add_comp_iff`).

**Harmonic sections.** On a compact manifold the smooth sections killed by `Δ` are those killed by
`P'` and by `Q` (`LinearMap.IsFormalAdjoint.ker_comp_add_comp_eq_inf_ker`), since
`∫ ⟪Δ u, u⟫ dμ = ∫ ‖P' u‖² dμ + ∫ ‖Q u‖² dμ`. For an elliptic complex these **harmonic sections**
form a finite-dimensional space (`TauCeti.finiteDimensional_ker_inf_ker_of_exact`), as the
kernel of the elliptic operator `Δ` on a compact manifold
(`TauCeti.finiteDimensional_ker_comp_add_comp`). More generally, whenever `Δ` is elliptic the
sections killed by `P'` and `Q` form a finite-dimensional space, for any fibres
(`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker`). Identifying them with the
cohomology `ker Q / range P` needs in addition the Hodge decomposition; for bundles with Hermitian
fibres this is `TauCeti.IsSectionClassicalElliptic.harmonicSectionsEquivCohomology`.

**Hermitian fibres.** When the fibres carry Hermitian inner products and `P'`, `Q'` are formal
adjoints of `P`, `Q` for them, `∫ ⟪P u, v⟫_ℂ dμ = ∫ ⟪u, P' v⟫_ℂ dμ`, the Laplacian is formally
self-adjoint on a compact manifold (`TauCeti.forall_integral_inner_comp_add_comp_eq`), and its
kernel is again `ker P' ∩ ker Q` (`TauCeti.ker_comp_add_comp_eq_inf_ker`).

On a compact manifold of positive dimension the formal adjoints `P'` and `Q'` exist, and are
classical pseudodifferential operators of order `m`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`). The symbol-level
statement, for homogeneous symbols, is `TauCeti.HomogeneousSymbol.isElliptic_hodgeLaplacian_iff`.

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_comp_add_comp`: the principal symbol of `P P' + Q' Q`.
* `TauCeti.sectionClassicalPrincipalSymbol_comp_eq_zero_of_mem`: if `Q ∘ P` has order
  `m' + m - 1`, the principal symbols form a complex.
* `TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`,
  `TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact`: an exact symbol sequence gives an
  elliptic Laplacian.
* `TauCeti.exact_of_isSectionClassicalEllipticAt_comp_add_comp`,
  `TauCeti.isSectionClassicalEllipticAt_comp_add_comp_iff`,
  `TauCeti.isSectionClassicalElliptic_comp_add_comp_iff`: for a complex, the Laplacian is elliptic
  exactly when the symbol sequence is exact at every nonzero covector.
* `TauCeti.finiteDimensional_ker_comp_add_comp`, `TauCeti.finiteDimensional_ker_inf_ker_of_exact`:
  the harmonic sections of an elliptic complex on a compact manifold form a finite-dimensional
  space.
* `TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker`: if the Laplacian is
  elliptic, the sections killed by `P'` and `Q` form a finite-dimensional space.
* `TauCeti.forall_integral_inner_comp_add_comp_eq`: for Hermitian fibres, the Laplacian is formally
  self-adjoint.
* `TauCeti.ker_comp_add_comp_eq_inf_ker`: for Hermitian fibres, the kernel of the Laplacian is
  `ker P' ∩ ker Q`.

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
  rw [sectionClassicalPrincipalSymbol_comp_add_comp hP hP' hQ hQ',
    ← restrictScalars_sectionClassicalPrincipalSymbol_eq_adjoint_of_isFormalAdjoint hμ hE hF hP hP's
      hPP' x ξ,
    ← restrictScalars_sectionClassicalPrincipalSymbol_eq_adjoint_of_isFormalAdjoint hμ hF hG hQ hQ's
      hQQ' x ξ]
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
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ V E ℝ x
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ W F ℝ x
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ U G ℝ x
  refine isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_
  rw [coe_sectionClassicalPrincipalSymbol_comp_add_comp hμ hE hF hG hP hQ hP's hQ's hPP' hQQ' ξ]
  exact LinearMap.bijective_comp_adjoint_add_adjoint_comp_of_exact (hexact ξ hξ)

/-- **Exact symbol sequences give elliptic Laplacians.** Under the hypotheses of
`TauCeti.isSectionClassicalEllipticAt_comp_add_comp_of_exact`, if the symbol sequence
`σ_m(P)(x, ξ)`, `σ_m(Q)(x, ξ)` is exact at every nonzero covector `ξ ∈ T*ₓM` of every point `x`,
then the Laplacian `P P' + Q' Q` is elliptic of order `2m`. No hypothesis on `Q ∘ P` is needed. -/
theorem isSectionClassicalElliptic_comp_add_comp_of_exact
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hG : ∀ x (v w : G x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hP's : IsSectionProperlySupported P') (hQ's : IsSectionProperlySupported Q')
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ)
    (hexact : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Exact (sectionClassicalPrincipalSymbol m P x ξ)
        (sectionClassicalPrincipalSymbol m Q x ξ)) :
    IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q) :=
  isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_comp_add_comp_of_exact hμ
    hE hF hG hP hQ hP's hQ's hPP' hQQ' (hexact x)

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
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ V E ℝ x
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ W F ℝ x
  have := VectorBundle.finiteDimensional_of_isScalarTower ℂ U G ℝ x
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

variable [CompactSpace M] [MeasurableSpace M] {μ : Measure M}

/-- **The harmonic sections of an elliptic complex are finite-dimensional.** Let `M` be a compact
manifold, `μ` a measure on `M` with a smooth positive density, and `P : Γ(E) → Γ(F)`,
`Q : Γ(F) → Γ(G)` classical pseudodifferential operators of order `m` with formal adjoints `P'`
and `Q'`, for fibre inner products invariant under multiplication by `i`. If the symbol sequence
`σ_m(P)(x, ξ)`, `σ_m(Q)(x, ξ)` is exact at every nonzero covector, then the smooth solutions of
`(P P' + Q' Q) u = 0` form a finite-dimensional complex vector space, since the Laplacian is
elliptic (`TauCeti.isSectionClassicalElliptic_comp_add_comp_of_exact`) and so has a parametrix.
No hypothesis on `Q ∘ P` is needed. -/
theorem finiteDimensional_ker_comp_add_comp [OpensMeasurableSpace M] [IsFiniteMeasure μ]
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
    FiniteDimensional ℂ (LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)) := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace P') hPP'
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hF hG hQ
    (.of_compactSpace Q') hQQ'
  exact (isSectionClassicalElliptic_comp_add_comp_of_exact hμ hE hF hG hP hQ
    (.of_compactSpace P') (.of_compactSpace Q') hPP' hQQ' hexact).finiteDimensional_ker
    (comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ')

/-- **The harmonic sections of an elliptic complex are finite-dimensional.** Let `M` be a compact
manifold, `μ` a finite measure on `M` with a smooth positive density, and
`P : Γ(E) → Γ(F)`, `Q : Γ(F) → Γ(G)` classical pseudodifferential operators of order `m` with formal
adjoints `P'` and `Q'`, for fibre inner products invariant under multiplication by `i`. If the
symbol sequence `σ_m(P)(x, ξ)`, `σ_m(Q)(x, ξ)` is exact at every nonzero covector, then the
smooth sections `u` with `P' u = 0` and `Q u = 0` form a finite-dimensional complex vector space:
they are the kernel of the elliptic Laplacian `P P' + Q' Q`
(`LinearMap.IsFormalAdjoint.ker_comp_add_comp_eq_inf_ker`,
`TauCeti.finiteDimensional_ker_comp_add_comp`). -/
theorem finiteDimensional_ker_inf_ker_of_exact [BorelSpace M] [IsFiniteMeasure μ]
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
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := U) (V := G)
  have := finiteDimensional_ker_comp_add_comp hμ hE hF hG hP hQ hPP' hQQ' hexact
  -- The kernels of the Laplacian and of `P'` and `Q` are those of their real restrictions.
  have hker : LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q) = LinearMap.ker P' ⊓ LinearMap.ker Q :=
    SetLike.ext fun u ↦ by simpa using SetLike.ext_iff.1 (hPP'.ker_comp_add_comp_eq_inf_ker hQQ') u
  rwa [hker] at this

end Harmonic

end TauCeti

/-! ### Harmonic sections of an elliptic Laplacian -/

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **The harmonic sections of an elliptic Laplacian are finite-dimensional.** On a compact
manifold, let `P`, `P'`, `Q`, `Q'` be classical pseudodifferential operators of order `m` between
bundles with finite-dimensional fibres such that the Laplacian `P P' + Q' Q` is elliptic of order
`2m`. Then the smooth sections `u` with `P' u = 0` and `Q u = 0` form a finite-dimensional complex
vector space, since they lie in the kernel of the Laplacian
(`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker`). Unlike
`TauCeti.finiteDimensional_ker_inf_ker_of_exact`, neither fibre inner products nor formal
adjointness are needed. -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m) :
    FiniteDimensional ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hΔ.finiteDimensional_ker
    (comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ')
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q))
    fun h hh ↦ ?_
  simp [LinearMap.mem_ker.1 hh.1, LinearMap.mem_ker.1 hh.2]

end TauCeti

/-! ### Formal self-adjointness of the Laplacian for Hermitian fibres -/

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContinuousFiberNorm W F]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

open scoped InnerProductSpace in
/-- **The Laplacian is formally self-adjoint.** If `P'` and `Q'` are formal adjoints of `P` and `Q`
for `μ` and Hermitian fibre metrics, then the Laplacian `P P' + Q' Q` is its own formal adjoint. -/
theorem forall_integral_inner_comp_add_comp_eq
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) :
    ∀ u v, ∫ x, ⟪(P ∘ₗ P' + Q' ∘ₗ Q) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (P ∘ₗ P' + Q' ∘ₗ Q) v x⟫_ℂ ∂μ := by
  intro u v
  -- Expand in `L²`, then move `P`, `Q'` across with `hPP'`, `hQQ'` and their symmetric forms.
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ← ContMDiffSection.inner_toLp, map_add,
    inner_add_left, inner_add_right]
  simp only [ContMDiffSection.inner_toLp]
  rw [hPP', ← ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hPP',
    ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ', ← hQQ']

end TauCeti

/-! ### Harmonic sections for Hermitian fibres -/

namespace TauCeti

section HermitianHarmonic

open scoped InnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContinuousFiberNorm W F]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContinuousFiberNorm X G]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- The `L²` pairing of the Laplacian `Δ = P P' + Q' Q` with smooth sections:
`⟪Δ u, v⟫ = ⟪P' u, P' v⟫ + ⟪Q u, Q v⟫`. -/
private theorem inner_toLp_comp_add_comp_apply
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ)
    (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ⟪ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) u), ContMDiffSection.toLp 2 μ v⟫_ℂ =
      ⟪ContMDiffSection.toLp 2 μ (P' u), ContMDiffSection.toLp 2 μ (P' v)⟫_ℂ +
        ⟪ContMDiffSection.toLp 2 μ (Q u), ContMDiffSection.toLp 2 μ (Q v)⟫_ℂ := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, inner_add_left,
    ContMDiffSection.inner_toLp, hPP',
    ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ']

/-- **The kernel of the Laplacian is the space of harmonic sections.** For a measure `μ` charging
every nonempty open set and formal adjoints `P'`, `Q'` of `P`, `Q` for `μ` and Hermitian fibre
metrics, a smooth section is killed by `P P' + Q' Q` exactly when it is killed by `P'` and by `Q`,
since `∫ ⟪(P P' + Q' Q) u, u⟫ dμ = ∫ ‖P' u‖² dμ + ∫ ‖Q u‖² dμ`. This is the Hermitian counterpart
of `LinearMap.IsFormalAdjoint.ker_comp_add_comp_eq_inf_ker`. -/
theorem ker_comp_add_comp_eq_inf_ker [μ.IsOpenPosMeasure]
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) :
    LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q) = LinearMap.ker P' ⊓ LinearMap.ker Q := by
  refine le_antisymm (fun h hh ↦ ?_) fun h hh ↦ ?_
  · -- Taking real parts, `0 = ‖P' h‖² + ‖Q h‖²` in `L²`.
    have hsum := congrArg RCLike.re (inner_toLp_comp_add_comp_apply hPP' hQQ' h h)
    simp only [LinearMap.mem_ker.1 hh, map_zero, inner_zero_left, map_add,
      inner_self_eq_norm_sq] at hsum
    have hP'h : ‖ContMDiffSection.toLp 2 μ (P' h)‖ = 0 := by
      nlinarith [norm_nonneg (ContMDiffSection.toLp 2 μ (P' h)),
        sq_nonneg ‖ContMDiffSection.toLp 2 μ (Q h)‖]
    have hQh : ‖ContMDiffSection.toLp 2 μ (Q h)‖ = 0 := by
      nlinarith [norm_nonneg (ContMDiffSection.toLp 2 μ (Q h)),
        sq_nonneg ‖ContMDiffSection.toLp 2 μ (P' h)‖]
    exact ⟨ContMDiffSection.toLp_injective 2 μ (by rw [norm_eq_zero.1 hP'h, map_zero]),
      ContMDiffSection.toLp_injective 2 μ (by rw [norm_eq_zero.1 hQh, map_zero])⟩
  · simp [LinearMap.mem_ker.1 hh.1, LinearMap.mem_ker.1 hh.2]

end HermitianHarmonic

end TauCeti
