/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.HilbertComplex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Cokernel
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# The smooth Hodge theory of an elliptic complex on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E`, `F`, `G` smooth complex vector bundles over `M` with Hermitian fibres, that of `F`
smooth. Consider an elliptic complex `Γ(E) --P--> Γ(F) --Q--> Γ(G)` of classical
pseudodifferential operators of a common order `m`, with formal adjoints `P'` and `Q'` and elliptic
Laplacian `P P' + Q' Q`, and its `L²` Hilbert complex of weak realizations `d₀ = (P')†`,
`d₁ = (Q')†` (`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.HilbertComplex`).
This file connects the Hodge theory of that Hilbert complex to smooth sections.

The class of every smooth section `v` of `F` lies in the domain of the Laplacian
`Δ = d₀ d₀† + d₁† d₁`, with `Δ v = (P P' + Q' Q) v` (`TauCeti.toLp_mem_domain_hodgeLaplacian`,
`TauCeti.hodgeLaplacian_toLp`). So every `g` in the domain of `Δ` is a weak solution of
`(P P' + Q' Q) g = Δ g`, and elliptic regularity for weak solutions puts it in `H^{2m}(M; F)`: `Δ`
lies inside the realization of the formally self-adjoint elliptic operator `P P' + Q' Q` with domain
`H^{2m}(M; F)`. Since `Δ` is self-adjoint, it has no proper symmetric extension, and the two
operators are equal
(`TauCeti.IsSectionClassicalElliptic.hodgeLaplacian_eq_sectionChartSobolevRealization`). Elliptic
regularity for this realization then gives the Hodge theory of the complex of smooth sections:

* the harmonic sections `ker d₁ ∩ ker d₀†` are exactly the classes of the smooth sections `h` of
  `F` with `P' h = 0` and `Q h = 0`
  (`TauCeti.IsSectionClassicalElliptic.harmonicSpace_eq_map_toLp`), which make up the kernel of the
  realization of `P P' + Q' Q`
  (`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_comp_add_comp`);
* for `m > 0`, every smooth section `f` of `F` is `(P P' + Q' Q) w + h` for smooth sections `w` and
  `h` with `P' h = 0` and `Q h = 0`
  (`TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker`): `h` is the orthogonal
  projection of `f` onto the harmonic sections, and the solution `w` of `(P P' + Q' Q) w = f - h`
  is smooth by elliptic regularity. This is the **smooth Hodge
  decomposition** `Γ(F) = P Γ(E) + ℋ + Q' Γ(G)`
  (`TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`);
* a smooth section `f` with `Q f = 0` is the sum of an element of the range of `P` and a smooth
  harmonic section (`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`), so the
  cohomology `ker Q ⧸ range P` of the complex of smooth sections is isomorphic to the space of
  smooth harmonic sections (`TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv`), which
  sends a class to a harmonic representative
  (`TauCeti.IsSectionClassicalElliptic.sub_kerQuotientRangeEquiv_mk_mem_range`), finite
  dimensional
  (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range`), of the dimension of
  the space of smooth harmonic sections
  (`TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range`).

**Real fibre metrics.** The complexification `ℂ ⊗ V` of a real bundle with a Riemannian metric
carries the complexified metric `g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')`, a real inner
product invariant under `i`
(`Bundle.ContMDiffRiemannianMetric.complexificationRealInnerProductSpace`). Its real structure is
that of `ℂ ⊗ V`, not the restriction of scalars of a Hermitian metric, so the statements above do
not apply to it. For fibres with real inner products, that of `F` invariant
under `i`, and formal adjoints for them (`LinearMap.IsFormalAdjoint`), the formally self-adjoint
Laplacian `Δ = P P' + Q' Q`, elliptic of some order, splits the smooth sections as
`Γ(F) = Δ Γ(F) ⊕ ker Δ` (`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint`)
with `ker Δ = ker P' ∩ ker Q`. Hence `ker Q = range P + ker P' ∩ ker Q`
(`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint`), and the
cohomology `ker Q ⧸ range P` has the dimension of the smooth harmonic sections
(`TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range_of_isFormalAdjoint`).

**Complexifications of real complexes.** Let `Γ(V) --P--> Γ(W) --Q--> Γ(U)` be a complex of real
operators between real bundles with smooth Riemannian metrics, with formal adjoints `P'` and `Q'`,
whose complexified Laplacian is elliptic. A complex section is killed by `P'_ℂ` and `Q_ℂ` exactly
when its real and imaginary parts are killed by `P'` and `Q`, so the cohomology
`ker Q_ℂ ⧸ range P_ℂ` of the complexified complex has complex dimension the real dimension of the
real harmonic sections
(`TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range_complexifyLinearMap`). For the de
Rham complex this is `TauCeti.finrank_ker_complexifyLinearMap_mextDerivSection_quotient_range`.

## Main results

* `TauCeti.toLp_mem_domain_hodgeLaplacian`, `TauCeti.hodgeLaplacian_toLp`: on smooth sections
  the Laplacian of the complex is `P P' + Q' Q`.
* `TauCeti.IsSectionClassicalElliptic.hodgeLaplacian_eq_sectionChartSobolevRealization`: the
  Laplacian of the complex is the realization of `P P' + Q' Q` with domain `H^{2m}(M; F)`.
* `TauCeti.IsSectionClassicalElliptic.harmonicSpace_eq_map_toLp`,
  `TauCeti.IsSectionClassicalElliptic.finrank_harmonicSpace`: the harmonic sections are smooth.
* `TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker`: the smooth harmonic sections
  form a finite-dimensional space.
* `TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker`,
  `TauCeti.IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top`: the smooth Hodge
  decomposition.
* `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`,
  `TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv`,
  `TauCeti.IsSectionClassicalElliptic.sub_kerQuotientRangeEquiv_mk_mem_range`,
  `TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range`,
  `TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range`: the smooth cohomology is finite
  dimensional and represented by the smooth harmonic sections.
* `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint`,
  `TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range_of_isFormalAdjoint`: the same for
  real fibre metrics invariant under `i`.
* `TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range_complexifyLinearMap`: the smooth
  cohomology of the complexification of a real elliptic complex has the dimension of its real
  harmonic sections.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes, their Laplacians and finite cohomology).
* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992), §§2–3 (Hilbert complexes
  and elliptic complexes on closed manifolds).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace LinearPMap

namespace TauCeti

/-! ### The linear algebra of a complex with adjoints -/

section LinearAlgebra

variable {R V₁ V₂ V₃ : Type*} [Ring R] [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂]
  [Module R V₂] [AddCommGroup V₃] [Module R V₃] {P : V₁ →ₗ[R] V₂} {P' : V₂ →ₗ[R] V₁}
  {Q : V₂ →ₗ[R] V₃} {Q' : V₃ →ₗ[R] V₂}

/-- In a complex `V₁ --P--> V₂ --Q--> V₃`, `Q ∘ P = 0`, with maps `P'` and `Q'` back such that the
range of `Q'` meets the kernel of `Q` trivially, let `f` be killed by `Q` and `w` be such that
`f - (P P' + Q' Q) w` is killed by `P'` and `Q`. Then `Q' (Q w) = 0`, so `f` is the sum of
`P (P' w)` and an element killed by `P'` and `Q`. -/
private theorem mem_range_sup_ker_inf_ker_of_sub_mem
    (hd : Disjoint (LinearMap.range Q') (LinearMap.ker Q)) (hQP : Q ∘ₗ P = 0) {f w : V₂}
    (hf : f ∈ LinearMap.ker Q)
    (hw : f - (P ∘ₗ P' + Q' ∘ₗ Q) w ∈ LinearMap.ker P' ⊓ LinearMap.ker Q) :
    f ∈ LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  -- `Q' (Q w)` lies in the range of `Q'` and, since `Q f = 0`, in the kernel of `Q`, so it is `0`.
  have hQw : Q' (Q w) = 0 := by
    refine Submodule.disjoint_def.1 hd _ ⟨_, rfl⟩ ?_
    have h := LinearMap.mem_ker.1 hw.2
    have hQPw : Q (P (P' w)) = 0 := by simpa using LinearMap.congr_fun hQP (P' w)
    rw [LinearMap.mem_ker]
    simpa [LinearMap.mem_ker.1 hf, hQPw] using h
  have hf' : f = P (P' w) + (f - (P ∘ₗ P' + Q' ∘ₗ Q) w) := by simp [hQw]
  rw [hf']
  exact Submodule.add_mem_sup ⟨_, rfl⟩ hw

/-- In a complex `V₁ --P--> V₂ --Q--> V₃` with a map `P'` back, if the range of `P` meets the
kernel of `P'` trivially and `ker Q = range P ⊔ (ker P' ⊓ ker Q)`, then inside `ker Q` the range of
`P` and the elements killed by `P'` and `Q` are complementary. -/
private theorem isCompl_comap_range_comap_ker_inf_ker_of_disjoint
    (hd : Disjoint (LinearMap.range P) (LinearMap.ker P'))
    (hker : LinearMap.ker Q = LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q)) :
    IsCompl ((LinearMap.range P).comap (LinearMap.ker Q).subtype)
      ((LinearMap.ker P' ⊓ LinearMap.ker Q).comap (LinearMap.ker Q).subtype) := by
  refine Submodule.isCompl_comap_subtype_iff.2 ⟨?_, ?_⟩
  · exact Submodule.disjoint_def.2 fun x hx hx' ↦ Submodule.disjoint_def.1 hd _ hx.2 hx'.2.1
  · rw [inf_eq_right.2 (le_sup_left.trans hker.ge), inf_eq_right.2 inf_le_right]
    exact hker.le

end LinearAlgebra

section SmoothHodge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm X G]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ι' → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis κ' ℂ W}
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {ι'' κ'' : Type*} [Fintype ι''] [Fintype κ'']
  {e'' : ι'' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'' : ∀ l, e'' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ϑ : ∀ l, 𝓓(⟨(e'' l).target, (e'' l).open_target⟩, ℝ)} {t'' : ι'' → Trivialization X (π X G)}
  [∀ l, MemTrivializationAtlas (t'' l)] {σ : ι'' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hσ : ∀ l, tsupport (σ l) ⊆ (t'' l).baseSet} {b'' : Module.Basis κ'' ℂ X}
  (hϑ : ∀ x, ∑ l, (e'' l).cutoffPullback (he'' l) (ϑ l) 1 x = 1)
  (hσϑ : ∀ l, ∀ y ∈ tsupport (ϑ l), σ l ((e'' l).symm y) = 1)

/-! ### Smooth sections and the Laplacian of the complex -/

/-- If `P'` is a formal adjoint of `P`, the weak realization `(P')†` of `P` sends the class of a
smooth section `u` of `E` to that of `P u`. -/
private theorem exists_adjoint_sectionChartSobolevRealization_toLp_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ h : ContMDiffSection.toLp 2 μ u ∈ (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ
        he ψ t ρ hρ b hψ hρψ P' hm)†.domain,
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        ⟨_, h⟩ = ContMDiffSection.toLp 2 μ (P u) := by
  have hle := sectionChartSobolevRealization_le_adjoint_of_integral_inner_eq (t := t) (hρ := hρ)
    (b := b) (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm
  have hu := toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
    b' hφ hχφ P hm u
  exact ⟨hle.1 hu, (LinearPMap.apply_comp_inclusion hle ⟨_, hu⟩).symm.trans
    (sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm hP u)⟩

/-- If `P'` is a formal adjoint of `P`, the double adjoint `(P')††` of the realization of `P'` sends
the class of a smooth section `v` of `F` to that of `P' v`. -/
private theorem exists_adjoint_adjoint_sectionChartSobolevRealization_toLp_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∃ h : ContMDiffSection.toLp 2 μ v ∈ (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ
        he ψ t ρ hρ b hψ hρψ P' hm)††.domain,
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)††
        ⟨_, h⟩ = ContMDiffSection.toLp 2 μ (P' v) := by
  have hle := sectionChartSobolevRealization_le_adjoint_adjoint (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm
  have hv := toLp_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ
    b hψ hρψ P' hm v
  exact ⟨hle.1 hv, (LinearPMap.apply_comp_inclusion hle ⟨_, hv⟩).symm.trans
    (sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm hP'
      v)⟩

/-- If `P'` is a formal adjoint of `P`, the triple adjoint `(P')†††` of the realization of `P'`, the
double adjoint of the weak realization `(P')†` of `P`, sends the class of a smooth section `u` of
`E` to that of `P u`. -/
private theorem exists_adjoint_adjoint_adjoint_sectionChartSobolevRealization_toLp_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ h : ContMDiffSection.toLp 2 μ u ∈ (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ
        he ψ t ρ hρ b hψ hρψ P' hm)†††.domain,
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†††
        ⟨_, h⟩ = ContMDiffSection.toLp 2 μ (P u) := by
  set A := sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm
  have hd := dense_adjoint_domain_sectionChartSobolevRealization (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm
  -- `A† ≤ A†††`, since `A†` and its adjoint `A††` are densely defined.
  have hle : A† ≤ A††† := LinearPMap.le_adjoint_adjoint hd
    ((dense_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ
      P' hm).mono (sectionChartSobolevRealization_le_adjoint_adjoint hμ hψ hρψ hφ hχφ hP hP' hPP'
        hm).1)
  obtain ⟨hu, hAu⟩ := exists_adjoint_sectionChartSobolevRealization_toLp_eq (t := t) (hρ := hρ)
    (b := b) (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm u
  exact ⟨hle.1 hu, (LinearPMap.apply_comp_inclusion hle ⟨_, hu⟩).symm.trans hAu⟩

/-- The Laplacian `d₀ d₀† + d₁† d₁` of the weak realizations `d₀ = (P')†` and `d₁ = (Q')†` contains
the class of every smooth section `v` of `F` in its domain, and sends it to the class of
`(P P' + Q' Q) v`. -/
private theorem exists_hodgeLaplacian_toLp_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∃ h : ContMDiffSection.toLp 2 μ v ∈ (LinearPMap.hodgeLaplacian
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)†).domain,
      LinearPMap.hodgeLaplacian
          (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
          (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
            hm)† ⟨_, h⟩ =
        ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) v) := by
  set A := sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm
  set B := sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
    hm
  -- `d₀† = A††` and `d₀†† = A†††` act by `P'` and `P`; `d₁ = B†` and `d₁† = B††` by `Q` and `Q'`.
  obtain ⟨h₀, hA₀⟩ := exists_adjoint_adjoint_sectionChartSobolevRealization_toLp_eq (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm v
  obtain ⟨h₀', hA₀'⟩ := exists_adjoint_adjoint_adjoint_sectionChartSobolevRealization_toLp_eq
    (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hμ hψ hρψ hφ hχφ hP hP' hPP' hm
    (P' v)
  obtain ⟨h₁, hB₁⟩ := exists_adjoint_sectionChartSobolevRealization_toLp_eq (t := t') (ρ := χ)
    (hρ := hχ) (b := b') (t' := t'') (χ := σ) (hχ := hσ) (b' := b'') hμ hφ hχφ hϑ hσϑ hQ hQ' hQQ'
    hm v
  obtain ⟨h₁', hB₁'⟩ := exists_adjoint_adjoint_sectionChartSobolevRealization_toLp_eq (t := t')
    (ρ := χ) (hρ := hχ) (b := b') (t' := t'') (χ := σ) (hχ := hσ) (b' := b'') hμ hφ hχφ hϑ hσϑ hQ
    hQ' hQQ' hm (Q v)
  have hmem₀ : A†† ⟨_, h₀⟩ ∈ A†††.domain := by rw [hA₀]; exact h₀'
  have hmem₁ : B† ⟨_, h₁⟩ ∈ B††.domain := by rw [hB₁]; exact h₁'
  refine ⟨LinearPMap.mem_hodgeLaplacian_domain.2 ⟨⟨h₀, hmem₀⟩, ⟨h₁, hmem₁⟩⟩, ?_⟩
  rw [LinearPMap.hodgeLaplacian_apply, LinearPMap.adjointComp_apply,
    LinearPMap.adjointComp_apply]
  calc A††† ⟨A†† ⟨_, h₀⟩, hmem₀⟩ + B†† ⟨B† ⟨_, h₁⟩, hmem₁⟩
      = A††† ⟨_, h₀'⟩ + B†† ⟨_, h₁'⟩ := by
        congr 1
        · exact congrArg A††† (Subtype.ext hA₀)
        · exact congrArg B†† (Subtype.ext hB₁)
    _ = ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) v) := by
        rw [hA₀', hB₁', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add]

/-- **Smooth sections lie in the domain of the Laplacian of the complex.** Let `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(G)` be classical pseudodifferential operators of order `m ≥ 0` with formal adjoints
`P'` and `Q'` of order `m`. The class of every smooth section of `F` lies in the domain of the
Laplacian `d₀ d₀† + d₁† d₁` of the weak realizations `d₀ = (P')†` of `P` and `d₁ = (Q')†` of `Q`. -/
theorem toLp_mem_domain_hodgeLaplacian
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ContMDiffSection.toLp 2 μ v ∈ (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†).domain :=
  (exists_hodgeLaplacian_toLp_eq hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm v).1

/-- **On smooth sections the Laplacian of the complex is `P P' + Q' Q`.** Under the hypotheses of
`TauCeti.toLp_mem_domain_hodgeLaplacian`, the Laplacian `d₀ d₀† + d₁† d₁` of the weak realizations
`d₀ = (P')†` of `P` and `d₁ = (Q')†` of `Q` sends the class of a smooth section `v` of `F` to the
class of `(P P' + Q' Q) v`. -/
theorem hodgeLaplacian_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    LinearPMap.hodgeLaplacian
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)†
        ⟨_, toLp_mem_domain_hodgeLaplacian hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm v⟩ =
      ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) v) :=
  (exists_hodgeLaplacian_toLp_eq hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm v).2

/-! ### The Laplacian of an elliptic complex and its harmonic sections -/

/-- **The Laplacian of an elliptic complex is the realization of `P P' + Q' Q`.** On a compact
manifold modelled on `ℝⁿ`, with a finite measure `μ` that has a smooth positive density, let `E`,
`F`, `G` be bundles with Hermitian fibres, that of `F` smooth, and
`Γ(E) --P--> Γ(F) --Q--> Γ(G)` classical pseudodifferential operators of order `m ≥ 0` with
`Q ∘ P = 0`, with formal adjoints `P'` and `Q'` of order `m`, such that `P P' + Q' Q` is elliptic
of order `2m`. Then the Laplacian `d₀ d₀† + d₁† d₁` of the weak realizations `d₀ = (P')†` of `P`
and `d₁ = (Q')†` of `Q`, on its maximal domain, is the realization of `P P' + Q' Q` in `L²(F, μ)`
with domain `H^{2m}(M; F)`. -/
theorem IsSectionClassicalElliptic.hodgeLaplacian_eq_sectionChartSobolevRealization
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 ≤ m) :
    LinearPMap.hodgeLaplacian
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)† =
      sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ
        (P ∘ₗ P' + Q' ∘ₗ Q) (mul_nonneg zero_le_two hm) := by
  have hc₀ := LinearPMap.adjoint_isClosed (dense_domain_sectionChartSobolevRealization hμ he' φ t'
    χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)
  have hd₀ : Dense ((sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ
      P' hm)†.domain : Set (LpSection ℂ V E 2 μ)) :=
    dense_adjoint_domain_sectionChartSobolevRealization hμ hψ hρψ hφ hχφ hP hP' hPP' hm
  have hc₁ := LinearPMap.adjoint_isClosed (dense_domain_sectionChartSobolevRealization hμ he'' ϑ
    t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q' hm)
  have hd₁ := dense_adjoint_domain_sectionChartSobolevRealization (t := t') (ρ := χ) (hρ := hχ)
    (b := b') (t' := t'') (χ := σ) (hχ := hσ) (b' := b'') hμ hφ hχφ hϑ hσϑ hQ hQ' hQQ' hm
  have hL := LinearPMap.isSelfAdjoint_hodgeLaplacian hd₀ hc₀.isClosable hc₁ hd₁
    (range_adjoint_sectionChartSobolevRealization_le_ker hμ hψ hρψ hφ hχφ hϑ hσϑ hP' hQ' hPP' hQQ'
      hQP hm)
  have hD := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  have hDD := forall_integral_inner_comp_add_comp_eq hPP' hQQ'
  have h2m := mul_nonneg zero_le_two hm
  have hR := isFormalAdjoint_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ
    hχ b' hφ hχφ h2m hD hD hDD
  -- Every `g` in the domain of the Laplacian `Δ` is a weak solution of `(P P' + Q' Q) g = Δ g`,
  -- since `Δ` is symmetric and acts on smooth sections by `P P' + Q' Q`.
  have hweak (g : (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†).domain) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      ⟪(g : LpSection ℂ W F 2 μ), ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) u)⟫_ℂ =
        ⟪LinearPMap.hodgeLaplacian
          (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
          (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
            hm)† g, ContMDiffSection.toLp 2 μ u⟫_ℂ := by
    rw [← hodgeLaplacian_toLp (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b')
      (t'' := t'') (hσ := hσ) (b'' := b'') hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm u]
    exact (hL.isFormalAdjoint g ⟨_, toLp_mem_domain_hodgeLaplacian (t := t) (hρ := hρ) (b := b)
      (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hμ hψ hρψ hφ hχφ hϑ
      hσϑ hP hP' hQ hQ' hPP' hQQ' hm u⟩).symm
  refine LinearPMap.eq_of_le_of_isFormalAdjoint hL hR ⟨fun g hg ↦ ?_, fun g g' hgg' ↦ ?_⟩
  · -- Elliptic regularity for weak solutions puts `g` in `H^{2m}(M; F)`.
    obtain ⟨x, hx⟩ := hΔ.exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq hμ he' φ t' χ
      hχ b' hφ hχφ h2m hF hD hDD (hweak ⟨g, hg⟩)
    exact (mem_domain_sectionChartSobolevRealization_iff hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ
      b' hφ hχφ _ h2m).2 ⟨x, hx⟩
  · -- Both values have the same inner products with the classes of smooth sections.
    refine (ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) 2 μ
      ENNReal.ofNat_ne_top).eq_of_inner_left ℂ fun u ↦ ?_
    have hu := hR g' ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ
      he' φ t' χ hχ b' hφ hχφ _ h2m u⟩
    rw [sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ _
      h2m hD u] at hu
    rw [hu, ← hgg', hweak]

/-- **The kernel of the realization of the Laplacian.** On a compact manifold modelled on `ℝⁿ`,
with a finite measure `μ` that has a smooth positive density, let `E`, `F`, `G` be bundles with
Hermitian fibres, that of `F` smooth, and `P : Γ(E) → Γ(F)`, `Q : Γ(F) → Γ(G)` classical
pseudodifferential operators of order `m ≥ 0` with formal adjoints `P'` and `Q'` of order `m`,
such that `P P' + Q' Q` is elliptic of order `2m`. The kernel of the realization of `P P' + Q' Q`
in `L²(F, μ)` with domain `H^{2m}(M; F)` consists of the classes of the smooth sections `h` of `F`
with `P' h = 0` and `Q h = 0`. -/
theorem IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_comp_add_comp
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m) :
    (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ
        (P ∘ₗ P' + Q' ∘ₗ Q) (mul_nonneg zero_le_two hm)).ker =
      (LinearMap.ker P' ⊓ LinearMap.ker Q).map (ContMDiffSection.toLp 2 μ) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have hD := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  have h2m := mul_nonneg zero_le_two hm
  rw [← ContMDiffSection.ker_comp_add_comp_eq_inf_ker hPP' hQQ']
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · -- By elliptic regularity `f` lies in every `H^s(M; F)`, so it is a smooth section.
    obtain ⟨u, rfl⟩ := (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he' φ t'
      χ hχ b' hμ hφ hχφ f).2 fun s hs ↦
        hΔ.ker_sectionChartSobolevRealization_subset_range_sectionChartSobolevToLpSection hμ he' φ
          t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ h2m hD hs hf
    obtain ⟨y, hy, hy0⟩ := LinearPMap.mem_ker_iff.1 hf
    refine ⟨u, ContMDiffSection.toLp_injective 2 μ ?_, rfl⟩
    rw [map_zero, ← sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b'
      hφ hχφ _ h2m hD u, ← hy0]
    exact congrArg _ (Subtype.ext hy)
  · rintro _ ⟨u, hu, rfl⟩
    exact LinearPMap.mem_ker_iff.2 ⟨_, rfl, by
      rw [sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ _
        h2m hD u, LinearMap.mem_ker.1 hu, map_zero]⟩

/-- **Harmonic sections of an elliptic complex are smooth.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.hodgeLaplacian_eq_sectionChartSobolevRealization`, the `L²`
harmonic sections `ker d₁ ∩ ker d₀†` of the weak realizations `d₀ = (P')†` of `P` and
`d₁ = (Q')†` of `Q` are exactly the classes of the smooth sections `h` of `F` with `P' h = 0` and
`Q h = 0`, the kernel of the realization of `P P' + Q' Q`. -/
theorem IsSectionClassicalElliptic.harmonicSpace_eq_map_toLp
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 ≤ m) :
    LinearPMap.harmonicSpace
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)† =
      (LinearMap.ker P' ⊓ LinearMap.ker Q).map (ContMDiffSection.toLp 2 μ) := by
  have hc₀ := LinearPMap.adjoint_isClosed (dense_domain_sectionChartSobolevRealization hμ he' φ t'
    χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)
  have hd₁ := dense_adjoint_domain_sectionChartSobolevRealization (t := t') (ρ := χ) (hρ := hχ)
    (b := b') (t' := t'') (χ := σ) (hχ := hσ) (b' := b'') hμ hφ hχφ hϑ hσϑ hQ hQ' hQQ' hm
  rw [← LinearPMap.ker_hodgeLaplacian hc₀.isClosable hd₁,
    hΔ.hodgeLaplacian_eq_sectionChartSobolevRealization hμ hψ hρψ hφ hχφ hϑ hσϑ hF hP hP' hQ hQ'
      hPP' hQQ' hQP hm,
    hΔ.ker_sectionChartSobolevRealization_comp_add_comp hμ hφ hχφ hP hP' hQ hQ' hPP' hQQ' hm]

/-- Under the hypotheses of `TauCeti.IsSectionClassicalElliptic.harmonicSpace_eq_map_toLp`, the
`L²` harmonic sections of the weak realizations of an elliptic complex have the dimension of the
space of smooth sections `h` of `F` with `P' h = 0` and `Q h = 0`. -/
theorem IsSectionClassicalElliptic.finrank_harmonicSpace
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 ≤ m) :
    Module.finrank ℂ (LinearPMap.harmonicSpace
        (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
        (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
          hm)†) =
      Module.finrank ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [hΔ.harmonicSpace_eq_map_toLp hμ hψ hρψ hφ hχφ hϑ hσϑ hF hP hP' hQ hQ' hPP' hQQ' hQP hm]
  exact (Submodule.equivMapOfInjective _ (ContMDiffSection.toLp_injective 2 μ) _).finrank_eq.symm

include hμ in
/-- Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_comp_add_comp`, with the
Hermitian metric of `F` smooth and `m > 0`, the smooth sections `h` of `F` with `P' h = 0` and
`Q h = 0` form a finite-dimensional space: their
classes are the kernel of the realization of `P P' + Q' Q`, which has compact resolvent. For fibre
inner products over `ℝ` this is `TauCeti.finiteDimensional_ker_inf_ker_of_exact`. -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_inf_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 < m) :
    FiniteDimensional ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Chart and frame data of `F` whose chart cutoffs add up to `1`.
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have he' (j : Fin N') := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c' j)
  set t' : Fin N' → Trivialization W (π W F) := fun j ↦ trivializationAt W F (c' j)
  set b' := Module.finBasis ℂ W
  have hD := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  have hfin := (hΔ.hasCompactResolvent_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ hF
    hD (by positivity)
    (forall_integral_inner_comp_add_comp_eq hPP' hQQ')).finiteDimensional_ker
  rw [hΔ.ker_sectionChartSobolevRealization_comp_add_comp (t' := t') (hχ := hχ) (b' := b') hμ hφ
    hχφ hP hP' hQ hQ' hPP' hQQ' hm.le] at hfin
  exact
    (Submodule.equivMapOfInjective _ (ContMDiffSection.toLp_injective 2 μ) _).symm.finiteDimensional

/-! ### The smooth Hodge decomposition -/

include hμ in
/-- **The smooth Hodge decomposition of an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevRealization_comp_add_comp`, with the
Hermitian metric of `F` smooth and `m > 0`, every smooth section `f` of `F` is
`(P P' + Q' Q) w + h` for smooth sections `w` and `h` of `F` with `P' h = 0` and `Q h = 0`. Here
`h` is the orthogonal projection of `f` onto the harmonic sections, and `w` solves
`(P P' + Q' Q) w = f - h`. -/
theorem IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 < m)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ∃ w, f - (P ∘ₗ P' + Q' ∘ₗ Q) w ∈ LinearMap.ker P' ⊓ LinearMap.ker Q := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- Chart and frame data of `F` whose chart cutoffs add up to `1`.
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have he' (j : Fin N') := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c' j)
  set t' : Fin N' → Trivialization W (π W F) := fun j ↦ trivializationAt W F (c' j)
  set b' := Module.finBasis ℂ W
  have hD := comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ'
  have hDD := forall_integral_inner_comp_add_comp_eq hPP' hQQ'
  have h2m : 0 < 2 * m := by positivity
  set R := sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ
    (P ∘ₗ P' + Q' ∘ₗ Q) h2m.le
  have hRs := hΔ.isSelfAdjoint_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ h2m.le hF
    hD hDD
  have hRc := hΔ.hasCompactResolvent_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ hF
    hD h2m hDD
  have := hRc.hasOrthogonalProjection_ker
  have hker := hΔ.ker_sectionChartSobolevRealization_comp_add_comp (t' := t') (hχ := hχ) (b' := b')
    hμ hφ hχφ hP hP' hQ hQ' hPP' hQQ' hm.le
  -- `h` is the projection of `f` onto the kernel, and `R g = f - h` since `f - h ⊥ ker R`.
  obtain ⟨h, hh, hπ⟩ := hker.le (R.ker.starProjection_apply_mem (ContMDiffSection.toLp 2 μ f))
  obtain ⟨g, hg⟩ := (hRs.exists_apply_eq_iff_mem_orthogonal_ker hRc).2
    (R.ker.sub_starProjection_mem_orthogonal (ContMDiffSection.toLp 2 μ f))
  rw [← hπ, ← map_sub] at hg
  -- Elliptic regularity: `R g` is smooth, so `g` lies in every `H^s(M; F)` and is smooth.
  obtain ⟨w, hw⟩ := (exists_toLp_eq_iff_forall_mem_range_sectionChartSobolevToLpSection he' φ t' χ
    hχ b' hμ hφ hχφ g).2 fun s hs ↦
      range_sectionChartSobolevToLpSection_subset he' φ t' χ hχ b' hμ hφ hχφ hs
        (le_add_of_nonneg_right h2m.le) <|
        (hΔ.sectionChartSobolevRealization_apply_mem_range_iff hμ he' φ t' χ hχ b' hφ hχφ he' φ t'
          χ hχ b' hφ hχφ h2m.le hD hs g).1
          ⟨toSectionChartSobolevSpace he' φ t' χ hχ b' s (f - h), by
            rw [sectionChartSobolevToLpSection_toSectionChartSobolevSpace, hg]⟩
  refine ⟨w, ?_⟩
  have hDw : (P ∘ₗ P' + Q' ∘ₗ Q) w = f - h := ContMDiffSection.toLp_injective 2 μ <| by
    rw [← sectionChartSobolevRealization_toLp hμ he' φ t' χ hχ b' hφ hχφ he' φ t' χ hχ b' hφ hχφ _
      h2m.le hD w, ← hg]
    exact congrArg R (Subtype.ext hw)
  rwa [hDw, sub_sub_cancel]

include hμ in
/-- **The smooth Hodge splitting of an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker`, the smooth sections of `F` are
the sums of an element of the range of `P`, a smooth harmonic section, killed by `P'` and `Q`, and
an element of the range of `Q'`. -/
theorem IsSectionClassicalElliptic.range_sup_ker_inf_ker_sup_range_eq_top
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 < m) :
    LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) ⊔ LinearMap.range Q' = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨w, hw⟩ := hΔ.exists_sub_mem_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hm f
  have hf : f = P (P' w) + (f - (P ∘ₗ P' + Q' ∘ₗ Q) w) + Q' (Q w) := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply]
    abel
  rw [hf]
  exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨_, rfl⟩))
    (Submodule.mem_sup_left (Submodule.mem_sup_right hw))) (Submodule.mem_sup_right ⟨_, rfl⟩)

/-! ### The smooth cohomology of an elliptic complex -/

include hμ in
/-- **Closed smooth sections are exact up to harmonic ones.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.exists_sub_mem_ker_inf_ker`, if `Q ∘ P = 0`, a smooth section
`f` of `F` with `Q f = 0` is the sum of an element of the range of `P` and a smooth harmonic
section, killed by `P'` and `Q`. -/
theorem IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    LinearMap.ker Q = LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine le_antisymm (fun f hf ↦ ?_) (sup_le (LinearMap.range_le_ker_iff.2 hQP) inf_le_right)
  obtain ⟨w, hw⟩ := hΔ.exists_sub_mem_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hm f
  exact mem_range_sup_ker_inf_ker_of_sub_mem
    (ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq
      (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ')) hQP hf hw

include hμ in
/-- Under the hypotheses of `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`,
inside `ker Q` the range of `P` and the smooth harmonic sections are complementary. -/
private theorem IsSectionClassicalElliptic.isCompl_comap_range_comap_ker_inf_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    IsCompl ((LinearMap.range P).comap (LinearMap.ker Q).subtype)
      ((LinearMap.ker P' ⊓ LinearMap.ker Q).comap (LinearMap.ker Q).subtype) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  exact isCompl_comap_range_comap_ker_inf_ker_of_disjoint
    (ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq hPP')
    (hΔ.ker_eq_range_sup_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm)

include hμ in
/-- **The smooth cohomology of an elliptic complex is represented by harmonic sections.** Under the
hypotheses of `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`, the cohomology
`ker Q ⧸ range P` of the complex of smooth sections at `F` is isomorphic to the space of smooth
harmonic sections, killed by `P'` and `Q`. The inverse sends a harmonic section to its class
(`TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv_symm_apply`). -/
noncomputable def IsSectionClassicalElliptic.kerQuotientRangeEquiv
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) ≃ₗ[ℂ]
      ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) :=
  (Submodule.quotientEquivOfIsCompl _ _
    (hΔ.isCompl_comap_range_comap_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm)).trans
    (Submodule.comapSubtypeEquivOfLe inf_le_right)

/-- The isomorphism `TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv` sends the class of
a smooth harmonic section to itself: its inverse sends a smooth section `h` of `F` with `P' h = 0`
and `Q h = 0` to the class of `h` in `ker Q ⧸ range P`. -/
@[simp]
theorem IsSectionClassicalElliptic.kerQuotientRangeEquiv_symm_apply
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) (h : ↥(LinearMap.ker P' ⊓ LinearMap.ker Q)) :
    (hΔ.kerQuotientRangeEquiv hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm).symm h =
      Submodule.Quotient.mk ⟨h, (Submodule.mem_inf.1 h.property).2⟩ := by
  rw [kerQuotientRangeEquiv, LinearEquiv.symm_trans_apply,
    Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.comapSubtypeEquivOfLe_symm_apply]

/-- **The harmonic representative of a smooth cohomology class.** The isomorphism
`TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv` sends the class of a smooth section `f`
with `Q f = 0` to a smooth harmonic section differing from `f` by an element of the range of `P`. -/
theorem IsSectionClassicalElliptic.sub_kerQuotientRangeEquiv_mk_mem_range
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) (f : LinearMap.ker Q) :
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) -
        (hΔ.kerQuotientRangeEquiv hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm
          (Submodule.Quotient.mk f) : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ∈
      LinearMap.range P := by
  have h := (hΔ.kerQuotientRangeEquiv hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm).symm_apply_apply
    (Submodule.Quotient.mk f)
  rw [kerQuotientRangeEquiv_symm_apply, eq_comm, Submodule.Quotient.eq] at h
  exact h

include hμ in
/-- **The smooth cohomology of an elliptic complex is finite dimensional.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`, the cohomology `ker Q ⧸ range P`
of the complex of smooth sections `Γ(E) --P--> Γ(F) --Q--> Γ(G)` at `F` is finite dimensional. -/
theorem IsSectionClassicalElliptic.finiteDimensional_ker_quotient_range
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    FiniteDimensional ℂ (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) :=
  have := hΔ.finiteDimensional_ker_inf_ker hμ hF hP hP' hQ hQ' hPP' hQQ' hm
  (hΔ.kerQuotientRangeEquiv hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm).symm.finiteDimensional

include hμ in
/-- **Hodge theorem for the smooth cohomology of an elliptic complex.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker`, the cohomology `ker Q ⧸ range P`
of the complex of smooth sections at `F` has the dimension of the space of smooth harmonic sections,
killed by `P'` and `Q`. -/
theorem IsSectionClassicalElliptic.finrank_ker_quotient_range
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (hm : 0 < m) :
    Module.finrank ℂ (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) =
      Module.finrank ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) :=
  (hΔ.kerQuotientRangeEquiv hμ hF hP hP' hQ hQ' hPP' hQQ' hQP hm).finrank_eq


end SmoothHodge

/-! ### Fibres with real inner products invariant under `i` -/

section IsFormalAdjoint

open scoped RealInnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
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
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, IsScalarTower ℝ ℂ (G x)]
  [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ X G]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {r : ℝ}
  (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)

include hμ hF

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ X] [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)] in
/-- **Closed smooth sections are exact up to harmonic ones**, for fibres with real inner products
invariant under `i`. On a compact manifold with a finite measure `μ` having a smooth positive
density, let `Γ(E) --P--> Γ(F) --Q--> Γ(G)` be a complex, `Q ∘ P = 0`, of complex-linear
operators between bundles with smooth real fibre metrics, that of `F` invariant under `i`, with
formal adjoints `P'` and `Q'` for `μ` and these metrics, whose Laplacian `P P' + Q' Q` is an
elliptic classical pseudodifferential operator of some order `r`. Then a smooth section `f` of `F`
with `Q f = 0` is the sum of an element of the range of `P` and a smooth harmonic section, killed
by `P'` and `Q`.

This is `TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker` for real fibre metrics
invariant under `i`, the form in which the complexifications of real bundles carry their metrics
(`Bundle.ContMDiffRiemannianMetric.complexificationRealInnerProductSpace`). The real structure of
such fibres is that of `ℂ ⊗ V`, not the restriction of scalars of a Hermitian metric, so the
Hermitian statement does not apply to them. -/
theorem IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint
    (hΔ : IsSectionClassicalElliptic r (P ∘ₗ P' + Q' ∘ₗ Q))
    (hΔr : P ∘ₗ P' + Q' ∘ₗ Q ∈ sectionClassicalPseudodifferentialOperators r)
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ) (hQP : Q ∘ₗ P = 0) :
    LinearMap.ker Q = LinearMap.range P ⊔ (LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := X) (V := G)
  -- The Laplacian `Δ = P P' + Q' Q` is its own formal adjoint.
  have hΔΔ : ((P ∘ₗ P' + Q' ∘ₗ Q).restrictScalars ℝ).IsFormalAdjoint
      ((P ∘ₗ P' + Q' ∘ₗ Q).restrictScalars ℝ) μ := by
    rw [LinearMap.restrictScalars_add, LinearMap.restrictScalars_comp,
      LinearMap.restrictScalars_comp]
    exact hPP'.isFormalAdjoint_comp_add_comp hQQ'
  -- The kernel of `Δ` is `ker P' ⊓ ker Q`, read over `ℂ`.
  have hΔker : LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q) = LinearMap.ker P' ⊓ LinearMap.ker Q := by
    have h := hPP'.ker_comp_add_comp_eq_inf_ker hQQ'
    rw [← LinearMap.restrictScalars_comp, ← LinearMap.restrictScalars_comp,
      ← LinearMap.restrictScalars_add, LinearMap.ker_restrictScalars, LinearMap.ker_restrictScalars,
      LinearMap.ker_restrictScalars, ← Submodule.restrictScalars_inf] at h
    exact Submodule.restrictScalars_injective ℝ _ _ h
  -- The range of `Q'` meets the kernel of `Q` trivially, read over `ℂ`.
  have hd : Disjoint (LinearMap.range Q') (LinearMap.ker Q) := by
    have h := hQQ'.symm.disjoint_range_ker
    rw [LinearMap.range_restrictScalars, LinearMap.ker_restrictScalars] at h
    exact (Submodule.disjoint_restrictScalars_iff ℝ).1 h
  refine le_antisymm (fun f hf ↦ ?_) (sup_le (LinearMap.range_le_ker_iff.2 hQP) inf_le_right)
  -- Decompose `f = Δ w + h` with `Δ h = 0`, so that `P' h = 0` and `Q h = 0`.
  obtain ⟨_, ⟨w, rfl⟩, h, hh, rfl⟩ := Submodule.mem_sup.1
    ((hΔ.isCompl_range_ker_of_isFormalAdjoint hμ hF hF hΔr hΔΔ).sup_eq_top ▸
      Submodule.mem_top (x := f))
  exact mem_range_sup_ker_inf_ker_of_sub_mem (w := w) hd hQP hf
    (by rwa [add_sub_cancel_left, ← hΔker])

omit [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ X] [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)] in
/-- **The smooth cohomology of an elliptic complex is represented by harmonic sections**, for
fibres with real inner products invariant under `i`. Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint`, the
cohomology `ker Q ⧸ range P` of the complex of smooth sections at `F` has the dimension of the
space of smooth harmonic sections, killed by `P'` and `Q`. This is
`TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range` for real fibre metrics. -/
theorem IsSectionClassicalElliptic.finrank_ker_quotient_range_of_isFormalAdjoint
    (hΔ : IsSectionClassicalElliptic r (P ∘ₗ P' + Q' ∘ₗ Q))
    (hΔr : P ∘ₗ P' + Q' ∘ₗ Q ∈ sectionClassicalPseudodifferentialOperators r)
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hQQ' : (Q.restrictScalars ℝ).IsFormalAdjoint (Q'.restrictScalars ℝ) μ) (hQP : Q ∘ₗ P = 0) :
    Module.finrank ℂ (LinearMap.ker Q ⧸ (LinearMap.range P).comap (LinearMap.ker Q).subtype) =
      Module.finrank ℂ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  -- The range of `P` meets the kernel of `P'` trivially, read over `ℂ`.
  have hd : Disjoint (LinearMap.range P) (LinearMap.ker P') := by
    have h := hPP'.disjoint_range_ker
    rw [LinearMap.range_restrictScalars, LinearMap.ker_restrictScalars] at h
    exact (Submodule.disjoint_restrictScalars_iff ℝ).1 h
  -- Inside `ker Q`, the range of `P` and the harmonic sections are complementary.
  have hc := isCompl_comap_range_comap_ker_inf_ker_of_disjoint hd
    (hΔ.ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint hμ hF hΔr hPP' hQQ' hQP)
  rw [(Submodule.quotientEquivOfIsCompl _ _ hc).finrank_eq,
    (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq]

end IsFormalAdjoint

/-! ### Complexifications of real complexes -/

section Complexification

open ContMDiffSection
open scoped TensorProduct RealInnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
  [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)] [∀ x, IsTopologicalAddGroup (U x)]
  [∀ x, ContinuousSMul ℝ (U x)] [FiberBundle K U] [VectorBundle ℝ K U]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] U x)] [∀ x, IsComplexificationTopology (U x)]
  {gV : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V}
  {gW : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ G W}
  {gU : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ K U}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K, U⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K, U⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {r : ℝ}

/-- **The smooth cohomology of the complexification of a real elliptic complex.** On a compact
manifold with a finite measure `μ` having a smooth positive density, let
`Γ(V) --P--> Γ(W) --Q--> Γ(U)` be a complex, `Q ∘ P = 0`, of real operators between real bundles
with smooth Riemannian metrics `gV`, `gW`, `gU`, with formal adjoints `P'` and `Q'` for `μ` and
these metrics, such that the complexification of the Laplacian `P P' + Q' Q` is an elliptic
classical pseudodifferential operator of some order `r`. Then the cohomology
`ker Q_ℂ ⧸ range P_ℂ` at `ℂ ⊗ W` of the complexified complex of smooth sections has complex
dimension the real dimension of the space of smooth real harmonic sections, killed by `P'` and
`Q`.

The complexified Laplacian is formally self-adjoint for the complexified metrics
`g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')`, which are invariant under `i`, so
`TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range_of_isFormalAdjoint` identifies this
cohomology with the complex harmonic sections, killed by `P'_ℂ` and `Q_ℂ`. These are the sections
whose real and imaginary parts are real harmonic sections, the complexification of the real
harmonic sections (`ContMDiffSection.finrank_eq_finrank_of_forall_mem_iff`). -/
theorem IsSectionClassicalElliptic.finrank_ker_quotient_range_complexifyLinearMap
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hΔ : IsSectionClassicalElliptic r (complexifyLinearMap (P ∘ₗ P' + Q' ∘ₗ Q)))
    (hΔr : complexifyLinearMap (P ∘ₗ P' + Q' ∘ₗ Q) ∈ sectionClassicalPseudodifferentialOperators r)
    (hPP' : ((WithFiberMetric.contMDiffSectionEquiv (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
        gV.toContinuousRiemannianMetric).toLinearMap ∘ₗ P' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
        gW.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQQ' : ((WithFiberMetric.contMDiffSectionEquiv (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
        gU.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
        gW.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ Q' ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
        gU.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    (hQP : Q ∘ₗ P = 0) :
    Module.finrank ℂ (LinearMap.ker (complexifyLinearMap Q) ⧸
        (LinearMap.range (complexifyLinearMap P)).comap
          (LinearMap.ker (complexifyLinearMap Q)).subtype) =
      Module.finrank ℝ ↥(LinearMap.ker P' ⊓ LinearMap.ker Q) := by
  -- Install the complexified metrics on the fibres of `ℂ ⊗ V`, `ℂ ⊗ W` and `ℂ ⊗ U`, keeping
  -- their topologies and their real and complex module structures.
  let : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] V x) := gV.complexificationNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] V x) := gV.complexificationRealInnerProductSpace
  let : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] W x) := gW.complexificationNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] W x) := gW.complexificationRealInnerProductSpace
  let : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] U x) := gU.complexificationNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] U x) := gU.complexificationRealInnerProductSpace
  have := gV.isContMDiffRiemannianBundle_complexification
  have := gW.isContMDiffRiemannianBundle_complexification
  have := gU.isContMDiffRiemannianBundle_complexification
  -- The complexified metric of `W` is invariant under multiplication by `i`.
  have hI (x : M) (v w : ℂ ⊗[ℝ] W x) : ⟪Complex.I • v, Complex.I • w⟫_ℝ = ⟪v, w⟫_ℝ := by
    rw [gW.complexificationRealInnerProductSpace_inner,
      gW.complexificationRealInnerProductSpace_inner, gW.complexification_inner_smul_I]
  rw [map_add, complexifyLinearMap_comp, complexifyLinearMap_comp] at hΔ hΔr
  rw [hΔ.finrank_ker_quotient_range_of_isFormalAdjoint hμ hI hΔr
    hPP'.isFormalAdjoint_complexifyLinearMap hQQ'.isFormalAdjoint_complexifyLinearMap
    (by rw [← complexifyLinearMap_comp, hQP, map_zero])]
  refine finrank_eq_finrank_of_forall_mem_iff fun s ↦ ?_
  simp only [Submodule.mem_inf, mem_ker_complexifyLinearMap_iff]
  tauto

end Complexification

end TauCeti
