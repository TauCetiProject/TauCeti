/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ContinuousFamily
public import TauCeti.Analysis.Fredholm.Criteria
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ContinuousQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DirectSum
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich

/-!
# The index of an elliptic operator between vector bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over
`M` with finite-dimensional model fibres, and read the Sobolev spaces `H^s(M; E)` and `H^s(M; F)`
through chart and frame data whose chart cutoffs add up to `1` (`TauCeti.sectionChartSobolevSpace`).
An elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` extends to a
Fredholm operator `P_s : H^s(M; E) → H^{s - m}(M; F)`
(`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`), so it has an
integer index `dim ker P_s - dim coker P_s` (`ContinuousLinearMap.index`), which does not depend on
`s` (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq`). This file proves
the elementary rules for this index of Atiyah and Singer, §6, for operators between bundles. They
are the bundle forms of the rules in `TauCeti.Analysis.Pseudodifferential.Manifold.Index`.

* **The index ignores lower order terms.** Adding an operator `R : Γ(E) → Γ(F)` of any order
  `m' < m` keeps `P + R` Fredholm with the same index
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_add_of_mem`): the
  extension of `R` to `H^s(M; E) → H^{s - m}(M; F)` gains `m - m' > 0` orders, so it is compact by
  Rellich's theorem (`TauCeti.isCompactOperator_sectionChartSobolevExtension_of_mem`), and compact
  perturbations keep the index (`ContinuousLinearMap.index_add_of_isCompactOperator`). In
  particular the index depends only on the principal symbol `σ_m(P)(x, ξ) : E_x → F_x`
  (`index_sectionChartSobolevExtension_eq_of_sectionClassicalPrincipalSymbol_eq` in
  `TauCeti.IsSectionClassicalElliptic`). On smooth sections, where the index involves no chart and
  frame data, `P + R` and `P` have the same index for `R` of order `m - 1`
  (`TauCeti.IsSectionClassicalElliptic.index_add_of_mem_sub_one`).
* **The index is additive under composition.** For elliptic `P : Γ(E) → Γ(F)` of order `m` and
  `S : Γ(F) → Γ(G)` of order `m'`, the extension of `S ∘ P` is the composition of those of `S` and
  `P` (`TauCeti.sectionChartSobolevExtension_comp_of_mem`), so its index is the sum of their
  indices (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp`).
  Composing with an operator whose extension is bijective keeps the index
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp_of_bijective`).
* **Operators with a positive scalar principal symbol have index zero.** If the principal symbol
  of `Λ : Γ(E) → Γ(E)` is `a(x, ξ) • 1` for a scalar function `a` with values in the slit plane
  `ℂ \ (-∞, 0]` at nonzero covectors, for instance a positive one, the index of `Λ` is `0`
  (`index_sectionChartSobolevExtension_eq_zero_of_sectionClassicalPrincipalSymbol_eq_smul_id`).
  The square root of `a`, taken in the slit plane, times the identity, is a smooth homogeneous
  symbol (`TauCeti.smul_id_mem_sectionHomogeneousCotangentSymbols`) and so the principal symbol of
  an operator `R` of order `m / 2` of the same kind. Then `R ∘ R` and `Λ` have the same principal
  symbol, so the index of `Λ` is twice that of `R`; repeating, it is divisible by every power of
  `2`, hence `0`.
* **Changing the order keeps the index** (Atiyah and Singer, (6.3)). Composing an elliptic `P` on
  the right with such an operator `Λ` keeps the index
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp_of_eq_smul_id`).
  On a compact manifold there are such operators of every real order, so every elliptic operator
  between `E` and `F` has the index of an elliptic operator between `E` and `F` of any prescribed
  order (`TauCeti.IsSectionClassicalElliptic.exists_index_sectionChartSobolevExtension_eq`).
* **A parametrix has the opposite index.** If `Q : Γ(F) → Γ(E)` of order `-m` inverts `P` on both
  sides modulo operators of negative order, then both composites of the extensions are compact
  perturbations of the identity, and `index Q = -index P`
  (`TauCeti.index_sectionChartSobolevExtension_eq_neg_of_comp_sub_id_mem_of_neg`).
* **The index is locally constant in elliptic families.** Along a family `x ↦ ∑ₖ fₖ(x) Aₖ` of
  elliptic operators `Γ(E) → Γ(F)` of order `m` with continuous coefficients `fₖ`, the extensions
  depend continuously on `x` in operator norm, so the index is locally constant
  (`TauCeti.isLocallyConstant_index_sectionChartSobolevExtension_sum_smul`). In particular two
  operators whose principal symbols are joined by the straight-line homotopy
  `(1 - τ) σ_m(P) + τ σ_m(R)` of symbols bijective off the zero section have the same index
  (`TauCeti.index_sectionChartSobolevExtension_eq_of_segment`), which is (6.2) of Atiyah and Singer
  for straight-line homotopies.
* **The index is invariant under homotopies of elliptic symbols.** Let `y ↦ a_y` be a family of
  smooth positively homogeneous `Hom(E, F)`-valued symbols of degree `m`, bijective at every
  nonzero covector, whose readings in all trivializations and charts depend continuously on `y`
  as homogeneous symbols. For any operators `P_y : Γ(E) → Γ(F)` of order `m` with principal
  symbols `a_y`, the index of `P_y` is a locally constant function of `y`
  (`isLocallyConstant_index_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq` in
  `TauCeti`); no continuity of `y ↦ P_y` is assumed. Indeed the continuous linear quantization `Q`
  of principal symbols between bundles
  (`TauCeti.exists_linearMap_sectionClassicalPrincipalSymbol_eq_and_continuous`) gives a family
  `Q(a_y)` with the same principal symbols, hence the same indices, and with extensions continuous
  in `y` in operator norm. So two operators whose principal symbols are joined by such a family
  over a preconnected space, for instance over `[0, 1]`, have the same index
  (`TauCeti.index_sectionChartSobolevExtension_eq_of_homotopy`), which is (6.2) of Atiyah and
  Singer. A family whose readings are jointly smooth in the parameter, the position and the
  nonzero frequency is such a family
  (`Bundle.Trivialization.continuous_chartHomogeneousSymbol_of_contDiffOn`),
  so the index is invariant along jointly smooth homotopies of elliptic symbols
  (`TauCeti.index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy`).
* **The index is additive under direct sums.** The index of an elliptic operator is its index
  `dim ker P - dim (Γ(F) ⧸ P Γ(E))` on smooth sections
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_index`), and on smooth
  sections the direct sum `[[P, 0], [0, P₂]] : Γ(E ×ᵇ E₂) → Γ(F ×ᵇ F₂)` of elliptic operators of
  the same order is the product map `P × P₂`
  (`ContMDiffSection.blockLinearMap_zero₁₂_zero₂₁_eq_prodMap`), whose kernel and cokernel are the
  products of those of `P` and `P₂` (`ContMDiffSection.index_blockLinearMap_zero₁₂_zero₂₁`). So the
  index of the direct sum is the sum of the indices
  (`index_sectionChartSobolevExtension_blockLinearMap_zero₁₂_zero₂₁` in
  `TauCeti.IsSectionClassicalElliptic`), for any chart and frame data of the six bundles. Adding a
  summand `P₂` that is bijective on smooth sections keeps the index
  (`index_sectionChartSobolevExtension_blockLinearMap_zero₁₂_zero₂₁_of_bijective` in
  `TauCeti.IsSectionClassicalElliptic`).

## Main results

* `TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension_add_of_mem`,
  `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_add_of_mem`:
  perturbations of lower order keep the Fredholm property and the index.
* `TauCeti.IsSectionClassicalElliptic.index_add_of_mem_sub_one`: on smooth sections, perturbations
  of order one lower keep the index.
* `index_sectionChartSobolevExtension_eq_of_sectionClassicalPrincipalSymbol_eq` in
  `TauCeti.IsSectionClassicalElliptic`: elliptic operators with the same principal symbol have the
  same index.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp`: the index of a
  composition is the sum of the indices.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp_of_bijective`:
  composing with an operator with bijective extension keeps the index.
* `index_sectionChartSobolevExtension_eq_zero_of_sectionClassicalPrincipalSymbol_eq_smul_id`:
  an operator whose principal symbol is a scalar in the slit plane times the identity has index
  `0`.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp_of_eq_smul_id`:
  composing with such an operator keeps the index.
* `TauCeti.IsSectionClassicalElliptic.exists_index_sectionChartSobolevExtension_eq`: the index of
  an elliptic operator is the index of an elliptic operator of any prescribed real order.
* `TauCeti.index_sectionChartSobolevExtension_eq_neg_of_comp_sub_id_mem_of_neg`: a two-sided
  parametrix has the opposite index.
* `TauCeti.isLocallyConstant_index_sectionChartSobolevExtension_sum_smul`,
  `TauCeti.index_sectionChartSobolevExtension_eq_of_segment`: the index is locally constant along
  continuous finite-dimensional families of elliptic operators, in particular along a
  straight-line homotopy of elliptic principal symbols.
* `isLocallyConstant_index_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq` in
  `TauCeti`, `TauCeti.index_sectionChartSobolevExtension_eq_of_homotopy`: the index is locally
  constant along continuous families of elliptic principal symbols, so it is invariant under their
  homotopies.
* `TauCeti.index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy`: the index is invariant
  under jointly smooth homotopies of elliptic principal symbols.
* `index_sectionChartSobolevExtension_blockLinearMap_zero₁₂_zero₂₁` in
  `TauCeti.IsSectionClassicalElliptic`: the index of a direct sum is the sum of the indices.
* `index_sectionChartSobolevExtension_blockLinearMap_zero₁₂_zero₂₁_of_bijective` in
  `TauCeti.IsSectionClassicalElliptic`: stabilization by an operator bijective on smooth sections
  keeps the index.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the index depends only on the symbol, (6.2) its homotopy invariance,
  and (6.3) its invariance under change of order).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §19.2.
-/

public section

noncomputable section

open Bundle TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions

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
  {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m m' : ℝ}
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

/-! ### Perturbations of lower order -/

section Perturbation

variable (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : IsSectionClassicalElliptic m P)
  (hR : R ∈ sectionClassicalPseudodifferentialOperators m') (hm : m' < m)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)

include hP hPe hR hm hψ hρψ hφ hχφ

/-- **Perturbations of lower order keep the Fredholm property.** On a compact manifold, if
`P : Γ(E) → Γ(F)` is an elliptic classical pseudodifferential operator of order `m` and
`R : Γ(E) → Γ(F)` a classical pseudodifferential operator of order `m' < m`, then `P + R` extends
to a Fredholm operator `H^s(M; E) → H^{s - m}(M; F)`. -/
theorem IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension_add_of_mem :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P + R) s
      (s - m)).IsFredholm := by
  rw [sectionChartSobolevExtension_add_of_mem hP hR hψ hρψ le_rfl (by linarith)]
  exact (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s).add_of_isCompactOperator
    (isCompactOperator_sectionChartSobolevExtension_of_mem hR hψ hρψ (by linarith))

/-- **Perturbations of lower order keep the index.** On a compact manifold, if `P : Γ(E) → Γ(F)` is
an elliptic classical pseudodifferential operator of order `m` and `R : Γ(E) → Γ(F)` a classical
pseudodifferential operator of order `m' < m`, then the extensions of `P + R` and of `P` to
`H^s(M; E) → H^{s - m}(M; F)` have the same index. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_add_of_mem :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P + R) s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  rw [sectionChartSobolevExtension_add_of_mem hP hR hψ hρψ le_rfl (by linarith)]
  exact ContinuousLinearMap.index_add_of_isCompactOperator
    (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s)
    (isCompactOperator_sectionChartSobolevExtension_of_mem hR hψ hρψ (by linarith))

end Perturbation

/-- **On smooth sections, perturbations of order one lower keep the index.** On a compact manifold,
if `P : Γ(E) → Γ(F)` is an elliptic classical pseudodifferential operator of order `m` and
`R : Γ(E) → Γ(F)` a classical pseudodifferential operator of order `m - 1`, then `P + R` and `P`
have the same index `dim ker - dim (Γ(F) ⧸ range)` on smooth sections. -/
theorem IsSectionClassicalElliptic.index_add_of_mem_sub_one
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators (m - 1)) :
    (P + R).index = P.index := by
  -- Chart and frame data of `E` and `F` whose chart cutoffs add up to `1`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have hPR : P + R ∈ sectionClassicalPseudodifferentialOperators m :=
    add_mem hP (sectionClassicalPseudodifferentialOperators_le 1 (by simp) hR)
  rw [← ((isSectionClassicalElliptic_add_iff hR).2 hPe).index_sectionChartSobolevExtension_eq_index
      (t := fun i ↦ trivializationAt V E (c i)) (hρ := hρ) (b := Module.finBasis ℂ V)
      (t' := fun j ↦ trivializationAt W F (c' j)) (hχ := hχ) (b' := Module.finBasis ℂ W) hPR hψ
      hρψ hφ hχφ 0,
    ← hPe.index_sectionChartSobolevExtension_eq_index (t := fun i ↦ trivializationAt V E (c i))
      (hρ := hρ) (b := Module.finBasis ℂ V) (t' := fun j ↦ trivializationAt W F (c' j)) (hχ := hχ)
      (b' := Module.finBasis ℂ W) hP hψ hρψ hφ hχφ 0]
  exact hPe.index_sectionChartSobolevExtension_add_of_mem hP hR (by linarith) hψ hρψ hφ hχφ 0

namespace IsSectionClassicalElliptic

/-- **The index depends only on the principal symbol.** On a compact manifold, if
`P : Γ(E) → Γ(F)` is an elliptic classical pseudodifferential operator of order `m` and
`R : Γ(E) → Γ(F)` a classical pseudodifferential operator of order `m` with the same principal
symbol, then the extensions of `R` and `P` to `H^s(M; E) → H^{s - m}(M; F)` have the same index:
`R - P` has order `m - 1`. -/
theorem index_sectionChartSobolevExtension_eq_of_sectionClassicalPrincipalSymbol_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (h : ∀ x ξ,
      sectionClassicalPrincipalSymbol m R x ξ = sectionClassicalPrincipalSymbol m P x ξ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  simpa using hPe.index_sectionChartSobolevExtension_add_of_mem hP
    (sub_mem_sectionClassicalPseudodifferentialOperators_of_sectionClassicalPrincipalSymbol_eq hR hP
      h) (sub_one_lt m) hψ hρψ hφ hχφ s

end IsSectionClassicalElliptic

/-! ### Compositions -/

section Composition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle X G]
  [VectorBundle ℝ X G] [VectorBundle ℂ X G] [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)]
  {ν'' μ'' : Type*} [Fintype ν''] [Fintype μ'']
  {e'' : ν'' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'' : ∀ l, e'' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ϑ : ∀ l, 𝓓(⟨(e'' l).target, (e'' l).open_target⟩, ℝ)} {t'' : ν'' → Trivialization X (π X G)}
  [∀ l, MemTrivializationAtlas (t'' l)] {σ : ν'' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hσ : ∀ l, tsupport (σ l) ⊆ (t'' l).baseSet} {b'' : Module.Basis μ'' ℂ X}
  {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}

/-- **The index is additive under composition.** On a compact manifold, let `P : Γ(E) → Γ(F)` and
`S : Γ(F) → Γ(G)` be elliptic classical pseudodifferential operators of orders `m` and `m'`. The
extension of `S ∘ P` to `H^s(M; E) → H^{s - m - m'}(M; G)` has index the sum of the indices of the
extensions of `S` to `H^{s - m}(M; F) → H^{s - m - m'}(M; G)` and of `P` to
`H^s(M; E) → H^{s - m}(M; F)`. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp
    (hS : S ∈ sectionClassicalPseudodifferentialOperators m')
    (hSe : IsSectionClassicalElliptic m' S)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hϑ : ∀ x, ∑ l, (e'' l).cutoffPullback (he'' l) (ϑ l) 1 x = 1)
    (hσϑ : ∀ l, ∀ y ∈ tsupport (ϑ l), σ l ((e'' l).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he'' ϑ t'' σ hσ b'' (S ∘ₗ P) s
        (s - m - m')).index =
      (sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' S (s - m)
          (s - m - m')).index +
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  rw [← sectionChartSobolevExtension_comp_of_mem (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hP hS hψ hρψ hφ hχφ le_rfl
    le_rfl]
  exact ContinuousLinearMap.index_comp
    (hSe.isFredholm_sectionChartSobolevExtension hS hφ hχφ hϑ hσϑ (s - m))
    (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s)

/-- **Composing with an invertible operator keeps the index.** On a compact manifold, let
`S : Γ(F) → Γ(G)` be an elliptic classical pseudodifferential operator of order `m'` and
`P : Γ(E) → Γ(F)` a classical pseudodifferential operator of order `m` whose extension to
`H^s(M; E) → H^{s - m}(M; F)` is bijective. Then the extension of `S ∘ P` to
`H^s(M; E) → H^{s - m - m'}(M; G)` has the same index as that of `S` to
`H^{s - m}(M; F) → H^{s - m - m'}(M; G)`. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp_of_bijective
    (hS : S ∈ sectionClassicalPseudodifferentialOperators m')
    (hSe : IsSectionClassicalElliptic m' S)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hϑ : ∀ x, ∑ l, (e'' l).cutoffPullback (he'' l) (ϑ l) 1 x = 1)
    (hσϑ : ∀ l, ∀ y ∈ tsupport (ϑ l), σ l ((e'' l).symm y) = 1) (s : ℝ)
    (hPb : Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m))) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he'' ϑ t'' σ hσ b'' (S ∘ₗ P) s
        (s - m - m')).index =
      (sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' S (s - m)
          (s - m - m')).index := by
  rw [← sectionChartSobolevExtension_comp_of_mem (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hP hS hψ hρψ hφ hχφ le_rfl
    le_rfl,
    ContinuousLinearMap.index_comp
      (hSe.isFredholm_sectionChartSobolevExtension hS hφ hχφ hϑ hσϑ (s - m)) (.of_bijective hPb),
    ContinuousLinearMap.index_eq_zero_of_bijective _ hPb, add_zero]

end Composition

/-! ### Parametrices -/

omit [CompactSpace M] in
/-- **A two-sided parametrix has the opposite index.** Let `P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)`
be classical pseudodifferential operators of orders `m` and `-m` such that `Q ∘ P - 1` and
`P ∘ Q - 1` have negative order `r`. Then the extension of `Q` to `H^{s - m}(M; F) → H^s(M; E)`
has the opposite index of the extension of `P` to `H^s(M; E) → H^{s - m}(M; F)`. -/
theorem index_sectionChartSobolevExtension_eq_neg_of_comp_sub_id_mem_of_neg {r : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-m))
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators r)
    (hPQ : P ∘ₗ Q - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators r) (hr : r < 0)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q (s - m) s).index =
      -(sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index :=
  ContinuousLinearMap.index_eq_neg_of_isCompactOperator_comp_sub_one
    (isCompactOperator_sectionChartSobolevExtension_comp_sub_one_of_mem hP hQ hQP hr hψ hρψ hφ hχφ
      le_rfl (by linarith))
    (isCompactOperator_sectionChartSobolevExtension_comp_sub_one_of_mem hQ hP hPQ hr hφ hχφ hψ hρψ
      (by linarith) le_rfl)

/-! ### Families of elliptic operators -/

/-- **The index is locally constant in elliptic families.** On a compact manifold, let
`A₁, …, A_N : Γ(E) → Γ(F)` be classical pseudodifferential operators of order `m` and
`f₁, …, f_N` continuous complex functions on a topological space `Y` such that `∑ₖ fₖ(y) Aₖ` is
elliptic for every `y`. Then the index of the extension of `∑ₖ fₖ(y) Aₖ` to
`H^s(M; E) → H^{s - m}(M; F)` is a locally constant function of `y`. -/
theorem isLocallyConstant_index_sectionChartSobolevExtension_sum_smul {Y N : Type*}
    [TopologicalSpace Y] [Fintype N]
    {A : N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m) {f : N → Y → ℂ}
    (hf : ∀ k, Continuous (f k)) (hAe : ∀ y, IsSectionClassicalElliptic m (∑ k, f k y • A k))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    IsLocallyConstant fun y ↦
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (∑ k, f k y • A k) s
        (s - m)).index :=
  Continuous.isLocallyConstant_index
    (continuous_sectionChartSobolevExtension_sum_smul hA hf hψ hρψ le_rfl) fun y ↦
      (hAe y).isFredholm_sectionChartSobolevExtension
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hA k)) hψ hρψ hφ hχφ s

/-- **Homotopy invariance of the index along a segment.** On a compact manifold, let
`P, R : Γ(E) → Γ(F)` be classical pseudodifferential operators of order `m` whose principal symbols
are joined by a straight-line homotopy of elliptic symbols: `(1 - τ) σ_m(P)(x, ξ) + τ σ_m(R)(x, ξ)`
is bijective for every `τ ∈ [0, 1]` and every nonzero covector `ξ`. Then the extensions of `P` and
`R` to `H^s(M; E) → H^{s - m}(M; F)` have the same index. -/
theorem index_sectionChartSobolevExtension_eq_of_segment
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (h : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
      Function.Bijective ((1 - τ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ +
        (τ : ℂ) • sectionClassicalPrincipalSymbol m R x ξ))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s (s - m)).index := by
  -- The family `τ ↦ (1 - τ) P + τ R` over the unit interval, written as a sum over `Fin 2`.
  let A : Fin 2 →
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ := ![P, R]
  let f : Fin 2 → unitInterval → ℂ := ![fun τ ↦ 1 - ((τ : ℝ) : ℂ), fun τ ↦ ((τ : ℝ) : ℂ)]
  have hA : ∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m :=
    Fin.forall_fin_two.2 ⟨hP, hR⟩
  have hsum : ∀ τ, ∑ k, f k τ • A k = (1 - ((τ : ℝ) : ℂ)) • P + ((τ : ℝ) : ℂ) • R := fun τ ↦ by
    simp [Fin.sum_univ_two, f, A]
  have hAe : ∀ τ, IsSectionClassicalElliptic m (∑ k, f k τ • A k) := fun τ ↦ by
    rw [hsum]
    exact (isSectionClassicalElliptic_smul_add_smul_iff hP hR _ _).2 (h τ τ.property)
  have hf : ∀ k, Continuous (f k) := Fin.forall_fin_two.2
    ⟨by simp only [f, Matrix.cons_val_zero]; fun_prop,
      by simp only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop⟩
  have hconst := (isLocallyConstant_index_sectionChartSobolevExtension_sum_smul (t := t) (hρ := hρ)
    (b := b) (t' := t') (hχ := hχ) (b' := b') hA hf hAe hψ hρψ hφ hχφ
      s).apply_eq_of_preconnectedSpace 0 1
  simpa [hsum] using hconst

/-! ### Scalar principal symbols and changes of order -/

section ScalarSymbol

variable {a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
  {Λ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- The index of the extension `H^s(M; E) → H^{s - m}(M; E)` of an operator `Λ : Γ(E) → Γ(E)` of
order `m` whose principal symbol is `a(x, ξ) • 1`, for a smooth homogeneous function `a` with values
in the slit plane at nonzero covectors, is divisible by every power of `2`. The square root of `a`,
taken in the slit plane, times the identity, is the principal symbol of an operator `R` of order
`m / 2` of the same kind. Then `R ∘ R` has the principal symbol of `Λ`, so the index of `Λ` is
twice that of `R`. -/
private theorem two_pow_dvd_index_sectionChartSobolevExtension_of_eq_smul_id
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (k : ℕ)
    (hΛ : Λ ∈ sectionClassicalPseudodifferentialOperators m)
    (ha : a ∈ homogeneousCotangentSymbols n M m)
    (hslit : ∀ x ξ, ξ ≠ 0 → a x ξ ∈ Complex.slitPlane)
    (hΛσ : ∀ x ξ, sectionClassicalPrincipalSymbol m Λ x ξ = a x ξ • LinearMap.id) (s : ℝ) :
    (2 : ℤ) ^ k ∣
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b Λ s (s - m)).index := by
  induction k generalizing m a Λ with
  | zero => simp
  | succ k ih =>
    -- The square root `a'` of `a`, times the identity, is the principal symbol of some `R`.
    set a' := fun x ξ ↦ a x ξ ^ (((2⁻¹ : ℝ)) : ℂ)
    have ha' : a' ∈ homogeneousCotangentSymbols n M (m * 2⁻¹) :=
      cpow_mem_homogeneousCotangentSymbols ha hslit (by norm_num)
    have hslit' (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
        a' x ξ ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 <| Or.inl <| by
        simpa [a'] using (Complex.cpow_one_half_re_pos_iff _).2 (hslit x ξ hξ)
    obtain ⟨R, hR, hRσ⟩ :=
      exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq
        (smul_id_mem_sectionHomogeneousCotangentSymbols (V := V) (E := E) ha') isCompact_univ
        fun x hx ↦ (hx (Set.mem_univ x)).elim
    have hRσ' (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
        sectionClassicalPrincipalSymbol (m * 2⁻¹) R x ξ = a' x ξ • LinearMap.id := by
      rw [hRσ]
    have hRe := isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id hRσ'
      fun x ξ hξ ↦ Complex.slitPlane_ne_zero (hslit' x ξ hξ)
    -- `R ∘ R` is an operator of order `m` with the principal symbol of `Λ`.
    have hm : m * 2⁻¹ + m * 2⁻¹ = m := by ring
    have hRR := comp_mem_sectionClassicalPseudodifferentialOperators hR hR
    rw [hm] at hRR
    have hRRσ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
        sectionClassicalPrincipalSymbol m (R ∘ₗ R) x ξ =
          sectionClassicalPrincipalSymbol m Λ x ξ := by
      have h := sectionClassicalPrincipalSymbol_comp hR hR x ξ
      rw [hm] at h
      rw [h, hRσ', hΛσ, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, smul_smul,
        ← sq]
      simp [a']
    -- So the index of `Λ` is that of `R ∘ R`, twice that of `R`.
    have hΛe := isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id hΛσ
      fun x ξ hξ ↦ Complex.slitPlane_ne_zero (hslit x ξ hξ)
    have hcomp := hRe.index_sectionChartSobolevExtension_comp (t := t) (hρ := hρ) (b := b)
      (t' := t) (hχ := hρ) (b' := b) (t'' := t) (hσ := hρ) (b'' := b) hR hR hRe hψ hρψ hψ hρψ hψ hρψ
      s
    rw [hRe.index_sectionChartSobolevExtension_eq hR hψ hρψ hψ hρψ s (s - m * 2⁻¹),
      show s - m * 2⁻¹ - m * 2⁻¹ = s - m by ring] at hcomp
    rw [← hΛe.index_sectionChartSobolevExtension_eq_of_sectionClassicalPrincipalSymbol_eq hΛ hRR
      hRRσ hψ hρψ hψ hρψ s, hcomp, ← two_mul, pow_succ']
    exact mul_dvd_mul_left 2 (ih hR ha' hslit' hRσ')

/-- **Operators with a scalar principal symbol in the slit plane have index zero.** On a compact
manifold, let `Λ : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `m` whose
principal symbol is `σ_m(Λ)(x, ξ) = a(x, ξ) • 1`, for a smooth positively homogeneous function `a`
of degree `m` on the cotangent bundle with values in the slit plane `ℂ \ (-∞, 0]` at nonzero
covectors, for instance a real positive one. Then `Λ` is elliptic
(`TauCeti.isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id`), and its
extension `H^s(M; E) → H^{s - m}(M; E)` has index `0`, for every real `s` and any two choices of
chart and frame data for `E`. -/
theorem index_sectionChartSobolevExtension_eq_zero_of_sectionClassicalPrincipalSymbol_eq_smul_id
    {ν₂ μ₂ : Type*} [Fintype ν₂] [Fintype μ₂]
    {e₂ : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ j, e₂ j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₂ : ∀ j, 𝓓(⟨(e₂ j).target, (e₂ j).open_target⟩, ℝ)} {t₂ : ν₂ → Trivialization V (π V E)}
    [∀ j, MemTrivializationAtlas (t₂ j)] {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂ j).baseSet} {b₂ : Module.Basis μ₂ ℂ V}
    (hΛ : Λ ∈ sectionClassicalPseudodifferentialOperators m)
    (ha : a ∈ homogeneousCotangentSymbols n M m)
    (hslit : ∀ x ξ, ξ ≠ 0 → a x ξ ∈ Complex.slitPlane)
    (hΛσ : ∀ x ξ, sectionClassicalPrincipalSymbol m Λ x ξ = a x ξ • LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂ j).cutoffPullback (he₂ j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂ j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he₂ φ₂ t₂ χ₂ hχ₂ b₂ Λ s (s - m)).index = 0 := by
  -- Reduce to the same data on both sides; there the index is divisible by `2 ^ k` for `k` its
  -- absolute value, which exceeds it.
  rw [index_sectionChartSobolevExtension_congr_eq_of_mem (t := t) (hρ := hρ) (b := b) (t' := t)
    (hχ := hρ) (b' := b) (t₂ := t) (hρ₂ := hρ) (b₂ := b) (t₂' := t₂) (hχ₂ := hχ₂) (b₂' := b₂) hΛ
    hψ hρψ hψ hρψ hψ hρψ hφ₂ hχφ₂ le_rfl]
  set i := (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b Λ s (s - m)).index
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (two_pow_dvd_index_sectionChartSobolevExtension_of_eq_smul_id hψ hρψ i.natAbs hΛ ha hslit hΛσ s)
    (by simpa [Int.natAbs_pow] using Nat.lt_two_pow_self)

/-- **Changing the order keeps the index.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m` and `Λ : Γ(E) → Γ(E)` a classical
pseudodifferential operator of order `m'` whose principal symbol is `a(x, ξ) • 1` for a smooth
positively homogeneous function `a` of degree `m'` with values in the slit plane at nonzero
covectors. Then the extension of `P ∘ Λ` to `H^s(M; E) → H^{s - m' - m}(M; F)` has the same index
as that of `P` to `H^{s - m'}(M; E) → H^{s - m' - m}(M; F)`, since the extension of `Λ` has index
`0`. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp_of_eq_smul_id
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hΛ : Λ ∈ sectionClassicalPseudodifferentialOperators m')
    (ha : a ∈ homogeneousCotangentSymbols n M m')
    (hslit : ∀ x ξ, ξ ≠ 0 → a x ξ ∈ Complex.slitPlane)
    (hΛσ : ∀ x ξ, sectionClassicalPrincipalSymbol m' Λ x ξ = a x ξ • LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P ∘ₗ Λ) s (s - m' - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P (s - m')
        (s - m' - m)).index := by
  have hΛe := isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id hΛσ
    fun x ξ hξ ↦ Complex.slitPlane_ne_zero (hslit x ξ hξ)
  rw [hPe.index_sectionChartSobolevExtension_comp (t := t) (hρ := hρ) (b := b) (t' := t) (hχ := hρ)
    (b' := b) (t'' := t') (hσ := hχ) (b'' := b') hP hΛ hΛe hψ hρψ hψ hρψ hφ hχφ s,
    index_sectionChartSobolevExtension_eq_zero_of_sectionClassicalPrincipalSymbol_eq_smul_id hΛ ha
      hslit hΛσ hψ hρψ hψ hρψ s, add_zero]

/-- **Every order carries the same indices** (Atiyah and Singer, (6.3)). On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`. For every real
`k` there is an elliptic classical pseudodifferential operator `P' : Γ(E) → Γ(F)` of order `k`
whose extensions `H^u(M; E) → H^{u - k}(M; F)` have the index of the extensions
`H^s(M; E) → H^{s - m}(M; F)` of `P`, for all real `s` and `u`. One can take `P' = P ∘ Λ` for an
operator `Λ : Γ(E) → Γ(E)` of order `k - m` whose principal symbol is a positive function times the
identity. -/
theorem IsSectionClassicalElliptic.exists_index_sectionChartSobolevExtension_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (k : ℝ) :
    ∃ P' ∈ sectionClassicalPseudodifferentialOperators k, IsSectionClassicalElliptic k P' ∧
      ∀ s u, (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P' u (u - k)).index =
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  -- A positive scalar symbol `a` of order `k - m`, and `Λ` with principal symbol `a • 1`.
  obtain ⟨A, -, hAσ⟩ :=
    exists_mem_classicalPseudodifferentialOperators_classicalPrincipalSymbol_pos (n := n) (M := M)
      (k - m)
  have hslit (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
      classicalPrincipalSymbol (k - m) A x ξ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (Complex.pos_iff.1 (hAσ x ξ hξ)).1)
  obtain ⟨Λ, hΛ, hΛσ⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq
      (smul_id_mem_sectionHomogeneousCotangentSymbols (V := V) (E := E)
        (classicalPrincipalSymbol_mem_homogeneousCotangentSymbols (P := A)))
      isCompact_univ fun x hx ↦ (hx (Set.mem_univ x)).elim
  have hΛσ' (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      sectionClassicalPrincipalSymbol (k - m) Λ x ξ =
        classicalPrincipalSymbol (k - m) A x ξ • LinearMap.id := by
    rw [hΛσ]
  have hΛe := isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id hΛσ'
    fun x ξ hξ ↦ Complex.slitPlane_ne_zero (hslit x ξ hξ)
  have hk : m + (k - m) = k := by ring
  have hPΛ := comp_mem_sectionClassicalPseudodifferentialOperators hP hΛ
  have hPΛe := hPe.comp hP hΛ hΛe
  rw [hk] at hPΛ hPΛe
  refine ⟨P ∘ₗ Λ, hPΛ, hPΛe, fun s u ↦ ?_⟩
  -- The extension of `P ∘ Λ` to `H^u(M; E)` has the index of that of `P` to `H^{u - (k - m)}`.
  have h := hPe.index_sectionChartSobolevExtension_comp_of_eq_smul_id (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') hP hΛ
    (classicalPrincipalSymbol_mem_homogeneousCotangentSymbols (P := A)) hslit hΛσ' hψ hρψ hφ hχφ u
  rw [show u - (k - m) - m = u - k by ring] at h
  rw [h, ← hPe.index_sectionChartSobolevExtension_eq hP hψ hρψ hφ hχφ s (u - (k - m)),
    show u - (k - m) - m = u - k by ring]

end ScalarSymbol

/-! ### Homotopies of principal symbols -/

section Homotopy

variable {X : Type*} [TopologicalSpace X] {a : X → sectionHomogeneousCotangentSymbols n V E W F m}

omit [CompactSpace M] in
/-- **The index is locally constant along continuous families of elliptic symbols.** On a compact
manifold, let `y ↦ a y` be a family of smooth positively homogeneous `Hom(E, F)`-valued symbols of
degree `m` on the cotangent bundle, bijective at every nonzero covector, whose readings
`χ(x) ψ(x) ℓ(t'ₓ (a_y(x, ξ) (t⁻¹ₓ v)))` in all trivializations, read in every chart of the maximal
atlas and localized by every cutoff, depend continuously on `y` as homogeneous symbols. If the
`P y : Γ(E) → Γ(F)` are classical pseudodifferential operators of order `m` with principal symbols
`a y`, then the index of the extension of `P y` to `H^s(M; E) → H^{s - m}(M; F)` is a locally
constant function of `y`. No continuity of `y ↦ P y` is assumed. -/
theorem isLocallyConstant_index_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq
    (ha : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (θ₀ : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)),
      Continuous fun y ↦ e₀.chartHomogeneousSymbol he₀ θ₀
        (mem_sectionHomogeneousCotangentSymbols_iff.1 (a y).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀
          ℓ))
    (hae : ∀ y x ξ, ξ ≠ 0 → Function.Bijective
      ((a y : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x ξ))
    {P : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
    (hPa : ∀ y, sectionClassicalPrincipalSymbol m (P y) = a y)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    IsLocallyConstant fun y ↦
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P y) s (s - m)).index := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  -- Compare `P y` with `Q (a y)` for a continuous linear quantization `Q` of principal symbols.
  obtain ⟨Q, hQ, hQa, hQc⟩ := exists_linearMap_sectionClassicalPrincipalSymbol_eq_and_continuous
    (n := n) (V := V) (E := E) (W := W) (F := F) (m := m)
  have hQe (y : X) : IsSectionClassicalElliptic m (Q (a y)) :=
    isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ by
      rw [hQa]
      exact hae y x ξ hξ
  have hindex : (fun y ↦
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P y) s (s - m)).index) =
        fun y ↦ (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (Q (a y)) s
          (s - m)).index :=
    funext fun y ↦
      (hQe y).index_sectionChartSobolevExtension_eq_of_sectionClassicalPrincipalSymbol_eq (hQ _)
        (hP y) (fun x ξ ↦ by rw [hPa, hQa]) hψ hρψ hφ hχφ s
  rw [hindex]
  exact Continuous.isLocallyConstant_index (hQc hψ hρψ le_rfl ha) fun y ↦
    (hQe y).isFredholm_sectionChartSobolevExtension (hQ _) hψ hρψ hφ hχφ s

omit [CompactSpace M] in
/-- **Homotopy invariance of the index** (Atiyah–Singer, (6.2)). On a compact manifold, let
`y ↦ a y` be a family over a preconnected space, for instance the unit interval, of smooth
positively homogeneous `Hom(E, F)`-valued symbols of degree `m` on the cotangent bundle, bijective
at every nonzero covector, whose readings in all trivializations, read in every chart of the
maximal atlas and localized by every cutoff, depend continuously on `y` as homogeneous symbols. If
classical pseudodifferential operators `P, R : Γ(E) → Γ(F)` of order `m` have principal symbols
`a y₀` and `a y₁`, then their extensions to `H^s(M; E) → H^{s - m}(M; F)` have the same index. -/
theorem index_sectionChartSobolevExtension_eq_of_homotopy [PreconnectedSpace X]
    (ha : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (θ₀ : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)),
      Continuous fun y ↦ e₀.chartHomogeneousSymbol he₀ θ₀
        (mem_sectionHomogeneousCotangentSymbols_iff.1 (a y).property t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀
          ℓ))
    (hae : ∀ y x ξ, ξ ≠ 0 → Function.Bijective
      ((a y : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x ξ))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m) {y₀ y₁ : X}
    (hPa : sectionClassicalPrincipalSymbol m P = a y₀)
    (hRa : sectionClassicalPrincipalSymbol m R = a y₁)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s (s - m)).index := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  -- Lift `a` to a continuous family `A` of operators with `A y₀ = P`, and compare `A y₁` with `R`.
  obtain ⟨A, hA, hAa, hA₀, hAc⟩ :=
    exists_sectionClassicalPrincipalSymbol_eq_and_continuous_sectionChartSobolevExtension ha y₀ hP
      hPa
  have hAe (y : X) : IsSectionClassicalElliptic m (A y) :=
    isSectionClassicalElliptic_iff.2 fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ by
      rw [hAa]
      exact hae y x ξ hξ
  rw [← hA₀, (hAc hψ hρψ le_rfl).index_eq_of_preconnectedSpace
    (fun y ↦ (hAe y).isFredholm_sectionChartSobolevExtension (hA y) hψ hρψ hφ hχφ s) y₀ y₁]
  exact ((hAe y₁).index_sectionChartSobolevExtension_eq_of_sectionClassicalPrincipalSymbol_eq
    (hA y₁) hR (fun x ξ ↦ by rw [hAa, hRa]) hψ hρψ hφ hχφ s).symm

omit [CompactSpace M] in
/-- **Homotopy invariance of the index along jointly smooth families of symbols.** On a compact
manifold, let `p ↦ c p` be a family of smooth positively homogeneous `Hom(E, F)`-valued symbols of
degree `m` on the cotangent bundle, indexed by a real normed space, whose readings
`χ(x) ψ(x) ℓ(t'ₓ (c_p(x, ξ) (t⁻¹ₓ v)))` in all trivializations, read in every chart `e₀` of the
maximal atlas, are jointly smooth in the parameter `p`, the position and the nonzero frequency.
If the `c p` are bijective at every nonzero covector for `p` in a preconnected set `S`, for instance
a segment, and classical pseudodifferential operators `P, R : Γ(E) → Γ(F)` of order `m` have
principal symbols `c p₀` and `c p₁` for `p₀, p₁ ∈ S`, then their extensions to
`H^s(M; E) → H^{s - m}(M; F)` have the same index. -/
theorem index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : Y → sectionHomogeneousCotangentSymbols n V E W F m}
    (hc : ∀ (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
      (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
      (t₀' : Trivialization W (π W F)) [MemTrivializationAtlas t₀']
      (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (_ : tsupport χ₀ ⊆ t₀'.baseSet)
      (ℓ : W →L[ℂ] ℂ) (e₀ : OpenPartialHomeomorph M (CoordinateSpace n))
      (_ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M),
      ContDiffOn ℝ ∞ (fun q : Y × CoordinateSpace n × CoordinateSpace n ↦
        chartCotangentSymbol (fun x ξ ↦ ((χ₀ x * ψ₀ x : ℝ) : ℂ) * ℓ (t₀'.continuousLinearMapAt ℂ x
          ((c q.1 : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x)
            x ξ (t₀.symm x v)))) e₀ q.2)
        (Set.univ ×ˢ (e₀.target ×ˢ {η | η ≠ 0})))
    {S : Set Y} (hS : IsPreconnected S)
    (hce : ∀ p ∈ S, ∀ x ξ, ξ ≠ 0 → Function.Bijective
      ((c p : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x) x ξ))
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m) {p₀ p₁ : Y} (hp₀ : p₀ ∈ S)
    (hp₁ : p₁ ∈ S) (hPc : sectionClassicalPrincipalSymbol m P = c p₀)
    (hRc : sectionClassicalPrincipalSymbol m R = c p₁)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s (s - m)).index := by
  -- Restricted to `S`, the family is continuous in every localized chart reading.
  have := isPreconnected_iff_preconnectedSpace.1 hS
  exact index_sectionChartSobolevExtension_eq_of_homotopy (a := fun p : S ↦ c p)
    (fun t₀ _ ψ₀ hψ₀ v t₀' _ χ₀ hχ₀ ℓ e₀ he₀ θ₀ ↦
      (t₀.continuous_chartHomogeneousSymbol_of_contDiffOn ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀
        (hc t₀ ψ₀ hψ₀ v t₀' χ₀ hχ₀ ℓ e₀ he₀) θ₀).comp
        continuous_subtypeVal) (fun p ↦ hce p p.property) hP hR
    (y₀ := ⟨p₀, hp₀⟩) (y₁ := ⟨p₁, hp₁⟩) hPc hRc hψ hρψ hφ hχφ s

end Homotopy

/-! ### Direct sums -/

section DirectSum

variable {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module ℝ (E₂ x)] [∀ x, Module ℂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : M → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, AddCommGroup (F₂ x)]
  [∀ x, Module ℝ (F₂ x)] [∀ x, Module ℂ (F₂ x)] [∀ x, TopologicalSpace (F₂ x)]
  [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n)]
  {P₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
  {κ₂ ι₂ ν₂ μ₂ : Type*} [Fintype κ₂] [Fintype ι₂] [Fintype ν₂] [Fintype μ₂]
  {e₂ : κ₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : κ₂ → Trivialization V₂ (π V₂ E₂)}
  [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : κ₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet} {b₂ : Module.Basis ι₂ ℂ V₂}
  {e₂' : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
  {t₂' : ν₂ → Trivialization W₂ (π W₂ F₂)} [∀ j, MemTrivializationAtlas (t₂' j)]
  {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet} {b₂' : Module.Basis μ₂ ℂ W₂}
  {κ₃ ι₃ ν₃ μ₃ : Type*} [Fintype κ₃] [Fintype ι₃] [Fintype ν₃] [Fintype μ₃]
  {e₃ : κ₃ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₃ : ∀ i, e₃ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ₃ : ∀ i, 𝓓(⟨(e₃ i).target, (e₃ i).open_target⟩, ℝ)}
  {t₃ : κ₃ → Trivialization (V × V₂) (π (V × V₂) (E ×ᵇ E₂))}
  [∀ i, MemTrivializationAtlas (t₃ i)] {ρ₃ : κ₃ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₃ : ∀ i, tsupport (ρ₃ i) ⊆ (t₃ i).baseSet} {b₃ : Module.Basis ι₃ ℂ (V × V₂)}
  {e₃' : ν₃ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₃' : ∀ j, e₃' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₃ : ∀ j, 𝓓(⟨(e₃' j).target, (e₃' j).open_target⟩, ℝ)}
  {t₃' : ν₃ → Trivialization (W × W₂) (π (W × W₂) (F ×ᵇ F₂))}
  [∀ j, MemTrivializationAtlas (t₃' j)] {χ₃ : ν₃ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ₃ : ∀ j, tsupport (χ₃ j) ⊆ (t₃' j).baseSet} {b₃' : Module.Basis μ₃ ℂ (W × W₂)}

namespace IsSectionClassicalElliptic

/-- **The index is additive under direct sums.** On a compact manifold, let `P : Γ(E) → Γ(F)` and
`P₂ : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators of order `m`. The extension
of their direct sum `[[P, 0], [0, P₂]] : Γ(E ×ᵇ E₂) → Γ(F ×ᵇ F₂)` to
`H^s(M; E ×ᵇ E₂) → H^{s - m}(M; F ×ᵇ F₂)` has index the sum of the indices of the extensions of
`P` to `H^{s₁}(M; E) → H^{s₁ - m}(M; F)` and of `P₂` to `H^{s₂}(M; E₂) → H^{s₂ - m}(M; F₂)`, for
all real `s`, `s₁`, `s₂` and all chart and frame data of the six bundles. -/
theorem index_sectionChartSobolevExtension_blockLinearMap_zero₁₂_zero₂₁
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP₂ : P₂ ∈ sectionClassicalPseudodifferentialOperators m)
    (hP₂e : IsSectionClassicalElliptic m P₂)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1)
    (hψ₃ : ∀ x, ∑ i, (e₃ i).cutoffPullback (he₃ i) (ψ₃ i) 1 x = 1)
    (hρψ₃ : ∀ i, ∀ y ∈ tsupport (ψ₃ i), ρ₃ i ((e₃ i).symm y) = 1)
    (hφ₃ : ∀ x, ∑ j, (e₃' j).cutoffPullback (he₃' j) (φ₃ j) 1 x = 1)
    (hχφ₃ : ∀ j, ∀ y ∈ tsupport (φ₃ j), χ₃ j ((e₃' j).symm y) = 1) (s s₁ s₂ : ℝ) :
    (sectionChartSobolevExtension he₃ ψ₃ t₃ ρ₃ hρ₃ b₃ he₃' φ₃ t₃' χ₃ hχ₃ b₃'
        (ContMDiffSection.blockLinearMap P 0 0 P₂) s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s₁ (s₁ - m)).index +
        (sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' P₂ s₂
          (s₂ - m)).index := by
  have hD := blockLinearMap_zero₁₂_zero₂₁_mem_sectionClassicalPseudodifferentialOperators_iff.2
    ⟨hP, hP₂⟩
  have hDe := (isSectionClassicalElliptic_blockLinearMap_zero₁₂_zero₂₁_iff hP hP₂).2 ⟨hPe, hP₂e⟩
  -- On smooth sections the direct sum is the product map, whose kernel and cokernel are finite.
  have := hPe.finiteDimensional_ker hP
  have := hP₂e.finiteDimensional_ker hP₂
  have := hPe.finiteDimensional_coker hP
  have := hP₂e.finiteDimensional_coker hP₂
  rw [hDe.index_sectionChartSobolevExtension_eq_index hD hψ₃ hρψ₃ hφ₃ hχφ₃ s,
    hPe.index_sectionChartSobolevExtension_eq_index hP hψ hρψ hφ hχφ s₁,
    hP₂e.index_sectionChartSobolevExtension_eq_index hP₂ hψ₂ hρψ₂ hφ₂ hχφ₂ s₂,
    ContMDiffSection.index_blockLinearMap_zero₁₂_zero₂₁]

/-- **Stabilization keeps the index.** On a compact manifold, let `P : Γ(E) → Γ(F)` and
`P₂ : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators of order `m`, with `P₂`
bijective on smooth sections. The extension of the direct sum
`[[P, 0], [0, P₂]] : Γ(E ×ᵇ E₂) → Γ(F ×ᵇ F₂)` to `H^s(M; E ×ᵇ E₂) → H^{s - m}(M; F ×ᵇ F₂)` has the
index of the extension of `P` to `H^{s₁}(M; E) → H^{s₁ - m}(M; F)`, for all real `s` and `s₁`. -/
theorem index_sectionChartSobolevExtension_blockLinearMap_zero₁₂_zero₂₁_of_bijective
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP₂ : P₂ ∈ sectionClassicalPseudodifferentialOperators m)
    (hP₂e : IsSectionClassicalElliptic m P₂) (hb : Function.Bijective P₂)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hψ₃ : ∀ x, ∑ i, (e₃ i).cutoffPullback (he₃ i) (ψ₃ i) 1 x = 1)
    (hρψ₃ : ∀ i, ∀ y ∈ tsupport (ψ₃ i), ρ₃ i ((e₃ i).symm y) = 1)
    (hφ₃ : ∀ x, ∑ j, (e₃' j).cutoffPullback (he₃' j) (φ₃ j) 1 x = 1)
    (hχφ₃ : ∀ j, ∀ y ∈ tsupport (φ₃ j), χ₃ j ((e₃' j).symm y) = 1) (s s₁ : ℝ) :
    (sectionChartSobolevExtension he₃ ψ₃ t₃ ρ₃ hρ₃ b₃ he₃' φ₃ t₃' χ₃ hχ₃ b₃'
        (ContMDiffSection.blockLinearMap P 0 0 P₂) s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s₁ (s₁ - m)).index := by
  have hD := blockLinearMap_zero₁₂_zero₂₁_mem_sectionClassicalPseudodifferentialOperators_iff.2
    ⟨hP, hP₂⟩
  have hDe := (isSectionClassicalElliptic_blockLinearMap_zero₁₂_zero₂₁_iff hP hP₂).2 ⟨hPe, hP₂e⟩
  -- On smooth sections the direct sum is the product of `P` and of the bijection `P₂`.
  have := hPe.finiteDimensional_ker hP
  have := hPe.finiteDimensional_coker hP
  have : FiniteDimensional ℂ (LinearMap.ker P₂) := by
    rw [LinearMap.ker_eq_bot.2 hb.1]
    infer_instance
  have : FiniteDimensional ℂ
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯ ⧸ LinearMap.range P₂) := by
    rw [LinearMap.range_eq_top.2 hb.2]
    infer_instance
  rw [hDe.index_sectionChartSobolevExtension_eq_index hD hψ₃ hρψ₃ hφ₃ hχφ₃ s,
    hPe.index_sectionChartSobolevExtension_eq_index hP hψ hρψ hφ hχφ s₁,
    ContMDiffSection.index_blockLinearMap_zero₁₂_zero₂₁, LinearMap.index_of_bijective hb, add_zero]

end IsSectionClassicalElliptic

end DirectSum

end TauCeti
