/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Holder
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Fredholm.Regularity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix

/-!
# Elliptic operators between bundles on the Hölder spaces

Let `M` be a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, let `E`, `F` be smooth complex vector
bundles over `M` with finite-dimensional model fibres and finite bundle atlases `A` and `B`, and let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of real order `m`
(`TauCeti.IsSectionClassicalElliptic`). For exponents `0 < α, α' < 1` and natural numbers `a`, `b`
with `b + α' + m = a + α`, it acts as a bounded operator `P : C^{a,α}(E) → C^{b,α'}(F)` between the
Hölder spaces of sections (`TauCeti.holderSectionPseudodifferentialCLM`). For an operator of integer
order `m = a - b`, such as a differential operator, one takes `α' = α`. This file proves the global
Schauder theory of this operator:

* the **Schauder estimate** `‖w‖_{C^{a,α}} ≤ C (‖P w‖_{C^{b,α'}} + ‖w‖_{C^{c,γ}})`, for the norm of
  any Hölder space `C^{c,γ}` with `0 < γ < 1`;
* **elliptic regularity**: `w` is smooth when `P w` is, `w` is little Hölder when `P w` is, and `w`
  lies in `C^{c,β}` when `P w` lies in `C^{d,β'}`, for natural numbers `c`, `d` and exponents
  `0 < β, β' < 1` with `c + β ≤ d + β' + m`;
* `P : C^{a,α}(E) → C^{b,α'}(F)` is a **Fredholm operator**. Its kernel consists of the smooth
  solutions of `P u = 0`, a smooth section is in its range exactly when it is `P u` for a smooth
  `u`, and its index is `2 * P.index`, twice the index of `P` acting on smooth sections, the
  factor being `dim_ℝ ℂ`;
* its restriction `h^{a,α}(E) → h^{b,α'}(F)` to the little Hölder spaces is a Fredholm operator
  with the same index.

The regularity statements for `C^{d,β'}` and for smooth sections, and the statements on the kernel
and on the range on smooth sections, only need `b + α' + m ≤ a + α`, the condition for `P` to act
from `C^{a,α}(E)` to `C^{b,α'}(F)`.

In particular the index does not depend on the Hölder orders and exponents. When `m = k - l` for
natural numbers `k`, `l`, it agrees with the index of `P : W^{k,p}(E) → W^{l,p}(F)` on the Sobolev
spaces, `1 < p < ∞` (`TauCeti.IsSectionClassicalElliptic.index_sectionWkpExtension`).

## The argument

Let `Q : Γ(F) → Γ(E)` be a parametrix: a classical pseudodifferential operator of order `-m` for
which `Q ∘ P - 1` and `P ∘ Q - 1` have order `-∞`
(`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators`).
On `C^{a,α}(E)` it satisfies `Q (P w) - w = (Q ∘ P - 1) w`
(`TauCeti.holderSectionPseudodifferentialCLM_comp_sub`). An operator of order `-∞` is bounded from
`C^{c,γ}(E)` to `C^{a,α}(E)`, which gives the estimate, it is compact on `C^{a,α}(E)`
(`TauCeti.isCompactOperator_holderSectionPseudodifferentialCLM`), so that Atkinson's criterion
applies, and its values are smooth sections
(`TauCeti.holderSectionPseudodifferentialCLM_mem_smoothSections`), which gives the regularity
statement for the little Hölder spaces. The regularity statements for `C^{d,β'}` and for smooth
sections follow from the Schauder theorem for distributional sections
(`exists_memHolderSection_ofSection_eq_of_extendBundleDistributionCLM_eq`), the latter since a
section is smooth when it is `C^{k,α}` for every `k`.

The proof of the estimate follows that of its analogue on the Besov spaces of distributional
sections, `exists_norm_le_mul_norm_besovSectionPseudodifferentialCLM_add`, in the same namespace.

The smooth sections are not dense in `C^{b,α'}(F)`, so the comparison of the index with that on
smooth sections cannot use density, as it does for `W^{k,p}`. Instead every `f` in `C^{b,α'}(F)` is
`P (Q f) - (P ∘ Q - 1) f`, the difference of an element of the range of `P` and a smooth section.

## Main results

All in the namespace `TauCeti.IsSectionClassicalElliptic`.

* `exists_norm_le_mul_norm_holderSectionPseudodifferentialCLM_add`: the Schauder estimate.
* `memHolderSection_toSection_of_holderSectionPseudodifferentialCLM`,
  `exists_toSection_eq_of_toSection_holderSectionPseudodifferentialCLM_eq`,
  `holderSectionPseudodifferentialCLM_mem_smoothSections_iff`,
  `holderSectionPseudodifferentialCLM_mem_littleHolder_iff`: elliptic regularity.
* `isFredholm_holderSectionPseudodifferentialCLM`, `index_holderSectionPseudodifferentialCLM`,
  `map_ker_holderSectionPseudodifferentialCLM`, `comap_range_holderSectionPseudodifferentialCLM`:
  the Fredholm property, the index, the kernel and the range on the Hölder spaces.
* `isFredholm_littleHolderSectionPseudodifferentialCLM`,
  `index_littleHolderSectionPseudodifferentialCLM`: the Fredholm property and the index on the
  little Hölder spaces.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (3.32)–(3.34), and Lecture II, (3.1)–(3.8) (the Hölder estimates and regularity from the
  parametrix).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the Fredholm property from a two-sided parametrix, and the
  independence of the index from the regularity).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold NNReal

namespace TauCeti.IsSectionClassicalElliptic

open HolderSection

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F) {a b : ℕ} {α α' : ℝ≥0}

/-! ### The Schauder estimate -/

/-- **The Schauder estimate on the Hölder spaces of sections.** Let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m` over a compact manifold, and let
`b + α' + m = a + α` for exponents `0 < α, α' < 1`. For every Hölder space `C^{c,γ}(E)`,
`0 < γ < 1`, typically of low order, there is `C` with
`‖w‖_{C^{a,α}} ≤ C (‖P w‖_{C^{b,α'}} + ‖w‖_{C^{c,γ}})` for all `w` in `C^{a,α}(E)` and
`C^{c,γ}(E)`. Here `v` is `w`, read as an element of `C^{c,γ}(E)`. -/
theorem exists_norm_le_mul_norm_holderSectionPseudodifferentialCLM_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (A' : FiniteBundleAtlas (CoordinateSpace n) M V E) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m = a + α) (c : ℕ) {γ : ℝ≥0}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C, ∀ (w : HolderSection A a α) (v : HolderSection A' c γ), toSection v = toSection w →
      ‖w‖ ≤ C * (‖holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le w‖ +
        ‖v‖) := by
  -- A parametrix `Q` of order `-m`, with `Q ∘ P - 1` of order `-(a + 1)`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hR := (hN (a + 1)).2
  have hr : (a : ℝ) + α + -((a + 1 : ℕ) : ℝ) ≤ c + γ := by
    push_cast
    linarith [NNReal.coe_lt_one.2 hα1, (Nat.cast_nonneg c : (0 : ℝ) ≤ c), γ.coe_nonneg]
  have hm' : (a : ℝ) + α + -m ≤ b + α' := by linarith
  set LP := holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le
  set LQ := holderSectionPseudodifferentialCLM hQ B A b a hα0' hα1' hα0 hα1 hm'
  set LR := holderSectionPseudodifferentialCLM hR A' A c a hγ0 hγ1 hα0 hα1 hr
  refine ⟨max ‖LQ‖ ‖LR‖, fun w v hv ↦ ?_⟩
  -- `(Q ∘ P - 1) w`, read from `v`.
  have hw : (LQ.comp LP - 1 : HolderSection A a α →L[ℝ] HolderSection A a α) w = LR v := by
    rw [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]
    exact holderSectionPseudodifferentialCLM_comp_sub hP hQ hR A A' B hα0 hα1 hα0' hα1' hγ0 hγ1
      hm.le hm' hr hv
  calc ‖w‖ ≤ ‖LQ‖ * ‖LP w‖ + ‖LR v‖ := hw ▸ LP.norm_le_opNorm_mul_norm_add_norm_comp_sub_one LQ w
    _ ≤ max ‖LQ‖ ‖LR‖ * ‖LP w‖ + max ‖LQ‖ ‖LR‖ * ‖v‖ := by
      gcongr
      exacts [le_max_left _ _, (LR.le_opNorm v).trans (by gcongr; exact le_max_right _ _)]
    _ = max ‖LQ‖ ‖LR‖ * (‖LP w‖ + ‖v‖) := (mul_add _ _ _).symm

/-! ### The parametrix identity modulo smooth sections and compact operators -/

/-- If `Q ∘ P - 1` has order `-∞`, then `Q (P w) - w` is a smooth section for every element `w`
of `C^{a,α}(E)`. -/
private theorem holderSectionPseudodifferentialCLM_comp_sub_mem_smoothSections
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α)
    (hm' : (a : ℝ) + α + m' ≤ b + α') (w : HolderSection A a α) :
    holderSectionPseudodifferentialCLM hQ B A b a hα0' hα1' hα0 hα1 hm'
        (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w) - w ∈
      smoothSections A a α := by
  have hR :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0 hQP
  rw [holderSectionPseudodifferentialCLM_comp_sub hP hQ hR A A B hα0 hα1 hα0' hα1' hα0 hα1 hm hm'
    (by simp) rfl]
  exact holderSectionPseudodifferentialCLM_mem_smoothSections hR hQP A A hα0 hα1 hα0 hα1 _ w

/-- If `Q ∘ P - 1` has order `-1`, then `Q ∘ P - 1` is compact on `C^{a,α}(E)`. -/
private theorem isCompactOperator_holderSectionPseudodifferentialCLM_comp_sub_one
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-1))
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α)
    (hm' : (a : ℝ) + α + m' ≤ b + α') :
    IsCompactOperator ((holderSectionPseudodifferentialCLM hQ B A b a hα0' hα1' hα0 hα1 hm').comp
      (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm) - 1 :
        HolderSection A a α →L[ℝ] HolderSection A a α) := by
  convert isCompactOperator_holderSectionPseudodifferentialCLM hQP A A hα0 hα1 hα0 hα1
    (a := a) (b := a) (by linarith) using 1
  funext w
  rw [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]
  exact holderSectionPseudodifferentialCLM_comp_sub hP hQ hQP A A B hα0 hα1 hα0' hα1' hα0 hα1 hm
    hm' (by linarith) rfl

omit [SigmaCompactSpace M] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- If `Q ∘ P - 1` has order `-1`, then `w ↦ Q (P w) - w` is compact on `h^{a,α}(E)`. -/
private theorem isCompactOperator_littleHolderSectionPseudodifferentialCLM_comp_sub_one
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-1))
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α)
    (hm' : (a : ℝ) + α + m' ≤ b + α') :
    IsCompactOperator fun w : littleHolder A a α ↦
      littleHolderSectionPseudodifferentialCLM hQ B A b a hα0' hα1' hα0 hα1 hm'
        (littleHolderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w) - w := by
  have := A.compactSpace
  have := VectorBundle.isTopologicalAddGroup ℝ V E
  have := VectorBundle.continuousSMul ℝ V E
  have := VectorBundle.isTopologicalAddGroup ℝ W F
  have := VectorBundle.continuousSMul ℝ W F
  convert isCompactOperator_littleHolderSectionPseudodifferentialCLM hQP A A hα0 hα1 hα0 hα1
    (a := a) (b := a) (by linarith) using 1
  funext w
  refine Subtype.ext ?_
  rw [Submodule.coe_sub, coe_littleHolderSectionPseudodifferentialCLM_apply,
    coe_littleHolderSectionPseudodifferentialCLM_apply,
    coe_littleHolderSectionPseudodifferentialCLM_apply]
  exact holderSectionPseudodifferentialCLM_comp_sub hP hQ hQP A A B hα0 hα1 hα0' hα1' hα0 hα1 hm
    hm' (by linarith) rfl

/-! ### Elliptic regularity -/

/-- **Elliptic regularity on the Hölder scale.** Let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` over a compact manifold. If the image `P w` of an element
`w` of `C^{a,α}(E)` lies in `C^{d,β'}(F)`, and if `c + β ≤ d + β' + m`, then `w` lies in
`C^{c,β}(E)`. This is the Schauder theorem for distributional sections
(`exists_memHolderSection_ofSection_eq_of_extendBundleDistributionCLM_eq`), read on the Hölder
spaces. -/
theorem memHolderSection_toSection_of_holderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (A' : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B' : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) {c d : ℕ} {β β' : ℝ≥0}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hβ0' : 0 < β') (hβ1' : β' < 1) (hm' : (c : ℝ) + β ≤ d + β' + m)
    {w : HolderSection A a α}
    (hg : B'.MemHolderSection d β'
      (toSection (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w))) :
    A'.MemHolderSection c β (toSection w) := by
  obtain ⟨v, hv, hvw⟩ := hPe.exists_memHolderSection_ofSection_eq_of_extendBundleDistributionCLM_eq
    A' hP hm' hβ0 hβ1 hβ0' hβ1' hg (u := toBundleDistribution A a α w) (by
      rw [← toBundleDistribution_holderSectionPseudodifferentialCLM hP A B hα0 hα1 hα0' hα1' hm,
        toBundleDistribution_apply])
  have h : toSection (ofSection v hv) = toSection w := by
    rw [← toBundleDistribution_eq_iff_toSection_eq, toBundleDistribution_apply,
      toSection_ofSection, hvw]
  rwa [← h, toSection_ofSection]

/-- **Elliptic regularity on the Hölder scale, for solutions of `P w = g`.** Let `P : Γ(E) → Γ(F)`
be an elliptic classical pseudodifferential operator of order `m` over a compact manifold, and let
`d + β' + m = c + β`. If the image `P w` of an element `w` of `C^{a,α}(E)` has the same underlying
section as some `g` in `C^{d,β'}(F)`, then `w` has the same underlying section as some `v` in
`C^{c,β}(E)`, and `P v = g`. The regularity of `w` alone only needs `c + β ≤ d + β' + m`
(`memHolderSection_toSection_of_holderSectionPseudodifferentialCLM`); the equality is what lets `P`
act from `C^{c,β}(E)` to `C^{d,β'}(F)` as well. -/
theorem exists_toSection_eq_of_toSection_holderSectionPseudodifferentialCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (A' : FiniteBundleAtlas (CoordinateSpace n) M V E)
    (B' : FiniteBundleAtlas (CoordinateSpace n) M W F) (hα0 : 0 < α) (hα1 : α < 1)
    (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) {c d : ℕ} {β β' : ℝ≥0}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hβ0' : 0 < β') (hβ1' : β' < 1) (hm' : (d : ℝ) + β' + m = c + β)
    {w : HolderSection A a α} {g : HolderSection B' d β'}
    (hg : toSection (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w) =
      toSection g) :
    ∃ v : HolderSection A' c β, toSection v = toSection w ∧
      holderSectionPseudodifferentialCLM hP A' B' c d hβ0 hβ1 hβ0' hβ1' hm'.le v = g := by
  have hw := memHolderSection_toSection_of_holderSectionPseudodifferentialCLM A B hP hPe A' B' hα0
    hα1 hα0' hα1' hm hβ0 hβ1 hβ0' hβ1' hm'.ge
    (hg ▸ FiniteBundleAtlas.memHolderSection_toSection g)
  have h : toSection (ofSection _ hw) = toSection w := toSection_ofSection _ hw
  exact ⟨_, h, ext <| (toSection_holderSectionPseudodifferentialCLM_congr hP hP A' A B' B hβ0 hβ1
    hβ0' hβ1' hm'.le hα0 hα1 hα0' hα1' hm h).trans hg⟩

/-- **Smooth data give smooth solutions on the Hölder spaces.** For an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` over a compact manifold, the image `P w` of an
element `w` of `C^{a,α}(E)` is a smooth section exactly when `w` is. -/
theorem holderSectionPseudodifferentialCLM_mem_smoothSections_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α)
    {w : HolderSection A a α} :
    holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w ∈
      smoothSections B b α' ↔ w ∈ smoothSections A a α := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `P w` is `C^{d,α'}` for every `d`, so `w` is `C^{k,α}` for every `k`.
    rw [mem_smoothSections_iff, B.contMDiff_infty_iff_forall_memHolderSection hα1'.le] at h
    rw [mem_smoothSections_iff, A.contMDiff_infty_iff_forall_memHolderSection hα1.le]
    exact fun k ↦ memHolderSection_toSection_of_holderSectionPseudodifferentialCLM A B hP hPe A B
      hα0 hα1 hα0' hα1' hm hα0 hα1 hα0' hα1'
      (by linarith [Nat.le_ceil ((k : ℝ) + α - m), α'.coe_nonneg]) (h ⌈(k : ℝ) + α - m⌉₊)
  · -- `P` maps smooth sections to smooth sections.
    obtain ⟨u, hu⟩ := (range_ofContMDiffSection hα1.le).ge h
    rw [← hu, holderSectionPseudodifferentialCLM_ofContMDiffSection]
    exact (range_ofContMDiffSection hα1'.le).le ⟨P u, rfl⟩

/-- **Little Hölder data give little Hölder solutions.** For an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` over a compact manifold and
`b + α' + m = a + α`, the image `P w` of an element `w` of `C^{a,α}(E)` lies in the little Hölder
space `h^{b,α'}(F)`, the closure of the smooth sections, exactly when `w` lies in `h^{a,α}(E)`. -/
theorem holderSectionPseudodifferentialCLM_mem_littleHolder_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m = a + α)
    {w : HolderSection A a α} :
    holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le w ∈
      littleHolder B b α' ↔ w ∈ littleHolder A a α := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Q, hQ, -, hQP⟩ :=
      hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
    have hm' : (a : ℝ) + α + -m ≤ b + α' := by linarith
    -- `w = Q (P w) - (Q (P w) - w)`, where the second term is smooth.
    have hQw := (littleHolderSectionPseudodifferentialCLM hQ B A b a hα0' hα1' hα0 hα1 hm'
      (⟨_, h⟩ : littleHolder B b α')).property
    rw [coe_littleHolderSectionPseudodifferentialCLM_apply] at hQw
    simpa only [sub_sub_cancel] using Submodule.sub_mem _ hQw (smoothSections_le_littleHolder
      (holderSectionPseudodifferentialCLM_comp_sub_mem_smoothSections A B hP hQ hQP hα0 hα1 hα0'
        hα1' hm.le hm' w))
  · rw [← coe_littleHolderSectionPseudodifferentialCLM_apply hP A B hα0 hα1 hα0' hα1' hm.le ⟨w, h⟩]
    exact Subtype.property _

/-! ### The Fredholm property and the index on the Hölder spaces -/

/-- **Elliptic operators between bundles are Fredholm on the Hölder spaces.** Let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m` over a compact
manifold. For exponents `0 < α, α' < 1` and natural numbers `a`, `b` with `b + α' + m = a + α`, the
operator `C^{a,α}(E) → C^{b,α'}(F)` of `P` is a Fredholm operator. -/
theorem isFredholm_holderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m = a + α) :
    (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le).IsFredholm := by
  -- A parametrix `Q`, inverting `P` on both sides up to operators of order `-1`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have ⟨h2, h1⟩ := hN 1
  rw [Nat.cast_one] at h1 h2
  have hm' : (a : ℝ) + α + -m ≤ b + α' := by linarith
  exact .of_isCompactOperator_comp_sub_one
    (isCompactOperator_holderSectionPseudodifferentialCLM_comp_sub_one A B hP hQ h1 hα0 hα1 hα0'
      hα1' hm.le hm')
    (isCompactOperator_holderSectionPseudodifferentialCLM_comp_sub_one B A hQ hP h2 hα0' hα1' hα0
      hα1 hm' hm.le)

/-- The regularity property of the inclusions of the smooth sections into the Hölder spaces: a
solution `w` of `P w = f` with `f` smooth is smooth. -/
private theorem exists_ofContMDiffSection_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α)
    (w : HolderSection A a α) (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (h : holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm w =
      ofContMDiffSection B (by simp) hα1'.le f) :
    ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ofContMDiffSection A (by simp) hα1.le u = w := by
  refine (range_ofContMDiffSection hα1.le).ge
    ((hPe.holderSectionPseudodifferentialCLM_mem_smoothSections_iff A B hP hα0 hα1 hα0' hα1' hm).1
      ?_)
  rw [h]
  exact (range_ofContMDiffSection hα1'.le).le ⟨f, rfl⟩

/-- **The kernel of an elliptic operator on the Hölder spaces is smooth.** For an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` over a compact manifold, the kernel of the operator
`C^{a,α}(E) → C^{b,α'}(F)` of `P` is the kernel of `P` on smooth sections. In particular it does not
depend on `a` nor on `α`. -/
theorem map_ker_holderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) :
    (LinearMap.ker (P.restrictScalars ℝ)).map (ofContMDiffSection A (k := a) (by simp) hα1.le) =
      LinearMap.ker
        (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm).toLinearMap :=
  LinearMap.map_ker_eq_ker_of_regularity
    (holderSectionPseudodifferentialCLM_ofContMDiffSection hP A B hα0 hα1 hα0' hα1' hm)
    (ofContMDiffSection_injective B _ _)
    (hPe.exists_ofContMDiffSection_eq A B hP hα0 hα1 hα0' hα1' hm)

/-- **Solvability with smooth data does not depend on the Hölder space.** For an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(F)` over a compact manifold, a smooth section `f` of `F`
lies in the range of the operator `C^{a,α}(E) → C^{b,α'}(F)` of `P` exactly when `f = P u` for a
smooth section `u` of `E`. -/
theorem comap_range_holderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m ≤ a + α) :
    (LinearMap.range
        (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm).toLinearMap).comap
        (ofContMDiffSection B (k := b) (by simp) hα1'.le) =
      LinearMap.range (P.restrictScalars ℝ) :=
  LinearMap.comap_range_eq_range_of_regularity
    (holderSectionPseudodifferentialCLM_ofContMDiffSection hP A B hα0 hα1 hα0' hα1' hm)
    (ofContMDiffSection_injective B _ _)
    (hPe.exists_ofContMDiffSection_eq A B hP hα0 hα1 hα0' hα1' hm)

/-- **The range and the smooth sections span the Hölder space.** For an elliptic operator `P` of
order `m` and `b + α' + m = a + α`, every element of `C^{b,α'}(F)` is the sum of an element of the
range of `P : C^{a,α}(E) → C^{b,α'}(F)` and a smooth section, although the smooth sections are not
dense in `C^{b,α'}(F)`. -/
theorem range_holderSectionPseudodifferentialCLM_sup_smoothSections_eq_top
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m = a + α) :
    LinearMap.range
        (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le).toLinearMap ⊔
      smoothSections B b α' = ⊤ := by
  obtain ⟨Q, hQ, hPQ, -⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  have hm' : (a : ℝ) + α + -m ≤ b + α' := by linarith
  refine eq_top_iff.2 fun f _ ↦ ?_
  -- `f = P (Q f) - (P (Q f) - f)`, where the second term is smooth.
  simpa only [ContinuousLinearMap.coe_coe, sub_sub_cancel] using Submodule.sub_mem _
    (Submodule.mem_sup_left (LinearMap.mem_range_self
      (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le).toLinearMap
      (holderSectionPseudodifferentialCLM hQ B A b a hα0' hα1' hα0 hα1 hm' f)))
    (Submodule.mem_sup_right (holderSectionPseudodifferentialCLM_comp_sub_mem_smoothSections B A
      hQ hP hPQ hα0' hα1' hα0 hα1 hm' hm.le f))

/-- **The index of an elliptic operator on the Hölder spaces.** Let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m` over a compact manifold. For exponents
`0 < α, α' < 1` and natural numbers `a`, `b` with `b + α' + m = a + α`, the index of the operator
`C^{a,α}(E) → C^{b,α'}(F)` of `P` is twice the index `dim ker P - dim (Γ(F) ⧸ P Γ(E))` of `P` acting
on smooth sections. The factor `2` is `dim_ℝ ℂ`: the Hölder spaces are real Banach spaces, while
`P.index` counts complex dimensions. In particular the index does not depend on the orders, the
exponents, nor the bundle atlases. -/
theorem index_holderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m = a + α) :
    (holderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le).index =
      2 * P.index := by
  rw [ContinuousLinearMap.index_def, ← Nat.cast_two (R := ℤ), ← Complex.finrank_real_complex,
    ← LinearMap.index_restrictScalars ℝ P]
  exact (LinearMap.index_eq_of_regularity
    (holderSectionPseudodifferentialCLM_ofContMDiffSection hP A B hα0 hα1 hα0' hα1' hm.le)
    (ofContMDiffSection_injective A _ _) (ofContMDiffSection_injective B _ _)
    (hPe.exists_ofContMDiffSection_eq A B hP hα0 hα1 hα0' hα1' hm.le) (by
      rw [range_ofContMDiffSection]
      exact hPe.range_holderSectionPseudodifferentialCLM_sup_smoothSections_eq_top A B hP hα0 hα1
        hα0' hα1' hm)).symm

/-! ### The Fredholm property and the index on the little Hölder spaces -/

omit [SigmaCompactSpace M] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- **Elliptic operators between bundles are Fredholm on the little Hölder spaces.** Let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m` over a compact
manifold. For exponents `0 < α, α' < 1` and natural numbers `a`, `b` with `b + α' + m = a + α`, the
operator `h^{a,α}(E) → h^{b,α'}(F)` of `P` between the closures of the smooth sections is a Fredholm
operator. -/
theorem isFredholm_littleHolderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m = a + α) :
    ContinuousLinearMap.IsFredholm (E := littleHolder A a α) (F := littleHolder B b α')
      (littleHolderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le) := by
  have := A.compactSpace
  have := VectorBundle.isTopologicalAddGroup ℝ V E
  have := VectorBundle.continuousSMul ℝ V E
  have := VectorBundle.isTopologicalAddGroup ℝ W F
  have := VectorBundle.continuousSMul ℝ W F
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have ⟨h2, h1⟩ := hN 1
  rw [Nat.cast_one] at h1 h2
  have hm' : (a : ℝ) + α + -m ≤ b + α' := by linarith
  refine .of_isCompactOperator_comp_sub_one (𝕜 := ℝ) (E := littleHolder A a α)
    (F := littleHolder B b α')
    (S := littleHolderSectionPseudodifferentialCLM hQ B A b a hα0' hα1' hα0 hα1 hm') ?_ ?_
  · rw [FunLike.coe_sub, ContinuousLinearMap.coe_comp, FunLike.coe_one_eq_id]
    exact isCompactOperator_littleHolderSectionPseudodifferentialCLM_comp_sub_one A B hP hQ h1 hα0
      hα1 hα0' hα1' hm.le hm'
  · rw [FunLike.coe_sub, ContinuousLinearMap.coe_comp, FunLike.coe_one_eq_id]
    exact isCompactOperator_littleHolderSectionPseudodifferentialCLM_comp_sub_one B A hQ hP h2 hα0'
      hα1' hα0 hα1 hm' hm.le

omit [SigmaCompactSpace M] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)] in
/-- **The index of an elliptic operator on the little Hölder spaces.** Let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m` over a compact manifold. For exponents
`0 < α, α' < 1` and natural numbers `a`, `b` with `b + α' + m = a + α`, the index of the operator
`h^{a,α}(E) → h^{b,α'}(F)` of `P` is twice the index of `P` acting on smooth sections, as on the
Hölder spaces (`TauCeti.IsSectionClassicalElliptic.index_holderSectionPseudodifferentialCLM`). -/
theorem index_littleHolderSectionPseudodifferentialCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hα0 : 0 < α) (hα1 : α < 1) (hα0' : 0 < α') (hα1' : α' < 1) (hm : (b : ℝ) + α' + m = a + α) :
    ContinuousLinearMap.index (E := littleHolder A a α) (F := littleHolder B b α')
      (littleHolderSectionPseudodifferentialCLM hP A B a b hα0 hα1 hα0' hα1' hm.le) =
        2 * P.index := by
  have := A.compactSpace
  have := VectorBundle.isTopologicalAddGroup ℝ V E
  have := VectorBundle.continuousSMul ℝ V E
  have := VectorBundle.isTopologicalAddGroup ℝ W F
  have := VectorBundle.continuousSMul ℝ W F
  rw [ContinuousLinearMap.index_def, ← Nat.cast_two (R := ℤ), ← Complex.finrank_real_complex,
    ← LinearMap.index_restrictScalars ℝ P]
  -- The smooth sections are dense in `h^{b,α'}(F)`.
  refine (LinearMap.index_eq_of_regularity
    (i := (ofContMDiffSection A (by simp) hα1.le).codRestrict (littleHolder A a α)
      (ofContMDiffSection_mem_littleHolder hα1.le))
    (j := (ofContMDiffSection B (by simp) hα1'.le).codRestrict (littleHolder B b α')
      (ofContMDiffSection_mem_littleHolder hα1'.le))
    (fun u ↦ Subtype.ext
      (littleHolderSectionPseudodifferentialCLM_ofContMDiffSection hP A B hα0 hα1 hα0' hα1' hm.le
        u))
    (fun _ _ h ↦ ofContMDiffSection_injective A _ _ (congrArg Subtype.val h))
    (fun _ _ h ↦ ofContMDiffSection_injective B _ _ (congrArg Subtype.val h))
    (fun w f h ↦ ?_)
    ((hPe.isFredholm_littleHolderSectionPseudodifferentialCLM A B hP hα0 hα1 hα0' hα1'
      hm).range_sup_range_eq_top
        (denseRange_ofContMDiffSection_codRestrict_littleHolder hα1'.le))).symm
  obtain ⟨u, hu⟩ := hPe.exists_ofContMDiffSection_eq A B hP hα0 hα1 hα0' hα1' hm.le w f
    (by simpa using congrArg Subtype.val h)
  exact ⟨u, Subtype.ext hu⟩

end TauCeti.IsSectionClassicalElliptic
