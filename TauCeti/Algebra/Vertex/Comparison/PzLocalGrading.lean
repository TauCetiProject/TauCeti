/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov, and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95, the Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Cyclic
public import TauCeti.Algebra.Vertex.Module.Ordinary.WeightShift
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# The P(z)-local grading restriction

This file proves the algebraic part of Huang--Lepowsky--Zhang IV, Theorem 5.49, for
the conformal-VOA specialization with trivial auxiliary grading.  The input weak
module and its injective all-mode map are the actual compatible carrier and actual
algebraic tensor-dual inclusion supplied by a P(z)-action construction.

For a vector which is a finite sum of generalized `L(0)`-weight components, the
smallest mode-stable subspace containing that vector also contains every component.
This is the finite polynomial-projection argument: an invariant subspace contains
each summand of a sum of generalized eigenvectors with distinct eigenvalues.  The
native cyclic-span formula and the `L(0)` commutator then show that the cyclic carrier
is exhausted by its genuine maximal generalized eigenspaces.  No generalized
grading of the ambient tensor dual is assumed.

The finite-dimensionality and lower-truncation fields below are deliberately
separate hypotheses.  The latter gives a bound in each coset `α + ℤ`, rather than a
single real lower bound or a uniform nilpotence exponent.  If the seed components
are actual eigenvectors, the same argument gives the native `IsOrdinary` condition.

## References

* Y.-Z. Huang, J. Lepowsky, L. Zhang, *Logarithmic tensor category theory, IV*,
  P(z)-local grading restriction (5.144)--(5.145) and Theorem 5.49.
* F. K. Popov and L. Rastelli, `Lean_VOA`, Apache-2.0 source implementations of
  compatible P(z)-carriers and generalized-weight-graded modules.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M D : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup D] [Module K D]
  {A : VertexOperatorAlgebraAxioms K V}

/-- The genuine generalized weight space: the maximal generalized eigenspace of `L(0)`. -/
def generalizedWeightSpace (B : A.WeakModule M) (α : K) : Submodule K M :=
  (B.L 0).maxGenEigenspace α

/-- A grading-restricted generalized module, with an independent lower bound in each
integer-translate coset. -/
structure IsGradingRestrictedGeneralized (B : A.WeakModule M) : Prop where
  /-- The maximal generalized `L(0)`-eigenspaces exhaust the module. -/
  iSup_generalizedWeightSpace_eq_top : ⨆ α, B.generalizedWeightSpace α = ⊤
  /-- Each actual generalized weight space is finite-dimensional. -/
  finiteDimensional_generalizedWeightSpace (α : K) :
    FiniteDimensional K (B.generalizedWeightSpace α)
  /-- Each coset `α + ℤ` is truncated below, with its own bound. -/
  exists_generalizedWeightSpace_add_eq_bot (α : K) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → B.generalizedWeightSpace (α + n) = ⊥

/-- Data supplied by an actual P(z)-compatible carrier in the algebraic tensor dual.
The target `D` is the caller's actual algebraic dual with its specified P(z)-action. -/
structure PzCompatibleSubmoduleData (B : A.WeakModule M) (C : A.WeakModule D) where
  /-- The nonzero insertion point. -/
  z : K
  /-- P(z) requires a nonzero insertion point. -/
  z_ne_zero : z ≠ 0
  /-- The genuine all-mode inclusion into the algebraic tensor dual. -/
  inclusion : Hom B C
  /-- The genuine inclusion is injective. -/
  inclusion_injective : Function.Injective inclusion

/-- The mode inclusion of a restricted weak module into its ambient weak module. -/
abbrev restrictHom (B : A.WeakModule M) (P : Submodule K M) (hP : B.IsStable P) :
    Hom (B.restrict P hP) B where
  toLinearMap := P.subtype
  map_ncoeff_field_apply' a n x := B.coe_ncoeff_restrict_apply P hP a n x

@[simp]
theorem restrictHom_apply (B : A.WeakModule M) (P : Submodule K M) (hP : B.IsStable P)
    (x : P) : B.restrictHom P hP x = (x : M) := rfl

/-- The inclusion of a stable restriction into the actual P(z) algebraic dual. -/
abbrev PzCompatibleSubmoduleData.restrictInclusion {B : A.WeakModule M}
    {C : A.WeakModule D}
    (h : PzCompatibleSubmoduleData B C) (P : Submodule K M) (hP : B.IsStable P) :
    Hom (B.restrict P hP) C :=
  h.inclusion.comp (B.restrictHom P hP)

/-- The restricted inclusion into the actual P(z) algebraic dual stays injective. -/
theorem PzCompatibleSubmoduleData.restrictInclusion_injective {B : A.WeakModule M}
    {C : A.WeakModule D} (h : PzCompatibleSubmoduleData B C) (P : Submodule K M)
    (hP : B.IsStable P) : Function.Injective (h.restrictInclusion P hP) := by
  intro x y hxy
  apply Subtype.ext
  apply h.inclusion_injective
  simpa only [PzCompatibleSubmoduleData.restrictInclusion, Hom.coe_comp,
    Function.comp_apply, restrictHom_apply] using hxy

/-- Modes of a homogeneous state shift maximal generalized `L(0)`-eigenspaces by
`d - n - 1`.  The nilpotence exponent is retained vector by vector. -/
theorem ncoeff_field_apply_mem_generalizedWeightSpace (B : A.WeakModule M) {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (n : ℤ) {α : K} {x : M}
    (hx : x ∈ B.generalizedWeightSpace α) :
    ((B.field u)[[n]]) x ∈ B.generalizedWeightSpace (α + (d - n - 1 : ℤ)) := by
  rw [generalizedWeightSpace, Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  let T : M →ₗ[K] M := (B.field u)[[n]]
  let c : K := (d - n - 1 : ℤ)
  have hstep (y : M) :
      (B.L 0 - (α + c) • 1) (T y) = T ((B.L 0 - α • 1) y) := by
    simp only [T, c, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul]
    rw [B.L_zero_ncoeff_field_apply_of_mem_grading hu]
    module
  have hpow (r : ℕ) :
      ((B.L 0 - (α + c) • 1) ^ r) (T x) = T (((B.L 0 - α • 1) ^ r) x) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      calc
        ((B.L 0 - (α + c) • 1) ^ (r + 1)) (T x) =
            (B.L 0 - (α + c) • 1) (((B.L 0 - (α + c) • 1) ^ r) (T x)) := by
          rw [pow_succ', mul_apply_eq_comp]
        _ = (B.L 0 - (α + c) • 1) (T (((B.L 0 - α • 1) ^ r) x)) := by rw [ih]
        _ = T ((B.L 0 - α • 1) (((B.L 0 - α • 1) ^ r) x)) := hstep _
        _ = T (((B.L 0 - α • 1) ^ (r + 1)) x) := by
          rw [pow_succ', mul_apply_eq_comp]
  simpa only [T, c] using (hpow k).trans (by rw [hk, map_zero])

/-- On a stable restriction, generalized weight spaces are pulled back from the ambient
generalized weight spaces. -/
theorem generalizedWeightSpace_restrict (B : A.WeakModule M) (P : Submodule K M)
    (hP : B.IsStable P) (α : K) :
    (B.restrict P hP).generalizedWeightSpace α =
      (B.generalizedWeightSpace α).comap P.subtype := by
  simp only [generalizedWeightSpace]
  exact TauCeti.genEigenspace_eq_comap_of_intertwine P.injective_subtype
    (fun x ↦ B.coe_L_restrict_apply P hP 0 x) α ⊤

/-- Inside the ambient module, a restricted generalized weight space is exactly the
intersection with the ambient generalized weight space. -/
theorem map_subtype_generalizedWeightSpace_restrict (B : A.WeakModule M)
    (P : Submodule K M) (hP : B.IsStable P) (α : K) :
    ((B.restrict P hP).generalizedWeightSpace α).map P.subtype =
      P ⊓ B.generalizedWeightSpace α := by
  rw [generalizedWeightSpace_restrict, Submodule.map_comap_subtype]

/-- An injective all-mode morphism identifies each source generalized weight space with the
pullback of the corresponding target generalized weight space. -/
theorem Hom.generalizedWeightSpace_eq_comap_of_injective {B : A.WeakModule M}
    {C : A.WeakModule D} (f : Hom B C) (hf : Function.Injective f) (α : K) :
    B.generalizedWeightSpace α = (C.generalizedWeightSpace α).comap f.toLinearMap := by
  simp only [generalizedWeightSpace]
  exact TauCeti.genEigenspace_eq_comap_of_intertwine hf (fun x ↦ f.map_L_apply 0 x) α ⊤

/-- The generalized weight spaces of a stable restriction are the pullbacks along its actual
P(z) inclusion into the algebraic tensor dual. -/
theorem PzCompatibleSubmoduleData.generalizedWeightSpace_restrictInclusion
    {B : A.WeakModule M} {C : A.WeakModule D} (h : PzCompatibleSubmoduleData B C)
    (P : Submodule K M) (hP : B.IsStable P) (α : K) :
    (B.restrict P hP).generalizedWeightSpace α =
      (C.generalizedWeightSpace α).comap (h.restrictInclusion P hP).toLinearMap :=
  (h.restrictInclusion P hP).generalizedWeightSpace_eq_comap_of_injective
    (h.restrictInclusion_injective P hP) α

/-- The image of a restricted generalized weight space under the actual P(z) inclusion is its
intersection with the inclusion's range in the algebraic tensor dual. -/
theorem PzCompatibleSubmoduleData.map_generalizedWeightSpace_restrictInclusion
    {B : A.WeakModule M} {C : A.WeakModule D} (h : PzCompatibleSubmoduleData B C)
    (P : Submodule K M) (hP : B.IsStable P) (α : K) :
    ((B.restrict P hP).generalizedWeightSpace α).map
        (h.restrictInclusion P hP).toLinearMap =
      LinearMap.range (h.restrictInclusion P hP).toLinearMap ⊓ C.generalizedWeightSpace α := by
  rw [h.generalizedWeightSpace_restrictInclusion, Submodule.map_comap_eq]

/-- Polynomial spectral projections recover every component of a finite generalized-weight
decomposition from the stable closure of their sum. -/
theorem component_mem_stableClosure_span_singleton (B : A.WeakModule M) {ι : Type*}
    {s : Finset ι} {α : ι → K} {x : ι → M} (hα : Set.InjOn α s)
    (hx : ∀ i ∈ s, x i ∈ B.generalizedWeightSpace (α i)) {lam : M}
    (hlam : lam = ∑ i ∈ s, x i) {i : ι} (hi : i ∈ s) :
    x i ∈ B.stableClosure (Submodule.span K {lam}) := by
  apply Submodule.mem_of_sum_mem_maxGenEigenspace
    (B.stableClosure (Submodule.span K {lam}))
    ((B.isStable_stableClosure _).mapsTo_L 0) hα
  · simpa only [generalizedWeightSpace] using hx
  · rw [← hlam]
    exact B.le_stableClosure _ (Submodule.mem_span_singleton_self lam)
  · exact hi

/-- The cyclic closure of a finite sum of distinct generalized-weight components is the
same stable closure as the one generated by all of its components.  This includes `lam = 0`. -/
theorem stableClosure_span_singleton_eq_components (B : A.WeakModule M) {ι : Type*}
    {s : Finset ι} {α : ι → K} {x : ι → M} (hα : Set.InjOn α s)
    (hx : ∀ i ∈ s, x i ∈ B.generalizedWeightSpace (α i)) {lam : M}
    (hlam : lam = ∑ i ∈ s, x i) :
    B.stableClosure (Submodule.span K {lam}) =
      B.stableClosure (Submodule.span K (x '' (s : Set ι))) := by
  apply le_antisymm
  · rw [B.stableClosure_le _ _ (B.isStable_stableClosure _),
      Submodule.span_singleton_le_iff_mem, hlam]
    exact Submodule.sum_mem _ fun i hi ↦
      B.le_stableClosure _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [B.stableClosure_le _ _ (B.isStable_stableClosure _), Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact B.component_mem_stableClosure_span_singleton hα hx hlam hi

private theorem mode_component_mem_map_iSup_generalizedWeightSpace
    (B : A.WeakModule M) {ι : Type*} {s : Finset ι} {α : ι → K} {x : ι → M}
    (hα : Set.InjOn α s) (hx : ∀ i ∈ s, x i ∈ B.generalizedWeightSpace (α i))
    {lam : M} (hlam : lam = ∑ i ∈ s, x i) {i : ι} (hi : i ∈ s)
    (a : V) (n : ℤ) :
    ((B.field a)[[n]]) (x i) ∈
      (⨆ β, (B.restrict (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)).generalizedWeightSpace β).map
          (B.stableClosure (Submodule.span K {lam})).subtype := by
  let P := B.stableClosure (Submodule.span K {lam})
  let hP := B.isStable_stableClosure (Submodule.span K {lam})
  have hxi : x i ∈ P := B.component_mem_stableClosure_span_singleton hα hx hlam hi
  have ha : a ∈ ⨆ d, A.grading d := by
    rw [A.isInternal_grading.submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction A.grading
    (motive := fun u ↦ ((B.field u)[[n]]) (x i) ∈
      (⨆ β, (B.restrict P hP).generalizedWeightSpace β).map P.subtype)
    ha ?_ ?_ ?_
  · intro d u hu
    let y : P := ⟨((B.field u)[[n]]) (x i),
      (B.isStable_iff P).1 hP u n (x i) hxi⟩
    refine ⟨y, le_iSup (fun β ↦ (B.restrict P hP).generalizedWeightSpace β)
      (α i + (d - n - 1 : ℤ)) ?_, rfl⟩
    rw [generalizedWeightSpace_restrict]
    exact B.ncoeff_field_apply_mem_generalizedWeightSpace hu n (hx i hi)
  · simp
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

/-- The cyclic restricted module generated by finitely many generalized-weight components is
exhausted by its genuine maximal generalized `L(0)`-eigenspaces. -/
theorem iSup_generalizedWeightSpace_restrict_stableClosure_eq_top
    (B : A.WeakModule M) {ι : Type*} {s : Finset ι} {α : ι → K} {x : ι → M}
    (hα : Set.InjOn α s) (hx : ∀ i ∈ s, x i ∈ B.generalizedWeightSpace (α i))
    {lam : M} (hlam : lam = ∑ i ∈ s, x i) :
    let P := B.stableClosure (Submodule.span K {lam})
    let hP := B.isStable_stableClosure (Submodule.span K {lam})
    ⨆ β, (B.restrict P hP).generalizedWeightSpace β = ⊤ := by
  let P := B.stableClosure (Submodule.span K {lam})
  let hP := B.isStable_stableClosure (Submodule.span K {lam})
  apply Submodule.map_injective_of_injective P.injective_subtype
  rw [Submodule.map_top, Submodule.range_subtype]
  apply le_antisymm
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · conv_lhs => rw [show P = B.stableClosure (Submodule.span K (x '' (s : Set ι))) from
        B.stableClosure_span_singleton_eq_components hα hx hlam]
    rw [B.stableClosure_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, a, n, rfl⟩
    exact B.mode_component_mem_map_iSup_generalizedWeightSpace hα hx hlam hi a n

/-- HLZ (5.144)--(5.145) turn the cyclic compatible carrier into a grading-restricted
generalized module. -/
theorem isGradingRestrictedGeneralized_restrict_stableClosure
    (B : A.WeakModule M) {ι : Type*} {s : Finset ι} {α : ι → K} {x : ι → M}
    (hα : Set.InjOn α s) (hx : ∀ i ∈ s, x i ∈ B.generalizedWeightSpace (α i))
    {lam : M} (hlam : lam = ∑ i ∈ s, x i)
    (hfinite : ∀ β, FiniteDimensional K
      ((B.restrict (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)).generalizedWeightSpace β))
    (hlower : ∀ β, ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ →
      (B.restrict (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)).generalizedWeightSpace (β + n) = ⊥) :
    (B.restrict (B.stableClosure (Submodule.span K {lam}))
      (B.isStable_stableClosure _)).IsGradingRestrictedGeneralized where
  iSup_generalizedWeightSpace_eq_top :=
    B.iSup_generalizedWeightSpace_restrict_stableClosure_eq_top hα hx hlam
  finiteDimensional_generalizedWeightSpace := hfinite
  exists_generalizedWeightSpace_add_eq_bot := hlower

/-- The grading-restricted cyclic carrier retains its injective all-mode inclusion into the
actual P(z) algebraic dual. -/
theorem PzCompatibleSubmoduleData.isGradingRestrictedGeneralized_and_injective
    {B : A.WeakModule M} {C : A.WeakModule D} (h : PzCompatibleSubmoduleData B C)
    {ι : Type*} {s : Finset ι} {α : ι → K} {x : ι → M} (hα : Set.InjOn α s)
    (hx : ∀ i ∈ s, x i ∈ B.generalizedWeightSpace (α i)) {lam : M}
    (hlam : lam = ∑ i ∈ s, x i)
    (hfinite : ∀ β, FiniteDimensional K
      ((B.restrict (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)).generalizedWeightSpace β))
    (hlower : ∀ β, ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ →
      (B.restrict (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)).generalizedWeightSpace (β + n) = ⊥) :
    (B.restrict (B.stableClosure (Submodule.span K {lam}))
      (B.isStable_stableClosure _)).IsGradingRestrictedGeneralized ∧
      Function.Injective (h.restrictInclusion (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)) := by
  exact ⟨B.isGradingRestrictedGeneralized_restrict_stableClosure hα hx hlam hfinite hlower,
    h.restrictInclusion_injective _ _⟩

private theorem mode_component_mem_map_iSup_weightSpace
    (B : A.WeakModule M) {ι : Type*} {s : Finset ι} {α : ι → K} {x : ι → M}
    (hα : Set.InjOn α s) (hx : ∀ i ∈ s, x i ∈ B.weightSpace (α i))
    {lam : M} (hlam : lam = ∑ i ∈ s, x i) {i : ι} (hi : i ∈ s)
    (a : V) (n : ℤ) :
    ((B.field a)[[n]]) (x i) ∈
      (⨆ β, (B.restrict (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)).weightSpace β).map
          (B.stableClosure (Submodule.span K {lam})).subtype := by
  let P := B.stableClosure (Submodule.span K {lam})
  let hP := B.isStable_stableClosure (Submodule.span K {lam})
  have hxgen : ∀ j ∈ s, x j ∈ B.generalizedWeightSpace (α j) := fun j hj ↦
    Module.End.eigenspace_le_maxGenEigenspace (by
      simpa only [weightSpace_def, generalizedWeightSpace] using hx j hj)
  have hxi : x i ∈ P := B.component_mem_stableClosure_span_singleton hα hxgen hlam hi
  have ha : a ∈ ⨆ d, A.grading d := by
    rw [A.isInternal_grading.submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction A.grading
    (motive := fun u ↦ ((B.field u)[[n]]) (x i) ∈
      (⨆ β, (B.restrict P hP).weightSpace β).map P.subtype) ha ?_ ?_ ?_
  · intro d u hu
    let y : P := ⟨((B.field u)[[n]]) (x i),
      (B.isStable_iff P).1 hP u n (x i) hxi⟩
    refine ⟨y, le_iSup (fun β ↦ (B.restrict P hP).weightSpace β)
      (α i + (d - n - 1 : ℤ)) ?_, rfl⟩
    rw [weightSpace_restrict]
    exact B.ncoeff_field_apply_mem_weightSpace hu n (hx i hi)
  · simp
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

/-- If the finite seed components are actual eigenvectors, the cyclic restriction is exhausted
by actual weight spaces. -/
theorem iSup_weightSpace_restrict_stableClosure_eq_top
    (B : A.WeakModule M) {ι : Type*} {s : Finset ι} {α : ι → K} {x : ι → M}
    (hα : Set.InjOn α s) (hx : ∀ i ∈ s, x i ∈ B.weightSpace (α i))
    {lam : M} (hlam : lam = ∑ i ∈ s, x i) :
    let P := B.stableClosure (Submodule.span K {lam})
    let hP := B.isStable_stableClosure (Submodule.span K {lam})
    ⨆ β, (B.restrict P hP).weightSpace β = ⊤ := by
  let P := B.stableClosure (Submodule.span K {lam})
  let hP := B.isStable_stableClosure (Submodule.span K {lam})
  have hxgen : ∀ i ∈ s, x i ∈ B.generalizedWeightSpace (α i) := fun i hi ↦
    Module.End.eigenspace_le_maxGenEigenspace (by
      simpa only [weightSpace_def, generalizedWeightSpace] using hx i hi)
  apply Submodule.map_injective_of_injective P.injective_subtype
  rw [Submodule.map_top, Submodule.range_subtype]
  apply le_antisymm
  · rintro _ ⟨y, _, rfl⟩
    exact y.property
  · conv_lhs => rw [show P = B.stableClosure (Submodule.span K (x '' (s : Set ι))) from
        B.stableClosure_span_singleton_eq_components hα hxgen hlam]
    rw [B.stableClosure_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, a, n, rfl⟩
    exact B.mode_component_mem_map_iSup_weightSpace hα hx hlam hi a n

/-- The semisimple-seed specialization of HLZ Theorem 5.49 is an ordinary module. -/
theorem isOrdinary_restrict_stableClosure
    (B : A.WeakModule M) {ι : Type*} {s : Finset ι} {α : ι → K} {x : ι → M}
    (hα : Set.InjOn α s) (hx : ∀ i ∈ s, x i ∈ B.weightSpace (α i))
    {lam : M} (hlam : lam = ∑ i ∈ s, x i)
    (hfinite : ∀ β, FiniteDimensional K
      ((B.restrict (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)).weightSpace β))
    (hlower : ∀ β, ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ →
      (B.restrict (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)).weightSpace (β + n) = ⊥) :
    (B.restrict (B.stableClosure (Submodule.span K {lam}))
      (B.isStable_stableClosure _)).IsOrdinary where
  iSup_weightSpace_eq_top := B.iSup_weightSpace_restrict_stableClosure_eq_top hα hx hlam
  finiteDimensional_weightSpace := hfinite
  exists_weightSpace_add_eq_bot := hlower

/-- For semisimple seeds, the ordinary cyclic carrier retains its injective all-mode P(z)
inclusion. -/
theorem PzCompatibleSubmoduleData.isOrdinary_and_injective
    {B : A.WeakModule M} {C : A.WeakModule D} (h : PzCompatibleSubmoduleData B C)
    {ι : Type*} {s : Finset ι} {α : ι → K} {x : ι → M} (hα : Set.InjOn α s)
    (hx : ∀ i ∈ s, x i ∈ B.weightSpace (α i)) {lam : M}
    (hlam : lam = ∑ i ∈ s, x i)
    (hfinite : ∀ β, FiniteDimensional K
      ((B.restrict (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)).weightSpace β))
    (hlower : ∀ β, ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ →
      (B.restrict (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)).weightSpace (β + n) = ⊥) :
    (B.restrict (B.stableClosure (Submodule.span K {lam}))
      (B.isStable_stableClosure _)).IsOrdinary ∧
      Function.Injective (h.restrictInclusion (B.stableClosure (Submodule.span K {lam}))
        (B.isStable_stableClosure _)) := by
  exact ⟨B.isOrdinary_restrict_stableClosure hα hx hlam hfinite hlower,
    h.restrictInclusion_injective _ _⟩

end TauCeti.FormalVertexAxioms.WeakModule
