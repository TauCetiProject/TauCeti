/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Complex
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Basic

/-!
# Restricting the Bott complex to a set of components

Given Bott chain data `B` (`TauCeti.BottChainData`) on critical components `ι`, with chains `M C`
graded by `S C`, this file constructs the Bott complex restricted to a subset `p : ι → Prop` of
components, together with the inclusions of lower parts, projections to upper parts, and the short
exact sequence of a lower part and its complement.

* **The Bott complex of a set of components.** For a set `p` of components through which no broken
  trajectory between two components of `p` escapes, keeping the boundaries of the components of `p`
  and the pushforwards between them gives Bott data (`TauCeti.BottChainData.restrict`), whose Bott
  complex on the chains of the components of `p` (graded by
  `TauCeti.BottChainData.restrictGrading`) is `TauCeti.BottChainData.chainComplexOn`.
* **Inclusions and restrictions.** If no pushforward leaves a part `p` of `q` within `q`, the
  complex of `p` is a subcomplex of that of `q` (`TauCeti.BottChainData.chainComplexOnInclusion`,
  and `TauCeti.BottChainData.chainComplexOnι` into the whole Bott complex); if none enters it,
  projecting to `p` (`TauCeti.BottChainData.restrictProj`) is a chain map
  (`TauCeti.BottChainData.chainComplexOnRestriction`).
* **Short exact sequence and connecting map.** For a lower part `p` of `q` and its complement `r`,
  the inclusion and restriction form a short exact sequence
  (`TauCeti.BottChainData.chainComplexOnShortComplex_shortExact`). Its connecting map sends the
  class of a cycle `x` of `r` to the class of the part on `p` of its Bott differential, the
  correspondences `F_CD (x C)` from `r` to `p`
  (`TauCeti.BottChainData.chainComplexOnShortComplex_δ_homologyπ`).
* **Single-component total-degree chains.** The chains of total degree `n` supported on a single
  component `C` are the chains of degree `n - λ_C` on `C`
  (`TauCeti.BottChainData.componentTotalDegreeEquiv`,
  `TauCeti.BottChainData.restrictTotalDegreeEquiv`).

The critical-value filtration and spectral sequence built from these complexes are in
`TauCeti.Geometry.Manifold.Morse.Bott.Filtration`, single-value bands and component decompositions
are in `TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Component`, and the specialization to
chains graded by coordinates is in `TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Coordinate`.

## Main declarations

* `TauCeti.BottChainData.restrictGrading`, `TauCeti.BottChainData.restrictProj`: the grading and
  projection onto the chains of a set of components.
* `TauCeti.BottChainData.restrict`, `TauCeti.BottChainData.chainComplexOn`: the Bott data and the
  Bott complex of a set of components.
* `TauCeti.BottChainData.isZero_chainComplexOn_X`: the Bott complex of a set of components vanishes
  in a total degree in which its components have no nonzero chains.
* `TauCeti.BottChainData.chainComplexOnInclusion`, `TauCeti.BottChainData.chainComplexOnι`,
  `TauCeti.BottChainData.chainComplexOnRestriction`: inclusions of lower parts and restrictions to
  upper parts.
* `TauCeti.BottChainData.chainComplexOnShortComplex_shortExact`: the short exact sequence of a
  lower part and its complement.
* `TauCeti.BottChainData.chainComplexOnShortComplex_δ_homologyπ`: the connecting map of a lower
  part and its complement sends the class of a cycle of the complement to the class of its
  correspondences to the lower part.
* `TauCeti.BottChainData.componentTotalDegreeEquiv`,
  `TauCeti.BottChainData.restrictTotalDegreeEquiv`: the chains of a single component in a given
  total degree are its chains of the shifted degree.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {ι : Type*} {M : ι → Type*} [∀ C, AddCommGroup (M C)]
  [∀ C, Module R (M C)]

/-! ### Chains on a set of components -/

section Grading

variable (p : ι → Prop) [DecidablePred p]

/-- **The grading of chains on the components in `p`**: the chains of degree `j` on a component
of `p`, and only the zero chain on a component outside `p`. -/
def restrictGrading (S : ∀ C, ℤ → Submodule R (M C)) (C : ι) (j : ℤ) : Submodule R (M C) :=
  if p C then S C j else ⊥

variable {p} (S : ∀ C, ℤ → Submodule R (M C))

@[simp]
theorem restrictGrading_of_pos {C : ι} (hC : p C) (j : ℤ) : restrictGrading p S C j = S C j := by
  simp [restrictGrading, hC]

@[simp]
theorem restrictGrading_of_neg {C : ι} (hC : ¬p C) (j : ℤ) : restrictGrading p S C j = ⊥ := by
  simp [restrictGrading, hC]

theorem restrictGrading_le (C : ι) (j : ℤ) : restrictGrading p S C j ≤ S C j := by
  by_cases hC : p C <;> simp [hC]

theorem restrictGrading_mono {q : ι → Prop} [DecidablePred q] (hpq : ∀ C, p C → q C) (C : ι)
    (j : ℤ) : restrictGrading p S C j ≤ restrictGrading q S C j := by
  by_cases hC : p C
  · simp [hC, hpq C hC]
  · simp [hC]

/-- A chain graded by `restrictGrading p S` vanishes on the components outside `p`. -/
theorem eq_zero_of_mem_restrictGrading {C : ι} {j : ℤ} {x : M C}
    (hx : x ∈ restrictGrading p S C j) (hC : ¬p C) : x = 0 := by
  simpa [hC] using hx

variable (R) (p) in
/-- **The projection onto the chains of the components in `p`**, which keeps the chains on the
components of `p` and discards the others. -/
def restrictProj : (∀ C, M C) →ₗ[R] ∀ C, M C :=
  LinearMap.pi fun C ↦ if p C then LinearMap.proj C else 0

@[simp]
theorem restrictProj_apply (x : ∀ C, M C) (C : ι) :
    restrictProj R p x C = if p C then x C else 0 := by
  by_cases hC : p C <;> simp [restrictProj, hC]

/-- The projection onto the chains of `p` sends chains graded by `restrictGrading q S` to chains
graded by `restrictGrading p S`. -/
theorem restrictProj_apply_mem_restrictGrading {q : ι → Prop} [DecidablePred q] {x : ∀ C, M C}
    {C : ι} {j : ℤ} (hx : x C ∈ restrictGrading q S C j) (hpq : ∀ C, p C → q C) :
    restrictProj R p x C ∈ restrictGrading p S C j := by
  by_cases hC : p C
  · simpa [hC, hpq C hC] using hx
  · simp [hC]

end Grading

variable [Fintype ι] (B : BottChainData R ι M)

section Restrict

variable (p : ι → Prop) [DecidablePred p]

/-- **The Bott data of a set of components.** The components in `p` keep their chains, their
boundaries and the pushforwards between them; every pushforward into or out of a component outside
`p` is replaced by zero. The face relation survives when no broken trajectory between two
components of `p` passes through a component outside `p`, which is the hypothesis `hp`. Chains on
the components outside `p` are discarded by the grading `TauCeti.BottChainData.restrictGrading`. -/
def restrict (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0) :
    BottChainData R ι M where
  rank := B.rank
  dim := B.dim
  boundary := B.boundary
  boundary_comp_boundary := B.boundary_comp_boundary
  pushforward C D := if p C ∧ p D then B.pushforward C D else 0
  boundary_comp_pushforward C D := by
    by_cases hC : p C
    · by_cases hD : p D
      · simp only [hC, hD, and_self, ite_true, B.boundary_comp_pushforward]
        congr 1
        refine Finset.sum_congr rfl fun E _ ↦ ?_
        by_cases hE : p E
        · simp [hE]
        · simp [hE, hp C E D hC hD hE]
      · simp [hD]
    · simp [hC]

variable (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0)

@[simp]
theorem restrict_rank : (B.restrict p hp).rank = B.rank := (rfl)

@[simp]
theorem restrict_dim : (B.restrict p hp).dim = B.dim := (rfl)

@[simp]
theorem restrict_boundary : (B.restrict p hp).boundary = B.boundary := (rfl)

@[simp]
theorem restrict_pushforward (C D : ι) :
    (B.restrict p hp).pushforward C D = if p C ∧ p D then B.pushforward C D else 0 := (rfl)

/-- The signed correspondences of the Bott data of `p` are those of `B` between components of `p`,
and zero otherwise. -/
theorem restrict_correspondence (C D : ι) :
    (B.restrict p hp).correspondence C D = if p C ∧ p D then B.correspondence C D else 0 := by
  ext x
  split_ifs with h <;> simp [correspondence_apply, h]

@[simp]
theorem restrict_totalDegree : (B.restrict p hp).totalDegree = B.totalDegree := by
  ext S k x
  simp [mem_totalDegree_iff]

/-- The Bott differential of the components in `p`: the internal boundary of every component and
the correspondences between components of `p`. -/
theorem restrict_differential_apply (x : ∀ C, M C) (D : ι) :
    (B.restrict p hp).differential x D =
      (B.rank D : ℤ).negOnePow • B.boundary D (x D) +
        ∑ C, if p C ∧ p D then B.correspondence C D (x C) else 0 := by
  simp only [differential_apply, restrict_rank, restrict_boundary, restrict_correspondence]
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  split_ifs <;> simp

/-- **The Bott differential on a lower part.** Let `p` be a part of `q` which no pushforward from a
component of `p` leaves within `q`. On chains supported on `p`, the Bott differentials of `p` and
of `q` agree. -/
theorem restrict_differential_eq_of_lower {q : ι → Prop} [DecidablePred q]
    (hq : ∀ C E D, q C → q D → ¬q E → B.pushforward E D ∘ₗ B.pushforward C E = 0)
    (hpq : ∀ C, p C → q C) (hlow : ∀ C D, p C → q D → ¬p D → B.pushforward C D = 0)
    {x : ∀ C, M C} (hx : ∀ C, ¬p C → x C = 0) :
    (B.restrict q hq).differential x = (B.restrict p hp).differential x := by
  funext D
  rw [restrict_differential_apply, restrict_differential_apply]
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hC : p C
  · by_cases hD : p D
    · simp [hC, hD, hpq C hC, hpq D hD]
    · by_cases hqD : q D
      · simp [hD, hqD, hpq C hC, correspondence_apply, hlow C D hC hqD hD]
      · simp [hD, hqD]
  · simp [hx C hC]

/-- **The Bott differential on a lower set.** If no pushforward leaves `p`, then on chains
supported on `p` the Bott differential of `p` is that of all components. -/
theorem differential_eq_restrict_differential_of_lower
    (hlow : ∀ C D, p C → ¬p D → B.pushforward C D = 0) {x : ∀ C, M C}
    (hx : ∀ C, ¬p C → x C = 0) :
    B.differential x = (B.restrict p hp).differential x := by
  funext D
  rw [differential_apply, restrict_differential_apply]
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hC : p C
  · by_cases hD : p D
    · simp [hC, hD]
    · simp [hD, correspondence_apply, hlow C D hC hD]
  · simp [hx C hC]

/-- **The Bott differential on an upper part.** Let `p` be a part of `q` which no pushforward from
a component of `q` enters from outside `p`. On chains supported on `q`, projecting onto the chains
of `p` intertwines the Bott differentials of `q` and of `p`. -/
theorem restrict_differential_restrictProj_of_upper {q : ι → Prop} [DecidablePred q]
    (hq : ∀ C E D, q C → q D → ¬q E → B.pushforward E D ∘ₗ B.pushforward C E = 0)
    (hpq : ∀ C, p C → q C) (hup : ∀ C D, q C → p D → ¬p C → B.pushforward C D = 0)
    {x : ∀ C, M C} (hx : ∀ C, ¬q C → x C = 0) :
    (B.restrict p hp).differential (restrictProj R p x) =
      restrictProj R p ((B.restrict q hq).differential x) := by
  funext D
  by_cases hD : p D
  · rw [restrictProj_apply, restrict_differential_apply, restrict_differential_apply,
      restrictProj_apply]
    simp only [hD, ite_true]
    congr 1
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hC : p C
    · simp [hC, hpq C hC, hpq D hD]
    · by_cases hqC : q C
      · simp [hC, hqC, hpq D hD, correspondence_apply, hup C D hqC hD hC]
      · simp [hC, hx C hqC]
  · rw [restrictProj_apply, restrict_differential_apply]
    simp [hD]

variable {S : ∀ C, ℤ → Submodule R (M C)}
  (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))

include hboundary in
/-- The boundary of the Bott data of `p` lowers the degree of chains on the components of `p` by
one. -/
theorem restrict_boundary_mem_restrictGrading (C : ι) (j : ℤ) (x : M C)
    (hx : x ∈ restrictGrading p S C j) :
    (B.restrict p hp).boundary C x ∈ restrictGrading p S C (j - 1) := by
  by_cases hC : p C
  · rw [restrictGrading_of_pos S hC] at hx ⊢
    exact hboundary C j x hx
  · simp [eq_zero_of_mem_restrictGrading S hx hC]

include hpushforward in
/-- The pushforwards of the Bott data of `p` shift the degree of chains on the components of `p` by
`d_CD`. -/
theorem restrict_pushforward_mem_restrictGrading (C D : ι) (j : ℤ) (x : M C)
    (hx : x ∈ restrictGrading p S C j) :
    (B.restrict p hp).pushforward C D x ∈
      restrictGrading p S D (j + bottDegreeShift (B.restrict p hp).rank C D) := by
  rw [restrict_pushforward]
  split_ifs with h
  · rw [restrictGrading_of_pos S h.2]
    rw [restrictGrading_of_pos S h.1] at hx
    exact hpushforward C D j x hx
  · simp

/-- **The Bott complex of the components in `p`**: the Bott complex of the Bott data of `p`, on
the chains of the components of `p`. -/
-- The body is exposed so that the terms of the complex compute to the total-degree pieces, which
-- the chain maps below are built on.
@[expose]
noncomputable def chainComplexOn : ChainComplex (ModuleCat R) ℤ :=
  (B.restrict p hp).chainComplex (S := restrictGrading p S)
    (B.restrict_boundary_mem_restrictGrading p hp hboundary)
    (B.restrict_pushforward_mem_restrictGrading p hp hpushforward)

/-- The term of the Bott complex of `p` in total degree `k` consists of the chains on the
components of `p` of total degree `k`. -/
theorem chainComplexOn_X (k : ℤ) :
    (B.chainComplexOn p hp hboundary hpushforward).X k =
      ModuleCat.of R ((B.restrict p hp).totalDegree (restrictGrading p S) k) := (rfl)

/-- A chain of total degree `k` on the components of `p` vanishes on the components outside
`p`. -/
theorem apply_eq_zero_of_mem_restrict_totalDegree {k : ℤ} {x : ∀ C, M C}
    (hx : x ∈ (B.restrict p hp).totalDegree (restrictGrading p S) k) {C : ι} (hC : ¬p C) :
    x C = 0 :=
  eq_zero_of_mem_restrictGrading S ((mem_totalDegree_iff _ _).1 hx C) hC

/-- A chain of total degree `k` on the components of `p` vanishes when every component `C` of `p`
has no nonzero chains of degree `k - λ_C`. -/
theorem eq_zero_of_mem_restrict_totalDegree {k : ℤ} {x : ∀ C, M C}
    (hx : x ∈ (B.restrict p hp).totalDegree (restrictGrading p S) k)
    (h : ∀ C, p C → S C (k - B.rank C) = ⊥) : x = 0 := by
  refine funext fun C ↦ ?_
  by_cases hC : p C
  · have hxC := (mem_totalDegree_iff _ _).1 hx C
    rw [restrictGrading_of_pos _ hC, restrict_rank, h C hC] at hxC
    exact (Submodule.mem_bot R).1 hxC
  · exact B.apply_eq_zero_of_mem_restrict_totalDegree p hp hx hC

/-- **The Bott complex of `p` vanishes off the degrees of its chains.** It is zero in total degree
`k` when every component `C` of `p` has no nonzero chains of degree `k - λ_C`. -/
theorem isZero_chainComplexOn_X {k : ℤ} (h : ∀ C, p C → S C (k - B.rank C) = ⊥) :
    IsZero ((B.chainComplexOn p hp hboundary hpushforward).X k) :=
  ModuleCat.isZero_of_forall_mem_eq_zero fun _ hx ↦ B.eq_zero_of_mem_restrict_totalDegree p hp hx h

/-- The differential of the Bott complex of `p` is the Bott differential of `p`. -/
@[simp]
theorem chainComplexOn_d_apply (k : ℤ)
    (x : (B.restrict p hp).totalDegree (restrictGrading p S) (k + 1)) :
    (((B.chainComplexOn p hp hboundary hpushforward).d (k + 1) k).hom x :
        (B.restrict p hp).totalDegree (restrictGrading p S) k).val =
      (B.restrict p hp).differential x.val :=
  chainComplex_d_apply _ _ _ k x

/-- The chains of total degree `k` on the components of `p` are chains of total degree `k` on the
components of `q ⊇ p`. -/
theorem restrict_totalDegree_le {q : ι → Prop} [DecidablePred q]
    (hq : ∀ C E D, q C → q D → ¬q E → B.pushforward E D ∘ₗ B.pushforward C E = 0)
    (hpq : ∀ C, p C → q C) (k : ℤ) :
    (B.restrict p hp).totalDegree (restrictGrading p S) k ≤
      (B.restrict q hq).totalDegree (restrictGrading q S) k := fun x hx ↦ by
  rw [mem_totalDegree_iff] at hx ⊢
  exact fun C ↦ restrictGrading_mono S hpq C _ (hx C)

/-- The chains of total degree `k` on the single component `C` are the chains of degree `k - λ_C`
on `C`. -/
theorem mem_totalDegree_restrictGrading_eq_iff [DecidableEq ι] (C : ι) {k : ℤ}
    {x : ∀ D, M D} :
    x ∈ B.totalDegree (restrictGrading (· = C) S) k ↔
      x C ∈ S C (k - B.rank C) ∧ ∀ D, D ≠ C → x D = 0 := by
  rw [mem_totalDegree_iff]
  refine ⟨fun h ↦ ⟨by simpa using h C, fun D hD ↦ by simpa [hD] using h D⟩, fun h D ↦ ?_⟩
  by_cases hD : D = C
  · subst hD
    simpa using h.1
  · simp [hD, h.2 D hD]

/-- The chains of total degree `k` on the components of `p` are chains of total degree `k` of the
Bott complex. -/
theorem restrict_totalDegree_le_totalDegree (k : ℤ) :
    (B.restrict p hp).totalDegree (restrictGrading p S) k ≤ B.totalDegree S k := fun x hx ↦ by
  rw [mem_totalDegree_iff] at hx ⊢
  exact fun C ↦ restrictGrading_le S C _ (hx C)

variable {q : ι → Prop} [DecidablePred q]
  (hq : ∀ C E D, q C → q D → ¬q E → B.pushforward E D ∘ₗ B.pushforward C E = 0)

/-- **The inclusion of a lower part.** If `p` is a part of `q` which no pushforward from a
component of `p` leaves within `q`, the Bott complex of `p` is a subcomplex of that of `q`. -/
noncomputable def chainComplexOnInclusion (hpq : ∀ C, p C → q C)
    (hlow : ∀ C D, p C → q D → ¬p D → B.pushforward C D = 0) :
    B.chainComplexOn p hp hboundary hpushforward ⟶ B.chainComplexOn q hq hboundary hpushforward
    where
  f k := ModuleCat.ofHom (Submodule.inclusion (B.restrict_totalDegree_le p hp hq hpq k))
  comm' := by
    rintro _ k rfl
    ext x : 2
    refine Subtype.ext ?_
    -- The terms `(B.chainComplexOn _ _ _ _).X k` are the total-degree pieces only after unfolding
    -- `chainComplexOn`, so the goal is not type-correct at reducible transparency and the
    -- `ModuleCat` composition lemmas do not rewrite it; `change` states it on the chains instead.
    change ((((B.chainComplexOn q hq hboundary hpushforward).d (k + 1) k).hom
        (Submodule.inclusion (B.restrict_totalDegree_le p hp hq hpq (k + 1)) x)) :
          (B.restrict q hq).totalDegree (restrictGrading q S) k).val =
      (((B.chainComplexOn p hp hboundary hpushforward).d (k + 1) k).hom x :
          (B.restrict p hp).totalDegree (restrictGrading p S) k).val
    rw [chainComplexOn_d_apply]
    -- the inclusion of submodules does not change the underlying chain
    refine (B.restrict_differential_eq_of_lower p hp hq hpq hlow (x := x.val) fun C hC ↦ ?_).trans
      (chainComplexOn_d_apply B p hp hboundary hpushforward k x).symm
    exact B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property hC

/-- The inclusion of a lower part sends a chain to the same chain. -/
@[simp]
theorem chainComplexOnInclusion_f_apply (hpq : ∀ C, p C → q C)
    (hlow : ∀ C D, p C → q D → ¬p D → B.pushforward C D = 0) (k : ℤ)
    (x : (B.restrict p hp).totalDegree (restrictGrading p S) k) :
    ((B.chainComplexOnInclusion p hp hboundary hpushforward hq hpq hlow).f k).hom x =
      Submodule.inclusion (B.restrict_totalDegree_le p hp hq hpq k) x := (rfl)

/-- The inclusion of a lower part preserves the underlying chain. -/
theorem chainComplexOnInclusion_f_apply_coe (hpq : ∀ C, p C → q C)
    (hlow : ∀ C D, p C → q D → ¬p D → B.pushforward C D = 0) (k : ℤ)
    (x : (B.restrict p hp).totalDegree (restrictGrading p S) k) :
    (((B.chainComplexOnInclusion p hp hboundary hpushforward hq hpq hlow).f k).hom x :
        (B.restrict q hq).totalDegree (restrictGrading q S) k).val = x.val := (rfl)

instance mono_chainComplexOnInclusion (hpq : ∀ C, p C → q C)
    (hlow : ∀ C D, p C → q D → ¬p D → B.pushforward C D = 0) :
    Mono (B.chainComplexOnInclusion p hp hboundary hpushforward hq hpq hlow) :=
  mono_of_mono_f _ fun k ↦ (ModuleCat.mono_iff_injective _).2
    (Submodule.inclusion_injective (B.restrict_totalDegree_le p hp hq hpq k))

/-- **The restriction to an upper part.** If `p` is a part of `q` which no pushforward from a
component of `q` enters from outside `p`, projecting onto the chains of `p` is a chain map from the
Bott complex of `q` to that of `p`. -/
noncomputable def chainComplexOnRestriction (hpq : ∀ C, p C → q C)
    (hup : ∀ C D, q C → p D → ¬p C → B.pushforward C D = 0) :
    B.chainComplexOn q hq hboundary hpushforward ⟶ B.chainComplexOn p hp hboundary hpushforward
    where
  f k := ModuleCat.ofHom ((restrictProj R p).restrict fun x hx ↦ by
    rw [mem_totalDegree_iff] at hx ⊢
    exact fun C ↦ restrictProj_apply_mem_restrictGrading S (hx C) hpq)
  comm' := by
    rintro _ k rfl
    ext x : 2
    refine Subtype.ext ?_
    -- As for `chainComplexOnInclusion`, `change` states the goal on the chains.
    change ((((B.chainComplexOn p hp hboundary hpushforward).d (k + 1) k).hom
        ⟨restrictProj R p x.val, _⟩) :
          (B.restrict p hp).totalDegree (restrictGrading p S) k).val =
      restrictProj R p (((B.chainComplexOn q hq hboundary hpushforward).d (k + 1) k).hom x :
          (B.restrict q hq).totalDegree (restrictGrading q S) k).val
    rw [chainComplexOn_d_apply]
    refine (B.restrict_differential_restrictProj_of_upper p hp hq hpq hup (x := x.val)
      fun C hC ↦ ?_).trans
        (congrArg _ (chainComplexOn_d_apply B q hq hboundary hpushforward k x).symm)
    exact B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property hC

/-- The restriction to an upper part projects a chain onto the chains of `p`. -/
@[simp]
theorem chainComplexOnRestriction_f_apply_coe (hpq : ∀ C, p C → q C)
    (hup : ∀ C D, q C → p D → ¬p C → B.pushforward C D = 0) (k : ℤ)
    (x : (B.restrict q hq).totalDegree (restrictGrading q S) k) :
    (((B.chainComplexOnRestriction p hp hboundary hpushforward hq hpq hup).f k).hom x :
        (B.restrict p hp).totalDegree (restrictGrading p S) k).val =
      restrictProj R p x.val := (rfl)

/-- A chain on the components of `p ⊆ q` is the projection of itself, seen as a chain on the
components of `q`. -/
theorem restrictProj_eq_self {k : ℤ} {x : ∀ C, M C}
    (hx : x ∈ (B.restrict p hp).totalDegree (restrictGrading p S) k) : restrictProj R p x = x := by
  funext C
  by_cases hC : p C
  · simp [hC]
  · simp [hC, B.apply_eq_zero_of_mem_restrict_totalDegree _ _ hx hC]

instance epi_chainComplexOnRestriction (hpq : ∀ C, p C → q C)
    (hup : ∀ C D, q C → p D → ¬p C → B.pushforward C D = 0) :
    Epi (B.chainComplexOnRestriction p hp hboundary hpushforward hq hpq hup) :=
  epi_of_epi_f _ fun k ↦ (ModuleCat.epi_iff_surjective _).2 fun x ↦
    ⟨Submodule.inclusion (B.restrict_totalDegree_le p hp hq hpq k) x, Subtype.ext <|
      (chainComplexOnRestriction_f_apply_coe ..).trans (B.restrictProj_eq_self p hp x.property)⟩

/-- **The inclusion of a lower set into the Bott complex.** If no pushforward leaves `p`, the Bott
complex of `p` is a subcomplex of the Bott complex. -/
noncomputable def chainComplexOnι (hlow : ∀ C D, p C → ¬p D → B.pushforward C D = 0) :
    B.chainComplexOn p hp hboundary hpushforward ⟶ B.chainComplex hboundary hpushforward where
  f k := ModuleCat.ofHom (Submodule.inclusion (B.restrict_totalDegree_le_totalDegree p hp k))
  comm' := by
    rintro _ k rfl
    ext x : 2
    refine Subtype.ext ?_
    -- As for `chainComplexOnInclusion`, `change` states the goal on the chains.
    change ((((B.chainComplex hboundary hpushforward).d (k + 1) k).hom
        (Submodule.inclusion (B.restrict_totalDegree_le_totalDegree p hp (k + 1)) x)) :
          B.totalDegree S k).val =
      (((B.chainComplexOn p hp hboundary hpushforward).d (k + 1) k).hom x :
          (B.restrict p hp).totalDegree (restrictGrading p S) k).val
    rw [chainComplex_d_apply]
    -- the inclusion of submodules does not change the underlying chain
    refine (B.differential_eq_restrict_differential_of_lower p hp hlow (x := x.val)
      fun C hC ↦ ?_).trans (chainComplexOn_d_apply B p hp hboundary hpushforward k x).symm
    exact B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property hC

/-- The inclusion of a lower set into the Bott complex sends a chain to the same chain. -/
@[simp]
theorem chainComplexOnι_f_apply (hlow : ∀ C D, p C → ¬p D → B.pushforward C D = 0) (k : ℤ)
    (x : (B.restrict p hp).totalDegree (restrictGrading p S) k) :
    ((B.chainComplexOnι p hp hboundary hpushforward hlow).f k).hom x =
      Submodule.inclusion (B.restrict_totalDegree_le_totalDegree p hp k) x := (rfl)

instance mono_chainComplexOnι (hlow : ∀ C D, p C → ¬p D → B.pushforward C D = 0) :
    Mono (B.chainComplexOnι p hp hboundary hpushforward hlow) :=
  mono_of_mono_f _ fun k ↦ (ModuleCat.mono_iff_injective _).2
    (Submodule.inclusion_injective (B.restrict_totalDegree_le_totalDegree p hp k))

/-- If every component is in `p`, the inclusion of the Bott complex of `p` is an isomorphism. -/
theorem isIso_chainComplexOnι_of_forall (hall : ∀ C, p C) :
    IsIso (B.chainComplexOnι p hp hboundary hpushforward fun _ D _ hD ↦ absurd (hall D) hD) := by
  have hS (k : ℤ) : (B.restrict p hp).totalDegree (restrictGrading p S) k = B.totalDegree S k :=
    Submodule.ext fun _ ↦ by simp [mem_totalDegree_iff, restrictGrading_of_pos S (hall _)]
  exact @Hom.isIso_of_components _ _ _ _ _ _ _ _ fun k ↦ (ConcreteCategory.isIso_iff_bijective _).2
    ⟨Submodule.inclusion_injective (hS k).le, fun x ↦ ⟨⟨x.val, (hS k).ge x.property⟩, rfl⟩⟩

/-- The inclusions of a lower part of a lower set and of the lower set into the Bott complex
compose to the inclusion of the lower part. -/
@[reassoc (attr := simp)]
theorem chainComplexOnInclusion_comp_chainComplexOnι (hpq : ∀ C, p C → q C)
    (hlow : ∀ C D, p C → q D → ¬p D → B.pushforward C D = 0)
    (hlowq : ∀ C D, q C → ¬q D → B.pushforward C D = 0)
    (hlowp : ∀ C D, p C → ¬p D → B.pushforward C D = 0) :
    B.chainComplexOnInclusion p hp hboundary hpushforward hq hpq hlow ≫
        B.chainComplexOnι q hq hboundary hpushforward hlowq =
      B.chainComplexOnι p hp hboundary hpushforward hlowp :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ (rfl)

section ShortComplex

variable {r : ι → Prop} [DecidablePred r]
  (hr : ∀ C E D, r C → r D → ¬r E → B.pushforward E D ∘ₗ B.pushforward C E = 0)
  (hpq : ∀ C, p C → q C) (hrq : ∀ C, r C → q C) (hpr : ∀ C, q C → (r C ↔ ¬p C))
  (hlow : ∀ C D, p C → q D → ¬p D → B.pushforward C D = 0)

omit [DecidablePred p] [DecidablePred q] [DecidablePred r] in
include hrq hpr hlow in
/-- If `q` is the disjoint union of a lower part `p` and its complement `r`, no pushforward enters
`r` from `p`. -/
theorem pushforward_eq_zero_of_compl (C D : ι) (hC : q C) (hD : r D) (hC' : ¬r C) :
    B.pushforward C D = 0 :=
  hlow C D (not_not.1 fun h ↦ hC' ((hpr C hC).2 h)) (hrq D hD) ((hpr D (hrq D hD)).1 hD)

/-- **The sequence of a lower part and its complement.** If `q` is the disjoint union of a lower
part `p` and its complement `r`, the short complex `C(p) → C(q) → C(r)` of the inclusion of the
Bott complex of `p` into that of `q` and the restriction of the latter to `r`. -/
-- This is an abbreviation so that the terms of the sequence reduce to the Bott complexes of `p`,
-- `q` and `r`, which the band sequences are composed with, and its maps compute to the inclusion
-- and the restriction, which `chainComplexOnShortComplex_shortExact` unfolds.
noncomputable abbrev chainComplexOnShortComplex : ShortComplex (ChainComplex (ModuleCat R) ℤ) :=
  ShortComplex.mk (B.chainComplexOnInclusion p hp hboundary hpushforward hq hpq hlow)
    (B.chainComplexOnRestriction r hr hboundary hpushforward hq hrq
      (B.pushforward_eq_zero_of_compl p hrq hpr hlow)) <| by
    ext k x : 3
    refine Subtype.ext (funext fun C ↦ ?_)
    -- The terms of the complexes are the total-degree pieces only after unfolding
    -- `chainComplexOn`, so `change` states the goal on the chains.
    change restrictProj R r x.val C = 0
    by_cases hC : r C
    · simp only [restrictProj_apply, hC, ite_true]
      exact B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property ((hpr C (hrq C hC)).1 hC)
    · simp [hC]

/-- The first map of the sequence of a lower part and its complement is the inclusion. -/
@[simp]
theorem chainComplexOnShortComplex_f :
    (B.chainComplexOnShortComplex p hp hboundary hpushforward hq hr hpq hrq hpr hlow).f =
      B.chainComplexOnInclusion p hp hboundary hpushforward hq hpq hlow := (rfl)

/-- The second map of the sequence of a lower part and its complement is the restriction. -/
@[simp]
theorem chainComplexOnShortComplex_g :
    (B.chainComplexOnShortComplex p hp hboundary hpushforward hq hr hpq hrq hpr hlow).g =
      B.chainComplexOnRestriction r hr hboundary hpushforward hq hrq
        (B.pushforward_eq_zero_of_compl p hrq hpr hlow) := (rfl)

/-- **The sequence of a lower part and its complement is short exact**: the chains on the
components of `q` whose projection to `r` vanishes are the chains on the components of `p`. -/
theorem chainComplexOnShortComplex_shortExact :
    (B.chainComplexOnShortComplex p hp hboundary hpushforward hq hr hpq hrq hpr hlow).ShortExact
    := by
  refine shortExact_of_degreewise_shortExact _ fun k ↦ ?_
  refine .mk' ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    fun (x : (B.restrict q hq).totalDegree (restrictGrading q S) k) ↦ ⟨fun hx ↦ ?_, ?_⟩)
    ((ModuleCat.mono_iff_injective _).2
      (Submodule.inclusion_injective (B.restrict_totalDegree_le p hp hq hpq k)))
    (by
      -- Instance search does not see the second map of the sequence as the restriction without
      -- unfolding `chainComplexOnShortComplex`, so it is unfolded by `dsimp`.
      have : Epi (B.chainComplexOnShortComplex p hp hboundary hpushforward hq hr hpq hrq hpr
          hlow).g := by
        dsimp only [chainComplexOnShortComplex]
        infer_instance
      exact inferInstanceAs (Epi ((B.chainComplexOnShortComplex p hp hboundary hpushforward hq hr
        hpq hrq hpr hlow).g.f k)))
  · -- A chain on `q` with vanishing projection to `r` is a chain on `p`.
    have hx' : ∀ C, ¬p C → x.val C = 0 := fun C hC ↦ by
      by_cases hqC : q C
      · have h := congrFun (congrArg Subtype.val hx) C
        -- `hx` states that the projection of `x` to the chains of `r` vanishes.
        change restrictProj R r x.val C = 0 at h
        simpa only [restrictProj_apply, (hpr C hqC).2 hC, ite_true] using h
      · exact B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property hqC
    refine ⟨⟨x.val, (mem_totalDegree_iff _ _).2 fun C ↦ ?_⟩, rfl⟩
    by_cases hC : p C
    · rw [restrictGrading_of_pos S hC]
      have := (mem_totalDegree_iff _ _).1 x.property C
      rwa [restrictGrading_of_pos S (hpq C hC)] at this
    · simp [restrictGrading_of_neg S hC, hx' C hC]
  · rintro ⟨y, rfl⟩
    exact ShortComplex.moduleCat_zero_apply _ y

include hpq hrq hpr in
/-- **The Bott differential of a cycle of the complement.** Let `q` be the disjoint union of a
lower part `p` and its complement `r`, and let `x` be a chain on the components of `r` whose Bott
differential in `r` vanishes. Then the Bott differential of `x` in `q` is the part on `p` of its
Bott differential: the correspondences from the components of `r` to those of `p`. -/
theorem restrict_differential_eq_restrictProj_differential {x : ∀ C, M C}
    (hx : ∀ C, ¬r C → x C = 0) (hdx : (B.restrict r hr).differential x = 0) :
    (B.restrict q hq).differential x = restrictProj R p (B.differential x) := by
  funext D
  rw [restrict_differential_apply, restrictProj_apply]
  by_cases hD : p D
  · -- On a component of `p` the chain vanishes, and only the correspondences out of `r` remain.
    have hxD : x D = 0 := hx D fun h ↦ (hpr D (hpq D hD)).1 h hD
    simp only [hD, ite_true]
    rw [differential_apply, hxD, map_zero, smul_zero, zero_add, zero_add]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hC : r C
    · simp [hrq C hC, hpq D hD]
    · simp [hx C hC]
  · simp only [hD, ite_false]
    by_cases hqD : q D
    · -- On a component of `r` this is the Bott differential in `r`, which vanishes.
      have hrD : r D := (hpr D hqD).2 hD
      refine Eq.trans ?_ (congrFun hdx D)
      rw [restrict_differential_apply]
      congr 1
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      by_cases hC : r C
      · simp [hC, hrD, hrq C hC, hqD]
      · simp [hx C hC]
    · simp [hx D fun h ↦ hqD (hrq D h), hqD]

omit [DecidablePred q] in
include hq hpq hrq hpr hlow in
/-- The part on the lower part `p` of the Bott differential of a cycle of the complement `r` is a
cycle of `p`. -/
theorem restrict_differential_restrictProj_differential_eq_zero {x : ∀ C, M C}
    (hx : ∀ C, ¬r C → x C = 0) (hdx : (B.restrict r hr).differential x = 0) :
    (B.restrict p hp).differential (restrictProj R p (B.differential x)) = 0 := by
  classical
  rw [← B.restrict_differential_eq_of_lower p hp hq hpq hlow fun C hC ↦ by simp [hC],
    ← B.restrict_differential_eq_restrictProj_differential p hq hr hpq hrq hpr hx hdx]
  exact (B.restrict q hq).differential_differential x

/-- **The connecting map of a lower part and its complement.** Let `q` be the disjoint union of a
lower part `p` and its complement `r`. The connecting map `H_(k+1)(C(r)) → H_k(C(p))` of the short
exact sequence `C(p) → C(q) → C(r)` sends the class of a cycle `x` of `r` to the class of the part
on `p` of its Bott differential, that is of the chain `∑_C F_CD (x C)` on the components `D` of
`p`, summed over the components `C` of `r`. The cycle `z'` of `p` is given with this chain as
underlying chain. -/
theorem chainComplexOnShortComplex_δ_homologyπ (k : ℤ)
    (z : (B.chainComplexOn r hr hboundary hpushforward).cycles (k + 1))
    (z' : (B.chainComplexOn p hp hboundary hpushforward).cycles k)
    (hz' : (((B.chainComplexOn p hp hboundary hpushforward).iCycles k).hom z' :
        (B.restrict p hp).totalDegree (restrictGrading p S) k).val =
      restrictProj R p (B.differential
        (((B.chainComplexOn r hr hboundary hpushforward).iCycles (k + 1)).hom z :
          (B.restrict r hr).totalDegree (restrictGrading r S) (k + 1)).val)) :
    ((B.chainComplexOnShortComplex_shortExact p hp hboundary hpushforward hq hr hpq hrq hpr
        hlow).δ (k + 1) k (by simp)).hom
        (((B.chainComplexOn r hr hboundary hpushforward).homologyπ (k + 1)).hom z) =
      ((B.chainComplexOn p hp hboundary hpushforward).homologyπ k).hom z' := by
  -- the underlying cycle of `z`, a chain on the components of `r`
  set x : (B.restrict r hr).totalDegree (restrictGrading r S) (k + 1) :=
    ((B.chainComplexOn r hr hboundary hpushforward).iCycles (k + 1)).hom z
  have hxr : ∀ C, ¬r C → x.val C = 0 := fun C hC ↦
    B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property hC
  have hdx : (B.restrict r hr).differential x.val = 0 := by
    rw [← chainComplexOn_d_apply]
    exact congrArg Subtype.val (HomologicalComplex.moduleCat_d_iCycles_apply _ _ _ z)
  -- the lift of `x` to the chains of `q`
  refine (B.chainComplexOnShortComplex_shortExact p hp hboundary hpushforward hq hr hpq hrq hpr
    hlow).moduleCat_δ_homologyπ (k + 1) k (by simp) z
      (Submodule.inclusion (B.restrict_totalDegree_le r hr hq hrq (k + 1)) x)
      (Subtype.ext ?_) z' (Subtype.ext ?_)
  · -- `x` is its own projection to `r`
    exact B.restrictProj_eq_self r hr x.property
  · -- the differential of the lift is the part on `p` of the Bott differential of `x`
    refine hz'.trans ?_
    rw [← B.restrict_differential_eq_restrictProj_differential p hq hr hpq hrq hpr hxr hdx]
    exact (chainComplexOn_d_apply B q hq hboundary hpushforward k
      (Submodule.inclusion (B.restrict_totalDegree_le r hr hq hrq (k + 1)) x)).symm

end ShortComplex

end Restrict

/-! ### Chains on a single component -/

section SingleComponent

variable {S : ∀ C, ℤ → Submodule R (M C)} [DecidableEq ι]

/-- **The chains of total degree `m` on a single component** `C` are, by evaluation at `C`, the
chains of degree `j = m - λ_C` on `C`. The evaluation is multiplied by a sign `u`. -/
noncomputable def componentTotalDegreeEquiv (B : BottChainData R ι M) (C : ι) (u : ℤˣ) {m j : ℤ}
    (h : m - B.rank C = j) : B.totalDegree (restrictGrading (· = C) S) m ≃ₗ[R] S C j where
  toFun x := ⟨u • x.val C, by
    have := ((B.mem_totalDegree_restrictGrading_eq_iff C).1 x.property).1
    rw [h] at this
    rw [Units.smul_def]
    exact zsmul_mem this _⟩
  invFun y := ⟨Pi.single C (u • y.val), (B.mem_totalDegree_restrictGrading_eq_iff C).2
    ⟨by rw [Pi.single_eq_same, h, Units.smul_def]; exact zsmul_mem y.property _,
      fun _ hD ↦ Pi.single_eq_of_ne hD _⟩⟩
  map_add' x y := Subtype.ext (smul_add u (x.val C) (y.val C))
  map_smul' r x := Subtype.ext (smul_comm u r (x.val C))
  left_inv x := Subtype.ext <| funext fun D ↦ by
    by_cases hD : D = C
    · subst hD
      simp [smul_smul]
    · simp [Pi.single_eq_of_ne hD,
        ((B.mem_totalDegree_restrictGrading_eq_iff C).1 x.property).2 D hD]
  right_inv y := Subtype.ext (by simp [smul_smul])

@[simp]
theorem componentTotalDegreeEquiv_apply_coe (B : BottChainData R ι M) (C : ι) (u : ℤˣ) {m j : ℤ}
    (h : m - B.rank C = j) (x : B.totalDegree (restrictGrading (· = C) S) m) :
    (B.componentTotalDegreeEquiv C u h x : M C) = u • x.val C :=
  (rfl)

variable (p : ι → Prop) [DecidablePred p]

/-- **The chains of a single component.** If `p` holds exactly at the component `C`, the chains of
total degree `n` on the components of `p` are, by evaluation at `C`, the chains of degree
`j = n - λ_C` on `C` (`TauCeti.BottChainData.componentTotalDegreeEquiv`). -/
noncomputable def restrictTotalDegreeEquiv
    (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0) {C : ι}
    (hC : ∀ D, p D ↔ D = C) {n j : ℤ} (hn : n - B.rank C = j) :
    (B.restrict p hp).totalDegree (restrictGrading p S) n ≃ₗ[R] S C j :=
  LinearEquiv.ofEq _ _ (by
      ext x
      simp only [mem_totalDegree_iff, restrict_rank]
      refine forall_congr' fun D ↦ ?_
      by_cases hD : D = C
      · rw [restrictGrading_of_pos _ ((hC D).2 hD), restrictGrading_of_pos (p := (· = C)) _ hD]
      · rw [restrictGrading_of_neg _ (mt (hC D).1 hD),
          restrictGrading_of_neg (p := (· = C)) _ hD]) ≪≫ₗ
    B.componentTotalDegreeEquiv C 1 hn

@[simp]
theorem restrictTotalDegreeEquiv_apply_coe
    (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0) {C : ι}
    (hC : ∀ D, p D ↔ D = C) {n j : ℤ} (hn : n - B.rank C = j)
    (x : (B.restrict p hp).totalDegree (restrictGrading p S) n) :
    (B.restrictTotalDegreeEquiv p hp hC hn x : M C) = x.val C := by
  simp [restrictTotalDegreeEquiv]

@[simp]
theorem restrictTotalDegreeEquiv_symm_apply_coe
    (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0) {C : ι}
    (hC : ∀ D, p D ↔ D = C) {n j : ℤ} (hn : n - B.rank C = j) (y : S C j) :
    ((B.restrictTotalDegreeEquiv p hp hC hn).symm y).val = Pi.single C (y : M C) := by
  -- The inverse of the evaluation at `C` is `Pi.single C ((1 : ℤˣ) • ·)` by definition.
  change Pi.single C ((1 : ℤˣ) • (y : M C)) = _
  rw [one_smul]

end SingleComponent

end BottChainData

end TauCeti
