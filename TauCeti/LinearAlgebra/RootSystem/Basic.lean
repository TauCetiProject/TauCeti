/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FinCases

/-!
# Basic facts about root systems

Elementary consequences of the definition of a root pairing or root system that need no further
theory.

## Main definitions

* `RootPairing.corootKer`: the central kernel `⨅ i, LinearMap.ker (P.coroot' i)` of a root
  pairing.

## Main results

* `RootPairing.nonempty_of_isRootSystem`: a root system on a nontrivial module has a root.
* `RootPairing.finite_weight_of_isRootSystem`: the weight module of a finite root system is finitely
  generated.
* `RootPairing.not_isOfFinAddOrder_root`: in characteristic zero, a root has infinite additive
  order.
* `RootPairing.ne_of_pairing_eq_neg_one`: roots with `⟨αᵢ, αⱼ^∨⟩ = -1` are distinct when `3 ≠ 0`.
* `RootPairing.abs_map_coroot_le` and `RootPairing.forall_abs_map_coroot_le_iff`: an upper bound for
  the values of an additive map on all coroots bounds their absolute values.
* `RootPairing.eq_reflectionPerm_self_of_equiv_fin_two`: if there are exactly two roots, they are
  opposite.
* `RootPairing.reflection_apply_eq_self_of_mem_corootKer`: every root reflection fixes `P.corootKer`
  pointwise.
* `RootPairing.toLinearMap_coreflection_of_mem_corootKer`: every coreflection preserves the
  pairing with an element of `P.corootKer`.
* `RootPairing.reflection_apply_eq_self_iff`: when `2` is not a zero divisor, a root reflection
  fixes a weight exactly when its coroot vanishes on it.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- A root system on a nontrivial module has a root. -/
lemma nonempty_of_isRootSystem [Nontrivial M] (P : RootPairing ι R M N) [P.IsRootSystem] :
    Nonempty ι := by
  by_contra! h
  have hspan := IsRootSystem.span_root_eq_top (P := P)
  rw [Set.range_eq_empty, Submodule.span_empty] at hspan
  exact bot_ne_top hspan

/-- On a finite root system, the weight module is finitely generated because it is spanned by the
finite set of roots. -/
theorem finite_weight_of_isRootSystem (P : RootPairing ι R M N) [Finite ι] [P.IsRootSystem] :
    Module.Finite R M :=
  Module.finite_def.mpr
    (IsRootSystem.span_root_eq_top (P := P) ▸ Submodule.fg_span (Set.finite_range P.root))

/-- **A root has infinite additive order** in characteristic zero: `n • α = 0` pairs with `α^∨`
to `2 n = 0`. -/
theorem not_isOfFinAddOrder_root [CharZero R] (P : RootPairing ι R M N) (i : ι) :
    ¬IsOfFinAddOrder (P.root i) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, hnα⟩
  have h := congrArg (P.coroot' i) hnα
  simp only [map_nsmul, root_coroot'_eq_pairing, pairing_same, map_zero, nsmul_eq_mul] at h
  have h' : ((n * 2 : ℕ) : R) = 0 := by exact_mod_cast h
  rw [Nat.cast_eq_zero] at h'
  omega

/-- **Roots with pairing `-1` are distinct**: a root pairs to `2` with its own coroot, and
`2 ≠ -1` when `3 ≠ 0`. -/
theorem ne_of_pairing_eq_neg_one [NeZero (3 : R)] {P : RootPairing ι R M N} {i j : ι}
    (h : P.pairing i j = -1) : i ≠ j := by
  rintro rfl
  rw [pairing_same] at h
  exact NeZero.ne (3 : R) (by linear_combination h)

section AbsCoroot

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  (P : RootPairing ι R M N) (f : N →+ G) {c : G}

/-- An upper bound for the values of an additive map on all coroots is a bound for their absolute
values, since the negative of a coroot is a coroot. -/
theorem abs_map_coroot_le (h : ∀ i, f (P.coroot i) ≤ c) (i : ι) : |f (P.coroot i)| ≤ c := by
  obtain ⟨j, hj⟩ := P.neg_coroot_mem i
  have h' := h j
  rw [hj, map_neg] at h'
  exact abs_le.mpr ⟨neg_le.mp h', h i⟩

/-- If an additive map takes its largest value on the coroots at `i₀`, then this value decides
whether a bound for the absolute values on all coroots holds. -/
theorem forall_abs_map_coroot_le_iff {i₀ : ι} (h₀ : ∀ i, f (P.coroot i) ≤ f (P.coroot i₀)) :
    (∀ i, |f (P.coroot i)| ≤ c) ↔ f (P.coroot i₀) ≤ c :=
  ⟨fun h ↦ (le_abs_self _).trans (h i₀), fun h ↦ P.abs_map_coroot_le f fun i ↦ (h₀ i).trans h⟩

end AbsCoroot

section CorootKer

variable (P : RootPairing ι R M N)

/-- If a root pairing over a domain with `2 ≠ 0` has exactly two roots, they are opposite. -/
theorem eq_reflectionPerm_self_of_equiv_fin_two [NeZero (2 : R)] [IsDomain R] (s : Fin 2 ≃ ι) :
    s 0 = P.reflectionPerm (s 1) (s 1) := by
  obtain ⟨j, hj⟩ := s.surjective (P.reflectionPerm (s 1) (s 1))
  fin_cases j
  · exact hj
  · let _ := P.indexNeg
    exact (P.ne_neg (s 1) hj).elim

/-- The **central kernel** of a root pairing: the common kernel of all coroot functionals
`P.coroot' i`. -/
def corootKer : Submodule R M :=
  ⨅ i, LinearMap.ker (P.coroot' i)

/-- The defining equation of `RootPairing.corootKer` as an infimum of kernels. -/
theorem corootKer_def : P.corootKer = ⨅ i, LinearMap.ker (P.coroot' i) :=
  (rfl)

variable {P} in
/-- Membership in the central kernel means vanishing under every coroot functional. -/
@[simp]
theorem mem_corootKer {x : M} : x ∈ P.corootKer ↔ ∀ i, P.coroot' i x = 0 := by
  simp [corootKer_def]

variable {P}

/-- Every root reflection fixes `P.corootKer` pointwise. -/
theorem reflection_apply_eq_self_of_mem_corootKer {x : M} (hx : x ∈ P.corootKer) (i : ι) :
    P.reflection i x = x := by
  rw [reflection_apply, mem_corootKer.mp hx i, zero_smul, sub_zero]

/-- Every coreflection preserves the pairing with an element of `P.corootKer`. -/
theorem toLinearMap_coreflection_of_mem_corootKer {x : M} (hx : x ∈ P.corootKer) (i : ι)
    (y : N) : P.toLinearMap x (P.coreflection i y) = P.toLinearMap x y := by
  have h := mem_corootKer.mp hx i
  rw [coroot', LinearMap.flip_apply] at h
  rw [coreflection_apply, map_sub, map_smul, h, smul_zero, sub_zero]

end CorootKer

variable {P : RootPairing ι R M N}

/-- **A root reflection fixes a weight exactly when its coroot vanishes on it.** The vanishing is
in general stronger than the fixed-point condition, which says only that `⟨x, α^∨⟩ • α = 0`; the
two agree when `2` is not a zero divisor, as pairing with `α^∨` gives `2 ⟨x, α^∨⟩ = 0`. -/
theorem reflection_apply_eq_self_iff [NeZero (2 : R)] [NoZeroDivisors R] {i : ι} {x : M} :
    P.reflection i x = x ↔ P.coroot' i x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [reflection_apply, h, zero_smul, sub_zero]⟩
  rw [reflection_apply, sub_eq_self] at h
  have h2 := congrArg (P.coroot' i) h
  rw [map_smul, map_zero, root_coroot'_eq_pairing, pairing_same, smul_eq_mul,
    mul_eq_zero] at h2
  exact h2.resolve_right two_ne_zero

end RootPairing
