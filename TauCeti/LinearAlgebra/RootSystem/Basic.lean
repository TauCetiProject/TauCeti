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

* `RootPairing.injective_coroot'_comp`: for a finite root pairing, the coroots stay distinct on a
  submodule without additive torsion containing all the roots.
* `RootPairing.injective_coroot'_comp_of_surjective`: the coroots remain distinct after composition
  with a surjective linear map.
* `RootPairing.nonempty_of_isRootSystem`: a root system on a nontrivial module has a root.
* `RootPairing.finite_weight_of_isRootSystem`: the weight module of a finite root system is finitely
  generated.
* `RootPairing.not_isOfFinAddOrder_root`: in characteristic zero, a root has infinite additive
  order.
* `RootPairing.option_elim_ofAdd_root_injective`: zero and the roots are pairwise distinct, stated
  for characters in multiplicative notation.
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

open Function Module Set in
/-- For a finite root pairing, the coroots remain distinct after restriction along an injective
linear map from a module without additive torsion whose image contains all the roots. -/
theorem injective_coroot'_comp {M' : Type*} [AddCommGroup M'] [Module R M'] [Finite ι]
    [HasUniqueDiv M'] (P : RootPairing ι R M N) (f : M' →ₗ[R] M) (hf : Injective f)
    (hroot : ∀ i, P.root i ∈ LinearMap.range f) :
    Injective fun i ↦ P.coroot' i ∘ₗ f := by
  choose root h using fun i ↦ LinearMap.mem_range.mp (hroot i)
  intro i j hij
  -- If two of them agree, then the corresponding lifted roots are equal, since the reflections
  -- permute the finite set of lifts.
  have two (k : ι) : (P.coroot' k ∘ₗ f) (root k) = 2 := by simp [h]
  have maps (k : ι) : MapsTo (preReflection (root k) (P.coroot' k ∘ₗ f)) (range root)
      (range root) := by
    rintro _ ⟨l, rfl⟩
    exact ⟨P.reflectionPerm k l, hf (by simp [h, preReflection_apply, reflection_apply])⟩
  have hroot : root i = root j :=
    eq_of_mapsTo_reflection_of_mem (finite_range root) (two i) (two j)
      ((LinearMap.congr_fun hij _).symm.trans (two i)) ((LinearMap.congr_fun hij _).trans (two j))
      (maps i) (maps j) (mem_range_self j)
  exact P.root.injective (by rw [← h, ← h, hroot])

open Function in
/-- The coroots of a root pairing remain distinct after composition with a surjective linear map.
For injective maps see `RootPairing.injective_coroot'_comp`. -/
theorem injective_coroot'_comp_of_surjective {M' : Type*} [AddCommGroup M'] [Module R M']
    (P : RootPairing ι R M N) (f : M' →ₗ[R] M) (hf : Surjective f) :
    Injective fun i ↦ P.coroot' i ∘ₗ f := fun _ _ h ↦
  P.coroot.injective <| P.flip.toPerfPair.injective <| LinearMap.ext <| hf.forall.mpr fun x ↦ by
    simpa using LinearMap.congr_fun h x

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

/-- **Zero and the roots are pairwise distinct** if `2 ≠ 0`. They are indexed together by `Option ι`
and written multiplicatively, as characters of a torus are. -/
theorem option_elim_ofAdd_root_injective [NeZero (2 : R)] (P : RootPairing ι R M N) :
    Function.Injective fun o : Option ι ↦
      o.elim (1 : Multiplicative M) fun i ↦ .ofAdd (P.root i) :=
  Option.injective_iff.mpr ⟨Multiplicative.ofAdd.injective.comp P.root.injective, by
    rintro ⟨i, hi⟩
    exact P.ne_zero i (ofAdd_eq_one.mp hi)⟩

/-- **Roots with pairing `-1` are distinct**: a root pairs to `2` with its own coroot, and
`2 ≠ -1` when `3 ≠ 0`. -/
theorem ne_of_pairing_eq_neg_one [NeZero (3 : R)] {P : RootPairing ι R M N} {i j : ι}
    (h : P.pairing i j = -1) : i ≠ j := by
  rintro rfl
  rw [pairing_same] at h
  exact NeZero.ne (3 : R) (by linear_combination h)

section AbsCoroot

variable {G : Type*} [AddGroup G] [Lattice G] (P : RootPairing ι R M N) (f : N →+ G) {c : G}

/-- An upper bound for the values of an additive map on all coroots is a bound for their absolute
values, since the negative of a coroot is a coroot. -/
theorem abs_map_coroot_le (h : ∀ i, f (P.coroot i) ≤ c) (i : ι) : |f (P.coroot i)| ≤ c := by
  obtain ⟨j, hj⟩ := P.neg_coroot_mem i
  have h' := h j
  rw [hj, map_neg] at h'
  exact abs_le'.mpr ⟨h i, h'⟩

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
