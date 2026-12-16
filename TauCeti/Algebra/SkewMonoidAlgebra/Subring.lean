/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Algebra.SkewMonoidAlgebra.Basic

/-!
# Skew subrings of a skew monoid algebra

Let a monoid `G` act on a ring `k` by ring endomorphisms, let `H` be a submonoid of `G` and `A`
a subring of `k` stable under `H`. The elements of `SkewMonoidAlgebra k G` supported in `H`
with all coefficients in `A` form a subring `SkewMonoidAlgebra.skewSubring A H hA`, the copy of
`A ⋊ H` inside `k ⋊ G`: the twisted product `single g a * single h b = single (g * h) (a * g • b)`
stays in it because `g • b ∈ A` for `g ∈ H`.

For difference operators with rational coefficients this cuts out the operators built from a
prescribed group of affine substitutions with coefficients in a prescribed localization of the
polynomial ring, such as the operators with denominators products of reflection equations.
-/

public section

namespace SkewMonoidAlgebra

variable {k G : Type*} [Ring k] [Monoid G] [MulSemiringAction G k]

omit [MulSemiringAction G k] in
/-- The element `single g a` with `g ∈ H` and `a ∈ A` is supported in `H` with all coefficients
in `A`. -/
private theorem single_mem_skewSubring_carrier {A : Subring k} {H : Submonoid G} {g : G} {a : k}
    (hg : g ∈ H) (ha : a ∈ A) :
    (∀ g', (single g a).coeff g' ∈ A) ∧ ∀ g', (single g a).coeff g' ≠ 0 → g' ∈ H := by
  classical
  refine ⟨fun g' ↦ ?_, fun g' hg' ↦ ?_⟩
  · rw [coeff_single_apply]
    split_ifs
    exacts [ha, A.zero_mem]
  · rw [coeff_single_apply] at hg'
    split_ifs at hg' with h
    · exact h ▸ hg
    · exact absurd rfl hg'

/-- The elements of `SkewMonoidAlgebra k G` supported in the submonoid `H` with all coefficients
in the subring `A`, for `A` stable under `H`: the copy of `A ⋊ H` inside `k ⋊ G`. -/
def skewSubring (A : Subring k) (H : Submonoid G) (hA : ∀ g ∈ H, ∀ a ∈ A, g • a ∈ A) :
    Subring (SkewMonoidAlgebra k G) where
  carrier := {D | (∀ g, D.coeff g ∈ A) ∧ ∀ g, D.coeff g ≠ 0 → g ∈ H}
  mul_mem' {D D'} hD hD' := by
    classical
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun g hg ↦ sum_mem fun h _ ↦ ?_
      dsimp only
      split_ifs
      · exact A.mul_mem (hD.1 g) (hA g (hD.2 g (Finsupp.mem_support_iff.1 hg)) _ (hD'.1 h))
      · exact A.zero_mem
    · by_contra hxH
      refine hx ?_
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun g hg ↦ Finset.sum_eq_zero fun h hh ↦ ite_eq_right_iff.2 ?_
      rintro rfl
      exact (hxH (H.mul_mem (hD.2 g (Finsupp.mem_support_iff.1 hg))
        (hD'.2 h (Finsupp.mem_support_iff.1 hh)))).elim
  one_mem' := by
    rw [one_def]
    exact single_mem_skewSubring_carrier H.one_mem A.one_mem
  add_mem' {D D'} hD hD' := by
    refine ⟨fun g ↦ ?_, fun g hg ↦ ?_⟩
    · rw [coeff_add, Finsupp.add_apply]
      exact A.add_mem (hD.1 g) (hD'.1 g)
    · rw [coeff_add, Finsupp.add_apply] at hg
      by_contra hgH
      rw [not_imp_comm.1 (hD.2 g) hgH, not_imp_comm.1 (hD'.2 g) hgH, add_zero] at hg
      exact hg rfl
  zero_mem' := ⟨fun _ ↦ A.zero_mem, fun _ hg ↦ absurd rfl hg⟩
  neg_mem' {D} hD := by
    refine ⟨fun g ↦ ?_, fun g hg ↦ hD.2 g ?_⟩
    · rw [coeff_neg, Finsupp.neg_apply]
      exact A.neg_mem (hD.1 g)
    · rwa [coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hg

variable {A : Subring k} {H : Submonoid G} {hA : ∀ g ∈ H, ∀ a ∈ A, g • a ∈ A}

/-- An element lies in the skew subring of `A` and `H` exactly when all its coefficients lie in
`A` and it is supported in `H`. -/
@[simp]
theorem mem_skewSubring {D : SkewMonoidAlgebra k G} :
    D ∈ skewSubring A H hA ↔ (∀ g, D.coeff g ∈ A) ∧ ∀ g, D.coeff g ≠ 0 → g ∈ H :=
  Iff.rfl

/-- The element `single g a` with `g ∈ H` and `a ∈ A` lies in the skew subring of `A` and `H`. -/
theorem single_mem_skewSubring {g : G} {a : k} (hg : g ∈ H) (ha : a ∈ A) :
    single g a ∈ skewSubring A H hA :=
  single_mem_skewSubring_carrier hg ha

/-- The skew subring is monotone in the coefficient ring and in the submonoid. -/
theorem skewSubring_mono {A' : Subring k} {H' : Submonoid G}
    {hA' : ∀ g ∈ H', ∀ a ∈ A', g • a ∈ A'} (hAA' : A ≤ A') (hHH' : H ≤ H') :
    skewSubring A H hA ≤ skewSubring A' H' hA' :=
  fun _ hD ↦ ⟨fun g ↦ hAA' (hD.1 g), fun g hg ↦ hHH' (hD.2 g hg)⟩

end SkewMonoidAlgebra
