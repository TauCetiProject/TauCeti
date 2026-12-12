/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Acyclic
public import TauCeti.CategoryTheory.GrothendieckGroup.Exact

/-!
# Euler cancellation in exact categories

An acyclic complex in an exact category is spliced from conflations
`Zⁿ ↣ Kⁿ ↠ Zⁿ⁺¹`. For every conflation-additive invariant, its alternating sum over a finite
interval telescopes to the two endpoint cycle values. If the complex vanishes outside a finite
set of degrees, both endpoint cycles vanish and the Euler sum is zero.

This gives the finite-exact-sequence formula without requiring kernels or cokernels outside the
chosen conflations, or an ambient abelian category. The finite support is explicit. In particular,
the result applies to exact Grothendieck classes and to invariants valued in Laurent polynomials.

## Main results

* `TauCeti.ExactK0.AdditiveInvariant.finiteEulerSum_Icc_eq_endpoints`: the telescoping formula
  for specified acyclicity data.
* `TauCeti.ExactK0.AdditiveInvariant.finiteEulerSum_eq_zero_of_acyclic`: Euler cancellation over
  any finite set containing the support of an acyclic complex.
* `TauCeti.ExactK0.sum_negOnePow_of_X_eq_zero_of_acyclic`: the identity in exact `K₀`.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1–69,
  Definition 10.1, for acyclic complexes spliced from conflations.
* Charles A. Weibel, *The K-book*, Chapter II, Proposition 7.5, for the alternating-class
  argument in an exact category.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C} {K : CochainComplex C ℤ}

namespace ExactK0.AdditiveInvariant

variable {G : Type*} [AddCommGroup G] (v : ExactK0.AdditiveInvariant E G)

/-- The alternating sum over an interval of a complex spliced from conflations is the sum of
the signed values on its endpoint cycles. No vanishing assumption is needed. -/
theorem finiteEulerSum_Icc_eq_endpoints (h : E.AcyclicData K) (a b : ℤ) (hab : a ≤ b) :
    v.finiteEulerSum K.X (Finset.Icc a b) =
      (a.negOnePow : ℤ) • v.obj (h.Z a) + (b.negOnePow : ℤ) • v.obj (h.Z (b + 1)) := by
  rw [finiteEulerSum_def]
  calc
    _ = ∑ n ∈ Finset.Icc a b,
        ((n.negOnePow : ℤ) • v.obj (h.Z n) +
          (n.negOnePow : ℤ) • v.obj (h.Z (n + 1))) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [v.map_conflation (h.conflation n), smul_add]
    _ = _ := sum_Icc_negOnePow_smul_add (fun n ↦ v.obj (h.Z n)) a b hab

/-- A bounded acyclic complex has zero Euler sum for every conflation-additive invariant.
The finite summation set need not be an interval, and may be empty. -/
theorem finiteEulerSum_eq_zero_of_acyclic (hK : E.acyclic K) {s : Finset ℤ}
    (hs : ∀ n, n ∉ s → IsZero (K.X n)) : v.finiteEulerSum K.X s = 0 := by
  classical
  obtain ⟨h⟩ := (E.acyclic_iff K).1 hK
  obtain ⟨a, ha⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  by_cases hab : a ≤ b
  · have hleft : IsZero (h.Z a) := by
      have hz := IsZero.of_epi (h.p (a - 1)) (hs (a - 1) (by
        intro hn
        have := ha hn
        omega))
      simpa using hz
    have hright : IsZero (h.Z (b + 1)) :=
      IsZero.of_mono (h.i (b + 1)) (hs (b + 1) (by
        intro hn
        have := hb hn
        omega))
    have hinterval : ∀ n, n ∉ Finset.Icc a b → IsZero (K.X n) := fun n hn ↦
      hs n (fun hns ↦ hn (Finset.mem_Icc.2 ⟨ha hns, hb hns⟩))
    rw [v.finiteEulerSum_eq_of_isZero K.X hs hinterval,
      v.finiteEulerSum_Icc_eq_endpoints h a b hab]
    simp [v.obj_eq_zero_of_isZero hleft, v.obj_eq_zero_of_isZero hright]
  · have hempty : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro n hn
      exact hab (le_trans (ha hn) (hb hn))
    simp [hempty]

end ExactK0.AdditiveInvariant

namespace ExactK0

variable [EssentiallySmall.{w} C]

/-- The alternating sum of the classes of a bounded acyclic complex is zero in exact `K₀`.
This applies to a finite exact sequence spliced from conflations of any exact structure. -/
theorem sum_negOnePow_of_X_eq_zero_of_acyclic (hK : E.acyclic K) {s : Finset ℤ}
    (hs : ∀ n, n ∉ s → IsZero (K.X n)) :
    ∑ n ∈ s, (n.negOnePow : ℤ) • (of (K.X n) : ExactK0.{w} E) = 0 := by
  let v : AdditiveInvariant E (ExactK0.{w} E) :=
    { obj := of
      map_conflation := fun _ hS ↦ of_conflation hS }
  have hv := v.finiteEulerSum_eq_zero_of_acyclic hK hs
  rw [AdditiveInvariant.finiteEulerSum_def] at hv
  exact hv

end ExactK0

end TauCeti
