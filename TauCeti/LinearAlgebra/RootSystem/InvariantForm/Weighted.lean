/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
public import Mathlib.LinearAlgebra.RootSystem.RootPositive

/-!
# Weighted root forms

Let `P` be a finite root pairing over `R`, with weight module `M`, and let `c` assign an element
`c β` of `R` to each root `β`. This file studies the symmetric bilinear form

`(x, y) = ∑_β c_β ⟨x, β^∨⟩ ⟨y, β^∨⟩`

on `M`. For `c = 1` it is the canonical form `RootPairing.RootForm`. If `c` is invariant under the
reflections of `P`, then so is the form. If moreover `R` is an ordered ring and all `c_β` are
positive, then the form is a positive semidefinite invariant form. It can be degenerate: it vanishes
on the weights which are orthogonal to all coroots.

## Main definitions

* `RootPairing.weightedRootForm`: the form above.
* `RootPairing.weightedInvariantForm`: the form as an invariant form, for positive weights `c`
  which are invariant under the reflections.

## Main results

* `RootPairing.weightedRootForm_one`: for `c = 1` the form is the canonical form.
* `RootPairing.weightedRootForm_reflection_reflection_apply`: the invariance under reflections.
* `RootPairing.weightedRootForm_self_nonneg`: the form is positive semidefinite for `c ≥ 0`.
-/

public section

noncomputable section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι] (P : RootPairing ι R M N)

/-- The **weighted root form** `(x, y) = ∑_β c_β ⟨x, β^∨⟩ ⟨y, β^∨⟩` on the weight module of a finite
root pairing, for a family `c` of coefficients indexed by the roots. -/
def weightedRootForm (c : ι → R) : LinearMap.BilinForm R M :=
  ∑ i, c i • (P.coroot' i).smulRight (P.coroot' i)

theorem weightedRootForm_apply_apply (c : ι → R) (x y : M) :
    P.weightedRootForm c x y = ∑ i, c i * (P.coroot' i x * P.coroot' i y) := by
  simp [weightedRootForm]

/-- The weighted root form with all coefficients `1` is the canonical form. -/
@[simp]
theorem weightedRootForm_one : P.weightedRootForm 1 = P.RootForm :=
  LinearMap.ext₂ fun x y ↦ by simp [weightedRootForm_apply_apply, rootForm_apply_apply]

theorem weightedRootForm_isSymm (c : ι → R) : (P.weightedRootForm c).IsSymm :=
  LinearMap.isSymm_def.mpr fun x y ↦ by
    rw [RingHom.id_apply, weightedRootForm_apply_apply, weightedRootForm_apply_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (P.coroot' i x)]

/-- The weighted root form is invariant under the reflections, if its coefficients are. -/
theorem weightedRootForm_reflection_reflection_apply {c : ι → R}
    (hc : ∀ i j, c (P.reflectionPerm i j) = c j) (i : ι) (x y : M) :
    P.weightedRootForm c (P.reflection i x) (P.reflection i y) = P.weightedRootForm c x y := by
  simp only [weightedRootForm_apply_apply, coroot'_reflection]
  exact Fintype.sum_equiv (P.reflectionPerm i) _ _ fun j ↦ by rw [hc]

variable [LinearOrder R] [IsStrictOrderedRing R] {c : ι → R}

/-- The weighted root form with nonnegative coefficients is positive semidefinite. -/
theorem weightedRootForm_self_nonneg (hc : ∀ i, 0 ≤ c i) (x : M) :
    0 ≤ P.weightedRootForm c x x := by
  rw [weightedRootForm_apply_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (mul_self_nonneg _)

/-- The weighted root form as an invariant form, for positive coefficients which are invariant under
the reflections. -/
def weightedInvariantForm (hc : ∀ i j, c (P.reflectionPerm i j) = c j) (hpos : ∀ i, 0 < c i) :
    P.InvariantForm where
  form := P.weightedRootForm c
  symm := P.weightedRootForm_isSymm c
  ne_zero i := by
    rw [weightedRootForm_apply_apply]
    exact (Finset.sum_pos' (fun j _ ↦ mul_nonneg (hpos j).le (mul_self_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hpos i) (by simp)⟩).ne'
  isOrthogonal_reflection := P.weightedRootForm_reflection_reflection_apply hc

@[simp]
theorem weightedInvariantForm_form (hc : ∀ i j, c (P.reflectionPerm i j) = c j)
    (hpos : ∀ i, 0 < c i) : (P.weightedInvariantForm hc hpos).form = P.weightedRootForm c :=
  (rfl)

end RootPairing
