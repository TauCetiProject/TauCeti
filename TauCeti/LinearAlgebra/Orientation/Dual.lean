/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Orientation
import TauCeti.LinearAlgebra.Determinant.Dual
import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# The dual orientation

An orientation of a finite-dimensional vector space `M` over an ordered field determines an
orientation of its dual `M*`: the orientation of the dual basis `(b₁*, …, bₙ*)` of any basis
`(b₁, …, bₙ)` of the given orientation (`Orientation.dual`). This does not depend on the basis,
since the determinant of one dual basis in another is the inverse of the determinant of the
corresponding bases (`Module.Basis.dualBasis_det_dualBasis_mul_det`), so it has the same sign
(`Module.Basis.orientation_dualBasis_eq_iff`). Taking dual orientations is a bijection
(`Orientation.dualEquiv`) that commutes with reversing orientations (`Orientation.dual_neg`).

For a line the dual orientation has a direct description: a nonzero functional `f` is positive for
the dual of an orientation exactly when it takes a positive value on the positive vectors
(`Module.Basis.orientation_eq_dual_iff`). This is how a coorientation of a hyperplane field, an
orientation of the annihilator line, corresponds to an orientation of the quotient line.

## Main definitions

* `Orientation.dual`: the dual orientation of `M*`.
* `Orientation.dualEquiv`: the bijection between orientations of `M` and of `M*`.

## Main results

* `Module.Basis.orientation_dual`: the dual of the orientation of a basis is the orientation of
  its dual basis.
* `Module.Basis.orientation_dualBasis_eq_iff`: two dual bases define the same orientation exactly
  when the bases do.
* `Module.Basis.orientation_eq_dual_iff`: on a line, a functional is positive for the dual
  orientation exactly when it is positive on the positive vectors.
-/

public section

noncomputable section

open Module

namespace Module.Basis

variable {R M ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [Fintype ι] [DecidableEq ι]

/-- **Dual bases define the same orientation exactly when the bases do.** -/
theorem orientation_dualBasis_eq_iff (b b' : Basis ι R M) :
    b.dualBasis.orientation = b'.dualBasis.orientation ↔ b.orientation = b'.orientation := by
  rw [orientation_eq_iff_det_pos, orientation_eq_iff_det_pos]
  -- The two determinants are inverse to each other, so they have the same sign.
  exact pos_iff_pos_of_mul_pos ((b.dualBasis_det_dualBasis_mul_det b').symm ▸ one_pos)

end Module.Basis

namespace Orientation

variable {R M ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [FiniteDimensional R M] [Fintype ι] [DecidableEq ι]

/-- A basis of `M` indexed by a type of cardinality `dim M`, the reference basis through which
`Orientation.dual` is defined. -/
private def refBasis (h : Fintype.card ι = finrank R M) : Basis ι R M :=
  (finBasis R M).reindex (Fintype.equivFinOfCardEq h).symm

open scoped Classical in
/-- The **dual orientation** of the dual space `M*`, for an orientation `o` of `M` indexed by a
type of cardinality `dim M`: the orientation of the dual basis of any basis of orientation `o`
(`Module.Basis.orientation_dual`). It is defined through one basis of `M`, which defines either
`o` or `-o`. -/
def dual (o : Orientation R M ι) (h : Fintype.card ι = finrank R M) :
    Orientation R (Dual R M) ι :=
  if (refBasis h).orientation = o then (refBasis h).dualBasis.orientation
  else -(refBasis h).dualBasis.orientation

end Orientation

namespace Module.Basis

variable {R M ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [FiniteDimensional R M] [Fintype ι] [DecidableEq ι]

/-- **The dual of the orientation of a basis is the orientation of its dual basis.** -/
@[simp]
theorem orientation_dual (b : Basis ι R M) (h : Fintype.card ι = finrank R M) :
    b.orientation.dual h = b.dualBasis.orientation := by
  unfold Orientation.dual
  split_ifs with hb
  · exact (orientation_dualBasis_eq_iff _ _).2 hb
  · rw [eq_comm, ← orientation_ne_iff_eq_neg]
    exact fun h' ↦ hb ((orientation_dualBasis_eq_iff _ _).1 h').symm

end Module.Basis

namespace Orientation

variable {R M ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [FiniteDimensional R M] [Fintype ι] [DecidableEq ι]
  (h : Fintype.card ι = finrank R M)

/-- The dual of the opposite orientation is the opposite of the dual orientation. -/
@[simp]
theorem dual_neg (o : Orientation R M ι) : (-o).dual h = -o.dual h := by
  unfold dual
  split_ifs with h₁ h₂ h₂
  · exact absurd (h₂.symm.trans h₁) (Module.Ray.ne_neg_self o)
  · exact (neg_neg (G := Orientation R (Dual R M) ι) _).symm
  · rfl
  · rcases (refBasis h).orientation_eq_or_eq_neg o with h' | h'
    · exact absurd h'.symm h₂
    · refine absurd ?_ h₁
      rw [h']
      exact (neg_neg (G := Orientation R M ι) _).symm

/-- Taking dual orientations is injective. -/
theorem dual_injective : Function.Injective fun o : Orientation R M ι ↦ o.dual h := by
  intro o o' hoo'
  rcases o.eq_or_eq_neg o' (Nat.card_eq_fintype_card.trans h) with h' | h'
  · exact h'
  · simp only [h', dual_neg] at hoo'
    exact absurd hoo'.symm (Module.Ray.ne_neg_self _)

/-- Every orientation of the dual space is the dual of an orientation. -/
theorem dual_surjective : Function.Surjective fun o : Orientation R M ι ↦ o.dual h := by
  intro p
  let b : Basis ι R M := refBasis h
  rcases b.dualBasis.orientation_eq_or_eq_neg p with rfl | rfl
  · exact ⟨b.orientation, b.orientation_dual h⟩
  · exact ⟨-b.orientation, by simp only [dual_neg, b.orientation_dual h]⟩

/-- **Orientations of a space and of its dual correspond** by taking dual orientations. -/
def dualEquiv : Orientation R M ι ≃ Orientation R (Dual R M) ι :=
  .ofBijective _ ⟨dual_injective h, dual_surjective h⟩

@[simp]
theorem dualEquiv_apply (o : Orientation R M ι) : dualEquiv h o = o.dual h :=
  (rfl)

end Orientation

namespace Module.Basis

variable {R M ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [FiniteDimensional R M] [Fintype ι] [DecidableEq ι] [Unique ι]

/-- **The dual orientation of a line.** On a line, a one-functional basis `(f)` of the dual has
the orientation dual to that of a one-vector basis `(v)` exactly when `f v > 0`. -/
theorem orientation_eq_dual_iff (b : Basis ι R M) (c : Basis ι R (Dual R M))
    (h : Fintype.card ι = finrank R M) :
    c.orientation = b.orientation.dual h ↔ 0 < c default (b default) := by
  -- In the line `M*`, the functional `c₀` is the multiple `c₀ (b₀) • b₀*` of the dual basis vector.
  have hc : c default = c default (b default) • b.dualBasis default := by
    simpa [Fintype.sum_unique] using (b.sum_dual_apply_smul_coord (c default)).symm
  have hc₀ : c default (b default) ≠ 0 := fun h₀ ↦ c.ne_zero default (by rw [hc, h₀, zero_smul])
  rw [b.orientation_dual h, orientation_eq_iff_sameRay, hc,
    sameRay_smul_left_iff_of_ne (b.dualBasis.ne_zero default) hc₀]
  simp

end Module.Basis
