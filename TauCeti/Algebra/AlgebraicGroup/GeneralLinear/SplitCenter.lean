/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ScalarTorus
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Central
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential

/-!
# The split centre of the general linear group

Over a field `k`, the largest central split torus of `GLₙ` is its centre, the group of scalar
matrices: the closed subgroup cut out by the kernel of the coordinate map of `t ↦ t • 1`. For
`0 < n` this map is surjective, so the scalar matrices form a copy of `𝔾ₘ`.

## Main declarations

* `TauCeti.GeneralLinear.weightCocharacter_const_one_surjective`: the coordinate map of
  `t ↦ t • 1` is surjective, that is, `𝔾ₘ → GLₙ` is a closed immersion.
* `TauCeti.GeneralLinear.ker_weightCocharacter_const_one_eq_splitCenterDefiningIdeal`: its image is
  the split centre of `GLₙ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 2.4 and §21.
-/

public section

open scoped LaurentPolynomial

namespace TauCeti.GeneralLinear

universe u

/-- **The scalar matrices form a closed subgroup isomorphic to `𝔾ₘ`**: for `0 < n` the coordinate
map `R[GLₙ] → R[T;T⁻¹]` of `t ↦ t • 1` is surjective. -/
theorem weightCocharacter_const_one_surjective {R : Type u} [CommRing R] {n : ℕ} (hn : 0 < n) :
    Function.Surjective (weightCocharacter (R := R) (N := n) fun _ ↦ 1) := by
  let f := weightCocharacter (R := R) (N := n) fun _ ↦ 1
  let x : coordinateHopfAlgebra R n :=
    coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (⟨0, hn⟩, ⟨0, hn⟩)))
  have hx : f x = LaurentPolynomial.T 1 := by simp [f, x]
  have hx' : f (HopfAlgebra.antipode R x) = LaurentPolynomial.T (-1) := by
    rw [BialgHomClass.map_antipode, hx, LaurentPolynomial.antipode_T]
  have hT (m : ℤ) : LaurentPolynomial.T m ∈ f.toAlgHom.range := by
    obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
    · exact ⟨x ^ m, by simp [hx, LaurentPolynomial.T_pow]⟩
    · exact ⟨HopfAlgebra.antipode R x ^ m, by simp [hx', LaurentPolynomial.T_pow]⟩
  refine AlgHom.range_eq_top f.toAlgHom |>.1 (top_unique fun p _ ↦ ?_)
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | C_mul_T m a =>
    rw [← LaurentPolynomial.smul_eq_C_mul]
    exact Subalgebra.smul_mem _ (hT m) a

variable (k : Type u) [Field k] (n : ℕ)

/-- **The split centre of `GLₙ` consists of the scalar matrices.** For `n = 0` both are trivial. -/
theorem ker_weightCocharacter_const_one_eq_splitCenterDefiningIdeal :
    HopfIdeal.ker (weightCocharacter (R := k) (N := n) fun _ ↦ 1) =
      FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal
        ⟨coordinateHopfAlgebra k n, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩ := by
  let H : FiniteTypeCommHopfAlgCat k :=
    ⟨coordinateHopfAlgebra k n, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
  have hker := ker_weightCocharacter_const_one n k
  refine le_antisymm (hker.trans_le
    (FiniteTypeCommHopfAlgCat.centerDefiningIdeal_le_splitCenterDefiningIdeal (H := H)))
      (FiniteTypeCommHopfAlgCat.splitCenterDefiningIdeal_le (H := H) ?_)
  exact HopfIdeal.isCentralSplitTorus_ker (splitTorusCommHopfAlgProperty_laurentPolynomial k)
    (_root_.CommHopfAlgCat.ofHom (weightCocharacter (R := k) (N := n) fun _ ↦ 1))
    ((CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).mono hker.ge)

end TauCeti.GeneralLinear
