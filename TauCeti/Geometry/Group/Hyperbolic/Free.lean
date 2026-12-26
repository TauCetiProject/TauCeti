/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.CommonPrefix
public import TauCeti.Geometry.Group.Hyperbolic.Basic
public import TauCeti.Geometry.Group.WordMetric.Free
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Hyperbolicity of free groups and of free abelian groups

The word metric of a free basis is `0`-hyperbolic: the Gromov product `(g | h)_1` is the length of
the longest common prefix of the reduced words of `g` and `h`, and common prefix lengths are
ultrametric. So free groups of finite rank are hyperbolic.

The word metric of a `ℤ`-basis is the `ℓ¹` metric. It is `0`-hyperbolic if the basis has at most
one element, so `ℤ` is hyperbolic. It is not Gromov hyperbolic if the basis has at least two
elements, because of squares of arbitrary size. For example, the word metric of the standard basis
of `ℤ²` is not Gromov hyperbolic. This is a statement about the given basis: that no finite
generating set of `ℤ²` gives a Gromov hyperbolic word metric is not proved here.

## Main results

* `Group.Generators.isHyperbolicWith_zero_of_lift_injective`: the word metric of a free basis is
  `0`-hyperbolic.
* `Module.Basis.isHyperbolicWith_zero_addGenerators_of_subsingleton`: the word metric of a `ℤ`-basis
  with at most one element is `0`-hyperbolic.
* `Module.Basis.isGromovHyperbolic_addGenerators_iff`: the word metric of a `ℤ`-basis is Gromov
  hyperbolic if and only if the basis has at most one element.

Free groups of finite rank and the additive group `ℤ` are instances of `Group.IsHyperbolic` and
`AddGroup.IsHyperbolic`.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §11.14.
-/

public section

open Metric

/-! ### Free groups -/

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- In the word metric of a free basis, the Gromov product of `g` and `h` at `k` is the length of
the longest common prefix of the reduced words of `k⁻¹g` and `k⁻¹h`. -/
theorem gromovProduct_toWithWordMetric_lift_of_lift_injective [DecidableEq ι]
    (hP : Function.Injective P.lift) (k g h : FreeGroup ι) :
    gromovProduct (P.toWithWordMetric (P.lift k)) (P.toWithWordMetric (P.lift g))
      (P.toWithWordMetric (P.lift h)) =
        List.commonPrefixLength (k⁻¹ * g).toWord (k⁻¹ * h).toWord := by
  have hd (v w : FreeGroup ι) : dist (P.toWithWordMetric (P.lift v))
      (P.toWithWordMetric (P.lift w)) = (v⁻¹ * w).norm := by
    rw [P.dist_toWithWordMetric, ← map_inv, ← map_mul, P.wordLength_lift_of_lift_injective hP]
  have := FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength (k⁻¹ * g) (k⁻¹ * h)
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  rw [gromovProduct_eq, hd, hd, hd, ← Nat.cast_add, ← this]
  push_cast
  ring

/-- **The word metric of a free basis is `0`-hyperbolic.** The basis may be infinite. -/
theorem isHyperbolicWith_zero_of_lift_injective (hP : Function.Injective P.lift) :
    IsHyperbolicWith P.WithWordMetric 0 := by
  classical
  have hsurj := P.toWithWordMetric.surjective.comp P.lift_surjective
  rw [isHyperbolicWith_iff]
  refine hsurj.forall.2 fun x ↦ hsurj.forall.2 fun y ↦ hsurj.forall.2 fun z ↦
    hsurj.forall.2 fun w ↦ ?_
  simp only [Function.comp_apply, P.gromovProduct_toWithWordMetric_lift_of_lift_injective hP,
    sub_zero]
  exact_mod_cast List.min_commonPrefixLength_le _ _ _

end Group.Generators

/-- Free groups of finite rank are hyperbolic. -/
instance {ι : Type*} [Finite ι] : Group.IsHyperbolic (FreeGroup ι) :=
  let P := Group.Generators.ofFreeGroupHom (MonoidHom.id (FreeGroup ι)) Function.surjective_id
  P.isHyperbolic (P.isHyperbolicWith_zero_of_lift_injective (by
    rw [Group.Generators.ofFreeGroupHom_lift]
    exact Function.injective_id)).isGromovHyperbolic

/-! ### Free abelian groups -/

namespace Module.Basis

variable {M ι : Type*} [AddCommGroup M] (b : Basis ι ℤ M)

/-- The word metric of a `ℤ`-basis with at most one element is `0`-hyperbolic. -/
theorem isHyperbolicWith_zero_addGenerators_of_subsingleton [Subsingleton ι] :
    IsHyperbolicWith b.addGenerators.WithWordMetric 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have : Subsingleton M := b.repr.toEquiv.subsingleton
    have : Subsingleton b.addGenerators.WithWordMetric :=
      b.addGenerators.toWithWordMetric.symm.toEquiv.subsingleton
    exact isHyperbolicWith_real.of_isometry (f := fun _ ↦ 0) isometry_subsingleton
  · -- The coordinate is an isometry to the real line.
    refine isHyperbolicWith_real.of_isometry
      (f := fun x ↦ (b.repr (b.addGenerators.toWithWordMetric.symm x) i : ℝ)) ?_
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [b.addGenerators.dist_eq_wordLength, neg_add_eq_sub, dist_comm,
      b.wordLength_addGenerators_of_subsingleton i]
    simp [Real.dist_eq, Nat.cast_natAbs]

/-- The word metric of a `ℤ`-basis with at least two elements is not Gromov hyperbolic. -/
theorem not_isGromovHyperbolic_addGenerators_of_nontrivial [Nontrivial ι] :
    ¬IsGromovHyperbolic b.addGenerators.WithWordMetric := by
  rw [isGromovHyperbolic_iff]
  rintro ⟨δ, h⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let q (m n : ℤ) := b.addGenerators.toWithWordMetric (m • b i + n • b j)
  have hq (m n m' n' : ℤ) : dist (q m n) (q m' n') = |(m' - m : ℝ)| + |(n' - n : ℝ)| := by
    rw [b.addGenerators.dist_toWithWordMetric,
      show -(m • b i + n • b j) + (m' • b i + n' • b j) = (m' - m) • b i + (n' - n) • b j by module,
      b.wordLength_addGenerators_smul_add_smul hij]
    simp [Nat.cast_natAbs]
  -- For large `n` the square with vertices `0`, `n • b i`, `n • b j` and `n • b i + n • b j`
  -- violates the four-point inequality.
  obtain ⟨n, hn⟩ := exists_nat_gt δ
  have := isHyperbolicWith_iff_dist_add_dist_le.1 h (q 0 0) (q n n) (q n 0) (q 0 n)
  simp only [hq, Int.cast_zero, Int.cast_natCast, sub_zero, zero_sub, abs_neg, sub_self, abs_zero,
    Nat.abs_cast, add_zero, zero_add, max_self] at this
  linarith

/-- The word metric of a `ℤ`-basis is Gromov hyperbolic if and only if the basis has at most one
element. -/
theorem isGromovHyperbolic_addGenerators_iff :
    IsGromovHyperbolic b.addGenerators.WithWordMetric ↔ Subsingleton ι := by
  refine ⟨fun h ↦ ?_, fun _ ↦
    b.isHyperbolicWith_zero_addGenerators_of_subsingleton.isGromovHyperbolic⟩
  by_contra hι
  have := not_subsingleton_iff_nontrivial.1 hι
  exact b.not_isGromovHyperbolic_addGenerators_of_nontrivial h

end Module.Basis

/-- The additive group `ℤ` is hyperbolic. -/
instance : AddGroup.IsHyperbolic ℤ :=
  (Module.Basis.singleton Unit ℤ).addGenerators.isHyperbolic
    (Module.Basis.isHyperbolicWith_zero_addGenerators_of_subsingleton _).isGromovHyperbolic
