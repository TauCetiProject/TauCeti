/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
public import TauCeti.GroupTheory.GroupExtension.Marking
import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.LinearAlgebra.Finsupp.IntLinearMap

/-!
# Squares of lifts of involutions in a central extension

Let `S : 1 → A → E → G → 1` be a group extension. If `x ∈ G` is an involution, every lift `X ∈ E`
of `x` squares into the kernel: `X²` lies over `x² = 1`. When the extension is central, `X²` is
moreover central in `E`, and changing the lift `X` to `X k` with `k ∈ A` changes `X²` to `X² k²`.
So `X²` is not determined by `x`, but its class in the maximal elementary-2 quotient `A / A²`
(`TauCeti.ElementaryTwoQuotient A`) is; it depends only on the conjugacy class of `x`.

For a set `c ⊆ G` of involutions, with `D = c / G` its set of conjugacy classes, these classes are
the columns of the *lift-square map* `s : 𝔽₂^D → A / A²`, sending the basis vector of a class to
the class of the square of a lift of any of its elements. Together with the parity map
`a : 𝔽₂^D → G^{ab}` (`TauCeti.ReducedSchur.parityMap`), it is the input of the joint parity
constraint map `LinearMap.jointConstraintMap a s`, which governs the parities of the class degrees
of the fibers of a marked central extension that have fixed points under power maps.

## Main definitions

* `GroupExtension.liftSquare S hx`: for an involution `x`, the element of the kernel whose image is
  the square of the chosen lift of `x`.
* `GroupExtension.liftSquareMap S c hc`: for a set `c` of involutions, the `𝔽₂`-linear lift-square
  map `𝔽₂^D → A / A²`.

## Main results

* `GroupExtension.sq_mem_range_inl`, `GroupExtension.sq_mem_center`: lifts of involutions square
  into the kernel, and in a central extension into the center.
* `GroupExtension.isSquare_div_of_isConj`: in a central extension, the squares of lifts of
  conjugate involutions differ by a square of the kernel.
* `GroupExtension.elementaryTwoQuotientMk_liftSquare_of_isConj`: the class of
  `GroupExtension.liftSquare` in `A / A²` depends only on the conjugacy class.
* `GroupExtension.liftSquareMap_single`: the lift-square map sends the basis vector of a class to
  the class of `X²` for every lift `X` of every element of the class.
* `GroupExtension.liftSquareMap_mapRange_intCast`: on the parities of an integer degree vector
  `m`, the lift-square map is the class of `∏_d (X_d²) ^ (m d)`.

## References

* M. M. Wood, *Nonabelian Cohen–Lenstra moments*, Duke Math. J. 168 (2019), §4.1, Proposition 4.1,
  equation (6) and Remark 4.2.
-/

public section

noncomputable section

open TauCeti TauCeti.ReducedSchur

namespace GroupExtension

variable {A E G : Type*} [Group E] [Group G]

section Group

variable [Group A] (S : GroupExtension A E G) {x : G}

/-- **Lifts of involutions square into the kernel.** If `X ∈ E` lies over an element of `G` whose
square is `1`, then `X²` lies in the image of the kernel. -/
theorem sq_mem_range_inl {X : E} (hX : S.rightHom X ^ 2 = 1) : X ^ 2 ∈ S.inl.range := by
  rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, hX]

/-- **Lift squares are central.** In a central extension, if `X ∈ E` lies over an element of `G`
whose square is `1`, then `X²` is central in `E`. -/
theorem sq_mem_center (hS : S.inl.range ≤ Subgroup.center E) {X : E}
    (hX : S.rightHom X ^ 2 = 1) : X ^ 2 ∈ Subgroup.center E :=
  hS (S.sq_mem_range_inl hX)

/-- The **lift square** of an involution `x ∈ G`: the element of the kernel `A` whose image is the
square of the lift of `x` chosen by `GroupExtension.surjInvRightHom`. In a central extension its
class in `A / A²` does not depend on this choice
(`GroupExtension.elementaryTwoQuotientMk_liftSquare`). -/
def liftSquare (hx : x ^ 2 = 1) : A :=
  (MonoidHom.ofInjective S.inl_injective).symm
    ⟨S.surjInvRightHom x ^ 2, S.sq_mem_range_inl (by rw [S.surjInvRightHom.rightHom_section, hx])⟩

/-- The defining property of the lift square, for the chosen lift. -/
theorem inl_liftSquare_surjInvRightHom (hx : x ^ 2 = 1) :
    S.inl (S.liftSquare hx) = S.surjInvRightHom x ^ 2 :=
  MonoidHom.apply_ofInjective_symm S.inl_injective _

/-- **Squares of lifts of conjugate elements differ by a square.** In a central extension, if `X`
and `Y` lie over conjugate elements of `G` and `X² = a`, `Y² = b` in the kernel, then `b / a` is a
square in the kernel. No hypothesis on the orders is needed: the existence of `a` and `b` already
forces the images of `X` and `Y` to square to `1`. -/
theorem isSquare_div_of_isConj (hS : S.inl.range ≤ Subgroup.center E) {X Y : E}
    (h : _root_.IsConj (S.rightHom X) (S.rightHom Y)) {a b : A} (ha : S.inl a = X ^ 2)
    (hb : S.inl b = Y ^ 2) : IsSquare (b / a) := by
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  obtain ⟨e, rfl⟩ := S.rightHom_surjective g
  -- `Y` and the conjugate `e X e⁻¹` lie over the same element, so they differ by some `k ∈ A`.
  obtain ⟨k, hk⟩ : ∃ k, Y = S.inl k * (e * X * e⁻¹) := by
    obtain ⟨k, hk⟩ : Y * (e * X * e⁻¹)⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      simp [← hg, mul_assoc]
    exact ⟨k, by rw [hk, inv_mul_cancel_right]⟩
  have hcomm : Commute (S.inl k) (e * X * e⁻¹) :=
    (Subgroup.mem_center_iff.1 (hS ⟨k, rfl⟩) _).symm
  -- Hence `Y² = k² (e X² e⁻¹) = k² a`, since `k` and `a` are central.
  have hba : S.inl b = S.inl (k * k * a) := by
    rw [hb, hk, hcomm.mul_pow, conj_pow, ← ha, conj_inl_of_le_center hS]
    simp [sq]
  exact ⟨k, by simp [S.inl_injective hba]⟩

end Group

section CommGroup

variable [CommGroup A] (S : GroupExtension A E G) {x y : G}

/-- In a central extension, if `X` and `Y` lie over conjugate elements of `G` and `X² = a`,
`Y² = b` in the kernel, then `a` and `b` have the same class in `A / A²`. -/
theorem elementaryTwoQuotientMk_eq_of_isConj (hS : S.inl.range ≤ Subgroup.center E) {X Y : E}
    (h : _root_.IsConj (S.rightHom X) (S.rightHom Y)) {a b : A} (ha : S.inl a = X ^ 2)
    (hb : S.inl b = Y ^ 2) : elementaryTwoQuotientMk a = elementaryTwoQuotientMk b :=
  ((elementaryTwoQuotientMk_eq_iff b a).2 (S.isSquare_div_of_isConj hS h ha hb)).symm

/-- **The lift square is well defined modulo squares.** In a central extension, the class of the
lift square of an involution `x` in `A / A²` is the class of `X²` for any lift `X` of `x`. -/
theorem elementaryTwoQuotientMk_liftSquare (hS : S.inl.range ≤ Subgroup.center E)
    (hx : x ^ 2 = 1) {X : E} (hX : S.rightHom X = x) {a : A} (ha : S.inl a = X ^ 2) :
    elementaryTwoQuotientMk (S.liftSquare hx) = elementaryTwoQuotientMk a :=
  S.elementaryTwoQuotientMk_eq_of_isConj hS
    (by rw [S.surjInvRightHom.rightHom_section, hX]) (S.inl_liftSquare_surjInvRightHom hx) ha

/-- **The lift-square class depends only on the conjugacy class.** In a central extension, the lift
squares of conjugate involutions have the same class in `A / A²`. -/
theorem elementaryTwoQuotientMk_liftSquare_of_isConj (hS : S.inl.range ≤ Subgroup.center E)
    (h : _root_.IsConj x y) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    elementaryTwoQuotientMk (S.liftSquare hx) = elementaryTwoQuotientMk (S.liftSquare hy) :=
  S.elementaryTwoQuotientMk_eq_of_isConj hS
    (by rwa [S.surjInvRightHom.rightHom_section, S.surjInvRightHom.rightHom_section])
    (S.inl_liftSquare_surjInvRightHom hx) (S.inl_liftSquare_surjInvRightHom hy)

/-! ### The lift-square map -/

variable (c : Set G)

/-- **The lift-square map** `s : 𝔽₂^D → A / A²` of a set `c` of involutions, where `D = c / G` is
the set of conjugacy classes meeting `c`: the basis vector of a class goes to the class of the lift
square of a chosen element of it. In a central extension this is the class of `X²` for any lift
`X` of any element of the class (`GroupExtension.liftSquareMap_single`). -/
def liftSquareMap (hc : ∀ x ∈ c, x ^ 2 = 1) :
    (classSet c →₀ ZMod 2) →ₗ[ZMod 2] ElementaryTwoQuotient A :=
  Finsupp.linearCombination (ZMod 2) fun d ↦
    elementaryTwoQuotientMk
      (S.liftSquare (hc _ (Function.surjInv toClassSet_surjective d).property))

variable {c}

/-- **The columns of the lift-square map.** In a central extension, the lift-square map sends
`k` times the basis vector of a class `d` to `k` times the class of `X²` in `A / A²`, for any lift
`X` of any element of `d`. -/
theorem liftSquareMap_single (hS : S.inl.range ≤ Subgroup.center E) (hc : ∀ x ∈ c, x ^ 2 = 1)
    (d : classSet c) {X : E} (hX : ConjClasses.mk (S.rightHom X) = d) {a : A}
    (ha : S.inl a = X ^ 2) (k : ZMod 2) :
    S.liftSquareMap c hc (Finsupp.single d k) = k • elementaryTwoQuotientMk a := by
  rw [liftSquareMap, Finsupp.linearCombination_single]
  -- The chosen representative of `d` and the image of `X` both lie in the class `d`.
  have hd : ConjClasses.mk ((Function.surjInv toClassSet_surjective d : c) : G) = d :=
    (coe_toClassSet _).symm.trans
      (congrArg Subtype.val (Function.surjInv_eq toClassSet_surjective d))
  exact congrArg (k • ·) (S.elementaryTwoQuotientMk_eq_of_isConj hS
    (by rw [S.surjInvRightHom.rightHom_section, ← ConjClasses.mk_eq_mk_iff_isConj, hd, hX])
    (S.inl_liftSquare_surjInvRightHom _) ha)

/-- In a central extension, the lift-square map sends `k` times the basis vector of the class of
`x ∈ c` to `k` times the class of the lift square of `x`. -/
@[simp]
theorem liftSquareMap_single_toClassSet (hS : S.inl.range ≤ Subgroup.center E)
    (hc : ∀ x ∈ c, x ^ 2 = 1) (x : c) (k : ZMod 2) :
    S.liftSquareMap c hc (Finsupp.single (toClassSet x) k) =
      k • elementaryTwoQuotientMk (S.liftSquare (hc x x.property)) :=
  S.liftSquareMap_single hS hc _ (by rw [S.surjInvRightHom.rightHom_section, coe_toClassSet])
    (S.inl_liftSquare_surjInvRightHom _) k

/-- **The lift-square map on integer degrees.** In a central extension, choose for each class `d`
a lift `X d` of an element of `d`, with `X d ^ 2` the image of `a d` in the kernel. Then the
lift-square map sends the parities of an integer degree vector `m` to the class of
`∏_d (a d) ^ (m d)` in `A / A²`. -/
theorem liftSquareMap_mapRange_intCast (hS : S.inl.range ≤ Subgroup.center E)
    (hc : ∀ x ∈ c, x ^ 2 = 1) {X : classSet c → E}
    (hX : ∀ d, ConjClasses.mk (S.rightHom (X d)) = d) {a : classSet c → A}
    (ha : ∀ d, S.inl (a d) = X d ^ 2) (m : classSet c →₀ ℤ) :
    S.liftSquareMap c hc (m.mapRange (Int.cast : ℤ → ZMod 2) Int.cast_zero) =
      elementaryTwoQuotientMk (m.prod fun d n ↦ a d ^ n) := by
  -- The lift-square map is the extension to `𝔽₂`-coefficients of the additive map `ℤ^D → A / A²`
  -- sending the basis vector of `d` to the class of `a d`.
  have hs : S.liftSquareMap c hc = Finsupp.intLinearMapEquiv _ (ZMod 2) _
      (Finsupp.linearCombination ℤ fun d ↦ elementaryTwoQuotientMk (a d)) := by
    ext d
    simp [S.liftSquareMap_single hS hc d (hX d) (ha d)]
  -- `intLinearMapEquiv_apply_mapRange` changes coefficients along `Int.castAddHom (ZMod 2)`.
  have h := Finsupp.intLinearMapEquiv_apply_mapRange (R := ZMod 2)
    (Finsupp.linearCombination ℤ fun d ↦ elementaryTwoQuotientMk (a d)) m
  simp only [Int.coe_castAddHom] at h
  rw [hs, h]
  simp [Finsupp.linearCombination_apply, Finsupp.prod, Finsupp.sum, elementaryTwoQuotientMk_prod]

end CommGroup

end GroupExtension
