/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Realization.Demazure
public import TauCeti.GroupTheory.Coxeter.Realization.RankTwo
public import TauCeti.GroupTheory.Coxeter.Realization.TypeA
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coxeter.Length
import TauCeti.GroupTheory.Coxeter.Basic

/-!
# Realizations of Coxeter matrices in small cases

* For a single index, the root `2` and the coroot `id` give a realization on `ℤ`, whose reflection
  is `-1`. It is symmetric and faithful. Its reduction modulo `2` is still a realization, but there
  `-1 = 1` and the representation is trivial, so faithfulness is not preserved by base change.
  It is not Demazure surjective, since every linear form on `ℤ` takes an even value on the root
  `2`; its base change to `ℚ` is, since `2` is a unit there.
* For Cartan integers `a_st = a_ts = -1`, as in type `A₂`, the two-colored quantum number `[3]`
  vanishes, and the rank-two formula reads `st(α_s) = α_t`.
* In the `gl_2` realization over `ℤ`, `α_1^∨(x_1) = 1`, `α_1^∨(x_2) = -1` and the reflection swaps
  `x_1` and `x_2`. Over `ZMod 2` the reflection fixes the root `α_1 = -α_1`, so the realization,
  faithful on `k^2`, is not faithful on the span of the root.
-/

public section

open Module TensorProduct

/-! ### One reflection -/

namespace CoxeterMatrix

variable {B : Type*} [Unique B] (M : CoxeterMatrix B)

/-- The realization on `ℤ` with one root `2` and coroot the identity. -/
def rankOneRealization : M.Realization ℤ ℤ where
  root _ := 2
  coroot _ := LinearMap.id
  coroot_root _ := rfl
  isLiftable s t := by
    rw [Subsingleton.elim t s, M.diagonal, pow_one]
    exact LinearMap.ext (involutive_preReflection rfl)

/-- The root of the rank-one realization is `2`. -/
@[simp]
theorem root_rankOneRealization (s : B) : M.rankOneRealization.root s = 2 := (rfl)

/-- The coroot of the rank-one realization is the identity. -/
@[simp]
theorem coroot_rankOneRealization (s : B) : M.rankOneRealization.coroot s = LinearMap.id := (rfl)

/-- The reflection of the rank-one realization is `-1`. -/
theorem reflection_rankOneRealization_apply (s : B) (x : ℤ) :
    M.rankOneRealization.reflection s x = -x := by
  rw [Realization.reflection_apply, root_rankOneRealization, coroot_rankOneRealization,
    LinearMap.id_apply, smul_eq_mul]
  ring

/-- The rank-one realization is symmetric. -/
theorem isSymmetric_rankOneRealization : M.rankOneRealization.IsSymmetric :=
  M.rankOneRealization.isSymmetric_iff.2 fun s t ↦ by rw [Subsingleton.elim s t]

/-- The rank-one realization is not Demazure surjective: a linear form on `ℤ` takes the even value
`2 f(1)` on the root `2`. -/
theorem not_demazureSurjective_rankOneRealization : ¬M.rankOneRealization.DemazureSurjective := by
  intro h
  obtain ⟨f, hf⟩ := h.exists_apply_root_eq_one default
  have h2 : f 2 = 2 * f 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [root_rankOneRealization, h2] at hf
  omega

/-- The base change of the rank-one realization to `ℚ` is Demazure surjective, as `2` is a unit
in `ℚ`. -/
theorem demazureSurjective_baseChange_rankOneRealization :
    (M.rankOneRealization.baseChange ℚ).DemazureSurjective :=
  Realization.demazureSurjective_of_isUnit_two _ (isUnit_iff_ne_zero.2 two_ne_zero)

end CoxeterMatrix

namespace CoxeterSystem

open CoxeterMatrix

variable {B : Type*} [Unique B] {M : CoxeterMatrix B} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The rank-one realization is faithful. -/
theorem isFaithful_rankOneRealization : M.rankOneRealization.IsFaithful cs := by
  rw [Realization.isFaithful_iff]
  intro w hw
  refine (cs.eq_one_or_eq_simple_of_unique_index w).resolve_right ?_
  rintro rfl
  have h := LinearMap.congr_fun hw 1
  rw [Realization.representation_simple, reflection_rankOneRealization_apply] at h
  exact absurd h (by decide)

/-- The reduction modulo `2` of the rank-one realization is not faithful. -/
theorem not_isFaithful_baseChange_rankOneRealization :
    ¬(M.rankOneRealization.baseChange (ZMod 2)).IsFaithful cs := by
  rw [Realization.isFaithful_iff]
  intro h
  have hs : cs.simple default = 1 := by
    refine h _ (LinearMap.ext fun v ↦ ?_)
    rw [Realization.representation_simple, Realization.reflection_baseChange, one_apply_eq_self]
    induction v using TensorProduct.inductionOn with
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, reflection_rankOneRealization_apply, tmul_neg, ← neg_tmul,
        CharTwo.neg_eq]
    | add v w hv hw => rw [map_add, hv, hw]
  simpa [hs] using cs.length_simple default

end CoxeterSystem

/-! ### Type `A₂` -/

section TypeATwo

open TauCeti

variable {B : Type*} {M : CoxeterMatrix B} {k X : Type*} [CommRing k] [AddCommGroup X]
  [Module k X] (P : M.Realization k X)

/-- For Cartan integers `-1` the two-colored quantum number `[3]` vanishes. -/
example : twoColoredQInt (-1 : k) (-1) 3 = 0 := by
  simp [twoColoredQInt_add_two, -twoColoredQInt_self]

/-- For `a_st = a_ts = -1` the product `st` sends `α_s` to `α_t`, as for the root system `A₂`. -/
example {s t : B} (hst : P.cartanMatrix s t = -1) (hts : P.cartanMatrix t s = -1) :
    P.reflection s (P.reflection t (P.root s)) = P.root t := by
  have h := P.reflection_mul_reflection_pow_root s t 1
  simpa [hst, hts, twoColoredQInt_add_two, -twoColoredQInt_self] using h

end TypeATwo

/-! ### The `gl_2` realization -/

section GeneralLinear

open TauCeti

/-- In the `gl_2` realization over `ℤ`, the coroot takes the value `1` on `x_1`. -/
example : (glRealization ℤ 2).coroot 0 (Finsupp.single 0 1) = 1 := by
  simp [Finsupp.single_apply, Fin.ext_iff]

/-- In the `gl_2` realization over `ℤ`, the coroot takes the value `-1` on `x_2`. -/
example : (glRealization ℤ 2).coroot 0 (Finsupp.single 1 1) = -1 := by
  simp [Finsupp.single_apply, Fin.ext_iff]

/-- In the `gl_2` realization over `ℤ`, the reflection sends `x_1` to `x_2`. -/
example : (glRealization ℤ 2).reflection 0 (Finsupp.single 0 1) = Finsupp.single 1 1 := by
  rw [reflection_glRealization_single]
  rw [BraidGroup.transposition_eq_swap_castSucc_succ, Fin.castSucc_zero, Equiv.swap_apply_left,
    Fin.succ_zero_eq_one]

/-- Over `ZMod 2` the reflection of the `gl_2` realization fixes the root `α_1 = -α_1`. -/
example :
    (glRealization (ZMod 2) 2).reflection 0 ((glRealization (ZMod 2) 2).root 0) =
      (glRealization (ZMod 2) 2).root 0 := by
  rw [CoxeterMatrix.Realization.reflection_root_self]
  exact ZModModule.neg_eq_self _

/-- The root `α_1` of the `gl_2` realization over `ZMod 2` is not zero. -/
example : (glRealization (ZMod 2) 2).root 0 ≠ 0 := by
  intro h
  simpa [Finsupp.single_apply, Fin.ext_iff] using Finsupp.ext_iff.1 h 0

end GeneralLinear
