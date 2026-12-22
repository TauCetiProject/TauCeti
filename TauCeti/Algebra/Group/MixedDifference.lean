/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring

/-!
# Mixed differences of a function on a commutative monoid

Let `f` be a function on a commutative monoid `G`, written multiplicatively, with values in a ring,
and let `(aᵢ)` be a finite family of elements of `G` indexed by `ι`. The *mixed difference* of `f`
along `a`, based at `1`, is

`∑_{s ⊆ ι} (-1)^{|ι| - |s|} f (∏_{i ∈ s} aᵢ)`,

the result of applying to `f` the difference operators `Δ_{aᵢ}`, `Δ_b f (g) = f (b g) - f g`, and
evaluating at `1`. Extending `f` linearly to the monoid ring `ℤ[G]`, it is the value at
`∏ i, (aᵢ - 1)`, from which its symmetry and its behaviour in each variable follow: it is
additive in a variable up to a mixed difference of one order higher. For a function on a Picard
group such as an Euler characteristic, mixed differences are intersection numbers.

## Main declarations

* `TauCeti.mixedDifference`: the mixed difference.
* `TauCeti.mixedDifference_comp_equiv`: symmetry.
* `TauCeti.mixedDifference_eq_zero_of_eq_one`: it vanishes if some `aᵢ` is `1`.
* `TauCeti.mixedDifference_option`: one more variable is one more difference operator.
* `TauCeti.mixedDifference_update_mul`: the deviation from additivity in one variable.
-/

public section

open Finset

namespace TauCeti

variable {ι κ G H A : Type*} [Fintype ι] [Fintype κ] [CommMonoid G] [CommMonoid H] [Ring A]

/-- The mixed difference `∑_{s ⊆ ι} (-1)^{|ι| - |s|} f (∏_{i ∈ s} aᵢ)` of a function `f` on a
commutative monoid along a finite family `a`. -/
def mixedDifference (f : G → A) (a : ι → G) : A :=
  ∑ s : Finset ι, (-1) ^ (Fintype.card ι - #s) * f (∏ i ∈ s, a i)

theorem mixedDifference_def (f : G → A) (a : ι → G) :
    mixedDifference f a = ∑ s : Finset ι, (-1) ^ (Fintype.card ι - #s) * f (∏ i ∈ s, a i) :=
  (rfl)

/-- The mixed difference is the value at `∏ i, (aᵢ - 1)` of the additive extension of `f` to the
monoid ring `ℤ[G]`. -/
private theorem mixedDifference_eq_liftNC (f : G → A) (a : ι → G) :
    mixedDifference f a = MonoidAlgebra.liftNC (Int.castAddHom A) f
      (∏ i, (MonoidAlgebra.of ℤ G (a i) - 1)) := by
  classical
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_add, powerset_univ, map_sum, mixedDifference_def]
  refine sum_congr rfl fun s _ ↦ ?_
  have h : (∏ i ∈ s, MonoidAlgebra.of ℤ G (a i)) * ∏ _i ∈ univ \ s, (-1 : MonoidAlgebra ℤ G) =
      ((-1) ^ (Fintype.card ι - #s) : ℤ) • MonoidAlgebra.of ℤ G (∏ i ∈ s, a i) := by
    rw [← map_prod, prod_const, ← compl_eq_univ_sdiff, card_compl, zsmul_eq_mul, mul_comm]
    push_cast
    rfl
  rw [h, map_zsmul, MonoidAlgebra.of_apply, MonoidAlgebra.liftNC_single, zsmul_eq_mul]
  simp

/-- The mixed difference is symmetric in the family. -/
@[simp]
theorem mixedDifference_comp_equiv (f : G → A) (a : ι → G) (e : κ ≃ ι) :
    mixedDifference f (a ∘ e) = mixedDifference f a := by
  rw [mixedDifference_eq_liftNC, mixedDifference_eq_liftNC]
  exact congrArg _ (e.prod_comp fun i ↦ MonoidAlgebra.of ℤ G (a i) - 1)

/-- The mixed difference along the empty family is the value at `1`. -/
@[simp]
theorem mixedDifference_of_isEmpty [IsEmpty ι] (f : G → A) (a : ι → G) :
    mixedDifference f a = f 1 := by
  simp [mixedDifference_eq_liftNC, MonoidAlgebra.one_def]

/-- The mixed difference vanishes if a member of the family is `1`. -/
theorem mixedDifference_eq_zero_of_eq_one (f : G → A) {a : ι → G} {i : ι} (hi : a i = 1) :
    mixedDifference f a = 0 := by
  rw [mixedDifference_eq_liftNC, prod_eq_zero (mem_univ i) (by rw [hi, map_one, sub_self]),
    map_zero]

/-- The mixed difference along the image of a family under a homomorphism `φ` is that of the
composite with `φ`. -/
theorem mixedDifference_map (φ : G →* H) (f : H → A) (a : ι → G) :
    mixedDifference f (fun i ↦ φ (a i)) = mixedDifference (fun g ↦ f (φ g)) a := by
  simp only [mixedDifference_def, map_prod]

theorem mixedDifference_add (f g : G → A) (a : ι → G) :
    mixedDifference (fun x ↦ f x + g x) a = mixedDifference f a + mixedDifference g a := by
  simp only [mixedDifference_def, mul_add, sum_add_distrib]

theorem mixedDifference_sub (f g : G → A) (a : ι → G) :
    mixedDifference (fun x ↦ f x - g x) a = mixedDifference f a - mixedDifference g a := by
  simp only [mixedDifference_def, mul_sub, sum_sub_distrib]

/-- Adding a member `c` to the family applies the difference operator `g ↦ f (c * g) - f g`. -/
theorem mixedDifference_option (f : G → A) (c : G) (a : ι → G) :
    mixedDifference f (fun o : Option ι ↦ o.elim c a) =
      mixedDifference (fun g ↦ f (c * g) - f g) a := by
  -- Multiplying by `c` in `ℤ[G]` replaces `f` by `g ↦ f (c * g)`.
  have h : (MonoidAlgebra.liftNC (Int.castAddHom A) f).comp
      (AddMonoidHom.mulLeft (MonoidAlgebra.of ℤ G c)) =
        MonoidAlgebra.liftNC (Int.castAddHom A) fun g ↦ f (c * g) := by
    ext g
    simp [MonoidAlgebra.single_mul_single]
  rw [mixedDifference_sub, mixedDifference_eq_liftNC, mixedDifference_eq_liftNC,
    mixedDifference_eq_liftNC, Fintype.prod_option, ← h]
  simp [sub_mul]

/-- **Additivity up to higher order.** The mixed difference is additive in the `i`-th variable, up
to the mixed difference of one order higher in which the two factors occur separately. -/
theorem mixedDifference_update_mul [DecidableEq ι] (f : G → A) (a : ι → G) (i : ι) (b c : G) :
    mixedDifference f (Function.update a i (b * c)) =
      mixedDifference f (Function.update a i b) + mixedDifference f (Function.update a i c) +
        mixedDifference f (fun o : Option ι ↦ o.elim c (Function.update a i b)) := by
  have h (x : G) : ∏ j, (MonoidAlgebra.of ℤ G (Function.update a i x j) - 1) =
      (MonoidAlgebra.of ℤ G x - 1) * ∏ j ∈ {i}ᶜ, (MonoidAlgebra.of ℤ G (a j) - 1) := by
    rw [Fintype.prod_eq_mul_prod_compl i, Function.update_self]
    refine congrArg _ (prod_congr rfl fun j hj ↦ ?_)
    rw [Function.update_of_ne (by simpa using hj)]
  simp only [mixedDifference_eq_liftNC, Fintype.prod_option, Option.elim]
  rw [h, h, h, (MonoidAlgebra.of ℤ G).map_mul, ← map_add, ← map_add]
  exact congrArg _ (by ring)

end TauCeti
