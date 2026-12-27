/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Function.Basic
public import TauCeti.Algebra.Group.ForwardDiff.List
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Mixed differences of a function on a commutative monoid

Let `f` be a function on a commutative monoid `G`, written multiplicatively, with values in an
additive commutative group, and let `(aᵢ)` be a finite family of elements of `G` indexed by `ι`.
The *mixed difference* of `f` along `a`, based at `1`, is

`∑_{s ⊆ ι} (-1)^{|ι| - |s|} f (∏_{i ∈ s} aᵢ)`,

the result of applying to `f` the difference operators `Δ_{aᵢ}`, `Δ_b f (g) = f (b g) - f g`, and
evaluating at `1`: it is the forward difference `TauCeti.fwdDiffList` along the `aᵢ` in the
additively written monoid. Extending `f` additively to the monoid ring `ℤ[G]`, it is the value at
`∏ i, (aᵢ - 1)`, from which its symmetry and its behaviour in each variable follow: it is
additive in a variable up to a mixed difference of one order higher. For a function on a Picard
group such as an Euler characteristic, mixed differences are intersection numbers.

## Main declarations

* `TauCeti.mixedDifference`: the mixed difference.
* `TauCeti.mixedDifference_eq_sum_coeff`: it is the value of the additive extension of `f` to
  `ℤ[G]` at `∏ i, (aᵢ - 1)`.
* `TauCeti.mixedDifference_comp_equiv`: symmetry.
* `TauCeti.mixedDifference_eq_zero_of_eq_one`: it vanishes if some `aᵢ` is `1`.
* `TauCeti.mixedDifference_option`, `TauCeti.mixedDifference_vecCons`: one more variable is one more
  difference operator.
* `TauCeti.mixedDifference_update_mul`: the deviation from additivity in one variable.
-/

public section

open Finset

namespace TauCeti

variable {ι κ G H A : Type*} [Fintype ι] [Fintype κ] [CommMonoid G] [CommMonoid H]
  [AddCommGroup A]

/-- The mixed difference `∑_{s ⊆ ι} (-1)^{|ι| - |s|} f (∏_{i ∈ s} aᵢ)` of a function `f` on a
commutative monoid along a finite family `a`: the forward difference `TauCeti.fwdDiffList` of `f`
along the `aᵢ`, in the additively written monoid, at `1`. -/
noncomputable def mixedDifference (f : G → A) (a : ι → G) : A :=
  fwdDiffList (univ.toList.map fun i ↦ Additive.ofMul (a i)) (fun x ↦ f x.toMul) 0

/-- **Inclusion–exclusion.** The mixed difference is the alternating sum
`∑_{s ⊆ ι} (-1)^{|ι| - |s|} f (∏_{i ∈ s} aᵢ)`. -/
theorem mixedDifference_eq_sum (f : G → A) (a : ι → G) :
    mixedDifference f a = ∑ s : Finset ι, (-1 : ℤ) ^ (Fintype.card ι - #s) • f (∏ i ∈ s, a i) := by
  rw [mixedDifference, fwdDiffList_map_toList_apply, powerset_univ, card_univ]
  simp only [zero_add, toMul_sum, toMul_ofMul]

private theorem mixedDifference_eq_linearCombination (f : G → A) (a : ι → G) :
    mixedDifference f a =
      Finsupp.linearCombination ℤ f (∏ i, (MonoidAlgebra.of ℤ G (a i) - 1)).coeff := by
  classical
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_add, powerset_univ, MonoidAlgebra.coeff_sum, map_sum, mixedDifference_eq_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  have h : (∏ i ∈ s, MonoidAlgebra.of ℤ G (a i)) * ∏ _i ∈ univ \ s, (-1 : MonoidAlgebra ℤ G) =
      ((-1) ^ (Fintype.card ι - #s) : ℤ) • MonoidAlgebra.of ℤ G (∏ i ∈ s, a i) := by
    rw [← map_prod, prod_const, ← compl_eq_univ_sdiff, card_compl, zsmul_eq_mul, mul_comm,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [h, MonoidAlgebra.coeff_smul, map_zsmul, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, one_smul]

/-- **The mixed difference in the monoid ring.** The mixed difference is the value at
`∏ i, (aᵢ - 1)` of the additive extension `∑ g, n_g g ↦ ∑ g, n_g • f g` of `f` to `ℤ[G]`. -/
theorem mixedDifference_eq_sum_coeff (f : G → A) (a : ι → G) :
    mixedDifference f a =
      (∏ i, (MonoidAlgebra.of ℤ G (a i) - 1)).coeff.sum fun g n ↦ n • f g := by
  rw [mixedDifference_eq_linearCombination, Finsupp.linearCombination_apply]

/-- The mixed difference is symmetric in the family. -/
@[simp]
theorem mixedDifference_comp_equiv (f : G → A) (a : ι → G) (e : κ ≃ ι) :
    mixedDifference f (a ∘ e) = mixedDifference f a := by
  simp only [mixedDifference_eq_linearCombination, Function.comp_apply,
    e.prod_comp fun i ↦ MonoidAlgebra.of ℤ G (a i) - 1]

/-- The mixed difference along the empty family is the value at `1`. -/
@[simp]
theorem mixedDifference_of_isEmpty [IsEmpty ι] (f : G → A) (a : ι → G) :
    mixedDifference f a = f 1 := by
  rw [mixedDifference_eq_linearCombination, Fintype.prod_empty, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, one_smul]

/-- The mixed difference vanishes if a member of the family is `1`. -/
theorem mixedDifference_eq_zero_of_eq_one (f : G → A) {a : ι → G} {i : ι} (hi : a i = 1) :
    mixedDifference f a = 0 := by
  rw [mixedDifference_eq_linearCombination,
    prod_eq_zero (mem_univ i) (by rw [hi, map_one, sub_self]), MonoidAlgebra.coeff_zero, map_zero]

/-- The mixed difference along the image of a family under a homomorphism `φ` is that of the
composite with `φ`. -/
theorem mixedDifference_map (φ : G →* H) (f : H → A) (a : ι → G) :
    mixedDifference f (fun i ↦ φ (a i)) = mixedDifference (fun g ↦ f (φ g)) a := by
  simp only [mixedDifference_eq_sum, map_prod]

/-- The mixed difference is additive in the function. -/
theorem mixedDifference_add (f g : G → A) (a : ι → G) :
    mixedDifference (fun x ↦ f x + g x) a = mixedDifference f a + mixedDifference g a :=
  congrFun (fwdDiffList_add _ (fun x : Additive G ↦ f x.toMul) fun x ↦ g x.toMul) 0

/-- The mixed difference commutes with negating the function. -/
theorem mixedDifference_neg (f : G → A) (a : ι → G) :
    mixedDifference (fun x ↦ -f x) a = -mixedDifference f a :=
  congrFun (fwdDiffList_neg _ fun x : Additive G ↦ f x.toMul) 0

/-- The mixed difference commutes with subtracting functions. -/
theorem mixedDifference_sub (f g : G → A) (a : ι → G) :
    mixedDifference (fun x ↦ f x - g x) a = mixedDifference f a - mixedDifference g a := by
  simp only [sub_eq_add_neg, ← mixedDifference_neg, ← mixedDifference_add]

/-- Adding a member `c` to the family applies the difference operator `g ↦ f (c * g) - f g`. -/
theorem mixedDifference_option (f : G → A) (c : G) (a : ι → G) :
    mixedDifference f (fun o : Option ι ↦ o.elim c a) =
      mixedDifference (fun g ↦ f (c * g) - f g) a := by
  -- Multiplying by `c` in `ℤ[G]` replaces `f` by `g ↦ f (c * g)`.
  have h (x : MonoidAlgebra ℤ G) :
      Finsupp.linearCombination ℤ f (MonoidAlgebra.of ℤ G c * x).coeff =
        Finsupp.linearCombination ℤ (fun g ↦ f (c * g)) x.coeff := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mul_add, MonoidAlgebra.coeff_add, map_add, hx, hy]
    | single g n => simp [MonoidAlgebra.single_mul_single]
  rw [mixedDifference_sub, mixedDifference_eq_linearCombination,
    mixedDifference_eq_linearCombination, mixedDifference_eq_linearCombination,
    Fintype.prod_option, ← h, ← map_sub, ← MonoidAlgebra.coeff_sub, ← sub_one_mul]
  simp only [Option.elim]

/-- Adding a first entry `c` to a tuple applies the difference operator `g ↦ f (c * g) - f g`. -/
theorem mixedDifference_vecCons {n : ℕ} (f : G → A) (c : G) (a : Fin n → G) :
    mixedDifference f (Matrix.vecCons c a) = mixedDifference (fun g ↦ f (c * g) - f g) a := by
  rw [← mixedDifference_option, ← mixedDifference_comp_equiv f _ (finSuccEquiv n)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [Matrix.cons_val_zero, Function.comp_apply, finSuccEquiv_zero, Option.elim_none]
  · rw [Matrix.cons_val_succ, Function.comp_apply, finSuccEquiv_succ, Option.elim_some]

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
  simp only [mixedDifference_eq_linearCombination, Fintype.prod_option, Option.elim]
  have hring (x y p : MonoidAlgebra ℤ G) :
      (x * y - 1) * p = (x - 1) * p + (y - 1) * p + (y - 1) * ((x - 1) * p) := by ring
  rw [h, h, h, (MonoidAlgebra.of ℤ G).map_mul, hring, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_add, map_add, map_add]

end TauCeti
