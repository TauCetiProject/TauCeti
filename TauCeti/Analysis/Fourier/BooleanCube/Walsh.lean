/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.BigOperators.Pi
public import TauCeti.Data.Bool.Sign
public import TauCeti.Data.ZMod.IntUnitsPower
public import TauCeti.Data.ZMod.Two
public import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Walsh characters and the Walsh expansion on the Boolean cube

The *Boolean cube* is the additive group `ι → ZMod 2` of `ι`-indexed bit vectors. For a finite
set `S` of coordinates, the *Walsh character* `walsh S` sends `x` to `∏ i ∈ S, (-1) ^ x i`; under
the dictionary sending a bit `a` to the sign `(-1) ^ a`, it is the monomial `∏ i ∈ S, x i` on the
cube `{±1}^ι`. This file develops vector-valued expansions in these characters. Real-valued
functions recover the usual Fourier analysis of Boolean functions. The character kernel and
reconstruction specialize `CommGroup.sum_inv_mul_monoidHom_apply_eq_ite` and
`CommGroup.sum_inv_smul_sum_smul` via the classification of real cube characters.

## Main definitions

* `TauCeti.walsh S`: the Walsh character of a finite set `S` of coordinates.
* `TauCeti.walshAddChar S`: `walsh S` bundled as an additive character of the cube.
* `TauCeti.walshMonoidHomEquiv`: Walsh frequencies enumerate all real multiplicative
  characters of the cube.
* `TauCeti.walshCoeff f S`: the uniform average of `walsh S x • f x` for a vector-valued
  function `f` on a finite cube.

## Main results

* `TauCeti.walsh_add`, `TauCeti.walsh_zero`: `walsh S` is an additive character.
* `TauCeti.walsh_mul_walsh`: `walsh S * walsh T = walsh (S ∆ T)`.
* `TauCeti.existsUnique_walsh_eq_addChar`: on a finite cube every real additive character is
  `walsh S` for exactly one `S`.
* `TauCeti.expect_walsh`, `TauCeti.expect_walsh_mul_walsh`: the average of `walsh S` is `1` or
  `0` according as `S` is empty or not, and the Walsh characters are orthonormal.
* `TauCeti.walsh_signCubeEquiv`, `TauCeti.sum_prod_units_mul_prod_units`: on the sign vectors
  `ι → ℤˣ` the Walsh characters are the products of signs over the finite sets of coordinates, and
  their orthogonality as a sum over the sign vectors.
* `TauCeti.walsh_boolEquivZModTwo`: on the configurations `ι → Bool` the Walsh characters are the
  products of the signs `TauCeti.boolSign` of the bits.
* `TauCeti.sum_walsh_mul_walsh`: the character kernel is the cube cardinality on the
  diagonal and zero off it.
* `TauCeti.sum_walsh_smul_walshCoeff`: the Walsh expansion
  `∑ S, walsh S x • walshCoeff f S = f x`, with the uniqueness of its coefficients
  `TauCeti.walshCoeff_sum_walsh_smul` and `TauCeti.walshCoeff_injective`.

## References

* Hytönen, van Neerven, Veraar and Weis, *Analysis in Banach Spaces I*, §4.3, pp. 309–311,
  for vector-valued Walsh expansions.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Chapter 1: Definition 1.2, Facts 1.6, 1.7 and 1.12, Theorems 1.1 and 1.5,
  Proposition 1.8.
* R. de Wolf, *A Brief Introduction to Fourier Analysis on the Boolean Cube*, Theory of
  Computing Library, Graduate Surveys 1 (2008), Section 2.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*}

/-! ### Walsh characters -/

/-- The **Walsh character** of a finite set `S` of coordinates: the real function on the cube
`ι → ZMod 2` sending `x` to `∏ i ∈ S, (-1) ^ x i`. Its values are `±1`. -/
noncomputable def walsh (S : Finset ι) (x : ι → ZMod 2) : ℝ :=
  ∏ i ∈ S, (-1 : ℝ) ^ (x i).val

lemma walsh_def (S : Finset ι) (x : ι → ZMod 2) :
    walsh S x = ∏ i ∈ S, (-1 : ℝ) ^ (x i).val := (rfl)

@[simp] lemma walsh_empty : walsh (∅ : Finset ι) = 1 := by
  ext x
  simp [walsh_def]

lemma walsh_singleton (i : ι) (x : ι → ZMod 2) : walsh {i} x = (-1) ^ (x i).val := by
  simp [walsh_def]

/-- A singleton Walsh character is the corresponding coordinate sign. -/
theorem walsh_singleton_signCubeEquiv (ε : ι → ℤˣ) (i : ι) :
    walsh {i} (signCubeEquiv ι ε) = ((ε i : ℤ) : ℝ) := by
  rw [walsh_singleton, signCubeEquiv_apply]
  rcases Int.units_eq_one_or (ε i) with h | h <;>
    simp [h, additiveIntUnitsAddEquiv_apply, ZMod.val_one]

/-- On the sign vectors, a Walsh character is the product of the signs over its set of
coordinates. -/
@[simp] theorem walsh_signCubeEquiv (S : Finset ι) (ε : ι → ℤˣ) :
    walsh S (signCubeEquiv ι ε) = ∏ i ∈ S, ((ε i : ℤ) : ℝ) := by
  rw [walsh_def]
  exact prod_congr rfl fun i _ ↦ by rw [← walsh_singleton, walsh_singleton_signCubeEquiv]

/-- On the configurations `ι → Bool`, read as points of the cube by `boolEquivZModTwo` in every
coordinate, a Walsh character is the product of the signs of the bits over its set of
coordinates. -/
theorem walsh_boolEquivZModTwo (S : Finset ι) (x : ι → Bool) :
    walsh S (fun i ↦ boolEquivZModTwo (x i)) = ∏ i ∈ S, boolSign (x i) := by
  rw [walsh_def]
  refine prod_congr rfl fun i _ ↦ ?_
  cases x i <;> simp [ZMod.val_one]

/-- A singleton Walsh scalar action becomes the corresponding unit-sign action. -/
theorem walsh_singleton_signCubeEquiv_smul {E : Type*}
    [AddCommGroup E] [Module ℝ E] (ε : ι → ℤˣ) (i : ι) (v : E) :
    walsh {i} (signCubeEquiv ι ε) • v = ε i • v := by
  simp only [walsh_singleton_signCubeEquiv, Int.cast_smul_eq_zsmul, Units.smul_def]

/-- A degree-one Walsh sum becomes a signed sum under the sign-cube equivalence. -/
theorem sum_walsh_singleton_signCubeEquiv_smul [Fintype ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (ε : ι → ℤˣ) (v : ι → E) :
    (∑ i, walsh {i} (signCubeEquiv ι ε) • v i) = ∑ i, ε i • v i := by
  simp only [walsh_singleton_signCubeEquiv_smul]

/-- A coordinate function takes the same value at two points exactly when the points agree at
that coordinate. -/
@[simp] lemma walsh_singleton_eq_walsh_singleton_iff {i : ι} {x y : ι → ZMod 2} :
    walsh {i} x = walsh {i} y ↔ x i = y i := by
  rw [walsh_singleton, walsh_singleton]
  refine ⟨fun h ↦ eq_of_neg_one_pow_val_mul_eq (c := (1 : ℝ)) (by norm_num) ?_, fun h ↦ by rw [h]⟩
  rw [mul_one, mul_one, h]

lemma walsh_insert [DecidableEq ι] {i : ι} {S : Finset ι} (hi : i ∉ S) (x : ι → ZMod 2) :
    walsh (insert i S) x = (-1) ^ (x i).val * walsh S x :=
  prod_insert hi

/-- A Walsh character depends only on the coordinates in its set. -/
lemma dependsOn_walsh (S : Finset ι) : DependsOn (walsh S) (S : Set ι) :=
  fun _ _ h ↦ prod_congr rfl fun i hi ↦ by rw [h i hi]

@[simp] lemma walsh_zero (S : Finset ι) : walsh S 0 = 1 := by
  simp [walsh_def]

lemma walsh_add (S : Finset ι) (x y : ι → ZMod 2) :
    walsh S (x + y) = walsh S x * walsh S y := by
  simp only [walsh_def, Pi.add_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two]

@[simp] lemma walsh_mul_self (S : Finset ι) (x : ι → ZMod 2) : walsh S x * walsh S x = 1 := by
  simp [walsh_def, ← prod_mul_distrib, ← mul_pow]

@[simp] lemma walsh_sq (S : Finset ι) (x : ι → ZMod 2) : walsh S x ^ 2 = 1 := by
  rw [sq, walsh_mul_self]

/-- A Walsh character value is its own inverse. -/
@[simp] lemma inv_walsh (S : Finset ι) (x : ι → ZMod 2) : (walsh S x)⁻¹ = walsh S x :=
  inv_eq_of_mul_eq_one_left (walsh_mul_self S x)

/-- The Walsh characters are sign-valued. -/
lemma walsh_eq_one_or_eq_neg_one (S : Finset ι) (x : ι → ZMod 2) :
    walsh S x = 1 ∨ walsh S x = -1 :=
  mul_self_eq_one_iff.1 (walsh_mul_self S x)

@[simp] lemma abs_walsh (S : Finset ι) (x : ι → ZMod 2) : |walsh S x| = 1 := by
  rcases walsh_eq_one_or_eq_neg_one S x with h | h <;> simp [h]

lemma walsh_ne_zero (S : Finset ι) (x : ι → ZMod 2) : walsh S x ≠ 0 := by
  rcases walsh_eq_one_or_eq_neg_one S x with h | h <;> simp [h]

/-- The product of two Walsh characters is the Walsh character of the symmetric difference. -/
lemma walsh_mul_walsh [DecidableEq ι] (S T : Finset ι) (x : ι → ZMod 2) :
    walsh S x * walsh T x = walsh (symmDiff S T) x := by
  have hS := prod_inter_mul_prod_sdiff S T fun i ↦ (-1 : ℝ) ^ (x i).val
  have hT := prod_inter_mul_prod_sdiff T S fun i ↦ (-1 : ℝ) ^ (x i).val
  rw [inter_comm] at hT
  have hST : walsh (S ∩ T) x * walsh (S ∩ T) x = 1 := walsh_mul_self _ x
  rw [walsh_def, walsh_def, ← hS, ← hT, Finset.symmDiff_def, walsh_def,
    prod_union disjoint_sdiff_sdiff]
  simp only [walsh_def] at hST
  linear_combination (∏ i ∈ S \ T, (-1 : ℝ) ^ (x i).val) *
    (∏ i ∈ T \ S, (-1 : ℝ) ^ (x i).val) * hST

/-- A Walsh character at a point whose coordinates in `s` are taken from `y` and whose other
coordinates are taken from `x` is the product of its parts inside and outside `s`. -/
lemma walsh_piecewise [DecidableEq ι] (T s : Finset ι) (y x : ι → ZMod 2) :
    walsh T (s.piecewise y x) = walsh (T ∩ s) y * walsh (T \ s) x := by
  simp only [walsh_def]
  rw [← prod_piecewise]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s <;> simp [hi]

/-- The value of a Walsh character at the point with a single nonzero entry, at `i`: it is `-1`
if `i ∈ S` and `1` otherwise. -/
lemma walsh_single_one [DecidableEq ι] (S : Finset ι) (i : ι) :
    walsh S (Pi.single i 1) = if i ∈ S then -1 else 1 := by
  rw [walsh_def, ← prod_ite_eq' S i fun _ ↦ (-1 : ℝ)]
  refine prod_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne j i with rfl | hj
  · simp [ZMod.val_one]
  · simp [hj]

/-- Distinct finite sets of coordinates have distinct Walsh characters. -/
lemma walsh_injective : Function.Injective (walsh : Finset ι → (ι → ZMod 2) → ℝ) := by
  classical
  intro S T h
  ext i
  have hi := congrFun h (Pi.single i 1)
  rw [walsh_single_one, walsh_single_one] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp only [hS, hT, ite_true, ite_false] at hi ⊢
  all_goals norm_num at hi

@[simp] lemma walsh_inj {S T : Finset ι} : walsh S = walsh T ↔ S = T :=
  walsh_injective.eq_iff

/-- The Walsh character `walsh S` as an additive character of the cube `ι → ZMod 2`. -/
noncomputable def walshAddChar (S : Finset ι) : AddChar (ι → ZMod 2) ℝ where
  toFun := walsh S
  map_zero_eq_one' := walsh_zero S
  map_add_eq_mul' := walsh_add S

@[simp] lemma coe_walshAddChar (S : Finset ι) : ⇑(walshAddChar S) = walsh S := (rfl)

@[simp] lemma walshAddChar_eq_zero_iff {S : Finset ι} : walshAddChar S = 0 ↔ S = ∅ := by
  rw [← AddChar.coe_eq_one, coe_walshAddChar, ← walsh_empty, walsh_inj]

/-- **Classification of the real characters of the cube.** On a finite cube, every additive
character with real values is the Walsh character of exactly one set of coordinates. -/
theorem existsUnique_walsh_eq_addChar [Finite ι] (ψ : AddChar (ι → ZMod 2) ℝ) :
    ∃! S : Finset ι, ⇑ψ = walsh S := by
  classical
  have := Fintype.ofFinite ι
  -- A real character of the cube takes the values `±1` on the points `Pi.single i 1`.
  have hsign (i : ι) : ψ (Pi.single i 1) = 1 ∨ ψ (Pi.single i 1) = -1 := by
    refine mul_self_eq_one_iff.1 ?_
    rw [← AddChar.map_add_eq_mul, ← Pi.single_add, (by decide : (1 + 1 : ZMod 2) = 0),
      Pi.single_zero, AddChar.map_zero_eq_one]
  set S : Finset ι := {i | ψ (Pi.single i 1) = -1}
  -- Both `ψ` and `walsh S` are additive monoid homomorphisms into `Additive ℝ` that agree on
  -- the points with a single nonzero entry, so they agree everywhere.
  have hS : ⇑ψ = walsh S := by
    rw [← coe_walshAddChar, DFunLike.coe_fn_eq, ← AddChar.toAddMonoidHomEquiv.apply_eq_iff_eq]
    refine AddMonoidHom.functions_ext _ _ _ fun i a ↦ ?_
    simp only [AddChar.toAddMonoidHomEquiv_apply, coe_walshAddChar, EmbeddingLike.apply_eq_iff_eq]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by decide +revert
    · simp
    · rw [walsh_single_one]
      rcases hsign i with h | h <;> simp [S, h]
  exact ⟨S, hS, fun T hT ↦ walsh_injective (hT.symm.trans hS)⟩

/-- Flipping one coordinate subtracts twice that coordinate's term from a degree-one
Walsh sum. -/
theorem sum_walsh_singleton_add_single_smul [Fintype ι] [DecidableEq ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (v : ι → E) (x : ι → ZMod 2) (i : ι) :
    (∑ j, walsh {j} (x + Pi.single i 1) • v j) =
      (∑ j, walsh {j} x • v j) - 2 • (walsh {i} x • v i) := by
  have h (j : ι) : walsh {j} (x + Pi.single i 1) • v j =
      walsh {j} x • v j - if j = i then 2 • (walsh {i} x • v i) else 0 := by
    by_cases hj : j = i
    · subst j
      simp [walsh_add, walsh_single_one, two_smul, sub_eq_add_neg]
    · simp [walsh_add, walsh_single_one, hj, Ne.symm hj]
  simp_rw [h]
  simp [sum_sub_distrib]

/-! ### Averages of Walsh characters -/

section Fintype

variable [Fintype ι] [DecidableEq ι]

/-- The average of a Walsh character over the cube is `1` for the empty set and `0` otherwise. -/
lemma expect_walsh (S : Finset ι) : 𝔼 x, walsh S x = if S = ∅ then 1 else 0 := by
  simp_rw [← coe_walshAddChar, AddChar.expect_eq_ite, walshAddChar_eq_zero_iff]

/-- **Orthonormality of the Walsh characters.** -/
lemma expect_walsh_mul_walsh (S T : Finset ι) :
    𝔼 x, walsh S x * walsh T x = if S = T then 1 else 0 := by
  simp_rw [walsh_mul_walsh, expect_walsh, symmDiff_eq_empty]

/-- **Orthogonality of products of signs.** The sum over all sign vectors `ε : ι → ℤˣ` of the
product of `ε` over `S` and of `ε` over `T` is `2 ^ |ι|` if `S = T` and `0` otherwise. -/
theorem sum_prod_units_mul_prod_units (S T : Finset ι) :
    ∑ ε : ι → ℤˣ, (∏ i ∈ S, ((ε i : ℤ) : ℝ)) * ∏ i ∈ T, ((ε i : ℤ) : ℝ) =
      if S = T then 2 ^ Fintype.card ι else 0 := by
  have h := expect_walsh_mul_walsh S T
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by positivity),
    ← (signCubeEquiv ι).sum_comp] at h
  simpa using h

omit [DecidableEq ι] in
/-- The sum of all Walsh characters at `x` is `2 ^ n` at `x = 0` and vanishes elsewhere, where
`n` is the number of coordinates. -/
lemma sum_walsh (x : ι → ZMod 2) :
    ∑ S, walsh S x = if x = 0 then 2 ^ Fintype.card ι else 0 := by
  have h : ∑ S, walsh S x = ∏ i, (1 + (-1 : ℝ) ^ (x i).val) := by
    rw [prod_one_add, powerset_univ]
    simp only [walsh_def]
  rw [h]
  split_ifs with hx
  · subst hx
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    refine prod_eq_zero (mem_univ i) ?_
    generalize x i = a at hi
    obtain rfl : a = 1 := by decide +revert
    norm_num [ZMod.val_one]

omit [DecidableEq ι] in
/-- Walsh frequencies enumerate all real multiplicative characters of the cube. -/
noncomputable def walshMonoidHomEquiv :
    Finset ι ≃ (Multiplicative (ι → ZMod 2) →* ℝˣ) :=
  (Equiv.ofBijective walshAddChar ⟨fun S T h ↦ walsh_injective (congrArg DFunLike.coe h),
    fun ψ ↦ by
      obtain ⟨S, hS, _⟩ := existsUnique_walsh_eq_addChar ψ
      exact ⟨S, DFunLike.ext' hS.symm⟩⟩).trans
    (AddChar.toMonoidHomEquiv.trans MonoidHom.toHomUnitsMulEquiv.toEquiv)

omit [DecidableEq ι] in
/-- Evaluating the bundled character and coercing to ℝ gives the Walsh character at the
corresponding additive cube point. -/
@[simp] theorem walshMonoidHomEquiv_apply (S : Finset ι) (x : Multiplicative (ι → ZMod 2)) :
    (walshMonoidHomEquiv S x : ℝ) = walsh S x.toAdd := (rfl)

omit [Fintype ι] [DecidableEq ι] in
private local instance [Finite ι] :
    HasEnoughRootsOfUnity ℝ (Monoid.exponent (Multiplicative (ι → ZMod 2))) :=
  hasEnoughRootsOfUnity_multiplicative_pi_zmod_exponent ℝ 2

/-- The Walsh character kernel is the cardinality of the cube on the diagonal and zero off it. -/
theorem sum_walsh_mul_walsh (x y : ι → ZMod 2) :
    ∑ S, walsh S x * walsh S y =
      if x = y then (Fintype.card (ι → ZMod 2) : ℝ) else 0 := by
  have h := CommGroup.sum_inv_mul_monoidHom_apply_eq_ite (M := ℝ)
    (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  rw [← walshMonoidHomEquiv.sum_comp] at h
  simpa only [Units.val_inv_eq_inv_val, walshMonoidHomEquiv_apply, inv_walsh, toAdd_ofAdd,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, Equiv.apply_eq_iff_eq,
    eq_comm (a := y) (b := x)] using h

/-! ### Walsh coefficients -/

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Restrict real scalars locally to form finite averages without a group hypothesis. -/
private noncomputable local instance (priority := low) walshCoeffNNRatModule : Module ℚ≥0 E :=
  Module.compHom E (algebraMap ℚ≥0 ℝ)

/-- The **Walsh coefficient** of a vector-valued function on the cube: the uniform average
against `walsh S`. The real scalar action also covers complex spaces by restriction of scalars. -/
noncomputable def walshCoeff
    (f : (ι → ZMod 2) → E) (S : Finset ι) : E :=
  𝔼 x, walsh S x • f x

/-- The Walsh coefficient as a normalized finite sum. -/
lemma walshCoeff_eq_inv_card_smul_sum
    (f : (ι → ZMod 2) → E) (S : Finset ι) :
    walshCoeff f S = (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ • ∑ x, walsh S x • f x := by
  rw [walshCoeff, expect_univ, ← NNRat.cast_smul_eq_nnqsmul ℝ]
  simp

/-- The Walsh coefficient is the finite mean of the function weighted by its character. -/
lemma walshCoeff_eq_finiteMean {G : Type*} [AddCommGroup G] [Module ℝ G]
    (f : (ι → ZMod 2) → G) (S : Finset ι) :
    walshCoeff f S = finiteMean ℝ (fun x ↦ walsh S x • f x) := by
  rw [walshCoeff_eq_inv_card_smul_sum, finiteMean_eq_inv_smul_sum]

/-- For real-valued functions, the Walsh coefficient is the uniform average of the pointwise
product `f x * walsh S x`. -/
lemma walshCoeff_eq_expect_mul_walsh (f : (ι → ZMod 2) → ℝ) (S : Finset ι) :
    walshCoeff f S = 𝔼 x, f x * walsh S x := by
  simp [walshCoeff_eq_inv_card_smul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_comm]

/-- The coefficient at the empty set is the mean of the function. -/
@[simp] lemma walshCoeff_empty [Module ℚ≥0 E] (f : (ι → ZMod 2) → E) :
    walshCoeff f ∅ = 𝔼 x, f x := by
  simp [walshCoeff_eq_inv_card_smul_sum, expect_univ, ← NNRat.cast_smul_eq_nnqsmul ℝ]

@[simp] lemma walshCoeff_zero (S : Finset ι) : walshCoeff (0 : (ι → ZMod 2) → E) S = 0 := by
  simp [walshCoeff]

@[simp] lemma walshCoeff_add (f g : (ι → ZMod 2) → E) (S : Finset ι) :
    walshCoeff (f + g) S = walshCoeff f S + walshCoeff g S := by
  simp [walshCoeff, smul_add, expect_add_distrib]

/-- Walsh coefficients commute with distributive scalar actions commuting with real scalars. -/
@[simp] lemma walshCoeff_smul {𝕜 : Type*} [DistribSMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (c : 𝕜) (f : (ι → ZMod 2) → E) (S : Finset ι) :
    walshCoeff (c • f) S = c • walshCoeff f S := by
  rw [walshCoeff_eq_inv_card_smul_sum, walshCoeff_eq_inv_card_smul_sum, ← smul_comm (_ : ℝ) c]
  simp only [Pi.smul_apply, smul_comm (walsh S _) c, smul_sum]

@[simp] lemma walshCoeff_neg {G : Type*} [AddCommGroup G] [Module ℝ G]
    (f : (ι → ZMod 2) → G) (S : Finset ι) :
    walshCoeff (-f) S = -walshCoeff f S := by
  simpa using walshCoeff_smul (-1 : ℝ) f S

@[simp] lemma walshCoeff_sub {G : Type*} [AddCommGroup G] [Module ℝ G]
    (f g : (ι → ZMod 2) → G) (S : Finset ι) :
    walshCoeff (f - g) S = walshCoeff f S - walshCoeff g S := by
  simp [sub_eq_add_neg]

/-- Translating a function on the cube scales each Walsh coefficient by its character. -/
lemma walshCoeff_add_right (f : (ι → ZMod 2) → E) (a : ι → ZMod 2) (S : Finset ι) :
    walshCoeff (fun x ↦ f (x + a)) S = walsh S a • walshCoeff f S := by
  rw [walshCoeff, walshCoeff, smul_expect]
  refine Fintype.expect_equiv (Equiv.addRight a) _ _ fun x ↦ ?_
  simp only [Equiv.coe_addRight, walsh_add, smul_smul, mul_left_comm (walsh S a),
    walsh_mul_self, mul_one]

/-- An even cube function has vanishing Walsh coefficients at odd degrees. -/
theorem walshCoeff_eq_zero_of_add_one_eq_of_odd {G : Type*}
    [AddCommGroup G] [Module ℝ G] {f : (ι → ZMod 2) → G}
    (hf : ∀ x, f (x + 1) = f x) {S : Finset ι} (hS : Odd S.card) :
    walshCoeff f S = 0 := by
  have hw : walsh S (1 : ι → ZMod 2) = -1 := by
    simpa [walsh_def, ZMod.val_one_eq_one_mod] using hS.neg_one_pow (α := ℝ)
  have he := walshCoeff_add_right f 1 S
  simp only [hf, hw, neg_one_smul] at he
  have hz : (2 : ℝ) • walshCoeff f S = 0 := by
    rw [two_smul]
    exact (congrArg (· + walshCoeff f S) he).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The Walsh coefficient at `S` of the directional Laplacian
`x ↦ (2 : ℝ)⁻¹ • (f x - f (x + Pi.single i 1))` is `walshCoeff f S` if `i ∈ S` and
`0` otherwise. -/
@[simp] theorem walshCoeff_half_smul_sub_add_single {G : Type*} [AddCommGroup G] [Module ℝ G]
    (i : ι) (f : (ι → ZMod 2) → G) (S : Finset ι) :
    walshCoeff (fun x ↦ (2 : ℝ)⁻¹ • (f x - f (x + Pi.single i 1))) S =
      if i ∈ S then walshCoeff f S else 0 := by
  have hL : (fun x ↦ (2 : ℝ)⁻¹ • (f x - f (x + Pi.single i 1))) =
      (2 : ℝ)⁻¹ • (f - fun x ↦ f (x + Pi.single i 1)) := rfl
  rw [hL, walshCoeff_smul, walshCoeff_sub, walshCoeff_add_right, walsh_single_one]
  split_ifs
  · simp only [neg_one_smul, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  · simp

lemma walshCoeff_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → ZMod 2) → E) (S : Finset ι) :
    walshCoeff (∑ k ∈ s, f k) S = ∑ k ∈ s, walshCoeff (f k) S := by
  simp only [walshCoeff, Finset.sum_apply, smul_sum]
  exact expect_sum_comm _ _ _

/-- The Walsh coefficients of a Walsh character. -/
@[simp] lemma walshCoeff_walsh (S T : Finset ι) :
    walshCoeff (walsh T) S = if S = T then 1 else 0 := by
  simp only [walshCoeff_eq_expect_mul_walsh, expect_walsh_mul_walsh, @eq_comm _ T]

/-- Linear maps commute with vector-valued Walsh coefficients. -/
theorem _root_.LinearMap.map_walshCoeff {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (f : (ι → ZMod 2) → E) (S : Finset ι) :
    L (walshCoeff f S) = walshCoeff (fun x ↦ L (f x)) S := by
  let : Module ℚ≥0 F := Module.compHom F (algebraMap ℚ≥0 ℝ)
  simpa only [walshCoeff, LinearMap.restrictScalars_apply, L.map_smul] using
    map_expect (L.restrictScalars ℚ≥0) (fun x ↦ walsh S x • f x) univ

/-- The coefficient of a single vector-valued Walsh term. -/
@[simp] theorem walshCoeff_walsh_smul (v : E) (S T : Finset ι) :
    walshCoeff (fun x ↦ walsh T x • v) S = if S = T then v else 0 := by
  have h : walshCoeff (fun x ↦ walsh T x • v) S = walshCoeff (walsh T) S • v := by
    simp [walshCoeff_eq_inv_card_smul_sum, smul_smul, ← sum_smul]
  rw [h, walshCoeff_walsh]
  split_ifs <;> simp

/-- The Walsh coefficients of a constant function vanish away from the empty set. -/
@[simp] lemma walshCoeff_const (c : E) (S : Finset ι) :
    walshCoeff (fun _ ↦ c) S = if S = ∅ then c else 0 := by
  simpa using walshCoeff_walsh_smul c S ∅

/-- The coefficient of a finite Walsh sum collects the terms at the requested frequency. -/
theorem walshCoeff_sum_walsh_smul_finset {κ : Type*} (s : Finset κ)
    (T : κ → Finset ι) (v : κ → E) (S : Finset ι) :
    walshCoeff (fun x ↦ ∑ k ∈ s, walsh (T k) x • v k) S =
      ∑ k ∈ s, if S = T k then v k else 0 := by
  rw [← Finset.sum_fn, walshCoeff_sum]
  simp only [walshCoeff_walsh_smul]

/-- Taking the coefficient at `S` of the synthesized function returns the prescribed `c S`. -/
@[simp] theorem walshCoeff_sum_walsh_smul (c : Finset ι → E) (S : Finset ι) :
    walshCoeff (fun x ↦ ∑ T, walsh T x • c T) S = c S := by
  simp [walshCoeff_sum_walsh_smul_finset]

/-- Every vector-valued function on the finite cube equals its Walsh expansion. -/
@[simp] theorem sum_walsh_smul_walshCoeff (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    ∑ S, walsh S x • walshCoeff f S = f x := by
  have h := CommGroup.sum_inv_smul_sum_smul (M := ℝ)
    (fun y : Multiplicative (ι → ZMod 2) ↦ f y.toAdd) (Multiplicative.ofAdd x)
  rw [← walshMonoidHomEquiv.sum_comp] at h
  simp only [Units.val_inv_eq_inv_val, walshMonoidHomEquiv_apply, inv_walsh, toAdd_ofAdd,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative] at h
  have hsum (S : Finset ι) :
      (∑ y : Multiplicative (ι → ZMod 2), walsh S y.toAdd • f y.toAdd) =
        ∑ y, walsh S y • f y :=
          Multiplicative.toAdd.sum_comp (fun y : ι → ZMod 2 ↦ walsh S y • f y)
  simp_rw [hsum] at h
  simp only [walshCoeff_eq_inv_card_smul_sum, smul_comm _ (Fintype.card (ι → ZMod 2) : ℝ)⁻¹,
    ← smul_sum]
  rw [h]
  exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero) _

/-- If a function is a Walsh expansion, its coefficients are its Walsh coefficients. -/
lemma eq_walshCoeff_of_forall_eq_sum {f : (ι → ZMod 2) → E} {c : Finset ι → E}
    (h : ∀ x, f x = ∑ S, walsh S x • c S) (S : Finset ι) : c S = walshCoeff f S := by
  rw [funext h, walshCoeff_sum_walsh_smul]

/-- A vector-valued function on the cube is determined by its Walsh coefficients. -/
lemma walshCoeff_injective :
    Function.Injective (walshCoeff : ((ι → ZMod 2) → E) → Finset ι → E) := by
  intro f g h
  ext x
  rw [← sum_walsh_smul_walshCoeff f, ← sum_walsh_smul_walshCoeff g, h]

@[simp] lemma walshCoeff_inj {f g : (ι → ZMod 2) → E} : walshCoeff f = walshCoeff g ↔ f = g :=
  walshCoeff_injective.eq_iff

/-- A function supported at one Walsh frequency is that character times its coefficient. -/
lemma eq_walsh_smul_walshCoeff {f : (ι → ZMod 2) → E} {T : Finset ι}
    (h : ∀ S, S ≠ T → walshCoeff f S = 0) :
    f = fun x ↦ walsh T x • walshCoeff f T := by
  refine walshCoeff_injective (funext fun S ↦ ?_)
  rw [walshCoeff_walsh_smul]
  split_ifs with hS
  · simp [hS]
  · exact h S hS

end Fintype

end TauCeti
