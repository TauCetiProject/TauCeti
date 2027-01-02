/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.Algebra.Lie.SpecialLinear.Root.Base

/-!
# The diagonal Cartan subalgebra and the positive base of `sl₂`

The rank-one model of the Cartan decomposition. Let `R` be a commutative ring and
`L = sl (Fin 2) R`, with standard basis `e = E₀₁`, `f = E₁₀`, `h = E₀₀ - E₁₁`. The diagonal matrices
`H` of `L` form the line spanned by `h`.

* Over every commutative ring, `H` is abelian and acts triangularizably on `L`. It is a Cartan
  subalgebra when `2` is regular.
* Over a nontrivial commutative ring, the weight `α` takes a diagonal matrix to twice its top entry,
  so `α(h) = 2`. The matrix `e` lies in the weight space of `α`, and `f` in that of `-α`. The weight
  `α` is nonzero, that is, a root, when `2 ≠ 0`.
* Over a domain, every nonzero weight is `±α`.
* Over a field `K` of characteristic zero, the coroot of `α` is `h`, and the single root `α` is a
  base of the root system. This pins down a concrete instance of the data `(H, b)` that the general
  highest-weight theory is stated over, so that it can be evaluated in rank one.

No algebraic closure is assumed. The diagonal matrices, their triangularizable action, the weight
`α` and the base are the rank-one cases of `TauCeti.specialLinearDiagonalCartan`,
`TauCeti.instIsTriangularizableSpecialLinearDiagonalCartan`, `TauCeti.specialLinearRoot` and
`TauCeti.specialLinearPositiveBase`.

## Main definitions

* `TauCeti.slTwoDiagonalCartan`: the diagonal matrices of `sl (Fin 2) R`.
* `TauCeti.slTwoCartanGenerator`: the element `h` of the diagonal Cartan.
* `TauCeti.slTwoWeight`: the weight taking the value `t` at `h`.
* `TauCeti.slTwoRoot`: the weight `α`, for nontrivial `R`.
* `TauCeti.slTwoRootIndex`: `α` as an element of the set of roots, over a field in which `2 ≠ 0`. In
  characteristic zero, this set indexes the root system.
* `TauCeti.slTwoPositiveBase`: the base `{α}` of the root system, over a field of characteristic
  zero.

## Main results

Over a commutative ring `R`:

* `TauCeti.mem_slTwoDiagonalCartan_iff`: the diagonal Cartan is the line spanned by `h`.
* `TauCeti.slTwoDiagonalCartan_isCartan`: it is a Cartan subalgebra when `2` is regular.
* `TauCeti.slTwoDiagonalCartan_isTriangularizable`: it acts triangularizably on `sl (Fin 2) R`.
* `TauCeti.slTwoRoot_isNonZero`: for nontrivial `R`, `α` is nonzero when `2 ≠ 0`.

Over a domain:

* `TauCeti.eq_slTwoRoot_or_eq_neg_slTwoRoot`: a nonzero weight of the adjoint action is `±α`.

Over a field of characteristic zero:

* `TauCeti.slTwoPositiveBase_positive_generator`: the base selects `e` as positive.
* `TauCeti.coroot_slTwoRoot`: the coroot of `α` is `h`.
* `TauCeti.rootSystem_root_slTwoRootIndex`: the simple root, read in the root system, is the
  weight `2`.
* `TauCeti.weylVector_slTwoPositiveBase`: the Weyl vector is the weight `1`.
* `TauCeti.posRootsFinset_slTwoPositiveBase` and `TauCeti.weylDenominator_slTwoPositiveBase`: `α`
  is the only positive root, so the Weyl denominator is `1 - e^{-α}`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §7 and §8.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRing

variable (R : Type*) [CommRing R]

/-- The diagonal matrices of `sl (Fin 2) R`, spanned by `h = E₀₀ - E₁₁`: the rank-one case of
`TauCeti.specialLinearDiagonalCartan`. -/
def slTwoDiagonalCartan : LieSubalgebra R (SpecialLinear.sl (Fin 2) R) :=
  specialLinearDiagonalCartan 1 R

variable {R}

/-- Membership in the diagonal Cartan is diagonality of the matrix. -/
theorem mem_slTwoDiagonalCartan_iff_isDiag {x : SpecialLinear.sl (Fin 2) R} :
    x ∈ slTwoDiagonalCartan R ↔ (x : Matrix (Fin 2) (Fin 2) R).IsDiag := by
  rw [slTwoDiagonalCartan]
  exact mem_specialLinearDiagonalCartan_iff 1 R x

/-- An element of the diagonal Cartan is its top diagonal entry times `h = E₀₀ - E₁₁`. -/
theorem eq_smul_singleSubSingle_of_mem_slTwoDiagonalCartan {x : SpecialLinear.sl (Fin 2) R}
    (hx : x ∈ slTwoDiagonalCartan R) :
    x = x.val 0 0 • SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : R) := by
  have hd := mem_slTwoDiagonalCartan_iff_isDiag.mp hx
  have h₁ : x.val 0 1 = 0 := hd zero_ne_one
  have h₂ : x.val 1 0 = 0 := hd one_ne_zero
  conv_lhs => rw [eq_smul_single_add_smul_single_add_smul_singleSubSingle x (zero_ne_one' (Fin 2))]
  rw [h₁, h₂, zero_smul, zero_smul, zero_add, zero_add]

/-- The multiples of `h = E₀₀ - E₁₁` lie in the diagonal Cartan. -/
theorem singleSubSingle_mem_slTwoDiagonalCartan (a : R) :
    SpecialLinear.singleSubSingle (0 : Fin 2) 1 a ∈ slTwoDiagonalCartan R := by
  rw [slTwoDiagonalCartan]
  exact singleSubSingle_mem_specialLinearDiagonalCartan (r := 1) 0 1 a

/-- **The diagonal Cartan is the line spanned by `h = E₀₀ - E₁₁`.** -/
theorem mem_slTwoDiagonalCartan_iff {x : SpecialLinear.sl (Fin 2) R} :
    x ∈ slTwoDiagonalCartan R ↔
      ∃ a : R, x = a • SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : R) :=
  ⟨fun hx ↦ ⟨_, eq_smul_singleSubSingle_of_mem_slTwoDiagonalCartan hx⟩, fun ⟨a, ha⟩ ↦
    ha ▸ (slTwoDiagonalCartan R).smul_mem a (singleSubSingle_mem_slTwoDiagonalCartan 1)⟩

instance : IsLieAbelian (slTwoDiagonalCartan R) :=
  inferInstanceAs (IsLieAbelian (specialLinearDiagonalCartan 1 R))

/-- The top diagonal entry of `h = E₀₀ - E₁₁` is `1`. -/
private theorem val_singleSubSingle_zero_zero :
    (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : R)).val 0 0 = 1 := by
  simp [SpecialLinear.val_singleSubSingle]

variable (R) in
/-- The element `h = E₀₀ - E₁₁`, as an element of the diagonal Cartan. -/
def slTwoCartanGenerator : slTwoDiagonalCartan R :=
  ⟨SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : R), singleSubSingle_mem_slTwoDiagonalCartan 1⟩

/-- The element `slTwoCartanGenerator` of the Cartan is `E₀₀ - E₁₁`. -/
@[simp]
theorem coe_slTwoCartanGenerator :
    (slTwoCartanGenerator R : SpecialLinear.sl (Fin 2) R) =
      SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : R) := (rfl)

/-- An element of the diagonal Cartan is its top diagonal entry times `h`. -/
theorem eq_smul_slTwoCartanGenerator (x : slTwoDiagonalCartan R) :
    x = x.val.val 0 0 • slTwoCartanGenerator R :=
  Subtype.ext (eq_smul_singleSubSingle_of_mem_slTwoDiagonalCartan x.property)

/-- A linear form on the diagonal Cartan is determined by its value at `h`. -/
theorem dual_ext_slTwoCartanGenerator {lam mu : Module.Dual R (slTwoDiagonalCartan R)}
    (h : lam (slTwoCartanGenerator R) = mu (slTwoCartanGenerator R)) : lam = mu :=
  LinearMap.ext fun x ↦ by
    rw [eq_smul_slTwoCartanGenerator x, map_smul, map_smul, h]

/-- The weight of the diagonal Cartan taking the value `t` at `h`: it sends a diagonal matrix to
`t` times its top entry. -/
def slTwoWeight (t : R) : Module.Dual R (slTwoDiagonalCartan R) where
  toFun x := t * x.val.val 0 0
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp [mul_left_comm]

/-- The defining property of `slTwoWeight`. -/
@[simp]
theorem slTwoWeight_slTwoCartanGenerator (t : R) :
    slTwoWeight t (slTwoCartanGenerator R) = t := by
  simp [slTwoWeight, SpecialLinear.val_singleSubSingle]

/-- A weight of the diagonal Cartan is determined by its value at `h`. -/
theorem slTwoWeight_injective : Function.Injective (slTwoWeight (R := R)) := fun s t h ↦ by
  simpa using congr($h (slTwoCartanGenerator R))

/-- Two weights `slTwoWeight` agree exactly when their values at `h` do. -/
@[simp]
theorem slTwoWeight_inj {s t : R} : slTwoWeight s = slTwoWeight t ↔ s = t :=
  slTwoWeight_injective.eq_iff

/-- `slTwoWeight` is additive in its value at `h`. -/
theorem slTwoWeight_add (s t : R) : slTwoWeight (s + t) = slTwoWeight s + slTwoWeight t :=
  dual_ext_slTwoCartanGenerator <| by simp

/-- `slTwoWeight` commutes with subtraction of the values at `h`. -/
theorem slTwoWeight_sub (s t : R) : slTwoWeight (s - t) = slTwoWeight s - slTwoWeight t :=
  dual_ext_slTwoCartanGenerator <| by simp

/-- `m • slTwoWeight t` is the weight `m t`. -/
theorem nsmul_slTwoWeight (m : ℕ) (t : R) : m • slTwoWeight t = slTwoWeight (m * t) :=
  dual_ext_slTwoCartanGenerator <| by simp

/-- The `j`-th rung of the string of `α = 2` above the weight `t` is the weight `t + 2j`. -/
theorem slTwoWeight_add_nsmul (t : R) (j : ℕ) :
    slTwoWeight t + j • slTwoWeight 2 = slTwoWeight (t + 2 * j) := by
  rw [nsmul_slTwoWeight, slTwoWeight_add, mul_comm]

variable (R)

/-- **The diagonal matrices are a Cartan subalgebra of `sl₂`** when `2` is regular: the
rank-one case of `TauCeti.instIsCartanSubalgebraSpecialLinearDiagonalCartan`. -/
instance slTwoDiagonalCartan_isCartan [Fact (IsRegular (2 : R))] :
    (slTwoDiagonalCartan R).IsCartanSubalgebra :=
  inferInstanceAs (specialLinearDiagonalCartan 1 R).IsCartanSubalgebra

/-- Over a ring without zero divisors, nonvanishing of `2` supplies the regularity needed by
`TauCeti.slTwoDiagonalCartan_isCartan`. -/
instance (priority := low) slTwoDiagonalCartan_isCartan_of_noZeroDivisors
    [NoZeroDivisors R] [NeZero (2 : R)] : (slTwoDiagonalCartan R).IsCartanSubalgebra :=
  inferInstanceAs (specialLinearDiagonalCartan 1 R).IsCartanSubalgebra

/-- **The diagonal Cartan of `sl₂` is split over every commutative ring**: `e`, `f` and `h` are
simultaneous eigenvectors spanning `sl₂`, so no algebraic closure is needed. Over a ring with zero
divisors the weight spaces can intersect, so their sum need not be direct; over a domain it is, by
Mathlib's `LieModule.iSupIndep_genWeightSpace`. This is the rank-one case of
`TauCeti.instIsTriangularizableSpecialLinearDiagonalCartan`. -/
instance slTwoDiagonalCartan_isTriangularizable :
    LieModule.IsTriangularizable R (slTwoDiagonalCartan R) (SpecialLinear.sl (Fin 2) R) := by
  unfold slTwoDiagonalCartan
  exact instIsTriangularizableSpecialLinearDiagonalCartan (r := 1)

variable [Nontrivial R]

/-- **The weight `α` of `e = E₀₁`** for the diagonal Cartan of `sl₂`: it sends a diagonal matrix to
twice its top entry, so that it takes `h = E₀₀ - E₁₁` to `2`. -/
noncomputable def slTwoRoot : Weight R (slTwoDiagonalCartan R) (SpecialLinear.sl (Fin 2) R) :=
  specialLinearRoot 1 R 0 1 zero_ne_one

variable {R}

/-- The value of `α` is the difference of the two diagonal entries. -/
private theorem slTwoRoot_apply_eq_sub (x : slTwoDiagonalCartan R) :
    slTwoRoot R x = x.val.val 0 0 - x.val.val 1 1 := by
  have h (y : specialLinearDiagonalCartan 1 R) :
      specialLinearRoot 1 R 0 1 zero_ne_one y = y.val.val 0 0 - y.val.val 1 1 := by
    rw [specialLinearRoot_apply, specialLinearEpsilon_apply, specialLinearEpsilon_apply]
  -- By definition, `slTwoRoot R` is this root of `slTwoDiagonalCartan R`, which is
  -- `specialLinearDiagonalCartan 1 R`.
  exact h x

/-- The value of `α` is twice the top diagonal entry. -/
@[simp]
theorem slTwoRoot_apply (x : slTwoDiagonalCartan R) : slTwoRoot R x = 2 * x.val.val 0 0 := by
  rw [slTwoRoot_apply_eq_sub, val_one_one_eq_neg_val_zero_zero]
  ring

/-- `α(h) = 2`. -/
theorem slTwoRoot_slTwoCartanGenerator : slTwoRoot R (slTwoCartanGenerator R) = 2 := by
  rw [slTwoRoot_apply, coe_slTwoCartanGenerator, val_singleSubSingle_zero_zero, mul_one]

/-- If `2 ≠ 0`, then `α` is a nonzero weight, that is, a root. -/
theorem slTwoRoot_isNonZero [NeZero (2 : R)] : (slTwoRoot R).IsNonZero := by
  unfold slTwoRoot slTwoDiagonalCartan
  exact specialLinearRoot_isNonZero (r := 1) (.inr two_ne_zero) zero_ne_one

/-- `e = E₀₁` lies in the weight space of `α`. -/
theorem single_zero_one_mem_rootSpace_slTwoRoot (c : R) :
    SpecialLinear.single (0 : Fin 2) 1 zero_ne_one c ∈
      rootSpace (slTwoDiagonalCartan R) (slTwoRoot R) := by
  unfold slTwoRoot slTwoDiagonalCartan
  exact single_mem_rootSpace_specialLinearRoot (r := 1) zero_ne_one c

/-- `f = E₁₀` lies in the weight space of `-α`. -/
theorem single_one_zero_mem_rootSpace_neg_slTwoRoot (c : R) :
    SpecialLinear.single (1 : Fin 2) 0 one_ne_zero c ∈
      rootSpace (slTwoDiagonalCartan R) (-slTwoRoot R) := by
  unfold slTwoRoot slTwoDiagonalCartan
  exact single_mem_rootSpace_neg_specialLinearRoot (r := 1) zero_ne_one c

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A weight of the adjoint action is linear: its value at `x` is the top entry of `x` times its
value at `h`. -/
private theorem weight_apply_eq_mul
    (χ : Weight R (slTwoDiagonalCartan R) (SpecialLinear.sl (Fin 2) R))
    (x : slTwoDiagonalCartan R) :
    χ x = x.val.val 0 0 * χ (slTwoCartanGenerator R) := by
  rw [← Weight.toLinear_apply, ← Weight.toLinear_apply, ← smul_eq_mul, ← map_smul,
    ← eq_smul_slTwoCartanGenerator]

/-- A weight of the adjoint action is determined by its value at `h`. -/
theorem weight_ext_slTwoCartanGenerator {χ ψ : Weight R (slTwoDiagonalCartan R)
    (SpecialLinear.sl (Fin 2) R)} (h : χ (slTwoCartanGenerator R) = ψ (slTwoCartanGenerator R)) :
    χ = ψ :=
  Weight.ext fun x ↦ by rw [weight_apply_eq_mul χ, weight_apply_eq_mul ψ, h]

/-- The weight `α`, as a linear form on the diagonal Cartan, is the weight `2`. -/
theorem toLinear_slTwoRoot : (slTwoRoot R).toLinear = slTwoWeight (2 : R) :=
  dual_ext_slTwoCartanGenerator <| by
    rw [Weight.toLinear_apply, slTwoRoot_slTwoCartanGenerator, slTwoWeight_slTwoCartanGenerator]

/-- **The weights of the adjoint action**: a nonzero weight of the diagonal Cartan is `±α`. The
negative is stated for the underlying functions, because Mathlib negates weights only for Killing
Lie algebras. -/
theorem eq_slTwoRoot_or_eq_neg_slTwoRoot {χ : Weight R (slTwoDiagonalCartan R)
    (SpecialLinear.sl (Fin 2) R)} (hχ : χ.IsNonZero) : χ = slTwoRoot R ∨ ⇑χ = -⇑(slTwoRoot R) := by
  unfold slTwoRoot slTwoDiagonalCartan at *
  obtain ⟨i, j, hij, h⟩ := exists_eq_specialLinearRoot (r := 1) hχ
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact .inl h
  · rw [neg_coe_specialLinearRoot]
    exact .inr (congrArg DFunLike.coe h)
  · exact absurd rfl hij

end Domain

section NeZeroTwo

variable {K : Type*} [Field K] [NeZero (2 : K)]

variable (K) in
/-- The root `α` as an element of the finite set `LieSubalgebra.root` of roots. In characteristic
zero, this set indexes the root system. -/
noncomputable def slTwoRootIndex :
    (LieSubalgebra.root : Finset (Weight K (slTwoDiagonalCartan K)
      (SpecialLinear.sl (Fin 2) K))) :=
  specialLinearRootIndex 1 K 0 1 zero_ne_one

/-- The weight underlying `slTwoRootIndex` is `α`. -/
@[simp]
theorem coe_slTwoRootIndex : (slTwoRootIndex K : Weight K (slTwoDiagonalCartan K)
    (SpecialLinear.sl (Fin 2) K)) = slTwoRoot K := by
  unfold slTwoRootIndex slTwoRoot slTwoDiagonalCartan
  exact coe_specialLinearRootIndex (r := 1) zero_ne_one

end NeZeroTwo

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- The root index of `-α` is the reflection of `α` in itself. -/
theorem eq_reflectionPerm_slTwoRootIndex
    {i : (LieSubalgebra.root : Finset (Weight K (slTwoDiagonalCartan K)
      (SpecialLinear.sl (Fin 2) K)))} (h : (i : Weight K (slTwoDiagonalCartan K)
        (SpecialLinear.sl (Fin 2) K)) = -slTwoRoot K) :
    i = (IsKilling.rootSystem (slTwoDiagonalCartan K)).reflectionPerm (slTwoRootIndex K)
      (slTwoRootIndex K) :=
  (IsKilling.rootSystem (slTwoDiagonalCartan K)).root.injective <| by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      IsKilling.rootSystem_root_apply, IsKilling.rootSystem_root_apply, coe_slTwoRootIndex, h]
    exact Weight.toLinear_neg

/-- Every root index is `α` or the reflection of `α` in itself, which is `-α`. -/
theorem eq_slTwoRootIndex_or_eq_reflectionPerm
    (i : (LieSubalgebra.root : Finset (Weight K (slTwoDiagonalCartan K)
      (SpecialLinear.sl (Fin 2) K)))) :
    i = slTwoRootIndex K ∨
      i = (IsKilling.rootSystem (slTwoDiagonalCartan K)).reflectionPerm (slTwoRootIndex K)
        (slTwoRootIndex K) :=
  (eq_slTwoRoot_or_eq_neg_slTwoRoot (LieSubalgebra.isNonZero_coe_root i)).imp
    (fun h ↦ Subtype.ext (h.trans coe_slTwoRootIndex.symm))
    (fun h ↦ eq_reflectionPerm_slTwoRootIndex <|
      DFunLike.coe_injective (h.trans Weight.coe_neg.symm))

variable (K) in
/-- **The positive base of `sl₂`**: the single simple root `α`, whose root space contains
`e = E₀₁` (`TauCeti.slTwoPositiveBase_positive_generator`). -/
noncomputable def slTwoPositiveBase :
    (IsKilling.rootSystem (slTwoDiagonalCartan K)).Base :=
  specialLinearPositiveBase 1 K

/-- The base has the single simple root `α`. -/
@[simp]
theorem slTwoPositiveBase_support : (slTwoPositiveBase K).support = {slTwoRootIndex K} := by
  unfold slTwoPositiveBase slTwoRootIndex slTwoDiagonalCartan
  ext i
  rw [Finset.mem_singleton, mem_specialLinearPositiveBase_support_iff, Fin.exists_fin_one,
    eq_comm]
  simp only [specialLinearSimpleRootIndex_def, Fin.castSucc_zero, Fin.succ_zero_eq_one]

/-- The root `α` is simple. -/
theorem slTwoRootIndex_mem_support : slTwoRootIndex K ∈ (slTwoPositiveBase K).support := by
  rw [slTwoPositiveBase_support]
  exact Finset.mem_singleton_self _

/-- The base `slTwoPositiveBase` selects `e = E₀₁` as positive. -/
theorem slTwoPositiveBase_positive_generator :
    ∃ i ∈ (slTwoPositiveBase K).support,
      SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K) ∈
        rootSpace (slTwoDiagonalCartan K)
          ((IsKilling.rootSystem (slTwoDiagonalCartan K)).root i) :=
  ⟨slTwoRootIndex K, slTwoRootIndex_mem_support, by
    rw [IsKilling.rootSystem_root_apply, coe_slTwoRootIndex, Weight.coe_coe]
    exact single_zero_one_mem_rootSpace_slTwoRoot 1⟩

/-- The coroot of the simple root is `h = E₀₀ - E₁₁`. -/
@[simp]
theorem coroot_slTwoRoot : IsKilling.coroot (slTwoRoot K) = slTwoCartanGenerator K := by
  ext1
  rw [coe_slTwoCartanGenerator]
  unfold slTwoRoot slTwoDiagonalCartan
  exact coe_coroot_specialLinearRoot (r := 1) zero_ne_one

/-- The simple root of `sl₂`, as an element of the root system, is the weight `2`. -/
theorem rootSystem_root_slTwoRootIndex :
    (IsKilling.rootSystem (slTwoDiagonalCartan K)).root (slTwoRootIndex K) = slTwoWeight 2 := by
  rw [IsKilling.rootSystem_root_apply, coe_slTwoRootIndex, toLinear_slTwoRoot]

/-- The value of a linear form at `h` is its pairing with the coroot of the simple root. -/
theorem coroot'_slTwoRootIndex (lam : Module.Dual K (slTwoDiagonalCartan K)) :
    (IsKilling.rootSystem (slTwoDiagonalCartan K)).coroot' (slTwoRootIndex K) lam =
      lam (slTwoCartanGenerator K) := by
  rw [LinearMap.flip_apply, IsKilling.rootSystem_toLinearMap_apply,
    IsKilling.rootSystem_coroot_apply, coe_slTwoRootIndex, coroot_slTwoRoot]

/-- The value of the Weyl vector at `h` is `1`. -/
@[simp]
theorem weylVector_slTwoCartanGenerator :
    weylVector (IsKilling.rootSystem (slTwoDiagonalCartan K)) (slTwoPositiveBase K)
      (slTwoCartanGenerator K) = 1 := by
  rw [← coroot'_slTwoRootIndex, coroot'_weylVector _ _ slTwoRootIndex_mem_support]

/-- **The Weyl vector of `sl₂` is the weight `1`**, half the simple root. -/
theorem weylVector_slTwoPositiveBase :
    weylVector (IsKilling.rootSystem (slTwoDiagonalCartan K)) (slTwoPositiveBase K) =
      slTwoWeight 1 :=
  dual_ext_slTwoCartanGenerator <| by simp

/-! ### The positive roots and the Weyl denominator -/

/-- **The only positive root of `sl₂` is the simple root `α`.** -/
theorem posRootsFinset_slTwoPositiveBase :
    posRootsFinset (IsKilling.rootSystem (slTwoDiagonalCartan K)) (slTwoPositiveBase K) =
      {slTwoRootIndex K} := by
  have hpos : slTwoRootIndex K ∈
      posRoots (IsKilling.rootSystem (slTwoDiagonalCartan K)) (slTwoPositiveBase K) :=
    support_subset_posRoots _ _ slTwoRootIndex_mem_support
  ext i
  rw [mem_posRootsFinset, Finset.mem_singleton]
  refine ⟨fun hi ↦ (eq_slTwoRootIndex_or_eq_reflectionPerm i).resolve_right ?_,
    fun hi ↦ hi ▸ hpos⟩
  rintro rfl
  exact reflectionPerm_self_notMem_posRoots _ _ hpos hi

/-- **The Weyl denominator of `sl₂`** is `1 - e^{-α}`, where `-α` is the weight `-2`. -/
theorem weylDenominator_slTwoPositiveBase :
    weylDenominator (IsKilling.rootSystem (slTwoDiagonalCartan K)) (slTwoPositiveBase K) =
      1 - AddMonoidAlgebra.single (slTwoWeight (-2 : K)) 1 := by
  rw [weylDenominator_def, posRootsFinset_slTwoPositiveBase, Finset.prod_singleton,
    IsKilling.rootSystem_root_apply, coe_slTwoRootIndex, toLinear_slTwoRoot]
  congr 2
  exact dual_ext_slTwoCartanGenerator <| by simp

end Field

end TauCeti
