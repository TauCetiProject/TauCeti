/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Topology.Algebra.PontryaginDual
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Integer characters of finite-dimensional tori

Every continuous character of `ι → Circle`, for finite `ι`, has a unique expression
`z ↦ ∏ i, z i ^ m i` with `m : ι → ℤ`. Multiplication of characters corresponds to addition
of integer weights. The equivalence `TauCeti.finiteProductCircleCharacters` retains both the
product formula and the recovery of each weight by restriction to its coordinate circle.
It includes the zero-dimensional torus.

The one-circle classification is transported from the Fourier character classification of
`AddCircle 1`, using `AddCircle.homeomorphCircle` and `AddCircle.toCircle_zsmul`. The finite
product step uses `Finset.univ_prod_mulSingle`, so no lifting of a torus character to a chosen
real-valued argument is needed. The integer weight lattice, including negative weights, is
identified with the character group of the torus.

Finitely many nontrivial characters of the torus are all nontrivial on some circle `z ↦ (z ^ c i)ᵢ`
in it (`TauCeti.exists_continuousMonoidHom_forall_comp_ne_one`): the integral vector `c` has to
avoid finitely many hyperplanes.

## References

* D. Bump, *Lie Groups*, second edition, Chapter 2.
* The Fourier classification in `TauCeti.Analysis.Fourier.AddCircle`.
-/

public section

open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The continuous torus character with integer weight vector `m`. -/
noncomputable def circleProductCharacter (m : ι → ℤ) : PontryaginDual (ι → Circle) where
  toFun z := ∏ i, z i ^ m i
  map_one' := by simp
  map_mul' z w := by
    simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun i _ ↦ (continuous_apply i).zpow (m i)

/-- The character with weight vector `m` sends `z` to `∏ i, z i ^ m i`. -/
@[simp]
theorem circleProductCharacter_apply (m : ι → ℤ) (z : ι → Circle) :
    circleProductCharacter m z = ∏ i, z i ^ m i := (rfl)

/-- Restricting an integer character to a coordinate circle recovers that coordinate power. -/
@[simp↓]
theorem circleProductCharacter_mulSingle [DecidableEq ι] (m : ι → ℤ) (i : ι) (z : Circle) :
    circleProductCharacter m (Pi.mulSingle i z) = z ^ m i := by
  simp [circleProductCharacter_apply, Pi.mulSingle_apply]

/-- A weight supported on one coordinate gives that coordinate power. -/
@[simp↓]
theorem circleProductCharacter_single [DecidableEq ι] (i : ι) (n : ℤ) (z : ι → Circle) :
    circleProductCharacter (Pi.single i n) z = z i ^ n := by
  simp [circleProductCharacter_apply, Pi.single_apply]

/-- The zero weight is the trivial character. -/
@[simp]
theorem circleProductCharacter_zero : circleProductCharacter (0 : ι → ℤ) = 1 := by
  ext z
  simp

/-- Addition of weights is pointwise multiplication of characters. -/
@[simp]
theorem circleProductCharacter_add (m n : ι → ℤ) :
    circleProductCharacter (m + n) = circleProductCharacter m * circleProductCharacter n := by
  ext z
  simp [zpow_add, Finset.prod_mul_distrib]

/-- Negating a weight inverts its character. -/
@[simp]
theorem circleProductCharacter_neg (m : ι → ℤ) :
    circleProductCharacter (-m) = (circleProductCharacter m)⁻¹ := by
  ext z
  simp [zpow_neg, Finset.prod_inv_distrib]

/-- Integer weight vectors are determined by their characters. -/
theorem circleProductCharacter_injective :
    Function.Injective (circleProductCharacter (ι := ι)) := by
  classical
  intro m n h
  funext i
  obtain ⟨_, -, huniq⟩ := (⟨zpowGroupHom (m i), continuous_zpow (m i)⟩ :
    Circle →ₜ* Circle).existsUnique_circle_eq_zpow
  have hi (z : Circle) : z ^ m i = z ^ n i := by
    simpa only [circleProductCharacter_mulSingle] using DFunLike.congr_fun h (Pi.mulSingle i z)
  exact (huniq (m i) (fun _ ↦ rfl)).trans (huniq (n i) hi).symm

/-- Every continuous torus character is an integer character. -/
theorem circleProductCharacter_surjective :
    Function.Surjective (circleProductCharacter (ι := ι)) := by
  classical
  intro χ
  have h (i : ι) : ∃ n : ℤ, ∀ z : Circle, χ (Pi.mulSingle i z) = z ^ n := by
    -- Restrict the character along the continuous inclusion of this coordinate circle.
    let ψ : Circle →ₜ* Circle := χ.comp
      ⟨MonoidHom.mulSingle (fun _ : ι ↦ Circle) i,
        continuous_mulSingle (A := fun _ : ι ↦ Circle) i⟩
    exact ψ.existsUnique_circle_eq_zpow.exists
  choose m hm using h
  refine ⟨m, PontryaginDual.ext fun z ↦ ?_⟩
  calc
    circleProductCharacter m z = ∏ i, χ (Pi.mulSingle i (z i)) := by
      simp only [circleProductCharacter_apply, hm]
    _ = χ (∏ i, Pi.mulSingle i (z i)) := (map_prod χ _ _).symm
    _ = χ z := congrArg χ (Finset.univ_prod_mulSingle z)

/-- The character group of a finite product of circles is its integer weight lattice.
Multiplicative type tags turn addition of weight vectors into the group law of the dual. -/
noncomputable def finiteProductCircleCharacters :
    Multiplicative (ι → ℤ) ≃* PontryaginDual (ι → Circle) :=
  MulEquiv.ofBijective
    ({ toFun := fun m ↦ circleProductCharacter m.toAdd
       map_one' := circleProductCharacter_zero
       map_mul' := fun m n ↦ circleProductCharacter_add m.toAdd n.toAdd } :
      Multiplicative (ι → ℤ) →* PontryaginDual (ι → Circle))
    ⟨fun m n h ↦ Multiplicative.toAdd.injective (circleProductCharacter_injective h),
      fun χ ↦ by
        obtain ⟨m, hm⟩ := circleProductCharacter_surjective χ
        exact ⟨Multiplicative.ofAdd m, hm⟩⟩

/-- The equivalence sends an integer weight vector to its product character. -/
@[simp]
theorem finiteProductCircleCharacters_ofAdd (m : ι → ℤ) :
    finiteProductCircleCharacters (Multiplicative.ofAdd m) = circleProductCharacter m := (rfl)

/-- The character associated to a weight has the specified product formula. -/
@[simp]
theorem finiteProductCircleCharacters_apply (m : Multiplicative (ι → ℤ)) (z : ι → Circle) :
    finiteProductCircleCharacters m z = ∏ i, z i ^ m.toAdd i := (rfl)

/-- Reconstructing a character from its weight vector recovers the character. -/
@[simp]
theorem circleProductCharacter_finiteProductCircleCharacters_symm
    (χ : PontryaginDual (ι → Circle)) :
    circleProductCharacter (finiteProductCircleCharacters.symm χ).toAdd = χ := by
  rw [← finiteProductCircleCharacters_ofAdd, ofAdd_toAdd]
  exact finiteProductCircleCharacters.apply_symm_apply χ

/-- The inverse equivalence recovers the original integer vector. -/
@[simp]
theorem finiteProductCircleCharacters_symm_circleProductCharacter (m : ι → ℤ) :
    (finiteProductCircleCharacters.symm (circleProductCharacter m)).toAdd = m := by
  simpa only [finiteProductCircleCharacters_ofAdd, toAdd_ofAdd] using
    congrArg Multiplicative.toAdd
      (finiteProductCircleCharacters.symm_apply_apply (Multiplicative.ofAdd m))

/-- Each entry of the inverse weight vector gives the restriction to its coordinate circle. -/
theorem _root_.PontryaginDual.apply_mulSingle_eq_zpow_finiteProductCircleCharacters_symm
    [DecidableEq ι]
    (χ : PontryaginDual (ι → Circle)) (i : ι) (z : Circle) :
    χ (Pi.mulSingle i z) = z ^ (finiteProductCircleCharacters.symm χ).toAdd i := by
  have h := DFunLike.congr_fun (circleProductCharacter_finiteProductCircleCharacters_symm χ)
    (Pi.mulSingle i z)
  exact h.symm.trans (circleProductCharacter_mulSingle _ i z)

/-- Finitely many nonzero integral linear forms have a common integral nonzero. -/
private theorem exists_forall_sum_mul_ne_zero {κ : Type*} [Finite κ] (m : κ → ι → ℤ)
    (hm : ∀ j, m j ≠ 0) : ∃ c : ι → ℤ, ∀ j, ∑ i, c i * m j i ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun j ↦ ∑ i, (m j i : ℚ) • LinearMap.proj (R := ℚ) (φ := fun _ : ι ↦ ℚ) i) fun j ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (hm j)
      exact ⟨Pi.single i 1, by simpa [Pi.single_apply] using hi⟩
  -- Clear the denominators of a rational solution.
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose c hc using hb
  refine ⟨c, fun j h ↦ hx j ?_⟩
  have hb₀ : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  have h' : ((b : ℤ) : ℚ) * ∑ i, (m j i : ℚ) * x i = 0 := by
    have := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at this
    rw [Finset.mul_sum, ← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hc i
    simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
    rw [this]
    ring
  simpa using (mul_eq_zero.1 h').resolve_left hb₀

omit [Fintype ι] in
/-- **A circle in general position in a torus.** Given finitely many nontrivial continuous
characters of the torus `ι → Circle`, there is a homomorphism from the circle to the torus on which
none of them is trivial. -/
theorem exists_continuousMonoidHom_forall_comp_ne_one [Finite ι] {κ : Type*} [Finite κ]
    (χ : κ → (ι → Circle) →ₜ* Circle) (hχ : ∀ j, χ j ≠ 1) :
    ∃ ψ : Circle →ₜ* (ι → Circle), ∀ j, (χ j).comp ψ ≠ 1 := by
  have := Fintype.ofFinite ι
  choose m hm using fun j ↦ circleProductCharacter_surjective (χ j)
  obtain ⟨c, hc⟩ := exists_forall_sum_mul_ne_zero m fun j h ↦ hχ j <| by
    rw [← hm j, h, circleProductCharacter_zero]
    rfl
  refine ⟨⟨MonoidHom.mk' (fun z i ↦ z ^ c i) fun z w ↦ funext fun i ↦ mul_zpow z w (c i),
    continuous_pi fun i ↦ continuous_zpow (c i)⟩, fun j h ↦ hc j ?_⟩
  have h₁ (z : Circle) : (1 : Circle →ₜ* Circle) z = z ^ ∑ i, c i * m j i := by
    rw [← h, ← Finset.prod_zpow_eq_zpow_sum]
    refine (congrArg (fun φ : PontryaginDual (ι → Circle) ↦ φ fun i ↦ z ^ c i) (hm j)).symm.trans ?_
    simp [zpow_mul]
  exact (1 : Circle →ₜ* Circle).existsUnique_circle_eq_zpow.unique h₁ fun z ↦ (zpow_zero z).symm

end TauCeti
