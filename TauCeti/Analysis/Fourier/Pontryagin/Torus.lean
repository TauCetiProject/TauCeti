/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Topology.Algebra.PontryaginDual
import Mathlib.Algebra.BigOperators.Pi
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Module.Submodule.Union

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

Consequently every continuous homomorphism of tori `(κ → Circle) → (ι → Circle)`, for finite `κ`,
is `z ↦ (∏ j, z j ^ A i j)ᵢ` for exactly one integer matrix `A`
(`ContinuousMonoidHom.existsUnique_apply_apply_eq_prod_zpow`): its `i`-th coordinate is a
character of `κ → Circle`, with weight vector the `i`-th row of `A`.

Finitely many nontrivial characters of the torus are all nontrivial on some circle `z ↦ (z ^ c i)ᵢ`
in it (`TauCeti.exists_continuousMonoidHom_forall_comp_ne_one`): the integral vector `c` has to
avoid finitely many hyperplanes, which `AddMonoidHom.exists_forall_apply_ne_zero` provides.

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

omit [Fintype ι] in
/-- **A circle in general position in a torus.** Given finitely many nontrivial continuous
characters of the torus `ι → Circle`, there is a homomorphism from the circle to the torus on which
none of them is trivial. -/
theorem exists_continuousMonoidHom_forall_comp_ne_one [Finite ι] {κ : Type*} [Finite κ]
    (χ : κ → (ι → Circle) →ₜ* Circle) (hχ : ∀ j, χ j ≠ 1) :
    ∃ ψ : Circle →ₜ* (ι → Circle), ∀ j, (χ j).comp ψ ≠ 1 := by
  classical
  have := Fintype.ofFinite ι
  choose m hm using fun j ↦ circleProductCharacter_surjective (χ j)
  -- `PontryaginDual (ι → Circle)` is by definition the type `(ι → Circle) →ₜ* Circle`, so `hm j`
  -- evaluates `χ j` through its weight vector `m j`.
  have hχm (j : κ) (z : ι → Circle) : χ j z = ∏ i, z i ^ m j i :=
    (congrArg (fun φ : PontryaginDual (ι → Circle) ↦ φ z) (hm j)).symm.trans
      (circleProductCharacter_apply (m j) z)
  -- The weight vector `m j` of `χ j` is nonzero, so the linear form `c ↦ ∑ i, c i * m j i` is too.
  have hf (j : κ) : (AddMonoidHom.mk' (fun c : ι → ℤ ↦ ∑ i, c i * m j i) fun c d ↦ by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]) ≠ 0 := fun h ↦ by
    have hm₀ : m j = 0 := funext fun i ↦ by
      simpa [Pi.single_apply] using DFunLike.congr_fun h (Pi.single i 1)
    refine hχ j (ContinuousMonoidHom.ext fun z ↦ (hχm j z).trans ?_)
    simp [hm₀]
  obtain ⟨c, hc⟩ := AddMonoidHom.exists_forall_apply_ne_zero _ hf
  refine ⟨⟨MonoidHom.mk' (fun z i ↦ z ^ c i) fun z w ↦ funext fun i ↦ mul_zpow z w (c i),
    continuous_pi fun i ↦ continuous_zpow (c i)⟩, fun j h ↦ hc j ?_⟩
  have h₁ (z : Circle) : (1 : Circle →ₜ* Circle) z = z ^ ∑ i, c i * m j i := by
    rw [← h, ← Finset.prod_zpow_eq_zpow_sum]
    refine (hχm j fun i ↦ z ^ c i).trans ?_
    simp [zpow_mul]
  exact (1 : Circle →ₜ* Circle).existsUnique_circle_eq_zpow.unique h₁ fun z ↦ (zpow_zero z).symm

end TauCeti

namespace ContinuousMonoidHom

variable {ι κ : Type*} [Fintype κ]

/-- **Continuous homomorphisms between tori are integer matrices.** Every continuous homomorphism
`φ` from the torus `κ → Circle`, for finite `κ`, to the torus `ι → Circle` is
`z ↦ (∏ j, z j ^ A i j)ᵢ` for exactly one integer matrix `A`. For `κ = Fin n` and `ι = Fin m`
these are the continuous homomorphisms `𝕋ⁿ → 𝕋^m`. -/
theorem existsUnique_apply_apply_eq_prod_zpow (φ : (κ → Circle) →ₜ* (ι → Circle)) :
    ∃! A : Matrix ι κ ℤ, ∀ z i, φ z i = ∏ j, z j ^ A i j := by
  -- The `i`-th coordinate of `φ`, as a character of the torus `κ → Circle`.
  let χ (i : ι) : PontryaginDual (κ → Circle) :=
    { toFun z := φ z i
      map_one' := by simp
      map_mul' z w := by simp
      continuous_toFun := (continuous_apply i).comp φ.continuous }
  have hχ (i : ι) (z : κ → Circle) : χ i z = φ z i := (rfl)
  -- Its weight vector is the `i`-th row of the matrix.
  have hrow (m : κ → ℤ) (i : ι) :
      TauCeti.circleProductCharacter m = χ i ↔ ∀ z, φ z i = ∏ j, z j ^ m j := by
    refine ⟨fun h z ↦ ?_, fun h ↦ PontryaginDual.ext fun z ↦ ?_⟩
    · rw [← hχ, ← h, TauCeti.circleProductCharacter_apply]
    · rw [TauCeti.circleProductCharacter_apply, hχ, h]
  choose A hA using fun i ↦ TauCeti.circleProductCharacter_surjective (χ i)
  refine ⟨Matrix.of A, fun z i ↦ ?_, fun B hB ↦ ?_⟩
  · simpa only [Matrix.of_apply] using (hrow (A i) i).1 (hA i) z
  · ext i j
    rw [Matrix.of_apply]
    exact congrFun (TauCeti.circleProductCharacter_injective
      (((hrow (B i) i).2 fun z ↦ hB z i).trans (hA i).symm)) j

end ContinuousMonoidHom
