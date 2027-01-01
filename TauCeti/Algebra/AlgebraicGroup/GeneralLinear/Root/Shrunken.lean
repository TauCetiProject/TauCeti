/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.CoxeterReduction
public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.GroupTheory.Perm.DescentVector
public import TauCeti.LinearAlgebra.RootSystem.Weyl.StabilizerFactorization
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Dominance

/-!
# Factorizations of shrunken elements of the Iwahori–Weyl group of `GL_n`

Let `x t_λ y` be an element of the Iwahori–Weyl group `ℤ ^ (n + 1) ⋊ S_(n+1)` in dominant normal
form, that is, `λ` is nonincreasing and not constant on the inversions of `y⁻¹`. It is shrunken when
for all `i < j` with `x i < x j` the difference `λ i - λ j` is at least `1`, and at least `2` if
`(i, j)` is an inversion of `y⁻¹`
(`TauCeti.GeneralLinear.forall_alcoveShift_inr_mul_inl_mul_inr_ne_zero_iff`). Let `r` be the descent
vector of `y⁻¹` (`Equiv.Perm.descentVector`) and `m = λ - r`. If `x t_λ y` is shrunken, then the
lengths add up in `x t_λ y = (x t_m τ) (τ⁻¹ t_r y)` for every permutation `τ`. This file defines a
permutation `τ` for which the product of the factors in the opposite order is `τ⁻¹ (y x τ t_γ)` with
a nonincreasing vector `γ`. This is the combinatorial part of He's comparison of the affine
Deligne–Lusztig varieties of `x t_λ y` with those of an element `c t_γ`.

The permutation `τ` and the vector `γ` come from He's factorization of the finite part `y x`, which
exists for every root system (`RootPairing.Base.StabilizerFactorization`). For root systems it is
applied to shrunken elements in `TauCeti.NumberTheory.HeckeStacks.ADLV.ParabolicFactorization`,
where the sum `ρ_J^∨` of the fundamental coweights of the left descents of `y` takes the place of
`r`. The root datum of `GL_(n+1)` is not semisimple, and `r` is an integral cocharacter on which the
simple roots take the same values as on `ρ_J^∨`.

## Main definitions

* `TauCeti.GeneralLinear.shrunkenFactorization`: the factorization of `y x` for the cocharacters
  `m` and `r`.
* `TauCeti.GeneralLinear.shrunkenFactorizationPerm`: the permutation `τ`.
* `TauCeti.GeneralLinear.shrunkenComparisonCocharacter` and
  `TauCeti.GeneralLinear.shrunkenComparisonFinitePart`: the vector `γ`, and the Demazure product `c`
  of `τ⁻¹` and `y x τ`.

## Main results

* `TauCeti.GeneralLinear.antitone_shrunkenComparisonCocharacter` and
  `TauCeti.GeneralLinear.sum_shrunkenComparisonCocharacter`: `γ` is nonincreasing and has the sum of
  `λ`.
* `TauCeti.GeneralLinear.mul_mem_parabolic_of_shrunkenComparisonFinitePart_mem`: every standard
  parabolic subgroup that contains `c` contains `y x`.
* `TauCeti.GeneralLinear.length_mul_shrunkenFactorizationPerm_add_length`: `ℓ(y x τ) + ℓ(τ)` is
  `ℓ(y x)`.
* `TauCeti.GeneralLinear.inl_mul_inr_mul_inr_mul_inl_mul_inr`: the identity
  `t_r y x t_m τ = y x τ t_γ` for `γ i = r (y (x (τ i))) + m (τ i)`, and
  `TauCeti.GeneralLinear.inl_mul_inr_mul_inr_mul_inl_mul_inr_shrunkenFactorizationPerm` for the `τ`
  and `γ` defined here.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4.
-/

public section

open Equiv

namespace TauCeti.GeneralLinear

/-- **The product of `t_r y` and `x t_m τ`** is `y x τ t_γ`, for `γ i = r (y (x (τ i))) + m (τ i)`.
So the product of `τ⁻¹ t_r y` and `x t_m τ` is `τ⁻¹ (y x τ t_γ)`. The vectors are written
multiplicatively. -/
theorem inl_mul_inr_mul_inr_mul_inl_mul_inr {n : ℕ} {m r γ : Fin n → Multiplicative ℤ}
    {x y τ : Perm (Fin n)} (h : ∀ i, γ i = r (y (x (τ i))) * m (τ i)) :
    (.inl r * .inr y * (.inr x * .inl m * .inr τ) :
      PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) =
        .inr (y * x * τ) * .inl γ := by
  ext i <;> simp [h]

variable {n : ℕ} {x y : Perm (Fin (n + 1))} {lam : Fin (n + 1) → ℤ}

/-! ### The dominant element `c t_γ` -/

section Dominant

/-- The isomorphism of the Weyl group of the diagonal root datum with `S_(n+1)`. -/
local notation "φ" => RootPairing.typeAWeylGroupEquiv (diagonalRootDatum (n + 1))
  (diagonalRootBase n) (diagonalSupportEquiv n) (cartanMatrix_diagonalRootBase n)

/-- The isomorphism of the Weyl groups of the diagonal root datum and of its dual. -/
local notation "ψ" => RootPairing.weylGroupFlipEquiv (diagonalRootDatum (n + 1))

variable (x y lam)

/-- **He's factorization of the finite part `y x`** of `x t_λ y`, for the cocharacters `m = λ - r`
and `r`, where `r` is the descent vector of `y⁻¹`. It consists of the factorization `y x = v z` with
`z` in the stabilizer of `m` and `v` minimal in its coset, and of the minimal element `t` that
carries a dominant cocharacter `γ` to `m + v⁻¹ r`. The data are unique, by the instance `Unique` on
`RootPairing.Base.StabilizerFactorization`. -/
noncomputable def shrunkenFactorization :
    (diagonalRootBase.{0} n).flip.StabilizerFactorization (ψ ((φ).symm (y * x)))
      (fun i ↦ (lam - y⁻¹.descentVector) i.down) fun i ↦ y⁻¹.descentVector i.down :=
  default

/-- **The permutation `τ`** of the factorization `x t_λ y = (x t_m τ) (τ⁻¹ t_r y)`, for the descent
vector `r` of `y⁻¹` and `m = λ - r`. In the notation of
`TauCeti.GeneralLinear.shrunkenFactorization` it is `z⁻¹ t`. -/
noncomputable def shrunkenFactorizationPerm : Perm (Fin (n + 1)) :=
  φ ((ψ).symm ((shrunkenFactorization x y lam).right⁻¹ * (shrunkenFactorization x y lam).transport))

/-- **The cocharacter `γ` of the dominant element `c t_γ`** that is compared with `x t_λ y`: the
dominant cocharacter of `TauCeti.GeneralLinear.shrunkenFactorization`. -/
noncomputable def shrunkenComparisonCocharacter (i : Fin (n + 1)) : ℤ :=
  (shrunkenFactorization x y lam).dominantWeight (.up i)

/-- **The finite part `c` of the dominant element `c t_γ`** that is compared with `x t_λ y`: the
Demazure product of `τ⁻¹` and `y x τ`, for `τ = shrunkenFactorizationPerm x y λ`. -/
noncomputable def shrunkenComparisonFinitePart : Perm (Fin (n + 1)) :=
  (permCoxeterSystem (n + 1)).demazureMul (shrunkenFactorizationPerm x y lam)⁻¹
    (y * x * shrunkenFactorizationPerm x y lam)

/-- The permutation `τ` is `z⁻¹ t`, by definition. -/
theorem shrunkenFactorizationPerm_def : shrunkenFactorizationPerm x y lam =
    φ ((ψ).symm ((shrunkenFactorization x y lam).right⁻¹ *
      (shrunkenFactorization x y lam).transport)) :=
  (rfl)

/-- The vector `γ` is the dominant cocharacter of the factorization, by definition. -/
theorem shrunkenComparisonCocharacter_def (i : Fin (n + 1)) :
    shrunkenComparisonCocharacter x y lam i =
      (shrunkenFactorization x y lam).dominantWeight (.up i) :=
  (rfl)

/-- The permutation `c` as a Demazure product. -/
theorem shrunkenComparisonFinitePart_def : shrunkenComparisonFinitePart x y lam =
    (permCoxeterSystem (n + 1)).demazureMul (shrunkenFactorizationPerm x y lam)⁻¹
      (y * x * shrunkenFactorizationPerm x y lam) :=
  (rfl)

/-- The entries of `γ`. -/
theorem shrunkenComparisonCocharacter_apply (i : Fin (n + 1)) :
    shrunkenComparisonCocharacter x y lam i =
      y⁻¹.descentVector (y (x (shrunkenFactorizationPerm x y lam i))) +
        (lam - y⁻¹.descentVector) (shrunkenFactorizationPerm x y lam i) := by
  have h := congrFun (shrunkenFactorization x y lam).right_inv_mul_transport_smul_dominantWeight
    (.up (shrunkenFactorizationPerm x y lam i))
  obtain ⟨g, hg⟩ := (ψ).surjective
    ((shrunkenFactorization x y lam).right⁻¹ * (shrunkenFactorization x y lam).transport)
  rw [← hg, ← map_inv, Pi.add_apply, weylGroupFlipEquiv_smul_apply, weylGroupFlipEquiv_smul_apply,
    shrunkenFactorizationPerm_def, ← hg] at h
  rw [shrunkenComparisonCocharacter_def, shrunkenFactorizationPerm_def, ← hg]
  exact Eq.trans (by simpa using h) (add_comm _ _)

/-- The vector `γ` is nonincreasing. -/
theorem antitone_shrunkenComparisonCocharacter :
    Antitone (shrunkenComparisonCocharacter x y lam) := by
  simpa only [← shrunkenComparisonCocharacter_def] using
    mem_dominantChamber_flip_diagonalRootBase_iff.1
      (shrunkenFactorization x y lam).dominantWeight_mem_dominantChamber

/-- The sums of `γ` and `λ` agree. -/
@[simp]
theorem sum_shrunkenComparisonCocharacter :
    ∑ i, shrunkenComparisonCocharacter x y lam i = ∑ i, lam i := by
  simp only [shrunkenComparisonCocharacter_apply, Finset.sum_add_distrib]
  rw [Equiv.sum_comp (shrunkenFactorizationPerm x y lam) (lam - y⁻¹.descentVector),
    Equiv.sum_comp (shrunkenFactorizationPerm x y lam) fun i ↦ y⁻¹.descentVector (y (x i)),
    Equiv.sum_comp x fun i ↦ y⁻¹.descentVector (y i), Equiv.sum_comp y y⁻¹.descentVector]
  simp

/-- **The product of `t_r y` and `x t_m τ`** is `y x τ t_γ`, for the descent vector `r` of `y⁻¹`,
`m = λ - r`, and the permutation `τ` and the vector `γ` that belong to `x t_λ y`. -/
theorem inl_mul_inr_mul_inr_mul_inl_mul_inr_shrunkenFactorizationPerm :
    (.inl (fun i ↦ .ofAdd (y⁻¹.descentVector i)) * .inr y *
        (.inr x * .inl (fun i ↦ .ofAdd ((lam - y⁻¹.descentVector) i)) *
          .inr (shrunkenFactorizationPerm x y lam)) :
      PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) =
        .inr (y * x * shrunkenFactorizationPerm x y lam) *
          .inl fun i ↦ .ofAdd (shrunkenComparisonCocharacter x y lam i) :=
  inl_mul_inr_mul_inr_mul_inl_mul_inr fun i ↦ by
    rw [shrunkenComparisonCocharacter_apply, ofAdd_add]

variable {x y lam}

/-- Every standard parabolic subgroup that contains `c` contains `y x`. -/
theorem mul_mem_parabolic_of_shrunkenComparisonFinitePart_mem {J : Set (Fin n)}
    (h : shrunkenComparisonFinitePart x y lam ∈ (permCoxeterSystem (n + 1)).parabolic J) :
    y * x ∈ (permCoxeterSystem (n + 1)).parabolic J := by
  rw [shrunkenComparisonFinitePart_def, CoxeterSystem.demazureMul_mem_parabolic_iff] at h
  simpa using mul_mem h.2 h.1

/-- If `λ` is nonincreasing and not constant on the inversions of `y⁻¹`, then right multiplication
of `y x` by `τ = shrunkenFactorizationPerm x y λ` cancels exactly the length of `τ`. -/
theorem length_mul_shrunkenFactorizationPerm_add_length (hlam : Antitone lam)
    (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → lam i ≠ lam j) :
    (permCoxeterSystem (n + 1)).length (y * x * shrunkenFactorizationPerm x y lam) +
        (permCoxeterSystem (n + 1)).length (shrunkenFactorizationPerm x y lam) =
      (permCoxeterSystem (n + 1)).length (y * x) := by
  have hlen (g) : (permCoxeterSystem (n + 1)).length (φ ((ψ).symm g)) =
      (weylCoxeterSystem _ (diagonalRootBase n).flip).length g := by
    rw [RootPairing.length_typeAWeylGroupEquiv, ← RootPairing.length_weylGroupFlipEquiv,
      MulEquiv.apply_symm_apply]
  have h := (shrunkenFactorization x y lam).length_mul_right_inv_mul_transport_add_length
    (mem_dominantChamber_flip_diagonalRootBase_iff.2 (Perm.antitone_sub_descentVector hlam hy))
    (mem_dominantChamber_flip_diagonalRootBase_iff.2 y⁻¹.antitone_descentVector)
  rw [← hlen, ← hlen, ← hlen, map_mul, map_mul, ← shrunkenFactorizationPerm_def] at h
  simpa using h

end Dominant

end TauCeti.GeneralLinear
