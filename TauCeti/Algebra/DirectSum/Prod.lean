/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-!
# Direct sums of products of modules

The direct sum of a family of products of modules is the product of the two direct sums:
`⨁ᵢ (Mᵢ × Nᵢ) ≃ₗ (⨁ᵢ Mᵢ) × (⨁ᵢ Nᵢ)`, taking the two components summand by summand. A pair of
maps out of `⨁ᵢ Mᵢ` and `⨁ᵢ Nᵢ` thus gives a map out of `⨁ᵢ (Mᵢ × Nᵢ)`, which is how a direct sum
of Mayer–Vietoris sequences, whose middle terms are products, is compared with a single one.

Conversely, a direct sum in which every summand outside two distinct indices `i₁` and `i₂` is
subsingleton is linearly equivalent to `M i₁ × M i₂` (`DirectSum.linearEquivProdOfSubsingleton`).

## Main definitions and results

* `DirectSum.prodLinearEquiv`: the linear equivalence `⨁ᵢ (Mᵢ × Nᵢ) ≃ₗ (⨁ᵢ Mᵢ) × (⨁ᵢ Nᵢ)`.
* `DirectSum.prodLinearEquiv_lof`: it sends the summand `x` at `i` to the pair of summands
  `x.1` and `x.2` at `i`.
* `DirectSum.prodLinearEquiv_symm_apply`, `DirectSum.prodLinearEquiv_symm_lof`,
  `DirectSum.prodLinearEquiv_symm_lof_zero`, `DirectSum.prodLinearEquiv_symm_zero_lof`: its
  inverse pairs up the summands of two direct sums.
* `DirectSum.linearEquivProdOfSubsingleton`, `DirectSum.linearEquivProdOfSubsingleton_apply`,
  `DirectSum.linearEquivProdOfSubsingleton_symm_apply`: a direct sum concentrated at two distinct
  indices `i₁` and `i₂` is linearly equivalent to `M i₁ × M i₂`.
-/

public section

universe uR uι uM uN

namespace DirectSum

section

variable (R : Type uR) [Semiring R] {ι : Type uι} (M : ι → Type uM) (N : ι → Type uN)
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (M i)]
  [∀ i, Module R (N i)]

/-- The direct sum of a family of products of modules is the product of the two direct sums,
`⨁ᵢ (Mᵢ × Nᵢ) ≃ₗ (⨁ᵢ Mᵢ) × (⨁ᵢ Nᵢ)`. -/
def prodLinearEquiv : (⨁ i, M i × N i) ≃ₗ[R] (⨁ i, M i) × (⨁ i, N i) :=
  LinearEquiv.ofLinearMap
    ((lmap fun i ↦ LinearMap.fst R (M i) (N i)).prod (lmap fun i ↦ LinearMap.snd R (M i) (N i)))
    ((lmap fun i ↦ LinearMap.inl R (M i) (N i)).coprod (lmap fun i ↦ LinearMap.inr R (M i) (N i)))
    (LinearMap.ext fun _ ↦ Prod.ext (DFinsupp.ext fun _ ↦ by simp)
      (DFinsupp.ext fun _ ↦ by simp))
    (LinearMap.ext fun _ ↦ DFinsupp.ext fun _ ↦ by simp)

variable {R M N}

/-- The first component of `DirectSum.prodLinearEquiv x` takes the first component of every
summand of `x`. -/
@[simp]
lemma fst_prodLinearEquiv_apply (x : ⨁ i, M i × N i) (i : ι) :
    (prodLinearEquiv R M N x).1 i = (x i).1 := by
  simp [prodLinearEquiv]

/-- The second component of `DirectSum.prodLinearEquiv x` takes the second component of every
summand of `x`. -/
@[simp]
lemma snd_prodLinearEquiv_apply (x : ⨁ i, M i × N i) (i : ι) :
    (prodLinearEquiv R M N x).2 i = (x i).2 := by
  simp [prodLinearEquiv]

/-- `DirectSum.prodLinearEquiv` sends the summand `x` at `i` to the pair of summands `x.1` and
`x.2` at `i`. -/
@[simp]
lemma prodLinearEquiv_lof [DecidableEq ι] (i : ι) (x : M i × N i) :
    prodLinearEquiv R M N (lof R ι (fun i ↦ M i × N i) i x) =
      (lof R ι M i x.1, lof R ι N i x.2) := by
  simp [prodLinearEquiv]

/-- The inverse of `DirectSum.prodLinearEquiv` pairs up the summands of `x.1` and `x.2` at every
`i`. -/
@[simp]
lemma prodLinearEquiv_symm_apply (x : (⨁ i, M i) × (⨁ i, N i)) (i : ι) :
    (prodLinearEquiv R M N).symm x i = (x.1 i, x.2 i) := by
  simp [prodLinearEquiv]

/-- The inverse of `DirectSum.prodLinearEquiv` sends the pair of summands `y` and `z` at `i` to the
summand `(y, z)` at `i`. -/
@[simp]
lemma prodLinearEquiv_symm_lof [DecidableEq ι] (i : ι) (y : M i) (z : N i) :
    (prodLinearEquiv R M N).symm (lof R ι M i y, lof R ι N i z) =
      lof R ι (fun i ↦ M i × N i) i (y, z) := by
  rw [LinearEquiv.symm_apply_eq, prodLinearEquiv_lof]

/-- The inverse of `DirectSum.prodLinearEquiv` sends the summand `y` at `i`, paired with `0`, to
the summand `(y, 0)` at `i`. -/
@[simp]
lemma prodLinearEquiv_symm_lof_zero [DecidableEq ι] (i : ι) (y : M i) :
    (prodLinearEquiv R M N).symm (lof R ι M i y, 0) = lof R ι (fun i ↦ M i × N i) i (y, 0) := by
  rw [← prodLinearEquiv_symm_lof, map_zero]

/-- The inverse of `DirectSum.prodLinearEquiv` sends `0`, paired with the summand `z` at `i`, to
the summand `(0, z)` at `i`. -/
@[simp]
lemma prodLinearEquiv_symm_zero_lof [DecidableEq ι] (i : ι) (z : N i) :
    (prodLinearEquiv R M N).symm (0, lof R ι N i z) = lof R ι (fun i ↦ M i × N i) i (0, z) := by
  rw [← prodLinearEquiv_symm_lof, map_zero]

end

section

variable (R : Type uR) [Semiring R] {ι : Type uι} [DecidableEq ι] (M : ι → Type uM)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- A direct sum in which every summand outside two distinct indices `i₁` and `i₂` is subsingleton
is linearly equivalent to `M i₁ × M i₂`. -/
def linearEquivProdOfSubsingleton {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (h : ∀ i, i ≠ i₁ → i ≠ i₂ → Subsingleton (M i)) :
    (⨁ i, M i) ≃ₗ[R] M i₁ × M i₂ :=
  LinearEquiv.ofLinearMap
    ((component R ι M i₁).prod (component R ι M i₂))
    ((lof R ι M i₁).coprod (lof R ι M i₂))
    (LinearMap.ext fun p ↦ Prod.ext
      (by simp [component.of, hne.symm])
      (by simp [component.of, hne]))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by
      obtain rfl | h₁ := eq_or_ne i i₁
      · simp [component.of, hne]
      · obtain rfl | h₂ := eq_or_ne i i₂
        · simp [component.of, hne.symm]
        · have := h i h₁ h₂
          simp [Subsingleton.elim x 0])

variable {R M}

/-- `DirectSum.linearEquivProdOfSubsingleton` evaluates a direct sum at the two surviving
indices. -/
@[simp]
theorem linearEquivProdOfSubsingleton_apply {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (h : ∀ i, i ≠ i₁ → i ≠ i₂ → Subsingleton (M i)) (x : ⨁ i, M i) :
    linearEquivProdOfSubsingleton R M hne h x = (x i₁, x i₂) := by
  simp [linearEquivProdOfSubsingleton, component, DFinsupp.lapply]

/-- The inverse of `DirectSum.linearEquivProdOfSubsingleton` adds the two summands at `i₁` and
`i₂`. -/
@[simp]
theorem linearEquivProdOfSubsingleton_symm_apply {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (h : ∀ i, i ≠ i₁ → i ≠ i₂ → Subsingleton (M i)) (p : M i₁ × M i₂) :
    (linearEquivProdOfSubsingleton R M hne h).symm p =
      lof R ι M i₁ p.1 + lof R ι M i₂ p.2 := by
  simp [linearEquivProdOfSubsingleton]

end

end DirectSum
