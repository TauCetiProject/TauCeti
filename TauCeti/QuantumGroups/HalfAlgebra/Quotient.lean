/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Free
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative

import TauCeti.Algebra.Star.Free

/-!
# Skew derivatives on quotients of the free algebra

Let `T = R⟨θᵢ : i ∈ I⟩` be the free algebra on the simple generators and `𝔍` a two-sided ideal of
`T`. If `𝔍` is stable under the diagonal scalings `θⱼ ↦ cⱼ θⱼ`, they descend to algebra
endomorphisms of `T / 𝔍`; if it is moreover stable under the left and right skew derivatives `Lᵢ`,
`Rᵢ` for a parameter matrix `χ`, these descend to `T / 𝔍` too, with the same twisted Leibniz rules
and the commutation `Lᵢ Rⱼ = Rⱼ Lᵢ`. If `𝔍` is stable under word reversal, the reversal descends to
an anti-involution of `T / 𝔍`.

Both the half quantum algebra `f = T / J` (`TauCeti.Half`), with `J` the radical of Lusztig's form,
and the Serre half algebra `H = T / I_S` (`TauCeti.HalfSerre`) are quotients of this kind.

## Main definitions

* `TauCeti.HalfQuotient.scale`: the descended diagonal scaling.
* `TauCeti.HalfQuotient.remove`: the descended left skew derivative, a `TauCeti.SigmaDerivation`.
* `TauCeti.HalfQuotient.removeRight`: the descended right skew derivative.
* `TauCeti.HalfQuotient.reverse`: the descended word reversal, as a linear equivalence, and
  `TauCeti.HalfQuotient.reverseOpHom`, the same map as an algebra map to the opposite algebra.

## Main results

* `TauCeti.HalfQuotient.scale_comp_scale`: the scalings form an action of `I → R` under pointwise
  multiplication.
* `TauCeti.HalfQuotient.removeRight_mul`: the twisted Leibniz rule of `Rᵢ`.
* `TauCeti.HalfQuotient.remove_removeRight`: `Lᵢ Rⱼ = Rⱼ Lᵢ` when `χ i j = χ j i`.
* `TauCeti.HalfQuotient.remove_scale`, `TauCeti.HalfQuotient.removeRight_scale`: both skew
  derivatives are homogeneous of degree `-αᵢ`.
* `TauCeti.HalfQuotient.reverse_mul`: the descended word reversal reverses products.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §§1.1–1.2.
-/

public section

noncomputable section

namespace TauCeti

namespace HalfQuotient

open FreeAlgebra

variable {R I : Type*} [CommRing R]
variable (𝔍 : Ideal (FreeAlgebra R I)) [𝔍.IsTwoSided]

/-! ### Diagonal scalings -/

/-- The diagonal scaling `θⱼ ↦ cⱼ θⱼ` of a quotient `T / 𝔍` of the free algebra, for an ideal `𝔍`
stable under all diagonal scalings. -/
def scale (hσ : ∀ (c : I → R) x, x ∈ 𝔍 → diagScale c x ∈ 𝔍) (c : I → R) :
    (FreeAlgebra R I ⧸ 𝔍) →ₐ[R] FreeAlgebra R I ⧸ 𝔍 :=
  Ideal.Quotient.liftₐ 𝔍 ((Ideal.Quotient.mkₐ R 𝔍).comp (diagScale c)) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hσ c _ hx)

variable (hσ : ∀ (c : I → R) x, x ∈ 𝔍 → diagScale c x ∈ 𝔍)

@[simp]
theorem scale_mk (c : I → R) (x : FreeAlgebra R I) :
    scale 𝔍 hσ c (Ideal.Quotient.mk 𝔍 x) = Ideal.Quotient.mk 𝔍 (diagScale c x) := by rfl

/-- The descended scaling multiplies each generator by its coefficient. -/
theorem scale_ι (c : I → R) (i : I) :
    scale 𝔍 hσ c (Ideal.Quotient.mk 𝔍 (ι R i)) = c i • Ideal.Quotient.mk 𝔍 (ι R i) := by
  rw [scale_mk, diagScale_ι]
  exact map_smul (Ideal.Quotient.mkₐ R 𝔍) _ _

/-- Scaling by one is the identity. -/
@[simp]
theorem scale_one : scale 𝔍 hσ (1 : I → R) = AlgHom.id R (FreeAlgebra R I ⧸ 𝔍) := by
  refine Ideal.Quotient.algHom_ext R (AlgHom.ext fun x => ?_)
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, scale_mk, diagScale_one,
    AlgHom.id_apply]

/-- Composition of descended scalings is pointwise multiplication of their coefficients. -/
theorem scale_comp_scale (c d : I → R) :
    (scale 𝔍 hσ c).comp (scale 𝔍 hσ d) = scale 𝔍 hσ (c * d) := by
  refine Ideal.Quotient.algHom_ext R (AlgHom.ext fun x => ?_)
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, scale_mk, diagScale_diagScale]

/-! ### Word reversal -/

section Reverse

open MulOpposite

/-- The word reversal of a quotient `T / 𝔍`, for an ideal `𝔍` stable under word reversal, as an
algebra map to the opposite algebra: `x ↦ op (reverse x)` (`reverseOpHom_apply`). -/
def reverseOpHom (hstar : ∀ x ∈ 𝔍, star x ∈ 𝔍) :
    (FreeAlgebra R I ⧸ 𝔍) →ₐ[R] (FreeAlgebra R I ⧸ 𝔍)ᵐᵒᵖ :=
  Ideal.Quotient.liftₐ 𝔍
    ((AlgHom.op (Ideal.Quotient.mkₐ R 𝔍)).comp (starHom (R := R) (X := I)).toAlgHom) fun x hx => by
      simpa [starHom_apply] using Ideal.Quotient.eq_zero_iff_mem.2 (hstar x hx)

variable (hstar : ∀ x ∈ 𝔍, star x ∈ 𝔍)

private theorem unop_reverseOpHom_mk (x : FreeAlgebra R I) :
    unop (reverseOpHom 𝔍 hstar (Ideal.Quotient.mk 𝔍 x)) = Ideal.Quotient.mk 𝔍 (star x) := by rfl

/-- The word reversal of a quotient `T / 𝔍`, for an ideal `𝔍` stable under word reversal, as a
linear equivalence. It reverses products (`reverse_mul`) and fixes the generators (`reverse_ι`). -/
def reverse : (FreeAlgebra R I ⧸ 𝔍) ≃ₗ[R] FreeAlgebra R I ⧸ 𝔍 :=
  LinearEquiv.ofInvolutive
    ((opLinearEquiv R).symm.toLinearMap ∘ₗ (reverseOpHom 𝔍 hstar).toLinearMap) fun x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [unop_reverseOpHom_mk]

@[simp]
theorem reverseOpHom_apply (x : FreeAlgebra R I ⧸ 𝔍) :
    reverseOpHom 𝔍 hstar x = op (reverse 𝔍 hstar x) := (rfl)

/-- The descended reversal is computed by word reversal on any free representative. -/
@[simp]
theorem reverse_mk (x : FreeAlgebra R I) :
    reverse 𝔍 hstar (Ideal.Quotient.mk 𝔍 x) = Ideal.Quotient.mk 𝔍 (star x) :=
  unop_reverseOpHom_mk 𝔍 hstar x

theorem reverse_ι (i : I) :
    reverse 𝔍 hstar (Ideal.Quotient.mk 𝔍 (ι R i)) = Ideal.Quotient.mk 𝔍 (ι R i) := by
  rw [reverse_mk, star_ι]

@[simp]
theorem reverse_one : reverse 𝔍 hstar 1 = 1 := by
  simpa using reverse_mk 𝔍 hstar 1

@[simp]
theorem reverse_mul (x y : FreeAlgebra R I ⧸ 𝔍) :
    reverse 𝔍 hstar (x * y) = reverse 𝔍 hstar y * reverse 𝔍 hstar x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [← map_mul, reverse_mk, star_mul]

@[simp]
theorem reverse_reverse (x : FreeAlgebra R I ⧸ 𝔍) :
    reverse 𝔍 hstar (reverse 𝔍 hstar x) = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [reverse_mk, star_star]

end Reverse

/-! ### Skew derivatives -/

variable [DecidableEq I] (χ : I → I → R)

/-- The left skew derivative `Lᵢ` of a quotient `T / 𝔍`, for an ideal `𝔍` stable under the diagonal
scalings and under `Lᵢ`: the skew derivation for the scaling `θⱼ ↦ χ i j θⱼ` with `Lᵢ θⱼ = δᵢⱼ`. -/
def remove (i : I) (hL : ∀ x, x ∈ 𝔍 → freeRemove χ i x ∈ 𝔍) :
    SigmaDerivation (scale 𝔍 hσ (χ i)) where
  toLinearMap := Submodule.mapQ (𝔍.restrictScalars R) (𝔍.restrictScalars R)
    (freeRemove χ i).toLinearMap hL
  leibniz' x y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    -- The linear-map field is a `mapQ`, whose values here are classes of free derivatives.
    change Ideal.Quotient.mk 𝔍 (freeRemove χ i (x * y)) =
      scale 𝔍 hσ (χ i) (Ideal.Quotient.mk 𝔍 x) * Ideal.Quotient.mk 𝔍 (freeRemove χ i y) +
        Ideal.Quotient.mk 𝔍 (freeRemove χ i x) * Ideal.Quotient.mk 𝔍 y
    simp only [SigmaDerivation.leibniz, map_add, map_mul, scale_mk]
  map_one' := by
    -- Evaluate the `mapQ` field on the class of the free-algebra unit.
    change Ideal.Quotient.mk 𝔍 (freeRemove χ i 1) = 0
    simp

/-- The right skew derivative `Rᵢ` of a quotient `T / 𝔍`, for an ideal `𝔍` stable under `Rᵢ`. -/
def removeRight (i : I) (hR : ∀ x, x ∈ 𝔍 → freeRemoveRight χ i x ∈ 𝔍) :
    (FreeAlgebra R I ⧸ 𝔍) →ₗ[R] FreeAlgebra R I ⧸ 𝔍 :=
  Submodule.mapQ (𝔍.restrictScalars R) (𝔍.restrictScalars R) (freeRemoveRight χ i) hR

variable {χ}

@[simp]
theorem remove_mk {i : I} (hL : ∀ x, x ∈ 𝔍 → freeRemove χ i x ∈ 𝔍) (x : FreeAlgebra R I) :
    remove 𝔍 hσ χ i hL (Ideal.Quotient.mk 𝔍 x) = Ideal.Quotient.mk 𝔍 (freeRemove χ i x) := by
  rfl

@[simp]
theorem removeRight_mk {i : I} (hR : ∀ x, x ∈ 𝔍 → freeRemoveRight χ i x ∈ 𝔍)
    (x : FreeAlgebra R I) :
    removeRight 𝔍 χ i hR (Ideal.Quotient.mk 𝔍 x) =
      Ideal.Quotient.mk 𝔍 (freeRemoveRight χ i x) := by
  rfl

theorem remove_ι {i : I} (hL : ∀ x, x ∈ 𝔍 → freeRemove χ i x ∈ 𝔍) (j : I) :
    remove 𝔍 hσ χ i hL (Ideal.Quotient.mk 𝔍 (ι R j)) = if i = j then 1 else 0 := by
  rw [remove_mk, freeRemove_ι]
  split_ifs <;> simp

theorem removeRight_ι {i : I} (hR : ∀ x, x ∈ 𝔍 → freeRemoveRight χ i x ∈ 𝔍) (j : I) :
    removeRight 𝔍 χ i hR (Ideal.Quotient.mk 𝔍 (ι R j)) = if i = j then 1 else 0 := by
  rw [removeRight_mk, freeRemoveRight_ι]
  split_ifs <;> simp

@[simp]
theorem removeRight_one {i : I} (hR : ∀ x, x ∈ 𝔍 → freeRemoveRight χ i x ∈ 𝔍) :
    removeRight 𝔍 χ i hR 1 = 0 := by
  simpa using removeRight_mk 𝔍 hR 1

/-- The twisted Leibniz rule of the descended right skew derivative:
`Rᵢ (x y) = x Rᵢ y + Rᵢ x · (χ i) · y`. -/
theorem removeRight_mul {i : I} (hR : ∀ x, x ∈ 𝔍 → freeRemoveRight χ i x ∈ 𝔍)
    (x y : FreeAlgebra R I ⧸ 𝔍) :
    removeRight 𝔍 χ i hR (x * y) =
      x * removeRight 𝔍 χ i hR y + removeRight 𝔍 χ i hR x * scale 𝔍 hσ (χ i) y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, removeRight_mk, freeRemoveRight_mul]
  simp only [map_add, map_mul, scale_mk, removeRight_mk]

/-- The descended left and right skew derivatives commute: `Lᵢ Rⱼ = Rⱼ Lᵢ` when `χ i j = χ j i`. -/
theorem remove_removeRight {i j : I} (h : χ i j = χ j i)
    (hL : ∀ x, x ∈ 𝔍 → freeRemove χ i x ∈ 𝔍) (hR : ∀ x, x ∈ 𝔍 → freeRemoveRight χ j x ∈ 𝔍)
    (x : FreeAlgebra R I ⧸ 𝔍) :
    remove 𝔍 hσ χ i hL (removeRight 𝔍 χ j hR x) =
      removeRight 𝔍 χ j hR (remove 𝔍 hσ χ i hL x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa only [remove_mk, removeRight_mk] using
    congrArg (Ideal.Quotient.mk 𝔍) (freeRemove_freeRemoveRight χ h x)

/-- The descended left skew derivative is homogeneous of degree `-αᵢ`:
`Lᵢ (c · x) = cᵢ (c · Lᵢ x)`. -/
theorem remove_scale {i : I} (hL : ∀ x, x ∈ 𝔍 → freeRemove χ i x ∈ 𝔍) (c : I → R)
    (x : FreeAlgebra R I ⧸ 𝔍) :
    remove 𝔍 hσ χ i hL (scale 𝔍 hσ c x) = c i • scale 𝔍 hσ c (remove 𝔍 hσ χ i hL x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [scale_mk, remove_mk, remove_mk, scale_mk, freeRemove_diagScale]
  exact map_smul (Ideal.Quotient.mkₐ R 𝔍) _ _

/-- The descended right skew derivative is homogeneous of degree `-αᵢ`:
`Rᵢ (c · x) = cᵢ (c · Rᵢ x)`. -/
theorem removeRight_scale {i : I} (hR : ∀ x, x ∈ 𝔍 → freeRemoveRight χ i x ∈ 𝔍) (c : I → R)
    (x : FreeAlgebra R I ⧸ 𝔍) :
    removeRight 𝔍 χ i hR (scale 𝔍 hσ c x) = c i • scale 𝔍 hσ c (removeRight 𝔍 χ i hR x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [scale_mk, removeRight_mk, removeRight_mk, scale_mk, freeRemoveRight_diagScale]
  exact map_smul (Ideal.Quotient.mkₐ R 𝔍) _ _

end HalfQuotient

end TauCeti
