/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.LinearAlgebra.TensorProduct.Contraction

/-!
# The canonical element of a skew-Hopf pairing

Let `φ` be a skew-Hopf pairing of bialgebras `A` and `B`. An element `c = Σ cᵢ ⊗ dᵢ` of `A ⊗ B` is
the canonical element of `φ` if `Σ φ(a, dᵢ) cᵢ = a` and `Σ φ(cᵢ, b) dᵢ = b` for all `a` and `b`.
Thus the `cᵢ` with the functionals `φ(·, dᵢ)` reconstruct every element of `A`, and the `dᵢ` with
the functionals `φ(cᵢ, ·)` every element of `B`, so such an element exists only for a perfect
pairing of finite projective modules. For the evaluation pairing of a finite-dimensional bialgebra
with the co-opposite of its dual, it is `Σ eᵢ ⊗ eⁱ` for any basis `eᵢ`.

If `φ` has a canonical element `c`, then contracting with `φ` detects equality of tensors with a leg
in `A` or `B`, and turns the pairing axioms into the identities `(Δ ⊗ id) c = c₁₃ c₂₃` and
`(id ⊗ Δ) c = c₁₃ c₁₂`. If moreover `A` is a Hopf algebra, then `c` is invertible in the algebra
`A ⊗ B`, with inverse `(S ⊗ id) c`. If `A` and `B` are both Hopf algebras, then `c` gives an
R-matrix of the double of `φ`.

## Main definitions and results

* `TauCeti.SkewHopfPairing.IsCanonicalElement`: the canonical elements of a skew-Hopf pairing.
* `TauCeti.SkewHopfPairing.IsCanonicalElement.unique`: there is at most one canonical element.
* `TauCeti.SkewHopfPairing.IsCanonicalElement.tensor_ext` and
  `TauCeti.SkewHopfPairing.IsCanonicalElement.tensor_ext_left`: if there is a canonical element, a
  tensor with a leg in `B` or in `A` is determined by its contractions.
* `TauCeti.SkewHopfPairing.IsCanonicalElement.comul_left` and
  `TauCeti.SkewHopfPairing.IsCanonicalElement.comul_right`: `(Δ ⊗ id) c = c₁₃ c₂₃` and
  `(id ⊗ Δ) c = c₁₃ c₁₂`.
* `TauCeti.SkewHopfPairing.IsCanonicalElement.mul_map_antipode` and
  `TauCeti.SkewHopfPairing.IsCanonicalElement.map_antipode_mul`: `(S ⊗ id) c` is the inverse of `c`
  if `A` is a Hopf algebra.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, §IX.4.
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra
open Algebra.TensorProduct (includeLeft includeRight)

namespace TauCeti.SkewHopfPairing

/-! ### Canonical elements -/

section Bialgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B]

/-- An element `c = Σ cᵢ ⊗ dᵢ` of `A ⊗ B` is the canonical element of the pairing `φ` if
`Σ φ(a, dᵢ) cᵢ = a` for all `a` and `Σ φ(cᵢ, b) dᵢ = b` for all `b`. It is unique if it
exists (`IsCanonicalElement.unique`). -/
structure IsCanonicalElement (φ : SkewHopfPairing R A B) (c : A ⊗[R] B) : Prop where
  /-- `Σ φ(a, dᵢ) cᵢ = a`. -/
  tensorComponent_apply (a : A) : LinearMap.tensorComponent (φ a) c = a
  /-- `Σ φ(cᵢ, b) dᵢ = b`. -/
  tensorComponent_comm (b : B) :
    LinearMap.tensorComponent (φ.toLinearMap.flip b) (TensorProduct.comm R A B c) = b

namespace IsCanonicalElement

variable {φ : SkewHopfPairing R A B} {c : A ⊗[R] B}

/-- If the pairing `φ` has a canonical element, a tensor in `M ⊗ B` is determined by its
contractions `Σ φ(a, bᵢ) mᵢ` with elements of `A`. -/
theorem tensor_ext {M : Type*} [AddCommMonoid M] [Module R M] (hc : φ.IsCanonicalElement c)
    {s t : M ⊗[R] B} (h : ∀ a, LinearMap.tensorComponent (φ a) s =
      LinearMap.tensorComponent (φ a) t) : s = t :=
  TensorProduct.ext_of_tensorComponent_eq (β := φ.toLinearMap) hc.tensorComponent_comm h

/-- If the pairing `φ` has a canonical element, a tensor in `A ⊗ M` is determined by its
contractions `Σ φ(aᵢ, b) mᵢ` with elements of `B`. -/
theorem tensor_ext_left {M : Type*} [AddCommMonoid M] [Module R M] (hc : φ.IsCanonicalElement c)
    {s t : A ⊗[R] M} (h : ∀ b,
      LinearMap.tensorComponent (φ.toLinearMap.flip b) (TensorProduct.comm R A M s) =
        LinearMap.tensorComponent (φ.toLinearMap.flip b) (TensorProduct.comm R A M t)) : s = t :=
  (TensorProduct.comm R A M).injective <|
    TensorProduct.ext_of_tensorComponent_eq (β := φ.toLinearMap.flip)
      (c := TensorProduct.comm R A B c) (by simpa using hc.tensorComponent_apply) h

/-- A skew-Hopf pairing has at most one canonical element. -/
theorem unique (hc : φ.IsCanonicalElement c) {c' : A ⊗[R] B} (hc' : φ.IsCanonicalElement c') :
    c = c' :=
  hc.tensor_ext fun a ↦ by rw [hc.tensorComponent_apply, hc'.tensorComponent_apply]

/-! ### Canonical elements and coproducts -/

/-- Contracting `(f ⊗ id) c` with `a` gives `f(a)`. -/
theorem tensorComponent_map_id {M : Type*} [AddCommMonoid M] [Module R M]
    (hc : φ.IsCanonicalElement c) (f : A →ₗ[R] M) (a : A) :
    LinearMap.tensorComponent (φ a) (TensorProduct.map f .id c) = f a := by
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id, hc.tensorComponent_apply]

/-- Contracting `(id ⊗ f) c` with `b` gives `f(b)`. -/
theorem tensorComponent_comm_map_id {M : Type*} [AddCommMonoid M] [Module R M]
    (hc : φ.IsCanonicalElement c) (f : B →ₗ[R] M) (b : B) :
    LinearMap.tensorComponent (φ.toLinearMap.flip b)
      (TensorProduct.comm R A M (TensorProduct.map .id f c)) = f b := by
  rw [← TensorProduct.map_comm, LinearMap.tensorComponent_map, LinearMap.comp_id,
    hc.tensorComponent_comm]

/-- Contracting `(f ⊗ id) c` with `a` gives `f(a)`, for an algebra map `f`. -/
theorem tensorComponent_algHom_map_id {C : Type*} [Semiring C] [Algebra R C]
    (hc : φ.IsCanonicalElement c) (f : A →ₐ[R] C) (a : A) :
    LinearMap.tensorComponent (φ a) (Algebra.TensorProduct.map f (.id R B) c) = f a := by
  rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id, hc.tensorComponent_map_id,
    AlgHom.toLinearMap_apply]

/-- Contracting `(id ⊗ f) c` with `b` gives `f(b)`, for an algebra map `f`. -/
theorem tensorComponent_comm_algHom_map_id {C : Type*} [Semiring C] [Algebra R C]
    (hc : φ.IsCanonicalElement c) (f : B →ₐ[R] C) (b : B) :
    LinearMap.tensorComponent (φ.toLinearMap.flip b)
      (TensorProduct.comm R A C (Algebra.TensorProduct.map (.id R A) f c)) = f b := by
  rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id,
    hc.tensorComponent_comm_map_id, AlgHom.toLinearMap_apply]

/-- `(Δ ⊗ id) c = c₁₃ c₂₃` in `(A ⊗ A) ⊗ B`. -/
theorem comul_left (hc : φ.IsCanonicalElement c) :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom R A) (.id R B) c =
      Algebra.TensorProduct.map (includeLeft : A →ₐ[R] A ⊗[R] A) (.id R B) c *
        Algebra.TensorProduct.map (includeRight : A →ₐ[R] A ⊗[R] A) (.id R B) c := by
  refine hc.tensor_ext fun a ↦ ?_
  rw [φ.tensorComponent_apply_mul (ℛ R a)]
  simp [hc.tensorComponent_algHom_map_id, (ℛ R a).eq]

/-- `(id ⊗ Δ) c = c₁₃ c₁₂` in `A ⊗ (B ⊗ B)`. -/
theorem comul_right (hc : φ.IsCanonicalElement c) :
    Algebra.TensorProduct.map (.id R A) (Bialgebra.comulAlgHom R B) c =
      Algebra.TensorProduct.map (.id R A) (includeRight : B →ₐ[R] B ⊗[R] B) c *
        Algebra.TensorProduct.map (.id R A) (includeLeft : B →ₐ[R] B ⊗[R] B) c := by
  refine hc.tensor_ext_left fun b ↦ ?_
  rw [φ.tensorComponent_flip_mul (ℛ R b)]
  simp [hc.tensorComponent_comm_algHom_map_id, (ℛ R b).eq]

end IsCanonicalElement

end Bialgebra

/-! ### Invertibility -/

section HopfAlgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] [Semiring B]
  [Bialgebra R B] {φ : SkewHopfPairing R A B} {c : A ⊗[R] B}

namespace IsCanonicalElement

/-- The inverse of the canonical element `c` in the algebra `A ⊗ B` is `(S ⊗ id) c`. -/
theorem mul_map_antipode (hc : φ.IsCanonicalElement c) :
    c * TensorProduct.map (HopfAlgebra.antipode R) .id c = 1 := by
  refine hc.tensor_ext fun a ↦ ?_
  rw [φ.tensorComponent_apply_mul (ℛ R a)]
  simp only [hc.tensorComponent_apply, hc.tensorComponent_map_id]
  rw [HopfAlgebra.sum_mul_antipode_eq_smul]
  simp [Algebra.TensorProduct.one_def]

/-- The inverse of the canonical element `c` in the algebra `A ⊗ B` is `(S ⊗ id) c`. -/
theorem map_antipode_mul (hc : φ.IsCanonicalElement c) :
    TensorProduct.map (HopfAlgebra.antipode R) .id c * c = 1 := by
  refine hc.tensor_ext fun a ↦ ?_
  rw [φ.tensorComponent_apply_mul (ℛ R a)]
  simp only [hc.tensorComponent_apply, hc.tensorComponent_map_id]
  rw [HopfAlgebra.sum_antipode_mul_eq_smul]
  simp [Algebra.TensorProduct.one_def]

end IsCanonicalElement

end HopfAlgebra

end TauCeti.SkewHopfPairing
