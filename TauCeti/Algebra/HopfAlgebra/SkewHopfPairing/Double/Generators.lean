/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.Double
import TauCeti.Algebra.Coalgebra.Basic

/-!
# Compatibility with a skew-Hopf pairing from generators

Let `φ` be a skew-Hopf pairing of a bialgebra `A` and a Hopf algebra `B`. Algebra maps
`f : A → C` and `g : B → C` induce an algebra map out of the double `D_φ(A, B)` exactly when they
are compatible with `φ` (`SkewHopfPairing.Double.lift`), that is, when they satisfy the cross rule
`Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` for all `a` and `b`
(`SkewHopfPairing.isCompatible_iff_cross`). This file reduces the cross rule to generators.

The two sides are bilinear maps `λ = SkewHopfPairing.crossLeft f g` and
`ρ = SkewHopfPairing.crossRight f g`. Using `φ(a a', b) = Σ φ(a', b₁) φ(a, b₂)` and
coassociativity, `λ(a a', b)` and `ρ(a a', b)` are expressed through `λ` and `ρ` at `a` and `a'`,
evaluated on the legs of `Δ b`. So the elements `a` satisfying the rule against every
element of a subspace `V ⊆ B` with `Δ V ⊆ V ⊗ V` form a subalgebra. Symmetrically, using
`φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')`, the elements `b` satisfying the rule against all of `A` form a
subalgebra. Applying the first step with `V` the span of the generators of `B`, and then the second,
gives the reduction.

## Main definitions and results

* `TauCeti.SkewHopfPairing.crossLeft`, `TauCeti.SkewHopfPairing.crossRight`: the two sides of the
  cross rule, as bilinear maps, computed in any representations of `Δ a` and `Δ b`
  (`crossLeft_apply`, `crossRight_apply`).
* `TauCeti.SkewHopfPairing.isCompatible_iff_crossLeft_eq_crossRight`: compatibility is the
  equality of the two sides.
* `TauCeti.SkewHopfPairing.isCompatible_of_adjoin_eq_top`: if `S` generates `A`, `T` generates
  `B`, the coproduct of every element of `T` lies in the span of `T ⊗ T`, and the cross rule holds
  on `S × T`, then `f` and `g` are compatible.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.1.
-/

public section

open scoped TensorProduct
open Coalgebra WithConv

namespace TauCeti

namespace SkewHopfPairing

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [HopfAlgebra R B] [Semiring C] [Algebra R C] (φ : SkewHopfPairing R A B)

/-- The left side `Σ φ(a₁, b₁) g(b₂) f(a₂)` of the cross rule, as a bilinear map. -/
noncomputable def crossLeft (f : A →ₐ[R] C) (g : B →ₐ[R] C) : A →ₗ[R] B →ₗ[R] C :=
  TensorProduct.curry (φ.convPairing C * toConv (LinearMap.mul' R C ∘ₗ
    TensorProduct.map g.toLinearMap f.toLinearMap ∘ₗ
      (TensorProduct.comm R A B).toLinearMap)).ofConv

/-- The right side `Σ f(a₁) g(b₁) φ(a₂, b₂)` of the cross rule, as a bilinear map. -/
noncomputable def crossRight (f : A →ₐ[R] C) (g : B →ₐ[R] C) : A →ₗ[R] B →ₗ[R] C :=
  TensorProduct.curry (toConv (LinearMap.mul' R C ∘ₗ
    TensorProduct.map f.toLinearMap g.toLinearMap) * φ.convPairing C).ofConv

variable {φ}

/-- The left side of the cross rule in any representations of `Δ a` and `Δ b`. -/
theorem crossLeft_apply (f : A →ₐ[R] C) (g : B →ₐ[R] C) {a : A} {b : B} {ι κ : Type*}
    (ra : Repr R a ι) (rb : Repr R b κ) :
    φ.crossLeft f g a b = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (rb.left j) • (g (rb.right j) * f (ra.right i)) := by
  rw [crossLeft, TensorProduct.curry_apply, (ra.tmul rb).convMul_apply]
  simp [Finset.sum_product, Algebra.smul_def]

/-- The right side of the cross rule in any representations of `Δ a` and `Δ b`. -/
theorem crossRight_apply (f : A →ₐ[R] C) (g : B →ₐ[R] C) {a : A} {b : B} {ι κ : Type*}
    (ra : Repr R a ι) (rb : Repr R b κ) :
    φ.crossRight f g a b = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.right i) (rb.right j) • (f (ra.left i) * g (rb.left j)) := by
  rw [crossRight, TensorProduct.curry_apply, (ra.tmul rb).convMul_apply]
  simp only [Repr.tmul_index, Repr.tmul_left, Repr.tmul_right, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Algebra.smul_def, Algebra.commutes]

/-- A pair of algebra maps is compatible with `φ` exactly when the two sides of the cross rule
agree. -/
theorem isCompatible_iff_crossLeft_eq_crossRight {f : A →ₐ[R] C} {g : B →ₐ[R] C} :
    φ.IsCompatible f g ↔ φ.crossLeft f g = φ.crossRight f g := by
  rw [isCompatible_iff_cross]
  refine ⟨fun h ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_, fun h a b ↦ ?_⟩
  · rw [crossLeft_apply f g (ℛ R a) (ℛ R b), crossRight_apply f g (ℛ R a) (ℛ R b), h]
  · rw [← crossLeft_apply, ← crossRight_apply, h]

/-- Coassociativity, evaluated by a product of three linear maps. -/
private theorem sum_mul_mul_eq {M : Type*} [AddCommMonoid M] [Module R M] [Coalgebra R M]
    (P Q H : M →ₗ[R] C) {b : M} {ι : Type*} (r : Repr R b ι)
    {κ Λ : ι → Type*} (s : ∀ i, Repr R (r.left i) (κ i)) (t : ∀ i, Repr R (r.right i) (Λ i)) :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, P ((s i).left j) * Q ((s i).right j) * H (r.right i) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, P (r.left i) * Q ((t i).left j) * H ((t i).right j) := by
  have h := congrArg (LinearMap.mul' R C ∘ₗ TensorProduct.map P (LinearMap.mul' R C ∘ₗ
    TensorProduct.map Q H)) (sum_tmul_tmul_eq r s t)
  simpa [map_sum, mul_assoc] using h

variable (f : A →ₐ[R] C) (g : B →ₐ[R] C)

/-- `λ(a a', b) = Σ φ(a'₁, b₁) λ(a, b₂) f(a'₂)`. -/
private theorem crossLeft_mul {a a' : A} {b : B} {ι ι' κ : Type*} (ra : Repr R a ι)
    (ra' : Repr R a' ι') (rb : Repr R b κ) :
    φ.crossLeft f g (a * a') b = ∑ k ∈ ra'.index, ∑ j ∈ rb.index,
      φ (ra'.left k) (rb.left j) • (φ.crossLeft f g a (rb.right j) * f (ra'.right k)) := by
  rw [crossLeft_apply f g (ra.mul ra') rb]
  simp only [crossLeft_apply f g ra (ℛ R (rb.right _)), Repr.mul_index, Repr.mul_left,
    Repr.mul_right, Finset.sum_product, φ.apply_mul_left (ℛ R (rb.left _)), map_mul]
  simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_rhs => enter [2, k]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simpa [mul_assoc] using sum_mul_mul_eq (Algebra.linearMap R C ∘ₗ φ (ra'.left k))
    (Algebra.linearMap R C ∘ₗ φ (ra.left i))
    (LinearMap.mulRight R (f (ra.right i) * f (ra'.right k)) ∘ₗ g.toLinearMap) rb
    (fun j ↦ ℛ R (rb.left j)) (fun j ↦ ℛ R (rb.right j))

/-- `Σ φ(a'₁, b₁) ρ(a, b₂) f(a'₂) = Σ φ(a₂, b₂) f(a₁) λ(a', b₁)`. -/
private theorem sum_crossRight_eq_sum_crossLeft {a a' : A} {b : B} {ι ι' κ : Type*}
    (ra : Repr R a ι) (ra' : Repr R a' ι') (rb : Repr R b κ) :
    ∑ k ∈ ra'.index, ∑ j ∈ rb.index,
        φ (ra'.left k) (rb.left j) • (φ.crossRight f g a (rb.right j) * f (ra'.right k)) =
      ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        φ (ra.right i) (rb.right j) • (f (ra.left i) * φ.crossLeft f g a' (rb.left j)) := by
  simp only [crossRight_apply f g ra (ℛ R (rb.right _)), crossLeft_apply f g ra' (ℛ R (rb.left _)),
    Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_assoc]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h := sum_mul_mul_eq (LinearMap.smulRight (φ (ra'.left k)) (1 : C))
    (LinearMap.mulLeft R (f (ra.left i)) ∘ₗ LinearMap.mulRight R (f (ra'.right k)) ∘ₗ
      g.toLinearMap)
    (LinearMap.smulRight (φ (ra.right i)) (1 : C)) rb
    (fun j ↦ ℛ R (rb.left j)) (fun j ↦ ℛ R (rb.right j))
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smulRight_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, smul_mul_assoc,
    mul_smul_comm, smul_smul, one_mul, mul_one] at h
  simpa only [mul_comm] using h.symm

/-- `ρ(a a', b) = Σ φ(a₂, b₂) f(a₁) ρ(a', b₁)`. -/
private theorem crossRight_mul {a a' : A} {b : B} {ι ι' κ : Type*} (ra : Repr R a ι)
    (ra' : Repr R a' ι') (rb : Repr R b κ) :
    φ.crossRight f g (a * a') b = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.right i) (rb.right j) • (f (ra.left i) * φ.crossRight f g a' (rb.left j)) := by
  rw [crossRight_apply f g (ra.mul ra') rb]
  simp only [crossRight_apply f g ra' (ℛ R (rb.left _)), Repr.mul_index, Repr.mul_left,
    Repr.mul_right, Finset.sum_product, φ.apply_mul_left (ℛ R (rb.right _)), map_mul,
    Finset.sum_smul, Finset.smul_sum, Finset.mul_sum, mul_smul_comm, smul_smul,
    mul_assoc]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h := sum_mul_mul_eq
    (LinearMap.mulLeft R (f (ra.left i) * f (ra'.left k)) ∘ₗ g.toLinearMap)
    (LinearMap.smulRight (φ (ra'.right k)) (1 : C))
    (LinearMap.smulRight (φ (ra.right i)) (1 : C)) rb
    (fun j ↦ ℛ R (rb.left j)) (fun j ↦ ℛ R (rb.right j))
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smulRight_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    mul_smul_comm, smul_smul, mul_one, mul_assoc] at h
  simpa only [mul_comm] using h.symm

/-- `λ(a, b b') = Σ φ(a₁, b₁) g(b₂) λ(a₂, b')`. -/
private theorem crossLeft_mul_right {a : A} {b b' : B} {ι κ κ' : Type*} (ra : Repr R a ι)
    (rb : Repr R b κ) (rb' : Repr R b' κ') :
    φ.crossLeft f g a (b * b') = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (rb.left j) • (g (rb.right j) * φ.crossLeft f g (ra.right i) b') := by
  rw [crossLeft_apply f g ra (rb.mul rb')]
  simp only [crossLeft_apply f g (ℛ R (ra.right _)) rb', Repr.mul_index, Repr.mul_left,
    Repr.mul_right, Finset.sum_product, φ.apply_mul_right (ℛ R (ra.left _)), map_mul,
    Finset.sum_smul, Finset.smul_sum, Finset.mul_sum, mul_smul_comm, smul_smul,
    mul_assoc]
  conv_lhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  conv_rhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have h := sum_mul_mul_eq (LinearMap.smulRight (φ.toLinearMap.flip (rb.left j)) (1 : C))
    (LinearMap.smulRight (φ.toLinearMap.flip (rb'.left n)) (1 : C))
    (LinearMap.mulLeft R (g (rb.right j) * g (rb'.right n)) ∘ₗ f.toLinearMap) ra
    (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i))
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, mul_assoc] at h
  simpa only [mul_comm] using h

/-- `Σ φ(a₁, b₁) g(b₂) ρ(a₂, b') = Σ φ(a₂, b'₂) λ(a₁, b) g(b'₁)`. -/
private theorem sum_crossRight_eq_sum_crossLeft_right {a : A} {b b' : B} {ι κ κ' : Type*}
    (ra : Repr R a ι) (rb : Repr R b κ) (rb' : Repr R b' κ') :
    ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        φ (ra.left i) (rb.left j) • (g (rb.right j) * φ.crossRight f g (ra.right i) b') =
      ∑ i ∈ ra.index, ∑ n ∈ rb'.index,
        φ (ra.right i) (rb'.right n) • (φ.crossLeft f g (ra.left i) b * g (rb'.left n)) := by
  simp only [crossRight_apply f g (ℛ R (ra.right _)) rb', crossLeft_apply f g (ℛ R (ra.left _)) rb,
    Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_assoc]
  conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  conv_rhs => enter [2, i, 2, n]; rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have h := sum_mul_mul_eq (LinearMap.smulRight (φ.toLinearMap.flip (rb.left j)) (1 : C))
    (LinearMap.mulLeft R (g (rb.right j)) ∘ₗ LinearMap.mulRight R (g (rb'.left n)) ∘ₗ
      f.toLinearMap)
    (LinearMap.smulRight (φ.toLinearMap.flip (rb'.right n)) (1 : C)) ra
    (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i))
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
    mul_one] at h
  simpa only [mul_comm] using h.symm

/-- `ρ(a, b b') = Σ φ(a₂, b'₂) ρ(a₁, b) g(b'₁)`. -/
private theorem crossRight_mul_right {a : A} {b b' : B} {ι κ κ' : Type*} (ra : Repr R a ι)
    (rb : Repr R b κ) (rb' : Repr R b' κ') :
    φ.crossRight f g a (b * b') = ∑ i ∈ ra.index, ∑ n ∈ rb'.index,
      φ (ra.right i) (rb'.right n) • (φ.crossRight f g (ra.left i) b * g (rb'.left n)) := by
  rw [crossRight_apply f g ra (rb.mul rb')]
  simp only [crossRight_apply f g (ℛ R (ra.left _)) rb, Repr.mul_index, Repr.mul_left,
    Repr.mul_right, Finset.sum_product, φ.apply_mul_right (ℛ R (ra.right _)), map_mul,
    Finset.sum_smul, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc, smul_smul,
    mul_assoc]
  conv_lhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  conv_rhs => enter [2, i, 2, n]; rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have h := sum_mul_mul_eq
    (LinearMap.mulRight R (g (rb.left j) * g (rb'.left n)) ∘ₗ f.toLinearMap)
    (LinearMap.smulRight (φ.toLinearMap.flip (rb.right j)) (1 : C))
    (LinearMap.smulRight (φ.toLinearMap.flip (rb'.right n)) (1 : C)) ra
    (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i))
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
    mul_smul_comm, smul_smul, mul_one] at h
  simpa only [mul_comm] using h.symm

/-! ### Units -/

/-- The representation `Δ 1 = 1 ⊗ 1`. -/
private def reprOne (M : Type*) [Semiring M] [Bialgebra R M] : Repr R (1 : M) Unit where
  index := {()}
  left _ := 1
  right _ := 1
  eq := by simp [Algebra.TensorProduct.one_def]

private theorem crossLeft_one_left (b : B) : φ.crossLeft f g 1 b = g b := by
  conv_rhs => rw [← sum_counit_smul (ℛ R b)]
  simp [crossLeft_apply f g (reprOne A) (ℛ R b), reprOne, map_sum]

private theorem crossRight_one_left (b : B) : φ.crossRight f g 1 b = g b := by
  conv_rhs => rw [← sum_smul_counit (ℛ R b)]
  simp [crossRight_apply f g (reprOne A) (ℛ R b), reprOne, map_sum]

private theorem crossLeft_one_right (a : A) : φ.crossLeft f g a 1 = f a := by
  conv_rhs => rw [← sum_counit_smul (ℛ R a)]
  simp [crossLeft_apply f g (ℛ R a) (reprOne B), reprOne, map_sum]

private theorem crossRight_one_right (a : A) : φ.crossRight f g a 1 = f a := by
  conv_rhs => rw [← sum_smul_counit (ℛ R a)]
  simp [crossRight_apply f g (ℛ R a) (reprOne B), reprOne, map_sum]

/-! ### Reduction to generators -/

/-- If the cross rule holds for `a` in a generating set of `A` and `b` in a submodule `V` of `B`
whose elements have coproducts in `V ⊗ V`, it holds for all `a` and all `b ∈ V`. -/
private theorem crossLeft_eq_crossRight_of_adjoin {S : Set A} (hS : Algebra.adjoin R S = ⊤)
    (V : Submodule R B)
    (hV : ∀ c ∈ V, ∃ (n : ℕ) (r : Repr R c (Fin n)), ∀ i, r.left i ∈ V ∧ r.right i ∈ V)
    (h : ∀ a ∈ S, ∀ c ∈ V, φ.crossLeft f g a c = φ.crossRight f g a c) (a : A) :
    ∀ c ∈ V, φ.crossLeft f g a c = φ.crossRight f g a c := by
  let P : Subalgebra R A :=
    { carrier := {a | ∀ c ∈ V, φ.crossLeft f g a c = φ.crossRight f g a c}
      mul_mem' := fun {a a'} ha ha' c hc ↦ by
        obtain ⟨n, r, hr⟩ := hV c hc
        rw [crossLeft_mul f g (ℛ R a) (ℛ R a') r]
        simp_rw [ha _ (hr _).2]
        rw [sum_crossRight_eq_sum_crossLeft f g (ℛ R a) (ℛ R a') r]
        simp_rw [ha' _ (hr _).1]
        rw [crossRight_mul f g (ℛ R a) (ℛ R a') r]
      add_mem' := fun {a a'} ha ha' c hc ↦ by
        simp only [map_add, LinearMap.add_apply, ha c hc, ha' c hc]
      algebraMap_mem' := fun r c _ ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
          crossLeft_one_left, crossRight_one_left] }
  have hle : Algebra.adjoin R S ≤ P := Algebra.adjoin_le fun a ha ↦ h a ha
  exact hle (hS ▸ Algebra.mem_top (x := a))

/-- If the cross rule holds for all `a` and `b` in a generating set of `B`, it holds for all
`a` and `b`. -/
private theorem crossLeft_eq_crossRight_of_adjoin_right {T : Set B}
    (hT : Algebra.adjoin R T = ⊤) (h : ∀ b ∈ T, ∀ a, φ.crossLeft f g a b = φ.crossRight f g a b)
    (b : B) (a : A) : φ.crossLeft f g a b = φ.crossRight f g a b := by
  let P : Subalgebra R B :=
    { carrier := {b | ∀ a, φ.crossLeft f g a b = φ.crossRight f g a b}
      mul_mem' := fun {b b'} hb hb' a ↦ by
        have hb : ∀ x, φ.crossLeft f g x b = φ.crossRight f g x b := hb
        have hb' : ∀ x, φ.crossLeft f g x b' = φ.crossRight f g x b' := hb'
        rw [crossLeft_mul_right f g (ℛ R a) (ℛ R b) (ℛ R b')]
        simp_rw [hb']
        rw [sum_crossRight_eq_sum_crossLeft_right f g (ℛ R a) (ℛ R b) (ℛ R b')]
        simp_rw [hb]
        rw [crossRight_mul_right f g (ℛ R a) (ℛ R b) (ℛ R b')]
      add_mem' := fun {b b'} hb hb' a ↦ by simp only [map_add, hb a, hb' a]
      algebraMap_mem' := fun r a ↦ by
        show φ.crossLeft f g a (algebraMap R B r) = φ.crossRight f g a (algebraMap R B r)
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, crossLeft_one_right,
          crossRight_one_right] }
  have hle : Algebra.adjoin R T ≤ P := Algebra.adjoin_le fun b hb ↦ h b hb
  exact hle (hT ▸ Algebra.mem_top (x := b)) a

variable {f g}

/-- **Compatibility from generators.** Let `S` generate `A` and `T` generate `B` as algebras, with
the coproduct of every element of `T` in the span of `T ⊗ T`. If the cross rule
`Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` holds for `a ∈ S` and `b ∈ T`, then `f` and
`g` are compatible with `φ`. -/
theorem isCompatible_of_adjoin_eq_top {S : Set A} (hS : Algebra.adjoin R S = ⊤) {T : Set B}
    (hT : Algebra.adjoin R T = ⊤)
    (hΔ : ∀ b ∈ T, comul (R := R) b ∈ Submodule.span R (Set.image2 (· ⊗ₜ[R] ·) T T))
    (h : ∀ a ∈ S, ∀ b ∈ T, φ.crossLeft f g a b = φ.crossRight f g a b) :
    φ.IsCompatible f g := by
  have hV : ∀ c ∈ Submodule.span R T, ∃ (n : ℕ) (r : Repr R c (Fin n)),
      ∀ i, r.left i ∈ Submodule.span R T ∧ r.right i ∈ Submodule.span R T := by
    intro c hc
    have hc' : comul (R := R) c ∈ Submodule.span R (Set.image2 (· ⊗ₜ[R] ·) T T) := by
      induction hc using Submodule.span_induction with
      | mem x hx => exact hΔ x hx
      | zero => simp
      | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
      | smul r x _ hx => simpa only [map_smul] using Submodule.smul_mem _ r hx
    obtain ⟨n, w, z, hz⟩ := Submodule.mem_span_set'.mp hc'
    choose u hu v hv huv using fun i ↦ (z i).property
    refine ⟨n, ⟨Finset.univ, fun i ↦ w i • u i, v, ?_⟩, fun i ↦
      ⟨Submodule.smul_mem _ _ (Submodule.subset_span (hu i)), Submodule.subset_span (hv i)⟩⟩
    simp only [← TensorProduct.smul_tmul', huv, hz]
  have h₁ := crossLeft_eq_crossRight_of_adjoin f g hS _ hV fun a ha c hc ↦
    LinearMap.eqOn_span (fun b hb ↦ h a ha b hb) hc
  refine isCompatible_iff_crossLeft_eq_crossRight.mpr (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦
    crossLeft_eq_crossRight_of_adjoin_right f g hT
      (fun b hb a ↦ h₁ a b (Submodule.subset_span hb)) b a)

end SkewHopfPairing

end TauCeti
