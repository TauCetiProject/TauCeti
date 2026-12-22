/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.Double
import TauCeti.Algebra.Bialgebra.Repr
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.Coalgebra.Repr

/-!
# Compatibility with a skew-Hopf pairing from generators

Let `φ` be a skew-Hopf pairing of a bialgebra `A` and a Hopf algebra `B`. Algebra maps
`f : A → C` and `g : B → C` induce an algebra map out of the double `D_φ(A, B)` exactly when they
are compatible with `φ` (`SkewHopfPairing.Double.lift`), that is, when they satisfy the cross rule
`Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` for all `a` and `b`
(`SkewHopfPairing.isCompatible_iff_cross`). This file reduces the cross rule to generators. The
reduction does not use the antipode, so it holds for a bialgebra `B`.

The two sides are the bilinear maps `λ = SkewHopfPairing.crossLeft f g` and
`ρ = SkewHopfPairing.crossRight f g`. Using `φ(a a', b) = Σ φ(a', b₁) φ(a, b₂)` and
coassociativity, `λ(a a', b)` and `ρ(a a', b)` are expressed through `λ` and `ρ` at `a` and `a'`,
evaluated on the legs of `Δ b`. So the elements `a` satisfying the rule against every
element of a subspace `V ⊆ B` with `Δ V ⊆ V ⊗ V` form a subalgebra. Symmetrically, using
`φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')`, the elements `b` satisfying the rule against all of `A` form a
subalgebra. Applying the first step with `V` the span of the generators of `B`, and then the second,
gives the reduction.

## Main results

* `TauCeti.SkewHopfPairing.crossLeft_mul`, `TauCeti.SkewHopfPairing.crossRight_mul`,
  `TauCeti.SkewHopfPairing.crossLeft_mul_right`, `TauCeti.SkewHopfPairing.crossRight_mul_right`:
  the two sides of the cross rule at a product in `A` or in `B`.
* `TauCeti.SkewHopfPairing.crossLeft_eq_crossRight_of_adjoin_eq_top`: if `S` generates `A`, `T`
  generates `B`, the coproduct of every element of `T` lies in the span of `T ⊗ T`, and the cross
  rule holds on `S × T`, then it holds for all elements.
* `TauCeti.SkewHopfPairing.isCompatible_of_adjoin_eq_top`: if moreover `B` is a Hopf algebra, then
  `f` and `g` are compatible.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.1.
-/

public section

open scoped TensorProduct
open Coalgebra

namespace TauCeti

namespace SkewHopfPairing

/-! ### Coassociativity for two functionals and one linear map -/

section Coassoc

variable {R M C : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Coalgebra R M]
  [Semiring C] [Algebra R C] (p q : M →ₗ[R] R) (H : M →ₗ[R] C) {b : M} {ι : Type*}
  (r : Repr R b ι) {κ Λ : ι → Type*} (s : ∀ i, Repr R (r.left i) (κ i))
  (t : ∀ i, Repr R (r.right i) (Λ i))

/-- `Σ p(b₁) q(b₂) H(b₃)`, with the coproduct split on the left and on the right. -/
private theorem sum_smul_right_eq :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, (p ((s i).left j) * q ((s i).right j)) • H (r.right i) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, (p (r.left i) * q ((t i).left j)) • H ((t i).right j) := by
  simpa only [LinearMap.smulRight_apply, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
    mul_one, mul_comm] using sum_mul_mul_eq (p.smulRight (1 : C)) (q.smulRight (1 : C)) H r s t

/-- `Σ p(b₁) q(b₃) H(b₂)`, with the coproduct split on the left and on the right. -/
private theorem sum_smul_middle_eq :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, (p ((s i).left j) * q (r.right i)) • H ((s i).right j) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, (p (r.left i) * q ((t i).right j)) • H ((t i).left j) := by
  simpa only [LinearMap.smulRight_apply, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
    mul_one, mul_comm] using sum_mul_mul_eq (p.smulRight (1 : C)) H (q.smulRight (1 : C)) r s t

/-- `Σ p(b₂) q(b₃) H(b₁)`, with the coproduct split on the left and on the right. -/
private theorem sum_smul_left_eq :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, (p ((s i).right j) * q (r.right i)) • H ((s i).left j) =
      ∑ i ∈ r.index, ∑ j ∈ (t i).index, (p ((t i).left j) * q ((t i).right j)) • H (r.left i) := by
  simpa only [LinearMap.smulRight_apply, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
    mul_one, mul_comm] using sum_mul_mul_eq H (p.smulRight (1 : C)) (q.smulRight (1 : C)) r s t

end Coassoc

section Bialgebra

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B] [Semiring C] [Algebra R C] {φ : SkewHopfPairing R A B}

/-! ### Products -/

variable (f : A →ₐ[R] C) (g : B →ₐ[R] C)

/-- The left side of the cross rule at a product in `A`:
`λ(a a', b) = Σ φ(a'₁, b₁) λ(a, b₂) f(a'₂)`, where `λ` is `crossLeft f g`. -/
theorem crossLeft_mul {a a' : A} {b : B} {ι ι' κ : Type*} (ra : Repr R a ι)
    (ra' : Repr R a' ι') (rb : Repr R b κ) :
    φ.crossLeft f g (a * a') b = ∑ k ∈ ra'.index, ∑ j ∈ rb.index,
      φ (ra'.left k) (rb.left j) • (φ.crossLeft f g a (rb.right j) * f (ra'.right k)) := by
  rw [crossLeft_apply f g (ra.mul ra') rb]
  simp only [crossLeft_apply f g ra (ℛ R (rb.right _)), Repr.mul_index, Repr.mul_left,
    Repr.mul_right, Finset.sum_product, φ.apply_mul_left (ℛ R (rb.left _)), map_mul]
  simp only [Finset.sum_smul, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc, smul_smul, mul_assoc]
  conv_rhs => enter [2, k]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    sum_smul_right_eq (φ (ra'.left k)) (φ (ra.left i))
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
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    (sum_smul_middle_eq (φ (ra'.left k)) (φ (ra.right i)) (LinearMap.mulLeft R (f (ra.left i)) ∘ₗ
      LinearMap.mulRight R (f (ra'.right k)) ∘ₗ g.toLinearMap) rb
      (fun j ↦ ℛ R (rb.left j)) (fun j ↦ ℛ R (rb.right j))).symm

/-- The right side of the cross rule at a product in `A`:
`ρ(a a', b) = Σ φ(a₂, b₂) f(a₁) ρ(a', b₁)`, where `ρ` is `crossRight f g`. -/
theorem crossRight_mul {a a' : A} {b : B} {ι ι' κ : Type*} (ra : Repr R a ι)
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
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    (sum_smul_left_eq (φ (ra'.right k)) (φ (ra.right i))
      (LinearMap.mulLeft R (f (ra.left i) * f (ra'.left k)) ∘ₗ g.toLinearMap) rb
      (fun j ↦ ℛ R (rb.left j)) (fun j ↦ ℛ R (rb.right j))).symm

/-- The left side of the cross rule at a product in `B`:
`λ(a, b b') = Σ φ(a₁, b₁) g(b₂) λ(a₂, b')`, where `λ` is `crossLeft f g`. -/
theorem crossLeft_mul_right {a : A} {b b' : B} {ι κ κ' : Type*} (ra : Repr R a ι)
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
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    sum_smul_right_eq (φ.toLinearMap.flip (rb.left j)) (φ.toLinearMap.flip (rb'.left n))
      (LinearMap.mulLeft R (g (rb.right j) * g (rb'.right n)) ∘ₗ f.toLinearMap) ra
      (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i))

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
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    (sum_smul_middle_eq (φ.toLinearMap.flip (rb.left j)) (φ.toLinearMap.flip (rb'.right n))
      (LinearMap.mulLeft R (g (rb.right j)) ∘ₗ LinearMap.mulRight R (g (rb'.left n)) ∘ₗ
        f.toLinearMap) ra
      (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i))).symm

/-- The right side of the cross rule at a product in `B`:
`ρ(a, b b') = Σ φ(a₂, b'₂) ρ(a₁, b) g(b'₁)`, where `ρ` is `crossRight f g`. -/
theorem crossRight_mul_right {a : A} {b b' : B} {ι κ κ' : Type*} (ra : Repr R a ι)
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
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    (sum_smul_left_eq (φ.toLinearMap.flip (rb.right j)) (φ.toLinearMap.flip (rb'.right n))
      (LinearMap.mulRight R (g (rb.left j) * g (rb'.left n)) ∘ₗ f.toLinearMap) ra
      (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i))).symm

/-! ### Units -/

/-- The left side of the cross rule at `1 ∈ A` is `g`. -/
@[simp]
theorem crossLeft_one_left (b : B) : φ.crossLeft f g 1 b = g b := by
  conv_rhs => rw [← sum_counit_smul (ℛ R b)]
  simp [crossLeft_apply f g (Repr.one R A) (ℛ R b), map_sum]

/-- The right side of the cross rule at `1 ∈ A` is `g`. -/
@[simp]
theorem crossRight_one_left (b : B) : φ.crossRight f g 1 b = g b := by
  conv_rhs => rw [← sum_smul_counit (ℛ R b)]
  simp [crossRight_apply f g (Repr.one R A) (ℛ R b), map_sum]

/-- The left side of the cross rule at `1 ∈ B` is `f`. -/
@[simp]
theorem crossLeft_one_right (a : A) : φ.crossLeft f g a 1 = f a := by
  conv_rhs => rw [← sum_counit_smul (ℛ R a)]
  simp [crossLeft_apply f g (ℛ R a) (Repr.one R B), map_sum]

/-- The right side of the cross rule at `1 ∈ B` is `f`. -/
@[simp]
theorem crossRight_one_right (a : A) : φ.crossRight f g a 1 = f a := by
  conv_rhs => rw [← sum_smul_counit (ℛ R a)]
  simp [crossRight_apply f g (ℛ R a) (Repr.one R B), map_sum]

/-! ### Reduction to generators -/

/-- If the cross rule holds for `a` in a generating set of `A` and `b` in a submodule `V` of `B`
whose elements have coproducts in `V ⊗ V`, it holds for all `a` and all `b ∈ V`. -/
private theorem crossLeft_eq_crossRight_of_adjoin {S : Set A} (hS : Algebra.adjoin R S = ⊤)
    (V : Submodule R B)
    (hV : ∀ c ∈ V, ∃ (n : ℕ) (r : Repr R c (Fin n)), ∀ i, r.left i ∈ V ∧ r.right i ∈ V)
    (h : ∀ a ∈ S, ∀ c ∈ V, φ.crossLeft f g a c = φ.crossRight f g a c) (a : A) :
    ∀ c ∈ V, φ.crossLeft f g a c = φ.crossRight f g a c := by
  have ha : a ∈ Algebra.adjoin R S := hS ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r =>
    intro c _
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, crossLeft_one_left,
      crossRight_one_left]
  | add a a' _ _ ha ha' =>
    intro c hc
    simp only [map_add, LinearMap.add_apply, ha c hc, ha' c hc]
  | mul a a' _ _ ha ha' =>
    intro c hc
    obtain ⟨n, r, hr⟩ := hV c hc
    rw [crossLeft_mul f g (ℛ R a) (ℛ R a') r]
    simp_rw [ha _ (hr _).2]
    rw [sum_crossRight_eq_sum_crossLeft f g (ℛ R a) (ℛ R a') r]
    simp_rw [ha' _ (hr _).1]
    rw [crossRight_mul f g (ℛ R a) (ℛ R a') r]

/-- If the cross rule holds for all `a` and `b` in a generating set of `B`, it holds for all
`a` and `b`. -/
private theorem crossLeft_eq_crossRight_of_adjoin_right {T : Set B}
    (hT : Algebra.adjoin R T = ⊤) (h : ∀ b ∈ T, ∀ a, φ.crossLeft f g a b = φ.crossRight f g a b)
    (b : B) : ∀ a, φ.crossLeft f g a b = φ.crossRight f g a b := by
  have hb : b ∈ Algebra.adjoin R T := hT ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem b hb => exact h b hb
  | algebraMap r =>
    intro a
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, crossLeft_one_right, crossRight_one_right]
  | add b b' _ _ hb hb' =>
    intro a
    simp only [map_add, hb a, hb' a]
  | mul b b' _ _ hb hb' =>
    intro a
    rw [crossLeft_mul_right f g (ℛ R a) (ℛ R b) (ℛ R b')]
    simp_rw [hb']
    rw [sum_crossRight_eq_sum_crossLeft_right f g (ℛ R a) (ℛ R b) (ℛ R b')]
    simp_rw [hb]
    rw [crossRight_mul_right f g (ℛ R a) (ℛ R b) (ℛ R b')]

variable {f g}

/-- **The cross rule from generators.** Let `S` generate `A` and `T` generate `B` as algebras, with
the coproduct of every element of `T` in the span of `T ⊗ T`. If the cross rule
`Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` holds for `a ∈ S` and `b ∈ T`, then it holds
for all `a` and `b`. -/
theorem crossLeft_eq_crossRight_of_adjoin_eq_top {S : Set A} (hS : Algebra.adjoin R S = ⊤)
    {T : Set B} (hT : Algebra.adjoin R T = ⊤)
    (hΔ : ∀ b ∈ T, comul (R := R) b ∈ Submodule.span R (Set.image2 (· ⊗ₜ[R] ·) T T))
    (h : ∀ a ∈ S, ∀ b ∈ T, φ.crossLeft f g a b = φ.crossRight f g a b) :
    φ.crossLeft f g = φ.crossRight f g := by
  have hV : ∀ c ∈ Submodule.span R T, ∃ (n : ℕ) (r : Repr R c (Fin n)),
      ∀ i, r.left i ∈ Submodule.span R T ∧ r.right i ∈ Submodule.span R T := by
    intro c hc
    obtain ⟨n, w, z, hz⟩ := Submodule.mem_span_set'.mp
      ((Submodule.map_span_le comul T _).mpr hΔ (Submodule.mem_map_of_mem hc))
    choose u hu v hv huv using fun i ↦ (z i).property
    refine ⟨n, ⟨Finset.univ, fun i ↦ w i • u i, v, ?_⟩, fun i ↦
      ⟨Submodule.smul_mem _ _ (Submodule.subset_span (hu i)), Submodule.subset_span (hv i)⟩⟩
    simp only [← TensorProduct.smul_tmul', huv, hz]
  have h₁ := crossLeft_eq_crossRight_of_adjoin f g hS _ hV fun a ha c hc ↦
    LinearMap.eqOn_span (fun b hb ↦ h a ha b hb) hc
  exact LinearMap.ext₂ fun a b ↦ crossLeft_eq_crossRight_of_adjoin_right f g hT
    (fun b hb a ↦ h₁ a b (Submodule.subset_span hb)) b a

end Bialgebra

/-- **Compatibility from generators.** Let `B` be a Hopf algebra, and let `S` generate `A` and `T`
generate `B` as algebras, with the coproduct of every element of `T` in the span of `T ⊗ T`. If the
cross rule `Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` holds for `a ∈ S` and `b ∈ T`, then
`f` and `g` are compatible with `φ`. -/
theorem isCompatible_of_adjoin_eq_top {R A B C : Type*} [CommSemiring R] [Semiring A]
    [Bialgebra R A] [Semiring B] [HopfAlgebra R B] [Semiring C] [Algebra R C]
    {φ : SkewHopfPairing R A B} {f : A →ₐ[R] C} {g : B →ₐ[R] C} {S : Set A}
    (hS : Algebra.adjoin R S = ⊤) {T : Set B} (hT : Algebra.adjoin R T = ⊤)
    (hΔ : ∀ b ∈ T, comul (R := R) b ∈ Submodule.span R (Set.image2 (· ⊗ₜ[R] ·) T T))
    (h : ∀ a ∈ S, ∀ b ∈ T, φ.crossLeft f g a b = φ.crossRight f g a b) :
    φ.IsCompatible f g :=
  isCompatible_iff_crossLeft_eq_crossRight.mpr
    (crossLeft_eq_crossRight_of_adjoin_eq_top hS hT hΔ h)

end SkewHopfPairing

end TauCeti
