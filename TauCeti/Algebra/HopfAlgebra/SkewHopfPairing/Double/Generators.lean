/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.Double
import TauCeti.Algebra.BigOperators.Finset.SumComm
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
evaluated on the legs of `Δ b`. If `N` is a subcoalgebra of `B`, then the elements `a` satisfying
the rule against every element of `N` form a subalgebra. Symmetrically, using
`φ(a, b b') = Σ φ(a₁, b) φ(a₂, b')`, the elements `b` satisfying the rule against all of `A` form a
subalgebra. So the rule holds everywhere if it holds on `S × N`, where the set `S` generates `A` and
the subcoalgebra `N` generates `B`. The set `S` need not span a subcoalgebra of `A`.

## Main results

* `TauCeti.SkewHopfPairing.crossLeft_mul_left`, `TauCeti.SkewHopfPairing.crossRight_mul_left`,
  `TauCeti.SkewHopfPairing.crossLeft_mul_right`, `TauCeti.SkewHopfPairing.crossRight_mul_right`:
  the two sides of the cross rule at a product in `A` or in `B`.
* `TauCeti.SkewHopfPairing.crossLeft_eq_crossRight_of_subcoalgebra`: if a set `S` generates `A`, a
  subcoalgebra `N` generates `B` and the cross rule holds on `S × N`, then it holds for all
  elements. Here `B` need only be a bialgebra.
* `TauCeti.SkewHopfPairing.crossLeft_eq_crossRight_of_adjoin_eq_top`: the same for generators of `A`
  and generators of `B` whose span is a subcoalgebra.
* `TauCeti.SkewHopfPairing.isCompatible_of_subcoalgebra`: for a Hopf algebra `B`, compatibility can
  be checked by the cross rule on `S × N`, with `S` and `N` as above.
* `TauCeti.SkewHopfPairing.isCompatible_of_adjoin_eq_top`: for a Hopf algebra `B`, compatibility can
  be checked by the cross rule on generators of `A` and on generators of `B` whose span is a
  subcoalgebra.

## References

* I. Heckenberger, *Lusztig isomorphisms for Drinfel'd doubles of bosonizations of Nichols
  algebras of diagonal type*, J. Algebra 323 (2010), arXiv:0710.4521, §4.1.
-/

public section

open scoped TensorProduct
open Coalgebra

namespace TauCeti

namespace SkewHopfPairing

section Bialgebra

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [Bialgebra R B] [Semiring C] [Algebra R C] {φ : SkewHopfPairing R A B}

/-! ### Products -/

variable (f : A →ₐ[R] C) (g : B →ₐ[R] C)

/-- The left side of the cross rule at a product in `A`:
`λ(a a', b) = Σ φ(a'₁, b₁) λ(a, b₂) f(a'₂)`, where `λ` is `crossLeft f g`. -/
theorem crossLeft_mul_left {a a' : A} {b : B} {ι' κ : Type*} (ra' : Repr R a' ι')
    (rb : Repr R b κ) :
    φ.crossLeft f g (a * a') b = ∑ k ∈ ra'.index, ∑ j ∈ rb.index,
      φ (ra'.left k) (rb.left j) • (φ.crossLeft f g a (rb.right j) * f (ra'.right k)) := by
  rw [crossLeft_apply f g ((ℛ R a).mul ra') rb]
  simp only [crossLeft_apply f g (ℛ R a) (ℛ R (rb.right _)), Repr.mul_index, Repr.mul_left,
    Repr.mul_right, Finset.sum_product, φ.apply_mul_left (ℛ R (rb.left _)), map_mul]
  simp only [Finset.sum_smul, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc, smul_smul, mul_assoc]
  refine Eq.trans ?_ Finset.sum_comm_cycle.symm
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    rb.sum_smul_right_eq (fun j ↦ ℛ R (rb.left j)) (fun j ↦ ℛ R (rb.right j))
      (φ (ra'.left k)) (φ ((ℛ R a).left i))
      (LinearMap.mulRight R (f ((ℛ R a).right i) * f (ra'.right k)) ∘ₗ g.toLinearMap)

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
  refine Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun i _ ↦ Eq.trans ?_ Finset.sum_comm)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    (rb.sum_smul_middle_eq (fun j ↦ ℛ R (rb.left j)) (fun j ↦ ℛ R (rb.right j))
      (φ (ra'.left k)) (φ (ra.right i)) (LinearMap.mulLeft R (f (ra.left i)) ∘ₗ
        LinearMap.mulRight R (f (ra'.right k)) ∘ₗ g.toLinearMap)).symm

/-- The right side of the cross rule at a product in `A`:
`ρ(a a', b) = Σ φ(a₂, b₂) f(a₁) ρ(a', b₁)`, where `ρ` is `crossRight f g`. -/
theorem crossRight_mul_left {a a' : A} {b : B} {ι κ : Type*} (ra : Repr R a ι)
    (rb : Repr R b κ) :
    φ.crossRight f g (a * a') b = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.right i) (rb.right j) • (f (ra.left i) * φ.crossRight f g a' (rb.left j)) := by
  rw [crossRight_apply f g (ra.mul (ℛ R a')) rb]
  simp only [crossRight_apply f g (ℛ R a') (ℛ R (rb.left _)), Repr.mul_index, Repr.mul_left,
    Repr.mul_right, Finset.sum_product, φ.apply_mul_left (ℛ R (rb.right _)), map_mul,
    Finset.sum_smul, Finset.smul_sum, Finset.mul_sum, mul_smul_comm, smul_smul,
    mul_assoc]
  refine Finset.sum_congr rfl fun i _ ↦ Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    (rb.sum_smul_left_eq (fun j ↦ ℛ R (rb.left j)) (fun j ↦ ℛ R (rb.right j))
      (φ ((ℛ R a').right k)) (φ (ra.right i))
      (LinearMap.mulLeft R (f (ra.left i) * f ((ℛ R a').left k)) ∘ₗ g.toLinearMap)).symm

/-- The left side of the cross rule at a product in `B`:
`λ(a, b b') = Σ φ(a₁, b₁) g(b₂) λ(a₂, b')`, where `λ` is `crossLeft f g`. -/
theorem crossLeft_mul_right {a : A} {b b' : B} {ι κ : Type*} (ra : Repr R a ι)
    (rb : Repr R b κ) :
    φ.crossLeft f g a (b * b') = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
      φ (ra.left i) (rb.left j) • (g (rb.right j) * φ.crossLeft f g (ra.right i) b') := by
  rw [crossLeft_apply f g ra (rb.mul (ℛ R b'))]
  simp only [crossLeft_apply f g (ℛ R (ra.right _)) (ℛ R b'), Repr.mul_index, Repr.mul_left,
    Repr.mul_right, Finset.sum_product, φ.apply_mul_right (ℛ R (ra.left _)), map_mul,
    Finset.sum_smul, Finset.smul_sum, Finset.mul_sum, mul_smul_comm, smul_smul,
    mul_assoc]
  refine Finset.sum_comm_cycle.symm.trans (Eq.trans ?_ Finset.sum_comm_four.symm)
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    ra.sum_smul_right_eq (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i))
      (φ.toLinearMap.flip (rb.left j)) (φ.toLinearMap.flip ((ℛ R b').left n))
      (LinearMap.mulLeft R (g (rb.right j) * g ((ℛ R b').right n)) ∘ₗ f.toLinearMap)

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
  refine Finset.sum_comm_four.trans (Eq.trans ?_ (Finset.sum_comm_four.trans Finset.sum_comm).symm)
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    (ra.sum_smul_middle_eq (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i))
      (φ.toLinearMap.flip (rb.left j)) (φ.toLinearMap.flip (rb'.right n))
      (LinearMap.mulLeft R (g (rb.right j)) ∘ₗ LinearMap.mulRight R (g (rb'.left n)) ∘ₗ
        f.toLinearMap)).symm

/-- The right side of the cross rule at a product in `B`:
`ρ(a, b b') = Σ φ(a₂, b'₂) ρ(a₁, b) g(b'₁)`, where `ρ` is `crossRight f g`. -/
theorem crossRight_mul_right {a : A} {b b' : B} {ι κ' : Type*} (ra : Repr R a ι)
    (rb' : Repr R b' κ') :
    φ.crossRight f g a (b * b') = ∑ i ∈ ra.index, ∑ n ∈ rb'.index,
      φ (ra.right i) (rb'.right n) • (φ.crossRight f g (ra.left i) b * g (rb'.left n)) := by
  rw [crossRight_apply f g ra ((ℛ R b).mul rb')]
  simp only [crossRight_apply f g (ℛ R (ra.left _)) (ℛ R b), Repr.mul_index, Repr.mul_left,
    Repr.mul_right, Finset.sum_product, φ.apply_mul_right (ℛ R (ra.right _)), map_mul,
    Finset.sum_smul, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc, smul_smul,
    mul_assoc]
  refine Finset.sum_comm_cycle.symm.trans
    (Eq.trans ?_ (Finset.sum_comm_four.trans Finset.sum_comm).symm)
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.flip_apply, toLinearMap_apply, AlgHom.toLinearMap_apply, mul_comm, mul_assoc] using
    (ra.sum_smul_left_eq (fun i ↦ ℛ R (ra.left i)) (fun i ↦ ℛ R (ra.right i))
      (φ.toLinearMap.flip ((ℛ R b).right j)) (φ.toLinearMap.flip (rb'.right n))
      (LinearMap.mulRight R (g ((ℛ R b).left j) * g (rb'.left n)) ∘ₗ f.toLinearMap)).symm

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

/-- If the cross rule holds for `a` in a generating set of `A` and `b` in a subcoalgebra `N` of `B`,
then it holds for all `a` and all `b ∈ N`. -/
private theorem crossLeft_eq_crossRight_of_adjoin {S : Set A} (hS : Algebra.adjoin R S = ⊤)
    (N : Subcoalgebra R B)
    (h : ∀ a ∈ S, ∀ c ∈ N, φ.crossLeft f g a c = φ.crossRight f g a c) (a : A) :
    ∀ c ∈ N, φ.crossLeft f g a c = φ.crossRight f g a c := by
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
    obtain ⟨r, hr⟩ := N.exists_repr hc
    rw [crossLeft_mul_left f g (ℛ R a') r]
    simp_rw [ha _ (hr _).2]
    rw [sum_crossRight_eq_sum_crossLeft f g (ℛ R a) (ℛ R a') r]
    simp_rw [ha' _ (hr _).1]
    rw [crossRight_mul_left f g (ℛ R a) r]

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
    rw [crossLeft_mul_right f g (ℛ R a) (ℛ R b)]
    simp_rw [hb']
    rw [sum_crossRight_eq_sum_crossLeft_right f g (ℛ R a) (ℛ R b) (ℛ R b')]
    simp_rw [hb]
    rw [crossRight_mul_right f g (ℛ R a) (ℛ R b')]

variable {f g}

/-- **The cross rule from a generating set and a generating subcoalgebra.** Let the set
`S` generate `A` and the subcoalgebra `N` of `B` generate `B` as algebras. If the cross rule
`Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` holds for `a ∈ S` and `b ∈ N`, then it holds
for all `a` and `b`. -/
theorem crossLeft_eq_crossRight_of_subcoalgebra {S : Set A} (hS : Algebra.adjoin R S = ⊤)
    {N : Subcoalgebra R B} (hN : Algebra.adjoin R (N : Set B) = ⊤)
    (h : ∀ a ∈ S, ∀ b ∈ N, φ.crossLeft f g a b = φ.crossRight f g a b) :
    φ.crossLeft f g = φ.crossRight f g :=
  LinearMap.ext₂ fun a b ↦ crossLeft_eq_crossRight_of_adjoin_right f g hN
    (fun b hb a ↦ crossLeft_eq_crossRight_of_adjoin f g hS N h a b hb) b a

/-- **The cross rule from generators.** Let `u` and `v` generate `A` and `B` as algebras, let `ru x`
be a representation of `Δ (u x)`, and let `rv y` be a representation of `Δ (v y)` whose legs lie in
the span of the `v y`, so that this span is a subcoalgebra. If the cross rule
`Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` holds for each `a = u x` and `b = v y`, computed
in these representations, then it holds for all `a` and `b`. -/
theorem crossLeft_eq_crossRight_of_adjoin_eq_top {α β : Type*}
    {u : α → A} {v : β → B} (hu : Algebra.adjoin R (Set.range u) = ⊤)
    (hv : Algebra.adjoin R (Set.range v) = ⊤) {ι : α → Type*} (ru : ∀ x, Repr R (u x) (ι x))
    {κ : β → Type*} (rv : ∀ y, Repr R (v y) (κ y))
    (hrv : ∀ y, ∀ j ∈ (rv y).index, (rv y).left j ∈ Submodule.span R (Set.range v) ∧
      (rv y).right j ∈ Submodule.span R (Set.range v))
    (h : ∀ x y, ∑ i ∈ (ru x).index, ∑ j ∈ (rv y).index,
        φ ((ru x).left i) ((rv y).left j) • (g ((rv y).right j) * f ((ru x).right i)) =
      ∑ i ∈ (ru x).index, ∑ j ∈ (rv y).index,
        φ ((ru x).right i) ((rv y).right j) • (f ((ru x).left i) * g ((rv y).left j))) :
    φ.crossLeft f g = φ.crossRight f g := by
  refine crossLeft_eq_crossRight_of_subcoalgebra hu
    (N := .ofSubmodule _ fun _ ↦ Subcoalgebra.comul_mem_range_of_mem_span rv hrv)
    (top_unique (hv.symm.le.trans (Algebra.adjoin_mono Submodule.subset_span))) ?_
  -- Both sides are linear in `b`, so the rule extends from the `v y` to their span.
  rintro _ ⟨x, rfl⟩ b hb
  refine LinearMap.eqOn_span (Set.forall_mem_range.mpr fun y ↦ ?_)
    (Subcoalgebra.mem_ofSubmodule.mp hb)
  rw [crossLeft_apply f g (ru x) (rv y), crossRight_apply f g (ru x) (rv y), h x y]

end Bialgebra

/-! ### Compatibility -/

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring B]
  [HopfAlgebra R B] [Semiring C] [Algebra R C] {φ : SkewHopfPairing R A B}

/-- **Compatibility can be checked on a generating set and a generating subcoalgebra.** Let the set
`S` generate `A` and the subcoalgebra `N` of `B` generate `B` as algebras. If the cross rule
`Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` holds for all `a ∈ S` and `b ∈ N`, then `f` and
`g` are compatible with `φ`. -/
theorem isCompatible_of_subcoalgebra {f : A →ₐ[R] C} {g : B →ₐ[R] C} {S : Set A}
    {N : Subcoalgebra R B} (hS : Algebra.adjoin R S = ⊤)
    (hN : Algebra.adjoin R (N : Set B) = ⊤)
    (h : ∀ a ∈ S, ∀ b ∈ N, ∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R b).index,
        φ ((ℛ R a).left i) ((ℛ R b).left j) • (g ((ℛ R b).right j) * f ((ℛ R a).right i)) =
      ∑ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R b).index,
        φ ((ℛ R a).right i) ((ℛ R b).right j) • (f ((ℛ R a).left i) * g ((ℛ R b).left j))) :
    φ.IsCompatible f g :=
  isCompatible_iff_crossLeft_eq_crossRight.mpr <|
    crossLeft_eq_crossRight_of_subcoalgebra hS hN fun a ha b hb ↦ by
      rw [crossLeft_apply f g (ℛ R a) (ℛ R b), crossRight_apply f g (ℛ R a) (ℛ R b), h a ha b hb]

/-- **Compatibility can be checked on generators.** Let `u` and `v` generate `A` and `B` as
algebras, let `ru x` be a representation of `Δ (u x)`, and let `rv y` be a representation of
`Δ (v y)` whose legs lie in the span of the `v y`, so that this span is a subcoalgebra. If the cross
rule `Σ φ(a₁, b₁) g(b₂) f(a₂) = Σ f(a₁) g(b₁) φ(a₂, b₂)` holds for each `a = u x` and `b = v y`,
computed in these representations, then `f` and `g` are compatible with `φ`. -/
theorem isCompatible_of_adjoin_eq_top {f : A →ₐ[R] C} {g : B →ₐ[R] C} {α β : Type*}
    {u : α → A} {v : β → B} (hu : Algebra.adjoin R (Set.range u) = ⊤)
    (hv : Algebra.adjoin R (Set.range v) = ⊤) {ι : α → Type*} (ru : ∀ x, Repr R (u x) (ι x))
    {κ : β → Type*} (rv : ∀ y, Repr R (v y) (κ y))
    (hrv : ∀ y, ∀ j ∈ (rv y).index, (rv y).left j ∈ Submodule.span R (Set.range v) ∧
      (rv y).right j ∈ Submodule.span R (Set.range v))
    (h : ∀ x y, ∑ i ∈ (ru x).index, ∑ j ∈ (rv y).index,
        φ ((ru x).left i) ((rv y).left j) • (g ((rv y).right j) * f ((ru x).right i)) =
      ∑ i ∈ (ru x).index, ∑ j ∈ (rv y).index,
        φ ((ru x).right i) ((rv y).right j) • (f ((ru x).left i) * g ((rv y).left j))) :
    φ.IsCompatible f g :=
  isCompatible_iff_crossLeft_eq_crossRight.mpr
    (crossLeft_eq_crossRight_of_adjoin_eq_top hu hv ru rv hrv h)

end SkewHopfPairing

end TauCeti
