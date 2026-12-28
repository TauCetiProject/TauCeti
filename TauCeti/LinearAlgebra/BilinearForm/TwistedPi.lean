/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# Orthogonal sums twisted by a self-map of the index set

Let `B i` be a finite family of bilinear forms on a module `M`, indexed by `ι`, and let `σ` be a
self-map of `ι`. The *twisted orthogonal sum* is the form `∑ i, B i (x i) (y (σ i))` on `ι → M`: the
factor `i` pairs with the factor `σ i`, instead of with itself as in the orthogonal sum
`LinearMap.BilinForm.pi`.

This is the form carried by the direct sum of a finite family of lattices that is permuted by
duality. If the family contains with each lattice `Λ i` its dual `Λ (σ i)`, and `B i` is the perfect
pairing of `Λ i` with `Λ (σ i)`, then the twisted orthogonal sum makes `⨁ i, Λ i` self-dual. It is
alternating when `σ` is an involution, `B (σ i) y x = -B i x y` and `B i` is alternating for every
fixed point `i` of `σ`.

## Main definitions

* `LinearMap.BilinForm.twistedPi B σ`: the form `∑ i, B i (x i) (y (σ i))` on `ι → M`.

## Main results

* `LinearMap.BilinForm.isAlt_twistedPi`: the twisted orthogonal sum along an involution is
  alternating if the forms at `i` and `σ i` are negative transposes of each other and the forms at
  the fixed points are alternating.
* `LinearMap.BilinForm.isPerfPair_twistedPi`: the twisted orthogonal sum of perfect pairings along
  a bijection is a perfect pairing.
* `LinearMap.BilinForm.baseChange_twistedPi_apply`: the base change of a twisted orthogonal sum in
  terms of the base changes of its members.

## References

* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.15, for this form on the direct sum of a self-dual segment of
  a lattice chain.
-/

public section

open TensorProduct

namespace LinearMap.BilinForm

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]

/-- The orthogonal sum of a finite family of bilinear forms on `M`, twisted by a self-map `σ` of the
index set: the form `∑ i, B i (x i) (y (σ i))` on `ι → M`, which pairs the factor `i` with the
factor `σ i` by `B i`. -/
def twistedPi (B : ι → LinearMap.BilinForm R M) (σ : ι → ι) : LinearMap.BilinForm R (ι → M) :=
  (pi B).compl₂ (LinearMap.funLeft R M σ)

/-- The twisted orthogonal sum pairs the `i`th component with the `σ i`th component. -/
@[simp]
theorem twistedPi_apply (B : ι → LinearMap.BilinForm R M) (σ : ι → ι) (x y : ι → M) :
    twistedPi B σ x y = ∑ i, B i (x i) (y (σ i)) := by
  simp [twistedPi, LinearMap.funLeft_apply]

/-- Pairing on the left with a vector supported in the factor `i` reads off the component `σ i`. -/
theorem twistedPi_apply_single_left [DecidableEq ι] (B : ι → LinearMap.BilinForm R M) (σ : ι → ι)
    (i : ι) (x : M) (y : ι → M) : twistedPi B σ (Pi.single i x) y = B i x (y (σ i)) := by
  rw [twistedPi, LinearMap.compl₂_apply, pi_apply_single_left, LinearMap.funLeft_apply]

/-- Twisting by the identity gives the orthogonal sum. -/
@[simp]
theorem twistedPi_id (B : ι → LinearMap.BilinForm R M) : twistedPi B _root_.id = pi B := by
  ext x y
  simp

/-- **Alternating twisted sums.** The twisted orthogonal sum along an involution `σ` is alternating
if `B (σ i) y x` is the negative of `B i x y` for every `i`, and `B i` is alternating for every
fixed point `i` of `σ`. No assumption on `2` is needed. If `B (σ i) = B i` for every `i`, the
hypotheses hold as soon as every `B i` is alternating. -/
theorem isAlt_twistedPi {B : ι → LinearMap.BilinForm R M} {σ : ι → ι} (hσ : σ.Involutive)
    (hB : ∀ i x y, B i x y + B (σ i) y x = 0) (hfix : ∀ i, σ i = i → (B i).IsAlt) :
    (twistedPi B σ).IsAlt := by
  intro x
  rw [twistedPi_apply]
  -- the terms at `i` and `σ i` cancel if `σ i ≠ i`, and the term at a fixed point vanishes
  refine Finset.sum_involution (fun i _ ↦ σ i) (fun i _ ↦ ?_) (fun i _ hi h ↦ hi ?_)
    (fun _ _ ↦ Finset.mem_univ _) fun i _ ↦ hσ i
  · rw [hσ i, hB]
  · rw [h, (hfix i h).self_eq_zero]

/-- **Perfect twisted sums.** The twisted orthogonal sum of perfect pairings along a bijective
self-map of the index set is a perfect pairing. -/
theorem isPerfPair_twistedPi (B : ι → LinearMap.BilinForm R M) [∀ i, (B i).IsPerfPair]
    {σ : ι → ι} (hσ : σ.Bijective) : (twistedPi B σ).IsPerfPair := by
  obtain ⟨σ, rfl⟩ : ∃ τ : Equiv.Perm ι, ⇑τ = σ :=
    ⟨.ofBijective σ hσ, Equiv.coe_ofBijective σ hσ⟩
  have h : twistedPi B σ = (pi B).compl₁₂ (LinearEquiv.refl R (ι → M)).toLinearMap
      (LinearEquiv.funCongrLeft R M σ).toLinearMap := by
    ext x y
    simp
  rw [h]
  infer_instance

/-- **Base change of a twisted sum.** The base change of the twisted orthogonal sum pairs the `i`th
component of a vector of `A ⊗[R] (ι → M)` with the `σ i`th component by the base change of `B i`. -/
theorem baseChange_twistedPi_apply (A : Type*) [CommSemiring A] [Algebra R A]
    (B : ι → LinearMap.BilinForm R M) (σ : ι → ι) (x y : A ⊗[R] (ι → M)) :
    (twistedPi B σ).baseChange A x y =
      ∑ i, (B i).baseChange A ((LinearMap.proj i).lTensor A x)
        ((LinearMap.proj (σ i)).lTensor A y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', Finset.sum_add_distrib]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy', Finset.sum_add_distrib]
    | tmul b y => simp [Finset.sum_smul]

end LinearMap.BilinForm
