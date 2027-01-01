/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tensor maps of families of linear maps

Mathlib's `PiTensorProduct.map_update_add` says that `PiTensorProduct.map` is additive in each
factor. This file records the form of that statement used when two tensor maps are compared
directly: if two families of linear maps agree away from one index `k`, then the sum of their
tensor maps is the tensor map of the family whose `k`-th factor is the sum of the two `k`-th
factors. It also records that a tensor map over an empty index type is the identity, that the
tensor map of factorwise left inverses is a left inverse, that a semilinear tensor map along `σ`
over an empty index type is `σ` under the scalar identification `PiTensorProduct.isEmptyEquiv`,
that a tensor map with a zero factor is zero, that a tensor map with surjective factors is
surjective, and that scaling every factor of a tensor map scales it by the product of the scalars.

## Main results

* `TauCeti.PiTensorProduct.map_add_map_eq_map_update`: the sum of two tensor maps whose factors
  agree away from one index.
* `TauCeti.PiTensorProduct.map_update_tprod`: an endomorphism acting in one slot changes only that
  entry of a pure tensor.
* `TauCeti.PiTensorProduct.map_of_isEmpty`: a tensor map over an empty index type is the
  identity.
* `TauCeti.PiTensorProduct.map_map_of_leftInverse`: factorwise left inverses tensor to a left
  inverse.
* `TauCeti.PiTensorProduct.isEmptyEquiv_map`: over an empty index type, a tensor map along
  `σ : R →+* S` is `σ` under the identifications of the tensor products with the scalars.
* `TauCeti.PiTensorProduct.map_eq_zero_of_eq_zero`: a tensor map with a zero factor is zero.
* `TauCeti.PiTensorProduct.map_surjective`: a tensor map with surjective factors is surjective.
* `TauCeti.PiTensorProduct.map_smul_univ`: scaling the `i`-th factor of a tensor map by `c i` for
  every `i` scales the tensor map by `∏ i, c i`.
-/

public section

open scoped TensorProduct

universe uι uR us ut

namespace TauCeti.PiTensorProduct

variable {ι : Type uι} {R : Type uR} {s : ι → Type us} {t : ι → Type ut}
  [CommSemiring R] [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)] [∀ i, AddCommMonoid (t i)]
  [∀ i, Module R (t i)]

/-- Two tensor maps whose factors agree away from one index `k` add up to the tensor map with the
sum of their factors at `k`. -/
theorem map_add_map_eq_map_update [DecidableEq ι] (f g : ∀ i, s i →ₗ[R] t i) (k : ι)
    (h : ∀ i, i ≠ k → f i = g i) :
    PiTensorProduct.map f + PiTensorProduct.map g =
      PiTensorProduct.map (Function.update f k (f k + g k)) := by
  rw [PiTensorProduct.map_update_add, Function.update_eq_self,
    ← Function.eq_update_iff.2 ⟨rfl, fun i hi ↦ (h i hi).symm⟩]

/-- An endomorphism `f` acting in the slot `j` changes only that entry of a pure tensor. This
precedes `PiTensorProduct.map_tprod` as a simp lemma, which leaves a family with an update. -/
@[simp high]
theorem map_update_tprod [DecidableEq ι] (j : ι) (f : s j →ₗ[R] s j) (v : ∀ i, s i) :
    PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) j f) (PiTensorProduct.tprod R v) =
      PiTensorProduct.tprod R (Function.update v j (f (v j))) := by
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext i
  obtain rfl | hi := eq_or_ne i j <;> simp [*]

/-- Over an empty index type, every tensor map of endomorphisms is the identity. -/
@[simp]
theorem map_of_isEmpty [IsEmpty ι] (f : ∀ i, s i →ₗ[R] s i) :
    PiTensorProduct.map f = LinearMap.id := by
  rw [Subsingleton.elim f fun _ ↦ LinearMap.id, PiTensorProduct.map_id]

/-- If each `f i` is a left inverse of `g i`, then the tensor map of `f` undoes the tensor map
of `g`. -/
theorem map_map_of_leftInverse {f : ∀ i, t i →ₗ[R] s i} {g : ∀ i, s i →ₗ[R] t i}
    (h : ∀ i, Function.LeftInverse (f i) (g i)) (z : ⨂[R] i, s i) :
    PiTensorProduct.map f (PiTensorProduct.map g z) = z := by
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    show (fun i ↦ f i ∘ₗ g i) = fun _ ↦ LinearMap.id from funext fun i ↦ LinearMap.ext (h i),
    PiTensorProduct.map_id, LinearMap.id_apply]

section semilinear

variable {S : Type*} [CommSemiring S] {σ : R →+* S} {u : ι → Type*} [∀ i, AddCommMonoid (u i)]
  [∀ i, Module S (u i)]

/-- Over an empty index type, a tensor map along `σ : R →+* S` corresponds to `σ` under the
identifications `PiTensorProduct.isEmptyEquiv` of both tensor products with the scalars. -/
@[simp]
theorem isEmptyEquiv_map [IsEmpty ι] (f : ∀ i, s i →ₛₗ[σ] u i) (x : ⨂[R] i, s i) :
    PiTensorProduct.isEmptyEquiv ι (PiTensorProduct.map f x) =
      σ (PiTensorProduct.isEmptyEquiv ι x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A tensor map with a zero factor is zero. -/
theorem map_eq_zero_of_eq_zero (f : ∀ i, s i →ₛₗ[σ] u i) {k : ι} (hk : f k = 0) :
    PiTensorProduct.map f = 0 := by
  ext v
  simpa using (PiTensorProduct.tprod S).map_coord_zero k (by simp [hk])

/-- A tensor map with surjective factors is surjective. The index type may be infinite. -/
theorem map_surjective [RingHomSurjective σ] {f : ∀ i, s i →ₛₗ[σ] u i}
    (hf : ∀ i, Function.Surjective (f i)) : Function.Surjective (PiTensorProduct.map f) := by
  choose g hg using hf
  rw [← LinearMap.range_eq_top, PiTensorProduct.map_range_eq_span_tprod, eq_top_iff,
    ← PiTensorProduct.span_tprod_eq_top]
  refine Submodule.span_mono ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨fun i ↦ g i (q i), by simp only [hg]⟩

/-- Scaling the `i`-th factor of a tensor map by `c i`, for every `i`, scales the tensor map by
`∏ i, c i`. This is `MultilinearMap.map_smul_univ` for `PiTensorProduct.mapMultilinear`, stated in
terms of `PiTensorProduct.map`. -/
theorem map_smul_univ [Fintype ι] (c : ι → S) (f : ∀ i, s i →ₛₗ[σ] u i) :
    PiTensorProduct.map (fun i ↦ c i • f i) = (∏ i, c i) • PiTensorProduct.map f := by
  simpa only [PiTensorProduct.mapMultilinear_apply, RingHom.id_apply] using
    (PiTensorProduct.mapMultilinear R s u).map_smul_univ c f

end semilinear

end TauCeti.PiTensorProduct
