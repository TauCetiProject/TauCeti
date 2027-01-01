/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.LinearAlgebra.PiTensorProduct.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Map

/-!
# Separating tensors by product forms

The product forms `PiTensorProduct.dualDistrib (⨂ₜ i, f i)`, for linear forms `f i` on finitely many
projective modules, separate the elements of the tensor product of the modules.

Over a nontrivial commutative semiring without zero divisors, such as an integral domain, a pure
tensor `⨂ₜ i, v i` of nonzero vectors of finitely many projective modules, for instance of vector
spaces over a field, is nonzero. Each `v i` is detected by a linear form
`f i` with `f i (v i) ≠ 0`, and the product form `PiTensorProduct.dualDistrib (⨂ₜ i, f i)` takes
the value `∏ i, f i (v i) ≠ 0` on the pure tensor.

Over a ring with zero divisors this fails: over `ℤ/4`, the tensor square of `ℤ/4` is `ℤ/4`, and
`2 ⊗ 2 = 4 = 0` although `2 ≠ 0`.

## Main results

* `PiTensorProduct.eq_of_forall_dualDistrib_eq`: tensors of finitely many projective modules are
  equal if all product forms agree on them.
* `PiTensorProduct.tprod_ne_zero`: a pure tensor of nonzero vectors of finitely many projective
  modules over a nontrivial commutative semiring without zero divisors is nonzero.
* `PiTensorProduct.tprod_eq_zero_iff`: such a pure tensor vanishes exactly when one of its factors
  does.
* `PiTensorProduct.nontrivial_iff`: such a tensor product is nonzero exactly when all factors are.
-/

public section

namespace PiTensorProduct

open Module
open scoped TensorProduct

variable {ι R : Type*} [Finite ι] [CommSemiring R]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Projective R (M i)]

/-- Two elements of a tensor product of finitely many projective modules are equal if all products
of linear forms of the factors agree on them. -/
theorem eq_of_forall_dualDistrib_eq {x y : ⨂[R] i, M i}
    (h : ∀ φ : ∀ i, Dual R (M i),
      dualDistrib (tprod R φ) x = dualDistrib (tprod R φ) y) : x = y := by
  have := Fintype.ofFinite ι
  -- Embed the modules `M i` in the free modules `M i →₀ R`, and compare coordinates there.
  choose s hs using fun i ↦ Projective.out (R := R) (P := M i)
  let b (i : ι) : Basis (M i) R (M i →₀ R) := Finsupp.basisSingleOne
  refine Function.LeftInverse.injective (TauCeti.PiTensorProduct.map_map_of_leftInverse hs)
    ((Basis.piTensorProduct b).ext_elem fun p ↦ ?_)
  have key : (Basis.piTensorProduct b).coord p ∘ₗ PiTensorProduct.map s =
      dualDistrib (tprod R fun i ↦ (b i).coord (p i) ∘ₗ s i) :=
    PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ by
      simp [Basis.piTensorProduct_repr_tprod_apply]
  simpa only [← key, LinearMap.comp_apply, Basis.coord_apply] using
    h fun i ↦ (b i).coord (p i) ∘ₗ s i

variable [NoZeroDivisors R] [Nontrivial R]

/-- **A pure tensor of nonzero vectors is nonzero**, for a finite family of projective modules over
a nontrivial commutative semiring without zero divisors, such as an integral domain. -/
theorem tprod_ne_zero {v : ∀ i, M i} (hv : ∀ i, v i ≠ 0) : tprod R v ≠ 0 := by
  have := Fintype.ofFinite ι
  choose f hf using fun i ↦ Projective.exists_dual_ne_zero R (hv i)
  intro h
  have := congrArg (dualDistrib (tprod R f)) h
  rw [dualDistrib_apply, map_zero] at this
  exact Finset.prod_ne_zero_iff.2 (fun i _ ↦ hf i) this

/-- Over a nontrivial commutative semiring without zero divisors, such as an integral domain, a pure
tensor of vectors of finitely many projective modules is zero exactly when one of the vectors is
zero. -/
@[simp]
theorem tprod_eq_zero_iff {v : ∀ i, M i} : tprod R v = 0 ↔ ∃ i, v i = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ (tprod R).map_coord_zero i hi⟩
  by_contra hv
  exact tprod_ne_zero (fun i hi ↦ hv ⟨i, hi⟩) h

/-- Over a nontrivial commutative semiring without zero divisors, a tensor product of finitely many
projective modules is nonzero exactly when all of its factors are. -/
@[simp]
theorem nontrivial_iff : Nontrivial (⨂[R] i, M i) ↔ ∀ i, Nontrivial (M i) := by
  refine ⟨fun _ i ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := exists_tprod_ne_zero R M
    exact nontrivial_of_ne (v i) 0 fun hi ↦ hv (tprod_eq_zero_iff.2 ⟨i, hi⟩)
  · choose v hv using fun i ↦ exists_ne (0 : M i)
    exact nontrivial_of_ne _ _ (tprod_ne_zero hv)

end PiTensorProduct
