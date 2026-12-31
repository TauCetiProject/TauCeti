/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
-- Private: `CliffordAlgebra.contractRight_ι_mul` and
-- `Module.Basis.exteriorAlgebra_eq_prod_map_sort` are used only inside proofs.
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Zero
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# The constant term of an exterior algebra element

Mathlib's `ExteriorAlgebra.algebraMapInv : ExteriorAlgebra R M →ₐ[R] R` is the algebra
homomorphism killing every generator; it reads off the degree-zero component, the left inverse of
`algebraMap`. This file records how it interacts with functoriality and with the operations that the
exterior algebra inherits from being the Clifford algebra of the zero form: induced linear maps, the
grade involution, and reversion preserve the constant term, and contracting from the left or from
the right against a linear functional produces the same constant term.

These are the facts that make the scalar part of a Clifford algebra, read through
`CliffordAlgebra.equivExterior`, natural under quadratic isometries, invariant under the grade
involution and reversion, and cyclic.

## Main results

* `ExteriorAlgebra.algebraMapInv_ι`: generators have constant term zero.
* `ExteriorAlgebra.algebraMapInv_eq_zero_of_mem_exteriorPower`: so does every element of a
  positive exterior power.
* `ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_exteriorPower_zero`: an element of `⋀⁰ M` is
  the scalar given by its constant term.
* `ExteriorAlgebra.algebraMap_algebraMapInv`: for the zero module every element is the scalar given
  by its constant term.
* `ExteriorAlgebra.algebraMapInv_map`, `ExteriorAlgebra.algebraMapInv_involute`, and
  `ExteriorAlgebra.algebraMapInv_reverse`: induced linear maps, the grade involution, and reversion
  preserve the constant term.
* `ExteriorAlgebra.algebraMapInv_contractRight`: left and right contraction against the same
  functional have the same constant term.
* `ExteriorAlgebra.algebraMapInv_contractLeft_contractLeft_ι_mul_ι` and
  `exteriorPower.pairingDual_ιMulti_two_apply`: contracting a bivector with `f` and then with `g`
  leaves as constant term its pairing with `f ∧ g`, so on `m ∧ n` the determinant
  `f m * g n - f n * g m`.
* `Module.Basis.exteriorAlgebra_repr_empty`: the constant term is the coordinate at the empty index
  set in the basis `Module.Basis.ExteriorAlgebra` attached to any basis of `M`.
* `Module.Basis.eq_zero_of_contractLeft_coord_eq_zero`: an element of positive degree killed by
  every coordinate contraction is zero.
-/

public section

universe u v

namespace ExteriorAlgebra

open CliffordAlgebra

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- A generator of the exterior algebra has constant term zero. -/
@[simp]
theorem algebraMapInv_ι (m : M) : algebraMapInv (ι R m) = 0 := by
  simp [algebraMapInv]

/-- An element of a positive exterior power `⋀ⁿ M`, `n ≠ 0`, has constant term zero. -/
theorem algebraMapInv_eq_zero_of_mem_exteriorPower {n : ℕ} (hn : n ≠ 0) {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) : algebraMapInv x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [exteriorPower, pow_succ'] at hx
  have hle : LinearMap.range (ι R : M →ₗ[R] ExteriorAlgebra R M) * ⋀[R]^k M ≤
      LinearMap.ker (algebraMapInv : ExteriorAlgebra R M →ₐ[R] R).toLinearMap :=
    Submodule.mul_le.mpr fun _ ⟨m, hm⟩ _ _ ↦ by simp [← hm]
  exact hle hx

/-- An element of `⋀⁰ M` is the scalar given by its constant term. -/
theorem algebraMap_algebraMapInv_of_mem_exteriorPower_zero {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^0 M) : algebraMap R (ExteriorAlgebra R M) (algebraMapInv x) = x := by
  rw [exteriorPower, pow_zero] at hx
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
  rw [algebraMap_leftInverse M r]

/-- For the zero module the exterior algebra is the scalars: every element is the scalar given by
its constant term, so `algebraMapInv` is also a right inverse of `algebraMap`. -/
theorem algebraMap_algebraMapInv [Subsingleton M] (x : ExteriorAlgebra R M) :
    algebraMap R (ExteriorAlgebra R M) (algebraMapInv x) = x := by
  obtain ⟨r, rfl⟩ := algebraMap_surjective_of_subsingleton (0 : QuadraticForm R M) x
  rw [algebraMap_leftInverse M r]

/-- Induced exterior-algebra maps preserve the constant term. -/
@[simp]
theorem algebraMapInv_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (x : ExteriorAlgebra R M) :
    algebraMapInv (_root_.ExteriorAlgebra.map f x) = algebraMapInv x := by
  have h : algebraMapInv.comp (_root_.ExteriorAlgebra.map f) = algebraMapInv :=
    ExteriorAlgebra.hom_ext <| LinearMap.ext fun m ↦ by simp
  exact AlgHom.congr_fun h x

/-- The grade involution preserves the constant term. -/
@[simp]
theorem algebraMapInv_involute (x : ExteriorAlgebra R M) :
    algebraMapInv (involute x) = algebraMapInv x := by
  have h : algebraMapInv.comp (involute (Q := (0 : QuadraticForm R M))) = algebraMapInv :=
    CliffordAlgebra.hom_ext <| LinearMap.ext fun m => by simp
  exact AlgHom.congr_fun h x

/-- Reversion preserves the constant term. -/
@[simp]
theorem algebraMapInv_reverse (x : ExteriorAlgebra R M) :
    algebraMapInv (reverse x) = algebraMapInv x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m _ =>
    rw [reverse.map_mul, reverse_ι, map_mul, map_mul]
    simp

/-- Contracting from the right or from the left against the same functional `d` gives the same
constant term: both are `d` evaluated on the degree-one component. -/
theorem algebraMapInv_contractRight (d : Module.Dual R M) (x : ExteriorAlgebra R M) :
    algebraMapInv (contractRight x d) = algebraMapInv (contractLeft d x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | ι_mul x m _ =>
    rw [contractRight_ι_mul, contractLeft_ι_mul]
    simp

/-- **Two contractions of a product of two generators.** Contracting `m ∧ n` first with `f` and
then with `g` leaves the constant term `f m * g n - f n * g m`, the determinant of the values of `f`
and `g` at `m` and `n`. -/
@[simp]
theorem algebraMapInv_contractLeft_contractLeft_ι_mul_ι (f g : Module.Dual R M) (m n : M) :
    algebraMapInv (contractLeft g (contractLeft f (ι R m * ι R n))) = f m * g n - f n * g m := by
  simp [contractLeft_ι_mul, contractLeft_algebraMap_mul, Algebra.smul_def, mul_comm]

/-- **The pairing of `f ∧ g` with a bivector is a double contraction.** The pairing
`exteriorPower.pairingDual` of `f ∧ g` with `x ∈ ⋀² M` is the constant term of `g ⌋ (f ⌋ x)`. -/
theorem _root_.exteriorPower.pairingDual_ιMulti_two_apply (f g : Module.Dual R M)
    (x : ⋀[R]^2 M) :
    exteriorPower.pairingDual R M 2 (exteriorPower.ιMulti R 2 ![f, g]) x =
      algebraMapInv (contractLeft g (contractLeft f (x : ExteriorAlgebra R M))) := by
  refine LinearMap.congr_fun (exteriorPower.linearMap_ext_ιMulti_two
    (g := algebraMapInv.toLinearMap ∘ₗ contractLeft g ∘ₗ contractLeft f ∘ₗ (⋀[R]^2 M).subtype)
    fun m n ↦ ?_) x
  simp [exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two, mul_comm]

/-- **The constant term is the coordinate at the empty index set** in the exterior-algebra basis
attached to any basis `b` of `M`: every other basis vector is a product of at least one generator,
so has constant term zero. -/
@[simp]
theorem _root_.Module.Basis.exteriorAlgebra_repr_empty {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (x : ExteriorAlgebra R M) :
    b.ExteriorAlgebra.repr x ∅ = algebraMapInv x := by
  refine LinearMap.congr_fun (b.ExteriorAlgebra.ext (f₁ := b.ExteriorAlgebra.coord ∅)
    (f₂ := algebraMapInv.toLinearMap) fun s ↦ ?_) x
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, AlgHom.toLinearMap_apply,
    Module.Basis.exteriorAlgebra_eq_prod_map_sort, map_list_prod, List.map_map, List.map_map]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [Finsupp.single_apply, ite_eq_right hs.ne_empty.symm, eq_comm]
    obtain ⟨i, hi⟩ := hs
    exact List.prod_eq_zero (List.mem_map.mpr ⟨i, (Finset.mem_sort _).mpr hi, by simp⟩)

/-- **An element of positive degree killed by every coordinate contraction is zero.** This holds
over any commutative ring, with no torsion hypothesis, and for a basis indexed by any type. -/
theorem _root_.Module.Basis.eq_zero_of_contractLeft_coord_eq_zero {I : Type*}
    (b : Module.Basis I R M) {n : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(n + 1) M)
    (h : ∀ i, contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) x = 0) : x = 0 := by
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  -- Such an element is a scalar, and its constant term is zero.
  rw [b.eq_algebraMap_of_contractLeft_coord_eq_zero x h, b.exteriorAlgebra_repr_empty,
    algebraMapInv_eq_zero_of_mem_exteriorPower n.succ_ne_zero hx, map_zero]

end ExteriorAlgebra
