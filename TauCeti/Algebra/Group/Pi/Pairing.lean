/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Data.Fintype.EquivFin

/-!
# Pairings of products

Let `ι` be a finite type and let `e i : M i →+ N i →+ P` be biadditive pairings into a common
additive commutative monoid `P`. Their sum

`AddMonoidHom.piPairing e x y = ∑ i, e i (x i) (y i)`

is a biadditive pairing of the products `∀ i, M i` and `∀ i, N i`. If every left adjoint
`e i : M i → (N i →+ P)` is bijective, so is the left adjoint of the sum
(`AddMonoidHom.piPairing_bijective`): an additive map out of a finite product is the sum of its
restrictions to the coordinates. This is how local duality at finitely many places assembles into
duality for the product of the local cohomology groups.

For an index type `I` that need not be finite, a biadditive pairing `t : N →+ M →+ T` and an
additive map `χ` out of `I → T` induce the biadditive pairing `(n, m) ↦ χ (k ↦ t (n k) m)` of
`I → N` with `M` (`AddMonoidHom.piCompPairing`).
-/

public section

namespace AddMonoidHom

section PiCompPairing

variable {N M P T I : Type*} [AddZeroClass N] [AddZeroClass M] [AddCommMonoid P] [AddCommMonoid T]

/-- The biadditive map `(n, m) ↦ χ (k ↦ t (n k) m)` on `N^I × M` induced by an additive map `χ` out
of `T^I` and a biadditive map `t : N × M → T`. -/
def piCompPairing (χ : (I → T) →+ P) (t : N →+ M →+ T) : (I → N) →+ M →+ P :=
  AddMonoidHom.flip
    { toFun := fun m ↦ χ.comp ((t.flip m).compLeft I)
      map_zero' := AddMonoidHom.ext fun n ↦ (congrArg χ (funext fun k ↦ (t (n k)).map_zero)).trans
        χ.map_zero
      map_add' := fun m m' ↦ AddMonoidHom.ext fun n ↦
        (congrArg χ (funext fun k ↦ (t (n k)).map_add m m')).trans (χ.map_add _ _) }

@[simp]
theorem piCompPairing_apply (χ : (I → T) →+ P) (t : N →+ M →+ T) (n : I → N) (m : M) :
    χ.piCompPairing t n m = χ fun k ↦ t (n k) m := (rfl)

end PiCompPairing

section PiPairing

variable {ι : Type*} [Fintype ι] {M N : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, AddCommMonoid (N i)] {P : Type*} [AddCommMonoid P] (e : ∀ i, M i →+ N i →+ P)

/-- The sum over a finite index type of pairings `M i × N i → P`, as a pairing of the products:
`piPairing e x y = ∑ i, e i (x i) (y i)`. -/
def piPairing : (∀ i, M i) →+ (∀ i, N i) →+ P :=
  ∑ i, ((e i).comp (Pi.evalAddMonoidHom M i)).compl₂ (Pi.evalAddMonoidHom N i)

@[simp]
theorem piPairing_apply (x : ∀ i, M i) (y : ∀ i, N i) :
    piPairing e x y = ∑ i, e i (x i) (y i) := by
  simp [piPairing]

theorem piPairing_apply_single [DecidableEq ι] (x : ∀ i, M i) (i : ι) (y : N i) :
    piPairing e x (Pi.single i y) = e i (x i) y := by
  rw [piPairing_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero], Pi.single_eq_same]

/-- Pairing an element supported at the index `i` is the pairing at `i`. -/
theorem piPairing_single_apply [DecidableEq ι] (i : ι) (x : M i) (y : ∀ i, N i) :
    piPairing e (Pi.single i x) y = e i x (y i) := by
  rw [piPairing_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, zero_apply], Pi.single_eq_same]

/-- Exchanging the arguments of the sum of pairings gives the sum of the exchanged pairings. -/
theorem piPairing_flip : (piPairing e).flip = piPairing fun i ↦ (e i).flip :=
  AddMonoidHom.ext fun y ↦ AddMonoidHom.ext fun x ↦ by simp

/-- The sum of pairings with bijective left adjoints has bijective left adjoint. -/
theorem piPairing_bijective (he : ∀ i, Function.Bijective (e i)) :
    Function.Bijective (piPairing e) := by
  classical
  refine ⟨fun x x' h ↦ funext fun i ↦ (he i).1 <| AddMonoidHom.ext fun y ↦ ?_, fun χ ↦ ?_⟩
  · simpa only [piPairing_apply_single] using DFunLike.congr_fun h (Pi.single i y)
  · choose x hx using fun i ↦ (he i).2 (χ.comp (AddMonoidHom.single N i))
    refine ⟨x, AddMonoidHom.functions_ext' P _ _ fun i ↦ AddMonoidHom.ext fun y ↦ ?_⟩
    rw [AddMonoidHom.comp_apply, AddMonoidHom.single_apply, piPairing_apply_single, hx]

end PiPairing

end AddMonoidHom
