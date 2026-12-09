/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Subalgebras of product algebras

This file collects structural results about subalgebras of product algebras `∀ i, B i` and `ι → K`.

## Units in subalgebras of finite products

Using `Subalgebra.isUnit_iff_isUnit_val_of_isIntegral` (from
`TauCeti/RingTheory/IntegralClosure/IsIntegral/Basic.lean`), for a family `B : ι → Type*` of
commutative `O`-algebras with `∀ i, B i` integral over `O` and `A : Subalgebra O (∀ i, B i)`,
`y ∈ A` is a unit in `A` if and only if every coordinate `y i` is a unit in `B i`
(`Subalgebra.isUnit_iff_forall_isUnit_apply_of_isIntegral`). When `ι` is finite and each `B i` is
a finite `O`-module, the product `∀ i, B i` is finite and hence integral over `O`, yielding the
finite-product criterion `Subalgebra.isUnit_iff_forall_isUnit_apply` and the homogeneous
finite-product criterion `Subalgebra.isUnit_iff_isUnit_prod`.

## Point-separating subalgebras of a finite product of a field

For a field `K` and a finite type `ι`, a subalgebra of `ι → K` that separates the points of `ι`
(Mathlib's `Set.SeparatesPoints`) is everything (`Subalgebra.eq_top_of_separatesPoints`). This
is the finite, purely algebraic form of the Stone–Weierstrass theorem. The proof is Lagrange
interpolation: for each `j ≠ i` some affine function of an element of the subalgebra is `1` at
`i` and `0` at `j`, and the product of these is the indicator `Pi.single i 1` of `i`
(`Subalgebra.single_one_mem_of_separatesPoints`).

## Product subalgebras

A subalgebra of a finite product `∀ i, B i` is the product (`Subalgebra.pi`) of its coordinate
projections exactly when it contains the coordinate idempotents `Pi.single i 1`
(`Subalgebra.eq_pi_map_evalAlgHom_iff`). For instance the subring `{(a, b) ∈ ℤ² | a ≡ b mod 2}` of
`ℚ²` is not a product of subrings of the factors, since it does not contain `(1, 0)`.

## Main results

* `Subalgebra.isUnit_iff_forall_isUnit_apply_of_isIntegral`: an element of a subalgebra of an
  integral product algebra `∀ i, B i` is a unit if and only if all of its coordinates are units.
* `Subalgebra.isUnit_iff_forall_isUnit_apply`: an element of a subalgebra of a finite product
  `∀ i, B i` of finite `O`-algebras is a unit if and only if all of its coordinates are units.
* `Subalgebra.isUnit_iff_isUnit_prod`: product criterion for units in a subalgebra of `ι → B` for
  a finite `O`-algebra `B` (in particular `ι → O`).
* `Subalgebra.supportedIdeal`: the ideal of elements of a subalgebra of `ι → R` vanishing off a
  set `s`, with `Subalgebra.mem_supportedIdeal`, `Subalgebra.supportedIdeal_mono`,
  `Subalgebra.supportedIdeal_empty`, and `Subalgebra.supportedIdeal_univ`.
* `Subalgebra.mul_eq_smul_of_support_subset_singleton`: multiplication by an element vanishing off
  `i` is the scalar action of evaluation at `i`.
* `Subalgebra.exists_mem_supportedIdeal_singleton_apply_ne_zero`: over a domain, a subalgebra of
  `ι → O` separating a point `x` of a finite `ι` from the others has an element vanishing off `x`
  and not at `x`.
* `Subalgebra.single_one_mem_of_separatesPoints`: a point-separating subalgebra of `ι → K`
  contains every indicator `Pi.single i 1`.
* `Subalgebra.eq_top_of_separatesPoints`: finite Stone–Weierstrass theorem.
* `Subalgebra.eq_pi_map_evalAlgHom_iff`: a subalgebra of a finite product is the product of its
  coordinate projections exactly when it contains every `Pi.single i 1`.
-/

public section

namespace Subalgebra

section IsUnit

variable {O : Type*} [CommRing O]

/-- **Units in a subalgebra of an integral product algebra**: if `∀ i, B i` is integral over `O`
and `A : Subalgebra O (∀ i, B i)`, an element `y ∈ A` is a unit in `A` if and only if every
coordinate `y i` is a unit in `B i`. -/
theorem isUnit_iff_forall_isUnit_apply_of_isIntegral {ι : Type*} {B : ι → Type*}
    [∀ i, CommRing (B i)] [∀ i, Algebra O (B i)] [Algebra.IsIntegral O (∀ i, B i)]
    {A : Subalgebra O (∀ i, B i)} {y : A} :
    IsUnit y ↔ ∀ i : ι, IsUnit ((y : ∀ i, B i) i) :=
  isUnit_iff_isUnit_val_of_isIntegral.trans Pi.isUnit_iff

/-- **Units in a subalgebra of a finite product**: for a finite index type `ι`, finite
`O`-algebras `B i`, and a subalgebra `A : Subalgebra O (∀ i, B i)`, an element `y ∈ A` is a unit in
`A` if and only if every coordinate `y i` is a unit in `B i`. -/
theorem isUnit_iff_forall_isUnit_apply [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)]
    [∀ i, Algebra O (B i)] [∀ i, Module.Finite O (B i)] {A : Subalgebra O (∀ i, B i)} {y : A} :
    IsUnit y ↔ ∀ i : ι, IsUnit ((y : ∀ i, B i) i) := by
  have : Algebra.IsIntegral O (∀ i, B i) := Algebra.IsIntegral.of_finite O (∀ i, B i)
  exact isUnit_iff_forall_isUnit_apply_of_isIntegral

/-- **Product criterion for units in a subalgebra of a finite product**: for a finite index type
`ι`, a finite `O`-algebra `B`, and `A : Subalgebra O (ι → B)`, `y ∈ A` is a unit in `A` if and only
if the product `∏ i, y i` is a unit in `B`. -/
theorem isUnit_iff_isUnit_prod [Fintype ι] {B : Type*} [CommRing B] [Algebra O B]
    [Module.Finite O B] {A : Subalgebra O (ι → B)} {y : A} :
    IsUnit y ↔ IsUnit (∏ i : ι, (y : ι → B) i) := by
  rw [isUnit_iff_forall_isUnit_apply, IsUnit.prod_univ_iff]

end IsUnit

section SupportedIdeal

variable {R ι : Type*} [CommSemiring R]

/-- The ideal of elements of a subalgebra `A` of `ι → R` that vanish off the set `s`. -/
def supportedIdeal (A : Subalgebra R (ι → R)) (s : Set ι) : Ideal A where
  carrier := {f | ∀ i ∉ s, (f : ι → R) i = 0}
  add_mem' {f g} hf hg i hi := by
    rw [Subalgebra.coe_add, Pi.add_apply, hf i hi, hg i hi, add_zero]
  zero_mem' i _ := by
    rw [Subalgebra.coe_zero, Pi.zero_apply]
  smul_mem' c f hf i hi := by
    rw [smul_eq_mul, Subalgebra.coe_mul, Pi.mul_apply, hf i hi, mul_zero]

variable {A : Subalgebra R (ι → R)}

@[simp]
theorem mem_supportedIdeal {s : Set ι} {f : A} :
    f ∈ A.supportedIdeal s ↔ ∀ i ∉ s, (f : ι → R) i = 0 :=
  Iff.rfl

theorem coe_supportedIdeal (s : Set ι) :
    (A.supportedIdeal s : Set A) = {f : A | ∀ i ∉ s, (f : ι → R) i = 0} :=
  Set.ext fun _ ↦ mem_supportedIdeal

theorem supportedIdeal_mono {s t : Set ι} (h : s ⊆ t) : A.supportedIdeal s ≤ A.supportedIdeal t :=
  fun _ hf ↦ mem_supportedIdeal.mpr fun i hi ↦ mem_supportedIdeal.mp hf i fun hs ↦ hi (h hs)

/-- Inserting a point leaves the supported ideal unchanged if every element supported on the
enlarged set already vanishes at that point. -/
theorem supportedIdeal_insert_eq_of_forall_eval_eq_zero {s : Set ι} {i : ι}
    (h : ∀ f ∈ A.supportedIdeal (insert i s), (f : ι → R) i = 0) :
    A.supportedIdeal (insert i s) = A.supportedIdeal s := by
  refine le_antisymm (fun f hf ↦ mem_supportedIdeal.mpr fun j hj ↦ ?_)
    (supportedIdeal_mono (Set.subset_insert i s))
  rcases eq_or_ne j i with rfl | hji
  · exact h f hf
  · exact mem_supportedIdeal.mp hf j (by simp [hji, hj])

@[simp]
theorem supportedIdeal_empty : A.supportedIdeal ∅ = ⊥ := by
  ext f
  rw [mem_supportedIdeal, Submodule.mem_bot]
  refine ⟨fun hf ↦ Subtype.ext (funext fun i ↦ ?_), ?_⟩
  · rw [Subalgebra.coe_zero, Pi.zero_apply]
    exact hf i (Set.notMem_empty i)
  · rintro rfl i _
    rw [Subalgebra.coe_zero, Pi.zero_apply]

@[simp]
theorem supportedIdeal_univ : A.supportedIdeal Set.univ = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_supportedIdeal.mpr fun i hi ↦ absurd (Set.mem_univ i) hi

/-- Multiplication by an element of a subalgebra of `ι → R` vanishing off `i` is scalar
multiplication by evaluation at `i`. -/
theorem mul_eq_smul_of_support_subset_singleton {R ι : Type*} [CommSemiring R]
    (S : Subalgebra R (ι → R)) {i : ι} {b : S} (hb : ∀ j ≠ i, (b : ι → R) j = 0) (g : S) :
    b * g = (g : ι → R) i • b := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst hj
    simp [mul_comm]
  · simp [hb j hj]

variable {O X : Type*}

variable [CommSemiring O] {A : Subalgebra O (X → O)} in
/-- The functions vanishing at `x` form the kernel of evaluation at `x`. -/
theorem supportedIdeal_compl_singleton_eq_ker (x : X) :
    A.supportedIdeal {x}ᶜ = RingHom.ker ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val) := by
  ext f
  simp [RingHom.mem_ker]

variable [CommRing O] {A : Subalgebra O (X → O)} in
/-- If `A` separates `x` from every other point of `X`, the elements of `A` vanishing off `x` are
exactly the annihilator of the kernel of evaluation at `x`. -/
theorem supportedIdeal_singleton_eq_annihilator [IsDomain O] {x : X}
    (h : ∀ y ≠ x, ∃ f ∈ A, f x ≠ f y) :
    A.supportedIdeal {x} =
      (RingHom.ker ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val)).annihilator := by
  ext a
  rw [mem_supportedIdeal, Submodule.mem_annihilator]
  constructor
  · intro ha b hb
    have hbx : (b : X → O) x = 0 := by simpa using hb
    rw [smul_eq_mul, A.mul_eq_smul_of_support_subset_singleton
      (fun y hy ↦ ha y (Set.mem_singleton_iff.not.mpr hy)) b, hbx, zero_smul]
  · intro ha y hy
    obtain ⟨f, hf, hxy⟩ := h y (Set.mem_singleton_iff.not.mp hy)
    let c : A := ⟨f, hf⟩ - algebraMap O A (f x)
    have hc : c ∈ RingHom.ker ((Pi.evalAlgHom O (fun _ : X ↦ O) x).comp A.val) := by
      simp [c]
    have hy' := congrArg ((Pi.evalAlgHom O (fun _ : X ↦ O) y).comp A.val) (ha c hc)
    simp only [c, smul_eq_mul, map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply, Subalgebra.coe_val, map_zero]
      at hy'
    exact (mul_eq_zero.mp hy').resolve_right (sub_ne_zero.mpr (Ne.symm hxy))

variable [CommRing O] {A : Subalgebra O (X → O)} in
/-- If `A` separates the point `x` of the finite type `X` from every other point, then some
element of `A` vanishes off `x` but not at `x`. Over a field it can be scaled to the indicator of
`x` (`Subalgebra.single_one_mem_of_separatesPoints`). -/
theorem exists_mem_supportedIdeal_singleton_apply_ne_zero [Finite X] [IsDomain O] {x : X}
    (h : ∀ y ≠ x, ∃ f ∈ A, f x ≠ f y) :
    ∃ e ∈ A.supportedIdeal {x}, (e : X → O) x ≠ 0 := by
  classical
  have := Fintype.ofFinite X
  choose f hfA hf using h
  -- the product over `y ≠ x` of `f_y - f_y(y)`, which vanishes at every `y ≠ x`
  let g (y : X) : A :=
    if hy : y = x then 1 else ⟨f y hy, hfA y hy⟩ - algebraMap O A (f y hy y)
  have hg (y z : X) (hy : y ≠ x) : (g y : X → O) z = f y hy z - f y hy y := by
    simp [g, hy]
  have hprod (z : X) : ((∏ y, g y : A) : X → O) z = ∏ y, (g y : X → O) z := by
    rw [← Finset.prod_apply, ← SubmonoidClass.coe_finsetProd]
  refine ⟨∏ y, g y, mem_supportedIdeal.mpr fun z hz ↦ ?_, ?_⟩
  · rw [hprod]
    exact Finset.prod_eq_zero (Finset.mem_univ z) (by rw [hg z z hz, sub_self])
  · rw [hprod]
    refine Finset.prod_ne_zero_iff.mpr fun y _ ↦ ?_
    by_cases hy : y = x
    · simp [g, hy]
    · rw [hg y x hy]
      exact sub_ne_zero.mpr (hf y hy)

end SupportedIdeal

section SeparatesPoints

variable {K ι : Type*} [Field K] [Finite ι] {S : Subalgebra K (ι → K)}

/-- A subalgebra of `ι → K` that separates the points of the finite type `ι` contains the
indicator function of each point. -/
theorem single_one_mem_of_separatesPoints [DecidableEq ι]
    (h : (S : Set (ι → K)).SeparatesPoints) (i : ι) : Pi.single i (1 : K) ∈ S := by
  have := Fintype.ofFinite ι
  -- for each `j ≠ i`, a function in `S` that is `1` at `i` and `0` at `j`
  have hfactor : ∀ j, ∃ g ∈ S, g i = 1 ∧ (i ≠ j → g j = 0) := by
    intro j
    by_cases hij : i = j
    · exact ⟨1, S.one_mem, rfl, fun h => absurd hij h⟩
    obtain ⟨f, hf, hfij⟩ := h hij
    refine ⟨(f i - f j)⁻¹ • (f - algebraMap K _ (f j)),
      S.smul_mem (S.sub_mem hf (S.algebraMap_mem _)) _, ?_, fun _ => ?_⟩ <;>
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, smul_eq_mul, sub_self, mul_zero, inv_mul_cancel₀ (sub_ne_zero.mpr hfij)]
  choose g hgS hgi hgj using hfactor
  -- Lagrange interpolation: the indicator of `i` is the product of these functions
  have hprod : Pi.single i 1 = ∏ j, g j := by
    funext k
    rw [Finset.prod_apply]
    by_cases hk : k = i
    · subst hk
      rw [Pi.single_eq_same, eq_comm]
      exact Finset.prod_eq_one fun j _ => hgi j
    · rw [Pi.single_eq_of_ne hk, eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (hgj k (Ne.symm hk))
  exact hprod ▸ S.prod_mem fun j _ => hgS j

/-- **Finite Stone–Weierstrass theorem.** A subalgebra of `ι → K` that separates the points of
the finite type `ι` is `⊤`. -/
theorem eq_top_of_separatesPoints (h : (S : Set (ι → K)).SeparatesPoints) : S = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  refine eq_top_iff.mpr fun f _ => ?_
  rw [← Finset.univ_sum_single f]
  refine S.sum_mem fun i _ => ?_
  rw [← mul_one (f i), ← smul_eq_mul, Pi.single_smul']
  exact S.smul_mem (single_one_mem_of_separatesPoints h i) _

end SeparatesPoints

section Product

variable {R ι : Type*} [CommSemiring R] [Finite ι] {B : ι → Type*} [∀ i, Semiring (B i)]
  [∀ i, Algebra R (B i)]

/-- **Product subalgebras of a finite product.** A subalgebra `S` of a finite product
`∀ i, B i` is the product of its coordinate projections exactly when it contains the coordinate
idempotents `Pi.single i 1`. -/
theorem eq_pi_map_evalAlgHom_iff [DecidableEq ι] {S : Subalgebra R (∀ i, B i)} :
    S = pi Set.univ (fun i ↦ S.map (Pi.evalAlgHom R B i)) ↔ ∀ i, Pi.single i 1 ∈ S := by
  have := Fintype.ofFinite ι
  refine ⟨fun h i ↦ h ▸ fun j _ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · exact ⟨1, S.one_mem, by simp⟩
    · exact ⟨0, S.zero_mem, by simp [hji]⟩
  refine le_antisymm (fun x hx i _ ↦ ⟨x, hx, rfl⟩) fun x hx ↦ ?_
  choose y hy hyx using fun i ↦ hx i (Set.mem_univ i)
  -- `x` agrees with `y i` at `i`, so it is the sum of the products `Pi.single i 1 * y i`
  have hsum : x = ∑ i, Pi.single i 1 * y i := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)]
    simp [← hyx j]
  exact hsum ▸ S.sum_mem fun i _ ↦ S.mul_mem (h i) (hy i)

end Product

end Subalgebra
