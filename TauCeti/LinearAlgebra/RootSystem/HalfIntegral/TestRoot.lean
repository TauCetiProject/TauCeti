/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Basic
public import TauCeti.LinearAlgebra.RootSystem.HalfIntegral.TestNode
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
import TauCeti.LinearAlgebra.RootSystem.BaseChange.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# The test roots of a root datum

Let `P` be a finite root datum with weight lattice `X` and base `b`. It may have several irreducible
components. Let the simple roots of each component `C` be numbered by the nodes of a Dynkin type
`t C`, so that the Cartan matrices agree. A simple root is a *test root* for this numbering if it
corresponds to a test node of the type of its component (`TauCeti.DynkinType.IsTestNode`). For the
root datum of a product of simple groups, the fundamental weights of the test roots are the test
weights of the factors, for the chosen numberings.

The numbering is part of the data because, for a given type, the Cartan matrix determines it only up
to automorphisms of the Dynkin diagram, and these can move the test nodes. In type `Aₙ` for `n` odd,
one numbering gives the standard representation of `SLₙ₊₁` and the other one its dual. In type `D₄`
a numbering selects two of the three representations of dimension `8` of `Spin₈`. For a reduced root
datum, `RootPairing.Base.componentSupportEquiv` is a numbering, but an unspecified one.

This file proves that these weights detect zero. Let `ν` be an additive functional on `X`, with
values in a linearly ordered field such as `ℝ`, which takes values between `0` and `1` on the simple
roots, never takes the value `1` on a positive root, and is carried to `-ν` by an element of the
Weyl group. If `ν` is half-integral on the simple roots and on the fundamental weights of the test
roots, then `ν = 0`. The fundamental weights of the test roots have to lie in `X`. This is
automatic for the root datum of a simply connected group, such as the dual of an adjoint group.

The roots need not span `X ⊗ ℚ`: on the central directions `ν` vanishes because the Weyl group acts
trivially there.

## Main definitions

* `RootPairing.Base.IsTestRoot`: the simple roots at the test nodes of the components, for given
  numberings of the components.

## Main results

* `RootPairing.Base.eq_top_of_forall_isTestRoot_single_mem`: the rows of the Cartan matrix, the
  coordinate vectors of the test roots and the doubles of all vectors generate all integer vectors.
* `RootPairing.Base.eq_zero_of_forall_isTestRoot_halfIntegral`: the detection statement.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §6.12.
-/

public section

open TauCeti
open scoped TensorProduct

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (b : P.Base) {t : P.Component → DynkinType}
  (e : ∀ C, {i : b.support // P.componentOf i = C} ≃ Fin (t C).rank)

/-- Let `e` number the simple roots of each irreducible component `C` by the nodes of a Dynkin type
`t C`. A simple root is a **test root** for `e` if it corresponds to a test node of the type of its
component. The test roots depend on `e`, even among the numberings that match the Cartan matrices:
for given types those differ by automorphisms of the Dynkin diagrams. -/
def IsTestRoot (i : b.support) : Prop :=
  (t (P.componentOf i)).IsTestNode (e (P.componentOf i) ⟨i, rfl⟩)

variable {b e} in
theorem isTestRoot_iff {i : b.support} {C : P.Component} (hi : P.componentOf i = C) :
    b.IsTestRoot e i ↔ (t C).IsTestNode (e C ⟨i, hi⟩) := by
  subst hi
  rfl

instance (i : b.support) : Decidable (b.IsTestRoot e i) :=
  decidable_of_iff _ (isTestRoot_iff rfl).symm

/-- The simple root at the node `k` of a component is a test root exactly when `k` is a test
node. -/
@[simp]
theorem isTestRoot_symm_apply_iff {C : P.Component} {k : Fin (t C).rank} :
    b.IsTestRoot e ((e C).symm k) ↔ (t C).IsTestNode k := by
  rw [isTestRoot_iff ((e C).symm k).property, Subtype.coe_eta, Equiv.apply_symm_apply]

variable {e} (he : ∀ C i j, (t C).cartanMatrix (e C i) (e C j) = b.cartanMatrix i j)

include he

/-- **The test roots generate the weight lattice modulo the root lattice and `2`.** In the
coordinates given by the simple coroots, the simple roots are the rows of the Cartan matrix. A
subgroup of the integer vectors indexed by the simple roots that contains these rows, the coordinate
vectors of the test roots and the double of every vector is everything. -/
theorem eq_top_of_forall_isTestRoot_single_mem [DecidableEq ι] {S : AddSubgroup (b.support → ℤ)}
    (hrow : ∀ i, b.cartanMatrix i ∈ S) (h2 : ∀ m, 2 • m ∈ S)
    (htest : ∀ i, b.IsTestRoot e i → Pi.single i 1 ∈ S) : S = ⊤ := by
  suffices h : ∀ i, Pi.single i 1 ∈ S by
    refine (AddSubgroup.eq_top_iff' S).mpr fun m ↦ ?_
    rw [pi_eq_sum_univ' m]
    exact sum_mem fun i _ ↦ zsmul_mem (h i) _
  intro i
  -- Vectors on the nodes of the component `C` of `i` are extended by zero.
  set C := P.componentOf i
  let g (k : Fin (t C).rank) : b.support := (e C).symm k
  have hgC (k) : P.componentOf (g k) = C := ((e C).symm k).property
  have hg : Function.Injective g := Subtype.val_injective.comp (e C).symm.injective
  have hsingle (k) : Function.ExtendByZero.hom ℤ g (Pi.single k 1) = Pi.single (g k) 1 := by
    ext j
    rw [Function.ExtendByZero.hom_apply, hg.extend_single]
  have key : S.comap (Function.ExtendByZero.hom ℤ g) = ⊤ := by
    refine DynkinType.eq_top_of_forall_isTestNode_single_mem (t := t C)
      (fun k ↦ ?_) (fun m ↦ ?_) fun k hk ↦ ?_
    · rw [AddSubgroup.mem_comap]
      convert hrow (g k) using 1
      ext j
      rw [Function.ExtendByZero.hom_apply]
      by_cases hj : P.componentOf j = C
      · obtain ⟨l, hl⟩ := (e C).symm.surjective ⟨j, hj⟩
        obtain rfl : g l = j := congrArg Subtype.val hl
        rw [hg.extend_apply, ← he C, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · -- The simple roots of other components are orthogonal to those of `C`.
        rw [Function.extend_apply' _ _ _ (by rintro ⟨l, rfl⟩; exact hj (hgC l)), Pi.zero_apply,
          eq_comm, b.cartanMatrix_apply_eq_zero_iff_pairing]
        exact (isOrthogonal_of_componentOf_ne fun h ↦ hj (h.symm.trans (hgC k))).1
    · rw [AddSubgroup.mem_comap, map_nsmul]
      exact h2 _
    · rw [AddSubgroup.mem_comap, hsingle]
      exact htest _ ((b.isTestRoot_symm_apply_iff e).mpr hk)
  have h := (AddSubgroup.eq_top_iff' _).mp key (Pi.single (e C ⟨i, rfl⟩) 1)
  rw [AddSubgroup.mem_comap, hsingle] at h
  simpa [g] using h

/-- **The roots and the test weights detect zero among the generic half-integral points of a root
datum.** Let the simple roots of each component be numbered by the nodes of a Dynkin type, matching
the Cartan matrices (`he`), and let `ωᵢ` be a fundamental weight for each test root `i` of `b`.
Suppose that

* `ν` takes values between `0` and `1` on the simple roots (`hnonneg`, `hle`),
* `ν` never takes the value `1` on a positive root (`hne`),
* some element of the Weyl group carries `ν` to `-ν` (`hw`), and
* `ν` is half-integral on the simple roots and on the `ωᵢ` (`hhalf`, `htest`).

Then `ν = 0`. The root datum may have several irreducible components, and its roots need not
span. -/
theorem eq_zero_of_forall_isTestRoot_halfIntegral [Finite ι] [DecidableEq ι] [Module.Finite ℤ Y]
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {ω : {i // b.IsTestRoot e i} → X}
    (hω : ∀ i (j : b.support), P.coroot' j (ω i) = if j = i then 1 else 0)
    {ν : X →+ 𝕜} (hnonneg : ∀ i ∈ b.support, 0 ≤ ν (P.root i))
    (hle : ∀ i ∈ b.support, ν (P.root i) ≤ 1) (hne : ∀ j, b.IsPos j → ν (P.root j) ≠ 1)
    {w : P.weylGroup} (hw : ∀ x, ν (w • x) = -ν x)
    (hhalf : ∀ i ∈ b.support, ∃ n : ℤ, 2 * ν (P.root i) = n)
    (htest : ∀ i, ∃ n : ℤ, 2 * ν (ω i) = n) : ν = 0 := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  have : Module.Free ℤ Y := inferInstance
  -- Extend `ν` to a rational functional `ν'` on `ℚ ⊗ X`, and use the theorem over the field `ℚ`.
  let ν' : ℚ ⊗[ℤ] X →ₗ[ℚ] 𝕜 := ν.toIntLinearMap.liftBaseChange ℚ
  have hν (x : X) : ν' (1 ⊗ₜ x) = ν x := by simp [ν']
  have hw' (y : ℚ ⊗[ℤ] X) : ν' (weylGroupTensorEquiv P ℚ w • y) = -ν' y := by
    induction y using TensorProduct.inductionOn with
    | tmul a y => simp [ν', hw]
    | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, neg_add]
  have hsupp {i : ι} (hi : i ∈ (b.baseChange ℚ).support) : i ∈ b.support := by simpa using hi
  ext x
  rw [← hν, zero_apply, ← LinearMap.toAddMonoidHom_coe]
  refine (b.baseChange ℚ).map_eq_zero_of_forall_mem_halfIntegral (ν := ν'.toAddMonoidHom)
    (b.supportBaseChangeEquiv ℚ).symm (J := {i | b.IsTestRoot e i})
    (fun S hrow h2 htest ↦ b.eq_top_of_forall_isTestRoot_single_mem he (fun i ↦ ?_) h2 htest)
    (ω := fun i ↦ 1 ⊗ₜ ω i) (fun i j ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    (w := weylGroupTensorEquiv P ℚ w) (fun y _ ↦ ?_) (fun i hi ↦ ?_) (fun i ↦ ?_) ?_
  · simpa using hrow i
  · rw [coe_supportBaseChangeEquiv_symm, baseChange_coroot'_tmul, hω]
    simp
  · simpa [hν] using hnonneg i (hsupp hi)
  · simpa [hν] using hle i (hsupp hi)
  · simpa [hν] using hne j (by simpa using hj)
  · simpa using hw' y
  · simpa [hν] using hhalf i (hsupp hi)
  · simpa [hν] using htest i
  · exact (P.baseChange ℚ).flip.mem_coweightLattice.mpr fun i ↦ ⟨P.coroot' i x, by
      rw [flip_root', baseChange_coroot'_tmul, one_mul, eq_intCast]⟩

end RootPairing.Base
