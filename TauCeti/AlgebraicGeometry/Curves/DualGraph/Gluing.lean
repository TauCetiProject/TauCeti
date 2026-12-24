/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Cycle
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Coboundary
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Data.ZMod.Torsor
import TauCeti.Algebra.BigOperators.Pi

/-!
# Gluing constants on an oriented cycle

Trivializations on the components of a nodal curve give one ratio per node. A change
of trivializations multiplies these ratios by the multiplicative coboundary. On a
cycle the product identifies the quotient of gluing data with the coefficient group.
Edge labels distinguish parallel edges. The branch index in `Fin 2` distinguishes the two
branches of each edge, including a loop.

Constant sections on the components satisfy `x i = u i * x (i + 1)`. Over a field they
have a nonzero solution exactly when the product of the ratios is one. Otherwise,
the branch difference map is bijective.

## Main results

* `cycleGluingEquiv` identifies the gluing classes with the coefficient group.
* `exists_ne_zero_cycle_section_iff` characterizes the existence of a nonzero section.
* `cycleSectionMap_bijective_iff` characterizes unique solvability for all differences.

## References

* R. Friedman, *On the geometry of anticanonical pairs*, Lemmas 1.6 and 1.7(i).
* M. Gross, P. Hacking and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Lemma 2.1 (1).
-/

public noncomputable section

namespace TauCeti.DualGraph

variable {M : Type*} [CommGroup M]
variable {n : ℕ} [NeZero n]

theorem reverseMulCoboundary_cycle_apply (c : ZMod n → M) (i : ZMod n) :
    (cycle n).reverseMulCoboundary c i = c (i + 1) / c i := by
  rw [reverseMulCoboundary_apply]
  -- The endpoints of edge i in the cycle are i and i + 1.
  rfl

/-- A tuple of node ratios comes from a change of frames exactly when its product is one. -/
@[simp↓] theorem mem_range_reverseMulCoboundary_cycle_iff (u : ZMod n → M) :
    u ∈ ((cycle n).reverseMulCoboundary (M := M)).range ↔ ∏ i, u i = 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    have hc : (cycle n).reverseMulCoboundary c = fun i : ZMod n ↦ c (i + 1) / c i :=
      funext (reverseMulCoboundary_cycle_apply c)
    rw [hc, Finset.prod_div_distrib, div_eq_one]
    exact Fintype.prod_equiv (Equiv.addRight 1) _ c fun _ ↦ rfl
  · intro hu
    have hs : ∑ i, Additive.ofMul (u i) = 0 := by rw [← ofMul_prod, hu, ofMul_one]
    obtain ⟨z, hz⟩ := exists_forall_vadd_one_eq_add hs
    refine ⟨fun i ↦ (z i).toMul, ?_⟩
    funext i
    rw [reverseMulCoboundary_cycle_apply, div_eq_iff_eq_mul, mul_comm, add_comm]
    simpa only [vadd_eq_add, toMul_add, toMul_ofMul] using
      congrArg Additive.toMul (hz i)

/-- The product of the gluing ratios is a complete invariant under frame changes. -/
theorem prod_eq_prod_iff_exists_reverseMulCoboundary_cycle (u v : ZMod n → M) :
    ∏ i, u i = ∏ i, v i ↔ ∃ c : ZMod n → M, ∀ i, u i = c (i + 1) / c i * v i := by
  rw [← div_eq_one, ← Finset.prod_div_distrib, ← mem_range_reverseMulCoboundary_cycle_iff]
  apply exists_congr
  intro c
  rw [funext_iff]
  exact forall_congr' fun i ↦ by
    rw [reverseMulCoboundary_cycle_apply, eq_comm, div_eq_iff_eq_mul]

private theorem range_reverseMulCoboundary_cycle :
    ((cycle n).reverseMulCoboundary (M := M)).range = Fintype.prodMonoidHom.ker := by
  ext u
  rw [MonoidHom.mem_ker, Fintype.prodMonoidHom_apply, mem_range_reverseMulCoboundary_cycle_iff]

/-- The subgroup of gluing tuples obtained by changing the component frames. -/
abbrev cycleFrameChanges (n : ℕ) [NeZero n] (M : Type*) [CommGroup M] :
    Subgroup (ZMod n → M) :=
  ((cycle n).reverseMulCoboundary (M := M)).range

/-- On an oriented cycle, the quotient of node ratios by changes of component frames
is canonically the coefficient group, via the product around the cycle. -/
def cycleGluingEquiv (n : ℕ) [NeZero n] (M : Type*) [CommGroup M] :
    ((ZMod n → M) ⧸ cycleFrameChanges n M) ≃* M :=
  QuotientGroup.liftEquiv _ Fintype.prodMonoidHom_surjective range_reverseMulCoboundary_cycle

@[simp]
theorem cycleGluingEquiv_mk (u : ZMod n → M) :
    cycleGluingEquiv n M ↑u = ∏ i, u i :=
  (QuotientGroup.liftEquiv_mk _ Fintype.prodMonoidHom_surjective
    range_reverseMulCoboundary_cycle u).trans (Fintype.prodMonoidHom_apply u)

/-- Relabelling the nodes and changing the coefficient group, for example by extending
the ground field, commutes with the gluing invariant. -/
theorem _root_.MonoidHom.cycleGluingEquiv_map {N : Type*} [CommGroup N] (f : M →* N)
    (u : ZMod n → M) (e : Equiv.Perm (ZMod n)) :
    cycleGluingEquiv n N (QuotientGroup.mk fun i ↦ f (u (e i))) =
      f (cycleGluingEquiv n M (QuotientGroup.mk u)) := by
  rw [cycleGluingEquiv_mk, cycleGluingEquiv_mk, map_prod]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- Exchanging the incoming and outgoing branches inverts the product, even for
a loop or two parallel edges. -/
theorem cycleGluingEquiv_inv (u : ZMod n → M) (e : Equiv.Perm (ZMod n)) :
    cycleGluingEquiv n M (QuotientGroup.mk fun i ↦ (u (e i))⁻¹) =
      (cycleGluingEquiv n M (QuotientGroup.mk u))⁻¹ :=
  MonoidHom.cycleGluingEquiv_map (invMonoidHom : M →* M) u e

variable {k : Type*}

/-- A nonzero compatible family of constants on the normalized components exists
exactly for the trivial gluing class. -/
theorem exists_ne_zero_cycle_section_iff [CommMonoidWithZero k] [IsCancelMulZero k]
    [Nontrivial k] (u : ZMod n → kˣ) :
    (∃ x : ZMod n → k, x ≠ 0 ∧ ∀ i, x i = u i * x (i + 1)) ↔ ∏ i, u i = 1 := by
  constructor
  · rintro ⟨x, hx, h⟩
    have hn (i : ZMod n) : x i ≠ 0 := by
      intro hi
      apply hx
      funext j
      have hz : ∀ l, (x ((1 : ZMod n) +ᵥ l) = 0) = (x l = 0) := by
        intro l
        rw [vadd_eq_add, add_comm, h l]
        simp
      exact (eq_of_forall_vadd_one_eq (f := fun l ↦ x l = 0) hz i j).symm ▸ hi
    have hp := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ ↦ h i)
    have hr : ∏ i, x (i + 1) = ∏ i, x i :=
      Fintype.prod_equiv (Equiv.addRight 1) _ x fun _ ↦ rfl
    rw [Finset.prod_mul_distrib, hr] at hp
    apply Units.ext
    rw [Units.coe_prod, Units.val_one]
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i)
      (hp.symm.trans (one_mul _).symm)
  · rw [← mem_range_reverseMulCoboundary_cycle_iff]
    rintro ⟨c, rfl⟩
    refine ⟨fun i ↦ ((c i)⁻¹ : kˣ), fun h ↦ (c 0)⁻¹.ne_zero (congrFun h 0), fun i ↦ ?_⟩
    rw [reverseMulCoboundary_cycle_apply]
    rw [← Units.val_mul]
    exact congrArg Units.val (show (c i)⁻¹ = c (i + 1) / c i * (c (i + 1))⁻¹ by
      rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel, one_mul])

section

variable [CommRing k]

/-- The branch difference map for componentwise constant sections of a line with
gluing ratios `u`. At node `i` the two branch values are `x i` and `u i * x (i+1)`. -/
def cycleSectionMap (u : ZMod n → kˣ) : (ZMod n → k) →ₗ[k] ZMod n → k :=
  (cycle n).twistedCoboundary (A := fun _ ↦ k) (T := fun _ ↦ k)
    (fun e i ↦ if i = 0 then LinearMap.id else (u e : k) • LinearMap.id)

@[simp]
theorem cycleSectionMap_apply (u : ZMod n → kˣ) (x : ZMod n → k) (i : ZMod n) :
    cycleSectionMap u x i = x i - u i * x (i + 1) := by
  rw [cycleSectionMap, twistedCoboundary_apply]
  -- The cycle endpoints reduce to i and i + 1, with the second branch scaled by u i.
  rfl

theorem mem_ker_cycleSectionMap_iff (u : ZMod n → kˣ) (x : ZMod n → k) :
    x ∈ LinearMap.ker (cycleSectionMap u) ↔ ∀ i, x i = u i * x (i + 1) := by
  rw [cycleSectionMap, mem_ker_twistedCoboundary_iff]
  -- The two branch evaluations reduce to the identity and multiplication by u i.
  rfl

end

/-- A nontrivial product makes the branch difference map bijective, so arbitrary
prescribed differences have a unique solution. -/
theorem cycleSectionMap_bijective_iff [Field k] (u : ZMod n → kˣ) :
    Function.Bijective (cycleSectionMap u) ↔ ∏ i, u i ≠ 1 := by
  rw [Function.Bijective, ← LinearMap.injective_iff_surjective, and_self,
    ← LinearMap.ker_eq_bot]
  rw [Submodule.eq_bot_iff, Ne, ← exists_ne_zero_cycle_section_iff, not_exists]
  simp only [mem_ker_cycleSectionMap_iff, not_and, ne_eq]
  exact forall_congr' fun _ ↦ not_imp_not.symm

end TauCeti.DualGraph
