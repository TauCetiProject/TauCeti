/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.GroupTheory.BranchTuple.ComponentRing.Stability
public import TauCeti.GroupTheory.BranchTuple.Hurwitz.Stabilization
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Orbits

/-!
# The component ring as zeroth braid-group homology

For the marked fibre of all tuples in a conjugacy class `c`, the orbits of the Hurwitz action
index both the point classes in zeroth homology and the homogeneous basis of the component
ring. The equivalence `TauCeti.ComponentRing.H0Equiv` identifies these two descriptions,
including the empty tuple. The direct sum comparison `directSumH0Equiv` preserves length,
boundary product and simultaneous conjugation. Its multiplicativity is expressed on
homogeneous inputs by `coe_H0Equiv_H0Mul`, with gluing defined from the maps on group
homology induced by prepending tuples.
Consequently the sum of the constant-block maps acts by the stabilization sum, so stability
of the component ring gives stability of the induced map on zeroth homology.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and
  the Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), §§2.6, 3.3,
  Lemma 3.5 and Theorem 6.1.
-/

public section

noncomputable section

namespace TauCeti

open BraidOrbitMonoid BraidGroup MonoidAlgebra
open _root_.groupHomology

namespace HurwitzFiber

variable {G : Type*} [Group G] {c : ConjClasses G} {n : ℕ}

/-- The braid orbits of the marked fibre are exactly the elements of the braid-orbit monoid
of the prescribed length. -/
def orbitEquiv (c : ConjClasses G) (n : ℕ) :
    MulAction.orbitRel.Quotient (BraidGroup n) (HurwitzFiber c false n) ≃
      {x : BraidOrbitMonoid c.carrier // length x = n} :=
  let f : HurwitzFiber c false n → {x : BraidOrbitMonoid c.carrier // length x = n} :=
    fun s ↦ ⟨ofTuple (equivFunCarrier s), length_ofTuple _⟩
  have hf : ∀ (b : BraidGroup n) s, f (b • s) = f s := by
    intro b s
    apply Subtype.ext
    exact (ofTuple_eq_ofTuple_of_hurwitzAction
      (fun g _ ha ↦ ConjClasses.conj_mem_carrier ha g) b (by simp)).symm
  Equiv.ofBijective (MulAction.orbitRelQuotientLift f hf) (by
    constructor
    · intro x y
      obtain ⟨s, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨t, rfl⟩ := Quotient.mk_surjective y
      intro h
      rw [MulAction.orbitRelQuotientLift_mk, MulAction.orbitRelQuotientLift_mk] at h
      have he : ofTuple (equivFunCarrier s) = ofTuple (equivFunCarrier t) :=
        congrArg Subtype.val h
      obtain ⟨b, hb⟩ := exists_hurwitzAction_eq_of_ofTuple_eq he
      simp only [coe_equivFunCarrier_apply] at hb
      have hst : b • s = t := tuple_injective ((tuple_smul b s).trans hb)
      rw [← hst, MulAction.orbitRel.Quotient.quotient_smul_eq]
    · rintro ⟨x, hx⟩
      obtain ⟨r, t, rfl⟩ := exists_ofTuple_eq x
      rw [length_ofTuple] at hx
      subst r
      refine ⟨Quotient.mk _ (equivFunCarrier.symm t), ?_⟩
      simp [f])

/-- The class of a fibre point corresponds to the word of its entries. -/
@[simp]
theorem coe_orbitEquiv_mk (s : HurwitzFiber c false n) :
    (orbitEquiv c n (Quotient.mk _ s)).val = ofTuple (equivFunCarrier s) := by
  unfold orbitEquiv
  dsimp only
  erw [Equiv.ofBijective_apply, MulAction.orbitRelQuotientLift_mk]

end HurwitzFiber

namespace ComponentRing

open HurwitzFiber

variable (k : Type) [CommRing k] {G : Type} [Group G] (c : ConjClasses G) (n : ℕ)

/-- The marked braid-group homology in degree zero identifies with the piece of the
component ring of the corresponding length. -/
def H0Equiv :
    groupHomology (Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c false n)) 0 ≃ₗ[k]
      lengthGrade k c.carrier n :=
  groupHomology.H0EquivOfMulAction k (BraidGroup n) (HurwitzFiber c false n) ≪≫ₗ
    Finsupp.domLCongr (orbitEquiv c n) ≪≫ₗ
    (supportedEquivFinsupp {x : BraidOrbitMonoid c.carrier | length x = n}).symm ≪≫ₗ
    LinearEquiv.ofEq _ _ (lengthGrade_eq_supported k c.carrier n).symm

variable {c n} {m : ℕ}

/-- A point class maps to the basis vector of its braid orbit, with its coefficient unchanged. -/
@[simp]
theorem coe_H0Equiv_H0π_single (s : HurwitzFiber c false n) (r : k) :
    (dsimp% only (H0Equiv k c n (H0π _ (single s r))).val) =
      single (ofTuple (equivFunCarrier s)) r := by
  simp only [H0Equiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  simp only [groupHomology.H0EquivOfMulAction_H0π, coeff_single, Finsupp.mapDomain_single,
    Finsupp.domLCongr_single]
  apply coeff_injective
  -- The inverse of supportedEquivFinsupp extends the coefficients by zero.
  rw [coeff_single]
  exact (Finsupp.supportedEquivFinsupp_symm_single (R := k)
    {x : BraidOrbitMonoid c.carrier | length x = n} (orbitEquiv c n (Quotient.mk _ s)) r).trans
      (congrArg (Finsupp.single · r) (coe_orbitEquiv_mk s))

/-- The map on zeroth homology induced by gluing any fixed prefix is left multiplication
by its component. In particular it depends only on the braid orbit of the prefix. -/
@[simp]
theorem coe_H0Equiv_map_prependHom (t : HurwitzFiber c false m)
    (z : groupHomology (Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c false n)) 0) :
    (H0Equiv k c (m + n)
      (groupHomology.map (shiftHom m n) (prependHom t).toRepRes 0 z)).val =
      single (ofTuple (equivFunCarrier t)) 1 * (H0Equiv k c n z).val := by
  induction z using H0_ofMulAction_induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy, mul_add]
  | single s r =>
    rw [H0π_comp_map_apply, MulActionHom.toRepRes_hom_single,
      coe_H0Equiv_H0π_single, coe_H0Equiv_H0π_single]
    have ht : (prependHom t).toFun s = prepend t s := prependHom_apply t s
    simp [ht, single_mul_single]

/-- The homogeneous gluing product on marked zeroth homology. Each prefix acts by the
homology map for the block inclusion, extended linearly over the orbits of prefixes. -/
def H0Mul (c : ConjClasses G) (m n : ℕ) :
    groupHomology (Rep.ofMulAction k (BraidGroup m) (HurwitzFiber c false m)) 0 →ₗ[k]
    groupHomology (Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c false n)) 0 →ₗ[k]
    groupHomology (Rep.ofMulAction k (BraidGroup (m + n)) (HurwitzFiber c false (m + n))) 0 :=
  let f (t : HurwitzFiber c false m) :=
    (groupHomology.map (shiftHom m n) (prependHom (full := false) t).toRepRes
      (k := k) 0).hom
  have hf : ∀ (b : BraidGroup m) t, f (b • t) = f t := by
    intro b t
    apply LinearMap.ext
    intro z
    apply (H0Equiv k c (m + n)).injective
    apply Subtype.ext
    have he : ofTuple (equivFunCarrier (b • t)) = ofTuple (equivFunCarrier t) := by
      rw [← coe_orbitEquiv_mk, MulAction.orbitRel.Quotient.quotient_smul_eq, coe_orbitEquiv_mk]
    simp [f, he]
  Finsupp.linearCombination k (MulAction.orbitRelQuotientLift f hf) ∘ₗ
    (groupHomology.H0EquivOfMulAction k (BraidGroup m) (HurwitzFiber c false m)).toLinearMap

/-- Gluing a point class is induced by the equivariant map prepending its tuple. -/
@[simp]
theorem H0Mul_H0π_single (t : HurwitzFiber c false m) (r : k)
    (z : groupHomology (Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c false n)) 0) :
    (dsimp% only H0Mul k c m n (H0π _ (single t r)) z) =
      r • groupHomology.map (shiftHom m n) (prependHom t).toRepRes 0 z := by
  simp [H0Mul]

/-- The homogeneous gluing product corresponds to multiplication in the component ring,
with the prefix factor on the left. -/
@[simp]
theorem coe_H0Equiv_H0Mul
    (x : groupHomology (Rep.ofMulAction k (BraidGroup m) (HurwitzFiber c false m)) 0)
    (y : groupHomology (Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c false n)) 0) :
    (H0Equiv k c (m + n) (H0Mul k c m n x y)).val =
      (H0Equiv k c m x).val * (H0Equiv k c n y).val := by
  induction x using H0_ofMulAction_induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hx, hx', add_mul]
  | single t r =>
    rw [H0Mul_H0π_single, map_smul, Submodule.coe_smul_of_tower, coe_H0Equiv_map_prependHom,
      coe_H0Equiv_H0π_single, ← smul_mul_assoc]
    simp

/-- The subspace spanned by the classes of tuples with a fixed boundary product corresponds
exactly to the part of the component ring of that length and boundary product. -/
theorem map_span_H0π_single_product (c : ConjClasses G) (n : ℕ) (b : G) :
    Submodule.map ((lengthGrade k c.carrier n).subtype ∘ₗ (H0Equiv k c n).toLinearMap)
      (Submodule.span k ((fun s : HurwitzFiber c false n ↦
        H0π (Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c false n)) (single s 1)) ''
          {s | BranchTuple.product s.tuple = b})) =
      supported k k {x : BraidOrbitMonoid c.carrier | length x = n ∧ product x = b} := by
  rw [Submodule.map_span, supported_eq_span_single, ← Set.image_comp]
  congr 1
  ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.subtype_apply, coe_H0Equiv_H0π_single]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨ofTuple (equivFunCarrier s), ⟨length_ofTuple _, by simp [product_ofTuple, hs]⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
    obtain ⟨r, t, rfl⟩ := exists_ofTuple_eq x
    rw [length_ofTuple] at hx
    subst r
    refine ⟨equivFunCarrier.symm t, ?_, by simp⟩
    rw [product_ofTuple] at hb
    simpa only [← tuple_equivFunCarrier_symm_apply] using hb

/-- Conjugating all the entries acts on zeroth homology by the conjugation automorphism
of the component ring. -/
theorem coe_H0Equiv_map_conjAct (g : G)
    (z : groupHomology (Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c false n)) 0) :
    letI := SMulCommClass.symm (BraidGroup n) (ConjAct G) (HurwitzFiber c false n)
    let f := SMulCommClass.toMulActionHom (BraidGroup n) (HurwitzFiber c false n)
      (ConjAct.toConjAct g)
    (H0Equiv k c n (groupHomology.map (MonoidHom.id _) f.toRepRes 0 z)).val =
      conj k (fun h _ ha ↦ ConjClasses.conj_mem_carrier ha h) g (H0Equiv k c n z).val := by
  intro f
  induction z using H0_ofMulAction_induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | single s r =>
    rw [H0π_comp_map_apply, MulActionHom.toRepRes_hom_single, coe_H0Equiv_H0π_single,
      coe_H0Equiv_H0π_single, conj_single, conj_ofTuple]
    congr 2
    funext i
    apply Subtype.ext
    simp [f, SMulCommClass.toMulActionHom, ConjAct.smul_def]

open scoped DirectSum

/-- Summing the comparisons over all lengths identifies the direct sum of marked zeroth
homologies with the whole component ring. -/
def directSumH0Equiv (c : ConjClasses G) :
    (⨁ n : ℕ, ↥(groupHomology (Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c false n)) 0))
      ≃ₗ[k] ComponentRing k c.carrier :=
  DirectSum.congrLinearEquiv (H0Equiv k c) ≪≫ₗ
    (DirectSum.decomposeLinearEquiv (lengthGrade k c.carrier)).symm

/-- The summand of length `n` maps into the component ring by its homogeneous comparison. -/
@[simp]
theorem directSumH0Equiv_lof
    (z : groupHomology (Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c false n)) 0) :
    directSumH0Equiv k c (DirectSum.lof k ℕ _ n z) = (H0Equiv k c n z).val := by
  simp [directSumH0Equiv, DirectSum.coe_congrLinearEquiv]

/-- The inverse comparison puts a word of length `n` in the length-`n` summand,
represented by the corresponding tuple. -/
@[simp]
theorem directSumH0Equiv_symm_single_ofTuple (t : Fin n → c.carrier) (r : k) :
    (directSumH0Equiv k c).symm (single (ofTuple t) r) =
      DirectSum.lof k ℕ _ n (H0π _ (single (equivFunCarrier.symm t) r)) := by
  apply (directSumH0Equiv k c).injective
  simp

variable [Fintype c.carrier]

/-- The sum of the gluing maps on zeroth homology is exactly multiplication by the
stabilization sum. This comparison is valid for any block length. -/
@[simp]
theorem coe_H0Equiv_map_markedStabilizer (m : ℕ)
    (z : groupHomology (Rep.ofMulAction k (BraidGroup n) (HurwitzFiber c false n)) 0) :
    (H0Equiv k c (m + n)
      (groupHomology.map (shiftHom m n) (markedStabilizer k c false m n) 0 z)).val =
      stabilizationSum k c.carrier m * (H0Equiv k c n z).val := by
  induction z using H0_ofMulAction_induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy, mul_add]
  | single s r =>
    rw [H0π_comp_map_apply, markedStabilizer_hom_single, map_sum, map_sum,
      Submodule.coe_sum, stabilizationSum_eq_sum_single, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [coe_H0Equiv_H0π_single, coe_H0Equiv_H0π_single, equivFunCarrier_glue, ofTuple_append]
    simp [single_mul_single, ofTuple_def, List.ofFn_const]

end ComponentRing

open ComponentRing

/-- **Marked stability in homological degree zero.** For a nonsplitting class the actual
braid-group homology maps of the marked stabilization operators are eventually bijective.
One threshold works for every positive block length divisible by the orders of the entries
and every commutative coefficient ring in which the group order is a unit. -/
theorem exists_bijective_map_markedStabilizer_zero {G : Type} [Group G] [Finite G]
    {c : ConjClasses G} (hc : c.IsNonsplitting) :
    ∃ N, ∀ n ≥ N, ∀ [Fintype c.carrier] (m : ℕ), m ≠ 0 → (∀ g ∈ c.carrier, g ^ m = 1) →
      ∀ (k : Type) [CommRing k], IsUnit (Nat.card G : k) →
        Function.Bijective
          (groupHomology.map (shiftHom m n) (markedStabilizer k c false m n) 0) := by
  obtain ⟨N, hN⟩ := exists_bijOn_stabilizationSum_mul.{0} hc
  refine ⟨N, fun n hn _ m hm hp k _ hk ↦ ?_⟩
  have h := hN n hn m hm hp k hk
  rw [Nat.add_comm n m] at h
  rw [← (H0Equiv k c (m + n)).bijective.of_comp_iff']
  have he : H0Equiv k c (m + n) ∘
      groupHomology.map (shiftHom m n) (markedStabilizer k c false m n) 0 =
      h.mapsTo.restrict _ _ _ ∘ H0Equiv k c n :=
    funext fun z ↦ Subtype.ext (coe_H0Equiv_map_markedStabilizer k m z)
  rw [he]
  exact h.bijective.comp (H0Equiv k c n).bijective

end TauCeti
