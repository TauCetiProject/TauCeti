/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.FixedWeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
import TauCeti.LinearAlgebra.RootSystem.Weyl.MinimalCosetRep

/-!
# Weyl orbits of weights fixed by a based automorphism

Let `P` be a finite crystallographic root pairing over a linearly ordered commutative ring, with a
base `b`, and let `g` be an automorphism of `P` permuting the simple roots, such as the action of a
Frobenius element on the root datum of a quasi-split group. The Weyl group `W` does not act on the
weights fixed by `g`, but the subgroup `W^g = RootPairing.fixedWeylGroup P g` of the elements
commuting with `g` does. This file shows that on these weights the two groups have the same orbits:
two weights fixed by `g` which are conjugate under `W` are conjugate under `W^g`
(`RootPairing.mem_orbit_fixedWeylGroup_iff`). Consequently the dominant weights fixed by `g` are a
fundamental domain for `W^g` acting on the weights fixed by `g`
(`RootPairing.existsUnique_mem_orbit_fixedWeylGroup_inter_dominantChamber`).

The reason is that a weight `x` has a preferred element `w` of the Weyl group carrying it into the
dominant chamber, the one whose inversions are the positive roots pairing negatively with `x`
(`TauCeti.existsUnique_inversions_eq_setOf_isPos_and_coroot'_neg`). If `g` fixes `x`, then it
permutes these roots, so `g w g⁻¹` has the same inversions as `w` and is equal to it
(`RootPairing.commute_of_inversions_eq_setOf_isPos_and_coroot'_neg`). The element
`w` depends only on `x`, so it commutes with every based automorphism fixing `x` at once
(`RootPairing.exists_forall_commute_and_smul_mem_dominantChamber`); no reducedness hypothesis
on `P` is needed, because a root pairing with a base is reduced.

The same argument applies to linear functionals on the weights with values in a linearly ordered
module, with the positive roots on which the functional is negative
(`RootPairing.exists_inversions_eq_setOf_isPos_and_map_root_neg`). For a root datum over `ℤ` this
covers the real coweights, which are the additive maps `M → ℝ`; the coweights themselves are the
functionals with values in the coefficient ring.

## Main results

* `RootPairing.commute_of_inversions_eq_setOf_isPos_and`: an element whose set of inversions is cut
  out by a property invariant under a based automorphism commutes with it. In particular the
  preferred element for a weight or a coweight commutes with the based automorphisms fixing it.
* `RootPairing.exists_forall_commute_and_map_smul_root_nonneg` and
  `RootPairing.map_smul_eq_of_forall_nonneg`: a functional on the weights with values in a linearly
  ordered group has a unique dominant conjugate, and it is reached by an element of the Weyl group
  commuting with the based automorphisms that preserve the functional.
* `RootPairing.exists_forall_commute_and_smul_eq`: two weights in one Weyl orbit are conjugate by
  an element of the Weyl group commuting with every based automorphism fixing both.
* `RootPairing.mem_orbit_fixedWeylGroup_iff`: weights fixed by a based automorphism `g` are
  conjugate under `W^g` exactly when they are conjugate under `W`.
* `RootPairing.existsUnique_mem_orbit_fixedWeylGroup_inter_dominantChamber`: each `W^g`-orbit of
  weights fixed by `g` contains exactly one dominant weight.
* `RootPairing.exists_mem_fixedWeylGroup_forall_map_smul_eq_iff` and
  `RootPairing.exists_mem_fixedWeylGroup_coweightEquiv_eq_iff`: the comparison of orbits for
  functionals and for coweights.

## References

* R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968), for
  the action of `W^g` on the vectors fixed by `g`.
-/

public section

namespace RootPairing

open MulAction TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic]

section Commute

variable [CharZero R] [IsDomain R]

/-- **An element with an invariant set of inversions commutes with `g`.** If the inversions of `w`
are the positive roots with a property which the based automorphism `g` preserves, then `w` commutes
with `g`. -/
theorem commute_of_inversions_eq_setOf_isPos_and {b : P.Base} {w : P.weylGroup} {p : ι → Prop}
    (hw : inversions P b w = {i | b.IsPos i ∧ p i}) {g : P.Aut} (hg : g ∈ b.basedAut)
    (hp : ∀ i, p (g.indexEquiv i) ↔ p i) : Commute (w : P.Aut) g := by
  -- `g` permutes the inversions of `w`, so `g w g⁻¹` has the same inversions and is `w`.
  have := b.isReduced
  have hconj : b.conjWeylGroup ⟨g, hg⟩ w = w := by
    refine inversionsFinset_injective P b (Finset.coe_injective ?_)
    ext i
    obtain ⟨i, rfl⟩ := g.indexEquiv.surjective i
    rw [coe_inversionsFinset, coe_inversionsFinset, Base.inversions_conjWeylGroup,
      g.indexEquiv.injective.mem_set_image, hw, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hp,
      b.isPos_indexEquiv_iff (Base.mem_basedAut_iff_forall_mem_support.mp hg)]
  have h := congrArg Subtype.val hconj
  rw [Base.coe_conjWeylGroup_apply, mul_inv_eq_iff_eq_mul] at h
  exact h.symm

variable [LT R]

/-- **The element whose inversions are the positive roots pairing negatively with `x`** commutes
with every based automorphism fixing the weight `x`. -/
theorem commute_of_inversions_eq_setOf_isPos_and_coroot'_neg {b : P.Base} {w : P.weylGroup} {x : M}
    (hw : inversions P b w = {i | b.IsPos i ∧ P.coroot' i x < 0}) {g : P.Aut} (hg : g ∈ b.basedAut)
    (hx : g • x = x) : Commute (w : P.Aut) g :=
  commute_of_inversions_eq_setOf_isPos_and hw hg fun i ↦ by
    conv_lhs => rw [← hx, coroot'_smul, _root_.Equiv.symm_apply_apply]

/-- **The element whose inversions are the positive roots pairing negatively with `x`** commutes
with every based automorphism fixing the coweight `x`. -/
theorem commute_of_inversions_eq_setOf_isPos_and_root'_neg {b : P.Base} {w : P.weylGroup} {x : N}
    (hw : inversions P b w = {i | b.IsPos i ∧ P.root' i x < 0}) {g : P.Aut} (hg : g ∈ b.basedAut)
    (hx : g.coweightEquiv.symm x = x) : Commute (w : P.Aut) g :=
  commute_of_inversions_eq_setOf_isPos_and hw hg fun i ↦ by
    conv_lhs => rw [← hx, g.root'_coweightEquiv]

end Commute

/-! ### Functionals with values in an ordered group -/

section Functional

variable [CharZero R] [IsDomain R] {A : Type*} [AddCommGroup A] [LinearOrder A]
  [IsOrderedAddMonoid A]

/-- **The positive roots negative for an additive map `f` are the inversions of a Weyl-group
element.** The values of `f` lie in any linearly ordered group. -/
theorem exists_inversions_eq_setOf_isPos_and_map_root_neg (b : P.Base) (f : M →+ A) :
    ∃ w : P.weylGroup, inversions P b w = {i | b.IsPos i ∧ f (P.root i) < 0} := by
  have := b.isReduced
  induction h : {i | b.IsPos i ∧ f (P.root i) < 0}.ncard generalizing f with
  | zero => exact ⟨1, by rw [inversions_one, (Set.ncard_eq_zero (Set.toFinite _)).mp h]⟩
  | succ n ih =>
    -- Some simple root `αⱼ` is negative for `f`.
    obtain ⟨j, hj, hfj⟩ : ∃ j ∈ b.support, f (P.root j) < 0 := by
      by_contra! hb
      obtain ⟨i, hi, hfi⟩ := Set.nonempty_of_ncard_ne_zero (h.trans_ne n.succ_ne_zero)
      exact (map_nonneg_of_mem_posRootCone f hb
        (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b i).mpr hi))).not_gt hfi
    have hjpos := b.isPos_of_mem_support hj
    -- The reflection `sⱼ` permutes the positive roots other than `αⱼ`, so one positive root fewer
    -- is negative for `g = f ∘ sⱼ`.
    have hperm (i : ι) := reflectionPerm_mem_posRoots_diff_singleton_iff P b hj i
    simp only [Set.mem_sdiff, mem_posRoots, Set.mem_singleton_iff] at hperm
    have hneg : ¬ f (P.root (P.reflectionPerm j j)) < 0 := by
      rw [root_reflectionPerm_self, map_neg, neg_neg_iff_pos]
      exact hfj.not_gt
    let g : M →+ A := f.comp (P.reflection j).toLinearMap.toAddMonoidHom
    have hg (i : ι) : g (P.root i) = f (P.root (P.reflectionPerm j i)) := by
      simp [g, root_reflectionPerm]
    have hset : {i | b.IsPos i ∧ g (P.root i) < 0} =
        P.reflectionPerm j ⁻¹' ({i | b.IsPos i ∧ f (P.root i) < 0} \ {j}) := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, hg]
      have hij : i = j → ¬ f (P.root (P.reflectionPerm j i)) < 0 := by rintro rfl; exact hneg
      grind
    obtain ⟨w, hw⟩ := ih g <| by
      rw [hset, Set.ncard_preimage_of_injective_subset_range (P.reflectionPerm j).injective
        (by simp), Set.ncard_sdiff_singleton_of_mem (Set.mem_ofPred_eq ▸ ⟨hjpos, hfj⟩), h,
        Nat.add_sub_cancel]
    -- By induction `sⱼ` carries the inversions of `w` to those of `w sⱼ` other than `αⱼ`.
    refine ⟨w * weylGroup.ofIdx P j, Set.ext fun i ↦ ?_⟩
    obtain rfl | hij := eq_or_ne i j
    · rw [mem_inversions_mul_ofIdx_iff_not_mem P w b hjpos, hw, Set.mem_ofPred_eq,
        Set.mem_ofPred_eq, hg]
      grind
    · have hwi := Set.ext_iff.mp hw (P.reflectionPerm j i)
      rw [mem_inversions, Set.mem_ofPred_eq, hg, P.reflectionPerm_self] at hwi
      rw [mem_inversions, weylGroupToPerm_mul_ofIdx_apply, Set.mem_ofPred_eq]
      grind

omit [Finite ι] [P.IsCrystallographic] [IsDomain R] in
/-- If the inversions of `w` are the positive roots negative for `f`, then `f ∘ w⁻¹` is nonnegative
on the positive roots. -/
theorem map_inv_smul_root_nonneg_of_inversions_eq {b : P.Base} {f : M →+ A} {w : P.weylGroup}
    (hw : inversions P b w = {i | b.IsPos i ∧ f (P.root i) < 0}) {i : ι} (hi : b.IsPos i) :
    0 ≤ f (w⁻¹ • P.root i) := by
  let := P.indexNeg
  obtain ⟨j, rfl⟩ := (P.weylGroupToPerm w).surjective i
  rw [← weylGroup_apply_root, inv_smul_smul]
  by_contra! hj
  by_cases hj' : b.IsPos j
  · exact ((mem_inversions P b w j).mp (hw.ge ⟨hj', hj⟩)).2 hi
  · -- The root `-αⱼ` is an inversion of `w`.
    have hmem : -j ∈ inversions P b w := by
      rw [mem_inversions, P.weylGroupToPerm_neg, Base.IsPos.neg_iff_not, Base.IsPos.neg_iff_not,
        not_not]
      exact ⟨hj', hi⟩
    have hneg := (hw.le hmem).2
    rw [P.indexNeg_neg, root_reflectionPerm_self, map_neg, neg_neg_iff_pos] at hneg
    exact hneg.not_gt hj

/-- **Every additive map with values in a linearly ordered group is made dominant by an element of
the Weyl group commuting with all based automorphisms that preserve the map.** Dominant means
nonnegative on the simple roots. -/
theorem exists_forall_commute_and_map_smul_root_nonneg (b : P.Base) (f : M →+ A) :
    ∃ w : P.weylGroup, (∀ g ∈ b.basedAut, (∀ x, f (g • x) = f x) → Commute (w : P.Aut) g) ∧
      ∀ i ∈ b.support, 0 ≤ f (w • P.root i) := by
  obtain ⟨w, hw⟩ := exists_inversions_eq_setOf_isPos_and_map_root_neg b f
  refine ⟨w⁻¹, fun g hg hgf ↦ ?_, fun i hi ↦
    map_inv_smul_root_nonneg_of_inversions_eq hw (b.isPos_of_mem_support hi)⟩
  rw [Subgroup.coe_inv]
  refine (commute_of_inversions_eq_setOf_isPos_and hw hg fun i ↦ ?_).inv_left
  rw [Equiv.root_indexEquiv_eq_smul, hgf]

variable [Module R A]

/-- **A dominant functional is the only dominant functional in its Weyl orbit.** If `f` and `f ∘ w`
are nonnegative on the simple roots, then they are equal. -/
theorem map_smul_eq_of_forall_nonneg {b : P.Base} {f : M →ₗ[R] A}
    (hf : ∀ i ∈ b.support, 0 ≤ f (P.root i)) (w : P.weylGroup)
    (hw : ∀ i ∈ b.support, 0 ≤ f (w • P.root i)) (x : M) : f (w • x) = f x := by
  have := b.isReduced
  induction w using P.weylGroup_induction_on_mul_ofIdx b generalizing x with
  | one => rw [one_smul]
  | mul_ofIdx v i hi hvpos ih =>
    -- The root `v αᵢ` is positive and `v sᵢ αᵢ` is its negative, so `f` vanishes on it.
    have h0 : f (v • P.root i) = 0 := by
      refine le_antisymm ?_ ?_
      · have := hw i hi
        rwa [mul_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul, P.reflection_apply_self,
          smul_neg, map_neg, neg_nonneg] at this
      · rw [weylGroup_apply_root]
        exact map_nonneg_of_mem_posRootCone f.toAddMonoidHom hf
          (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b _).mpr hvpos))
    have hfv (y : M) : f ((v * weylGroup.ofIdx P i) • y) = f (v • y) := by
      rw [mul_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul, P.reflection_apply, smul_sub,
        smul_comm v (P.coroot' i y), map_sub, LinearMap.map_smul, h0, smul_zero, sub_zero]
    rw [hfv, ih fun j hj ↦ hfv (P.root j) ▸ hw j hj]

/-- **Functionals invariant under a based automorphism `g` are conjugate under the fixed Weyl group
exactly when they are conjugate under the Weyl group.** The values lie in any linearly ordered
`R`-module, such as `ℝ` for a root datum over `ℤ`. -/
theorem exists_mem_fixedWeylGroup_forall_map_smul_eq_iff {b : P.Base} {g : P.Aut}
    (hg : g ∈ b.basedAut) {f f' : M →ₗ[R] A} (hf : ∀ x, f (g • x) = f x)
    (hf' : ∀ x, f' (g • x) = f' x) :
    (∃ w ∈ P.fixedWeylGroup g, ∀ x, f' (w • x) = f x) ↔
      ∃ w : P.weylGroup, ∀ x, f' (w • x) = f x := by
  refine ⟨fun ⟨w, _, h⟩ ↦ ⟨w, h⟩, fun ⟨w, h⟩ ↦ ?_⟩
  obtain ⟨u, hu, hfu⟩ := exists_forall_commute_and_map_smul_root_nonneg b f.toAddMonoidHom
  obtain ⟨v, hv, hfv⟩ := exists_forall_commute_and_map_smul_root_nonneg b f'.toAddMonoidHom
  simp only [LinearMap.toAddMonoidHom_coe] at hu hfu hv hfv
  -- Both `f ∘ u` and `f' ∘ v` are the dominant functional of the common orbit.
  have key (x : M) : f' (v • x) = f (u • x) := by
    have := map_smul_eq_of_forall_nonneg (f := f' ∘ₗ DistribSMul.toLinearMap R M v) hfv
      (v⁻¹ * w * u) (fun i hi ↦ by simpa [mul_smul, h] using hfu i hi) x
    simpa [mul_smul, h] using this.symm
  refine ⟨v * u⁻¹, mem_fixedWeylGroup_iff.mpr ?_, fun x ↦ by rw [mul_smul, key, smul_inv_smul]⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv]
  exact (hv g hg hf').mul_left (hu g hg hf).inv_left

end Functional

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- **Every weight `x` is carried into the dominant chamber by an element of the Weyl group
commuting with all based automorphisms fixing `x`.** -/
theorem exists_forall_commute_and_smul_mem_dominantChamber (b : P.Base) (x : M) :
    ∃ w : P.weylGroup, (∀ g ∈ b.basedAut, g • x = x → Commute (w : P.Aut) g) ∧
      w • x ∈ dominantChamber P b := by
  obtain ⟨w, hw, -⟩ := existsUnique_inversions_eq_setOf_isPos_and_coroot'_neg P b x
  exact ⟨w, fun _ hg hx ↦ commute_of_inversions_eq_setOf_isPos_and_coroot'_neg hw hg hx,
    (inversions_eq_setOf_isPos_and_coroot'_neg_iff.mp hw).1⟩

/-- **Two weights in one Weyl orbit are conjugate by an element of the Weyl group commuting with all
based automorphisms fixing both.** -/
theorem exists_forall_commute_and_smul_eq (b : P.Base) {x y : M} (h : y ∈ orbit P.weylGroup x) :
    ∃ w : P.weylGroup, (∀ g ∈ b.basedAut, g • x = x → g • y = y → Commute (w : P.Aut) g) ∧
      w • x = y := by
  have := b.isReduced
  obtain ⟨v, hv, hvx⟩ := exists_forall_commute_and_smul_mem_dominantChamber b x
  obtain ⟨u, hu, huy⟩ := exists_forall_commute_and_smul_mem_dominantChamber b y
  refine ⟨u⁻¹ * v, fun g hg hgx hgy ↦ ?_, ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_inv]
    exact (hu g hg hgy).inv_left.mul_left (hv g hg hgx)
  · -- Both `v x` and `u y` are the dominant weight of the common orbit.
    rw [mul_smul, inv_smul_eq_iff]
    exact (existsUnique_mem_orbit_inter_dominantChamber P b x).unique ⟨mem_orbit x v, hvx⟩
      ⟨orbit_eq_iff.mpr h ▸ mem_orbit y u, huy⟩

variable {b : P.Base} {g : P.Aut}

/-- **Weights fixed by a based automorphism `g` are conjugate under the fixed Weyl group exactly
when they are conjugate under the Weyl group.** -/
theorem mem_orbit_fixedWeylGroup_iff (hg : g ∈ b.basedAut) {x y : M} (hx : g • x = x)
    (hy : g • y = y) : y ∈ orbit (P.fixedWeylGroup g) x ↔ y ∈ orbit P.weylGroup x := by
  refine ⟨fun h ↦ orbit_subgroup_subset _ _ h, fun h ↦ ?_⟩
  obtain ⟨w, hw, hwx⟩ := exists_forall_commute_and_smul_eq b h
  exact ⟨⟨w, mem_fixedWeylGroup_iff.mpr (hw g hg hx hy)⟩, hwx⟩

/-- **The dominant weights are a fundamental domain for the fixed Weyl group** acting on the weights
fixed by a based automorphism `g`: the orbit of such a weight contains exactly one dominant
weight. -/
theorem existsUnique_mem_orbit_fixedWeylGroup_inter_dominantChamber (hg : g ∈ b.basedAut) {x : M}
    (hx : g • x = x) : ∃! y, y ∈ orbit (P.fixedWeylGroup g) x ∩ dominantChamber P b := by
  have := b.isReduced
  obtain ⟨w, hw, hwx⟩ := exists_forall_commute_and_smul_mem_dominantChamber b x
  exact ⟨w • x, ⟨⟨⟨w, mem_fixedWeylGroup_iff.mpr (hw g hg hx)⟩, rfl⟩, hwx⟩, fun y hy ↦
    (existsUnique_mem_orbit_inter_dominantChamber P b x).unique
      ⟨orbit_subgroup_subset _ _ hy.1, hy.2⟩ ⟨mem_orbit x w, hwx⟩⟩

/-- **Coweights fixed by a based automorphism `g` are conjugate under the fixed Weyl group exactly
when they are conjugate under the Weyl group.** An element `w` acts on coweights by its transpose
`w.coweightEquiv`, which is a right action. -/
theorem exists_mem_fixedWeylGroup_coweightEquiv_eq_iff (hg : g ∈ b.basedAut) {x y : N}
    (hx : g.coweightEquiv x = x) (hy : g.coweightEquiv y = y) :
    (∃ w ∈ P.fixedWeylGroup g, (w : P.Aut).coweightEquiv x = y) ↔
      ∃ w : P.weylGroup, (w : P.Aut).coweightEquiv x = y := by
  have key (w : P.Aut) (z z' : N) :
      (∀ x, P.flip.toPerfPair z (w • x) = P.flip.toPerfPair z' x) ↔ w.coweightEquiv z = z' := by
    rw [← P.flip.toPerfPair.injective.eq_iff, LinearMap.ext_iff]
    refine forall_congr' fun x ↦ ?_
    rw [← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply]
    simp only [LinearMap.toLinearMap_toPerfPair, flip_toLinearMap, LinearMap.flip_apply,
      Equiv.toLinearMap_weightEquiv]
  have h := exists_mem_fixedWeylGroup_forall_map_smul_eq_iff hg ((key g y y).mpr hy)
    ((key g x x).mpr hx)
  simpa only [← key, Subgroup.smul_def] using h

end RootPairing
