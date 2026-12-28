/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.FixedWeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.LinearAlgebra.RootSystem.DualAction
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Inversions.Flip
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

The same statements for coweights follow by passing to the dual root pairing, whose fixed Weyl group
is that of `P` (`RootPairing.weylGroupFlipEquiv_mem_fixedWeylGroup_iff`).

## Main results

* `RootPairing.commute_of_inversions_eq_setOf_isPos_and_coroot'_neg` and
  `RootPairing.commute_of_inversions_eq_setOf_isPos_and_root'_neg`: the preferred element for a
  weight, or coweight, commutes with the based automorphisms fixing it.
* `RootPairing.exists_forall_commute_and_smul_eq`: two weights in one Weyl orbit are conjugate by
  an element of the Weyl group commuting with every based automorphism fixing both.
* `RootPairing.mem_orbit_fixedWeylGroup_iff`: weights fixed by a based automorphism `g` are
  conjugate under `W^g` exactly when they are conjugate under `W`.
* `RootPairing.existsUnique_mem_orbit_fixedWeylGroup_inter_dominantChamber`: each `W^g`-orbit of
  weights fixed by `g` contains exactly one dominant weight.
* `RootPairing.exists_mem_fixedWeylGroup_coweightEquiv_eq_iff` and
  `RootPairing.exists_mem_fixedWeylGroup_forall_dual_smul_eq_iff`: the comparison of orbits for
  coweights and for linear functionals on the weight space.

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

variable [LT R] [CharZero R] [IsDomain R]

/-- **The element whose inversions are the positive roots pairing negatively with `x`** commutes
with every based automorphism fixing the weight `x`. -/
theorem commute_of_inversions_eq_setOf_isPos_and_coroot'_neg {b : P.Base} {w : P.weylGroup} {x : M}
    (hw : inversions P b w = {i | b.IsPos i ∧ P.coroot' i x < 0}) {g : P.Aut} (hg : g ∈ b.basedAut)
    (hx : g • x = x) : Commute (w : P.Aut) g := by
  -- `g` permutes the positive roots pairing negatively with `x`, so `g w g⁻¹` is `w`.
  have := b.isReduced
  have hconj : b.conjWeylGroup ⟨g, hg⟩ w = w := by
    refine inversionsFinset_injective P b (Finset.coe_injective ?_)
    ext i
    obtain ⟨i, rfl⟩ := g.indexEquiv.surjective i
    have hcoroot : P.coroot' (g.indexEquiv i) x = P.coroot' i x := by
      conv_lhs => rw [← hx, coroot'_smul, _root_.Equiv.symm_apply_apply]
    rw [coe_inversionsFinset, coe_inversionsFinset, Base.inversions_conjWeylGroup,
      g.indexEquiv.injective.mem_set_image, hw, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcoroot,
      g.toHom.isPos_indexEquiv_iff (Base.mem_basedAut_iff_forall_mem_support.mp hg)]
  have h := congrArg Subtype.val hconj
  rw [Base.coe_conjWeylGroup_apply, mul_inv_eq_iff_eq_mul] at h
  exact h.symm

/-- **The element whose inversions are the positive roots pairing negatively with `x`** commutes
with every based automorphism fixing the coweight `x`. -/
theorem commute_of_inversions_eq_setOf_isPos_and_root'_neg {b : P.Base} {w : P.weylGroup} {x : N}
    (hw : inversions P b w = {i | b.IsPos i ∧ P.root' i x < 0}) {g : P.Aut} (hg : g ∈ b.basedAut)
    (hx : g.coweightEquiv.symm x = x) : Commute (w : P.Aut) g := by
  -- Pass to the dual root pairing.
  have := b.isReduced
  have := b.flip.isReduced
  refine mem_fixedWeylGroup_iff.mp <| weylGroupFlipEquiv_mem_fixedWeylGroup_iff.mp <|
    mem_fixedWeylGroup_iff.mpr <| commute_of_inversions_eq_setOf_isPos_and_coroot'_neg
      (b := b.flip) (x := x) ?_ (Base.autFlip_mem_basedAut_flip_iff.mpr hg)
      (by rw [Equiv.autFlip_smul_coweight, hx])
  simpa only [inversions_weylGroupFlipEquiv, Base.isPos_flip_iff, ← P.flip.flip_root',
    RootPairing.flip_flip] using hw

end Commute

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
  refine ⟨fun ⟨w, _, h⟩ ↦ ⟨w, h⟩, fun ⟨w, h⟩ ↦ ?_⟩
  have hfix {z : N} (hz : g.coweightEquiv z = z) : Equiv.autFlip P g • z = z := by
    rw [Equiv.autFlip_smul_coweight, LinearEquiv.symm_apply_eq, hz]
  -- Pass to the dual root pairing, where `w` acts on the left by the inverse of its transpose.
  have horb : x ∈ orbit P.flip.weylGroup y := ⟨P.weylGroupFlipEquiv w, by
    simp only [weylGroupFlipEquiv_smul, LinearEquiv.symm_apply_eq, h]⟩
  obtain ⟨⟨v, hv⟩, hvy⟩ := (mem_orbit_fixedWeylGroup_iff
    (Base.autFlip_mem_basedAut_flip_iff.mpr hg) (hfix hy) (hfix hx)).mpr horb
  obtain ⟨v, rfl⟩ := P.weylGroupFlipEquiv.surjective v
  refine ⟨v, weylGroupFlipEquiv_mem_fixedWeylGroup_iff.mp hv, ?_⟩
  rw [← LinearEquiv.eq_symm_apply, ← weylGroupFlipEquiv_smul]
  exact hvy.symm

/-- **Linear functionals on the weight space invariant under a based automorphism `g` are conjugate
under the fixed Weyl group exactly when they are conjugate under the Weyl group.** This is
`RootPairing.exists_mem_fixedWeylGroup_coweightEquiv_eq_iff` for the coweights representing the
functionals. -/
theorem exists_mem_fixedWeylGroup_forall_dual_smul_eq_iff (hg : g ∈ b.basedAut)
    {f f' : Module.Dual R M} (hf : ∀ x, f (g • x) = f x) (hf' : ∀ x, f' (g • x) = f' x) :
    (∃ w ∈ P.fixedWeylGroup g, ∀ x, f' (w • x) = f x) ↔
      ∃ w : P.weylGroup, ∀ x, f' (w • x) = f x := by
  obtain ⟨y, rfl⟩ := P.flip.toPerfPair.surjective f
  obtain ⟨y', rfl⟩ := P.flip.toPerfPair.surjective f'
  have key (w : P.Aut) (z z' : N) :
      (∀ x, P.flip.toPerfPair z (w • x) = P.flip.toPerfPair z' x) ↔ w.coweightEquiv z = z' := by
    rw [← P.flip.toPerfPair.injective.eq_iff, LinearMap.ext_iff]
    refine forall_congr' fun x ↦ ?_
    rw [← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply]
    simp only [LinearMap.toLinearMap_toPerfPair, flip_toLinearMap, LinearMap.flip_apply,
      Equiv.toLinearMap_weightEquiv]
  have h := exists_mem_fixedWeylGroup_coweightEquiv_eq_iff hg ((key g y' y').mp hf')
    ((key g y y).mp hf)
  simpa only [← key, Subgroup.smul_def] using h

end RootPairing
