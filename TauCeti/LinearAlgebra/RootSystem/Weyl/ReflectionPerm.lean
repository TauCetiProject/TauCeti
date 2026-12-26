/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Comparing Weyl groups through their reflection permutations

Two root pairings have canonically isomorphic Weyl groups if a bijection of their root index types
carries the reflection permutations of one to those of the other and both Weyl groups act
faithfully on root indices (`RootPairing.weylGroupEquivOfIndexEquiv`). For root pairings on the same
root index type and the identity bijection, the condition is that the reflection permutations agree
(`RootPairing.weylGroupEquivOfReflectionPermEq`). This comparison does not require an equivalence of
weight lattices: it applies, for example, to the full coordinate-difference (GLₙ) datum and the
adjoint datum of type A, whose character lattices have different ranks.

The construction compares the ranges of Mathlib's `RootPairing.weylGroupToPerm`,
using `RootPairing.range_weylGroupToPerm`. The resulting equivalence preserves the
root-index action and each indexed reflection.
-/

public section

namespace RootPairing

noncomputable section

section IndexEquiv

variable {ι ι₂ R S M N M' N' : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  (P : RootPairing ι R M N) (Q : RootPairing ι₂ S M' N') (e : ι ≃ ι₂)
  (h : ∀ i j, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j))
  (hP : Function.Injective P.weylGroupToPerm)
  (hQ : Function.Injective Q.weylGroupToPerm)

include h in
/-- A bijection of root indices carrying reflection permutations to reflection permutations
conjugates the permutations induced by one Weyl group into those induced by the other. -/
private lemma map_range_weylGroupToPerm :
    P.weylGroupToPerm.range.map (e.permCongrHom : _root_.Equiv.Perm ι →* _root_.Equiv.Perm ι₂) =
      Q.weylGroupToPerm.range := by
  rw [range_weylGroupToPerm, range_weylGroupToPerm, MonoidHom.map_closure, ← Set.range_comp,
    ← e.surjective.range_comp Q.reflectionPerm]
  congr 2
  ext i j
  simp [Equiv.permCongr_apply, h]

/-- **Comparison of Weyl groups along a bijection of root indices**: root pairings whose reflection
permutations correspond under `e`, and whose Weyl groups act faithfully on root indices, have
canonically isomorphic Weyl groups. -/
def weylGroupEquivOfIndexEquiv : P.weylGroup ≃* Q.weylGroup :=
  (MonoidHom.ofInjective hP).trans <| (e.permCongrHom.subgroupMap _).trans <|
    (MulEquiv.subgroupCongr (map_range_weylGroupToPerm P Q e h)).trans
      (MonoidHom.ofInjective hQ).symm

/-- The comparison along a bijection of root indices is compatible with the actions on root
indices. Use this with `rw`; simplification unfolds `weylGroupToPerm` to `indexEquiv`. -/
theorem weylGroupToPerm_weylGroupEquivOfIndexEquiv (w : P.weylGroup) :
    Q.weylGroupToPerm (weylGroupEquivOfIndexEquiv P Q e h hP hQ w) =
      e.permCongr (P.weylGroupToPerm w) := by
  simp only [weylGroupEquivOfIndexEquiv, MulEquiv.trans_apply, MonoidHom.apply_ofInjective_symm,
    MulEquiv.subgroupCongr_apply, MulEquiv.coe_subgroupMap_apply, MonoidHom.ofInjective_apply,
    Equiv.permCongrHom_coe]

/-- The comparison along a bijection of root indices sends an indexed reflection to the reflection
with the corresponding root index. -/
@[simp]
theorem weylGroupEquivOfIndexEquiv_ofIdx (i : ι) :
    weylGroupEquivOfIndexEquiv P Q e h hP hQ (weylGroup.ofIdx P i) = weylGroup.ofIdx Q (e i) := by
  refine hQ (_root_.Equiv.ext fun j ↦ ?_)
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [weylGroupToPerm_weylGroupEquivOfIndexEquiv, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    weylGroupToPerm_ofIdx_apply, weylGroupToPerm_ofIdx_apply, h]

/-- The inverse comparison along a bijection of root indices sends the reflection with the
corresponding root index to the given indexed reflection. -/
@[simp]
theorem weylGroupEquivOfIndexEquiv_symm_ofIdx (i : ι) :
    (weylGroupEquivOfIndexEquiv P Q e h hP hQ).symm (weylGroup.ofIdx Q (e i)) =
      weylGroup.ofIdx P i := by
  rw [← weylGroupEquivOfIndexEquiv_ofIdx P Q e h hP hQ, MulEquiv.symm_apply_apply]

end IndexEquiv

variable {ι R S M N M' N' : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  (P : RootPairing ι R M N) (Q : RootPairing ι S M' N')
  (h : P.reflectionPerm = Q.reflectionPerm)
  (hP : Function.Injective P.weylGroupToPerm)
  (hQ : Function.Injective Q.weylGroupToPerm)

include h in
/-- Equal reflection permutations correspond under the identity bijection of root indices. -/
private lemma refl_reflectionPerm (i j : ι) :
    _root_.Equiv.refl ι (P.reflectionPerm i j) =
      Q.reflectionPerm (_root_.Equiv.refl ι i) (_root_.Equiv.refl ι j) := by
  simp [h]

/-- Root pairings with the same reflection permutations and faithful Weyl actions on
root indices have canonically isomorphic Weyl groups. -/
def weylGroupEquivOfReflectionPermEq : P.weylGroup ≃* Q.weylGroup :=
  weylGroupEquivOfIndexEquiv P Q (.refl ι) (refl_reflectionPerm P Q h) hP hQ

/-- The reflection-permutation comparison preserves the entire action on root indices.
Use this with `rw`; simplification unfolds `weylGroupToPerm` to `indexEquiv`. -/
theorem weylGroupToPerm_weylGroupEquivOfReflectionPermEq (w : P.weylGroup) :
    Q.weylGroupToPerm (weylGroupEquivOfReflectionPermEq P Q h hP hQ w) =
      P.weylGroupToPerm w := by
  rw [weylGroupEquivOfReflectionPermEq, weylGroupToPerm_weylGroupEquivOfIndexEquiv]
  ext i
  simp only [Equiv.permCongr_apply, Equiv.refl_symm, Equiv.refl_apply]

/-- The reflection-permutation comparison sends an indexed reflection to the
reflection with the same root index. -/
@[simp]
theorem weylGroupEquivOfReflectionPermEq_ofIdx (i : ι) :
    weylGroupEquivOfReflectionPermEq P Q h hP hQ (weylGroup.ofIdx P i) =
      weylGroup.ofIdx Q i := by
  rw [weylGroupEquivOfReflectionPermEq, weylGroupEquivOfIndexEquiv_ofIdx, Equiv.refl_apply]

/-- The inverse comparison also preserves indexed reflections. -/
@[simp]
theorem weylGroupEquivOfReflectionPermEq_symm_ofIdx (i : ι) :
    (weylGroupEquivOfReflectionPermEq P Q h hP hQ).symm (weylGroup.ofIdx Q i) =
      weylGroup.ofIdx P i := by
  rw [← weylGroupEquivOfReflectionPermEq_ofIdx P Q h hP hQ,
    MulEquiv.symm_apply_apply]

end

end RootPairing
