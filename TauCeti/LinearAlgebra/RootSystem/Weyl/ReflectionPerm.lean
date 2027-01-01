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
root index type the bijection can be the identity `Equiv.refl _`; the condition is then that the
reflection permutations agree. This comparison does not require an equivalence of weight lattices:
it applies, for example, to the full coordinate-difference (GLₙ) datum and the adjoint datum of
type A, whose character lattices have different ranks.

The construction compares the ranges of Mathlib's `RootPairing.weylGroupToPerm`. They correspond
under the bijection also without faithfulness (`RootPairing.map_range_weylGroupToPerm`). The
resulting equivalence preserves the root-index action and each indexed reflection, and it is
compatible with identities, inverses and composites of the bijections. For the identity,
`Equiv.refl_permCongr` says that conjugation by `Equiv.refl _` does not change a permutation.
-/

public section

/-- Conjugating a permutation by the identity bijection does not change it. Mathlib's
`Equiv.permCongr_refl` is about conjugating the identity permutation by any bijection.

Not a `simp` lemma: for a permutation of one type, `simp` already rewrites `Equiv.permCongr` to a
conjugate in the permutation group, by `Equiv.permCongr_eq_mul`. -/
theorem Equiv.refl_permCongr {α : Type*} (p : Equiv.Perm α) : (Equiv.refl α).permCongr p = p := by
  ext
  simp

namespace RootPairing

noncomputable section

variable {ι ι₂ R S M N M' N' : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  (P : RootPairing ι R M N) (Q : RootPairing ι₂ S M' N') (e : ι ≃ ι₂)
  (h : ∀ i j, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j))
  (hP : Function.Injective P.weylGroupToPerm)
  (hQ : Function.Injective Q.weylGroupToPerm)

include h in
/-- **A bijection `e` of root indices carrying reflection permutations to reflection permutations
conjugates the permutations induced by one Weyl group into those induced by the other.** Neither
Weyl group is assumed to act faithfully on the root indices, and the index types may be infinite. -/
theorem map_range_weylGroupToPerm :
    P.weylGroupToPerm.range.map (e.permCongrHom : _root_.Equiv.Perm ι →* _root_.Equiv.Perm ι₂) =
      Q.weylGroupToPerm.range := by
  rw [MonoidHom.map_range, range_weylGroupToPerm, ← e.surjective.range_comp Q.reflectionPerm]
  -- `P.weylGroupToPerm` is by definition the restriction of `Equiv.indexHom P` to the Weyl group,
  -- and a composite with a restriction is by definition the restriction of the composite.
  exact range_domRestrict_weylGroup
    (f := (e.permCongrHom : _root_.Equiv.Perm ι →* _root_.Equiv.Perm ι₂).comp (Equiv.indexHom P))
    fun i ↦ _root_.Equiv.ext fun j ↦ by simp [Equiv.permCongr_apply, h]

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

/-- The comparison of a Weyl group acting faithfully on root indices with itself along the identity
is the identity. -/
@[simp]
theorem weylGroupEquivOfIndexEquiv_refl :
    weylGroupEquivOfIndexEquiv P P (.refl ι)
        (fun i j ↦ by
          rw [_root_.Equiv.refl_apply, _root_.Equiv.refl_apply, _root_.Equiv.refl_apply]) hP hP =
      MulEquiv.refl P.weylGroup :=
  MulEquiv.ext fun w ↦ hP <| by
    rw [weylGroupToPerm_weylGroupEquivOfIndexEquiv, Equiv.refl_permCongr, MulEquiv.refl_apply]

/-- The inverse of the comparison along a bijection of root indices is the comparison along the
inverse bijection. Not a `simp` lemma: the inverse on reflections is computed by
`RootPairing.weylGroupEquivOfIndexEquiv_symm_ofIdx`. -/
theorem weylGroupEquivOfIndexEquiv_symm :
    (weylGroupEquivOfIndexEquiv P Q e h hP hQ).symm =
      weylGroupEquivOfIndexEquiv Q P e.symm (fun i j ↦ by simp [_root_.Equiv.symm_apply_eq, h])
        hQ hP := by
  refine MulEquiv.ext fun w ↦ (MulEquiv.symm_apply_eq _).mpr (hQ ?_)
  rw [weylGroupToPerm_weylGroupEquivOfIndexEquiv, weylGroupToPerm_weylGroupEquivOfIndexEquiv,
    ← Equiv.permCongr_symm, Equiv.apply_symm_apply]

/-- The comparisons along two bijections of root indices compose to the comparison along the
composite bijection, if all three Weyl groups act faithfully on root indices. -/
@[simp]
theorem weylGroupEquivOfIndexEquiv_trans {ι₃ T M'' N'' : Type*} [CommRing T] [AddCommGroup M'']
    [Module T M''] [AddCommGroup N''] [Module T N''] (S' : RootPairing ι₃ T M'' N'') (e' : ι₂ ≃ ι₃)
    (h' : ∀ i j, e' (Q.reflectionPerm i j) = S'.reflectionPerm (e' i) (e' j))
    (hS' : Function.Injective S'.weylGroupToPerm) :
    (weylGroupEquivOfIndexEquiv P Q e h hP hQ).trans
        (weylGroupEquivOfIndexEquiv Q S' e' h' hQ hS') =
      weylGroupEquivOfIndexEquiv P S' (e.trans e')
        (fun i j ↦ by simp only [_root_.Equiv.trans_apply, h, h']) hP hS' := by
  refine MulEquiv.ext fun w ↦ hS' ?_
  rw [MulEquiv.trans_apply, weylGroupToPerm_weylGroupEquivOfIndexEquiv,
    weylGroupToPerm_weylGroupEquivOfIndexEquiv, weylGroupToPerm_weylGroupEquivOfIndexEquiv]
  ext
  simp [Equiv.permCongr_apply]

/-- The inverse comparison along a bijection of root indices sends an indexed reflection to the
reflection with the corresponding root index. -/
@[simp]
theorem weylGroupEquivOfIndexEquiv_symm_ofIdx (j : ι₂) :
    (weylGroupEquivOfIndexEquiv P Q e h hP hQ).symm (weylGroup.ofIdx Q j) =
      weylGroup.ofIdx P (e.symm j) := by
  rw [weylGroupEquivOfIndexEquiv_symm, weylGroupEquivOfIndexEquiv_ofIdx]

end

end RootPairing
