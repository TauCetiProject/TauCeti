/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Comparing Weyl groups along a map of weight spaces

Let `P` be a root pairing over `R` on `M` and `N`, and `Q` a root pairing over `S` on `M'` and `N'`,
with the same indices of roots. Let `f : M → M'` be an injective map that intertwines the
reflections, `f (sᵢ x) = sᵢ (f x)`, and whose image spans `M'` over `S`. Then the Weyl groups of `P`
and `Q` are isomorphic (`RootPairing.weylGroupEquivOfInjective`): the reflection in a root goes to
the reflection in the root with the same index, and `f (w x) = w (f x)`.

The map `f` need not be additive, and no relation between `R` and `S` is assumed. The spanning
condition makes an element of the Weyl group of `Q` determined by its action on the image of `f`;
injectivity does the same for `P`. The examples are the extensions of scalars, where `f` is
`x ↦ 1 ⊗ x` or the entrywise algebra map.

`RootPairing.weylGroupEquivOfReflectionPermEq` is another comparison, for Weyl groups that act
faithfully on the indices of the roots.

Along a morphism of root pairings, whose weight map need be neither injective nor surjective, each
element of one Weyl group still has a counterpart in the other Weyl group that acts compatibly.

## Main definitions

* `RootPairing.weylGroupEquivOfInjective`: the isomorphism `P.weylGroup ≃* Q.weylGroup`.

## Main results

* `RootPairing.weylGroupEquivOfInjective_smul`: `w (f x) = f (w x)`.
* `RootPairing.weylGroupToPerm_weylGroupEquivOfInjective`: if `f` sends each root of `P` to the
  root of `Q` with the same index, the isomorphism preserves the permutation of the indices of the
  roots.
* `RootPairing.exists_weylGroup_forall_rel_smul`: a relation between weights which is preserved by
  corresponding reflections is preserved by corresponding elements of the Weyl groups.
* `RootPairing.Hom.exists_weylGroup_smul_weightMap` and
  `RootPairing.Hom.exists_weylGroup_weightMap_smul`: for a morphism of root pairings, each element
  of the Weyl group of the source, respectively of the target, has such a counterpart.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

open Set

namespace RootPairing

variable {ι R S M N M' N' : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']

/-- **Transport of a relation along corresponding reflections.** Let `r` be a relation between the
weights of `P` and those of `Q`. Suppose that for every root of `P` there is a root of `Q` such that
the two reflections preserve `r`. Then for every element `w` of the Weyl group of `P` there is an
element `v` of the Weyl group of `Q` such that `w` and `v` preserve `r`. -/
theorem exists_weylGroup_forall_rel_smul {ι' : Type*} {P : RootPairing ι R M N}
    {Q : RootPairing ι' S M' N'} {r : M → M' → Prop}
    (hr : ∀ i, ∃ j, ∀ x y, r x y → r (P.reflection i x) (Q.reflection j y)) (w : P.weylGroup) :
    ∃ v : Q.weylGroup, ∀ x y, r x y → r (w • x) (v • y) := by
  obtain ⟨w, hw⟩ := w
  induction hw using weylGroup.induction with
  | mem i =>
    obtain ⟨j, hj⟩ := hr i
    refine ⟨weylGroup.ofIdx Q j, fun x y hxy ↦ ?_⟩
    simpa only [weylGroup.mk_reflection_eq_ofIdx, weylGroup.ofIdx_smul, Equiv.reflection_smul] using
      hj x y hxy
  | one => exact ⟨1, fun x y hxy ↦ by simpa using hxy⟩
  | mul w₁ w₂ hw₁ hw₂ ih₁ ih₂ =>
    obtain ⟨v₁, hv₁⟩ := ih₁
    obtain ⟨v₂, hv₂⟩ := ih₂
    refine ⟨v₁ * v₂, fun x y hxy ↦ ?_⟩
    rw [← Submonoid.mk_mul_mk _ _ _ hw₁ hw₂, mul_smul, mul_smul]
    exact hv₁ _ _ (hv₂ _ _ hxy)

namespace Hom

variable {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} (f : P.Hom Q)

/-- For every element `w` of the Weyl group of the source of a morphism of root pairings there is an
element `v` of the Weyl group of the target such that the weight map intertwines `w` and `v`. For
the actions on coweights, apply `RootPairing.Hom.exists_weylGroup_weightMap_smul` to `f.flip`. -/
theorem exists_weylGroup_smul_weightMap (w : P.weylGroup) :
    ∃ v : Q.weylGroup, ∀ x, v • f.weightMap x = f.weightMap (w • x) :=
  (exists_weylGroup_forall_rel_smul (Q := Q) (r := fun x y ↦ f.weightMap x = y) (fun i ↦
    ⟨f.indexEquiv i, by rintro x _ rfl; exact f.weightMap_reflection i x⟩) w).imp
      fun _ h x ↦ (h x _ rfl).symm

/-- For every element `v` of the Weyl group of the target of a morphism of root pairings there is an
element `w` of the Weyl group of the source such that the weight map intertwines `w` and `v`. For
the actions on coweights, apply `RootPairing.Hom.exists_weylGroup_smul_weightMap` to `f.flip`. -/
theorem exists_weylGroup_weightMap_smul (v : Q.weylGroup) :
    ∃ w : P.weylGroup, ∀ x, f.weightMap (w • x) = v • f.weightMap x :=
  (exists_weylGroup_forall_rel_smul (Q := P) (r := fun y x ↦ f.weightMap x = y) (fun j ↦
    ⟨f.indexEquiv.symm j, by
      rintro _ x rfl
      rw [f.weightMap_reflection, _root_.Equiv.apply_symm_apply]⟩) v).imp fun _ h x ↦ h _ x rfl

end Hom

variable (P : RootPairing ι R M N) (Q : RootPairing ι S M' N') (f : M → M')
  (hinj : Function.Injective f) (hspan : Submodule.span S (range f) = ⊤)
  (hf : ∀ i x, f (P.reflection i x) = Q.reflection i (f x))

include hf in
private theorem exists_weylGroup_smul_apply (w : P.weylGroup) :
    ∃ v : Q.weylGroup, ∀ x, v • f x = f (w • x) := by
  exact (exists_weylGroup_forall_rel_smul (Q := Q) (r := fun x y ↦ f x = y)
    (fun i ↦ ⟨i, by rintro x _ rfl; exact hf i x⟩) w).imp fun _ h x ↦ (h x _ rfl).symm

private noncomputable def weylGroupHomOfSpan : P.weylGroup →* Q.weylGroup :=
  MonoidHom.mk' (fun w ↦ (exists_weylGroup_smul_apply P Q f hf w).choose) fun w₁ w₂ ↦
    weylGroup.ext_of_span_eq_top hspan <| forall_mem_range.mpr fun x ↦ by
      rw [(exists_weylGroup_smul_apply P Q f hf (w₁ * w₂)).choose_spec, mul_smul,
        mul_smul (exists_weylGroup_smul_apply P Q f hf w₁).choose,
        (exists_weylGroup_smul_apply P Q f hf w₂).choose_spec,
        (exists_weylGroup_smul_apply P Q f hf w₁).choose_spec]

private theorem weylGroupHomOfSpan_smul (w : P.weylGroup) (x : M) :
    weylGroupHomOfSpan P Q f hspan hf w • f x = f (w • x) :=
  (exists_weylGroup_smul_apply P Q f hf w).choose_spec x

private theorem weylGroupHomOfSpan_ofIdx (i : ι) :
    weylGroupHomOfSpan P Q f hspan hf (weylGroup.ofIdx P i) = weylGroup.ofIdx Q i :=
  weylGroup.ext_of_span_eq_top hspan <| forall_mem_range.mpr fun x ↦ by
    simp only [weylGroupHomOfSpan_smul, weylGroup.ofIdx_smul, Equiv.reflection_smul, hf]

include hinj in
private theorem weylGroupHomOfSpan_bijective :
    Function.Bijective (weylGroupHomOfSpan P Q f hspan hf) := by
  refine ⟨fun v w h ↦ weylGroup.ext fun x ↦ hinj ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · rw [← weylGroupHomOfSpan_smul P Q f hspan hf, h, weylGroupHomOfSpan_smul]
  · induction hv using weylGroup.induction with
    | mem i =>
      exact ⟨weylGroup.ofIdx P i, by
        rw [weylGroupHomOfSpan_ofIdx, weylGroup.mk_reflection_eq_ofIdx]⟩
    | one => exact ⟨1, map_one _⟩
    | mul v₁ v₂ hv₁ hv₂ ih₁ ih₂ =>
      obtain ⟨w₁, hw₁⟩ := ih₁
      obtain ⟨w₂, hw₂⟩ := ih₂
      exact ⟨w₁ * w₂, by rw [map_mul, hw₁, hw₂, Submonoid.mk_mul_mk]⟩

/-- **Weyl groups compared along a map of weight spaces.** Let `f : M → M'` be an injective map
between the weight spaces of `P` and `Q` that intertwines the reflections with the same index, and
whose image spans `M'`. Then the Weyl groups are isomorphic, with the reflection in a root sent to
the reflection in the root with the same index (`RootPairing.weylGroupEquivOfInjective_ofIdx`) and
`w (f x) = f (w x)` (`RootPairing.weylGroupEquivOfInjective_smul`). -/
noncomputable def weylGroupEquivOfInjective : P.weylGroup ≃* Q.weylGroup :=
  MulEquiv.ofBijective (weylGroupHomOfSpan P Q f hspan hf)
    (weylGroupHomOfSpan_bijective P Q f hinj hspan hf)

/-- The comparison of Weyl groups intertwines the actions on the weight spaces. -/
@[simp]
theorem weylGroupEquivOfInjective_smul (w : P.weylGroup) (x : M) :
    weylGroupEquivOfInjective P Q f hinj hspan hf w • f x = f (w • x) :=
  weylGroupHomOfSpan_smul P Q f hspan hf w x

/-- The inverse comparison of Weyl groups intertwines the actions on the weight spaces. -/
theorem weylGroupEquivOfInjective_symm_smul (v : Q.weylGroup) (x : M) :
    f ((weylGroupEquivOfInjective P Q f hinj hspan hf).symm v • x) = v • f x := by
  rw [← weylGroupEquivOfInjective_smul P Q f hinj hspan hf, MulEquiv.apply_symm_apply]

/-- The comparison of Weyl groups sends the reflection in a root to the reflection in the root with
the same index. -/
@[simp]
theorem weylGroupEquivOfInjective_ofIdx (i : ι) :
    weylGroupEquivOfInjective P Q f hinj hspan hf (weylGroup.ofIdx P i) = weylGroup.ofIdx Q i :=
  weylGroupHomOfSpan_ofIdx P Q f hspan hf i

/-- The inverse comparison sends the reflection in a root to the reflection in the root with the
same index. -/
@[simp]
theorem weylGroupEquivOfInjective_symm_ofIdx (i : ι) :
    (weylGroupEquivOfInjective P Q f hinj hspan hf).symm (weylGroup.ofIdx Q i) =
      weylGroup.ofIdx P i := by
  rw [MulEquiv.symm_apply_eq, weylGroupEquivOfInjective_ofIdx]

/-- If `f` sends each root of `P` to the root of `Q` with the same index, the comparison of Weyl
groups preserves the permutation of the indices. Use this with `rw`: `simp` rewrites
`weylGroupToPerm` to `indexEquiv`. -/
theorem weylGroupToPerm_weylGroupEquivOfInjective (hroot : ∀ i, f (P.root i) = Q.root i)
    (w : P.weylGroup) :
    Q.weylGroupToPerm (weylGroupEquivOfInjective P Q f hinj hspan hf w) = P.weylGroupToPerm w := by
  ext i
  apply Q.root.injective
  rw [← weylGroup_apply_root, ← hroot, weylGroupEquivOfInjective_smul, weylGroup_apply_root, hroot]

end RootPairing
