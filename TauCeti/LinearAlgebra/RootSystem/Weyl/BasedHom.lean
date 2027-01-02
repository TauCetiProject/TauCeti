/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.WeightAction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases

/-!
# The based part of a morphism of root data

Let `f : P → Q` be a morphism of root data, and let `b` and `c` be bases of `P` and `Q`. The
morphism matches the roots of `P` with those of `Q`, but it need not carry the simple roots of `b`
to those of `c`. The Weyl group of `Q` permutes the bases of `Q` simply transitively, so exactly one
morphism of the form `w ∘ f`, with `w` in this Weyl group, matches the bases. This is the *based
part* `f.basedPart b c` of `f`.

The based part is functorial. It follows that the based part of a morphism which intertwines
automorphisms `g` of `P` and `g'` of `Q` intertwines the based parts
`RootPairing.Base.basedPart` of these automorphisms. In this way, a morphism between the root data
of maximal tori of two reductive groups, which need not match any bases, gives a Galois equivariant
morphism of based root data.

The image of the coweight map does not change on passing to the based part, so neither does its
cokernel. For the dual groups this cokernel is the character group of a kernel.

## Main definitions

* `RootPairing.Hom.basedPart`: the morphism which matches two bases and agrees with a given one up
  to the Weyl group.

## Main results

* `RootPairing.Hom.exists_weylGroup_comp_eq`: a morphism of root pairings intertwines each element
  of the Weyl group of the source with an element of the Weyl group of the target.
* `RootPairing.Hom.basedPart_eq_iff`: the characterization of the based part.
* `RootPairing.Hom.basedPart_eq_basedPart_iff`: two morphisms have the same based part exactly when
  they agree up to the Weyl group.
* `RootPairing.Hom.basedPart_comp`: the based part is functorial.
* `RootPairing.Hom.basedPart_toHom`: for an automorphism and one base, it is the based part as an
  automorphism.
* `RootPairing.Hom.basedPart_toHom_comp_basedPart_iff`: the based part of a morphism is equivariant
  for the based parts of two automorphisms exactly when the morphism is equivariant for these
  automorphisms up to the Weyl group.
* `RootPairing.Hom.range_coweightMap_basedPart`: the image of the coweight map.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, §6.
-/

public section

namespace RootPairing.Hom

section CommRing

variable {ι R M N ι₂ M₂ N₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}

/-- A morphism of root pairings intertwines the reflection in a root with the reflection in its
image. -/
theorem reflection_toHom_comp (f : P.Hom Q) (i : ι) :
    (Equiv.reflection Q (f.indexEquiv i)).toHom.comp f =
      f.comp (Equiv.reflection P i).toHom :=
  weightMap_injective <| LinearMap.ext fun x ↦ (f.weightMap_reflection i x).symm

/-- **Morphisms of root pairings and Weyl groups.** For every element `w` of the Weyl group of the
source there is an element `w'` of the Weyl group of the target with `w' ∘ f = f ∘ w`. -/
theorem exists_weylGroup_comp_eq (f : P.Hom Q) {w : P.Aut} (hw : w ∈ P.weylGroup) :
    ∃ w' ∈ Q.weylGroup, w'.toHom.comp f = f.comp w.toHom := by
  induction hw using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, Subgroup.subset_closure ⟨f.indexEquiv i, rfl⟩, f.reflection_toHom_comp i⟩
  | one => exact ⟨1, one_mem _, by simp [Equiv.one_eq_id]⟩
  | mul v w _ _ hv hw =>
    obtain ⟨v', hv', hv⟩ := hv
    obtain ⟨w', hw', hw⟩ := hw
    refine ⟨v' * w', mul_mem hv' hw', ?_⟩
    rw [Equiv.mul_eq_comp, Equiv.mul_eq_comp, Equiv.toHom_comp, Equiv.toHom_comp, comp_assoc, hw,
      ← comp_assoc, hv, comp_assoc]
  | inv w _ h =>
    obtain ⟨w', hw', h⟩ := h
    exact ⟨w'⁻¹, inv_mem hw', (Equiv.comp_symm_toHom_of_toHom_comp h).symm⟩

end CommRing

section RootDatum

variable {ι X Y ι₂ X₂ Y₂ ι₃ X₃ Y₃ : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X₂]
  [AddCommGroup Y₂] [AddCommGroup X₃] [AddCommGroup Y₃] {P : RootDatum ι X Y}
  {Q : RootDatum ι₂ X₂ Y₂} {S : RootDatum ι₃ X₃ Y₃}
  [Finite ι₂] (f : P.Hom Q) (b : P.Base) (c : Q.Base)

/-- Exactly one element of the Weyl group of the target moves a morphism of root data to one which
maps the simple roots of `b` to simple roots of `c`. -/
private theorem existsUnique_weylGroup_indexEquiv_mem_support :
    ∃! w : Q.weylGroup, ∀ i ∈ b.support,
      ((w : Q.Aut).toHom.comp f).indexEquiv i ∈ c.support := by
  classical
  have := c.isReduced
  have : Finite ι := .of_equiv _ f.indexEquiv.symm
  let b' : Q.Base := b.mapOfPairingIn f.indexEquiv fun i j ↦ f.pairingIn_indexEquiv ℤ i j
  have h (w : Q.weylGroup) : b'.map (w : Q.Aut) = c ↔
      ∀ i ∈ b.support, ((w : Q.Aut).toHom.comp f).indexEquiv i ∈ c.support := by
    refine ⟨fun h i hi ↦ ?_, fun h ↦ Base.ext ?_⟩
    · rw [← h, Base.support_map_eq]
      exact Finset.mem_image_of_mem _ (by simpa [b'] using hi)
    · ext j
      obtain ⟨i, rfl⟩ := ((w : Q.Aut).toHom.comp f).indexEquiv.surjective j
      rw [mem_support_indexEquiv_iff _ h, Base.support_map_eq]
      simp [b']
  simpa only [h] using b'.existsUnique_map_eq c

/-- **The based part** of a morphism `f` of root data, for bases `b` and `c` of the source and the
target: the morphism which maps the simple roots of `b` to those of `c` and agrees with `f` up to
the Weyl group of the target. -/
noncomputable def basedPart : P.Hom Q :=
  ((f.existsUnique_weylGroup_indexEquiv_mem_support b c).choose : Q.Aut).toHom.comp f

/-- The based part maps simple roots to simple roots. -/
theorem indexEquiv_basedPart_mem_support {i : ι} (hi : i ∈ b.support) :
    (f.basedPart b c).indexEquiv i ∈ c.support :=
  (f.existsUnique_weylGroup_indexEquiv_mem_support b c).choose_spec.1 i hi

/-- The based part of `f` is `w ∘ f` for some element `w` of the Weyl group of the target. -/
theorem exists_weylGroup_comp_eq_basedPart :
    ∃ w ∈ Q.weylGroup, w.toHom.comp f = f.basedPart b c :=
  ⟨_, SetLike.coe_mem _, rfl⟩

variable {f b c}

/-- **The based part of `f` is the only morphism of the form `w ∘ f`**, with `w` in the Weyl group
of the target, which maps simple roots to simple roots. -/
theorem basedPart_eq_iff {g : P.Hom Q} (hg : ∀ i ∈ b.support, g.indexEquiv i ∈ c.support) :
    f.basedPart b c = g ↔ ∃ w ∈ Q.weylGroup, w.toHom.comp f = g := by
  refine ⟨fun h ↦ h ▸ f.exists_weylGroup_comp_eq_basedPart b c, ?_⟩
  rintro ⟨w, hw, rfl⟩
  rw [basedPart, ← (f.existsUnique_weylGroup_indexEquiv_mem_support b c).choose_spec.2 ⟨w, hw⟩ hg]

/-- A morphism which maps simple roots to simple roots is its own based part. -/
theorem basedPart_eq_self (hf : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support) :
    f.basedPart b c = f :=
  (basedPart_eq_iff hf).mpr ⟨1, one_mem _, by simp [Equiv.one_eq_id]⟩

variable (f b c)

/-- Taking the based part twice is the same as taking it once. -/
@[simp]
theorem basedPart_basedPart : (f.basedPart b c).basedPart b c = f.basedPart b c :=
  basedPart_eq_self fun _ ↦ f.indexEquiv_basedPart_mem_support b c

/-- The based part of the identity is the identity. -/
@[simp]
theorem basedPart_id (c : Q.Base) : (Hom.id Q).basedPart c c = .id Q :=
  basedPart_eq_self fun _ hi ↦ hi

variable {f} in
/-- **Two morphisms have the same based part exactly when they agree up to the Weyl group** of the
target. -/
theorem basedPart_eq_basedPart_iff {g : P.Hom Q} :
    f.basedPart b c = g.basedPart b c ↔ ∃ w ∈ Q.weylGroup, w.toHom.comp f = g := by
  obtain ⟨v, hv, h⟩ := g.exists_weylGroup_comp_eq_basedPart b c
  rw [basedPart_eq_iff fun _ ↦ g.indexEquiv_basedPart_mem_support b c, ← h]
  refine ⟨fun ⟨w, hw, hwf⟩ ↦ ⟨v⁻¹ * w, mul_mem (inv_mem hv) hw, ?_⟩, fun ⟨w, hw, hwf⟩ ↦
    ⟨v * w, mul_mem hv hw, by rw [← hwf, Equiv.mul_eq_comp, Equiv.toHom_comp, comp_assoc]⟩⟩
  rw [Equiv.mul_eq_comp, Equiv.toHom_comp, comp_assoc, hwf, ← comp_assoc, ← Equiv.toHom_comp,
    ← Equiv.mul_eq_comp, inv_mul_cancel, Equiv.one_eq_id]
  exact comp_id P Q g

/-- **The based part does not change on composing with the Weyl group of the target.** -/
theorem basedPart_weylGroup_comp {w : Q.Aut} (hw : w ∈ Q.weylGroup) :
    (w.toHom.comp f).basedPart b c = f.basedPart b c :=
  ((basedPart_eq_basedPart_iff b c).mpr ⟨w, hw, rfl⟩).symm

/-- **The based part does not change on composing with the Weyl group of the source.** -/
theorem basedPart_comp_weylGroup {w : P.Aut} (hw : w ∈ P.weylGroup) :
    (f.comp w.toHom).basedPart b c = f.basedPart b c := by
  obtain ⟨w', hw', h⟩ := f.exists_weylGroup_comp_eq hw
  rw [← h, basedPart_weylGroup_comp _ _ _ hw']

/-- **The based part is functorial.** -/
theorem basedPart_comp [Finite ι₃] (g : Q.Hom S) (d : S.Base) :
    (g.comp f).basedPart b d = (g.basedPart c d).comp (f.basedPart b c) := by
  obtain ⟨v, hv, hf⟩ := f.exists_weylGroup_comp_eq_basedPart b c
  obtain ⟨w, hw, hg⟩ := g.exists_weylGroup_comp_eq_basedPart c d
  obtain ⟨v', hv', h⟩ := g.exists_weylGroup_comp_eq hv
  refine (basedPart_eq_iff fun i hi ↦ ?_).mpr ⟨w * v', mul_mem hw hv', ?_⟩
  · rw [comp_indexEquiv_apply]
    exact g.indexEquiv_basedPart_mem_support c d (f.indexEquiv_basedPart_mem_support b c hi)
  · rw [← hf, ← hg, Equiv.mul_eq_comp, Equiv.toHom_comp, comp_assoc, ← comp_assoc v'.toHom, h,
      comp_assoc, comp_assoc]

/-- The based part of an automorphism, as a morphism, for one base `c` is its based part
`RootPairing.Base.basedPart` as an automorphism. -/
@[simp]
theorem basedPart_toHom [Q.IsReduced] (g : Q.Aut) :
    g.toHom.basedPart c c = (c.basedPart g : Q.Aut).toHom := by
  obtain ⟨w, hw, h⟩ := c.exists_weylGroup_mul_eq_basedPart g
  refine (basedPart_eq_iff (Base.mem_basedAut_iff_forall_mem_support.mp
    (c.basedPart g).property)).mpr ⟨w, hw, ?_⟩
  rw [← h, Equiv.mul_eq_comp, Equiv.toHom_comp]

variable {f} in
/-- **Equivariance of the based part.** The based part of `f` intertwines the based parts of an
automorphism `g` of the source and an automorphism `g'` of the target exactly when `f` intertwines
`g` and `g'` up to the Weyl group of the target. -/
theorem basedPart_toHom_comp_basedPart_iff [Finite ι] [P.IsReduced] [Q.IsReduced] {g : P.Aut}
    {g' : Q.Aut} :
    (c.basedPart g' : Q.Aut).toHom.comp (f.basedPart b c) =
        (f.basedPart b c).comp (b.basedPart g : P.Aut).toHom ↔
      ∃ w ∈ Q.weylGroup, w.toHom.comp (g'.toHom.comp f) = f.comp g.toHom := by
  rw [← basedPart_toHom, ← basedPart_toHom, ← basedPart_comp, ← basedPart_comp,
    basedPart_eq_basedPart_iff]

/-- The based part is injective on weights exactly when the morphism is. -/
@[simp]
theorem weightMap_basedPart_injective_iff :
    Function.Injective (f.basedPart b c).weightMap ↔ Function.Injective f.weightMap := by
  obtain ⟨w, -, h⟩ := f.exists_weylGroup_comp_eq_basedPart b c
  have hw : ⇑(w.toHom.comp f).weightMap = w.weightMap ∘ f.weightMap := by ext; simp
  rw [← h, hw, w.bijective_weightMap.injective.of_comp_iff]

/-- The based part is injective on coweights exactly when the morphism is. -/
@[simp]
theorem coweightMap_basedPart_injective_iff :
    Function.Injective (f.basedPart b c).coweightMap ↔ Function.Injective f.coweightMap := by
  obtain ⟨w, -, h⟩ := f.exists_weylGroup_comp_eq_basedPart b c
  have hw : ⇑(w.toHom.comp f).coweightMap = f.coweightMap ∘ w.coweightMap := by ext; simp
  rw [← h, hw, Function.Injective.of_comp_iff' _ w.bijective_coweightMap]

/-- **The based part has the same image on coweights as the morphism.** -/
@[simp]
theorem range_coweightMap_basedPart :
    (f.basedPart b c).coweightMap.range = f.coweightMap.range := by
  obtain ⟨w, -, h⟩ := f.exists_weylGroup_comp_eq_basedPart b c
  have hw : (w.toHom.comp f).coweightMap = f.coweightMap ∘ₗ w.coweightMap := by ext; simp
  rw [← h, hw, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr w.bijective_coweightMap.surjective)]

end RootDatum

end RootPairing.Hom
