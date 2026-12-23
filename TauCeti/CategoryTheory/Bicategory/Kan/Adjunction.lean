/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.Kan.IsKan
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.Tactic.TFAE
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Detecting left adjoints by right Kan lifts

Let `f : a ⟶ b` be a 1-morphism of a bicategory, and let `t` be a right Kan lift of `𝟙 b` along
`f`. Its lift `t.lift : b ⟶ a` is the only candidate for a right adjoint of `f`, and `t.counit` is
the candidate for the counit. This file gives criteria for `f` to be a left adjoint.

* `RightLift.IsKan.isLeftAdjoint_tfae`: it suffices that the 2-morphisms `𝟙 a ⟶ f ≫ t.lift` map
  onto the 2-morphisms `𝟙 a ≫ f ⟶ f ≫ 𝟙 b`, or only that the canonical 2-isomorphism is in the
  image.
* `RightLift.IsKan.isLeftAdjoint_tfae_desc`: if `s` is a right Kan lift of `f ≫ 𝟙 b` along `f`, it
  is equivalent that the comparison `f ≫ t.lift ⟶ s.lift` is an isomorphism, or that it is
  bijective on 2-morphisms out of `𝟙 a`.
* `RightLift.IsKan.isLeftAdjoint_iff_forall_comp`: it can be tested on the composites `l i ≫ f`,
  for left adjoints `l i` whose right adjoints jointly reflect isomorphisms.

The file also shows that a right adjoint is an absolute right Kan lift of the identity
(`Adjunction.isAbsoluteRightKanLift`), and that every right Kan lift of the identity along a left
adjoint is absolute (`RightLift.IsKan.isAbsKan`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Appendix D.2
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- For an adjunction `f ⊣ g`, `g` is an absolute right Kan lift of the identity along `f`.
The counit of this Kan lift is the counit of the adjunction. -/
def Adjunction.isAbsoluteRightKanLift {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (RightLift.mk g adj.counit).IsAbsKan := fun {x} h ↦
  have key {k : x ⟶ a} (τ : k ⟶ h ≫ g) :
      τ ▷ f ≫ (α_ h g f).hom ≫ h ◁ adj.counit = adj.homEquiv₂.symm τ ≫ (ρ_ h).inv := by
    simp [homEquiv₂_symm_apply]
  .mk
    (fun s ↦ RightLift.homMk (adj.homEquiv₂ (s.counit ≫ (ρ_ h).hom)) <| by
      refine (key _).trans ?_
      rw [Equiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    (fun s τ ↦ by
      ext
      rw [RightLift.homMk_left, ← Equiv.symm_apply_eq]
      exact (Iso.comp_inv_eq _).1 ((key _).symm.trans (RightLift.w τ)))

namespace RightLift

/-- A right lift is a Kan lift if and only if its comparison with a given right Kan lift is an
isomorphism. -/
theorem IsKan.nonempty_isKan_iff_isIso_desc {f : a ⟶ b} {g : c ⟶ b} {s : RightLift f g}
    (Hs : s.IsKan) (t : RightLift f g) : Nonempty t.IsKan ↔ IsIso (Hs.desc t) := by
  refine ⟨fun ⟨Ht⟩ ↦ ⟨Ht.desc s, Ht.hom_ext (by simp), Hs.hom_ext (by simp)⟩, fun _ ↦ ⟨?_⟩⟩
  exact Hs.ofIsoKan (CostructuredArrow.isoMk (asIso (Hs.desc t)) (Hs.fac t)).symm

variable {f : a ⟶ b} {t : RightLift f (𝟙 b)}

/-- A right Kan lift of the identity along a left adjoint is absolute. -/
noncomputable def IsKan.isAbsKan [IsLeftAdjoint f] (H : t.IsKan) : t.IsAbsKan :=
  let t' : RightLift f (𝟙 b) := .mk _ (Adjunction.ofIsLeftAdjoint f).counit
  let H' : t'.IsAbsKan := (Adjunction.ofIsLeftAdjoint f).isAbsoluteRightKanLift
  IsAbsKan.ofIsoAbsKan (s := t') H' ((IsAbsKan.isKan (t := t') H').uniqueUpToIso H)

/-- Let `t` be a right Kan lift of the identity along `f`. Then `f` is a left adjoint if and only
if `t.lift` is its right adjoint with counit `t.counit`, if and only if `t` commutes with `f`.
It is enough to test this on 2-morphisms out of the identity of `a`, and there it is enough that
the canonical 2-isomorphism `𝟙 a ≫ f ≅ f ≫ 𝟙 b` has a preimage. -/
theorem IsKan.isLeftAdjoint_tfae (H : t.IsKan) :
    List.TFAE [
      IsLeftAdjoint f,
      ∃ adj : f ⊣ t.lift, adj.counit = t.counit,
      Nonempty (t.whisker f).IsKan,
      Function.Bijective fun η : 𝟙 a ⟶ f ≫ t.lift ↦ η ▷ f ≫ (t.whisker f).counit,
      Function.Surjective fun η : 𝟙 a ⟶ f ≫ t.lift ↦ η ▷ f ≫ (t.whisker f).counit,
      ∃ η : 𝟙 a ⟶ f ≫ t.lift, η ▷ f ≫ (t.whisker f).counit = (λ_ f).hom ≫ (ρ_ f).inv] := by
  tfae_have 1 → 3 := fun _ ↦ ⟨H.isAbsKan f⟩
  tfae_have 3 → 4 := fun ⟨H'⟩ ↦ ⟨fun _ _ h ↦ H'.hom_ext h, fun β ↦ ⟨H'.desc (.mk _ β), H'.fac _⟩⟩
  tfae_have 4 → 5 := fun h ↦ h.surjective
  tfae_have 5 → 6 := fun h ↦ h _
  tfae_have 6 → 2 := fun ⟨η, h⟩ ↦
    ⟨.mkOfLeftTriangle η t.counit (by rw [leftZigzag_eq, ← h, whisker_counit])
      (fun _ _ h ↦ H.hom_ext h), Adjunction.mkOfLeftTriangle_counit ..⟩
  tfae_have 2 → 1 := fun ⟨adj, _⟩ ↦ .mk adj
  tfae_finish

/-- Let `t` and `s` be right Kan lifts of `𝟙 b` and `f ≫ 𝟙 b` along `f`. Then `f` is a left
adjoint if and only if the comparison `f ≫ t.lift ⟶ s.lift` is an isomorphism, and it is enough
that the comparison is bijective, or only surjective, on 2-morphisms out of the identity of `a`. -/
theorem IsKan.isLeftAdjoint_tfae_desc (H : t.IsKan) {s : RightLift f (f ≫ 𝟙 b)} (Hs : s.IsKan) :
    List.TFAE [
      IsLeftAdjoint f,
      IsIso (Hs.desc (t.whisker f)),
      Function.Bijective fun η : 𝟙 a ⟶ f ≫ t.lift ↦ η ≫ Hs.desc (t.whisker f),
      Function.Surjective fun η : 𝟙 a ⟶ f ≫ t.lift ↦ η ≫ Hs.desc (t.whisker f)] := by
  tfae_have 1 ↔ 2 := (H.isLeftAdjoint_tfae.out 1 3).trans (Hs.nonempty_isKan_iff_isIso_desc _)
  tfae_have 2 → 3 := fun _ ↦
    ⟨fun _ _ h ↦ (cancel_mono _).1 h, fun β ↦ ⟨β ≫ inv (Hs.desc (t.whisker f)), by simp⟩⟩
  tfae_have 3 → 4 := fun h ↦ h.surjective
  tfae_have 4 → 1 := fun h ↦ (H.isLeftAdjoint_tfae.out 1 5).2 fun β ↦ by
    obtain ⟨η, hη⟩ := h (Hs.desc (.mk _ β))
    refine ⟨η, ?_⟩
    dsimp only at hη ⊢
    rw [← Hs.fac (t.whisker f), ← comp_whiskerRight_assoc, hη]
    exact Hs.fac (.mk _ β)
  tfae_finish

/-- Pasting the counit `ε` to a right lift is compatible with a morphism `σ` of right lifts. -/
private lemma comp_paste_counit {x : B} {l : x ⟶ a} {r : a ⟶ x} (ε : r ≫ l ⟶ 𝟙 a)
    {g : b ⟶ a} {δ : g ≫ f ⟶ 𝟙 b} {k : a ⟶ a} {δ' : k ≫ f ⟶ f ≫ 𝟙 b} {σ : f ≫ g ⟶ k}
    (h : σ ▷ f ≫ δ' = (α_ f g f).hom ≫ f ◁ δ) :
    (α_ f (g ≫ r) (l ≫ f)).hom ≫
        f ◁ ((α_ (g ≫ r) l f).inv ≫ ((α_ g r l).hom ≫ g ◁ ε ≫ (ρ_ g).hom) ▷ f ≫ δ) =
      ((α_ f g r).inv ≫ σ ▷ r) ▷ (l ≫ f) ≫
        (α_ (k ≫ r) l f).inv ≫ ((α_ k r l).hom ≫ k ◁ ε ≫ (ρ_ k).hom) ▷ f ≫ δ' := by
  calc
    _ = 𝟙 _ ⊗≫ ((f ≫ g) ◁ ε) ▷ f ⊗≫ ((α_ f g f).hom ≫ f ◁ δ) := by bicategory
    _ = 𝟙 _ ⊗≫ ((f ≫ g) ◁ ε ≫ σ ▷ 𝟙 a) ▷ f ⊗≫ δ' := by rw [← h]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Let `t` and `s` be right Kan lifts of `𝟙 b` and `f ≫ 𝟙 b` along `f`, and let `l i ⊣ r i` be
adjunctions such that postcomposition with the `r i` jointly reflects isomorphisms between
endomorphisms of `a`. Then `f` is a left adjoint if and only if each `l i ≫ f` is. -/
theorem IsKan.isLeftAdjoint_iff_forall_comp (H : t.IsKan) {s : RightLift f (f ≫ 𝟙 b)}
    (Hs : s.IsKan) {ι : Type*} {x : ι → B} {l : ∀ i, x i ⟶ a} {r : ∀ i, a ⟶ x i}
    (adj : ∀ i, l i ⊣ r i)
    (hr : JointlyReflectIsomorphisms fun i ↦ postcomp a (r i)) :
    IsLeftAdjoint f ↔ ∀ i, IsLeftAdjoint (l i ≫ f) := by
  refine ⟨fun _ i ↦ .mk ((adj i).comp (.ofIsLeftAdjoint f)), fun h ↦ ?_⟩
  refine (H.isLeftAdjoint_tfae_desc Hs).out 1 2 |>.2 ((hr.isIso_iff _).2 fun i ↦ ?_)
  -- the right Kan lift of `k` along `l i`
  let u {y : B} (k : y ⟶ a) : RightLift (l i) k :=
    .mk (k ≫ r i) ((α_ k (r i) (l i)).hom ≫ k ◁ (adj i).counit ≫ (ρ_ k).hom)
  let Hu {y : B} (k : y ⟶ a) : (u k).IsKan :=
    (((adj i).isAbsoluteRightKanLift k).ofIso (Iso.refl _) (ρ_ k)).ofIsoKan <|
      CostructuredArrow.isoMk (Iso.refl _) <| by
        simp only [ofIso_lift, whisker_lift, Iso.refl_hom, postcomp_map, id_whiskerRight,
          ofIso_counit, Iso.refl_inv, whiskerLeft_id, whisker_counit, Category.assoc,
          Category.id_comp]
        -- the source of this identity is written with the lift of a structure `RightLift.mk`
        exact Category.id_comp _
  let HS := Hs.paste (Hu s.lift)
  have hT := (HS.nonempty_isKan_iff_isIso_desc _).1 ⟨(H.paste (Hu t.lift)).isAbsKan f⟩
  have hc : HS.desc ((t.paste (u t.lift)).whisker f) =
      (α_ f t.lift (r i)).inv ≫ Hs.desc (t.whisker f) ▷ r i :=
    HS.hom_ext <| (HS.fac _).trans <| comp_paste_counit (adj i).counit (Hs.fac (t.whisker f))
  rw [hc] at hT
  exact (isIso_comp_left_iff (α_ f t.lift (r i)).inv (Hs.desc (t.whisker f) ▷ r i)).1 hT

end RightLift

end CategoryTheory.Bicategory
