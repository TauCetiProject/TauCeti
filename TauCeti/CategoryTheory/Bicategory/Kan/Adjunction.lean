/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Kan.IsKan
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.Tactic.TFAE
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
import TauCeti.CategoryTheory.Bicategory.Kan.IsKan

/-!
# Detecting left adjoints by right Kan lifts

Let `f : a ⟶ b` be a 1-morphism of a bicategory, and let `t` be a right Kan lift of `𝟙 b` along
`f`. Its lift `t.lift : b ⟶ a` is the only candidate for a right adjoint of `f`, and `t.counit` is
the candidate for the counit. This file gives criteria for `f` to be a left adjoint.

* `RightLift.IsKan.adjunction`, `RightLift.IsAbsKan.adjunction`: if the right Kan lift `t`
  commutes with `f`, or is absolute, then `f ⊣ t.lift` with counit `t.counit`.
* `RightLift.IsKan.adjunctionOfUnit`: the same adjunction from a given unit that satisfies the
  triangle identity for `f`.
* `RightLift.IsKan.isLeftAdjoint_tfae`: it suffices that the 2-morphisms `𝟙 a ⟶ f ≫ t.lift` map
  onto the 2-morphisms `𝟙 a ≫ f ⟶ f ≫ 𝟙 b`, or only that the canonical 2-isomorphism is in the
  image.
* `RightLift.IsKan.isLeftAdjoint_tfae_desc`: if `s` is a right Kan lift of `f ≫ 𝟙 b` along `f`, it
  is equivalent that the comparison `f ≫ t.lift ⟶ s.lift` is an isomorphism, or that it is
  bijective on 2-morphisms out of `𝟙 a`.
* `RightLift.IsKan.isLeftAdjoint_iff_forall_comp`: given the same additional Kan lift `s`, it can be
  tested on the composites `l i ≫ f`, for left adjoints `l i` such that postcomposition with their
  right adjoints jointly reflects isomorphisms between endomorphisms of `a`.
* `CategoryTheory.Adjunction.bicategory_isLeftAdjoint_iff_isIso_homEquiv`: if postcomposition with
  `f` has right adjoint functors on `b ⟶ b` and on `a ⟶ b`, these adjunctions give the two Kan
  lifts, and the comparison is a transpose under the second adjunction.

The file also shows that for an adjunction `f ⊣ g` each `k : c ⟶ b` has the right Kan lift `k ≫ g`
along `f` (`Adjunction.isRightKanLift`), that every right Kan lift along a left adjoint is absolute
(`RightLift.IsKan.isAbsKan`), and hence that `g` is an absolute right Kan lift of the identity
(`Adjunction.isAbsoluteRightKanLift`).

The file develops the right-lift counterparts of the results on left lifts in
`Mathlib.CategoryTheory.Bicategory.Kan.Adjunction` by Yuma Mizuno:
`Adjunction.isAbsoluteRightKanLift` corresponds to `Adjunction.isAbsoluteLeftKanLift`, the two
constructions `adjunction` correspond to those for `LeftExtension` and `LeftLift`, and the
first three conditions of `RightLift.IsKan.isLeftAdjoint_tfae` correspond to `isRightAdjoint_tfae`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Appendix D.2
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- For an adjunction `f ⊣ g`, `k ≫ g` is a right Kan lift of `k` along `f`. The counit of this Kan
lift is `k` whiskered with the counit of the adjunction. -/
noncomputable def Adjunction.isRightKanLift {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (k : c ⟶ b) :
    (RightLift.mk (k ≫ g) ((α_ k g f).hom ≫ k ◁ adj.counit ≫ (ρ_ k).hom)).IsKan := by
  rw [← Adjunction.postcomp_counit_app]
  exact mkTerminalOfRightAdjoint _ (adj.postcomp c) k

namespace RightLift

/-- A right Kan lift along a left adjoint is absolute. -/
noncomputable def IsKan.isAbsKan {f : a ⟶ b} {k : c ⟶ b} {t : RightLift f k} [IsLeftAdjoint f]
    (H : t.IsKan) : t.IsAbsKan :=
  let adj := Adjunction.ofIsLeftAdjoint f
  let u : RightLift f k :=
    .mk (k ≫ rightAdjoint f) ((α_ k _ f).hom ≫ k ◁ adj.counit ≫ (ρ_ k).hom)
  let Hu : u.IsAbsKan := fun h ↦ (adj.isRightKanLift (h ≫ k)).ofIsoKan <|
    CostructuredArrow.isoMk (f' := u.whisker h) (α_ h k (rightAdjoint f)) <| by
      -- the condition on the counits, without the structures `RightLift.mk` and `whisker`
      change (α_ h k _).hom ▷ f ≫ (α_ h (k ≫ _) f).hom ≫
          h ◁ ((α_ k _ f).hom ≫ k ◁ adj.counit ≫ (ρ_ k).hom) =
        (α_ (h ≫ k) _ f).hom ≫ (h ≫ k) ◁ adj.counit ≫ (ρ_ (h ≫ k)).hom
      simp
  Hu.ofIsoAbsKan (Hu.isKan.uniqueUpToIso H)

end RightLift

/-- For an adjunction `f ⊣ g`, `g` is an absolute right Kan lift of the identity along `f`.
The counit of this Kan lift is the counit of the adjunction. -/
noncomputable def Adjunction.isAbsoluteRightKanLift {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (RightLift.mk g adj.counit).IsAbsKan :=
  have : IsLeftAdjoint f := .mk adj
  let H : (RightLift.mk g adj.counit).IsKan := (adj.isRightKanLift (𝟙 b)).ofIsoKan <|
    CostructuredArrow.isoMk (f' := RightLift.mk g adj.counit) (λ_ g) <| by
      -- the condition on the counits, without the structure `RightLift.mk`
      change (λ_ g).hom ▷ f ≫ adj.counit =
        (α_ (𝟙 b) g f).hom ≫ 𝟙 b ◁ adj.counit ≫ (ρ_ (𝟙 b)).hom
      simp
  H.isAbsKan

namespace RightLift

variable {f : a ⟶ b} {t : RightLift f (𝟙 b)}

/-- The adjunction `f ⊣ t.lift` with counit `t.counit`, given by a 2-morphism `η` that satisfies
the triangle identity for `f`. -/
def IsKan.adjunctionOfUnit (H : t.IsKan) (η : 𝟙 a ⟶ f ≫ t.lift)
    (h : η ▷ f ≫ (t.whisker f).counit = (λ_ f).hom ≫ (ρ_ f).inv) : f ⊣ t.lift :=
  .mkOfLeftTriangle η t.counit (by rw [leftZigzag_eq, ← h, whisker_counit])
    (fun _ _ h ↦ H.hom_ext h)

/-- The counit of the adjunction `IsKan.adjunctionOfUnit` is the counit of the Kan lift. -/
@[simp]
lemma IsKan.adjunctionOfUnit_counit (H : t.IsKan) (η : 𝟙 a ⟶ f ≫ t.lift)
    (h : η ▷ f ≫ (t.whisker f).counit = (λ_ f).hom ≫ (ρ_ f).inv) :
    (H.adjunctionOfUnit η h).counit = t.counit :=
  Adjunction.mkOfLeftTriangle_counit ..

/-- The unit of the adjunction `IsKan.adjunctionOfUnit` is the given 2-morphism. -/
@[simp]
lemma IsKan.adjunctionOfUnit_unit (H : t.IsKan) (η : 𝟙 a ⟶ f ≫ t.lift)
    (h : η ▷ f ≫ (t.whisker f).counit = (λ_ f).hom ≫ (ρ_ f).inv) :
    (H.adjunctionOfUnit η h).unit = η :=
  Adjunction.mkOfLeftTriangle_unit ..

/-- A right Kan lift `t` of the identity along `f` that commutes with `f`, in the sense that
`t.whisker f` is a right Kan lift, is a right adjoint of `f`. The counit of this adjunction is
the counit of the Kan lift. -/
def IsKan.adjunction (H : t.IsKan) (H' : (t.whisker f).IsKan) : f ⊣ t.lift :=
  H.adjunctionOfUnit (H'.desc (.mk _ ((λ_ f).hom ≫ (ρ_ f).inv))) (H'.fac _)

/-- The counit of the adjunction `IsKan.adjunction` is the counit of the Kan lift. -/
@[simp]
lemma IsKan.adjunction_counit (H : t.IsKan) (H' : (t.whisker f).IsKan) :
    (H.adjunction H').counit = t.counit :=
  H.adjunctionOfUnit_counit ..

/-- The unit of the adjunction `IsKan.adjunction` is the 2-morphism that the Kan lift `t.whisker f`
induces from the canonical 2-isomorphism `𝟙 a ≫ f ≅ f ≫ 𝟙 b`. -/
@[simp]
lemma IsKan.adjunction_unit (H : t.IsKan) (H' : (t.whisker f).IsKan) :
    (H.adjunction H').unit = H'.desc (.mk _ ((λ_ f).hom ≫ (ρ_ f).inv)) :=
  H.adjunctionOfUnit_unit ..

/-- An absolute right Kan lift of the identity along `f` is a right adjoint of `f`. The counit of
this adjunction is the counit of the Kan lift. -/
def IsAbsKan.adjunction (H : t.IsAbsKan) : f ⊣ t.lift :=
  H.isKan.adjunction (H f)

/-- The counit of the adjunction `IsAbsKan.adjunction` is the counit of the Kan lift. -/
@[simp]
lemma IsAbsKan.adjunction_counit (H : t.IsAbsKan) : H.adjunction.counit = t.counit :=
  H.isKan.adjunction_counit (H f)

/-- The unit of the adjunction `IsAbsKan.adjunction` is the 2-morphism that the Kan lift
`t.whisker f` induces from the canonical 2-isomorphism `𝟙 a ≫ f ≅ f ≫ 𝟙 b`. -/
@[simp]
lemma IsAbsKan.adjunction_unit (H : t.IsAbsKan) :
    H.adjunction.unit = (H f).desc (.mk _ ((λ_ f).hom ≫ (ρ_ f).inv)) :=
  H.isKan.adjunction_unit (H f)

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
  tfae_have 3 → 2 := fun ⟨H'⟩ ↦ ⟨H.adjunction H', H.adjunction_counit H'⟩
  tfae_have 6 → 2 := fun ⟨η, h⟩ ↦
    ⟨H.adjunctionOfUnit η h, H.adjunctionOfUnit_counit η h⟩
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
  tfae_have 2 → 3 := fun _ ↦ (asIso (Hs.desc (t.whisker f))).homToEquiv.bijective
  tfae_have 3 → 4 := fun h ↦ h.surjective
  tfae_have 4 → 1 := fun h ↦ (H.isLeftAdjoint_tfae.out 1 5).2 fun β ↦ by
    obtain ⟨η, hη⟩ := h (Hs.desc (.mk _ β))
    refine ⟨η, ?_⟩
    dsimp only at hη ⊢
    rw [← Hs.fac (t.whisker f), ← comp_whiskerRight_assoc, hη]
    exact Hs.fac (.mk _ β)
  tfae_finish

/-- Let `Gb` and `Ga` be right adjoints of postcomposition with `f : a ⟶ b` on `b ⟶ b` and on
`a ⟶ b`, and let `ε : Gb (𝟙 b) ≫ f ⟶ 𝟙 b` be the counit at `𝟙 b`. Then `f` is a left adjoint in the
bicategory if and only if the transpose `f ≫ Gb (𝟙 b) ⟶ Ga f` of `f ◁ ε` is an isomorphism. -/
theorem _root_.CategoryTheory.Adjunction.bicategory_isLeftAdjoint_iff_isIso_homEquiv
    {Gb : (b ⟶ b) ⥤ (b ⟶ a)} {Ga : (a ⟶ b) ⥤ (a ⟶ a)}
    (adjb : CategoryTheory.Adjunction (postcomp b f) Gb)
    (adja : CategoryTheory.Adjunction (postcomp a f) Ga) :
    IsLeftAdjoint f ↔ IsIso (adja.homEquiv (f ≫ Gb.obj (𝟙 b)) f
      ((α_ f (Gb.obj (𝟙 b)) f).hom ≫
        f ◁ (adjb.counit.app (𝟙 b) : Gb.obj (𝟙 b) ≫ f ⟶ 𝟙 b) ≫ (ρ_ f).hom)) := by
  let t : RightLift f (𝟙 b) := .mk (Gb.obj (𝟙 b)) (adjb.counit.app (𝟙 b))
  let s : RightLift f (f ≫ 𝟙 b) := .mk (Ga.obj (f ≫ 𝟙 b)) (adja.counit.app (f ≫ 𝟙 b))
  have H : t.IsKan := mkTerminalOfRightAdjoint _ adjb (𝟙 b)
  have Hs : s.IsKan := mkTerminalOfRightAdjoint _ adja (f ≫ 𝟙 b)
  have hfac : (postcomp a f).map (Hs.desc (t.whisker f)) ≫ adja.counit.app (f ≫ 𝟙 b) =
      (α_ f (Gb.obj (𝟙 b)) f).hom ≫ f ◁ (adjb.counit.app (𝟙 b) : Gb.obj (𝟙 b) ≫ f ⟶ 𝟙 b) :=
    Hs.fac (t.whisker f)
  have hdesc : Hs.desc (t.whisker f) ≫ Ga.map (ρ_ f).hom =
      adja.homEquiv (f ≫ Gb.obj (𝟙 b)) f ((α_ f (Gb.obj (𝟙 b)) f).hom ≫
        f ◁ (adjb.counit.app (𝟙 b) : Gb.obj (𝟙 b) ≫ f ⟶ 𝟙 b) ≫ (ρ_ f).hom) := by
    rw [← Equiv.symm_apply_eq, adja.homEquiv_naturality_right_symm, adja.homEquiv_counit, hfac]
    -- `rw` does not see the composites through the objects `(postcomp a f).obj _`.
    exact Category.assoc _ _ _
  rw [← hdesc, isIso_comp_right_iff]
  exact (H.isLeftAdjoint_tfae_desc Hs).out 1 2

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
  let HS := Hs.paste ((adj i).isRightKanLift s.lift)
  have hT := (HS.nonempty_isKan_iff_isIso_desc _).1
    ⟨(H.paste ((adj i).isRightKanLift t.lift)).isAbsKan f⟩
  have hc : HS.desc ((t.paste (.mk (t.lift ≫ r i) _)).whisker f) =
      (α_ f t.lift (r i)).inv ≫ Hs.desc (t.whisker f) ▷ r i :=
    HS.hom_ext <| (HS.fac _).trans <| comp_paste_counit (adj i).counit (Hs.fac (t.whisker f))
  rw [hc] at hT
  exact (isIso_comp_left_iff (α_ f t.lift (r i)).inv (Hs.desc (t.whisker f) ▷ r i)).1 hT

end RightLift

end CategoryTheory.Bicategory
