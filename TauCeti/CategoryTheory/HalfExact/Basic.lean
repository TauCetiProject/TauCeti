/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.WeakLimits.WeakPushouts

/-!
# Half-exact functors

A contravariant functor `F` to types is **half-exact** if it takes weak pushouts to weak pullbacks:
for a weak pushout square `A ⟶ B, B' ⟶ P`, every pair of elements of `F(B)` and `F(B')` with the
same restriction to `A` comes from an element of `F(P)`, not necessarily unique. On a homotopy
category of spaces this is the Mayer–Vietoris property of Brown's representability theorem.

One square for each span suffices (`CategoryTheory.Functor.IsHalfExact.of_forall_span`): any other
weak pushout of the span maps to it. So the property can be tested on a preferred model of the
homotopy pushout, such as the union of two subcomplexes.

## Main declarations

* `CategoryTheory.Functor.IsHalfExact`: the property.
* `CategoryTheory.Functor.IsHalfExact.of_forall_span`: it suffices to treat one commutative square
  on each span.
* `CategoryTheory.Functor.RepresentableBy.isHalfExact`: representable functors are half-exact.

## References

* E. H. Brown, *Abstract homotopy theory*, Trans. Amer. Math. Soc. 119 (1965), 79–85.
-/

public section

universe w

open CategoryTheory Limits Opposite TauCeti

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C]

/-- A contravariant functor to types is **half-exact** if it takes weak pushouts to weak
pullbacks. -/
structure IsHalfExact (F : Cᵒᵖ ⥤ Type w) : Prop where
  /-- Elements over `B` and `B'` that agree over `A` come from an element over the weak pushout. -/
  exists_map_eq ⦃A B B' P : C⦄ {f : A ⟶ B} {g : A ⟶ B'} {i : B ⟶ P} {j : B' ⟶ P}
    (h : IsWeakPushout f g i j) (b : F.obj (op B)) (b' : F.obj (op B'))
    (hb : F.map f.op b = F.map g.op b') :
    ∃ x : F.obj (op P), F.map i.op x = b ∧ F.map j.op x = b'

/-- **One square on each span suffices.** If every span is completed to some commutative square
which `F` takes to a weak pullback, then `F` is half-exact. The chosen square need not be a weak
pushout: every weak pushout of the span maps to it. -/
theorem IsHalfExact.of_forall_span {F : Cᵒᵖ ⥤ Type w}
    (h : ∀ ⦃A B B' : C⦄ (f : A ⟶ B) (g : A ⟶ B'), ∃ (P : C) (i : B ⟶ P) (j : B' ⟶ P),
      f ≫ i = g ≫ j ∧ ∀ (b : F.obj (op B)) (b' : F.obj (op B')), F.map f.op b = F.map g.op b' →
        ∃ x : F.obj (op P), F.map i.op x = b ∧ F.map j.op x = b') : F.IsHalfExact := by
  refine ⟨fun A B B' P f g i j hP b b' hb ↦ ?_⟩
  obtain ⟨Q, k, l, w, hQ⟩ := h f g
  obtain ⟨x, rfl, rfl⟩ := hQ b b' hb
  obtain ⟨d, rfl, rfl⟩ := hP.exists_desc k l w
  exact ⟨F.map d.op x, by simp, by simp⟩

/-- Half-exactness is invariant under isomorphisms of functors. -/
theorem IsHalfExact.of_iso {F G : Cᵒᵖ ⥤ Type w} (hF : F.IsHalfExact) (e : F ≅ G) :
    G.IsHalfExact := by
  refine ⟨fun A B B' P f g i j hP b b' hb ↦ ?_⟩
  obtain ⟨x, hx, hx'⟩ := hF.exists_map_eq hP (e.inv.app _ b) (e.inv.app _ b')
    (by simp only [← NatTrans.naturality_apply, hb])
  exact ⟨e.hom.app _ x, by simp [← NatTrans.naturality_apply, hx],
    by simp [← NatTrans.naturality_apply, hx']⟩

/-- Representable functors are half-exact. -/
theorem RepresentableBy.isHalfExact {F : Cᵒᵖ ⥤ Type w} {X : C} (h : F.RepresentableBy X) :
    F.IsHalfExact := by
  refine ⟨fun A B B' P f g i j hP b b' hb ↦ ?_⟩
  obtain ⟨b, rfl⟩ := h.homEquiv.surjective b
  obtain ⟨b', rfl⟩ := h.homEquiv.surjective b'
  simp only [← h.homEquiv_comp, h.homEquiv.apply_eq_iff_eq] at hb
  obtain ⟨d, rfl, rfl⟩ := hP.exists_desc b b' hb
  exact ⟨h.homEquiv d, (h.homEquiv_comp i d).symm, (h.homEquiv_comp j d).symm⟩

end CategoryTheory.Functor
