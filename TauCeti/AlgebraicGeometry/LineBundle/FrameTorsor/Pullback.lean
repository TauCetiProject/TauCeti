/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom

/-!
# Pullback of frames along a commuting square

A morphism from the pulled-back unit to a pulled-back module can be pulled back along a
commuting square. The unit comparison makes this construction compatible with further
restriction and with multiplication by global sections. Isomorphisms give pulled-back frames.
-/

public noncomputable section

open CategoryTheory Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Descent

universe u

variable {X Y P Q : Scheme.{u}} (i : X ⟶ Y) {M : Y.Modules}
  {f : P ⟶ Y} {a : Q ⟶ X} (s : Q ⟶ P) (h : s ≫ f = a ≫ i)

/-- The pullback of a map from the pulled-back unit, read as a map from the new unit. -/
def pullbackFrameHom (e : (pullback f).obj (𝟙_ Y.Modules) ⟶ (pullback f).obj M) :
    (pullback a).obj (𝟙_ X.Modules) ⟶ (pullback a).obj ((pullback i).obj M) :=
  (pullback a).map (pullbackObjUnitIso i).inv ≫
    pullHomMapObj (F := modulesPseudofunctor) i e s a a h h

/-- The pulled-back frame map is preceded by the unit comparison. -/
lemma pullbackFrameHom_def (e : (pullback f).obj (𝟙_ Y.Modules) ⟶ (pullback f).obj M) :
    pullbackFrameHom i s h e = (pullback a).map (pullbackObjUnitIso i).inv ≫
      pullHomMapObj (F := modulesPseudofunctor) i e s a a h h :=
  (rfl)

/-- The pullback of a frame along a commuting square. -/
def pullbackFrameIso (e : (pullback f).obj (𝟙_ Y.Modules) ≅ (pullback f).obj M) :
    (pullback a).obj (𝟙_ X.Modules) ≅ (pullback a).obj ((pullback i).obj M) :=
  (pullback a).mapIso (pullbackObjUnitIso i).symm ≪≫
    pullHomMapObjIso (F := modulesPseudofunctor) i e s a a h h

@[simp]
lemma pullbackFrameIso_hom (e : (pullback f).obj (𝟙_ Y.Modules) ≅ (pullback f).obj M) :
    (pullbackFrameIso i s h e).hom = pullbackFrameHom i s h e.hom :=
  (rfl)

/-- Pulling back a map from the unit commutes with restriction along a morphism of squares. -/
lemma pullHom_pullbackFrameHom {P' Q' : Scheme.{u}} {f' : P' ⟶ Y} {a' : Q' ⟶ X}
    (s' : Q' ⟶ P') (h' : s' ≫ f' = a' ≫ i) (d : Q' ⟶ Q) (b : P' ⟶ P)
    (hd : d ≫ a = a') (hb : b ≫ f = f') (hs : d ≫ s = s' ≫ b)
    (e : (pullback f).obj (𝟙_ Y.Modules) ⟶ (pullback f).obj M) :
    pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ X.Modules : X.Modules))
        (M₂ := (pullback i).obj M) (f₁ := a) (f₂ := a)
        (pullbackFrameHom i s h e) d a' a' hd hd =
      pullbackFrameHom i s' h' (pullHom (F := modulesPseudofunctor)
        (M₁ := (𝟙_ Y.Modules : Y.Modules)) (M₂ := M) (f₁ := f) (f₂ := f) e b f' f' hb hb) := by
  let u := (pullbackObjUnitIso i).inv
  let v := pullHomMapObj (F := modulesPseudofunctor) i e s a a h h
  let w := pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ Y.Modules : Y.Modules))
    (M₂ := M) (f₁ := f) (f₂ := f) e b f' f' hb hb
  have hv : pullHom (F := modulesPseudofunctor) v d a' a' hd hd =
      pullHomMapObj (F := modulesPseudofunctor) i w s' a' a' h' h' :=
    (pullHom_pullHomMapObj (F := modulesPseudofunctor) i e s a a h h d a' a' hd hd).trans
      ((pullHomMapObj_congr (F := modulesPseudofunctor) i e a' a' _ _ _ _ hs).trans
        (pullHomMapObj_pullHom (F := modulesPseudofunctor) i e b hb hb s' a' a' h' h').symm)
  rw [pullbackFrameHom_def i s' h' w]
  refine (congrArg (fun m ↦ pullHom (F := modulesPseudofunctor) (M₁ := (𝟙_ X.Modules : X.Modules))
    (M₂ := (pullback i).obj M) (f₁ := a) (f₂ := a) m d a' a' hd hd)
    (pullbackFrameHom_def i s h e)).trans ?_
  exact (pullHom_comp (F := modulesPseudofunctor) ((pullback a).map u) v d
    a' a' a' hd hd hd).trans
      (congrArg₂ (· ≫ ·) (pullHom_map (F := modulesPseudofunctor) u a d a' hd) hv)

/-- Pulling back a map from the unit carries multiplication by a global section to
multiplication by its pullback. -/
lemma pullbackFrameHom_globalSectionsSmul_comp (r : Γ(P, ⊤))
    (e : (pullback f).obj (𝟙_ Y.Modules) ⟶ (pullback f).obj M) :
    pullbackFrameHom i s h (globalSectionsSmul _ r ≫ e) =
      globalSectionsSmul _ (s.appTop r) ≫ pullbackFrameHom i s h e := by
  rw [pullbackFrameHom_def, pullbackFrameHom_def]
  let u := (pullback a).map (pullbackObjUnitIso i).inv
  let τ := globalSectionsSmul ((pullback f).obj (𝟙_ Y.Modules)) r
  let v := pullHomMapObj (F := modulesPseudofunctor) i e s a a h h
  calc
    _ = u ≫ pullHomMapObj (F := modulesPseudofunctor) i τ s a a h h ≫ v :=
      congrArg (u ≫ ·) (pullHomMapObj_comp (F := modulesPseudofunctor) i τ e s
        a a a h h h).symm
    _ = u ≫ globalSectionsSmul _ (s.appTop r) ≫ v :=
      congrArg (fun m ↦ u ≫ m ≫ v) (pullHomMapObj_globalSectionsSmul i (𝟙_ Y.Modules) r s a h)
    _ = _ := (globalSectionsSmul_naturality_assoc u (s.appTop r) v).symm

end AlgebraicGeometry.Scheme.Modules
