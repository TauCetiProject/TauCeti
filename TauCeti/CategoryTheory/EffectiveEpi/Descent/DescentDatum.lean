/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.Points

import TauCeti.CategoryTheory.EffectiveEpi.Descent.Basic
import TauCeti.CategoryTheory.EffectiveEpi.IsPullback
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.ReflectsIsomorphisms

/-!
# Descent of equivariant morphisms along a cover of the source

Let `D` be a descent datum relative to `p : S' ⟶ S` on `X` over `S'`, and let `P` be an object
over `S`. A morphism of descent data from the canonical descent datum of `P ×_S S'` to `D` may be
constructed after a cover of `P`: let `b : P' ⟶ P` be a morphism every base change of which is an
effective epimorphism, and let `k : P' ⟶ X` be a morphism over `S`. Then `k` descends to a morphism
of descent data if it is equivariant, that is, if `s₂ · k a₁ = k a₂` for any two points `a₁`, `a₂`
of `P'` with the same image in `P`, where `s₂` is the point of `S'` under `k a₂`
(`TauCeti.DescentDatum.exists_hom_of_cover`). The descended morphism is `(b a, s) ↦ s · k a`.

Suppose moreover that `P` lies over `T`, with `T` over `S`, and that `P'` is its base change to a
cover `T'` of `T`. If `k` exhibits `P'` as the base change of `X` to `T'`, then the descended
morphism exhibits `P ×_S S'` as the base change of `X` to `T ×_S S'`
(`TauCeti.DescentDatum.Hom.isPullback_of_cover`).

The cover `P'` need not cover `P ×_S S'`. For schemes, the condition on `b` holds for every fpqc
cover, for instance if `b` is flat, surjective, and quasi-compact or locally of finite presentation.

## Main results

* `TauCeti.DescentDatum.exists_hom_of_cover`: descent of equivariant morphisms along a cover.
* `TauCeti.DescentDatum.Hom.isPullback_of_cover`: the descended morphism is a base change if the
  given one is.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §5.
-/

public section

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C]

namespace TauCeti.DescentDatum

variable [HasPullbacks C] {S S' : C} {p : S' ⟶ S} {X : Over S'}

section Hom

variable (D : DescentDatum p X) {P : Over S} {P' : C} {b : P' ⟶ P.left}
  [∀ {W : C} (f : W ⟶ P.left), EffectiveEpi (pullback.fst f b)] {k : P' ⟶ X.left}

-- `(a, s) ↦ s · k a`, on the base change of `P'`, descends to the base change of `P`.
private theorem exists_lift_comp_eq_smul (hk : k ≫ X.hom ≫ p = b ≫ P.hom)
    (H : ∀ {Z : C} {a₁ a₂ : Z ⟶ P'} (h : a₁ ≫ b = a₂ ≫ b),
      D.smul (a₂ ≫ k ≫ X.hom) (a₁ ≫ k) (by simp only [Category.assoc, hk, reassoc_of% h]) =
        a₂ ≫ k) :
    ∃ l : pullback P.hom p ⟶ X.left, l ≫ X.hom = pullback.snd _ _ ∧
      ∀ {Z : C} (a : Z ⟶ P') (s : Z ⟶ S') (h : (a ≫ b) ≫ P.hom = s ≫ p),
        pullback.lift (a ≫ b) s h ≫ l =
          D.smul s (a ≫ k) (by rw [← h, Category.assoc, Category.assoc, hk]) := by
  let k' : pullback (b ≫ P.hom) p ⟶ X.left :=
    D.smul (pullback.snd _ _) (pullback.fst _ _ ≫ k) (by
      rw [Category.assoc, hk, pullback.condition])
  -- the base change of `b`
  let ε : pullback (b ≫ P.hom) p ⟶ pullback P.hom p :=
    pullback.lift (pullback.fst _ _ ≫ b) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition])
  have hε : IsPullback ε (pullback.fst _ _) (pullback.fst P.hom p) b :=
    .of_right (by simpa [ε] using (IsPullback.of_hasPullback (b ≫ P.hom) p).flip) (by simp [ε])
      (IsPullback.of_hasPullback P.hom p).flip
  have : EffectiveEpi ε := hε.effectiveEpi_fst
  have hεk {Z : C} (z₁ z₂ : Z ⟶ pullback (b ≫ P.hom) p) (h : z₁ ≫ ε = z₂ ≫ ε) :
      z₁ ≫ k' = z₂ ≫ k' := by
    have h₁ : (z₁ ≫ pullback.fst _ _) ≫ b = (z₂ ≫ pullback.fst _ _) ≫ b := by
      simpa [ε] using h =≫ pullback.fst _ _
    have h₂ : z₁ ≫ pullback.snd _ _ = z₂ ≫ pullback.snd _ _ := by
      simpa [ε] using h =≫ pullback.snd _ _
    rw [D.comp_smul, D.comp_smul]
    refine Eq.trans ?_ (D.smul_congr rfl ((H h₁).trans (Category.assoc _ _ _)) (by
      simp only [smul_hom_assoc, Category.assoc, hk, pullback.condition]))
    rw [D.smul_smul]
    exact D.smul_congr h₂ (Category.assoc _ _ _).symm _
  refine ⟨EffectiveEpi.desc ε k' hεk, ?_, fun a s h ↦ ?_⟩
  · rw [← cancel_epi ε, EffectiveEpi.fac_assoc, D.smul_hom, pullback.lift_snd]
  · have hε' : pullback.lift (a ≫ b) s h =
        pullback.lift a s (by rw [← h, Category.assoc]) ≫ ε := by
      apply pullback.hom_ext <;> simp [ε]
    rw [hε', Category.assoc, EffectiveEpi.fac, D.comp_smul]
    exact D.smul_congr (by simp) (by simp) _

/-- **Descent of equivariant morphisms along a cover.** Let `D` be a descent datum relative to
`p : S' ⟶ S` on `X`, let `P` be an object over `S`, and let `b : P' ⟶ P` be a morphism every base
change of which is an effective epimorphism. Then a morphism `k : P' ⟶ X` over `S`, which is
equivariant for pairs of points of `P'` over the same point of `P`, descends to a morphism to `D`
from the canonical descent datum of `P`. -/
theorem exists_hom_of_cover (hk : k ≫ X.hom ≫ p = b ≫ P.hom)
    (H : ∀ {Z : C} {a₁ a₂ : Z ⟶ P'} (h : a₁ ≫ b = a₂ ≫ b),
      D.smul (a₂ ≫ k ≫ X.hom) (a₁ ≫ k) (by simp only [Category.assoc, hk, reassoc_of% h]) =
        a₂ ≫ k) :
    ∃ f : Hom (baseChange p P) D,
      pullback.lift b (k ≫ X.hom) (by rw [Category.assoc, hk]) ≫ f.hom.left = k := by
  obtain ⟨l, hlX, hl⟩ := exists_lift_comp_eq_smul D hk H
  refine ⟨⟨Over.homMk l hlX, ?_⟩, ?_⟩
  · have hmap : pullback.map p (((Over.pullback p).obj P).hom ≫ p) p (X.hom ≫ p) (𝟙 S') l (𝟙 S)
        (by simp) (by simp [reassoc_of% hlX]) ≫ D.act =
          D.smul (pullback.fst _ _) (pullback.snd _ _ ≫ l) (by
            rw [Category.assoc, reassoc_of% hlX]
            exact pullback.condition) := by
      rw [smul_def]
      congr 1
      apply pullback.hom_ext <;> simp
    -- a point `(s, (x, s₀))` of the action space, after a cover on which `x = b a`
    let c := pullback.fst (pullback.snd p (((Over.pullback p).obj P).hom ≫ p) ≫
      pullback.fst P.hom p) b
    let a : _ ⟶ P' := pullback.snd (pullback.snd p (((Over.pullback p).obj P).hom ≫ p) ≫
      pullback.fst P.hom p) b
    have hc : a ≫ b = c ≫ pullback.snd _ _ ≫ pullback.fst P.hom p := pullback.condition.symm
    have hs₀ : (a ≫ b) ≫ P.hom = (c ≫ pullback.snd _ _ ≫ pullback.snd P.hom p) ≫ p := by
      simp only [hc, Category.assoc, pullback.condition]
    have hs : (a ≫ b) ≫ P.hom = (c ≫ pullback.fst p _) ≫ p := by
      simpa [pullback.condition] using hs₀
    -- the point `(x, s₀)` and its translate `(x, s)`
    have h₀ : c ≫ pullback.snd _ _ = pullback.lift (a ≫ b) _ hs₀ := by
      apply pullback.hom_ext <;> simp [hc]
    have h₁ : c ≫ (baseChange p P).act = pullback.lift (a ≫ b) _ hs := by
      apply pullback.hom_ext <;> simp [hc]
    rw [← cancel_epi c]
    refine (congrArg (c ≫ ·) hmap).trans ((D.comp_smul _ _).trans ?_)
    refine (D.smul_congr rfl (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ l) h₀)).trans (hl a _ hs₀)) _).trans ?_
    rw [D.smul_smul, ← hl a _ hs, ← h₁, Category.assoc]
    simp
  · refine Eq.trans ?_ ((hl (𝟙 P') (k ≫ X.hom) (by simp [hk])).trans ?_)
    · exact congrArg (· ≫ l) (by apply pullback.hom_ext <;> simp)
    · exact (D.smul_congr rfl (Category.id_comp k) _).trans (D.smul_comp_hom_self k)

end Hom

/-- **Descent of base changes.** Let `P` be an object over `T`, with `g : T ⟶ S`, and let `P'` be
its base change along a morphism `i : T' ⟶ T` every base change of which is an effective
epimorphism, where `T'` maps to `S'` over `S`. Let `f` be a morphism to `D` from the canonical
descent datum of `P` over `S`. If the induced morphism `P' ⟶ X` is a base change of `T' ⟶ S'`, then
`f : P ×_S S' ⟶ X` is a base change of `T ×_S S' ⟶ S'`. -/
theorem Hom.isPullback_of_cover {D : DescentDatum p X} {T T' P P' : C} {g : T ⟶ S} {i : T' ⟶ T}
    {t : T' ⟶ S'} (ht : t ≫ p = i ≫ g) {π : P ⟶ T} {b : P' ⟶ P} {π' : P' ⟶ T'}
    (hb : IsPullback b π' π i) [∀ {W : C} (f : W ⟶ T), EffectiveEpi (pullback.fst f i)]
    (f : Hom (baseChange p (Over.mk (π ≫ g))) D)
    (hf : IsPullback (pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc]) ≫ f.hom.left) π'
      X.hom t) :
    IsPullback f.hom.left (pullback.lift (pullback.fst (π ≫ g) p ≫ π) (pullback.snd _ _)
      (by simp [pullback.condition])) X.hom (pullback.snd g p) := by
  -- the cover `T' ×_S S'` of `T ×_S S'`, and the base change `P''` of `P'` to it
  let q : pullback (i ≫ g) p ⟶ pullback g p :=
    pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition])
  have hq : IsPullback q (pullback.fst _ _) (pullback.fst g p) i :=
    .of_right (by simpa [q] using (IsPullback.of_hasPullback (i ≫ g) p).flip) (by simp [q])
      (IsPullback.of_hasPullback g p).flip
  have {W : C} (u : W ⟶ pullback g p) : EffectiveEpi (pullback.fst u q) :=
    hq.effectiveEpi_pullback_fst u
  have hP := IsPullback.of_hasPullback π' (pullback.fst (i ≫ g) p)
  have hl := (hP.flip.paste_vert hb.flip).pullbackLift_pullbackLift
    (t := pullback.snd (i ≫ g) p) (g := g) (by rw [Category.assoc, pullback.condition])
  have hs : pullback.snd (i ≫ g) p ≫ p = (pullback.fst _ _ ≫ t) ≫ p := by
    rw [Category.assoc, ht, pullback.condition]
  -- the pullback of `X` along `T' ×_S S' ⟶ S'` is the translate of its pullback along `t`
  have hr := D.isPullback_smul (hP.paste_horiz hf) hs
  refine .of_left_of_reflectsIsomorphisms (h₂₁ := q) ?_ hl.flip ?_
  · rw [pullback.lift_snd]
    refine hr.of_iso (.refl _) (.refl _) (.refl _) (.refl _) ?_ (by simp) (by simp) (by simp)
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (f.lift_comp_hom_left _ (by simp) (Category.assoc _ _ _)).symm
  · rw [pullback.lift_snd]
    exact Over.w f.hom

end TauCeti.DescentDatum
