/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.Points

import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift

/-!
# Descent of equivariant morphisms along a cover of the source

Let `D` be a descent datum relative to `p : S' ⟶ S` on `X` over `S'`, and let `P` be an object
over `T`, with `T` over `S`. A morphism of descent data from the canonical descent datum of
`P ×_S S'` to `D` may be constructed after a cover: let `T' ⟶ T ×_S S'` be a morphism every base
change of which is an effective epimorphism, and let `P' = P ×_T T'`, which covers `P ×_S S'`. A
morphism `k : P' ⟶ X` over `S'` descends to a morphism of descent data if it is equivariant, that
is, if `s₂ · k a₁ = k a₂` for any two points `a₁`, `a₂` of `P'` with the same image in `P`, where
`s₂` is the point of `S'` under `a₂` (`TauCeti.DescentDatum.exists_hom_of_cover`).

For schemes, the condition on `T' ⟶ T ×_S S'` holds if it is flat, surjective, and quasi-compact or
locally of finite presentation.

## Main results

* `TauCeti.DescentDatum.exists_hom_of_cover`: descent of equivariant morphisms along a cover.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §5.
-/

public section

open CategoryTheory Limits

namespace TauCeti.DescentDatum

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' T T' P P' : C} {p : S' ⟶ S}
  {X : Over S'} (D : DescentDatum p X) {g : T ⟶ S} {i : T' ⟶ T} {t : T' ⟶ S'}
  (ht : t ≫ p = i ≫ g) {π : P ⟶ T} {b : P' ⟶ P} {π' : P' ⟶ T'} (hb : IsPullback b π' π i)
  {k : P' ⟶ X.left} (hk : k ≫ X.hom = π' ≫ t)

-- A base change of a morphism whose chosen base changes are effective epimorphisms is an
-- epimorphism.
private theorem epi_of_isPullback {A B Y Z : C} {q : Y ⟶ Z}
    [∀ {W : C} (f : W ⟶ Z), EffectiveEpi (pullback.fst f q)] {a : A ⟶ B} {c : A ⟶ Y} {f : B ⟶ Z}
    (h : IsPullback a c f q) : Epi a := by
  rw [← h.isoPullback_hom_fst]
  infer_instance

omit [HasPullbacks C] in
include ht hb hk in
private theorem comp_comp_eq_of_comp_eq {Z : C} {a₁ a₂ : Z ⟶ P'} (h : a₁ ≫ b = a₂ ≫ b) :
    (a₂ ≫ π' ≫ t) ≫ p = (a₁ ≫ k) ≫ X.hom ≫ p := by
  simp only [Category.assoc, reassoc_of% hk, ht, ← reassoc_of% hb.w, reassoc_of% h]

include hk in
-- A morphism `l` over `S'` from the base change of `P` along `p` to `X` is a morphism of descent
-- data if it is so after covering the base change of `P` by `P'`.
private theorem exists_hom_hom_eq
    (hε : ∀ {W : C} (f : W ⟶ pullback (π ≫ g) p), Epi (pullback.fst f
      (pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc]) : P' ⟶ pullback (π ≫ g) p)))
    (H : ∀ {Z : C} {a₁ a₂ : Z ⟶ P'} (_ : a₁ ≫ b = a₂ ≫ b)
      (h : (a₂ ≫ π' ≫ t) ≫ p = (a₁ ≫ k) ≫ X.hom ≫ p),
      D.smul (a₂ ≫ π' ≫ t) (a₁ ≫ k) h = a₂ ≫ k)
    (l : (Over.pullback p).obj (Over.mk (π ≫ g)) ⟶ X)
    (hl : pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc]) ≫ l.left = k) :
    ∃ f : Hom (baseChange p (Over.mk (π ≫ g))) D, f.hom = l := by
  let ε : P' ⟶ pullback (π ≫ g) p := pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc])
  have hl : ε ≫ l.left = k := hl
  -- the point `r` of the base change of `P` and its translate `r'`, covered by points of `P'`
  let r : pullback p (((Over.pullback p).obj (Over.mk (π ≫ g))).hom ≫ p) ⟶ pullback (π ≫ g) p :=
    pullback.snd _ _
  let r' : pullback p (((Over.pullback p).obj (Over.mk (π ≫ g))).hom ≫ p) ⟶ pullback (π ≫ g) p :=
    (baseChange p (Over.mk (π ≫ g))).act
  let c := pullback.fst r ε
  let c' := pullback.fst (c ≫ r') ε
  have : Epi c := hε r
  have : Epi c' := hε (c ≫ r')
  have h₁ : c' ≫ c ≫ r = (c' ≫ pullback.snd r ε) ≫ ε := by
    rw [Category.assoc, pullback.condition]
  have h₂ : c' ≫ c ≫ r' = pullback.snd (c ≫ r') ε ≫ ε :=
    pullback.condition
  have hr : r ≫ pullback.fst _ _ = r' ≫ pullback.fst _ _ :=
    (baseChange_act_fst p (Over.mk (π ≫ g))).symm
  have hr' : r' ≫ pullback.snd _ _ = pullback.fst _ _ :=
    baseChange_act_snd p (Over.mk (π ≫ g))
  have h : (c' ≫ pullback.snd r ε) ≫ b = pullback.snd (c ≫ r') ε ≫ b := by
    have h := (c' ≫ c) ≫= hr
    simp only [Category.assoc] at h
    rw [reassoc_of% h₁, reassoc_of% h₂] at h
    simpa [ε] using h
  have hmap : pullback.map p (((Over.pullback p).obj (Over.mk (π ≫ g))).hom ≫ p) p (X.hom ≫ p)
      (𝟙 S') l.left (𝟙 S) (by simp) (by simp) ≫ D.act =
        D.smul (pullback.fst _ _) (r ≫ l.left) (by
          rw [Category.assoc, Over.w_assoc l]
          exact pullback.condition) := by
    rw [smul_def]
    congr 1
    apply pullback.hom_ext <;> simp [r]
  refine ⟨⟨l, ?_⟩, rfl⟩
  rw [← cancel_epi c, ← cancel_epi c']
  calc
    _ = D.smul (pullback.snd (c ≫ r') ε ≫ π' ≫ t) ((c' ≫ pullback.snd r ε) ≫ k)
        (comp_comp_eq_of_comp_eq ht hb hk h) := by
      refine (congrArg (c' ≫ c ≫ ·) hmap).trans ?_
      rw [D.comp_smul, D.comp_smul]
      refine D.smul_congr ?_ (by rw [reassoc_of% h₁, hl, Category.assoc]) _
      rw [← hr', reassoc_of% h₂]
      simp [ε]
    _ = _ := by
      rw [H h, ← hl, ← reassoc_of% h₂]

include hk in
/-- **Descent of equivariant morphisms along a cover.** Let `D` be a descent datum relative to
`p : S' ⟶ S` on `X`, let `P` be an object over `T`, with `g : T ⟶ S`, and let `P'` be the base
change of `P` along `i : T' ⟶ T`. Suppose that `T'` maps to `S'` over `S`, and that every base
change of the induced morphism `T' ⟶ T ×_S S'` is an effective epimorphism. Then a morphism
`k : P' ⟶ X` over `S'`, which is equivariant for pairs of points of `P'` over the same point of `P`,
descends to a morphism to `D` from the canonical descent datum of `P` over `S`. -/
theorem exists_hom_of_cover
    [∀ {W : C} (f : W ⟶ pullback g p), EffectiveEpi (pullback.fst f (pullback.lift i t ht.symm))]
    (H : ∀ {Z : C} {a₁ a₂ : Z ⟶ P'} (_ : a₁ ≫ b = a₂ ≫ b)
      (h : (a₂ ≫ π' ≫ t) ≫ p = (a₁ ≫ k) ≫ X.hom ≫ p),
      D.smul (a₂ ≫ π' ≫ t) (a₁ ≫ k) h = a₂ ≫ k) :
    ∃ f : Hom (baseChange p (Over.mk (π ≫ g))) D,
      pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc]) ≫ f.hom.left = k := by
  let ε : P' ⟶ pullback (π ≫ g) p := pullback.lift b (π' ≫ t) (by simp [ht, hb.w_assoc])
  -- `ε` is the base change of the cover `T' ⟶ T ×_S S'`
  have hε := (hb.flip.pullbackLift_pullbackLift ht).flip
  have hε' {W : C} (f : W ⟶ pullback (π ≫ g) p) : Epi (pullback.fst f ε) :=
    epi_of_isPullback ((IsPullback.of_hasPullback f ε).paste_vert hε)
  have : Epi ε := epi_of_isPullback hε
  -- points of `P'` with the same image under `ε` have the same image in `X`
  have hεk {Z : C} (a₁ a₂ : Z ⟶ P') (h : a₁ ≫ ε = a₂ ≫ ε) : a₁ ≫ k = a₂ ≫ k := by
    have h₁ : a₁ ≫ b = a₂ ≫ b := by simpa [ε] using h =≫ pullback.fst _ _
    have h₂ : a₁ ≫ π' ≫ t = a₂ ≫ π' ≫ t := by simpa [ε] using h =≫ pullback.snd _ _
    rw [← H h₁ (comp_comp_eq_of_comp_eq ht hb hk h₁)]
    exact (D.smul_eq_self (by rw [← h₂, Category.assoc, hk])).symm
  let l : pullback (π ≫ g) p ⟶ X.left :=
    EffectiveEpi.desc (pullback.fst _ _) (hε.isoPullback.inv ≫ k) fun a₁ a₂ h ↦ by
      simpa using hεk (a₁ ≫ hε.isoPullback.inv) (a₂ ≫ hε.isoPullback.inv) (by simpa [ε] using h)
  have hl : ε ≫ l = k := by
    refine (congrArg (· ≫ l) hε.isoPullback_hom_fst.symm).trans ?_
    rw [Category.assoc, EffectiveEpi.fac, Iso.hom_inv_id_assoc]
  have hlX : l ≫ X.hom = pullback.snd _ _ := by
    rw [← cancel_epi ε, reassoc_of% hl, hk]
    exact (pullback.lift_snd _ _ _).symm
  obtain ⟨f, hf⟩ := exists_hom_hom_eq D ht hb hk hε' H (Over.homMk l hlX) hl
  exact ⟨f, by rw [hf]; exact hl⟩

end TauCeti.DescentDatum
