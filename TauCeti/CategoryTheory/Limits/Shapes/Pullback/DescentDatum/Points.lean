/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum

/-!
# The action of a descent datum on generalized points

Let `p : S' ⟶ S` be a morphism in a category with pullbacks and `D` a descent datum relative to
`p` on `X` over `S'`, with action `D.act : S' ×_S X ⟶ X`. A `Z`-valued point `s` of `S'` acts on
the `Z`-valued points `e` of `X` with the same image in `S`, and the result `s · e`
(`TauCeti.DescentDatum.smul`) lies over `s`. This file states the axioms of a descent datum in
terms of points: `π e · e = e` for the structure morphism `π : X ⟶ S'` and
`s' · (s · e) = s' · e`, naturally in `Z`.

The action of a point is invertible, so it transports fibres of `X` to fibres of `X`: if
`k : P ⟶ X` is the fibre of `X` over a `Q`-valued point `s` of `S'`, then acting on `k` by a point
`s'` with the same image in `S` gives the fibre over `s'` (`TauCeti.DescentDatum.isPullback_smul`).

## Main definitions

* `TauCeti.DescentDatum.smul`: the action of a point of `S'` on a point of `X`.

## Main results

* `TauCeti.DescentDatum.smul_comp_hom_self`, `TauCeti.DescentDatum.smul_smul`: the normalisation and
  the cocycle condition on points.
* `TauCeti.DescentDatum.isPullback_smul`: the action transports fibres to fibres.
* `TauCeti.DescentDatum.Hom.smul_comp`: morphisms of descent data are equivariant on points.
* `TauCeti.DescentDatum.Hom.lift_comp_hom_left`: a morphism from a canonical descent datum is
  determined by its value at one point of each fibre of `X₀ ×_S S' ⟶ X₀`.
* `TauCeti.DescentDatum.baseChange_smul_fst`, `TauCeti.DescentDatum.baseChange_smul_snd`: the
  action of a canonical descent datum on points.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1.
-/

public section

open CategoryTheory Limits

namespace TauCeti.DescentDatum

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' : C} {p : S' ⟶ S} {X : Over S'}
  (D : DescentDatum p X)

/-- The action `s · e` of a `Z`-valued point `s` of `S'` on a `Z`-valued point `e` of `X` with the
same image in `S`. -/
noncomputable def smul {Z : C} (s : Z ⟶ S') (e : Z ⟶ X.left) (h : s ≫ p = e ≫ X.hom ≫ p) :
    Z ⟶ X.left :=
  pullback.lift s e h ≫ D.act

variable {Z Z' : C} {s s' : Z ⟶ S'} {e : Z ⟶ X.left}

/-- The defining equation of the action on points. -/
theorem smul_def (h : s ≫ p = e ≫ X.hom ≫ p) : D.smul s e h = pullback.lift s e h ≫ D.act :=
  (rfl)

/-- The action of a descent datum is the action of the universal point of its action space on the
universal point of `X`. -/
theorem act_eq_smul : D.act = D.smul (pullback.fst _ _) (pullback.snd _ _) pullback.condition := by
  rw [smul_def, pullback.lift_fst_snd, Category.id_comp]

/-- The point `s · e` lies over `s`. -/
@[reassoc (attr := simp)]
theorem smul_hom (h : s ≫ p = e ≫ X.hom ≫ p) : D.smul s e h ≫ X.hom = s := by
  simp [smul_def]

/-- Equal points act in the same way on equal points. -/
theorem smul_congr {e' : Z ⟶ X.left} (hs : s = s') (he : e = e')
    (h : s ≫ p = e ≫ X.hom ≫ p) : D.smul s e h = D.smul s' e' (by rw [← hs, ← he, h]) := by
  subst hs he
  rfl

/-- The action is natural in the source of the points. -/
@[reassoc]
theorem comp_smul (f : Z' ⟶ Z) (h : s ≫ p = e ≫ X.hom ≫ p) :
    f ≫ D.smul s e h = D.smul (f ≫ s) (f ≫ e) (by simp only [Category.assoc, h]) := by
  rw [smul_def, smul_def, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- **Normalisation on points.** The point of `S'` under `e` fixes `e`. -/
@[simp]
theorem smul_comp_hom_self (e : Z ⟶ X.left) :
    D.smul (e ≫ X.hom) e (Category.assoc _ _ _) = e := by
  rw [smul_def, D.lift_comp_hom_act]

/-- Normalisation on points, for a point `s` of `S'` equal to the point under `e`. -/
theorem smul_eq_self (h : s = e ≫ X.hom) :
    D.smul s e (by rw [h, Category.assoc]) = e := by
  subst h
  exact D.smul_comp_hom_self e

/-- **The cocycle condition on points**: `s' · (s · e) = s' · e`. -/
@[simp]
theorem smul_smul (h : s ≫ p = e ≫ X.hom ≫ p) (h' : s' ≫ p = D.smul s e h ≫ X.hom ≫ p) :
    D.smul s' (D.smul s e h) h' = D.smul s' e (by rw [h', D.smul_hom_assoc, h]) := by
  simp only [smul_def] at h' ⊢
  exact D.lift_lift_act_comp_act s' s e h h'

/-- **The action transports fibres to fibres.** If `k : P ⟶ X` is the base change of `X` along a
point `s : Q ⟶ S'`, and `s'` is a point of `S'` with the same image in `S`, then `s' · k` is the
base change of `X` along `s'`. -/
theorem isPullback_smul {P Q : C} {k : P ⟶ X.left} {π : P ⟶ Q} {s s' : Q ⟶ S'}
    (hk : IsPullback k π X.hom s) (h : s' ≫ p = s ≫ p) :
    IsPullback (D.smul (π ≫ s') k (by rw [hk.w_assoc, Category.assoc, h])) π X.hom s' := by
  have hs {Z : C} {u : Z ⟶ X.left} {v : Z ⟶ Q} (w : u ≫ X.hom = v ≫ s') :
      (v ≫ s) ≫ p = u ≫ X.hom ≫ p := by
    rw [Category.assoc, ← h, reassoc_of% w]
  refine .of_isLimit' ⟨D.smul_hom _⟩ (PullbackCone.IsLimit.mk _
    (fun c ↦ hk.lift (D.smul (c.snd ≫ s) c.fst (hs c.condition)) c.snd (D.smul_hom _))
    (fun c ↦ ?_) (fun c ↦ hk.lift_snd _ _ _) fun c m h₁ h₂ ↦ hk.hom_ext ?_ ?_)
  · -- `s' · (s · x) = s' · x = x` for a point `x` over `s'`
    rw [D.comp_smul, D.smul_congr (by rw [hk.lift_snd_assoc]) (hk.lift_fst _ _ _), D.smul_smul]
    exact D.smul_eq_self c.condition.symm
  · -- `m ≫ k = s · (s' · (m ≫ k))`, as `m ≫ k` lies over `s`
    rw [hk.lift_fst, D.smul_congr rfl (h₁.symm.trans (D.comp_smul _ _)), D.smul_smul]
    exact (D.smul_eq_self (by rw [Category.assoc, hk.w, reassoc_of% h₂])).symm
  · rw [hk.lift_snd, h₂]

variable {D} in
/-- **Equivariance on points.** A morphism `f` of descent data satisfies `f (s · e) = s · f e`. -/
@[reassoc]
theorem Hom.smul_comp {Y : Over S'} {E : DescentDatum p Y} (f : Hom D E)
    (h : s ≫ p = e ≫ X.hom ≫ p) :
    D.smul s e h ≫ f.hom.left = E.smul s (e ≫ f.hom.left) (by simp [h]) := by
  rw [smul_def, smul_def, Category.assoc, ← f.map_act, ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- The canonical descent datum on `X₀ ×_S S'` acts trivially on the first factor:
`s · (x, s₀) = (x, s)`. -/
@[reassoc (attr := simp)]
theorem baseChange_smul_fst {X₀ : Over S} {e : Z ⟶ pullback X₀.hom p}
    (h : s ≫ p = e ≫ ((Over.pullback p).obj X₀).hom ≫ p) :
    (baseChange p X₀).smul s e h ≫ pullback.fst X₀.hom p = e ≫ pullback.fst X₀.hom p := by
  rw [smul_def, Category.assoc, baseChange_act_fst, pullback.lift_snd_assoc]

/-- The canonical descent datum on `X₀ ×_S S'` replaces the second factor:
`s · (x, s₀) = (x, s)`. -/
@[reassoc (attr := simp)]
theorem baseChange_smul_snd {X₀ : Over S} {e : Z ⟶ pullback X₀.hom p}
    (h : s ≫ p = e ≫ ((Over.pullback p).obj X₀).hom ≫ p) :
    (baseChange p X₀).smul s e h ≫ pullback.snd X₀.hom p = s := by
  rw [smul_def, Category.assoc, baseChange_act_snd, pullback.lift_fst]

variable {D} in
/-- **Values of a morphism from a canonical descent datum.** A morphism `f` of descent data from the
canonical descent datum on `X₀ ×_S S'` to `D` is determined by its values at one point `y` over each
point `x` of `X₀`: if `f y = e`, then `f (x, s) = s · e`. -/
theorem Hom.lift_comp_hom_left {X₀ : Over S} (f : Hom (baseChange p X₀) D) {x : Z ⟶ X₀.left}
    (h : x ≫ X₀.hom = s ≫ p) {y : Z ⟶ pullback X₀.hom p} (hy : y ≫ pullback.fst X₀.hom p = x)
    (he : y ≫ f.hom.left = e) :
    pullback.lift x s h ≫ f.hom.left = D.smul s e (by
      simp [← h, ← hy, ← he, pullback.condition]) := by
  subst hy he
  exact (f.lift_comp_act s y _).symm.trans (D.smul_def _).symm

end TauCeti.DescentDatum
