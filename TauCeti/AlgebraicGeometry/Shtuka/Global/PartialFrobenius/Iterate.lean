/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.Basic
import TauCeti.CategoryTheory.CommSq
import TauCeti.CategoryTheory.Functor.Basic

/-!
# The partial Frobenius maps of a global shtuka compose to the total Frobenius

A global shtuka with `m + 1` blocks of legs is a chain `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ`, where
`E^τ` is the pullback of `E` along `Frob_S × id_X`. The partial Frobenius moves the first
modification to the end, after a Frobenius twist. After `m + 1` steps every block has been moved
once, and the chain has become `E₀^τ ⤳ E₁^τ ⤳ ⋯ ⤳ E_{m + 1}^τ`. This is the base change of the
given shtuka along `Frob_S`, that is, its total Frobenius
(`TauCeti.AlgebraicGeometry.GlobalShtuka.iteratePartialFrobeniusIso`).

The proof describes the bundles after `r` steps. They are `E_r, …, E_{m + 1}` followed by
`E₁^τ, …, E_r^τ`, and `E_{m + 1}` is identified with `E₀^τ`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.iteratePartialFrobenius`: the iterated partial Frobenius;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.iterateBundleIso`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.iterateBundleTwistIso`: its bundles;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.iteratePartialFrobeniusIso`: rotating every block once is
  the total Frobenius;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.partialFrobeniusIsoOfOneBlock`: for a single
  block of legs, the partial Frobenius is the total Frobenius;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.iterate_rotateLegs`: the legs after `r` rotations.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 3.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Hom (pullbackOpenHom)
open FiniteLocallyFreeSheaf (frobeniusTwist frobeniusTwistIso restrictOpenHom
  restrictOpenHom_rfl restrictOpenHom_trans
  map_frobeniusTwistIso_hom_app_comp_frobeniusBaseChangeIso_hom_app_comp_map
  frobeniusBaseChangeIso)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {m n : ℕ} {ha : Nat.card k = p ^ a}

/-- The `r`-fold composite of partial Frobenius functors, along a sequence of legs `x i`, indexed by
types `I i`, and partitions `c i` of them into `m + 1` blocks. For each step `i < r`, the legs
`x (i + 1)` have to be admissible for the partial Frobenius of shtukas with legs `x i`. -/
-- The body is exposed because the statements of `iterateBundleIso_zero_hom`,
-- `iterateBundleIso_succ_hom` and `iterateBundleTwistIso_succ_hom` typecheck only by unfolding it.
@[expose]
def iteratePartialFrobenius {I : ℕ → Type*} [∀ i, Fintype (I i)] {c : ∀ i, I i → Fin (m + 1)}
    {x : ∀ i, I i → (S ⟶ Over.mk f)} : ∀ {r : ℕ}
    (_ : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1))),
    GlobalShtuka ha (c 0) n (x 0) ⥤ GlobalShtuka ha (c r) n (x r)
  | 0, _ => 𝟭 _
  | r + 1, h => partialFrobenius (h 0 r.succ_pos) ⋙
      iteratePartialFrobenius (I := fun i ↦ I (i + 1)) fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)

variable {I : ℕ → Type*} [∀ i, Fintype (I i)] {c : ∀ i, I i → Fin (m + 1)}
  {x : ∀ i, I i → (S ⟶ Over.mk f)}

theorem iteratePartialFrobenius_zero
    (h : ∀ i < 0, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1))) :
    iteratePartialFrobenius (n := n) h = 𝟭 _ := (rfl)

theorem iteratePartialFrobenius_succ {r : ℕ}
    (h : ∀ i < r + 1, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1))) :
    iteratePartialFrobenius (n := n) h = partialFrobenius (h 0 r.succ_pos) ⋙
      iteratePartialFrobenius (I := fun i ↦ I (i + 1))
        fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi) := (rfl)

/-- Away from the `j`-th block of the legs after `r` steps, the `(j + r)`-th modification of the
given shtuka is defined. -/
theorem legsCompl_iterate_le {r : ℕ}
    (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    {j i : ℕ} (hr : j + r = i) (hi : i < m + 1) :
    legsCompl (c r) (x r) ⟨j, by omega⟩ ≤ legsCompl (c 0) (x 0) ⟨i, hi⟩ := by
  induction r generalizing j with
  | zero => subst hr; exact le_rfl
  | succ r ih =>
    exact ((h r r.lt_succ_self).castSucc_le ⟨j, by omega⟩).trans
      (ih (fun i hi ↦ h i (hi.trans r.lt_succ_self)) (j := j + 1) (by omega))

/-- If `j + r = i + (m + 1)`, then the complement of the `j`-th block of the legs after `r` steps is
contained in the preimage under `Frob_S × id_X` of the complement of the `i`-th block of the given
legs, so the Frobenius twist of the `i`-th modification of the given shtuka is defined there. -/
theorem legsCompl_iterate_le_preimage {r : ℕ}
    (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    {j i : ℕ} (hr : j + r = i + (m + 1)) (hj : j < m + 1) (hi : i < m + 1) :
    legsCompl (c r) (x r) ⟨j, hj⟩ ≤
      Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ
        legsCompl (c 0) (x 0) ⟨i, hi⟩ := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    have h' := fun i hi ↦ h i (Nat.lt_trans hi r.lt_succ_self)
    obtain hj' | rfl : j < m ∨ j = m := by omega
    · exact ((h r r.lt_succ_self).castSucc_le ⟨j, hj'⟩).trans
        (ih h' (j := j + 1) (by omega) (by omega))
    · exact (h r r.lt_succ_self).last_le.trans (Scheme.Hom.preimage_mono _
        (legsCompl_iterate_le h' (j := 0) (by omega) hi))

/-- The first bundles of the `r`-fold partial Frobenius of a shtuka: the `j`-th bundle is
`E_{j + r}` if `j + r ≤ m + 1`. -/
def iterateBundleIso {I : ℕ → Type*} [∀ i, Fintype (I i)] {c : ∀ i, I i → Fin (m + 1)}
    {x : ∀ i, I i → (S ⟶ Over.mk f)} :
    ∀ {r : ℕ} (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
      (E : GlobalShtuka ha (c 0) n (x 0)) (j i : ℕ) (_ : j + r = i) (hi : i < m + 2),
      (((iteratePartialFrobenius h).obj E).chain.bundle ⟨j, by omega⟩).obj ≅
        (E.chain.bundle ⟨i, hi⟩).obj
  | 0, _, _, _, _, hr, _ => eqToIso (by subst hr; rfl)
  | _ + 1, _, _, _, 0, hr, _ => absurd hr (by omega)
  | r + 1, h, E, j, i + 1, hr, hi =>
    iterateBundleIso (I := fun i ↦ I (i + 1)) (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))
      ((partialFrobenius (h 0 r.succ_pos)).obj E) j i (by omega) (by omega) ≪≫
        partialFrobeniusCastSuccIso (h 0 r.succ_pos) E ⟨i, by omega⟩

/-- The last bundles of the `r`-fold partial Frobenius of a shtuka: the `j`-th bundle is `E_i^τ` if
`j + r = i + (m + 1)`. -/
def iterateBundleTwistIso {I : ℕ → Type*} [∀ i, Fintype (I i)] {c : ∀ i, I i → Fin (m + 1)}
    {x : ∀ i, I i → (S ⟶ Over.mk f)} :
    ∀ {r : ℕ} (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
      (E : GlobalShtuka ha (c 0) n (x 0)) (j i : ℕ) (_ : j + r = i + (m + 1)) (hj : j < m + 2)
      (hi : i < m + 2),
      (((iteratePartialFrobenius h).obj E).chain.bundle ⟨j, hj⟩).obj ≅
        (frobeniusTwist f S ha).obj (E.chain.bundle ⟨i, hi⟩).obj
  | _, h, E, j, 0, hr, _, _ =>
    iterateBundleIso h E j (m + 1) (by omega) (by omega) ≪≫ E.frobeniusIso.symm
  | 0, _, _, _, _ + 1, hr, _, _ => absurd hr (by omega)
  | r + 1, h, E, j, i + 1, hr, hj, hi =>
    iterateBundleTwistIso (I := fun i ↦ I (i + 1)) (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))
      ((partialFrobenius (h 0 r.succ_pos)).obj E) j i (by omega) hj (by omega) ≪≫
        (frobeniusTwist f S ha).mapIso
          (partialFrobeniusCastSuccIso (h 0 r.succ_pos) E ⟨i, by omega⟩)
termination_by structural _ _ _ _ i => i

section Bundles

theorem iterateBundleIso_zero_hom
    (h : ∀ i < 0, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    (E : GlobalShtuka ha (c 0) n (x 0)) (j : ℕ) (hj : j < m + 2) :
    (iterateBundleIso h E j j rfl hj).hom = 𝟙 (E.chain.bundle ⟨j, hj⟩).obj := (rfl)

theorem iterateBundleIso_succ_hom {r : ℕ}
    (h : ∀ i < r + 1, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    (E : GlobalShtuka ha (c 0) n (x 0)) {j i : ℕ} (hr : j + r = i) (hi : i < m + 1) :
    (iterateBundleIso h E j (i + 1) (by omega) (by omega)).hom =
      (iterateBundleIso (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))
        ((partialFrobenius (h 0 r.succ_pos)).obj E) j i hr (by omega)).hom ≫
          (partialFrobeniusCastSuccIso (h 0 r.succ_pos) E ⟨i, hi⟩).hom := (rfl)

theorem iterateBundleTwistIso_succ_hom {r : ℕ}
    (h : ∀ i < r + 1, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    (E : GlobalShtuka ha (c 0) n (x 0)) {j i : ℕ}
    (hr : j + r = i + (m + 1)) (hj : j < m + 2) (hi : i < m + 1) :
    (iterateBundleTwistIso h E j (i + 1) (by omega) hj (by omega)).hom =
      (iterateBundleTwistIso (fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi))
        ((partialFrobenius (h 0 r.succ_pos)).obj E) j i hr hj (by omega)).hom ≫
          (frobeniusTwist f S ha).map
            (partialFrobeniusCastSuccIso (h 0 r.succ_pos) E ⟨i, hi⟩).hom := (rfl)

variable {r : ℕ} (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))

theorem iterateBundleTwistIso_zero_hom (E : GlobalShtuka ha (c 0) n (x 0)) {j : ℕ}
    (hr : j + r = m + 1) :
    (iterateBundleTwistIso h E j 0 (by omega) (by omega) (by omega)).hom =
      (iterateBundleIso h E j (m + 1) hr (by omega)).hom ≫ E.frobeniusIso.inv := (rfl)

/-! In the inductions below, the isomorphisms of bundles are rewritten with the lemmas above.
What is still matched by unfolding is the functor itself: by definition,
`iteratePartialFrobenius h` is the identity for `r = 0`, and for `r + 1` it is the first partial
Frobenius followed by the `r`-fold one. Rewriting with these equations would change the types of the
morphisms, so the squares are pasted with lemmas that only unify them. -/

/-- `iterateBundleIso` is natural in the shtuka. -/
theorem iterateBundleIso_naturality {E F : GlobalShtuka ha (c 0) n (x 0)} (φ : E ⟶ F)
    {j i : ℕ} (hr : j + r = i) (hi : i < m + 2) :
    ((iteratePartialFrobenius h).map φ).hom.hom.app ⟨j, by omega⟩ ≫
        (iterateBundleIso h F j i hr hi).hom =
      (iterateBundleIso h E j i hr hi).hom ≫ φ.hom.hom.app ⟨i, hi⟩ := by
  induction r generalizing j i I with
  | zero =>
    obtain rfl : j = i := hr
    rw [iterateBundleIso_zero_hom, iterateBundleIso_zero_hom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ r ih =>
    obtain _ | i := i
    · omega
    have h' := fun i (hi : i < r) ↦ h (i + 1) (Nat.succ_lt_succ hi)
    rw [iterateBundleIso_succ_hom h F (by omega) (by omega),
      iterateBundleIso_succ_hom h E (by omega) (by omega)]
    exact CommSq.vert_comp_w_of_eq
      (ih h' ((partialFrobenius (h 0 r.succ_pos)).map φ) (i := i) (by omega) (by omega))
      (partialFrobenius_map_hom_hom_app_castSucc (h 0 r.succ_pos) φ
        ⟨i, Nat.lt_of_succ_lt_succ hi⟩) rfl rfl

/-- The first modifications of the `r`-fold partial Frobenius of a shtuka are those of the shtuka.
-/
theorem commSq_iterateBundleIso_modification (E : GlobalShtuka ha (c 0) n (x 0))
    {j i : ℕ} (hr : j + r = i) (hi : i < m + 1) :
    CommSq (((iteratePartialFrobenius h).obj E).chain.modification ⟨j, by omega⟩).hom
      ((FiniteLocallyFreeSheaf.pullback _).map (iterateBundleIso h E j i hr (by omega)).hom)
      ((FiniteLocallyFreeSheaf.pullback _).map
        (iterateBundleIso h E (j + 1) (i + 1) (by omega) (by omega)).hom)
      (restrictOpenHom (legsCompl_iterate_le h hr hi) (E.chain.modification ⟨i, hi⟩).hom) := by
  induction r generalizing j i I with
  | zero =>
    obtain rfl : j = i := hr
    rw [iterateBundleIso_zero_hom, iterateBundleIso_zero_hom]
    exact ⟨(Functor.map_id_comp_eq_comp_map_id _ _ (restrictOpenHom_rfl _)).symm⟩
  | succ r ih =>
    obtain _ | i := i
    · omega
    have h' := fun i (hi : i < r) ↦ h (i + 1) (Nat.succ_lt_succ hi)
    have h₂ := CommSq.restrictOpenHom
      (legsCompl_iterate_le h' (j := j) (i := i) (by omega) (by omega))
        ⟨partialFrobenius_obj_modification_castSucc (h 0 r.succ_pos) E
          ⟨i, Nat.lt_of_succ_lt_succ hi⟩⟩
    rw [restrictOpenHom_trans] at h₂
    rw [iterateBundleIso_succ_hom h E (by omega) (by omega),
      iterateBundleIso_succ_hom h E (by omega) (by omega)]
    exact ⟨CommSq.vert_comp_w_of_eq
      (ih h' _ (i := i) (by omega) (by omega)).w h₂.w
        (Functor.map_comp _ _ _).symm (Functor.map_comp _ _ _).symm⟩

/-- The last modifications of the `r`-fold partial Frobenius of a shtuka are the Frobenius twists of
those of the shtuka. -/
theorem commSq_iterateBundleTwistIso_modification (E : GlobalShtuka ha (c 0) n (x 0))
    {j i : ℕ} (hr : j + r = i + (m + 1)) (hj : j < m + 1) (hi : i < m + 1) :
    CommSq (((iteratePartialFrobenius h).obj E).chain.modification ⟨j, hj⟩).hom
      ((FiniteLocallyFreeSheaf.pullback _).map
        (iterateBundleTwistIso h E j i hr (by omega) (by omega)).hom)
      ((FiniteLocallyFreeSheaf.pullback _).map
        (iterateBundleTwistIso h E (j + 1) (i + 1) (by omega) (by omega) (by omega)).hom)
      (pullbackOpenHom _ (legsCompl_iterate_le_preimage h hr hj hi)
        (E.chain.modification ⟨i, hi⟩).hom) := by
  induction i generalizing r I with
  | zero =>
    obtain _ | r := r
    · omega
    have h' := fun i (hi : i < r) ↦ h (i + 1) (Nat.succ_lt_succ hi)
    have h₂ := CommSq.restrictOpenHom (legsCompl_iterate_le h' (j := j) (i := m)
      (by omega) (by omega)) ⟨partialFrobenius_obj_modification_last (h 0 r.succ_pos) E⟩
    rw [restrictOpenHom_closingIso_hom, closingIso_hom] at h₂
    have h₃ {G} (α : G ⟶ _) : α ≫ (partialFrobeniusLastIso (h 0 r.succ_pos) E).hom =
        (α ≫ ((partialFrobenius (h 0 r.succ_pos)).obj E).frobeniusIso.inv) ≫
          (frobeniusTwist f S ha).map (partialFrobeniusCastSuccIso (h 0 r.succ_pos) E 0).hom := by
      rw [Category.assoc]
      exact congrArg (α ≫ ·) (partialFrobenius_obj_frobeniusIso_inv_comp_map _ E).symm
    rw [iterateBundleTwistIso_zero_hom h E (by omega),
      iterateBundleTwistIso_succ_hom h E (by omega) (by omega) (by omega),
      iterateBundleTwistIso_zero_hom h' _ (by omega),
      iterateBundleIso_succ_hom h E (by omega) (by omega)]
    exact ⟨CommSq.vert_comp_w_of_eq
      (commSq_iterateBundleIso_modification h' _ (i := m) (by omega) (by omega)).w
      (h₂.w.trans (Functor.map_comp_assoc _ _ _ _).symm)
      ((Functor.map_comp _ _ _).symm.trans (Functor.congr_map _ (h₃ _)))
      ((Functor.map_comp _ _ _).symm.trans (Functor.congr_map _ (Category.assoc _ _ _).symm))⟩
  | succ i ih =>
    obtain _ | r := r
    · omega
    have h' := fun i (hi : i < r) ↦ h (i + 1) (Nat.succ_lt_succ hi)
    have h₂ := CommSq.pullbackOpenHom _
      (legsCompl_iterate_le_preimage h' (j := j) (i := i) (by omega) hj (by omega))
        ⟨partialFrobenius_obj_modification_castSucc (h 0 r.succ_pos) E ⟨i, by omega⟩⟩
    rw [Scheme.Hom.pullbackOpenHom_restrictOpenHom] at h₂
    rw [iterateBundleTwistIso_succ_hom h E (by omega) (by omega) (by omega),
      iterateBundleTwistIso_succ_hom h E (by omega) (by omega) (by omega)]
    exact ⟨CommSq.vert_comp_w_of_eq
      (ih h' _ (by omega) (by omega)).w h₂.w
        (Functor.map_comp _ _ _).symm (Functor.map_comp _ _ _).symm⟩

/-- The Frobenius isomorphism of the `r`-fold partial Frobenius of a shtuka is the identity of
`E_r^τ`. -/
theorem iteratePartialFrobenius_obj_frobeniusIso_hom (E : GlobalShtuka ha (c 0) n (x 0))
    (hr : r < m + 2) :
    ((iteratePartialFrobenius h).obj E).frobeniusIso.hom ≫
        (iterateBundleTwistIso h E (m + 1) r (by omega) (by omega) hr).hom =
      (frobeniusTwist f S ha).map (iterateBundleIso h E 0 r (by omega) hr).hom := by
  induction r generalizing I with
  | zero =>
    rw [iterateBundleTwistIso_zero_hom h E (by omega), iterateBundleIso_zero_hom,
      iterateBundleIso_zero_hom]
    have h₀ : E.frobeniusIso.hom ≫ 𝟙 _ ≫ E.frobeniusIso.inv =
        (frobeniusTwist f S ha).map (𝟙 _) := by simp
    exact h₀
  | succ r ih =>
    have h' := fun i (hi : i < r) ↦ h (i + 1) (Nat.succ_lt_succ hi)
    rw [iterateBundleTwistIso_succ_hom h E (by omega) (by omega) (by omega),
      iterateBundleIso_succ_hom h E (by omega) (by omega)]
    have h₀ := ih h' ((partialFrobenius (h 0 r.succ_pos)).obj E) (by omega)
    exact ((reassoc_of% h₀) _).trans (Functor.map_comp _ _ _).symm

section Endpoints

variable (E : GlobalShtuka ha (c 0) n (x 0)) {j₀ j₁ : Fin (m + 2)}

/-- `iterateBundleTwistIso_zero_hom` for indices which are only provably equal to `0` and
`m + 1`. -/
theorem iterateBundleTwistIso_hom_eq_comp_frobeniusIsoOfEq_inv (h₀ : j₀ = 0)
    (h₁ : j₁ = Fin.last (m + 1)) {j : ℕ} (hj : j + r = m + 1) :
    (iterateBundleTwistIso h E j j₀ (by simp [h₀, hj]) (by omega) j₀.isLt).hom =
      (iterateBundleIso h E j j₁ (by simp [h₁, hj]) j₁.isLt).hom ≫
        (E.frobeniusIsoOfEq h₀ h₁).inv := by
  subst h₀ h₁
  rw [frobeniusIsoOfEq_rfl]
  -- The indices `0` and `m + 1` are by definition the values of `0` and `Fin.last (m + 1)`.
  exact iterateBundleTwistIso_zero_hom h E hj

/-- `iteratePartialFrobenius_obj_frobeniusIso_hom` for indices which are only provably equal to `0`
and `m + 1`. -/
theorem frobeniusIsoOfEq_hom_comp_iterateBundleTwistIso_hom (h₀ : j₀ = 0)
    (h₁ : j₁ = Fin.last (m + 1)) {i : ℕ} (hi : i = r) (hr : i < m + 2) :
    (((iteratePartialFrobenius h).obj E).frobeniusIsoOfEq h₀ h₁).hom ≫
        (iterateBundleTwistIso h E j₁ i (by simp [h₁, hi, add_comm]) j₁.isLt hr).hom =
      (frobeniusTwist f S ha).map (iterateBundleIso h E j₀ i (by simp [h₀, hi]) hr).hom := by
  subst h₀ h₁ hi
  rw [frobeniusIsoOfEq_rfl]
  -- The indices `0` and `m + 1` are by definition the values of `0` and `Fin.last (m + 1)`.
  exact iteratePartialFrobenius_obj_frobeniusIso_hom h E hr

end Endpoints

/-- `iterateBundleTwistIso` is natural in the shtuka. -/
theorem iterateBundleTwistIso_naturality {E F : GlobalShtuka ha (c 0) n (x 0)} (φ : E ⟶ F)
    {j i : ℕ} (hr : j + r = i + (m + 1)) (hj : j < m + 2) (hi : i < m + 2) :
    ((iteratePartialFrobenius h).map φ).hom.hom.app ⟨j, hj⟩ ≫
        (iterateBundleTwistIso h F j i hr hj hi).hom =
      (iterateBundleTwistIso h E j i hr hj hi).hom ≫
        (frobeniusTwist f S ha).map (φ.hom.hom.app ⟨i, hi⟩) := by
  induction i generalizing r I with
  | zero =>
    rw [iterateBundleTwistIso_zero_hom h F (by omega),
      iterateBundleTwistIso_zero_hom h E (by omega)]
    exact CommSq.vert_comp_w_of_eq
      (iterateBundleIso_naturality h φ (i := m + 1) (by omega) (by omega))
      (CommSq.mk (frobeniusIso_hom_app_last φ).symm).flip.horiz_inv.w.symm rfl rfl
  | succ i ih =>
    obtain _ | r := r
    · omega
    have h' := fun i (hi : i < r) ↦ h (i + 1) (Nat.succ_lt_succ hi)
    rw [iterateBundleTwistIso_succ_hom h F (by omega) (by omega) (by omega),
      iterateBundleTwistIso_succ_hom h E (by omega) (by omega) (by omega)]
    exact CommSq.vert_comp_w_of_eq
      (ih h' ((partialFrobenius (h 0 r.succ_pos)).map φ) (by omega) (by omega))
      ((CommSq.mk (partialFrobenius_map_hom_hom_app_castSucc (h 0 r.succ_pos) φ
        ⟨i, by omega⟩)).map (frobeniusTwist f S ha)).w rfl rfl

end Bundles

/-! ### The total Frobenius -/

section TotalFrobenius

variable (h : ∀ i < m + 1, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))

include h in
/-- The legs after `m + 1` steps satisfy the condition for base change along `Frob_S`. For the
iterates of `rotateLegs`, they are the composites of the given legs with `Frob_S`, see
`iterate_rotateLegs_self`. -/
theorem legsCompl_iterate_le_baseChangeMap_preimage (j : Fin (m + 1)) :
    legsCompl (c (m + 1)) (x (m + 1)) j ≤
      baseChangeMap f (qPowerFrobeniusOver k a ha S) ⁻¹ᵁ legsCompl (c 0) (x 0) j :=
  (legsCompl_iterate_le_preimage h rfl j.isLt j.isLt).trans
    (by rw [partialFrobenius_eq_baseChangeMap])

/-! Below, the modifications and morphisms of the base change along `Frob_S` are matched with the
pullbacks of the given ones by unfolding `baseChange`, as stated by `baseChange_obj_chain`,
`ModificationChain.pullback_obj_modification_hom` and `baseChange_map_hom_hom`. Rewriting with these
lemmas would change the types of the morphisms. -/

/-- The isomorphism of chains underlying `iteratePartialFrobeniusIso`. -/
private def iterateChainIso (E : GlobalShtuka ha (c 0) n (x 0)) :
    ((iteratePartialFrobenius h).obj E).chain ≅
      ((baseChange (qPowerFrobeniusOver k a ha S)
        (legsCompl_iterate_le_baseChangeMap_preimage h)).obj E).chain :=
  ModificationChain.isoMk (fun j ↦ iterateBundleTwistIso h E j j rfl j.isLt j.isLt ≪≫
      (frobeniusTwistIso f S ha).app _)
    fun j ↦ CommSq.vert_comp_w_of_eq
      (commSq_iterateBundleTwistIso_modification h E rfl j.isLt j.isLt).w
      (FiniteLocallyFreeSheaf.pullbackOpenHom_comp_map_frobeniusTwistIso_hom_app _ _)
      (Functor.map_comp _ _ _).symm (Functor.map_comp _ _ _).symm

/-- **The partial Frobenius functors compose to the total Frobenius.** Applying the partial
Frobenius once for each of the `m + 1` blocks of legs is base change along the `q`-power Frobenius
of `S`. -/
def iteratePartialFrobeniusIso :
    iteratePartialFrobenius (n := n) h ≅ baseChange (qPowerFrobeniusOver k a ha S)
      (legsCompl_iterate_le_baseChangeMap_preimage h) :=
  natIsoMk (NatIso.ofComponents (iterateChainIso h) fun {E F} φ ↦ by
    ext1 j
    -- By definition, the components of `iterateChainIso` are the composites pasted here.
    exact ((CommSq.mk
      (iterateBundleTwistIso_naturality h φ rfl j.isLt j.isLt)).vert_comp
        ⟨(frobeniusTwistIso f S ha).hom.naturality (φ.hom.hom.app j)⟩).w) fun E ↦ by
    have h₀ := iteratePartialFrobenius_obj_frobeniusIso_hom h E (by omega)
    have h₁ {G} (α : G ⟶ (E.chain.bundle (Fin.last (m + 1))).obj) :
        (frobeniusTwist f S ha).map ((α ≫ E.frobeniusIso.inv) ≫
          (frobeniusTwistIso f S ha).hom.app (E.chain.bundle 0).obj) ≫
            (frobeniusBaseChangeIso f ha (qPowerFrobeniusOver k a ha S)).hom.app _ ≫
              (FiniteLocallyFreeSheaf.pullback _).map E.frobeniusIso.hom =
          (frobeniusTwist f S ha).map α ≫ (frobeniusTwistIso f S ha).hom.app _ := by
      rw [Functor.map_comp_assoc,
        map_frobeniusTwistIso_hom_app_comp_frobeniusBaseChangeIso_hom_app_comp_map,
        ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₂ := h₁ (iterateBundleIso h E 0 (m + 1) (Nat.zero_add _) (by omega)).hom
    rw [← iterateBundleTwistIso_zero_hom h E (Nat.zero_add _)] at h₂
    rw [baseChange_obj_frobeniusIso]
    -- By definition, the components of `iterateChainIso` are the composites in `h₂`, and the
    -- bundles of a base change are the pullbacks of the given bundles.
    exact ((reassoc_of% h₀) _).trans h₂.symm

@[simp]
theorem iteratePartialFrobeniusIso_hom_app_hom_hom_app (E : GlobalShtuka ha (c 0) n (x 0))
    (j : Fin (m + 2)) :
    ((iteratePartialFrobeniusIso h).hom.app E).hom.hom.app j =
      (iterateBundleTwistIso h E j j rfl j.isLt j.isLt).hom ≫
        (frobeniusTwistIso f S ha).hom.app (E.chain.bundle j).obj :=
  congrArg (ModificationChain.Hom.app · j) (natIsoMk_hom_app_hom_hom _ _ E)

@[simp]
theorem iteratePartialFrobeniusIso_inv_app_hom_hom_app (E : GlobalShtuka ha (c 0) n (x 0))
    (j : Fin (m + 2)) :
    ((iteratePartialFrobeniusIso h).inv.app E).hom.hom.app j =
      (frobeniusTwistIso f S ha).inv.app (E.chain.bundle j).obj ≫
        (iterateBundleTwistIso h E j j rfl j.isLt j.isLt).inv :=
  congrArg (ModificationChain.Hom.app · j) (natIsoMk_inv_app_hom_hom _ _ E)

end TotalFrobenius

section OneBlock

/-- For a single block of legs, legs that are admissible for the partial Frobenius are allowed for
base change along `Frob_S`. -/
theorem IsPartialFrobeniusAdmissible.legsCompl_le_baseChangeMap_preimage
    {I I' : Type*} [Fintype I] [Fintype I'] {c : I → Fin 1} {x : I → (S ⟶ Over.mk f)}
    {c' : I' → Fin 1} {x' : I' → (S ⟶ Over.mk f)}
    (h : IsPartialFrobeniusAdmissible ha c x c' x') (j : Fin 1) :
    legsCompl c' x' j ≤ baseChangeMap f (qPowerFrobeniusOver k a ha S) ⁻¹ᵁ legsCompl c x j := by
  rw [Subsingleton.elim j 0, ← partialFrobenius_eq_baseChangeMap]
  exact h.last_le

universe w

variable {I I' : Type w} [Fintype I] [Fintype I'] {c : I → Fin 1} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin 1} {x' : I' → (S ⟶ Over.mk f)}

/-- The sequence of index types `I, I', I', …`, for the legs before and after one step. -/
private abbrev oneStep (I I' : Type w) (i : ℕ) : Type w := i.casesOn I fun _ ↦ I'

private instance (i : ℕ) : Fintype (oneStep I I' i) :=
  i.casesOn ‹Fintype I› fun _ ↦ ‹Fintype I'›

/-- The sequence `a, b, b, …` of functions on the types `oneStep I I'`. -/
private abbrev oneStepFun {A : Type*} (a : I → A) (b : I' → A) (i : ℕ) : oneStep I I' i → A :=
  i.casesOn a fun _ ↦ b

variable (h : IsPartialFrobeniusAdmissible ha c x c' x')

include h in
private theorem isPartialFrobeniusAdmissible_oneStepFun :
    ∀ i < 1, IsPartialFrobeniusAdmissible ha (oneStepFun c c' i) (oneStepFun x x' i)
      (oneStepFun c c' (i + 1)) (oneStepFun x x' (i + 1))
  | 0, _ => h

/-- **For a single block of legs, the partial Frobenius is the total Frobenius**, that is, base
change along the `q`-power Frobenius of `S`. This applies in particular to shtukas with one leg. It
is the case `m = 0` of `iteratePartialFrobeniusIso`. -/
def partialFrobeniusIsoOfOneBlock :
    partialFrobenius (n := n) h ≅
      baseChange (qPowerFrobeniusOver k a ha S) h.legsCompl_le_baseChangeMap_preimage :=
  (Functor.rightUnitor _).symm ≪≫
    iteratePartialFrobeniusIso (isPartialFrobeniusAdmissible_oneStepFun h)

/-! The components of `partialFrobeniusIsoOfOneBlock` are those of `iteratePartialFrobeniusIso`,
composed with an identity which comes from the unitor. The bundles of the two functors are matched
by unfolding `iteratePartialFrobenius` for one step. This is why the identities and the
associativity are applied as terms: `rw` does not find them before the unfolding. -/

private theorem iterateBundleTwistIso_oneStepFun_zero (E : GlobalShtuka ha c n x) :
    iterateBundleTwistIso (isPartialFrobeniusAdmissible_oneStepFun h) E 0 0 rfl (by omega)
      (by omega) = partialFrobeniusCastSuccIso h E 0 ≪≫ E.frobeniusIso.symm := by
  have hs := isPartialFrobeniusAdmissible_oneStepFun h
  have h₀ := iterateBundleIso_zero_hom (fun i hi ↦ hs (i + 1) (Nat.succ_lt_succ hi))
    ((partialFrobenius h).obj E) 0 Nat.two_pos
  have h₁ := iterateBundleIso_succ_hom hs E (j := 0) (i := 0) rfl Nat.one_pos
  have h₂ := iterateBundleTwistIso_zero_hom hs E (j := 0) rfl
  ext1
  rw [h₂, h₁, h₀, Iso.trans_hom, Iso.symm_hom]
  exact congrArg (· ≫ _) (Category.id_comp _)

private theorem iterateBundleTwistIso_oneStepFun_one (E : GlobalShtuka ha c n x) :
    iterateBundleTwistIso (isPartialFrobeniusAdmissible_oneStepFun h) E 1 1 rfl (by omega)
      (by omega) = partialFrobeniusLastIso h E := by
  have hs := isPartialFrobeniusAdmissible_oneStepFun h
  have h₀ := iterateBundleIso_zero_hom (fun i hi ↦ hs (i + 1) (Nat.succ_lt_succ hi))
    ((partialFrobenius h).obj E) 1 Nat.one_lt_two
  have h₁ := iterateBundleTwistIso_zero_hom (fun i hi ↦ hs (i + 1) (Nat.succ_lt_succ hi))
    ((partialFrobenius h).obj E) (j := 1) rfl
  have h₂ := iterateBundleTwistIso_succ_hom hs E (j := 1) (i := 0) rfl Nat.one_lt_two Nat.one_pos
  ext1
  rw [h₂, h₁, h₀]
  exact (congrArg (· ≫ _) (Category.id_comp _)).trans
    (partialFrobenius_obj_frobeniusIso_inv_comp_map h E)

@[simp]
theorem partialFrobeniusIsoOfOneBlock_hom_app_hom_hom_app_zero (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusIsoOfOneBlock h).hom.app E).hom.hom.app 0 =
      (partialFrobeniusCastSuccIso h E 0).hom ≫ E.frobeniusIso.inv ≫
        (frobeniusTwistIso f S ha).hom.app (E.chain.bundle 0).obj := by
  have h₀ := (iteratePartialFrobeniusIso_hom_app_hom_hom_app
    (isPartialFrobeniusAdmissible_oneStepFun h) E 0).trans
      (congrArg (·.hom ≫ _) (iterateBundleTwistIso_oneStepFun_zero h E))
  exact (Category.id_comp _).trans (h₀.trans (Category.assoc _ _ _))

@[simp]
theorem partialFrobeniusIsoOfOneBlock_hom_app_hom_hom_app_one (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusIsoOfOneBlock h).hom.app E).hom.hom.app 1 =
      (partialFrobeniusLastIso h E).hom ≫
        (frobeniusTwistIso f S ha).hom.app (E.chain.bundle 1).obj := by
  have h₀ := (iteratePartialFrobeniusIso_hom_app_hom_hom_app
    (isPartialFrobeniusAdmissible_oneStepFun h) E 1).trans
      (congrArg (·.hom ≫ _) (iterateBundleTwistIso_oneStepFun_one h E))
  exact (Category.id_comp _).trans h₀

@[simp]
theorem partialFrobeniusIsoOfOneBlock_inv_app_hom_hom_app_zero (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusIsoOfOneBlock h).inv.app E).hom.hom.app 0 =
      ((frobeniusTwistIso f S ha).inv.app (E.chain.bundle 0).obj ≫ E.frobeniusIso.hom) ≫
        (partialFrobeniusCastSuccIso h E 0).inv := by
  have h₀ := (iteratePartialFrobeniusIso_inv_app_hom_hom_app
    (isPartialFrobeniusAdmissible_oneStepFun h) E 0).trans
      (congrArg (_ ≫ Iso.inv ·) (iterateBundleTwistIso_oneStepFun_zero h E))
  exact (Category.comp_id _).trans (h₀.trans (Category.assoc _ _ _).symm)

@[simp]
theorem partialFrobeniusIsoOfOneBlock_inv_app_hom_hom_app_one (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusIsoOfOneBlock h).inv.app E).hom.hom.app 1 =
      (frobeniusTwistIso f S ha).inv.app (E.chain.bundle 1).obj ≫
        (partialFrobeniusLastIso h E).inv := by
  have h₀ := (iteratePartialFrobeniusIso_inv_app_hom_hom_app
    (isPartialFrobeniusAdmissible_oneStepFun h) E 1).trans
      (congrArg (_ ≫ Iso.inv ·) (iterateBundleTwistIso_oneStepFun_one h E))
  exact (Category.comp_id _).trans h₀

end OneBlock

section RotateLegs

variable {I : Type*} [Fintype I] (l : (I → Fin (m + 1)) × (I → (S ⟶ Over.mk f)))

/-- The iterates of `rotateLegs` are legs along which the partial Frobenius can be iterated. -/
theorem isPartialFrobeniusAdmissible_iterate_rotateLegs (r : ℕ) :
    IsPartialFrobeniusAdmissible ha ((rotateLegs ha)^[r] l).1 ((rotateLegs ha)^[r] l).2
      ((rotateLegs ha)^[r + 1] l).1 ((rotateLegs ha)^[r + 1] l).2 := by
  rw [Function.iterate_succ_apply']
  exact isPartialFrobeniusAdmissible_rotateLegs _

omit [Fintype I] in
/-- After `r ≤ m + 1` rotations, the legs in the first `r` blocks have been composed with `Frob_S`.
-/
theorem iterate_rotateLegs {r : ℕ} (hr : r ≤ m + 1) :
    (rotateLegs ha)^[r] l = (fun i ↦ l.1 i - Fin.ofNat (m + 1) r,
      fun i ↦ if (l.1 i : ℕ) < r then qPowerFrobeniusOver k a ha S ≫ l.2 i else l.2 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h (i : I) : l.1 i - Fin.ofNat (m + 1) r = 0 ↔ (l.1 i : ℕ) = r := by
      rw [sub_eq_zero, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h₁ : Fin.ofNat (m + 1) (r + 1) = Fin.ofNat (m + 1) r + 1 := by
      ext
      simp [Fin.val_add]
    rw [Function.iterate_succ_apply', ih (by omega)]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · rw [rotateLegs_fst, h₁, sub_sub]
    · simp only [rotateLegs_snd, h]
      grind

omit [Fintype I] in
/-- After `m + 1` rotations, the partition is the given one and every leg has been composed with
`Frob_S`. -/
theorem iterate_rotateLegs_self :
    (rotateLegs ha)^[m + 1] l = (l.1, fun i ↦ qPowerFrobeniusOver k a ha S ≫ l.2 i) := by
  rw [iterate_rotateLegs l le_rfl]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ite_eq_left (l.1 i).isLt)
  simp

end RotateLegs

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
