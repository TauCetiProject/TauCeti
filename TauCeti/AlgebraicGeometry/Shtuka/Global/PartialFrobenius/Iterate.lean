/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.BaseChange
public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.Basic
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
  {I : Type*} [Fintype I] {m n : ℕ} {ha : Nat.card k = p ^ a}

/-- The `r`-fold composite of partial Frobenius functors, along a sequence of legs `x r` and
partitions `c r` of them into `m + 1` blocks, each obtained from the previous one by a rotation. -/
@[expose]
def iteratePartialFrobenius {c : ℕ → I → Fin (m + 1)} {x : ℕ → I → (S ⟶ Over.mk f)}
    (h : ∀ r, IsLegRotation ha (c r) (x r) (c (r + 1)) (x (r + 1))) :
    ∀ r, GlobalShtuka ha (c 0) n (x 0) ⥤ GlobalShtuka ha (c r) n (x r)
  | 0 => 𝟭 _
  | r + 1 => partialFrobenius (h 0) ⋙ iteratePartialFrobenius (fun r ↦ h (r + 1)) r

variable {c : ℕ → I → Fin (m + 1)} {x : ℕ → I → (S ⟶ Over.mk f)}

/-- After `r` rotations, the `(i - r)`-th block of legs is the `i`-th block of the given legs: away
from the former, the `i`-th modification is defined. -/
theorem legsCompl_iterate_le (h : ∀ r, IsLegRotation ha (c r) (x r) (c (r + 1)) (x (r + 1)))
    {r j i : ℕ} (hr : j + r = i) (hi : i < m + 1) :
    legsCompl (c r) (x r) ⟨j, by omega⟩ ≤ legsCompl (c 0) (x 0) ⟨i, hi⟩ := by
  induction r generalizing j with
  | zero => subst hr; exact le_rfl
  | succ r ih => exact ((h r).castSucc_le ⟨j, by omega⟩).trans (ih (j := j + 1) (by omega))

/-- After `r` rotations, the `(i + m + 1 - r)`-th block of legs is the Frobenius twist of the `i`-th
block of the given legs: away from the former, the twist of the `i`-th modification is defined. -/
theorem legsCompl_iterate_le_preimage
    (h : ∀ r, IsLegRotation ha (c r) (x r) (c (r + 1)) (x (r + 1)))
    {r j i : ℕ} (hr : j + r = i + (m + 1)) (hj : j < m + 1) (hi : i < m + 1) :
    legsCompl (c r) (x r) ⟨j, hj⟩ ≤
      Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ
        legsCompl (c 0) (x 0) ⟨i, hi⟩ := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    obtain hj' | rfl : j < m ∨ j = m := by omega
    · exact ((h r).castSucc_le ⟨j, hj'⟩).trans (ih (j := j + 1) (by omega) (by omega))
    · exact (h r).last_le.trans (Scheme.Hom.preimage_mono _
        (legsCompl_iterate_le h (j := 0) (by omega) hi))

/-- The first bundles of the `r`-fold partial Frobenius of a shtuka: the `j`-th bundle is
`E_{j + r}` if `j + r ≤ m + 1`. -/
def iterateBundleIso {c : ℕ → I → Fin (m + 1)} {x : ℕ → I → (S ⟶ Over.mk f)}
    (h : ∀ r, IsLegRotation ha (c r) (x r) (c (r + 1)) (x (r + 1)))
    (E : GlobalShtuka ha (c 0) n (x 0)) :
    ∀ (r j i : ℕ) (_ : j + r = i) (hi : i < m + 2),
      (((iteratePartialFrobenius h r).obj E).chain.bundle ⟨j, by omega⟩).obj ≅
        (E.chain.bundle ⟨i, hi⟩).obj
  | 0, _, _, hr, _ => eqToIso (by subst hr; rfl)
  | _ + 1, _, 0, hr, _ => absurd hr (by omega)
  | r + 1, j, i + 1, hr, hi =>
    iterateBundleIso (fun r ↦ h (r + 1)) ((partialFrobenius (h 0)).obj E) r j i (by omega)
      (by omega) ≪≫ partialFrobeniusCastSuccIso (h 0) E ⟨i, by omega⟩

/-- The last bundles of the `r`-fold partial Frobenius of a shtuka: the `j`-th bundle is `E_i^τ` if
`j + r = i + (m + 1)`. -/
def iterateBundleTwistIso {c : ℕ → I → Fin (m + 1)} {x : ℕ → I → (S ⟶ Over.mk f)}
    (h : ∀ r, IsLegRotation ha (c r) (x r) (c (r + 1)) (x (r + 1)))
    (E : GlobalShtuka ha (c 0) n (x 0)) :
    ∀ (r j i : ℕ) (_ : j + r = i + (m + 1)) (hj : j < m + 2) (hi : i < m + 2),
      (((iteratePartialFrobenius h r).obj E).chain.bundle ⟨j, hj⟩).obj ≅
        (frobeniusTwist f S ha).obj (E.chain.bundle ⟨i, hi⟩).obj
  | r, j, 0, hr, _, _ =>
    iterateBundleIso h E r j (m + 1) (by omega) (by omega) ≪≫ E.frobeniusIso.symm
  | 0, _, _ + 1, hr, _, _ => absurd hr (by omega)
  | r + 1, j, i + 1, hr, hj, hi =>
    iterateBundleTwistIso (fun r ↦ h (r + 1)) ((partialFrobenius (h 0)).obj E) r j i (by omega)
      hj (by omega) ≪≫
        (frobeniusTwist f S ha).mapIso (partialFrobeniusCastSuccIso (h 0) E ⟨i, by omega⟩)
termination_by structural _ _ i => i

section

variable (h : ∀ r, IsLegRotation ha (c r) (x r) (c (r + 1)) (x (r + 1)))

theorem iterateBundleIso_zero_hom (E : GlobalShtuka ha (c 0) n (x 0)) (j : ℕ) (hj : j < m + 2) :
    (iterateBundleIso h E 0 j j rfl hj).hom = 𝟙 (E.chain.bundle ⟨j, hj⟩).obj := (rfl)

theorem iterateBundleIso_succ_hom (E : GlobalShtuka ha (c 0) n (x 0)) {r j i : ℕ}
    (hr : j + r = i) (hi : i < m + 1) :
    (iterateBundleIso h E (r + 1) j (i + 1) (by omega) (by omega)).hom =
      (iterateBundleIso (fun r ↦ h (r + 1)) ((partialFrobenius (h 0)).obj E) r j i hr
        (by omega)).hom ≫ (partialFrobeniusCastSuccIso (h 0) E ⟨i, hi⟩).hom := (rfl)

theorem iterateBundleTwistIso_zero_hom (E : GlobalShtuka ha (c 0) n (x 0)) {r j : ℕ}
    (hr : j + r = m + 1) :
    (iterateBundleTwistIso h E r j 0 (by omega) (by omega) (by omega)).hom =
      (iterateBundleIso h E r j (m + 1) hr (by omega)).hom ≫ E.frobeniusIso.inv := (rfl)

theorem iterateBundleTwistIso_succ_hom (E : GlobalShtuka ha (c 0) n (x 0)) {r j i : ℕ}
    (hr : j + r = i + (m + 1)) (hj : j < m + 2) (hi : i < m + 1) :
    (iterateBundleTwistIso h E (r + 1) j (i + 1) (by omega) hj (by omega)).hom =
      (iterateBundleTwistIso (fun r ↦ h (r + 1)) ((partialFrobenius (h 0)).obj E) r j i hr hj
        (by omega)).hom ≫
          (frobeniusTwist f S ha).map (partialFrobeniusCastSuccIso (h 0) E ⟨i, hi⟩).hom := (rfl)

/-- `iterateBundleIso` is natural in the shtuka. -/
theorem iterateBundleIso_naturality {E F : GlobalShtuka ha (c 0) n (x 0)} (φ : E ⟶ F)
    {r j i : ℕ} (hr : j + r = i) (hi : i < m + 2) :
    ((iteratePartialFrobenius h r).map φ).hom.hom.app ⟨j, by omega⟩ ≫
        (iterateBundleIso h F r j i hr hi).hom =
      (iterateBundleIso h E r j i hr hi).hom ≫ φ.hom.hom.app ⟨i, hi⟩ := by
  induction r generalizing j i c x with
  | zero =>
    subst hr
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ r ih =>
    obtain _ | i := i
    · omega
    · exact ((CommSq.mk (ih (fun r ↦ h (r + 1)) ((partialFrobenius (h 0)).map φ) (j := j)
        (i := i) (by omega) (by omega))).vert_comp
          ⟨partialFrobenius_map_hom_hom_app_castSucc (h 0) φ ⟨i, by omega⟩⟩).w

/-- Pasting of two squares whose vertical sides are images of morphisms under a functor. It is
stated in general categories, since the bundles of an iterated partial Frobenius agree with those of
the next one only after unfolding. -/
private theorem map_comp_square {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    {P P' P'' Q Q' Q'' : A} {s : F.obj P ⟶ F.obj Q} {s' : F.obj P' ⟶ F.obj Q'}
    {s'' : F.obj P'' ⟶ F.obj Q''} {u : P ⟶ P'} {u' : P' ⟶ P''} {v : Q ⟶ Q'} {v' : Q' ⟶ Q''}
    (h : CommSq s (F.map u) (F.map v) s') (h' : CommSq s' (F.map u') (F.map v') s'') :
    CommSq s (F.map (u ≫ u')) (F.map (v ≫ v')) s'' := by
  simpa using h.vert_comp h'

/-- The first modifications of the `r`-fold partial Frobenius of a shtuka are those of the shtuka.
-/
theorem commSq_iterateBundleIso_modification (E : GlobalShtuka ha (c 0) n (x 0))
    {r j i : ℕ} (hr : j + r = i) (hi : i < m + 1) :
    CommSq (((iteratePartialFrobenius h r).obj E).chain.modification ⟨j, by omega⟩).hom
      ((FiniteLocallyFreeSheaf.pullback _).map (iterateBundleIso h E r j i hr (by omega)).hom)
      ((FiniteLocallyFreeSheaf.pullback _).map
        (iterateBundleIso h E r (j + 1) (i + 1) (by omega) (by omega)).hom)
      (restrictOpenHom (legsCompl_iterate_le h hr hi) (E.chain.modification ⟨i, hi⟩).hom) := by
  induction r generalizing j i c x with
  | zero =>
    subst hr
    exact ⟨(Functor.map_id_comp_eq_comp_map_id _ _ (restrictOpenHom_rfl _)).symm⟩
  | succ r ih =>
    obtain _ | i := i
    · omega
    · have h₂ := CommSq.restrictOpenHom
        (legsCompl_iterate_le (fun r ↦ h (r + 1)) (r := r) (j := j) (i := i) (by omega)
          (by omega)) ⟨partialFrobenius_obj_modification_castSucc (h 0) E ⟨i, by omega⟩⟩
      rw [restrictOpenHom_trans] at h₂
      exact map_comp_square (ih (fun r ↦ h (r + 1)) ((partialFrobenius (h 0)).obj E) (j := j)
        (i := i) (by omega) (by omega)) h₂

/-- The last modifications of the `r`-fold partial Frobenius of a shtuka are the Frobenius twists of
those of the shtuka. -/
theorem commSq_iterateBundleTwistIso_modification (E : GlobalShtuka ha (c 0) n (x 0))
    {r j i : ℕ} (hr : j + r = i + (m + 1)) (hj : j < m + 1) (hi : i < m + 1) :
    CommSq (((iteratePartialFrobenius h r).obj E).chain.modification ⟨j, hj⟩).hom
      ((FiniteLocallyFreeSheaf.pullback _).map
        (iterateBundleTwistIso h E r j i hr (by omega) (by omega)).hom)
      ((FiniteLocallyFreeSheaf.pullback _).map
        (iterateBundleTwistIso h E r (j + 1) (i + 1) (by omega) (by omega) (by omega)).hom)
      (pullbackOpenHom _ (legsCompl_iterate_le_preimage h hr hj hi)
        (E.chain.modification ⟨i, hi⟩).hom) := by
  induction i generalizing r c x with
  | zero =>
    obtain _ | r := r
    · omega
    have sq := map_comp_square (commSq_iterateBundleIso_modification (fun r ↦ h (r + 1))
        ((partialFrobenius (h 0)).obj E) (r := r) (j := j) (i := m) (by omega) (by omega))
      (CommSq.restrictOpenHom (legsCompl_iterate_le (fun r ↦ h (r + 1)) (by omega) (by omega))
        ⟨partialFrobenius_obj_modification_last (h 0) E⟩)
    rw [restrictOpenHom_closingIso_hom, closingIso_hom] at sq
    have hv := congrArg ((iterateBundleIso (fun r ↦ h (r + 1)) ((partialFrobenius (h 0)).obj E) r
      (j + 1) (m + 1) (by omega) (by omega)).hom ≫ ·)
        (partialFrobenius_obj_frobeniusIso_inv_comp_map (h 0) E)
    exact ⟨(congrArg (fun v ↦ _ ≫ (FiniteLocallyFreeSheaf.pullback _).map v)
      ((Category.assoc _ _ _).trans hv)).trans (sq.w.trans (Functor.map_comp_assoc _ _ _ _).symm)⟩
  | succ i ih =>
    obtain _ | r := r
    · omega
    have h₂ := CommSq.pullbackOpenHom _
      (legsCompl_iterate_le_preimage (fun r ↦ h (r + 1)) (r := r) (j := j) (i := i) (by omega) hj
        (by omega)) ⟨partialFrobenius_obj_modification_castSucc (h 0) E ⟨i, by omega⟩⟩
    rw [Scheme.Hom.pullbackOpenHom_restrictOpenHom] at h₂
    exact map_comp_square (ih (fun r ↦ h (r + 1)) ((partialFrobenius (h 0)).obj E) (r := r)
      (by omega) (by omega)) h₂

/-- The Frobenius isomorphism of the `r`-fold partial Frobenius of a shtuka is the identity of
`E_r^τ`. -/
theorem iteratePartialFrobenius_obj_frobeniusIso_hom (E : GlobalShtuka ha (c 0) n (x 0)) {r : ℕ}
    (hr : r < m + 2) :
    ((iteratePartialFrobenius h r).obj E).frobeniusIso.hom ≫
        (iterateBundleTwistIso h E r (m + 1) r (by omega) (by omega) hr).hom =
      (frobeniusTwist f S ha).map (iterateBundleIso h E r 0 r (by omega) hr).hom := by
  induction r generalizing c x with
  | zero =>
    have h₀ : E.frobeniusIso.hom ≫ 𝟙 _ ≫ E.frobeniusIso.inv =
        (frobeniusTwist f S ha).map (𝟙 _) := by
      simp
    -- For `r = 0` all isomorphisms of bundles are identities, by definition.
    exact h₀
  | succ r ih =>
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (ih (fun r ↦ h (r + 1)) ((partialFrobenius (h 0)).obj E) (by omega)))).trans
        (Functor.map_comp _ _ _).symm

/-- `iterateBundleTwistIso` is natural in the shtuka. -/
theorem iterateBundleTwistIso_naturality {E F : GlobalShtuka ha (c 0) n (x 0)} (φ : E ⟶ F)
    {r j i : ℕ} (hr : j + r = i + (m + 1)) (hj : j < m + 2) (hi : i < m + 2) :
    ((iteratePartialFrobenius h r).map φ).hom.hom.app ⟨j, hj⟩ ≫
        (iterateBundleTwistIso h F r j i hr hj hi).hom =
      (iterateBundleTwistIso h E r j i hr hj hi).hom ≫
        (frobeniusTwist f S ha).map (φ.hom.hom.app ⟨i, hi⟩) := by
  induction i generalizing r c x with
  | zero =>
    exact ((CommSq.mk (iterateBundleIso_naturality h φ (r := r) (j := j) (i := m + 1) (by omega)
      (by omega))).vert_comp (CommSq.mk (frobeniusIso_hom_app_last φ).symm).flip.horiz_inv.flip).w
  | succ i ih =>
    obtain _ | r := r
    · omega
    exact ((CommSq.mk (ih (fun r ↦ h (r + 1)) ((partialFrobenius (h 0)).map φ) (r := r)
      (by omega) (by omega))).vert_comp ((CommSq.mk
        (partialFrobenius_map_hom_hom_app_castSucc (h 0) φ ⟨i, by omega⟩)).map
          (frobeniusTwist f S ha))).w

/-! ### The total Frobenius -/

include h in
/-- After `m + 1` rotations every leg has been composed with `Frob_S` once: the legs satisfy the
condition for base change along `Frob_S`. -/
theorem legsCompl_iterate_le_baseChangeMap_preimage (j : Fin (m + 1)) :
    legsCompl (c (m + 1)) (x (m + 1)) j ≤
      baseChangeMap f (qPowerFrobeniusOver k a ha S) ⁻¹ᵁ legsCompl (c 0) (x 0) j :=
  (legsCompl_iterate_le_preimage h rfl j.isLt j.isLt).trans
    (by rw [partialFrobenius_eq_baseChangeMap])

/-- The isomorphism of chains underlying `iteratePartialFrobeniusIso`. -/
private def iterateChainIso (E : GlobalShtuka ha (c 0) n (x 0)) :
    ((iteratePartialFrobenius h (m + 1)).obj E).chain ≅
      ((baseChange (qPowerFrobeniusOver k a ha S)
        (legsCompl_iterate_le_baseChangeMap_preimage h)).obj E).chain :=
  ModificationChain.isoMk (fun j ↦ iterateBundleTwistIso h E (m + 1) j j rfl j.isLt j.isLt ≪≫
      (frobeniusTwistIso f S ha).app _)
    fun j ↦ (map_comp_square
      (commSq_iterateBundleTwistIso_modification h E (r := m + 1) rfl j.isLt j.isLt)
      ⟨FiniteLocallyFreeSheaf.pullbackOpenHom_comp_map_frobeniusTwistIso_hom_app _
        (legsCompl_iterate_le_baseChangeMap_preimage h j) _⟩).w

/-- Compatibility of `iterateChainIso` with the Frobenius isomorphisms, for abstract bundles. -/
private theorem comp_comp_frobeniusTwistIso_hom_app
    {P P' E₀ E₁ : FiniteLocallyFreeSheaf (pullback S.hom f)}
    {r : (frobeniusTwist f S ha).obj P ⟶ P'} {α : P ⟶ E₁}
    {u : P' ⟶ (frobeniusTwist f S ha).obj E₁} (e : (frobeniusTwist f S ha).obj E₀ ≅ E₁)
    (h : r ≫ u = (frobeniusTwist f S ha).map α) :
    r ≫ u ≫ (frobeniusTwistIso f S ha).hom.app E₁ =
      (frobeniusTwist f S ha).map ((α ≫ e.inv) ≫ (frobeniusTwistIso f S ha).hom.app E₀) ≫
        (frobeniusBaseChangeIso f ha (qPowerFrobeniusOver k a ha S)).hom.app E₀ ≫
          (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map
            e.hom := by
  rw [reassoc_of% h, Functor.map_comp, Category.assoc,
    map_frobeniusTwistIso_hom_app_comp_frobeniusBaseChangeIso_hom_app_comp_map]
  simp

/-- **The partial Frobenius functors compose to the total Frobenius.** Applying the partial
Frobenius once for each of the `m + 1` blocks of legs is base change along the `q`-power Frobenius
of `S`. -/
def iteratePartialFrobeniusIso :
    iteratePartialFrobenius (n := n) h (m + 1) ≅ baseChange (qPowerFrobeniusOver k a ha S)
      (legsCompl_iterate_le_baseChangeMap_preimage h) :=
  natIsoMk (NatIso.ofComponents (iterateChainIso h) fun {E F} φ ↦ by
    ext1 j
    exact ((CommSq.mk
      (iterateBundleTwistIso_naturality h φ (r := m + 1) rfl j.isLt j.isLt)).vert_comp
        ⟨(frobeniusTwistIso f S ha).hom.naturality (φ.hom.hom.app j)⟩).w) fun E ↦ by
    rw [baseChange_obj_frobeniusIso]
    exact comp_comp_frobeniusTwistIso_hom_app E.frobeniusIso
      (iteratePartialFrobenius_obj_frobeniusIso_hom h E (r := m + 1) (by omega))

@[simp]
theorem iteratePartialFrobeniusIso_hom_app_hom_hom_app (E : GlobalShtuka ha (c 0) n (x 0))
    (j : Fin (m + 2)) :
    ((iteratePartialFrobeniusIso h).hom.app E).hom.hom.app j =
      (iterateBundleTwistIso h E (m + 1) j j rfl j.isLt j.isLt).hom ≫
        (frobeniusTwistIso f S ha).hom.app (E.chain.bundle j).obj :=
  congrArg (ModificationChain.Hom.app · j) (natIsoMk_hom_app_hom_hom _ _ E)

@[simp]
theorem iteratePartialFrobeniusIso_inv_app_hom_hom_app (E : GlobalShtuka ha (c 0) n (x 0))
    (j : Fin (m + 2)) :
    ((iteratePartialFrobeniusIso h).inv.app E).hom.hom.app j =
      (frobeniusTwistIso f S ha).inv.app (E.chain.bundle j).obj ≫
        (iterateBundleTwistIso h E (m + 1) j j rfl j.isLt j.isLt).inv :=
  congrArg (ModificationChain.Hom.app · j) (natIsoMk_inv_app_hom_hom _ _ E)

end

section OneBlock

variable {I' : Type*} [Fintype I'] {c : I → Fin 1} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin 1} {x' : I' → (S ⟶ Over.mk f)} (h : IsLegRotation ha c x c' x')

include h in
/-- For a single block of legs, legs that are allowed for the partial Frobenius are allowed for base
change along `Frob_S`. -/
theorem IsLegRotation.legsCompl_le_baseChangeMap_preimage (j : Fin 1) :
    legsCompl c' x' j ≤ baseChangeMap f (qPowerFrobeniusOver k a ha S) ⁻¹ᵁ legsCompl c x j := by
  rw [Subsingleton.elim j 0, ← partialFrobenius_eq_baseChangeMap]
  exact h.last_le

/-- Transport of a closing isomorphism along isomorphisms `a` and `b`. -/
private theorem comp_map_inv_eq {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B}
    {P P' Q Q' R : A} (a : P ≅ P') (b : Q ≅ Q') (e : P ≅ R) {s : F.obj P ⟶ F.obj Q}
    {s' : F.obj P' ⟶ F.obj Q'} (h : s ≫ F.map b.hom = F.map a.hom ≫ s') :
    s' ≫ F.map b.inv = F.map (a.inv ≫ e.hom) ≫ F.map e.inv ≫ s := by
  rw [← cancel_epi (F.map a.hom), ← Category.assoc, ← h]
  simp [← Functor.map_comp, ← Functor.map_comp_assoc]

/-- Compatibility of `partialFrobeniusObjIsoOfOneBlock` with the Frobenius isomorphisms, for
abstract bundles. -/
private theorem comp_frobeniusTwistIso_inv_app {P Q : FiniteLocallyFreeSheaf (pullback S.hom f)}
    (e : (frobeniusTwist f S ha).obj P ⟶ Q) :
    ((frobeniusBaseChangeIso f ha (qPowerFrobeniusOver k a ha S)).hom.app P ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (qPowerFrobeniusOver k a ha S))).map e) ≫
          (frobeniusTwistIso f S ha).inv.app Q =
      (frobeniusTwist f S ha).map ((frobeniusTwistIso f S ha).inv.app P ≫ e) := by
  rw [← cancel_epi ((frobeniusTwist f S ha).map ((frobeniusTwistIso f S ha).hom.app P)),
    ← Category.assoc, map_frobeniusTwistIso_hom_app_comp_frobeniusBaseChangeIso_hom_app_comp_map,
    ← Functor.map_comp]
  simp

/-- The first bundle of the base change of `E₀ ⤳ E₁ ≅ E₀^τ` along `Frob_S` is `E₁`. -/
private def oneBlockIso (E : GlobalShtuka ha c n x) :
    ∀ j : Fin 1, (((baseChange (qPowerFrobeniusOver k a ha S)
        h.legsCompl_le_baseChangeMap_preimage).obj E).chain.bundle j.castSucc).obj ≅
      (E.chain.bundle j.succ).obj
  | 0 => (frobeniusTwistIso f S ha).symm.app (E.chain.bundle 0).obj ≪≫ E.frobeniusIso

/-- The object part of `partialFrobeniusIsoOfOneBlock`. -/
private def partialFrobeniusObjIsoOfOneBlock (E : GlobalShtuka ha c n x) :
    (baseChange (qPowerFrobeniusOver k a ha S) h.legsCompl_le_baseChangeMap_preimage).obj E ≅
      (partialFrobenius h).obj E :=
  isoPartialFrobeniusObjMk (oneBlockIso h E)
    ((frobeniusTwistIso f S ha).symm.app (E.chain.bundle 1).obj) (fun j ↦ j.elim0)
    (by
      have sq := (CommSq.mk
        (FiniteLocallyFreeSheaf.pullbackOpenHom_comp_map_frobeniusTwistIso_hom_app h.last_le
          (h.legsCompl_le_baseChangeMap_preimage 0) (E.chain.modification 0).hom))
      rw [closingIso_hom]
      exact comp_map_inv_eq ((frobeniusTwistIso f S ha).app _) ((frobeniusTwistIso f S ha).app _)
        E.frobeniusIso sq.w)
    (by
      rw [baseChange_obj_frobeniusIso]
      exact comp_frobeniusTwistIso_inv_app E.frobeniusIso.hom)

/-- **For a single block of legs, the partial Frobenius is the total Frobenius**, that is, base
change along the `q`-power Frobenius of `S`. This applies in particular to shtukas with one leg. -/
def partialFrobeniusIsoOfOneBlock :
    partialFrobenius (n := n) h ≅
      baseChange (qPowerFrobeniusOver k a ha S) h.legsCompl_le_baseChangeMap_preimage :=
  (NatIso.ofComponents (partialFrobeniusObjIsoOfOneBlock h) fun g ↦
    comp_isoPartialFrobeniusObjMk_hom _ _ _ _ _ _ _ _ _ _
      (fun | 0 => ((CommSq.mk
        ((frobeniusTwistIso f S ha).inv.naturality (g.hom.hom.app 0))).vert_comp
          (CommSq.mk (frobeniusIso_hom_app_last g).symm)).w)
      ((frobeniusTwistIso f S ha).inv.naturality (g.hom.hom.app 1))).symm

@[simp]
theorem partialFrobeniusIsoOfOneBlock_hom_app_hom_hom_app_zero (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusIsoOfOneBlock h).hom.app E).hom.hom.app 0 =
      (partialFrobeniusCastSuccIso h E 0).hom ≫ E.frobeniusIso.inv ≫
        (frobeniusTwistIso f S ha).hom.app (E.chain.bundle 0).obj :=
  isoPartialFrobeniusObjMk_inv_app_castSucc _ _ _ _ _ 0

@[simp]
theorem partialFrobeniusIsoOfOneBlock_hom_app_hom_hom_app_one (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusIsoOfOneBlock h).hom.app E).hom.hom.app 1 =
      (partialFrobeniusLastIso h E).hom ≫
        (frobeniusTwistIso f S ha).hom.app (E.chain.bundle 1).obj :=
  isoPartialFrobeniusObjMk_inv_app_last ..

@[simp]
theorem partialFrobeniusIsoOfOneBlock_inv_app_hom_hom_app_zero (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusIsoOfOneBlock h).inv.app E).hom.hom.app 0 =
      ((frobeniusTwistIso f S ha).inv.app (E.chain.bundle 0).obj ≫ E.frobeniusIso.hom) ≫
        (partialFrobeniusCastSuccIso h E 0).inv :=
  isoPartialFrobeniusObjMk_hom_app_castSucc _ _ _ _ _ 0

@[simp]
theorem partialFrobeniusIsoOfOneBlock_inv_app_hom_hom_app_one (E : GlobalShtuka ha c n x) :
    ((partialFrobeniusIsoOfOneBlock h).inv.app E).hom.hom.app 1 =
      (frobeniusTwistIso f S ha).inv.app (E.chain.bundle 1).obj ≫
        (partialFrobeniusLastIso h E).inv :=
  isoPartialFrobeniusObjMk_hom_app_last ..

end OneBlock

section RotateLegs

variable (l : (I → Fin (m + 1)) × (I → (S ⟶ Over.mk f)))

/-- The iterates of `rotateLegs` are legs along which the partial Frobenius can be iterated. -/
theorem isLegRotation_iterate_rotateLegs (r : ℕ) :
    IsLegRotation ha ((rotateLegs ha)^[r] l).1 ((rotateLegs ha)^[r] l).2
      ((rotateLegs ha)^[r + 1] l).1 ((rotateLegs ha)^[r + 1] l).2 := by
  rw [Function.iterate_succ_apply']
  exact isLegRotation_rotateLegs _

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
