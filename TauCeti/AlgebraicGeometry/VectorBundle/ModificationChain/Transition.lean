/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Coarsen

/-!
# Comparing any two bundles of a chain of modifications

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` be a chain of modifications of vector bundles on a scheme `X`, where
`E_l ⤳ E_{l + 1}` is an isomorphism over an open `U_l`. For two indices `a` and `b`, in either
order, all modifications between `E_a` and `E_b` are defined over the intersection of the `U_l` with
`min a b ≤ l < max a b` (`TauCeti.AlgebraicGeometry.ModificationChain.transitionOpen`). Over every
open `W` contained in it, the modifications and their inverses compose to an isomorphism
`E_a|_W ≅ E_b|_W` (`TauCeti.AlgebraicGeometry.ModificationChain.transition`).

For `a ≤ b` this is `TauCeti.AlgebraicGeometry.ModificationChain.composite`. The transition
isomorphisms satisfy the cocycle identity for any three indices, without conditions on their order.
They are therefore convenient as gluing data.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.transitionOpen`: the open over which all
  modifications between two bundles are defined;
* `TauCeti.AlgebraicGeometry.ModificationChain.transition`: the transition isomorphism;
* `TauCeti.AlgebraicGeometry.ModificationChain.transition_trans`: the cocycle identity;
* `TauCeti.AlgebraicGeometry.ModificationChain.pullbackOpenHom_transition_hom`: the transition
  isomorphisms are compatible with pullback along morphisms of schemes;
* `TauCeti.AlgebraicGeometry.ModificationChain.transition_coarsen_obj`: the transition isomorphisms
  of a chain obtained by forgetting bundles are those of the given chain.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.ModificationChain

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.Hom
open Scheme.Opens (ι)

universe u

noncomputable section

variable {X Y : Scheme.{u}} {n k k' : ℕ} {U : Fin k → X.Opens} {a b c : Fin (k + 1)}

/-! ### The open over which two bundles are compared -/

section TransitionOpen

/-- The intersection of the opens `U_l` with `min a b ≤ l < max a b`. For a chain of modifications
along the `U_l`, all modifications between `E_a` and `E_b` are defined over it. -/
def transitionOpen (U : Fin k → X.Opens) (a b : Fin (k + 1)) : X.Opens :=
  ({l | min a b ≤ l.castSucc ∧ l.castSucc < max a b} : Finset (Fin k)).inf U

theorem le_transitionOpen_iff {W : X.Opens} : W ≤ transitionOpen U a b ↔
    ∀ l : Fin k, min a b ≤ l.castSucc → l.castSucc < max a b → W ≤ U l := by
  simp [transitionOpen]

theorem le_transitionOpen_iff_of_le (hab : a ≤ b) {W : X.Opens} : W ≤ transitionOpen U a b ↔
    ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l := by
  rw [le_transitionOpen_iff, min_eq_left hab, max_eq_right hab]

@[simp]
theorem mem_transitionOpen {z : X} : z ∈ transitionOpen U a b ↔
    ∀ l : Fin k, min a b ≤ l.castSucc → l.castSucc < max a b → z ∈ U l := by
  rw [transitionOpen, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
  simp

theorem transitionOpen_comm (a b : Fin (k + 1)) :
    transitionOpen U a b = transitionOpen U b a := by
  rw [transitionOpen, transitionOpen, min_comm, max_comm]

@[simp]
theorem transitionOpen_self (a : Fin (k + 1)) : transitionOpen U a a = ⊤ :=
  top_le_iff.mp <| (le_transitionOpen_iff_of_le le_rfl).mpr fun _ h₁ h₂ ↦
    absurd h₂ (not_lt.mpr h₁)

@[simp]
theorem transitionOpen_castSucc_succ (l : Fin k) :
    transitionOpen U l.castSucc l.succ = U l := by
  refine le_antisymm ((le_transitionOpen_iff_of_le l.castSucc_le_succ).mp le_rfl l le_rfl
    l.castSucc_lt_succ) ((le_transitionOpen_iff_of_le l.castSucc_le_succ).mpr fun l' h₁ h₂ ↦ ?_)
  obtain rfl : l = l' := Fin.castSucc_injective _
    (le_antisymm h₁ (Fin.le_castSucc_iff.mpr h₂))
  exact le_rfl

/-- If `E_a` can be compared with `E_b`, and `E_b` with `E_c`, then `E_a` can be compared with
`E_c`. -/
theorem transitionOpen_inf_transitionOpen_le (a b c : Fin (k + 1)) :
    transitionOpen U a b ⊓ transitionOpen U b c ≤ transitionOpen U a c := by
  refine le_transitionOpen_iff.mpr fun l h₁ h₂ ↦ ?_
  have h : (min a b ≤ l.castSucc ∧ l.castSucc < max a b) ∨
      (min b c ≤ l.castSucc ∧ l.castSucc < max b c) := by
    grind
  exact h.elim (fun h ↦ inf_le_left.trans (le_transitionOpen_iff.mp le_rfl l h.1 h.2))
    fun h ↦ inf_le_right.trans (le_transitionOpen_iff.mp le_rfl l h.1 h.2)

theorem le_transitionOpen_trans {W : X.Opens} (h₁ : W ≤ transitionOpen U a b)
    (h₂ : W ≤ transitionOpen U b c) : W ≤ transitionOpen U a c :=
  (le_inf h₁ h₂).trans (transitionOpen_inf_transitionOpen_le a b c)

/-- If a chain along the `U_l` can be pulled back along `g` to a chain along the `U'_l`, then the
bundles of the pullback can be compared only over the preimage of the open where those of the given
chain can. -/
theorem transitionOpen_le_preimage_transitionOpen (g : Y ⟶ X) {U' : Fin k → Y.Opens}
    (hU : ∀ l, U' l ≤ g ⁻¹ᵁ U l) (a b : Fin (k + 1)) :
    transitionOpen U' a b ≤ g ⁻¹ᵁ transitionOpen U a b := fun _ hz ↦
  mem_transitionOpen.mpr fun l h₁ h₂ ↦ hU l (mem_transitionOpen.mp hz l h₁ h₂)

variable {V : Fin k' → X.Opens} (s : Fin (k' + 1) →o Fin (k + 1))

/-- If each `V_j` lies in the `U_l` with `s j ≤ l < s (j + 1)`, then the bundles with indices `s a`
and `s b` of a chain along the `U_l` can be compared where the bundles with indices `a` and `b` of a
chain along the `V_j` can. -/
theorem transitionOpen_le_transitionOpen_map (hV : ∀ (j : Fin k') (l : Fin k),
    s j.castSucc ≤ l.castSucc → l.castSucc < s j.succ → V j ≤ U l) (a b : Fin (k' + 1)) :
    transitionOpen V a b ≤ transitionOpen U (s a) (s b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [transitionOpen_comm a, transitionOpen_comm (s a)]
    exact this b a (le_of_not_ge hab)
  · exact (le_transitionOpen_iff_of_le (s.monotone hab)).mpr
      (Fin.le_of_forall_adjacent_le hV hab ((le_transitionOpen_iff_of_le hab).mp le_rfl))

/-- If each `V_j` contains the intersection of the `U_l` with `s j ≤ l < s (j + 1)`, then the
bundles with indices `a` and `b` of a chain along the `V_j` can be compared where the bundles with
indices `s a` and `s b` of a chain along the `U_l` can. -/
theorem transitionOpen_map_le_transitionOpen
    (hV : ∀ j : Fin k', transitionOpen U (s j.castSucc) (s j.succ) ≤ V j) (a b : Fin (k' + 1)) :
    transitionOpen U (s a) (s b) ≤ transitionOpen V a b := by
  wlog hab : a ≤ b generalizing a b
  · rw [transitionOpen_comm a, transitionOpen_comm (s a)]
    exact this b a (le_of_not_ge hab)
  refine (le_transitionOpen_iff_of_le hab).mpr fun j h₁ h₂ ↦ le_trans ?_ (hV j)
  exact (le_transitionOpen_iff_of_le (s.monotone j.castSucc_le_succ)).mpr fun l h₃ h₄ ↦
    (le_transitionOpen_iff_of_le (s.monotone hab)).mp le_rfl l ((s.monotone h₁).trans h₃)
      (h₄.trans_le (s.monotone (Fin.castSucc_lt_iff_succ_le.mp h₂)))

end TransitionOpen

/-! ### The transition isomorphisms -/

section Transition

variable (C : ModificationChain n U) {W : X.Opens}

/-- **The transition isomorphism** `E_a|_W ≅ E_b|_W` of a chain `E₀ ⤳ ⋯ ⤳ E_k`, for any two indices
`a` and `b` and an open `W` over which all modifications between `E_a` and `E_b` are defined. It is
the composite of these modifications for `a ≤ b` (`transition_of_le`) and the inverse of the
composite for `b ≤ a` (`transition_of_ge`). -/
def transition (hW : W ≤ transitionOpen U a b) :
    (FiniteLocallyFreeSheaf.pullback (ι W)).obj (C.bundle a).obj ≅
      (FiniteLocallyFreeSheaf.pullback (ι W)).obj (C.bundle b).obj :=
  if hab : a ≤ b then C.composite W hab ((le_transitionOpen_iff_of_le hab).mp hW)
  else (C.composite W (le_of_not_ge hab) ((le_transitionOpen_iff_of_le (le_of_not_ge hab)).mp
    (hW.trans (transitionOpen_comm a b).le))).symm

theorem transition_of_le (hab : a ≤ b) (hW : W ≤ transitionOpen U a b) :
    C.transition hW = C.composite W hab ((le_transitionOpen_iff_of_le hab).mp hW) := by
  simp [transition, hab]

@[simp]
theorem transition_self (hW : W ≤ transitionOpen U a a) : C.transition hW = Iso.refl _ := by
  rw [transition_of_le C le_rfl, composite_self]

@[simp]
theorem transition_symm (hW : W ≤ transitionOpen U a b) :
    (C.transition hW).symm = C.transition (hW.trans (transitionOpen_comm a b).le) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · simp [transition, hab.le, hab.not_ge]
  · simp
  · simp [transition, hab.le, hab.not_ge]

theorem transition_of_ge (hab : b ≤ a) (hW : W ≤ transitionOpen U a b) :
    C.transition hW = (C.composite W hab ((le_transitionOpen_iff_of_le hab).mp
      (hW.trans (transitionOpen_comm a b).le))).symm := by
  rw [← transition_of_le C hab (hW.trans (transitionOpen_comm a b).le), transition_symm]

@[simp]
theorem transition_inv (hW : W ≤ transitionOpen U a b) :
    (C.transition hW).inv = (C.transition (hW.trans (transitionOpen_comm a b).le)).hom :=
  congrArg Iso.hom (transition_symm C hW)

/-- The transition isomorphism from `E_l` to `E_{l + 1}` is the restriction of the modification. -/
@[simp]
theorem transition_castSucc_succ (l : Fin k) (hW : W ≤ transitionOpen U l.castSucc l.succ) :
    C.transition hW = asIso (restrictOpenHom (hW.trans (transitionOpen_castSucc_succ l).le)
      (C.modification l).hom) := by
  rw [transition_of_le C l.castSucc_le_succ, composite_castSucc_succ]

/-- **The cocycle identity**: `E_a ≅ E_b ≅ E_c` is `E_a ≅ E_c`, for any three indices. -/
@[simp]
theorem transition_trans (h₁ : W ≤ transitionOpen U a b) (h₂ : W ≤ transitionOpen U b c) :
    C.transition h₁ ≪≫ C.transition h₂ = C.transition (le_transitionOpen_trans h₁ h₂) := by
  -- For ordered indices this is `composite_trans`; the other orders follow by inverting.
  have key {a b c : Fin (k + 1)} (hab : a ≤ b) (hbc : b ≤ c) (h₁ : W ≤ transitionOpen U a b)
      (h₂ : W ≤ transitionOpen U b c) (h₃ : W ≤ transitionOpen U a c) :
      (C.transition h₁).hom ≫ (C.transition h₂).hom = (C.transition h₃).hom := by
    rw [transition_of_le C hab, transition_of_le C hbc, transition_of_le C (hab.trans hbc),
      composite_hom_comp_composite_hom]
  have h₁' := h₁.trans (transitionOpen_comm a b).le
  have h₂' := h₂.trans (transitionOpen_comm b c).le
  have h₃ := le_transitionOpen_trans h₁ h₂
  have h₃' := h₃.trans (transitionOpen_comm a c).le
  ext1
  rw [Iso.trans_hom]
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc
  · exact key hab hbc _ _ _
  · rcases le_total a c with hac | hac
    · rw [← key hac hbc h₃ h₂' h₁, Category.assoc, ← transition_inv C h₂, Iso.inv_hom_id,
        Category.comp_id]
    · rw [← transition_inv C h₃', ← transition_inv C h₂', Iso.comp_inv_eq, Iso.eq_inv_comp,
        key hac hab]
  · rcases le_total a c with hac | hac
    · rw [← key hab hac h₁' h₃ h₂, ← transition_inv C h₁, Iso.hom_inv_id_assoc]
    · rw [← transition_inv C h₁', ← transition_inv C h₃', Iso.inv_comp_eq, Iso.eq_comp_inv,
        key hbc hac]
  · rw [← transition_inv C h₁', ← transition_inv C h₂', ← transition_inv C h₃', ← Iso.trans_inv]
    congr 1
    exact Iso.ext (key hbc hab _ _ _)

/-- The cocycle identity `transition_trans`, for the morphisms. -/
@[reassoc (attr := simp)]
theorem transition_hom_comp_transition_hom (h₁ : W ≤ transitionOpen U a b)
    (h₂ : W ≤ transitionOpen U b c) : (C.transition h₁).hom ≫ (C.transition h₂).hom =
      (C.transition (le_transitionOpen_trans h₁ h₂)).hom :=
  congrArg Iso.hom (transition_trans C h₁ h₂)

/-- The transition isomorphisms commute with morphisms of chains. -/
@[reassoc]
theorem transition_hom_naturality {D : ModificationChain n U} (f : C ⟶ D)
    (hW : W ≤ transitionOpen U a b) :
    (C.transition hW).hom ≫ (FiniteLocallyFreeSheaf.pullback (ι W)).map (f.app b) =
      (FiniteLocallyFreeSheaf.pullback (ι W)).map (f.app a) ≫ (D.transition hW).hom := by
  rcases le_total a b with hab | hab
  · rw [transition_of_le C hab, transition_of_le D hab, composite_hom_naturality]
  · rw [transition_of_ge C hab, transition_of_ge D hab, Iso.symm_hom, Iso.symm_hom,
      Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, composite_hom_naturality]

/-- The restriction of a transition isomorphism to a smaller open is the transition isomorphism
there. -/
@[simp]
theorem restrictOpenHom_transition_hom {W' : X.Opens} (hW' : W' ≤ W)
    (hW : W ≤ transitionOpen U a b) :
    restrictOpenHom hW' (C.transition hW).hom = (C.transition (hW'.trans hW)).hom := by
  rcases le_total a b with hab | hab
  · rw [transition_of_le C hab, transition_of_le C hab, restrictOpenHom_composite_hom]
  · rw [transition_of_ge C hab, transition_of_ge C hab, Iso.symm_hom, Iso.symm_hom,
      ← IsIso.Iso.inv_hom, ← IsIso.Iso.inv_hom, restrictOpenHom_inv]
    simp only [restrictOpenHom_composite_hom]

/-- Pulling a transition isomorphism back along `g : Y ⟶ X` gives the transition isomorphism of the
pulled-back chain. -/
theorem pullbackOpenHom_transition_hom (g : Y ⟶ X) {U' : Fin k → Y.Opens}
    (hU : ∀ l, U' l ≤ g ⁻¹ᵁ U l) {W' : Y.Opens} (hle : W' ≤ g ⁻¹ᵁ W)
    (hW : W ≤ transitionOpen U a b) (hW' : W' ≤ transitionOpen U' a b) :
    pullbackOpenHom g hle (C.transition hW).hom =
      (((ModificationChain.pullback g hU).obj C).transition hW').hom := by
  rcases le_total a b with hab | hab
  · rw [transition_of_le C hab, transition_of_le _ hab]
    exact pullbackOpenHom_composite_hom C W g hU hle hab _ _
  · rw [transition_of_ge C hab, transition_of_ge _ hab, Iso.symm_hom, Iso.symm_hom,
      ← IsIso.Iso.inv_hom, ← IsIso.Iso.inv_hom, pullbackOpenHom_inv]
    congr 1
    exact pullbackOpenHom_composite_hom C W g hU hle hab _ _

/-- The transition isomorphisms of a chain obtained by forgetting intermediate bundles are those of
the given chain. -/
@[simp]
theorem transition_coarsen_obj {V : Fin k' → X.Opens} (s : Fin (k' + 1) →o Fin (k + 1))
    (hV : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc → l.castSucc < s j.succ →
      V j ≤ U l) {a b : Fin (k' + 1)} (hW : W ≤ transitionOpen V a b) :
    ((coarsen s hV).obj C).transition hW =
      C.transition (hW.trans (transitionOpen_le_transitionOpen_map s hV a b)) := by
  -- By `coarsen_obj_bundle`, the bundles of the coarsened chain are by definition those of `C` at
  -- the indices `s j`. After `composite_coarsen_obj` both sides are therefore composites of `C`,
  -- but typed at different forms of these bundles, so they are unified instead of rewritten.
  rcases le_total a b with hab | hab
  · rw [transition_of_le _ hab, composite_coarsen_obj]
    exact (transition_of_le C (s.monotone hab) _).symm
  · rw [transition_of_ge _ hab, composite_coarsen_obj]
    exact (transition_of_ge C (s.monotone hab) _).symm

end Transition

end

end TauCeti.AlgebraicGeometry.ModificationChain
