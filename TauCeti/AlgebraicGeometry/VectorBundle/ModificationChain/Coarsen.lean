/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Basic
public import TauCeti.Data.Fin.Crossing
import TauCeti.Order.Fin.Induction

/-!
# Forgetting intermediate bundles of a chain of modifications

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` be a chain of modifications of vector bundles of rank `n` on a scheme `X`,
where `E_l ⤳ E_{l + 1}` is an isomorphism over an open `U_l`. Over an open `W` contained in all the
`U_l` with `a ≤ l < b`, the modifications compose to an isomorphism `E_a|_W ≅ E_b|_W`
(`TauCeti.AlgebraicGeometry.ModificationChain.composite`).

Choose indices `s 0 ≤ s 1 ≤ ⋯ ≤ s k'` in `{0, …, k}`. Keeping only the bundles `E_{s j}` and
composing the modifications between them gives the chain

`E_{s 0} ⤳ E_{s 1} ⤳ ⋯ ⤳ E_{s k'}`

along opens `V_j` contained in the `U_l` with `s j ≤ l < s (j + 1)`
(`TauCeti.AlgebraicGeometry.ModificationChain.coarsen`). For Hecke modifications at legs with an
ordered partition into blocks, `U_l` is the complement of the legs in block `l`, and taking
`s 0 = 0`, `s k' = k` amounts to merging the consecutive blocks `s j ≤ l < s (j + 1)` into one
block `j` and forgetting the intermediate bundles. In the geometry of Lafforgue, this operation
underlies the map from the Hecke stack of a finer partition of the legs to that of a coarser one,
and on the Beilinson–Drinfeld Grassmannian the convolution morphism. Neither is constructed here:
this file only defines the functor between categories of chains on a fixed scheme `X`.

Coarsening along the identity only restricts the modifications, coarsening twice is coarsening once
along the composite, and coarsening commutes with pullback along morphisms of schemes.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.composite`: the composite modification
  `E_a|_W ≅ E_b|_W`, characterized by `composite_self` and `composite_succ`;
* `TauCeti.AlgebraicGeometry.ModificationChain.composite_trans`: composites compose;
* `TauCeti.AlgebraicGeometry.ModificationChain.composite_hom_comp_of_shift`: morphisms between the
  bundles of two chains, with a shift of the indices, commute with the composites if they commute
  with the modifications;
* `TauCeti.AlgebraicGeometry.ModificationChain.coarsen`: forgetting the intermediate bundles, as a
  functor;
* `TauCeti.AlgebraicGeometry.ModificationChain.coarsenId`,
  `TauCeti.AlgebraicGeometry.ModificationChain.coarsenComp`,
  `TauCeti.AlgebraicGeometry.ModificationChain.coarsenCompOfEq`,
  `TauCeti.AlgebraicGeometry.ModificationChain.coarsenPullback`: compatibility with the identity,
  with composites and with pullback;
* `TauCeti.AlgebraicGeometry.ModificationChain.cast`: reindexing a chain along an equality `k = k'`
  of the numbers of modifications, an equivalence
  (`TauCeti.AlgebraicGeometry.ModificationChain.castEquivalence`) which is compatible with
  composition of equalities and with pullback.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 1.2 and the proof of Proposition 1.13.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.ModificationChain

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf Scheme.Hom
open Scheme.Opens (ι)

universe u

noncomputable section

variable {X Y : Scheme.{u}} {n k k' k'' : ℕ} {U : Fin k → X.Opens}

/-! ### Composites of consecutive modifications -/

section Composite

variable (C : ModificationChain n U) (W : X.Opens)

/-- The recursion defining `composite`, on the end point `b`. At `b = 0`, and at `b = l + 1` with
`a = l + 1`, the start point is the end point and the composite is the identity, written as
`eqToIso`. -/
private def compositeAux (a : Fin (k + 1)) :
    (b : Fin (k + 1)) → a ≤ b → (∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l) →
      ((FiniteLocallyFreeSheaf.pullback (ι W)).obj (C.bundle a).obj ≅
        (FiniteLocallyFreeSheaf.pullback (ι W)).obj (C.bundle b).obj) :=
  Fin.induction
    (motive := fun b ↦ a ≤ b → (∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l) →
      ((FiniteLocallyFreeSheaf.pullback (ι W)).obj (C.bundle a).obj ≅
        (FiniteLocallyFreeSheaf.pullback (ι W)).obj (C.bundle b).obj))
    (fun hab _ ↦ eqToIso (by rw [Fin.le_zero_iff.mp hab]))
    fun l e hab hW ↦
      if hal : a ≤ l.castSucc then
        e hal (fun l' h₁ h₂ ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ)) ≪≫
          asIso (restrictOpenHom (hW l hal l.castSucc_lt_succ) (C.modification l).hom)
      else eqToIso (by
        rw [le_antisymm hab (Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hal))])

/-- **The composite modification** `E_a|_W ≅ E_b|_W` of a chain `E₀ ⤳ ⋯ ⤳ E_k`, for `a ≤ b` and an
open `W` contained in the opens `U_l`, `a ≤ l < b`, over which the modifications
`E_l ⤳ E_{l + 1}` are defined. It is the identity for `a = b` (`composite_self`) and
`E_a|_W ≅ E_l|_W ≅ E_{l + 1}|_W` for `a ≤ l` and `b = l + 1` (`composite_succ`). -/
def composite {a b : Fin (k + 1)} (hab : a ≤ b)
    (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l) :
    (FiniteLocallyFreeSheaf.pullback (ι W)).obj (C.bundle a).obj ≅
      (FiniteLocallyFreeSheaf.pullback (ι W)).obj (C.bundle b).obj :=
  compositeAux C W a b hab hW

/-- The composite of no modifications is the identity. -/
@[simp]
theorem composite_self (a : Fin (k + 1))
    (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < a → W ≤ U l) :
    C.composite W le_rfl hW = Iso.refl _ := by
  induction a using Fin.cases with
  | zero => simp [composite, compositeAux]
  | succ a => simp [composite, compositeAux, Fin.induction_succ]

/-- The composite up to `l + 1` is the composite up to `l` followed by the restriction of the
modification `E_l ⤳ E_{l + 1}`. -/
theorem composite_succ {a : Fin (k + 1)} (l : Fin k) (hal : a ≤ l.castSucc)
    (hW : ∀ l' : Fin k, a ≤ l'.castSucc → l'.castSucc < l.succ → W ≤ U l') :
    C.composite W (hal.trans l.castSucc_le_succ) hW =
      C.composite W hal (fun l' h₁ h₂ ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ)) ≪≫
        asIso (restrictOpenHom (hW l hal l.castSucc_lt_succ) (C.modification l).hom) := by
  simp [composite, compositeAux, hal]

/-- The composite of the single modification `E_l ⤳ E_{l + 1}` is its restriction. -/
@[simp]
theorem composite_castSucc_succ (l : Fin k)
    (hW : ∀ l' : Fin k, l.castSucc ≤ l'.castSucc → l'.castSucc < l.succ → W ≤ U l') :
    C.composite W l.castSucc_le_succ hW =
      asIso (restrictOpenHom (hW l le_rfl l.castSucc_lt_succ) (C.modification l).hom) := by
  rw [composite_succ C W l le_rfl hW, composite_self, Iso.refl_trans]

/-- The inverse of the composite of the single modification `E_l ⤳ E_{l + 1}` is the restriction of
the inverse of this modification. -/
theorem composite_castSucc_succ_inv (l : Fin k)
    (hW : ∀ l' : Fin k, l.castSucc ≤ l'.castSucc → l'.castSucc < l.succ → W ≤ U l') :
    (C.composite W l.castSucc_le_succ hW).inv =
      restrictOpenHom (hW l le_rfl l.castSucc_lt_succ) (C.modification l).inv := by
  rw [composite_castSucc_succ, asIso_inv, ← restrictOpenHom_inv, IsIso.Iso.inv_hom]

/-- **Composites compose**: `E_a ≅ E_b ≅ E_c` is `E_a ≅ E_c` over an open on which all the
modifications `E_l ⤳ E_{l + 1}`, `a ≤ l < c`, are defined. -/
@[simp]
theorem composite_trans {a b c : Fin (k + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (hW₁ : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l)
    (hW₂ : ∀ l : Fin k, b ≤ l.castSucc → l.castSucc < c → W ≤ U l) :
    C.composite W hab hW₁ ≪≫ C.composite W hbc hW₂ =
      C.composite W (hab.trans hbc) fun l h₁ h₂ ↦
        if hlb : l.castSucc < b then hW₁ l h₁ hlb else hW₂ l (not_lt.mp hlb) h₂ := by
  induction b, c, hbc using Fin.le_induction_castSucc with
  | refl => rw [composite_self, Iso.trans_refl]
  | succ b l hbl ih =>
    rw [composite_succ C W l hbl, composite_succ C W l (hab.trans hbl), ← Iso.trans_assoc,
      ih hab hW₁ fun l' h₁ h₂ ↦ hW₂ l' h₁ (h₂.trans l.castSucc_lt_succ)]

/-- **Composites compose**, for the morphisms: `composite_trans` in simp normal form. -/
@[reassoc (attr := simp)]
theorem composite_hom_comp_composite_hom {a b c : Fin (k + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (hW₁ : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l)
    (hW₂ : ∀ l : Fin k, b ≤ l.castSucc → l.castSucc < c → W ≤ U l) :
    (C.composite W hab hW₁).hom ≫ (C.composite W hbc hW₂).hom =
      (C.composite W (hab.trans hbc) fun l h₁ h₂ ↦
        if hlb : l.castSucc < b then hW₁ l h₁ hlb else hW₂ l (not_lt.mp hlb) h₂).hom :=
  congrArg Iso.hom (composite_trans C W hab hbc hW₁ hW₂)

/-- **Composites of two chains whose indices are shifted against each other.** Let `C` and `D` be
chains, and let morphisms `C_a|_W ⟶ D_i|_W` be given for all indices with `a + r = i + t`. If they
commute with the modifications of `C` and `D` over `W`, then they commute with the composites. -/
@[reassoc]
theorem composite_hom_comp_of_shift {n' : ℕ} {U' : Fin k' → X.Opens} (D : ModificationChain n' U')
    {r t : ℕ} (φ : ∀ (a : Fin (k + 1)) (i : Fin (k' + 1)), (a : ℕ) + r = i + t →
      ((FiniteLocallyFreeSheaf.pullback (ι W)).obj (C.bundle a).obj ⟶
        (FiniteLocallyFreeSheaf.pullback (ι W)).obj (D.bundle i).obj))
    (hφ : ∀ (l : Fin k) (i : Fin k') (h : (l.castSucc : ℕ) + r = i.castSucc + t)
      (h' : (l.succ : ℕ) + r = i.succ + t) (hl : W ≤ U l) (hi : W ≤ U' i),
      CommSq (restrictOpenHom hl (C.modification l).hom) (φ l.castSucc i.castSucc h)
        (φ l.succ i.succ h') (restrictOpenHom hi (D.modification i).hom))
    {a b : Fin (k + 1)} {i₀ i₁ : Fin (k' + 1)} (hab : a ≤ b) (hi : i₀ ≤ i₁)
    (h₀ : (a : ℕ) + r = i₀ + t) (h₁ : (b : ℕ) + r = i₁ + t)
    (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l)
    (hW' : ∀ l : Fin k', i₀ ≤ l.castSucc → l.castSucc < i₁ → W ≤ U' l) :
    (C.composite W hab hW).hom ≫ φ b i₁ h₁ = φ a i₀ h₀ ≫ (D.composite W hi hW').hom := by
  induction a, b, hab using Fin.le_induction_castSucc generalizing i₁ with
  | refl a =>
    obtain rfl : i₀ = i₁ := Fin.ext (by omega)
    simp
  | succ a l hal ih =>
    have hal' := Fin.le_def.mp hal
    simp only [Fin.val_castSucc] at hal'
    obtain ⟨i, rfl⟩ : ∃ i : Fin k', i₁ = i.succ := by
      refine Fin.exists_succ_eq.mpr ?_ |>.imp fun _ ↦ Eq.symm
      rintro rfl
      simp only [Fin.val_succ, Fin.val_zero] at h₁
      omega
    have h₂ : (l.castSucc : ℕ) + r = i.castSucc + t := by
      simp only [Fin.val_succ, Fin.val_castSucc] at h₁ ⊢
      omega
    have hi₀ : i₀ ≤ i.castSucc := Fin.le_def.mpr (by simp only [Fin.val_castSucc] at h₂ ⊢; omega)
    rw [composite_succ C W l hal, composite_succ D W i hi₀, Iso.trans_hom, Iso.trans_hom,
      asIso_hom, asIso_hom]
    exact ((CommSq.mk (ih hi₀ h₀ h₂ (fun l' h₁ h₂ ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ))
      fun l' h₁ h₂ ↦ hW' l' h₁ (h₂.trans i.castSucc_lt_succ))).horiz_comp
        (hφ l i h₂ h₁ (hW l hal l.castSucc_lt_succ) (hW' i hi₀ i.castSucc_lt_succ))).w

/-- The composite of the modifications commutes with morphisms of chains. -/
@[reassoc]
theorem composite_hom_naturality {D : ModificationChain n U} (f : C ⟶ D) {a b : Fin (k + 1)}
    (hab : a ≤ b) (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l) :
    (C.composite W hab hW).hom ≫ (FiniteLocallyFreeSheaf.pullback (ι W)).map (f.app b) =
      (FiniteLocallyFreeSheaf.pullback (ι W)).map (f.app a) ≫ (D.composite W hab hW).hom := by
  -- This is the case without a shift. There `a` and `i` are equal, and `eqToHom` identifies the
  -- bundles with these indices.
  simpa using composite_hom_comp_of_shift C W D (r := 0) (t := 0)
    (fun a i h ↦ (FiniteLocallyFreeSheaf.pullback (ι W)).map
      (f.app a ≫ eqToHom (congrArg (D.bundle · |>.obj) (Fin.ext (by simpa using h)))))
    (fun l i h _ hl _ ↦ by
      obtain rfl : l = i := Fin.ext (by simpa using h)
      simpa using CommSq.restrictOpenHom hl ⟨f.comm l⟩)
    hab hab rfl rfl hW hW

/-- Restricting the composite to a smaller open `W' ≤ W` gives the composite over `W'`. -/
@[simp]
theorem restrictOpenHom_composite_hom {W' : X.Opens} (hW' : W' ≤ W) {a b : Fin (k + 1)}
    (hab : a ≤ b) (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l) :
    restrictOpenHom hW' (C.composite W hab hW).hom =
      (C.composite W' hab fun l h₁ h₂ ↦ hW'.trans (hW l h₁ h₂)).hom := by
  induction a, b, hab using Fin.le_induction_castSucc with
  | refl => simp
  | succ a l hal ih =>
    rw [composite_succ C W l hal, composite_succ C W' l hal, Iso.trans_hom, Iso.trans_hom,
      restrictOpenHom_comp, ih fun l' h₁ h₂ ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ), asIso_hom,
      asIso_hom, restrictOpenHom_trans]

/-- Pulling the composite back along `g : Y ⟶ X` gives the composite of the pulled-back chain. -/
theorem pullbackOpenHom_composite_hom (g : Y ⟶ X) {U' : Fin k → Y.Opens}
    (hU : ∀ l, U' l ≤ g ⁻¹ᵁ U l) {W' : Y.Opens} (hle : W' ≤ g ⁻¹ᵁ W) {a b : Fin (k + 1)}
    (hab : a ≤ b) (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l)
    (hW' : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W' ≤ U' l) :
    pullbackOpenHom g hle (C.composite W hab hW).hom =
      (((ModificationChain.pullback g hU).obj C).composite W' hab hW').hom := by
  induction a, b, hab using Fin.le_induction_castSucc with
  | refl =>
    -- The bundles of the pulled-back chain are by definition the pullbacks of those of `C`.
    rw [composite_self, composite_self, Iso.refl_hom, Iso.refl_hom, pullbackOpenHom_id]
    rfl
  | succ a l hal ih =>
    rw [composite_succ C W l hal, composite_succ _ W' l hal, Iso.trans_hom, Iso.trans_hom,
      pullbackOpenHom_comp, ih (fun l' h₁ h₂ ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ))
        (fun l' h₁ h₂ ↦ hW' l' h₁ (h₂.trans l.castSucc_lt_succ)), asIso_hom, asIso_hom,
      pullbackOpenHom_restrictOpenHom, pullback_obj_modification_hom]
    congr 1
    exact (restrictOpenHom_pullbackOpenHom g _ _ _).symm

end Composite

/-! ### Forgetting intermediate bundles -/

section Coarsen

variable {V : Fin k' → X.Opens} (s : Fin (k' + 1) →o Fin (k + 1))

/-- **Forgetting the intermediate bundles of a chain.** For indices `s 0 ≤ s 1 ≤ ⋯ ≤ s k'`, this
sends a chain `E₀ ⤳ ⋯ ⤳ E_k` along the opens `U_l` to the chain `E_{s 0} ⤳ ⋯ ⤳ E_{s k'}` along the
opens `V_j`, whose modifications are the composites of those of `E` over `V_j`. This requires `V_j`
to lie in each `U_l` with `s j ≤ l < s (j + 1)`. -/
@[expose, simps obj_bundle map_app]
def coarsen (hV : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc →
      l.castSucc < s j.succ → V j ≤ U l) :
    ModificationChain n U ⥤ ModificationChain n V where
  obj C := {
    bundle j := C.bundle (s j)
    modification j := C.composite (V j) (s.monotone.imp j.castSucc_le_succ) (hV j) }
  map f := {
    app j := f.app (s j)
    comm j := composite_hom_naturality _ _ f _ _ }

variable (hV : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc →
  l.castSucc < s j.succ → V j ≤ U l)

@[simp] lemma coarsen_obj_modification (C : ModificationChain n U) (j : Fin k') :
    ((coarsen s hV).obj C).modification j =
      C.composite (V j) (s.monotone.imp j.castSucc_le_succ) (hV j) := (rfl)

/-- The composites of the coarsened chain are composites of the given chain. -/
@[simp]
theorem composite_coarsen_obj (C : ModificationChain n U) (W : X.Opens) {a b : Fin (k' + 1)}
    (hab : a ≤ b) (hW : ∀ j : Fin k', a ≤ j.castSucc → j.castSucc < b → W ≤ V j) :
    ((coarsen s hV).obj C).composite W hab hW =
      C.composite W (s.monotone.imp hab)
        (Fin.le_of_forall_adjacent_le hV hab hW) := by
  induction a, b, hab using Fin.le_induction_castSucc with
  | refl =>
    rw [composite_self, composite_self]
    rfl
  | succ a j haj ih =>
    -- The bundles and modifications of the coarsened chain are by definition those of `C` at the
    -- indices `s j`, so the steps below are composed up to this definitional equality rather than
    -- rewritten.
    refine Iso.ext ((congrArg Iso.hom (composite_succ _ W j haj hW)).trans (Eq.trans ?_
      (congrArg Iso.hom (composite_trans C W (s.monotone.imp haj)
        (s.monotone.imp j.castSucc_le_succ)
        (Fin.le_of_forall_adjacent_le hV haj
          fun j' h₁ h₂ ↦ hW j' h₁ (h₂.trans j.castSucc_lt_succ))
        fun l h₁ h₂ ↦ (hW j haj j.castSucc_lt_succ).trans (hV j l h₁ h₂)))))
    exact congrArg₂ (· ≫ ·)
      (congrArg Iso.hom (ih fun j' h₁ h₂ ↦ hW j' h₁ (h₂.trans j.castSucc_lt_succ)))
      (restrictOpenHom_composite_hom C (V j) (hW j haj j.castSucc_lt_succ) _ (hV j))

section Id

variable {U' : Fin k → X.Opens} (hU' : ∀ (j : Fin k) (l : Fin k), j.castSucc ≤ l.castSucc →
  l.castSucc < j.succ → U' j ≤ U l)

/-- Coarsening along the identity only restricts the modifications to the opens `U'_j`. -/
def coarsenId :
    coarsen OrderHom.id hU' ≅ restrict (n := n) fun j ↦ hU' j j le_rfl j.castSucc_lt_succ :=
  -- The modification of the coarsened chain is by definition a composite of length one, and the
  -- components of the isomorphisms are identities.
  NatIso.ofComponents (fun C ↦ isoOfModificationEq _ _ _ fun j ↦
    congrArg Iso.hom (composite_castSucc_succ C (U' j) j _))
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp] lemma coarsenId_hom_app_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((coarsenId hU').hom.app C).app j = 𝟙 (C.bundle j).obj := (rfl)

@[simp] lemma coarsenId_inv_app_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((coarsenId hU').inv.app C).app j = 𝟙 (C.bundle j).obj := (rfl)

end Id

variable {V' : Fin k'' → X.Opens} (s' : Fin (k'' + 1) →o Fin (k' + 1))
  (hV' : ∀ (j : Fin k'') (i : Fin k'), s' j.castSucc ≤ i.castSucc →
    i.castSucc < s' j.succ → V' j ≤ V i)

/-- **Coarsening twice is coarsening once**, along the composite of the index maps. The bundles are
the same, so the components are identities. -/
def coarsenComp :
    coarsen (n := n) s hV ⋙ coarsen s' hV' ≅
      coarsen (s.comp s') fun j l h₁ h₂ ↦
        Fin.le_of_forall_adjacent_le hV (s'.monotone j.castSucc_le_succ) (hV' j) l h₁ h₂ :=
  -- By definition the bundles of both chains are the `E_{s (s' j)}`, and the modifications of the
  -- first are composites of composites.
  NatIso.ofComponents (fun C ↦ isoOfModificationEq _ _ _ fun j ↦
    congrArg Iso.hom (composite_coarsen_obj s hV C (V' j) _ (hV' j)))
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp] lemma coarsenComp_hom_app_app (C : ModificationChain n U) (j : Fin (k'' + 1)) :
    ((coarsenComp s hV s' hV').hom.app C).app j = 𝟙 (C.bundle (s (s' j))).obj := (rfl)

@[simp] lemma coarsenComp_inv_app_app (C : ModificationChain n U) (j : Fin (k'' + 1)) :
    ((coarsenComp s hV s' hV').inv.app C).app j = 𝟙 (C.bundle (s (s' j))).obj := (rfl)

/-- Coarsening twice, along `s` and `s'`, is coarsening once along any `t` equal to the composite of
`s` and `s'`. The components identify the bundles with the equal indices `s (s' j)` and `t j`. -/
def coarsenCompOfEq {t : Fin (k'' + 1) →o Fin (k + 1)} (h : s.comp s' = t)
    (ht : ∀ (j : Fin k'') (l : Fin k), t j.castSucc ≤ l.castSucc →
      l.castSucc < t j.succ → V' j ≤ U l) :
    coarsen (n := n) s hV ⋙ coarsen s' hV' ≅ coarsen t ht :=
  coarsenComp s hV s' hV' ≪≫ eqToIso (by subst h; rfl)

@[simp] lemma coarsenCompOfEq_hom_app_app {t : Fin (k'' + 1) →o Fin (k + 1)} (h : s.comp s' = t)
    (ht : ∀ (j : Fin k'') (l : Fin k), t j.castSucc ≤ l.castSucc →
      l.castSucc < t j.succ → V' j ≤ U l) (C : ModificationChain n U) (j : Fin (k'' + 1)) :
    ((coarsenCompOfEq s hV s' hV' h ht).hom.app C).app j =
      eqToHom congr((C.bundle ($h j)).obj) := by
  subst h
  -- Both factors of the isomorphism have identity components.
  exact Category.comp_id _

@[simp] lemma coarsenCompOfEq_inv_app_app {t : Fin (k'' + 1) →o Fin (k + 1)} (h : s.comp s' = t)
    (ht : ∀ (j : Fin k'') (l : Fin k), t j.castSucc ≤ l.castSucc →
      l.castSucc < t j.succ → V' j ≤ U l) (C : ModificationChain n U) (j : Fin (k'' + 1)) :
    ((coarsenCompOfEq s hV s' hV' h ht).inv.app C).app j =
      eqToHom congr((C.bundle ($h.symm j)).obj) := by
  subst h
  -- Both factors of the isomorphism have identity components.
  exact Category.comp_id _

/-- **Coarsening commutes with pullback** along `g : Y ⟶ X`: the bundles of both chains are the
pullbacks of the `E_{s j}`, and the composites of the pulled-back modifications are the pullbacks
of the composites (`pullbackOpenHom_composite_hom`). -/
def coarsenPullback (g : Y ⟶ X) {U' : Fin k → Y.Opens} {V' : Fin k' → Y.Opens}
    (hU : ∀ l, U' l ≤ g ⁻¹ᵁ U l) (hVU : ∀ j, V' j ≤ g ⁻¹ᵁ V j)
    (hV' : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc →
      l.castSucc < s j.succ → V' j ≤ U' l) :
    coarsen s hV ⋙ ModificationChain.pullback g hVU ≅
      ModificationChain.pullback (n := n) g hU ⋙ coarsen s hV' :=
  -- By definition the bundles of both chains are the pullbacks of the `E_{s j}`.
  NatIso.ofComponents (fun C ↦ isoOfModificationEq _ _ _ fun j ↦
    pullbackOpenHom_composite_hom C (V j) g hU (hVU j) _ (hV j) (hV' j))
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp] lemma coarsenPullback_hom_app_app (g : Y ⟶ X) {U' : Fin k → Y.Opens}
    {V' : Fin k' → Y.Opens} (hU : ∀ l, U' l ≤ g ⁻¹ᵁ U l) (hVU : ∀ j, V' j ≤ g ⁻¹ᵁ V j)
    (hV' : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc →
      l.castSucc < s j.succ → V' j ≤ U' l) (C : ModificationChain n U) (j : Fin (k' + 1)) :
    ((coarsenPullback s hV g hU hVU hV').hom.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle (s j)).obj) := (rfl)

@[simp] lemma coarsenPullback_inv_app_app (g : Y ⟶ X) {U' : Fin k → Y.Opens}
    {V' : Fin k' → Y.Opens} (hU : ∀ l, U' l ≤ g ⁻¹ᵁ U l) (hVU : ∀ j, V' j ≤ g ⁻¹ᵁ V j)
    (hV' : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc →
      l.castSucc < s j.succ → V' j ≤ U' l) (C : ModificationChain n U) (j : Fin (k' + 1)) :
    ((coarsenPullback s hV g hU hVU hV').inv.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle (s j)).obj) := (rfl)

end Coarsen

/-! ### Reindexing along an equality of lengths -/

section Cast

variable {U' : Fin k' → X.Opens}

variable (n) in
/-- A chain with `k'` modifications as a chain with `k` modifications, for `k = k'`. -/
@[expose]
protected def cast (e : k = k') (hU : U = U' ∘ Fin.cast e) :
    ModificationChain n U' ⥤ ModificationChain n U :=
  coarsen (Fin.castOrderIso (congrArg (· + 1) e)).toOrderEmbedding.toOrderHom fun j i h₁ h₂ ↦ by
    obtain rfl : i = j.cast e := by
      simp only [OrderEmbedding.toOrderHom_coe, OrderIso.coe_toOrderEmbedding,
        Fin.castOrderIso_apply, Fin.le_def, Fin.lt_def, Fin.val_cast, Fin.val_castSucc,
        Fin.val_succ] at h₁ h₂
      exact Fin.ext (by rw [Fin.val_cast]; omega)
    simp [hU]

variable (e : k = k') (hU : U = U' ∘ Fin.cast e)

@[simp] lemma cast_obj_bundle (C : ModificationChain n U') (j : Fin (k + 1)) :
    ((ModificationChain.cast n e hU).obj C).bundle j =
      C.bundle (j.cast (congrArg (· + 1) e)) := (rfl)

@[simp] lemma cast_map_app {C D : ModificationChain n U'} (f : C ⟶ D) (j : Fin (k + 1)) :
    ((ModificationChain.cast n e hU).map f).app j = f.app (j.cast (congrArg (· + 1) e)) := (rfl)

/-- The modifications of the reindexed chain are those of the given chain, restricted to the equal
opens `U_j`. -/
@[simp] lemma cast_obj_modification_hom (C : ModificationChain n U') (j : Fin k) :
    (((ModificationChain.cast n e hU).obj C).modification j).hom =
      restrictOpenHom (by simp [hU]) (C.modification (j.cast e)).hom := by
  simp only [ModificationChain.cast, coarsen_obj_modification]
  -- The indices of the two bundles are by definition `(j.cast e).castSucc` and `(j.cast e).succ`.
  exact congrArg Iso.hom (composite_castSucc_succ C (U j) (j.cast e) _)

@[simp] lemma cast_obj_modification_inv (C : ModificationChain n U') (j : Fin k) :
    (((ModificationChain.cast n e hU).obj C).modification j).inv =
      restrictOpenHom (by simp [hU]) (C.modification (j.cast e)).inv := by
  simp only [ModificationChain.cast, coarsen_obj_modification]
  -- As for `cast_obj_modification_hom`.
  exact composite_castSucc_succ_inv C (U j) (j.cast e) _

/-- The composites of the reindexed chain are those of the given chain. -/
@[simp] lemma composite_cast_obj (C : ModificationChain n U') (W : X.Opens) {a b : Fin (k + 1)}
    (hab : a ≤ b) (hW : ∀ j : Fin k, a ≤ j.castSucc → j.castSucc < b → W ≤ U j) :
    ((ModificationChain.cast n e hU).obj C).composite W hab hW =
      C.composite W (a := a.cast (congrArg (· + 1) e)) (b := b.cast (congrArg (· + 1) e)) hab
        fun i h₁ h₂ ↦ by simpa [hU] using hW (i.cast e.symm) h₁ h₂ :=
  -- By definition `cast` is the coarsening along the cast of indices.
  composite_coarsen_obj _ _ C W hab hW

/-- Reindexing along the equality `k = k` does nothing. -/
def castRefl : ModificationChain.cast n rfl (U := U) rfl ≅ 𝟭 _ :=
  -- The bundles of the reindexed chain are by definition those of the given one, and the components
  -- of the isomorphisms are identities.
  NatIso.ofComponents (fun C ↦ isoOfModificationEq _ _ C.modification fun j ↦
    (cast_obj_modification_hom rfl rfl C j).trans (restrictOpenHom_rfl _))
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp] lemma castRefl_hom_app_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    (castRefl.hom.app C).app j = 𝟙 (C.bundle j).obj := (rfl)

@[simp] lemma castRefl_inv_app_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    (castRefl.inv.app C).app j = 𝟙 (C.bundle j).obj := (rfl)

section Trans

variable {U'' : Fin k'' → X.Opens} (e' : k' = k'') (hU' : U' = U'' ∘ Fin.cast e')

/-- Reindexing twice is reindexing once. -/
def castTrans : ModificationChain.cast n e' hU' ⋙ ModificationChain.cast n e hU ≅
    ModificationChain.cast n (e.trans e') (funext fun j ↦ by simp [hU, hU']) :=
  -- By definition the composite of the casts of indices along `e` and `e'` is that along
  -- `e.trans e'`.
  coarsenCompOfEq _ _ _ _ rfl _

@[simp] lemma castTrans_hom_app_app (C : ModificationChain n U'') (j : Fin (k + 1)) :
    ((castTrans e hU e' hU').hom.app C).app j =
      𝟙 (C.bundle (j.cast (congrArg (· + 1) (e.trans e')))).obj :=
  (coarsenCompOfEq_hom_app_app _ _ _ _ rfl _ C j).trans (eqToHom_refl _ _)

@[simp] lemma castTrans_inv_app_app (C : ModificationChain n U'') (j : Fin (k + 1)) :
    ((castTrans e hU e' hU').inv.app C).app j =
      𝟙 (C.bundle (j.cast (congrArg (· + 1) (e.trans e')))).obj :=
  (coarsenCompOfEq_inv_app_app _ _ _ _ rfl _ C j).trans (eqToHom_refl _ _)

end Trans

/-- Reindexing commutes with pullback along `g : Y ⟶ X`. -/
def castPullback (g : Y ⟶ X) {V : Fin k → Y.Opens} {V' : Fin k' → Y.Opens}
    (hV : V = V' ∘ Fin.cast e) (h : ∀ j, V' j ≤ g ⁻¹ᵁ U' j) :
    ModificationChain.cast n e hU ⋙ ModificationChain.pullback g
        (fun j ↦ by simpa [hU, hV] using h (j.cast e) : ∀ j, V j ≤ g ⁻¹ᵁ U j) ≅
      ModificationChain.pullback g h ⋙ ModificationChain.cast n e hV :=
  -- By definition `cast` is a coarsening. The same holds in the next two lemmas.
  coarsenPullback _ _ g h _ _

@[simp] lemma castPullback_hom_app_app (g : Y ⟶ X) {V : Fin k → Y.Opens} {V' : Fin k' → Y.Opens}
    (hV : V = V' ∘ Fin.cast e) (h : ∀ j, V' j ≤ g ⁻¹ᵁ U' j)
    (C : ModificationChain n U') (j : Fin (k + 1)) :
    ((castPullback e hU g hV h).hom.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj
        (C.bundle (j.cast (congrArg (· + 1) e))).obj) :=
  coarsenPullback_hom_app_app _ _ g h _ _ C j

@[simp] lemma castPullback_inv_app_app (g : Y ⟶ X) {V : Fin k → Y.Opens} {V' : Fin k' → Y.Opens}
    (hV : V = V' ∘ Fin.cast e) (h : ∀ j, V' j ≤ g ⁻¹ᵁ U' j)
    (C : ModificationChain n U') (j : Fin (k + 1)) :
    ((castPullback e hU g hV h).inv.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj
        (C.bundle (j.cast (congrArg (· + 1) e))).obj) :=
  coarsenPullback_inv_app_app _ _ g h _ _ C j

-- The body is exposed because the statements about the unit and the counit compare isomorphisms
-- between composites of the two functors.
variable (n) in
/-- Reindexing along `k = k'` is an equivalence, with inverse the reindexing along `k' = k`. -/
@[expose, simps functor inverse unitIso counitIso]
def castEquivalence : ModificationChain n U' ≌ ModificationChain n U where
  functor := ModificationChain.cast n e hU
  inverse := ModificationChain.cast n e.symm (funext fun j ↦ by simp [hU])
  unitIso := castRefl.symm ≪≫ (castTrans _ _ _ _).symm
  counitIso := castTrans _ _ _ _ ≪≫ castRefl
  -- By definition both factors are composites of two identities on every bundle.
  functor_unitIso_comp C := hom_ext fun j ↦ by
    have h₁ : 𝟙 (C.bundle (j.cast (congrArg (· + 1) e))).obj ≫ 𝟙 _ = 𝟙 _ := Category.comp_id _
    exact (congr($h₁ ≫ $h₁)).trans h₁

instance : (ModificationChain.cast n e hU).IsEquivalence :=
  (castEquivalence n e hU).isEquivalence_functor

end Cast

end

end TauCeti.AlgebraicGeometry.ModificationChain
