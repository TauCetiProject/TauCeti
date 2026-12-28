/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Basic
public import TauCeti.Data.Fin.Adjacent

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
block `j` and forgetting the intermediate bundles. This is the map from the Hecke stack of a finer
partition of the legs to that of a coarser one; on the Beilinson–Drinfeld Grassmannian it is the
convolution morphism.

Coarsening along the identity only restricts the modifications, coarsening twice is coarsening once
along the composite, and coarsening commutes with pullback along morphisms of schemes.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.composite`: the composite modification
  `E_a|_W ≅ E_b|_W`, characterized by `composite_self` and `composite_succ`;
* `TauCeti.AlgebraicGeometry.ModificationChain.composite_trans`: composites compose;
* `TauCeti.AlgebraicGeometry.ModificationChain.coarsen`: forgetting the intermediate bundles, as a
  functor;
* `TauCeti.AlgebraicGeometry.ModificationChain.coarsenIdIso`,
  `TauCeti.AlgebraicGeometry.ModificationChain.coarsenCompIso`,
  `TauCeti.AlgebraicGeometry.ModificationChain.coarsenPullbackIso`: compatibility with the identity,
  with composites and with pullback.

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

/-- The recursion defining `composite`, on the end point `b`. At `b = 0` and when `a = b + 1` the
start point is the end point and the composite is the identity, written as `eqToIso`. -/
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
`E_a|_W ≅ E_l|_W ≅ E_{l + 1}|_W` for `b = l + 1` (`composite_succ`). -/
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
theorem composite_castSucc_succ (l : Fin k)
    (hW : ∀ l' : Fin k, l.castSucc ≤ l'.castSucc → l'.castSucc < l.succ → W ≤ U l') :
    C.composite W l.castSucc_le_succ hW =
      asIso (restrictOpenHom (hW l le_rfl l.castSucc_lt_succ) (C.modification l).hom) := by
  rw [composite_succ C W l le_rfl hW, composite_self, Iso.refl_trans]

/-- Induction on the end point `b` of an interval `a ≤ b` of `Fin (k + 1)`. -/
private theorem le_induction {a : Fin (k + 1)} {P : ∀ b : Fin (k + 1), a ≤ b → Prop}
    (base : P a le_rfl)
    (step : ∀ (l : Fin k) (h : a ≤ l.castSucc), P l.castSucc h →
      P l.succ (h.trans l.castSucc_le_succ)) (b : Fin (k + 1)) (hab : a ≤ b) : P b hab := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.mp hab
    exact base
  | succ l ih =>
    by_cases hal : a ≤ l.castSucc
    · exact step l hal (ih hal)
    · obtain rfl := le_antisymm hab (Fin.castSucc_lt_iff_succ_le.mp (not_le.mp hal))
      exact base

/-- **Composites compose**: `E_a ≅ E_b ≅ E_c` is `E_a ≅ E_c` over an open on which all the
modifications `E_l ⤳ E_{l + 1}`, `a ≤ l < c`, are defined. -/
@[simp]
theorem composite_trans {a b c : Fin (k + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < c → W ≤ U l) :
    C.composite W hab (fun l h₁ h₂ ↦ hW l h₁ (h₂.trans_le hbc)) ≪≫
        C.composite W hbc (fun l h₁ h₂ ↦ hW l (hab.trans h₁) h₂) =
      C.composite W (hab.trans hbc) hW := by
  induction c, hbc using le_induction with
  | base => rw [composite_self, Iso.trans_refl]
  | step l hbl ih =>
    rw [composite_succ C W l hbl, composite_succ C W l (hab.trans hbl), ← Iso.trans_assoc,
      ih fun l' h₁ h₂ ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ)]

/-- The composite of the modifications commutes with morphisms of chains. -/
@[reassoc]
theorem composite_hom_naturality {D : ModificationChain n U} (f : C ⟶ D) {a b : Fin (k + 1)}
    (hab : a ≤ b) (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l) :
    (C.composite W hab hW).hom ≫ (FiniteLocallyFreeSheaf.pullback (ι W)).map (f.app b) =
      (FiniteLocallyFreeSheaf.pullback (ι W)).map (f.app a) ≫ (D.composite W hab hW).hom := by
  induction b, hab using le_induction with
  | base => simp
  | step l hal ih =>
    rw [composite_succ C W l hal, composite_succ D W l hal, Iso.trans_hom, Iso.trans_hom,
      Category.assoc, asIso_hom, asIso_hom,
      (CommSq.restrictOpenHom (hW l hal l.castSucc_lt_succ) ⟨f.comm l⟩).w, ← Category.assoc,
      ih fun l' h₁ h₂ ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ), Category.assoc]

/-- Restricting the composite to a smaller open `W' ≤ W` gives the composite over `W'`. -/
@[simp]
theorem restrictOpenHom_composite_hom {W' : X.Opens} (hW' : W' ≤ W) {a b : Fin (k + 1)}
    (hab : a ≤ b) (hW : ∀ l : Fin k, a ≤ l.castSucc → l.castSucc < b → W ≤ U l) :
    restrictOpenHom hW' (C.composite W hab hW).hom =
      (C.composite W' hab fun l h₁ h₂ ↦ hW'.trans (hW l h₁ h₂)).hom := by
  induction b, hab using le_induction with
  | base => simp
  | step l hal ih =>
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
  induction b, hab using le_induction with
  | base =>
    -- The bundles of the pulled-back chain are by definition the pullbacks of those of `C`.
    rw [composite_self, composite_self, Iso.refl_hom, Iso.refl_hom, pullbackOpenHom_id]
    rfl
  | step l hal ih =>
    rw [composite_succ C W l hal, composite_succ _ W' l hal, Iso.trans_hom, Iso.trans_hom,
      pullbackOpenHom_comp, ih (fun l' h₁ h₂ ↦ hW l' h₁ (h₂.trans l.castSucc_lt_succ))
        (fun l' h₁ h₂ ↦ hW' l' h₁ (h₂.trans l.castSucc_lt_succ)), asIso_hom, asIso_hom,
      pullbackOpenHom_restrictOpenHom, pullback_obj_modification_hom]
    congr 1
    exact (restrictOpenHom_pullbackOpenHom g _ _ _).symm

end Composite

/-! ### Forgetting intermediate bundles -/

section Coarsen

/-- The condition of `isoMk` for isomorphisms of chains whose components are identities: the two
modifications agree. -/
private lemma comp_map_id_eq_map_id_comp {E F : FiniteLocallyFreeSheaf X} {W : X.Opens}
    {φ ψ : (FiniteLocallyFreeSheaf.pullback (ι W)).obj E ⟶
      (FiniteLocallyFreeSheaf.pullback (ι W)).obj F} (h : φ = ψ) :
    φ ≫ (FiniteLocallyFreeSheaf.pullback (ι W)).map (𝟙 F) =
      (FiniteLocallyFreeSheaf.pullback (ι W)).map (𝟙 E) ≫ ψ := by
  simp [h]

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
      C.composite W (s.monotone.imp hab) (Fin.le_of_forall_le_of_monotone s.monotone hV hW) := by
  induction b, hab using le_induction with
  | base =>
    rw [composite_self, composite_self]
    rfl
  | step j haj ih =>
    -- The bundles and modifications of the coarsened chain are by definition those of `C` at the
    -- indices `s j`, so the steps below are composed up to this definitional equality rather than
    -- rewritten.
    refine Iso.ext ((congrArg Iso.hom (composite_succ _ W j haj hW)).trans (Eq.trans ?_
      (congrArg Iso.hom (composite_trans C W (s.monotone.imp haj)
        (s.monotone.imp j.castSucc_le_succ) _))))
    exact congrArg₂ (· ≫ ·)
      (congrArg Iso.hom (ih fun j' h₁ h₂ ↦ hW j' h₁ (h₂.trans j.castSucc_lt_succ)))
      (restrictOpenHom_composite_hom C (V j) (hW j haj j.castSucc_lt_succ) _ (hV j))

section Id

variable {U' : Fin k → X.Opens} (hU' : ∀ (j : Fin k) (l : Fin k), j.castSucc ≤ l.castSucc →
  l.castSucc < j.succ → U' j ≤ U l)

/-- Coarsening along the identity only restricts the modifications to the opens `U'_j`. -/
def coarsenIdIso :
    coarsen OrderHom.id hU' ≅ restrict (n := n) fun j ↦ hU' j j le_rfl j.castSucc_lt_succ :=
  -- The modification of the coarsened chain is by definition a composite of length one, and the
  -- components of the isomorphisms are identities.
  NatIso.ofComponents (fun C ↦ isoMk (fun j ↦ Iso.refl (C.bundle j).obj) fun j ↦
    comp_map_id_eq_map_id_comp (congrArg Iso.hom (composite_castSucc_succ C (U' j) j _)))
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp] lemma coarsenIdIso_hom_app_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((coarsenIdIso hU').hom.app C).app j = 𝟙 (C.bundle j).obj := (rfl)

@[simp] lemma coarsenIdIso_inv_app_app (C : ModificationChain n U) (j : Fin (k + 1)) :
    ((coarsenIdIso hU').inv.app C).app j = 𝟙 (C.bundle j).obj := (rfl)

end Id

variable {V' : Fin k'' → X.Opens} (s' : Fin (k'' + 1) →o Fin (k' + 1))
  (hV' : ∀ (j : Fin k'') (i : Fin k'), s' j.castSucc ≤ i.castSucc →
    i.castSucc < s' j.succ → V' j ≤ V i)

/-- **Coarsening twice is coarsening once**, along the composite of the index maps. The bundles are
the same, so the components are identities. -/
def coarsenCompIso :
    coarsen (n := n) s hV ⋙ coarsen s' hV' ≅
      coarsen (s.comp s') fun j l h₁ h₂ ↦
        Fin.le_of_forall_le_of_monotone s.monotone hV (hV' j) l h₁ h₂ :=
  -- By definition the bundles of both chains are the `E_{s (s' j)}`, and the modifications of the
  -- first are composites of composites.
  NatIso.ofComponents (fun C ↦ isoMk (fun j ↦ Iso.refl (C.bundle (s (s' j))).obj) fun j ↦
    comp_map_id_eq_map_id_comp (congrArg Iso.hom (composite_coarsen_obj s hV C (V' j) _ (hV' j))))
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp] lemma coarsenCompIso_hom_app_app (C : ModificationChain n U) (j : Fin (k'' + 1)) :
    ((coarsenCompIso s hV s' hV').hom.app C).app j = 𝟙 (C.bundle (s (s' j))).obj := (rfl)

@[simp] lemma coarsenCompIso_inv_app_app (C : ModificationChain n U) (j : Fin (k'' + 1)) :
    ((coarsenCompIso s hV s' hV').inv.app C).app j = 𝟙 (C.bundle (s (s' j))).obj := (rfl)

/-- **Coarsening commutes with pullback** along `g : Y ⟶ X`: the bundles of both chains are the
pullbacks of the `E_{s j}`, and the composites of the pulled-back modifications are the pullbacks
of the composites (`pullbackOpenHom_composite_hom`). -/
def coarsenPullbackIso (g : Y ⟶ X) {U' : Fin k → Y.Opens} {V' : Fin k' → Y.Opens}
    (hU : ∀ l, U' l ≤ g ⁻¹ᵁ U l) (hVU : ∀ j, V' j ≤ g ⁻¹ᵁ V j)
    (hV' : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc →
      l.castSucc < s j.succ → V' j ≤ U' l) :
    coarsen s hV ⋙ ModificationChain.pullback g hVU ≅
      ModificationChain.pullback (n := n) g hU ⋙ coarsen s hV' :=
  -- By definition the bundles of both chains are the pullbacks of the `E_{s j}`.
  NatIso.ofComponents (fun C ↦ isoMk
    (fun j ↦ Iso.refl ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle (s j)).obj)) fun j ↦
      comp_map_id_eq_map_id_comp
        (pullbackOpenHom_composite_hom C (V j) g hU (hVU j) _ (hV j) (hV' j)))
    fun _ ↦ hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

@[simp] lemma coarsenPullbackIso_hom_app_app (g : Y ⟶ X) {U' : Fin k → Y.Opens}
    {V' : Fin k' → Y.Opens} (hU : ∀ l, U' l ≤ g ⁻¹ᵁ U l) (hVU : ∀ j, V' j ≤ g ⁻¹ᵁ V j)
    (hV' : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc →
      l.castSucc < s j.succ → V' j ≤ U' l) (C : ModificationChain n U) (j : Fin (k' + 1)) :
    ((coarsenPullbackIso s hV g hU hVU hV').hom.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle (s j)).obj) := (rfl)

@[simp] lemma coarsenPullbackIso_inv_app_app (g : Y ⟶ X) {U' : Fin k → Y.Opens}
    {V' : Fin k' → Y.Opens} (hU : ∀ l, U' l ≤ g ⁻¹ᵁ U l) (hVU : ∀ j, V' j ≤ g ⁻¹ᵁ V j)
    (hV' : ∀ (j : Fin k') (l : Fin k), s j.castSucc ≤ l.castSucc →
      l.castSucc < s j.succ → V' j ≤ U' l) (C : ModificationChain n U) (j : Fin (k' + 1)) :
    ((coarsenPullbackIso s hV g hU hVU hV').inv.app C).app j =
      𝟙 ((FiniteLocallyFreeSheaf.pullback g).obj (C.bundle (s j)).obj) := (rfl)

end Coarsen

end

end TauCeti.AlgebraicGeometry.ModificationChain
