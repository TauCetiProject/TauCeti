/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.CategoryTheory.Products.Basic
import TauCeti.AlgebraicTopology.SimplexCategory.OrdinalSum
import TauCeti.Data.Fin.Basic
import TauCeti.Order.Fin.Basic

/-!
# Disjoint ordinal sum with both endpoints preserved

The ordinal sum of a bottom-preserving map and a top-preserving map preserves
both endpoints. The resulting functor `botTopOrdinalSum` takes `⦋n⦌, ⦋m⦌` to
`⦋n + m + 1⦌`. Its two blocks remain disjoint, including when either factor is
`⦋0⦌`. Restriction to the two blocks characterizes the resulting map.

This is the finite-ordinal operation for composing a top-preserving and a
bottom-preserving hom in the walking adjunction, with output in the interval
model of its negative endomorphisms. Diagrammatic composition reverses the
order of the factors: the bottom-preserving factor forms the first block.
The identification with walking-adjunction cells is separate from this
construction.

The underlying ordinal sum is Robin Carlier's monoidal structure on
`AugmentedSimplexCategory` in Mathlib; no new monotone-map construction is needed.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of
  monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory _root_.AugmentedSimplexCategory

/-- The ordinal sum of a bottom-preserving map and a top-preserving map preserves
both endpoints. -/
lemma preservesEndpoints_tensorHomOf
    {X Y : BotPreserving} {Z W : TopPreserving} (f : X ⟶ Y) (g : Z ⟶ W) :
    preservesEndpoints (tensorHomOf f.hom g.hom) := by
  rw [preservesEndpoints_iff, preservesBot_iff, preservesTop_iff]
  constructor
  · have h : inl' X.obj Z.obj ≫ tensorHomOf f.hom g.hom =
        f.hom ≫ inl' Y.obj W.obj :=
      inl_comp_tensorHom (x₁ := WithInitial.of X.obj) (y₁ := WithInitial.of Y.obj)
        (x₂ := WithInitial.of Z.obj) (y₂ := WithInitial.of W.obj) f.hom g.hom
    have h₀ := congrArg (fun k ↦ k.toOrderHom 0) h
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      BotPreserving.hom_toOrderHom_zero] at h₀
    convert h₀ using 2 <;>
      simp [inl'_eval, Fin.ext_iff]
  · have h : inr' X.obj Z.obj ≫ tensorHomOf f.hom g.hom =
        g.hom ≫ inr' Y.obj W.obj :=
      inr_comp_tensorHom (x₁ := WithInitial.of X.obj) (y₁ := WithInitial.of Y.obj)
        (x₂ := WithInitial.of Z.obj) (y₂ := WithInitial.of W.obj) f.hom g.hom
    have h₁ := congrArg (fun k ↦ k.toOrderHom (Fin.last Z.obj.len)) h
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      TopPreserving.hom_toOrderHom_last] at h₁
    convert h₁ using 2 <;>
      simp [inr'_eval, Fin.ext_iff, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Disjoint ordinal sum, with the bottom-preserving factor first and the
top-preserving factor second, as a functor to endpoint-preserving ordinals. -/
-- The body is exposed because vertex types in the computation formulas depend
-- on the dimension of the output ordinal.
@[expose]
def botTopOrdinalSum : BotPreserving × TopPreserving ⥤ EndpointPreserving where
  obj X := ⟨tensorObjOf X.1.obj X.2.obj⟩
  map f := ⟨tensorHomOf f.1.hom f.2.hom, preservesEndpoints_tensorHomOf f.1 f.2⟩
  map_id X := by
    apply WideSubcategory.hom_ext
    exact tensor_id (WithInitial.of X.1.obj) (WithInitial.of X.2.obj)
  map_comp {X Y Z} f g := by
    apply WideSubcategory.hom_ext
    exact (tensorHom_comp_tensorHom
      (x₁ := WithInitial.of X.1.obj) (y₁ := WithInitial.of Y.1.obj)
      (z₁ := WithInitial.of Z.1.obj) (x₂ := WithInitial.of X.2.obj)
      (y₂ := WithInitial.of Y.2.obj) (z₂ := WithInitial.of Z.2.obj)
      f.1.hom f.2.hom g.1.hom g.2.hom).symm

@[simp]
lemma botTopOrdinalSum_obj (X : BotPreserving × TopPreserving) :
    botTopOrdinalSum.obj X = EndpointPreserving.mk (X.1.obj.len + X.2.obj.len + 1) :=
  (rfl)

-- Keep sums folded during simplification so the block-restriction rules apply.
lemma botTopOrdinalSum_map_hom {X Y : BotPreserving × TopPreserving} (f : X ⟶ Y) :
    (botTopOrdinalSum.map f).hom = tensorHomOf f.1.hom f.2.hom :=
  (rfl)

/-- Restricting the disjoint sum to its first block recovers the bottom-preserving map. -/
@[reassoc, simp]
lemma inl_comp_botTopOrdinalSum_map {X Y : BotPreserving × TopPreserving} (f : X ⟶ Y) :
    inl' X.1.obj X.2.obj ≫ (botTopOrdinalSum.map f).hom =
      f.1.hom ≫ inl' Y.1.obj Y.2.obj :=
  inl_comp_tensorHom (x₁ := WithInitial.of X.1.obj) (y₁ := WithInitial.of Y.1.obj)
    (x₂ := WithInitial.of X.2.obj) (y₂ := WithInitial.of Y.2.obj) f.1.hom f.2.hom

/-- Restricting the disjoint sum to its second block recovers the top-preserving map. -/
@[reassoc, simp]
lemma inr_comp_botTopOrdinalSum_map {X Y : BotPreserving × TopPreserving} (f : X ⟶ Y) :
    inr' X.1.obj X.2.obj ≫ (botTopOrdinalSum.map f).hom =
      f.2.hom ≫ inr' Y.1.obj Y.2.obj :=
  inr_comp_tensorHom (x₁ := WithInitial.of X.1.obj) (y₁ := WithInitial.of Y.1.obj)
    (x₂ := WithInitial.of X.2.obj) (y₂ := WithInitial.of Y.2.obj) f.1.hom f.2.hom

/-- A map between the output ordinals is the disjoint sum of two given maps
exactly when its restrictions to both blocks are those maps followed by the
respective inclusions. -/
lemma eq_botTopOrdinalSum_map_iff {X Y : BotPreserving × TopPreserving}
    (h : botTopOrdinalSum.obj X ⟶ botTopOrdinalSum.obj Y) (f : X ⟶ Y) :
    h = botTopOrdinalSum.map f ↔
      inl' X.1.obj X.2.obj ≫ h.hom = f.1.hom ≫ inl' Y.1.obj Y.2.obj ∧
      inr' X.1.obj X.2.obj ≫ h.hom = f.2.hom ≫ inr' Y.1.obj Y.2.obj := by
  constructor
  · rintro rfl
    exact ⟨inl_comp_botTopOrdinalSum_map f, inr_comp_botTopOrdinalSum_map f⟩
  · rintro ⟨hl, hr⟩
    apply WideSubcategory.hom_ext
    exact tensorObj_hom_ext
      (x := WithInitial.of X.1.obj) (y := WithInitial.of X.2.obj)
      (z := WithInitial.of (tensorObjOf Y.1.obj Y.2.obj)) h.hom
      (botTopOrdinalSum.map f).hom
      (hl.trans (inl_comp_botTopOrdinalSum_map f).symm)
      (hr.trans (inr_comp_botTopOrdinalSum_map f).symm)

/-- On the first factor of a disjoint ordinal sum, a bottom-preserving coface map
gives a restricted endpoint-preserving coface map in the first block. -/
lemma botTopOrdinalSum_map_δ_id {n k : ℕ} (i : Fin (n + 1)) :
    botTopOrdinalSum.map (X := (BotPreserving.mk n, TopPreserving.mk k))
      (Y := (BotPreserving.mk (n + 1), TopPreserving.mk k))
      (BotPreserving.δ i, 𝟙 (TopPreserving.mk k)) =
      EndpointPreserving.δ (n := n + k) ⟨i.val, by omega⟩ ≫
        eqToHom (congrArg EndpointPreserving.mk (by simp; omega)) := by
  apply WideSubcategory.hom_ext
  have hrhs : (EndpointPreserving.δ (n := n + k) ⟨i.val, by omega⟩ ≫
      eqToHom (congrArg EndpointPreserving.mk (by simp; omega))).hom =
      _root_.SimplexCategory.δ (n := n + k + 1) ⟨i.val + 1, by omega⟩ ≫
        eqToHom (congrArg SimplexCategory.mk (by simp; omega) :
          ⦋n + k + 2⦌ = tensorObjOf ⦋n + 1⦌ ⦋k⦌) := by
    rw [WideSubcategory.comp_def, EndpointPreserving.δ_hom]
    exact congrArg (_ ≫ ·) (eqToHom_map (wideSubcategoryInclusion preservesEndpoints) _)
  rw [hrhs]
  apply tensorObj_hom_ext (x := WithInitial.of ⦋n⦌) (y := WithInitial.of ⦋k⦌)
    (z := WithInitial.of ⦋(n + 1) + k + 1⦌)
  · change inl' ⦋n⦌ ⦋k⦌ ≫ _ = inl' ⦋n⦌ ⦋k⦌ ≫ _
    -- Expose the block inclusion before rewriting with `inl_comp_botTopOrdinalSum_map`.
    erw [inl_comp_botTopOrdinalSum_map]
    apply Hom.ext; apply OrderHom.ext; funext j; apply Fin.ext
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      BotPreserving.δ_hom, toOrderHom_δ_apply, inl'_eval,
      _root_.SimplexCategory.eqToHom_toOrderHom, OrderEmbedding.toOrderHom_coe,
      OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, Fin.val_cast, Fin.val_castAdd,
      Fin.val_succAbove, Fin.val_succ]
  · change inr' ⦋n⦌ ⦋k⦌ ≫ _ = inr' ⦋n⦌ ⦋k⦌ ≫ _
    -- Expose the block inclusion before rewriting with `inr_comp_botTopOrdinalSum_map`.
    erw [inr_comp_botTopOrdinalSum_map]
    apply Hom.ext; apply OrderHom.ext; funext j; apply Fin.ext
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      WideSubcategory.id_def, id_toOrderHom, OrderHom.id_coe, id_eq, inr'_eval,
      toOrderHom_δ_apply, _root_.SimplexCategory.eqToHom_toOrderHom,
      OrderEmbedding.toOrderHom_coe, OrderIso.coe_toOrderEmbedding,
      Fin.castOrderIso_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_succAbove]
    split_ifs <;> omega

/-- On the first factor of a disjoint ordinal sum, a bottom-preserving codegeneracy map
gives a restricted endpoint-preserving codegeneracy map in the first block. -/
lemma botTopOrdinalSum_map_σ_id {n k : ℕ} (i : Fin (n + 1)) :
    botTopOrdinalSum.map (X := (BotPreserving.mk (n + 1), TopPreserving.mk k))
      (Y := (BotPreserving.mk n, TopPreserving.mk k))
      (BotPreserving.σ i, 𝟙 (TopPreserving.mk k)) =
      eqToHom (congrArg EndpointPreserving.mk (by simp; omega)) ≫
        EndpointPreserving.σ (n := n + k + 1) ⟨i.val, by omega⟩ := by
  have he : (⦋n + k + 2⦌ : SimplexCategory) = tensorObjOf ⦋n + 1⦌ ⦋k⦌ :=
    congrArg SimplexCategory.mk (by simp; omega)
  have hgc₁ : GaloisConnection
      (botTopOrdinalSum.map (X := (BotPreserving.mk n, TopPreserving.mk k))
        (Y := (BotPreserving.mk (n + 1), TopPreserving.mk k))
        (BotPreserving.δ i, 𝟙 (TopPreserving.mk k))).hom.toOrderHom
      (botTopOrdinalSum.map (X := (BotPreserving.mk (n + 1), TopPreserving.mk k))
        (Y := (BotPreserving.mk n, TopPreserving.mk k))
        (BotPreserving.σ i, 𝟙 (TopPreserving.mk k))).hom.toOrderHom :=
    galoisConnection_tensorHomOf
      (by
        rw [BotPreserving.δ_hom, BotPreserving.σ_hom]
        exact Fin.galoisConnection_succ_succAbove_predAbove i)
      GaloisConnection.id
  have hgc_eq : ∀ {X Y : SimplexCategory} (e : X = Y),
      GaloisConnection (eqToHom e).toOrderHom (eqToHom e.symm).toOrderHom := by
    rintro X _ rfl; exact GaloisConnection.id
  have hgc₂ : GaloisConnection
      (EndpointPreserving.δ (n := n + k) ⟨i.val, by omega⟩ ≫
        eqToHom (congrArg EndpointPreserving.mk (by omega) :
          EndpointPreserving.mk (n + k + 2) = EndpointPreserving.mk (n + 1 + k + 1))).hom.toOrderHom
      (eqToHom (congrArg EndpointPreserving.mk (by omega) :
          EndpointPreserving.mk (n + 1 + k + 1) = EndpointPreserving.mk (n + k + 2)) ≫
        EndpointPreserving.σ (n := n + k + 1) ⟨i.val, by omega⟩).hom.toOrderHom := by
    have hl : (EndpointPreserving.δ (n := n + k) ⟨i.val, by omega⟩ ≫
        eqToHom (congrArg EndpointPreserving.mk (by omega) :
          EndpointPreserving.mk (n + k + 2) = EndpointPreserving.mk (n + 1 + k + 1))).hom =
        _root_.SimplexCategory.δ (⟨i.val, by omega⟩ : Fin (n + k + 2)).succ ≫ eqToHom he := by
      rw [WideSubcategory.comp_def, EndpointPreserving.δ_hom]
      exact congrArg (_ ≫ ·) (eqToHom_map (wideSubcategoryInclusion preservesEndpoints) _)
    have hr : (eqToHom (congrArg EndpointPreserving.mk (by omega) :
          EndpointPreserving.mk (n + 1 + k + 1) = EndpointPreserving.mk (n + k + 2)) ≫
        EndpointPreserving.σ (n := n + k + 1) ⟨i.val, by omega⟩).hom =
        eqToHom he.symm ≫ _root_.SimplexCategory.σ (n := n + k + 1) ⟨i.val, by omega⟩ := by
      rw [WideSubcategory.comp_def, EndpointPreserving.σ_hom]
      exact congrArg (· ≫ _) (eqToHom_map (wideSubcategoryInclusion preservesEndpoints) _)
    rw [hl, hr]
    exact (Fin.galoisConnection_succ_succAbove_predAbove (n := n + k + 1)
      ⟨i.val, by omega⟩).compose (hgc_eq he)
  exact EndpointPreserving.hom_ext' <| OrderHom.ext _ _ <| funext fun x ↦
    hgc₁.u_unique hgc₂ fun a ↦ by rw [botTopOrdinalSum_map_δ_id]; rfl

/-- On the second factor of a disjoint ordinal sum, a top-preserving coface map
gives a restricted endpoint-preserving coface map in the second block. -/
lemma botTopOrdinalSum_map_id_δ {n k : ℕ} (i : Fin (k + 1)) :
    botTopOrdinalSum.map (X := (BotPreserving.mk n, TopPreserving.mk k))
      (Y := (BotPreserving.mk n, TopPreserving.mk (k + 1)))
      (𝟙 (BotPreserving.mk n), TopPreserving.δ i) =
      EndpointPreserving.δ (n := n + k) ⟨n + i.val, by omega⟩ := by
  apply WideSubcategory.hom_ext
  -- Unfold `EndpointPreserving.δ` to its underlying simplex face map.
  erw [EndpointPreserving.δ_hom]
  have hp : (⟨n + i.val, by omega⟩ : Fin (n + k + 1)).succ.castSucc =
      (Fin.natAdd (n + 1) i.castSucc).cast (Nat.succ_add n (k + 2)) := by
    ext; simp; omega
  have hcast : ∀ {a b : ℕ} (h : a = b) (p : Fin (a + 1)) (x : Fin a),
      (p.cast (congrArg (· + 1) h)).succAbove (x.cast h) =
        (p.succAbove x).cast (congrArg (· + 1) h) := by
    rintro a _ rfl p x; rfl
  apply tensorObj_hom_ext (x := WithInitial.of ⦋n⦌) (y := WithInitial.of ⦋k⦌)
    (z := WithInitial.of ⦋n + (k + 1) + 1⦌)
  · change inl' ⦋n⦌ ⦋k⦌ ≫ _ = inl' ⦋n⦌ ⦋k⦌ ≫ _
    -- Expose the block inclusion before rewriting with `inl_comp_botTopOrdinalSum_map`.
    erw [inl_comp_botTopOrdinalSum_map]
    apply Hom.ext; apply OrderHom.ext; funext j
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      WideSubcategory.id_def, id_toOrderHom, OrderHom.id_coe, id_eq, inl'_eval,
      toOrderHom_δ_apply, hp]
    simpa [Fin.natAdd_succAbove_castAdd] using
      (hcast (Nat.succ_add n (k + 1)) (Fin.natAdd (n + 1) i.castSucc) (j.castAdd (k + 1))).symm
  · change inr' ⦋n⦌ ⦋k⦌ ≫ _ = inr' ⦋n⦌ ⦋k⦌ ≫ _
    -- Expose the block inclusion before rewriting with `inr_comp_botTopOrdinalSum_map`.
    erw [inr_comp_botTopOrdinalSum_map]
    apply Hom.ext; apply OrderHom.ext; funext j
    simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      TopPreserving.δ_hom, toOrderHom_δ_apply, inr'_eval, hp]
    simpa [Fin.natAdd_succAbove_natAdd] using
      (hcast (Nat.succ_add n (k + 1)) (Fin.natAdd (n + 1) i.castSucc) (j.natAdd (n + 1))).symm

/-- On the second factor of a disjoint ordinal sum, a top-preserving codegeneracy map
gives a restricted endpoint-preserving codegeneracy map in the second block. -/
lemma botTopOrdinalSum_map_id_σ {n k : ℕ} (i : Fin (k + 1)) :
    botTopOrdinalSum.map (X := (BotPreserving.mk n, TopPreserving.mk (k + 1)))
      (Y := (BotPreserving.mk n, TopPreserving.mk k))
      (𝟙 (BotPreserving.mk n), TopPreserving.σ i) =
      EndpointPreserving.σ (n := n + k + 1) ⟨n + 1 + i.val, by omega⟩ := by
  have hgc₁ : GaloisConnection
      (botTopOrdinalSum.map (X := (BotPreserving.mk n, TopPreserving.mk (k + 1)))
        (Y := (BotPreserving.mk n, TopPreserving.mk k))
        (𝟙 (BotPreserving.mk n), TopPreserving.σ i)).hom.toOrderHom
      (botTopOrdinalSum.map (X := (BotPreserving.mk n, TopPreserving.mk k))
        (Y := (BotPreserving.mk n, TopPreserving.mk (k + 1)))
        (𝟙 (BotPreserving.mk n), TopPreserving.δ i)).hom.toOrderHom :=
    galoisConnection_tensorHomOf GaloisConnection.id
      (by
        rw [TopPreserving.σ_hom, TopPreserving.δ_hom]
        exact Fin.galoisConnection_predAbove_castSucc_succAbove i)
  have hgc₂ : GaloisConnection
      (EndpointPreserving.σ (n := n + k + 1) ⟨n + 1 + i.val, by omega⟩).hom.toOrderHom
      (EndpointPreserving.δ (n := n + k) ⟨n + i.val, by omega⟩).hom.toOrderHom := by
    have hidx : (⟨n + i.val, by omega⟩ : Fin (n + k + 1)).succ.castSucc =
        (⟨n + 1 + i.val, by omega⟩ : Fin (n + k + 2)).castSucc := by
      ext; simp; omega
    rw [EndpointPreserving.σ_hom, EndpointPreserving.δ_hom, hidx]
    exact Fin.galoisConnection_predAbove_castSucc_succAbove ⟨n + 1 + i.val, by omega⟩
  exact EndpointPreserving.hom_ext' <| OrderHom.ext _ _ <| funext fun x ↦
    hgc₁.l_unique hgc₂ fun a ↦ by rw [botTopOrdinalSum_map_id_δ]; rfl

end TauCeti.SimplexCategory
