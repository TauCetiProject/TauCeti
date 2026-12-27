/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Reduced
public import TauCeti.Order.Interval.Proper
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Reduced.MayerVietoris
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Reduced.QuasiIso
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.TheoremA
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder

/-!
# The homology of the poset of proper intervals

Let `α` be a bounded partially ordered set with `⊥ ≠ ⊤`. The poset `TauCeti.ProperInterval α` of the
closed intervals `[a, b]` of `α` other than `[⊥, ⊤]` is the union of the lower sets of the intervals
with `a ≠ ⊥` and of those with `b ≠ ⊤`. Both are conically contractible, by
`[a, b] ≤ [a, ⊤] ≥ [⊤, ⊤]` and `[a, b] ≤ [⊥, b] ≥ [⊥, ⊥]`, and their intersection is the poset of
closed intervals of the proper part of `α`. By Mayer–Vietoris the reduced homology of the nerve of
`ProperInterval α` is that of the intersection, shifted by one.

For any preorder `T`, the map sending a closed interval of `T` to its greatest element induces an
isomorphism on the homology of nerves. This is Quillen's Theorem A: the intervals `[a, b]` with
`b ≤ t` are conically contractible, by `[a, b] ≤ [a, t] ≥ [t, t]`. So the reduced homology of the
nerve of `ProperInterval α` is that of the unreduced suspension of the order complex of the proper
part of `α`.

## Main declarations

* `TauCeti.quasiIso_chainComplexMap_nerveMap_sndHom`: the poset of closed intervals of `T` has the
  homology of `T`.
* `TauCeti.ProperInterval.augmentedHomologyIso`: the suspension isomorphism.
* `TauCeti.ProperInterval.homologyMap_augmentedHomologyIso_hom`: it is natural for isomorphisms of
  bounded orders.

## References

* D. Quillen, *Finite generation of the groups Kᵢ of rings of algebraic integers*, Lecture Notes in
  Math. 341 (1973), 179–198, Section 1.
* D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
  (1978), 101–128, Section 1, for conically contractible posets.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v' u'

namespace TauCeti

variable {A : Type u'} [Category.{v'} A] [HasCoproducts.{u} A]

section Interval

variable (T : Type u) [Preorder T] (R : A)

/-- The intervals with greatest element at most `t` contract to `[t, t]`, through
`[a, b] ≤ [a, t] ≥ [t, t]`. -/
private lemma isIso_homologyMap_terminal_nerve_costructuredArrow_sndHom [Preadditive A]
    [CategoryWithHomology A] (t : T) (n : ℕ) :
    IsIso (SSet.homologyMap (terminal.from (nerve
      (CostructuredArrow (NonemptyInterval.sndHom T).monotone.functor t))) R n) := by
  let F := (NonemptyInterval.sndHom T).monotone.functor
  let extend (X : CostructuredArrow F t) : CostructuredArrow F t :=
    CostructuredArrow.mk (S := F) (Y := (⟨(X.left.fst, t), X.left.fst_le_snd.trans X.hom.le⟩ :
      NonemptyInterval T)) (𝟙 t)
  let G : CostructuredArrow F t ⥤ CostructuredArrow F t :=
    { obj := extend
      map f := CostructuredArrow.homMk (homOfLE ⟨f.left.le.1, le_rfl⟩) }
  let c : CostructuredArrow F t :=
    CostructuredArrow.mk (S := F) (Y := NonemptyInterval.pure t) (𝟙 t)
  have h₁ : 𝟭 _ ⟶ G :=
    { app X := CostructuredArrow.homMk (homOfLE ⟨le_rfl, X.hom.le⟩) }
  have h₂ : (Functor.const _).obj c ⟶ G :=
    { app X := CostructuredArrow.homMk (homOfLE ⟨X.left.fst_le_snd.trans X.hom.le, le_rfl⟩) }
  exact ((Zigzag.of_hom h₁).trans (Zigzag.of_inv h₂)).isIso_homologyMap_terminal_nerve R n

/-- **The nerve of the poset of nonempty closed intervals of `T` has the homology of the nerve of
`T`.** The map which sends an interval to its greatest element induces a quasi-isomorphism of chain
complexes. -/
theorem quasiIso_chainComplexMap_nerveMap_sndHom [Abelian A] [AB4OfSize.{u} A] :
    QuasiIso (SSet.chainComplexMap (nerveMap (NonemptyInterval.sndHom T).monotone.functor) R) :=
  Functor.quasiIso_chainComplexMap_nerveMap
    (isIso_homologyMap_terminal_nerve_costructuredArrow_sndHom T R)

end Interval

section Pieces

variable [Preadditive A] [CategoryWithHomology A] (α : Type u) [PartialOrder α] [BoundedOrder α]
  [Nontrivial α] (R : A)

/-- The proper intervals `[a, b]` with `a ≠ ⊥` contract to `[⊤, ⊤]`, through
`[a, b] ≤ [a, ⊤] ≥ [⊤, ⊤]`. So the reduced homology of their nerve vanishes. -/
private lemma exactAt_augmentedChainComplex_nerve_lowerPart (n : ℕ) :
    ((nerve (ProperInterval.lowerPart α)).augmentedChainComplex R).ExactAt n := by
  let g : ProperInterval.lowerPart α →o ProperInterval.lowerPart α :=
    { toFun I :=
        have h := ProperInterval.mem_lowerPart.1 I.property
        ⟨⟨⟨⟨I.val.val.fst, ⊤⟩, le_top⟩, NonemptyInterval.ne_top_iff.2 (.inl h)⟩,
          ProperInterval.mem_lowerPart.2 h⟩
      monotone' _ _ h := ⟨h.1, le_rfl⟩ }
  let c : ProperInterval.lowerPart α :=
    ⟨⟨.pure ⊤, NonemptyInterval.ne_top_iff.2 (.inl top_ne_bot)⟩,
      ProperInterval.mem_lowerPart.2 top_ne_bot⟩
  have h₁ : 𝟭 _ ⟶ g.monotone.functor := { app I := homOfLE ⟨le_rfl, le_top⟩ }
  have h₂ : (Functor.const _).obj c ⟶ g.monotone.functor := { app I := homOfLE ⟨le_top, le_rfl⟩ }
  obtain _ | n := n
  · have : (nerve (ProperInterval.lowerPart α)).Nonempty := ⟨nerveEquiv.symm c⟩
    exact SSet.augmentedChainComplex_exactAt_zero _ R
  · have := ((Zigzag.of_hom h₁).trans (Zigzag.of_inv h₂)).isIso_homologyMap_terminal_nerve R n
    exact (SSet.augmentedChainComplex_exactAt_succ_iff _ R n).2 inferInstance

/-- The proper intervals `[a, b]` with `b ≠ ⊤` contract to `[⊥, ⊥]`, through
`[a, b] ≤ [⊥, b] ≥ [⊥, ⊥]`. So the reduced homology of their nerve vanishes. -/
private lemma exactAt_augmentedChainComplex_nerve_upperPart (n : ℕ) :
    ((nerve (ProperInterval.upperPart α)).augmentedChainComplex R).ExactAt n := by
  let g : ProperInterval.upperPart α →o ProperInterval.upperPart α :=
    { toFun I :=
        have h := ProperInterval.mem_upperPart.1 I.property
        ⟨⟨⟨⟨⊥, I.val.val.snd⟩, bot_le⟩, NonemptyInterval.ne_top_iff.2 (.inr h)⟩,
          ProperInterval.mem_upperPart.2 h⟩
      monotone' _ _ h := ⟨le_rfl, h.2⟩ }
  let c : ProperInterval.upperPart α :=
    ⟨⟨.pure ⊥, NonemptyInterval.ne_top_iff.2 (.inr bot_ne_top)⟩,
      ProperInterval.mem_upperPart.2 bot_ne_top⟩
  have h₁ : 𝟭 _ ⟶ g.monotone.functor := { app I := homOfLE ⟨bot_le, le_rfl⟩ }
  have h₂ : (Functor.const _).obj c ⟶ g.monotone.functor := { app I := homOfLE ⟨le_rfl, bot_le⟩ }
  obtain _ | n := n
  · have : (nerve (ProperInterval.upperPart α)).Nonempty := ⟨nerveEquiv.symm c⟩
    exact SSet.augmentedChainComplex_exactAt_zero _ R
  · have := ((Zigzag.of_hom h₁).trans (Zigzag.of_inv h₂)).isIso_homologyMap_terminal_nerve R n
    exact (SSet.augmentedChainComplex_exactAt_succ_iff _ R n).2 inferInstance

end Pieces

section Square

variable (α : Type u) [PartialOrder α] [BoundedOrder α]

/-- A square of nerves of monotone maps commutes when it commutes on elements. -/
private lemma nerveMap_comp_eq_of_forall {P Q Q' S : Type u} [PartialOrder P] [PartialOrder Q]
    [PartialOrder Q'] [PartialOrder S] {f : P → Q} {g : Q → S} {f' : P → Q'} {g' : Q' → S}
    (hf : Monotone f) (hg : Monotone g) (hf' : Monotone f') (hg' : Monotone g')
    (h : ∀ x, g (f x) = g' (f' x)) :
    nerveMap hf.functor ≫ nerveMap hg.functor = nerveMap hf'.functor ≫ nerveMap hg'.functor :=
  nerve.hom_ext_of_preorder fun x ↦ h (nerveEquiv x)

/-- The intervals of the proper part, as intervals with `a ≠ ⊥`. -/
private def toLowerPart : NonemptyInterval (ProperPart α) ↪o ProperInterval.lowerPart α :=
  (ProperInterval.infEquiv α).symm.toOrderEmbedding.trans
    (Subtype.orderEmbedding fun _ h ↦ h.1)

/-- The intervals of the proper part, as intervals with `b ≠ ⊤`. -/
private def toUpperPart : NonemptyInterval (ProperPart α) ↪o ProperInterval.upperPart α :=
  (ProperInterval.infEquiv α).symm.toOrderEmbedding.trans
    (Subtype.orderEmbedding fun _ h ↦ h.2)

private lemma coe_toLowerPart (I : NonemptyInterval (ProperPart α)) :
    (toLowerPart α I).val = ((ProperInterval.infEquiv α).symm I).val := rfl

private lemma coe_toUpperPart (I : NonemptyInterval (ProperPart α)) :
    (toUpperPart α I).val = ((ProperInterval.infEquiv α).symm I).val := rfl

/-- The inclusion of the intervals with `a ≠ ⊥`. -/
private abbrev lowerPartEmbedding : ProperInterval.lowerPart α ↪o ProperInterval α :=
  OrderEmbedding.subtype _

/-- The inclusion of the intervals with `b ≠ ⊤`. -/
private abbrev upperPartEmbedding : ProperInterval.upperPart α ↪o ProperInterval α :=
  OrderEmbedding.subtype _

/-- The nerve of the poset of proper intervals is the union of the nerves of its two parts. -/
private lemma isPushout_nerve_properInterval :
    IsPushout (nerveMap (toLowerPart α).monotone.functor)
      (nerveMap (toUpperPart α).monotone.functor)
      (nerveMap (lowerPartEmbedding α).monotone.functor)
      (nerveMap (upperPartEmbedding α).monotone.functor) := by
  have hl : Set.range (lowerPartEmbedding α) = ProperInterval.lowerPart α := Subtype.range_coe
  have hu : Set.range (upperPartEmbedding α) = ProperInterval.upperPart α := Subtype.range_coe
  refine nerve.isPushout_nerveMap_of_isLowerSet (g := (toUpperPart α).toOrderHom)
    (fun _ ↦ rfl) ?_ ?_ ?_ fun x y h ↦ ?_
  · exact hl ▸ (ProperInterval.lowerPart α).lower
  · exact hu ▸ (ProperInterval.upperPart α).lower
  · rw [hl, hu, ← LowerSet.coe_sup, ProperInterval.lowerPart_sup_upperPart, LowerSet.coe_top]
  · have h' : x.val = y.val := h
    let z : ↥(ProperInterval.lowerPart α ⊓ ProperInterval.upperPart α) :=
      ⟨x.val, LowerSet.mem_inf_iff.2 ⟨x.property, h' ▸ y.property⟩⟩
    have hz := congrArg Subtype.val ((ProperInterval.infEquiv α).symm_apply_apply z)
    exact ⟨ProperInterval.infEquiv α z, Subtype.ext ((coe_toLowerPart α _).trans hz),
      Subtype.ext ((coe_toUpperPart α _).trans (hz.trans h'))⟩

end Square

namespace ProperInterval

variable [Abelian A] [AB4OfSize.{u} A]

section Iso

variable (α : Type u) [PartialOrder α] [BoundedOrder α] [Nontrivial α] (R : A)

/-- **The nerve of the poset of proper intervals is a suspension of the order complex of the proper
part**, in reduced homology: for a nontrivial bounded partially ordered set `α`, the reduced
homology of the nerve of `ProperInterval α` in degree `n` is that of the nerve of `ProperPart α` in
degree `n - 1`. This includes the case `n = 0`, in which the latter is `R` or zero according to
whether the proper part is empty. The degrees in the statement are those of the augmented chain
complexes, which are larger by one. -/
def augmentedHomologyIso (n : ℕ) :
    ((nerve (ProperInterval α)).augmentedChainComplex R).homology (n + 1) ≅
      ((nerve (ProperPart α)).augmentedChainComplex R).homology n :=
  have := SSet.isIso_augmentedMayerVietorisδ R (isPushout_nerve_properInterval α) (n + 1) n rfl
    (exactAt_augmentedChainComplex_nerve_lowerPart α R _)
    (exactAt_augmentedChainComplex_nerve_lowerPart α R _)
    (exactAt_augmentedChainComplex_nerve_upperPart α R _)
    (exactAt_augmentedChainComplex_nerve_upperPart α R _)
  have := quasiIso_chainComplexMap_nerveMap_sndHom (ProperPart α) R
  have := SSet.quasiIso_augmentedChainComplexMap
    (nerveMap (NonemptyInterval.sndHom (ProperPart α)).monotone.functor) R
  asIso (SSet.augmentedMayerVietorisδ R (isPushout_nerve_properInterval α) (n + 1) n rfl) ≪≫
    asIso (HomologicalComplex.homologyMap (SSet.augmentedChainComplexMap
      (nerveMap (NonemptyInterval.sndHom (ProperPart α)).monotone.functor) R) n)

end Iso

variable {α β : Type u} [PartialOrder α] [BoundedOrder α] [Nontrivial α] [PartialOrder β]
  [BoundedOrder β] [Nontrivial β]

/-- The suspension isomorphism is natural for isomorphisms of bounded orders. -/
@[reassoc]
lemma homologyMap_augmentedHomologyIso_hom (e : α ≃o β) (R : A) (n : ℕ) :
    HomologicalComplex.homologyMap (SSet.augmentedChainComplexMap
        (nerveMap e.properInterval.monotone.functor) R) (n + 1) ≫ (augmentedHomologyIso β R n).hom =
      (augmentedHomologyIso α R n).hom ≫ HomologicalComplex.homologyMap
        (SSet.augmentedChainComplexMap (nerveMap e.properPart.monotone.functor) R) n := by
  let e₂ : lowerPart α ≃o lowerPart β :=
    e.properInterval.subtypeEquiv fun I ↦ (e.properInterval_mem_lowerPart_iff I).symm
  let e₃ : upperPart α ≃o upperPart β :=
    e.properInterval.subtypeEquiv fun I ↦ (e.properInterval_mem_upperPart_iff I).symm
  have hδ := SSet.augmentedMayerVietorisδ_naturality R (isPushout_nerve_properInterval α)
    (isPushout_nerve_properInterval β)
    (φ₁ := nerveMap e.properPart.nonemptyInterval.monotone.functor)
    (φ₂ := nerveMap e₂.monotone.functor) (φ₃ := nerveMap e₃.monotone.functor)
    (φ₄ := nerveMap e.properInterval.monotone.functor)
    (nerveMap_comp_eq_of_forall _ _ _ _ fun I ↦ Subtype.ext (Subtype.ext
      (NonemptyInterval.ext (Prod.ext (by simp [e₂, coe_toLowerPart])
        (by simp [e₂, coe_toLowerPart])))))
    (nerveMap_comp_eq_of_forall _ _ _ _ fun I ↦ Subtype.ext (Subtype.ext
      (NonemptyInterval.ext (Prod.ext (by simp [e₃, coe_toUpperPart])
        (by simp [e₃, coe_toUpperPart])))))
    (nerveMap_comp_eq_of_forall _ _ _ _ fun I ↦ by simp [e₂])
    (nerveMap_comp_eq_of_forall _ _ _ _ fun I ↦ by simp [e₃]) (n + 1) n rfl
  have hsnd : nerveMap e.properPart.nonemptyInterval.monotone.functor ≫
      nerveMap (NonemptyInterval.sndHom (ProperPart β)).monotone.functor =
        nerveMap (NonemptyInterval.sndHom (ProperPart α)).monotone.functor ≫
          nerveMap e.properPart.monotone.functor :=
    nerveMap_comp_eq_of_forall _ _ _ _ fun I ↦ by simp
  simp only [augmentedHomologyIso, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [← reassoc_of% hδ, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp, hsnd]

end ProperInterval

end TauCeti
