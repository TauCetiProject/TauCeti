/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Projections of a regraded graded object

For a graded object `X` indexed by `I` and a map `p : I → J`, Mathlib's `GradedObject.mapObj X p` is
the graded object with the coproduct of the `X i` over `p i = j` in degree `j`. In a category with
zero morphisms, `GradedObject.πMapObj` is the projection of this coproduct to a summand. So the
components of a map between such coproducts are obtained from `GradedObject.ιMapObj` and
`GradedObject.πMapObj`. The inclusion of a summand is a split monomorphism
(`GradedObject.isSplitMono_ιMapObj`), and the projection to it is a split epimorphism
(`GradedObject.isSplitEpi_πMapObj`).

Let `s : K → I` be an injective map with values in the fiber of `p` over `j`. If the `X i` with
`p i = j` outside the range of `s` are initial, `GradedObject.mapObjIsoCoproduct`
identifies the degree `j` part of `mapObj X p` with the coproduct of the `X (s k)`. If they are
zero and the `X (s k)` have a biproduct, `GradedObject.mapObjIsoBiproduct` identifies it with this
biproduct.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.GradedObject

variable {I J C : Type*} [Category* C] [HasZeroMorphisms C]

/-- The inclusion of a summand into `X.mapObj p j` is a split monomorphism. -/
instance isSplitMono_ιMapObj (X : GradedObject I C) (p : I → J) [X.HasMap p] (i : I) (j : J)
    (hij : p i = j) : IsSplitMono (X.ιMapObj p i j hij) :=
  -- `ιMapObj` is the inclusion into the underlying coproduct by definition.
  isSplitMono_sigma_ι (X.mapObjFun p j) ⟨i, hij⟩

variable [DecidableEq I] (X Y : GradedObject I C) (p : I → J) [X.HasMap p] [Y.HasMap p]

/-- The projection of `X.mapObj p j` to the summand `X i`, for `p i = j`. -/
noncomputable def πMapObj (i : I) (j : J) (hij : p i = j) : X.mapObj p j ⟶ X i :=
  Sigma.π (X.mapObjFun p j) ⟨i, hij⟩

/-- The projection `πMapObj` is the projection of the underlying coproduct. -/
lemma πMapObj_def (i : I) (j : J) (hij : p i = j) :
    X.πMapObj p i j hij = Sigma.π (X.mapObjFun p j) ⟨i, hij⟩ := by
  rfl

/-- Including a summand of `X.mapObj p j` and projecting back to it is the identity. -/
@[reassoc (attr := simp), grind =]
lemma ι_πMapObj_self (i : I) (j : J) (hij : p i = j) :
    X.ιMapObj p i j hij ≫ X.πMapObj p i j hij = 𝟙 _ := by
  rw [πMapObj_def]
  -- `ιMapObj` is the inclusion into the underlying coproduct by definition.
  exact Sigma.ι_π_eq_id (X.mapObjFun p j) ⟨i, hij⟩

/-- Including a summand of `X.mapObj p j` and projecting to a different one is zero. -/
@[reassoc, grind =]
lemma ι_πMapObj_of_ne {i i' : I} (h : i ≠ i') (j : J) (hi : p i = j) (hi' : p i' = j) :
    X.ιMapObj p i j hi ≫ X.πMapObj p i' j hi' = 0 := by
  rw [πMapObj_def]
  -- `ιMapObj` is the inclusion into the underlying coproduct by definition.
  exact Sigma.ι_π_of_ne (X.mapObjFun p j) fun e ↦ h (congrArg Subtype.val e)

/-- The projection of `X.mapObj p j` to a summand is a split epimorphism. -/
instance isSplitEpi_πMapObj (i : I) (j : J) (hij : p i = j) :
    IsSplitEpi (X.πMapObj p i j hij) :=
  .mk' { section_ := X.ιMapObj p i j hij, id := X.ι_πMapObj_self p i j hij }

variable {X Y}

/-- The projections to the summands are natural in the graded object. -/
@[reassoc (attr := simp)]
lemma mapMap_πMapObj (φ : X ⟶ Y) (i : I) (j : J) (hij : p i = j) :
    mapMap φ p j ≫ Y.πMapObj p i j hij = X.πMapObj p i j hij ≫ φ i := by
  ext i' hi'
  by_cases h : i' = i
  · subst h
    simp
  · simp [ι_πMapObj_of_ne _ _ h, ι_πMapObj_of_ne_assoc _ _ h]

section Coproduct

omit [HasZeroMorphisms C] [DecidableEq I]

variable (X) {p} {j : J} {K : Type*} {s : K → I} [HasCoproduct fun k ↦ X (s k)]
  (hs : Function.Injective s) (hp : ∀ k, p (s k) = j)
  (h : ∀ i, p i = j → i ∉ Set.range s → IsInitial (X i))

/-- If the summands of `X.mapObj p j` other than the `X (s k)` are initial, with `s` injective, then
`X.mapObj p j` is the coproduct of the `X (s k)`. -/
noncomputable def mapObjIsoCoproduct : X.mapObj p j ≅ ∐ fun k ↦ X (s k) :=
  -- By definition, `X.mapObj p j` is the coproduct of `X.mapObjFun p j`, and the composite of this
  -- family with `k ↦ ⟨s k, hp k⟩` is `k ↦ X (s k)`.
  haveI : HasCoproduct (X.mapObjFun p j ∘ fun k ↦ ⟨s k, hp k⟩) :=
    inferInstanceAs (HasCoproduct fun k ↦ X (s k))
  (Sigma.compIsoOfInjectiveOfIsInitial (X.mapObjFun p j) (f := fun k ↦ ⟨s k, hp k⟩)
    (fun _ _ e ↦ hs (congrArg Subtype.val e)) fun i hi ↦
      h i i.property fun ⟨k, hk⟩ ↦ hi ⟨k, Subtype.ext hk⟩).symm

/-- The comparison with the coproduct carries the inclusion of a summand to the inclusion. -/
@[reassoc (attr := simp)]
lemma ιMapObj_mapObjIsoCoproduct_hom (k : K) :
    X.ιMapObj p (s k) j (hp k) ≫ (X.mapObjIsoCoproduct hs hp h).hom =
      Sigma.ι (fun k ↦ X (s k)) k :=
  haveI : HasCoproduct (X.mapObjFun p j ∘ fun k ↦ ⟨s k, hp k⟩) :=
    inferInstanceAs (HasCoproduct fun k ↦ X (s k))
  -- As in `mapObjIsoCoproduct`, and `ιMapObj` is the inclusion into the coproduct of
  -- `X.mapObjFun p j` by definition.
  Sigma.ι_compIsoOfInjectiveOfIsInitial_inv (X.mapObjFun p j) (f := fun k ↦ ⟨s k, hp k⟩) _ _ k

/-- The inverse of the comparison with the coproduct carries the inclusions to those of the
summands. -/
@[reassoc (attr := simp)]
lemma ι_mapObjIsoCoproduct_inv (k : K) :
    Sigma.ι (fun k ↦ X (s k)) k ≫ (X.mapObjIsoCoproduct hs hp h).inv =
      X.ιMapObj p (s k) j (hp k) := by
  rw [Iso.comp_inv_eq, ιMapObj_mapObjIsoCoproduct_hom]

end Coproduct

section Biproduct

omit [DecidableEq I]

variable (X) {p} {j : J} {K : Type*} {s : K → I} (hs : Function.Injective s)
  (hp : ∀ k, p (s k) = j) (h : ∀ i, p i = j → i ∉ Set.range s → IsZero (X i))
  [HasBiproduct fun k ↦ X (s k)]

/-- If the nonzero summands of `X.mapObj p j` are among the `X (s k)`, with `s` injective, and the
`X (s k)` have a biproduct, then `X.mapObj p j` is this biproduct. -/
noncomputable def mapObjIsoBiproduct : X.mapObj p j ≅ ⨁ fun k ↦ X (s k) :=
  X.mapObjIsoCoproduct hs hp (fun i hi hi' ↦ (h i hi hi').isInitial) ≪≫
    (biproduct.isoCoproduct _).symm

/-- The comparison carries the inclusion of a summand to the biproduct inclusion. -/
@[reassoc (attr := simp)]
lemma ιMapObj_mapObjIsoBiproduct_hom (k : K) :
    X.ιMapObj p (s k) j (hp k) ≫ (X.mapObjIsoBiproduct hs hp h).hom =
      biproduct.ι (fun k ↦ X (s k)) k := by
  rw [mapObjIsoBiproduct, Iso.trans_hom, Iso.symm_hom, biproduct.isoCoproduct_inv,
    reassoc_of% ιMapObj_mapObjIsoCoproduct_hom, Sigma.ι_comp_desc]

/-- The biproduct inclusions correspond to the inclusions of the summands. -/
@[reassoc (attr := simp)]
lemma ι_mapObjIsoBiproduct_inv (k : K) :
    biproduct.ι (fun k ↦ X (s k)) k ≫ (X.mapObjIsoBiproduct hs hp h).inv =
      X.ιMapObj p (s k) j (hp k) := by
  rw [Iso.comp_inv_eq, ιMapObj_mapObjIsoBiproduct_hom]

/-- The inverse of the comparison with the biproduct is given by the inclusions of the summands. -/
lemma mapObjIsoBiproduct_inv :
    (X.mapObjIsoBiproduct hs hp h).inv = biproduct.desc fun k ↦ X.ιMapObj p (s k) j (hp k) :=
  biproduct.hom_ext' _ _ fun k ↦ by rw [ι_mapObjIsoBiproduct_inv, biproduct.ι_desc]

variable [DecidableEq I]

/-- The inverse comparison carries the projection to a summand to the biproduct projection. -/
@[reassoc (attr := simp)]
lemma mapObjIsoBiproduct_inv_πMapObj (k : K) :
    (X.mapObjIsoBiproduct hs hp h).inv ≫ X.πMapObj p (s k) j (hp k) =
      biproduct.π (fun k ↦ X (s k)) k := by
  refine biproduct.hom_ext' _ _ fun l ↦ ?_
  rw [ι_mapObjIsoBiproduct_inv_assoc]
  by_cases hlk : l = k
  · subst hlk
    rw [ι_πMapObj_self, biproduct.ι_π_self]
  · rw [X.ι_πMapObj_of_ne p (hs.ne hlk), biproduct.ι_π_ne _ hlk]

/-- The biproduct projections correspond to the projections to the summands. -/
@[reassoc (attr := simp)]
lemma mapObjIsoBiproduct_hom_π (k : K) :
    (X.mapObjIsoBiproduct hs hp h).hom ≫ biproduct.π (fun k ↦ X (s k)) k =
      X.πMapObj p (s k) j (hp k) := by
  rw [← Iso.eq_inv_comp, mapObjIsoBiproduct_inv_πMapObj]

/-- The comparison with the biproduct is given by the projections to the summands. -/
lemma mapObjIsoBiproduct_hom :
    (X.mapObjIsoBiproduct hs hp h).hom = biproduct.lift fun k ↦ X.πMapObj p (s k) j (hp k) :=
  biproduct.hom_ext _ _ fun k ↦ by rw [mapObjIsoBiproduct_hom_π, biproduct.lift_π]

end Biproduct

end CategoryTheory.GradedObject
