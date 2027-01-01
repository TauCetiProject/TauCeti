/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction
import TauCeti.CategoryTheory.Exact.QConstruction.Opposite

/-!
# Quillen's category of extensions over the Q-construction

Let `E` be an exact category. Quillen's category `ExtQ(E)` has the conflations of `E` as objects.
A morphism from `A ↣ B ↠ C` to `A' ↣ B' ↠ C'` is a diagram

```text
A  ↣ B  ↠ C
↑    ‖    ↑
A' ↣ B  ↠ M
‖    ↓    ↓
A' ↣ B' ↠ C'
```

whose rows are conflations, where `A' ⟶ A`, `B ⟶ B'` and `M ⟶ C'` are inflations and `M ⟶ C` is a
deflation. Two diagrams are identified when they differ by an isomorphism of `M`. The right column
is a Q-morphism `C ⟶ C'`, and this gives a functor `ExtQ(E) ⥤ Q(E)` sending a conflation to its
quotient term.

The middle row is a cokernel of `A' ⟶ A ⟶ B`, so up to a unique isomorphism it is determined by the
two inflations `A' ↣ A` and `B ↣ B'`, and every pair of inflations for which
`A' ⟶ A ⟶ B ⟶ B'` is the inflation of the target occurs. We therefore define a morphism of `ExtQ(E)`
to be such a pair. The diagrams are recovered as the intermediate rows of a morphism
(`ExtQ.Hom.IntermediateRow`), of which there is exactly one up to isomorphism.

This is not the category of conflations and maps of short complexes. A morphism of `ExtQ(E)` runs
against the direction of `E` on the kernels, and a nonzero conflation has no zero endomorphism.

## Main definitions

* `TauCeti.ExactStructure.ExtQ`: the category `ExtQ(E)`.
* `TauCeti.ExactStructure.ExtQ.isoMk` and `TauCeti.ExactStructure.ExtQ.isoOfMiddle`: the isomorphism
  given by isomorphisms of the middle terms and of the kernels, or of the quotients.
* `TauCeti.ExactStructure.ExtQ.middle`: the faithful functor to the middle term.
* `TauCeti.ExactStructure.ExtQ.Hom.IntermediateRow`: the diagrams above, for a given morphism.
* `TauCeti.ExactStructure.ExtQ.quotient`: the functor to `Q(E)` given by the quotient term.

## Main results

* `TauCeti.ExactStructure.ExtQ.Hom.nonempty_intermediateRow` and
  `TauCeti.ExactStructure.ExtQ.Hom.IntermediateRow.existsUnique_iso`: a morphism has an intermediate
  row, unique up to a unique isomorphism.
* `TauCeti.ExactStructure.ExtQ.quotient_map_eq_homMk`: the quotient functor sends a morphism to the
  right column of any of its diagrams.
* `TauCeti.ExactStructure.ExtQ.quotient_map_eq_iff`: the image of a morphism under the quotient
  functor is the only Q-morphism compatible with the deflations onto the quotients.

## References

* Daniel Grayson, *Higher algebraic K-theory: II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Mathematics **551** (1976), 217--240.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Definition 7.3 and diagram (7.3.1).
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The objects of Quillen's category of extensions `ExtQ(E)`: the conflations of `E`. -/
structure ExtQ (E : ExactStructure C) extends ShortComplex C where
  /-- The short complex is a conflation. -/
  conflation : E.Conflation toShortComplex

namespace ExtQ

variable {E : ExactStructure C} {S T U : E.ExtQ}

instance (S : E.ExtQ) : Mono S.f :=
  (E.isKernelCokernelPair _ S.conflation).mono_f

instance (S : E.ExtQ) : Epi S.g :=
  (E.isKernelCokernelPair _ S.conflation).epi_g

/-- The first map of an object of `ExtQ(E)` is an inflation. -/
theorem isInflation_f (S : E.ExtQ) : E.IsInflation S.f :=
  E.toConflationClass.isInflation_f S.conflation

/-- The second map of an object of `ExtQ(E)` is a deflation. -/
theorem isDeflation_g (S : E.ExtQ) : E.IsDeflation S.g :=
  E.toConflationClass.isDeflation_g S.conflation

/-! ### The category -/

/-- A morphism of `ExtQ(E)` from `A ↣ B ↠ C` to `A' ↣ B' ↠ C'`: inflations `A' ↣ A` and `B ↣ B'`
for which the composite `A' ⟶ A ⟶ B ⟶ B'` is the inflation of the target. -/
structure Hom (S T : E.ExtQ) where
  /-- The inflation between the kernels, which points backwards. -/
  kernelMap : T.X₁ ⟶ S.X₁
  /-- The inflation between the middle terms. -/
  middleMap : S.X₂ ⟶ T.X₂
  /-- The map between the kernels is an inflation. -/
  isInflation_kernelMap : E.IsInflation kernelMap
  /-- The map between the middle terms is an inflation. -/
  isInflation_middleMap : E.IsInflation middleMap
  /-- The two inflations are compatible with those of the conflations. -/
  w : kernelMap ≫ S.f ≫ middleMap = T.f

attribute [reassoc (attr := simp)] Hom.w

/-- Morphisms compose by composing both inflations. -/
@[simps id_kernelMap id_middleMap comp_kernelMap comp_middleMap]
instance instCategory : Category E.ExtQ where
  Hom := Hom
  id S := ⟨𝟙 _, 𝟙 _, E.isInflation_id _, E.isInflation_id _, by simp⟩
  comp h k := ⟨k.kernelMap ≫ h.kernelMap, h.middleMap ≫ k.middleMap,
    E.isInflation_comp _ _ k.isInflation_kernelMap h.isInflation_kernelMap,
    E.isInflation_comp _ _ h.isInflation_middleMap k.isInflation_middleMap, by simp⟩

/-- A morphism of `ExtQ(E)` is determined by its map of middle terms. -/
@[ext]
theorem hom_ext {h k : S ⟶ T} (w : h.middleMap = k.middleMap) : h = k := by
  have := h.isInflation_middleMap.mono
  have hk : h.kernelMap = k.kernelMap := by
    rw [← cancel_mono (S.f ≫ h.middleMap), h.w, w, k.w]
  cases h
  cases k
  congr

/-- The isomorphism given by isomorphisms of the kernels and of the middle terms which commute with
the inflations. -/
@[expose, simps]
def isoMk (e₁ : S.X₁ ≅ T.X₁) (e₂ : S.X₂ ≅ T.X₂) (w : e₁.hom ≫ T.f = S.f ≫ e₂.hom) : S ≅ T where
  hom := ⟨e₁.inv, e₂.hom, E.isInflation_of_isIso _, E.isInflation_of_isIso _, by
    rw [← w, e₁.inv_hom_id_assoc]⟩
  inv := ⟨e₁.hom, e₂.inv, E.isInflation_of_isIso _, E.isInflation_of_isIso _, by
    rw [reassoc_of% w, e₂.hom_inv_id, Category.comp_id]⟩
  hom_inv_id := hom_ext e₂.hom_inv_id
  inv_hom_id := hom_ext e₂.inv_hom_id

/-- The isomorphism given by isomorphisms of the middle and of the quotient terms which commute with
the deflations. The isomorphism of the kernels is the induced one. -/
noncomputable def isoOfMiddle (e₂ : S.X₂ ≅ T.X₂) (e₃ : S.X₃ ≅ T.X₃)
    (w : e₂.hom ≫ T.g = S.g ≫ e₃.hom) : S ≅ T :=
  isoMk (KernelFork.mapIsoOfIsLimit (E.isKernelCokernelPair _ S.conflation).fIsKernel
      (E.isKernelCokernelPair _ T.conflation).fIsKernel (Arrow.isoMk e₂ e₃ w)) e₂
    (KernelFork.mapOfIsLimit_ι _ (E.isKernelCokernelPair _ T.conflation).fIsKernel _)

@[simp]
theorem isoOfMiddle_hom_middleMap (e₂ : S.X₂ ≅ T.X₂) (e₃ : S.X₃ ≅ T.X₃)
    (w : e₂.hom ≫ T.g = S.g ≫ e₃.hom) : (isoOfMiddle e₂ e₃ w).hom.middleMap = e₂.hom :=
  (rfl)

@[simp]
theorem isoOfMiddle_inv_middleMap (e₂ : S.X₂ ≅ T.X₂) (e₃ : S.X₃ ≅ T.X₃)
    (w : e₂.hom ≫ T.g = S.g ≫ e₃.hom) : (isoOfMiddle e₂ e₃ w).inv.middleMap = e₂.inv :=
  (rfl)

/-- The map of kernels of `isoOfMiddle` is the one induced by the isomorphism of middle terms. -/
@[reassoc]
theorem isoOfMiddle_hom_kernelMap_comp_f (e₂ : S.X₂ ≅ T.X₂) (e₃ : S.X₃ ≅ T.X₃)
    (w : e₂.hom ≫ T.g = S.g ≫ e₃.hom) :
    (isoOfMiddle e₂ e₃ w).hom.kernelMap ≫ S.f = T.f ≫ e₂.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← isoOfMiddle_hom_middleMap e₂ e₃ w, Hom.w]

variable (E) in
/-- The functor from `ExtQ(E)` to `C` which sends a conflation to its middle term. Its body is
exposed because `middle_map` typechecks only by the values on objects. -/
@[expose, simps]
def middle : E.ExtQ ⥤ C where
  obj S := S.X₂
  map h := h.middleMap

instance : (middle E).Faithful where
  map_injective w := hom_ext w

variable (E) in
/-- The functor from `ExtQ(E)` to `Cᵒᵖ` which sends a conflation to its kernel term. Its body is
exposed because `kernel_map` typechecks only by the values on objects. -/
@[expose, simps]
def kernel : E.ExtQ ⥤ Cᵒᵖ where
  obj S := .op S.X₁
  map h := h.kernelMap.op

/-- A morphism of `ExtQ(E)` is invertible exactly when both of its inflations are. -/
theorem isIso_iff (h : S ⟶ T) : IsIso h ↔ IsIso h.kernelMap ∧ IsIso h.middleMap := by
  refine ⟨fun _ ↦ ⟨(isIso_op_iff _).1 (by rw [← kernel_map]; exact (kernel E).map_isIso h),
    by rw [← middle_map]; exact (middle E).map_isIso h⟩, fun ⟨_, _⟩ ↦ ?_⟩
  have : h = (isoMk (asIso h.kernelMap).symm (asIso h.middleMap)
      ((Iso.inv_comp_eq _).2 h.w.symm)).hom :=
    hom_ext rfl
  rw [this]
  infer_instance

/-! ### The intermediate row of a morphism -/

/-- An intermediate row of a morphism of `ExtQ(E)` from `A ↣ B ↠ C` to `A' ↣ B' ↠ C'`: a conflation
`A' ↣ B ↠ M` on the composite `A' ⟶ A ⟶ B`, with a deflation `M ↠ C` and an inflation `M ↣ C'` which
commute with the maps from the middle terms. -/
structure Hom.IntermediateRow (h : S ⟶ T) where
  /-- The quotient term of the row. -/
  obj : C
  /-- The deflation of the row. -/
  π : S.X₂ ⟶ obj
  /-- The deflation to the quotient term of the source. -/
  toSource : obj ⟶ S.X₃
  /-- The inflation to the quotient term of the target. -/
  toTarget : obj ⟶ T.X₃
  /-- The composite of the maps of the row vanishes. -/
  zero : (h.kernelMap ≫ S.f) ≫ π = 0
  /-- The row is a conflation. -/
  conflation : E.Conflation (ShortComplex.mk _ π zero)
  /-- The map to the quotient term of the source is a deflation. -/
  isDeflation_toSource : E.IsDeflation toSource
  /-- The map to the quotient term of the target is an inflation. -/
  isInflation_toTarget : E.IsInflation toTarget
  /-- The square of the source commutes. -/
  π_toSource : π ≫ toSource = S.g
  /-- The square of the target commutes. -/
  π_toTarget : π ≫ toTarget = h.middleMap ≫ T.g

attribute [reassoc (attr := simp)] Hom.IntermediateRow.π_toSource Hom.IntermediateRow.π_toTarget

namespace Hom

/-- Every morphism of `ExtQ(E)` has an intermediate row. -/
theorem nonempty_intermediateRow (h : S ⟶ T) : Nonempty (IntermediateRow h) := by
  obtain ⟨M, π, zero, hM⟩ := (E.isInflation_iff _).1
    (E.isInflation_comp _ _ h.isInflation_kernelMap S.isInflation_f)
  obtain ⟨Z, p, hp, hZ⟩ := (E.isInflation_iff _).1 h.isInflation_kernelMap
  obtain ⟨V, q, hq, hV⟩ := (E.isInflation_iff _).1 h.isInflation_middleMap
  -- Both vertical maps are given by Noether's isomorphism theorem for composites of inflations.
  obtain ⟨_, ρ, _, hρ, -, hπρ⟩ := E.exists_conflation_of_conflation_comp hZ S.conflation hM
  have hf : T.f = (h.kernelMap ≫ S.f) ≫ h.middleMap := by simp
  obtain ⟨ι, _, _, hι, hπι, -⟩ := E.exists_conflation_of_conflation_comp hM hV
    (E.conflation_mk_of_eq (w' := by simp) T.conflation hf rfl)
  exact ⟨⟨M, π, ρ, ι, zero, hM, E.toConflationClass.isDeflation_g hρ,
    E.toConflationClass.isInflation_f hι, hπρ, hπι.symm⟩⟩

namespace IntermediateRow

variable {h : S ⟶ T}

/-- Two intermediate rows of a morphism differ by a unique isomorphism of their quotient terms
compatible with the deflations from the middle term, and it is compatible with the maps to the
quotient terms of the source and of the target. -/
theorem existsUnique_iso (r r' : IntermediateRow h) :
    ∃! e : r.obj ≅ r'.obj, r.π ≫ e.hom = r'.π ∧ e.hom ≫ r'.toSource = r.toSource ∧
      e.hom ≫ r'.toTarget = r.toTarget := by
  have hr := E.isKernelCokernelPair _ r.conflation
  have hr' := E.isKernelCokernelPair _ r'.conflation
  have : Epi r.π := hr.epi_g
  let e : r.obj ≅ r'.obj := hr.gIsCokernel.coconePointUniqueUpToIso hr'.gIsCokernel
  have he : r.π ≫ e.hom = r'.π :=
    hr.gIsCokernel.comp_coconePointUniqueUpToIso_hom hr'.gIsCokernel .one
  refine ⟨e, ⟨he, ?_, ?_⟩, fun e' he' ↦ Iso.ext ?_⟩
  · rw [← cancel_epi r.π, reassoc_of% he, r.π_toSource, r'.π_toSource]
  · rw [← cancel_epi r.π, reassoc_of% he, r.π_toTarget, r'.π_toTarget]
  · rw [← cancel_epi r.π, he, he'.1]

/-- The square formed by the middle terms and the map from the intermediate row to the target is a
pullback. -/
theorem isPullback (r : IntermediateRow h) : IsPullback r.π h.middleMap r.toTarget T.g :=
  let φ : ShortComplex.mk _ r.π r.zero ⟶ T.toShortComplex :=
    ShortComplex.homMk (𝟙 _) h.middleMap r.toTarget (by simp) (by simp)
  have : IsIso φ.τ₁ := by rw [ShortComplex.homMk_τ₁]; infer_instance
  (E.isPullback_of_conflation_of_isIso₁ φ r.conflation T.conflation).flip

end IntermediateRow

end Hom

/-! ### The quotient functor -/

open QConstruction

/-- The right column of a diagram is compatible with the deflations onto the quotient terms. -/
theorem Hom.IntermediateRow.homMk_comp_ofDeflation {h : S ⟶ T} (r : Hom.IntermediateRow h) :
    homMk r.toSource r.isDeflation_toSource r.toTarget r.isInflation_toTarget ≫
        ofDeflation T.g T.isDeflation_g =
      homMk S.g S.isDeflation_g h.middleMap h.isInflation_middleMap := by
  simp only [QConstruction.homMk_comp_ofDeflation _ _ _ r.isPullback, r.π_toSource]

/-- The Q-morphism between the quotient terms given by a morphism of `ExtQ(E)`. This is the value of
the functor `ExtQ.quotient`, in terms of which the lemmas are stated. -/
noncomputable def Hom.quotientMap (h : S ⟶ T) :
    QConstruction.mk E S.X₃ ⟶ QConstruction.mk E T.X₃ :=
  let r := h.nonempty_intermediateRow.some
  homMk r.toSource r.isDeflation_toSource r.toTarget r.isInflation_toTarget

private theorem Hom.quotientMap_eq_iff (h : S ⟶ T)
    (f : QConstruction.mk E S.X₃ ⟶ QConstruction.mk E T.X₃) :
    h.quotientMap = f ↔ f ≫ ofDeflation T.g T.isDeflation_g =
      homMk S.g S.isDeflation_g h.middleMap h.isInflation_middleMap := by
  rw [← h.nonempty_intermediateRow.some.homMk_comp_ofDeflation, cancel_mono, eq_comm,
    Hom.quotientMap]

private theorem Hom.quotientMap_id (S : E.ExtQ) :
    Hom.quotientMap (𝟙 S) = 𝟙 (QConstruction.mk E S.X₃) :=
  (Hom.quotientMap_eq_iff _ _).2 (by simp)

private theorem Hom.quotientMap_comp (h : S ⟶ T) (k : T ⟶ U) :
    Hom.quotientMap (h ≫ k) = h.quotientMap ≫ k.quotientMap :=
  (Hom.quotientMap_eq_iff _ _).2 <| by
    rw [Category.assoc, (k.quotientMap_eq_iff _).1 rfl,
      ← ofDeflation_comp_ofInflation T.isDeflation_g, ← Category.assoc,
      (h.quotientMap_eq_iff _).1 rfl, homMk_comp_ofInflation]
    simp

variable (E) in
/-- The functor `ExtQ(E) ⥤ Q(E)` which sends a conflation to its quotient term, and a morphism to
the right column of its diagram. Its body is exposed because the statements on its values on
morphisms typecheck only by its values on objects. -/
@[expose]
noncomputable def quotient : E.ExtQ ⥤ E.QConstruction where
  obj S := QConstruction.mk E S.X₃
  map h := h.quotientMap
  map_id S := by exact Hom.quotientMap_id S
  map_comp h k := by exact Hom.quotientMap_comp h k

@[simp]
theorem quotient_obj (S : E.ExtQ) : (quotient E).obj S = QConstruction.mk E S.X₃ := rfl

@[simp]
theorem Hom.quotientMap_eq_quotient_map (h : S ⟶ T) : h.quotientMap = (quotient E).map h := rfl

/-- The image of a morphism under the quotient functor is the only Q-morphism which, followed by the
reversed deflation of the target, is the reversed deflation of the source followed by the inflation
of middle terms. -/
theorem quotient_map_eq_iff (h : S ⟶ T)
    (f : QConstruction.mk E S.X₃ ⟶ QConstruction.mk E T.X₃) :
    (quotient E).map h = f ↔ f ≫ ofDeflation T.g T.isDeflation_g =
      homMk S.g S.isDeflation_g h.middleMap h.isInflation_middleMap :=
  h.quotientMap_eq_iff f

/-- The quotient functor is compatible with the deflations onto the quotient terms. -/
theorem quotient_map_comp_ofDeflation (h : S ⟶ T) :
    (quotient E).map h ≫ ofDeflation T.g T.isDeflation_g =
      homMk S.g S.isDeflation_g h.middleMap h.isInflation_middleMap :=
  (quotient_map_eq_iff h _).1 rfl

/-- The quotient functor sends a morphism to the right column of any of its diagrams. -/
theorem quotient_map_eq_homMk {h : S ⟶ T} (r : Hom.IntermediateRow h) :
    (quotient E).map h =
      homMk r.toSource r.isDeflation_toSource r.toTarget r.isInflation_toTarget :=
  (quotient_map_eq_iff h _).2 r.homMk_comp_ofDeflation

end ExtQ

end TauCeti.ExactStructure
