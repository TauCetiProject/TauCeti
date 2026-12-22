/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted

/-!
# Changing finitely many reference vectors of a restricted tensor product

The restricted tensor product `TauCeti.RestrictedTensor R W w` depends on the reference vectors
`w i` only through their values at almost all places. If `w'` agrees with `w` outside a finite set
then the two restricted tensor products are identified by `⨂ₜ f ↦ ⨂ₜ f`
(`TauCeti.RestrictedTensor.changeRef`): a family is almost everywhere equal to `w` exactly when it
is almost everywhere equal to `w'`.

Consequently a family of linear maps `f i : W i → W' i` induces a map of restricted tensor products
as soon as `f i (w i) = w' i` for almost all `i` (`TauCeti.RestrictedTensor.mapAlmost`), whereas
`TauCeti.RestrictedTensor.map` asks for this at every place. This is what is needed for the action
of a restricted product of groups, an element of which fixes the references at almost all places
only.

## Main definitions

* `TauCeti.RestrictedTensor.changeRef`: the change of finitely many references.
* `TauCeti.RestrictedTensor.mapAlmost`: the map induced by linear maps preserving almost all
  references.

## Main results

* `TauCeti.RestrictedTensor.changeRef_tprod`, `TauCeti.RestrictedTensor.changeRef_ofFinite`: the
  change of references on pure tensors and on finite stages.
* `TauCeti.RestrictedTensor.changeRef_symm`, `TauCeti.RestrictedTensor.changeRef_refl`,
  `TauCeti.RestrictedTensor.changeRef_trans`: inverses and composites of changes of references.
* `TauCeti.RestrictedTensor.mapAlmost_tprod`, `TauCeti.RestrictedTensor.mapAlmost_ofFinite`: the
  induced map on pure tensors and on finite stages.
* `TauCeti.RestrictedTensor.mapAlmost_comp`: functoriality.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.RestrictedTensor

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  {W' : ι → Type*} [∀ i, AddCommMonoid (W' i)] [∀ i, Module R (W' i)]
  {W'' : ι → Type*} [∀ i, AddCommMonoid (W'' i)] [∀ i, Module R (W'' i)]
  {w : ∀ i, W i} {w' : ∀ i, W' i} {w'' : ∀ i, W'' i}

omit [DecidableEq ι] [∀ i, AddCommMonoid (W i)] in
/-- Families which agree almost everywhere with a third one agree almost everywhere. -/
theorem finite_setOf_ne_trans {f u v : ∀ i, W i} (h : {i | f i ≠ u i}.Finite)
    (h' : {i | u i ≠ v i}.Finite) : {i | f i ≠ v i}.Finite :=
  (h.union h').subset fun i hi ↦ by
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hi (hn.1.trans hn.2)

omit [DecidableEq ι] in
/-- If `f i` sends `w i` to `w' i` for almost all `i`, then it sends a family which is almost
everywhere equal to `w` to a family which is almost everywhere equal to `w'`. -/
theorem finite_setOf_map_ne (f : ∀ i, W i →ₗ[R] W' i) (hf : {i | f i (w i) ≠ w' i}.Finite)
    {g : ∀ i, W i} (hg : {i | g i ≠ w i}.Finite) : {i | f i (g i) ≠ w' i}.Finite :=
  finite_setOf_ne_trans (hg.subset fun i hi h ↦ hi (congrArg (f i) h)) hf

variable (R) in
/-- The map underlying `changeRef`: an element of the stage `S` is moved to the stage `S ∪ E`, where
`E` is the set of places where the references differ. -/
private def changeRefHom (w v : ∀ i, W i) (h : {i | w i ≠ v i}.Finite) :
    RestrictedTensor R W w →ₗ[R] RestrictedTensor R W v :=
  lift (fun S ↦ ofFinite R W v (S ∪ h.toFinset) ∘ₗ stageMap R w Finset.subset_union_left)
    fun S T hST x ↦ by
      have hE : stageMap R w (Finset.union_subset_union_left (t := h.toFinset) hST) =
          stageMap R v (Finset.union_subset_union_left hST) :=
        stageMap_congr _ fun i _ hi ↦ by simpa using (Finset.notMem_union.1 hi).2
      simp only [LinearMap.comp_apply, stageMap_stageMap]
      rw [← ofFinite_stageMap (Finset.union_subset_union_left hST), ← hE, stageMap_stageMap]

private theorem changeRefHom_tprod {v : ∀ i, W i} (h : {i | w i ≠ v i}.Finite) (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) :
    changeRefHom R w v h (tprod R w f hf) = tprod R v f (finite_setOf_ne_trans hf h) := by
  have hfw (i : ι) (hi : i ∉ hf.toFinset) : f i = w i := by simpa using hi
  rw [tprod_eq_ofFinite (w := v) f _ (hf.toFinset ∪ h.toFinset) fun i hi ↦ ?_,
    tprod_eq_ofFinite f hf hf.toFinset hfw, changeRefHom, lift_ofFinite, LinearMap.comp_apply,
    stageMap_tprod]
  · congr 2
    funext i
    by_cases hi : (i : ι) ∈ hf.toFinset
    · simp [Finset.restrict, Function.updateFinset_apply_of_mem hi]
    · rw [Finset.restrict, Function.updateFinset_apply_of_notMem hi, hfw i hi]
  · rw [Finset.notMem_union] at hi
    exact (hfw i hi.1).trans (by simpa using hi.2)

variable (R) in
/-- **Changing finitely many references.** If `w` and `v` agree at almost all places, the restricted
tensor products with references `w` and `v` are identified by `⨂ₜ f ↦ ⨂ₜ f`. -/
def changeRef (w v : ∀ i, W i) (h : {i | w i ≠ v i}.Finite) :
    RestrictedTensor R W w ≃ₗ[R] RestrictedTensor R W v :=
  LinearEquiv.ofLinearMap (changeRefHom R w v h)
    (changeRefHom R v w (h.subset fun _ hi ↦ Ne.symm hi))
    (hom_ext_tprod fun f hf ↦ by simp [changeRefHom_tprod])
    (hom_ext_tprod fun f hf ↦ by simp [changeRefHom_tprod])

/-- The change of references fixes the pure tensors. -/
@[simp]
theorem changeRef_tprod {v : ∀ i, W i} (h : {i | w i ≠ v i}.Finite) (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) :
    changeRef R w v h (tprod R w f hf) = tprod R v f (finite_setOf_ne_trans hf h) :=
  changeRefHom_tprod h f hf

/-- The change of references is the identity on the stages containing the places where the
references differ. -/
theorem changeRef_ofFinite {v : ∀ i, W i} (h : {i | w i ≠ v i}.Finite) {S : Finset ι}
    (hS : ∀ i ∉ S, w i = v i) (x : ⨂[R] i : S, W i) :
    changeRef R w v h (ofFinite R W w S x) = ofFinite R W v S x := by
  refine LinearMap.congr_fun (f := (changeRef R w v h).toLinearMap ∘ₗ ofFinite R W w S)
    (PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ ?_) x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [ofFinite_tprod, changeRef_tprod, tprod_eq_ofFinite (w := v) _ _ S fun i hi ↦ ?_]
  · congr 2
    funext i
    exact Function.updateFinset_apply_of_mem i.property
  · rw [Function.updateFinset_apply_of_notMem hi, hS i hi]

/-- The inverse of a change of references is the change of references in the other direction. -/
@[simp]
theorem changeRef_symm {v : ∀ i, W i} (h : {i | w i ≠ v i}.Finite) :
    (changeRef R w v h).symm = changeRef R v w (h.subset fun _ hi ↦ Ne.symm hi) := by
  rw [changeRef, changeRef, LinearEquiv.symm_ofLinearMap]

/-- Changing the references to themselves is the identity. -/
@[simp]
theorem changeRef_refl (h : {i | w i ≠ w i}.Finite) :
    changeRef R w w h = LinearEquiv.refl R (RestrictedTensor R W w) :=
  LinearEquiv.toLinearMap_injective <| hom_ext_tprod fun f hf ↦ by simp

/-- Two successive changes of references are one change of references. -/
@[simp]
theorem changeRef_trans {u v : ∀ i, W i} (h : {i | w i ≠ v i}.Finite)
    (h' : {i | v i ≠ u i}.Finite) :
    (changeRef R w v h).trans (changeRef R v u h') =
      changeRef R w u (finite_setOf_ne_trans h h') :=
  LinearEquiv.toLinearMap_injective <| hom_ext_tprod fun f hf ↦ by simp

/-! ### Maps preserving almost all references -/

/-- **The map induced by linear maps that preserve almost all references**: if `f i (w i) = w' i`
for all but finitely many `i`, then `⨂ₜ g ↦ ⨂ₜ (f i (g i))` defines a linear map of restricted
tensor products. -/
def mapAlmost (f : ∀ i, W i →ₗ[R] W' i) (hf : {i | f i (w i) ≠ w' i}.Finite) :
    RestrictedTensor R W w →ₗ[R] RestrictedTensor R W' w' :=
  (changeRef R (fun i ↦ f i (w i)) w' hf).toLinearMap ∘ₗ map f fun _ ↦ rfl

/-- The induced map is computed factorwise on pure tensors. -/
@[simp]
theorem mapAlmost_tprod (f : ∀ i, W i →ₗ[R] W' i) (hf : {i | f i (w i) ≠ w' i}.Finite)
    (g : ∀ i, W i) (hg : {i | g i ≠ w i}.Finite) :
    mapAlmost f hf (tprod R w g hg) =
      tprod R w' (fun i ↦ f i (g i)) (finite_setOf_map_ne f hf hg) := by
  rw [mapAlmost, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_tprod, changeRef_tprod]

/-- On a stage containing the places where a reference is not preserved, the induced map is the
tensor map of the factors. -/
theorem mapAlmost_ofFinite (f : ∀ i, W i →ₗ[R] W' i) (hf : {i | f i (w i) ≠ w' i}.Finite)
    {S : Finset ι} (hS : ∀ i ∉ S, f i (w i) = w' i) (x : ⨂[R] i : S, W i) :
    mapAlmost f hf (ofFinite R W w S x) =
      ofFinite R W' w' S (PiTensorProduct.map (fun i : S ↦ f i) x) := by
  rw [mapAlmost, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_ofFinite,
    changeRef_ofFinite hf hS]

/-- When every reference is preserved, `mapAlmost` is `map`. -/
theorem mapAlmost_eq_map (f : ∀ i, W i →ₗ[R] W' i) (hf : ∀ i, f i (w i) = w' i) :
    mapAlmost f (Set.Finite.subset Set.finite_empty fun i hi ↦ hi (hf i)) = map f hf :=
  hom_ext_tprod fun g hg ↦ by rw [mapAlmost_tprod, map_tprod]

/-- The map induced by the identities is the identity. -/
@[simp]
theorem mapAlmost_id (h : {i | (LinearMap.id : W i →ₗ[R] W i) (w i) ≠ w i}.Finite) :
    mapAlmost (w := w) (w' := w) (fun i ↦ (LinearMap.id : W i →ₗ[R] W i)) h = LinearMap.id :=
  hom_ext_tprod fun g hg ↦ by simp

/-- The map induced by composites is the composite of the induced maps. -/
theorem mapAlmost_comp (g : ∀ i, W' i →ₗ[R] W'' i) (hg : {i | g i (w' i) ≠ w'' i}.Finite)
    (f : ∀ i, W i →ₗ[R] W' i) (hf : {i | f i (w i) ≠ w' i}.Finite)
    (hgf : {i | (g i ∘ₗ f i) (w i) ≠ w'' i}.Finite) :
    mapAlmost (fun i ↦ g i ∘ₗ f i) hgf = mapAlmost g hg ∘ₗ mapAlmost f hf :=
  hom_ext_tprod fun u hu ↦ by simp

end TauCeti.RestrictedTensor
