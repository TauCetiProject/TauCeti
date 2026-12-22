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

* `TauCeti.RestrictedTensor.hom_ext_tprod`: linear maps out of a restricted tensor product agree if
  they agree on pure tensors.
* `TauCeti.RestrictedTensor.subsingleton_of_infinite_setOf_ref_eq_zero`: a restricted tensor product
  with infinitely many zero references is zero.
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

/-- A pure tensor of a finite stage is the pure tensor of the family completed by the
references. -/
theorem ofFinite_tprod (S : Finset ι) (f : ∀ i : S, W i) :
    ofFinite R W w S (PiTensorProduct.tprod R f) =
      tprod R w (Function.updateFinset w S f) (S.finite_toSet.subset fun i hi ↦ by
        by_contra h
        exact hi (Function.updateFinset_apply_of_notMem h)) := by
  rw [tprod_eq_ofFinite _ _ S fun i hi ↦ Function.updateFinset_apply_of_notMem hi]
  congr 2
  funext i
  exact (Function.updateFinset_apply_of_mem i.property).symm

/-- Linear maps out of a restricted tensor product agree if they agree on pure tensors. -/
theorem hom_ext_tprod {P : Type*} [AddCommMonoid P] [Module R P]
    {g₁ g₂ : RestrictedTensor R W w →ₗ[R] P}
    (h : ∀ f hf, g₁ (tprod R w f hf) = g₂ (tprod R w f hf)) : g₁ = g₂ :=
  hom_ext fun S ↦ PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, ofFinite_tprod, h]

/-- If infinitely many references vanish, then the restricted tensor product is zero. -/
theorem subsingleton_of_infinite_setOf_ref_eq_zero (h : {i | w i = 0}.Infinite) :
    Subsingleton (RestrictedTensor R W w) := by
  suffices h0 : (LinearMap.id : RestrictedTensor R W w →ₗ[R] _) = 0 from
    ⟨fun x y ↦ (LinearMap.congr_fun h0 x).trans (LinearMap.congr_fun h0 y).symm⟩
  refine hom_ext_tprod fun f hf ↦ ?_
  obtain ⟨i, hi, hif⟩ := h.exists_notMem_finite hf
  exact tprod_coord_zero f hf i ((not_not.1 hif).trans hi)

/-- The transition map between two stages depends only on the references at the added places. -/
theorem stageMap_congr {v : ∀ i, W i} {S T : Finset ι} (h : S ⊆ T)
    (hv : ∀ i ∈ T, i ∉ S → w i = v i) : stageMap R w h = stageMap R v h :=
  PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ by
    simp only [LinearMap.compMultilinearMap_apply, stageMap_tprod]
    congr 1
    funext i
    by_cases hi : (i : ι) ∈ S
    · simp [Finset.restrict, Function.updateFinset_apply_of_mem hi]
    · simp [Finset.restrict, Function.updateFinset_apply_of_notMem hi, hv i i.property hi]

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
    changeRefHom R w v h (tprod R w f hf) = tprod R v f ((hf.union h).subset fun i hi ↦ by
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      exact hi (hn.1.trans hn.2)) := by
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
    changeRef R w v h (tprod R w f hf) = tprod R v f ((hf.union h).subset fun i hi ↦ by
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      exact hi (hn.1.trans hn.2)) :=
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
      tprod R w' (fun i ↦ f i (g i)) ((hg.union hf).subset fun i hi ↦ by
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
        exact hi (hn.1 ▸ hn.2)) := by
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
