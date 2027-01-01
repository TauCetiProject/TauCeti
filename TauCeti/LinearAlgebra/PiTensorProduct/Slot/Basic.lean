/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.Algebra.Group.Submonoid.Finite
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.PiTensorProduct.Map

/-!
# Operating on one slot of a tensor product

Let `V i` be modules over a commutative semiring `R`. An endomorphism `f` of `V j` acts on the
tensor product `⨂ i, V i` in the slot `j`, as
`PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) j f)`. This file collects facts about
this action. The stability result and the contractions need a finite index type.

* Every tensor lies in the tensor product of finitely generated submodules of the factors
  (`PiTensorProduct.exists_fg_mem_range_map_subtype`).
* The families of endomorphisms whose tensor map preserves a set of tensors form a submonoid
  (`TauCeti.PiTensorProduct.mapStabilizer`), and so do the endomorphisms of `V i` which preserve it
  when they act in the slot `i` (`TauCeti.PiTensorProduct.slotStabilizer`).
* A set of tensors which is stable under `f i` acting in the slot `i`, for every `i`, is stable
  under the tensor map of the family `f`
  (`TauCeti.PiTensorProduct.mapsTo_map_of_mapsTo_map_update`).
* The action of `f` in the slot `j` on a given tensor depends only on the values of `f` at finitely
  many vectors (`TauCeti.PiTensorProduct.exists_finset_map_update_eq`).
* Contracting every slot but `j` against linear forms `φ i` is a linear map `⨂ i, V i → V j`
  (`TauCeti.PiTensorProduct.contractExcept`). It intertwines the action of `f` in the slot `j` with
  `f` (`TauCeti.PiTensorProduct.contractExcept_map_update`), and for projective modules these
  contractions detect whether a tensor is zero
  (`TauCeti.PiTensorProduct.exists_contractExcept_ne_zero`). Over a field they also detect whether
  a tensor lies in the tensor product of given subspaces
  (`TauCeti.PiTensorProduct.mem_range_map_subtype_iff`).
* A linear map between tensor products induces linear maps between the factors, by contraction of
  its values on tensors which vary in one slot (`TauCeti.PiTensorProduct.factorMap`).
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

variable {ι R : Type*} [CommSemiring R] {V : ι → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- Every tensor lies in the image of `⨂ i, P i` for some finitely generated submodules `P i` of the
factors. -/
theorem exists_fg_mem_range_map_subtype (x : ⨂[R] i, V i) :
    ∃ P : ∀ i, Submodule R (V i), (∀ i, (P i).FG) ∧
      x ∈ LinearMap.range (map fun i ↦ (P i).subtype) := by
  have hle {P Q : ∀ i, Submodule R (V i)} (h : ∀ i, P i ≤ Q i) :
      LinearMap.range (map fun i ↦ (P i).subtype) ≤
        LinearMap.range (map fun i ↦ (Q i).subtype) := by
    simp_rw [← fun i ↦ Submodule.subtype_comp_inclusion _ _ (h i), map_comp]
    exact LinearMap.range_comp_le_range _ _
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    exact ⟨fun i ↦ R ∙ v i, fun i ↦ Submodule.fg_span_singleton _, r • tprod R fun i ↦
      ⟨v i, Submodule.mem_span_singleton_self _⟩, by simp⟩
  | add x y hx hy =>
    obtain ⟨P, hP, hx⟩ := hx
    obtain ⟨Q, hQ, hy⟩ := hy
    exact ⟨fun i ↦ P i ⊔ Q i, fun i ↦ (hP i).sup (hQ i),
      add_mem (hle (fun _ ↦ le_sup_left) hx) (hle (fun _ ↦ le_sup_right) hy)⟩

end PiTensorProduct

namespace TauCeti.PiTensorProduct

open Function Module _root_.PiTensorProduct

variable {ι R : Type*} [CommSemiring R] {V : ι → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- The families of endomorphisms of the `V i` whose tensor map preserves a set `P` of tensors. -/
def mapStabilizer (P : Set (⨂[R] i, V i)) : Submonoid (∀ i, Module.End R (V i)) where
  carrier := {f | Set.MapsTo (map f) P P}
  one_mem' x hx := by simpa [Pi.one_def, PiTensorProduct.map_one] using hx
  mul_mem' {f g} hf hg x hx := by simpa [Pi.mul_def, PiTensorProduct.map_mul] using hf (hg hx)

/-- A family of endomorphisms is in the stabilizer exactly when its tensor map preserves `P`. -/
@[simp]
theorem mem_mapStabilizer {P : Set (⨂[R] i, V i)} {f : ∀ i, Module.End R (V i)} :
    f ∈ mapStabilizer P ↔ Set.MapsTo (map f) P P :=
  Iff.rfl

variable [DecidableEq ι]

/-- The endomorphisms of `V i` which preserve a set `P` of tensors when they act in the slot `i`:
those for which the family with the identity in the other slots is in `mapStabilizer P`. -/
def slotStabilizer (P : Set (⨂[R] i, V i)) (i : ι) : Submonoid (Module.End R (V i)) :=
  (mapStabilizer P).comap (MonoidHom.mulSingle (fun i ↦ Module.End R (V i)) i)

/-- An endomorphism is in the stabilizer exactly when its action in the slot `i` preserves `P`. -/
@[simp]
theorem mem_slotStabilizer {P : Set (⨂[R] i, V i)} {i : ι} {f : Module.End R (V i)} :
    f ∈ slotStabilizer P i ↔ Set.MapsTo (map (update (fun _ ↦ LinearMap.id) i f)) P P := by
  simp [slotStabilizer, Pi.mulSingle, Pi.one_def, Module.End.one_eq_id]

/-- A set of tensors which is stable under `f i` acting in the slot `i`, for every `i`, is stable
under the tensor map of the family `f`. -/
theorem mapsTo_map_of_mapsTo_map_update [Finite ι] {f : ∀ i, V i →ₗ[R] V i} {P : Set (⨂[R] i, V i)}
    (h : ∀ i, Set.MapsTo (map (update (fun _ ↦ LinearMap.id) i (f i))) P P) :
    Set.MapsTo (map f) P P := by
  refine mem_mapStabilizer.1 (Submonoid.pi_mem_of_mulSingle_mem f fun i ↦ ?_)
  simpa [Pi.mulSingle, Pi.one_def, Module.End.one_eq_id] using h i

/-- The action of an endomorphism in the slot `j` on a given tensor depends only on its values at
finitely many vectors. -/
theorem exists_finset_map_update_eq (j : ι) (x : ⨂[R] i, V i) :
    ∃ s : Finset (V j), ∀ f g : V j →ₗ[R] V j, (∀ v ∈ s, f v = g v) →
      map (update (fun _ ↦ LinearMap.id) j f) x = map (update (fun _ ↦ LinearMap.id) j g) x := by
  classical
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    refine ⟨{v j}, fun f g h ↦ ?_⟩
    rw [map_smul, map_smul, map_update_tprod, map_update_tprod, h _ (Finset.mem_singleton_self _)]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun f g h ↦ ?_⟩
    rw [map_add, map_add, hs f g fun v hv ↦ h v (Finset.mem_union_left _ hv),
      ht f g fun v hv ↦ h v (Finset.mem_union_right _ hv)]

section Contract

variable [Fintype ι]

/-- **Contracting all slots but one**: the linear map `⨂ i, V i → V j` which evaluates linear forms
`φ i` in the slots `i ≠ j`, so `⨂ₜ i, v i ↦ (∏ i ≠ j, φ i (v i)) • v j`. The form `φ j` is not
used. -/
noncomputable def contractExcept (φ : ∀ i, Dual R (V i)) (j : ι) : (⨂[R] i, V i) →ₗ[R] V j :=
  TensorProduct.lid R (V j) ∘ₗ
    (dualDistrib (tprod R fun i : ({j}ᶜ : Set ι) ↦ φ i)).rTensor (V j) ∘ₗ
      (equivPiTensorComplSingletonTensor R V j).toLinearMap

/-- The contraction of a pure tensor. -/
@[simp]
theorem contractExcept_tprod (φ : ∀ i, Dual R (V i)) (j : ι) (v : ∀ i, V i) :
    contractExcept φ j (tprod R v) = (∏ i ∈ Finset.univ.erase j, φ i (v i)) • v j := by
  rw [Finset.prod_subtype (Finset.univ.erase j) (p := (· ∈ ({j}ᶜ : Set ι))) (by simp)
    fun i ↦ φ i (v i), ← dualDistrib_apply]
  -- Mathlib states this over `(Set.singleton j)ᶜ`, which is `{j}ᶜ` by definition of the singleton.
  have h : equivPiTensorComplSingletonTensor R V j (tprod R v) =
      tprod R (fun i : ({j}ᶜ : Set ι) ↦ v i) ⊗ₜ[R] v j :=
    equivPiTensorComplSingletonTensor_tprod R V j v
  rw [contractExcept, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, h, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

/-- The contraction of all slots but `j` of a pure tensor whose entry in the slot `j` is `w`. This
precedes `contractExcept_tprod` as a simp lemma, which leaves a product with an update. -/
@[simp high]
theorem contractExcept_tprod_update (φ : ∀ i, Dual R (V i)) (j : ι) (v : ∀ i, V i) (w : V j) :
    contractExcept φ j (tprod R (update v j w)) = (∏ i ∈ Finset.univ.erase j, φ i (v i)) • w := by
  rw [contractExcept_tprod, update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Contracting a tensor product of linear maps `f i` against forms `φ i` is contracting against the
pullbacks `φ i ∘ f i` and applying `f j` to the result. -/
theorem contractExcept_map {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    (φ : ∀ i, Dual R (W i)) (j : ι) (f : ∀ i, V i →ₗ[R] W i) (x : ⨂[R] i, V i) :
    contractExcept φ j (map f x) = f j (contractExcept (fun i ↦ φ i ∘ₗ f i) j x) := by
  refine LinearMap.congr_fun (f := contractExcept φ j ∘ₗ map f)
    (g := f j ∘ₗ contractExcept (fun i ↦ φ i ∘ₗ f i) j)
    (PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ ?_) x
  simp

/-- If `f j` maps `P` into `Q`, then the tensor map of the family `f` maps the tensors whose
contractions to the slot `j` all lie in `P` to tensors whose contractions all lie in `Q`. -/
theorem map_mem_iInf_comap_contractExcept {W : ι → Type*} [∀ i, AddCommMonoid (W i)]
    [∀ i, Module R (W i)] {j : ι} {P : Submodule R (V j)} {Q : Submodule R (W j)}
    {f : ∀ i, V i →ₗ[R] W i} (hf : P ≤ Q.comap (f j)) {x : ⨂[R] i, V i}
    (hx : x ∈ ⨅ φ, P.comap (contractExcept φ j)) :
    map f x ∈ ⨅ φ, Q.comap (contractExcept φ j) := by
  simp only [Submodule.mem_iInf, Submodule.mem_comap, contractExcept_map] at hx ⊢
  exact fun φ ↦ hf (hx _)

/-- The contraction of all slots but `j` does not depend on the form given in the slot `j`. -/
theorem contractExcept_congr {φ ψ : ∀ i, Dual R (V i)} {j : ι} (h : ∀ i ≠ j, φ i = ψ i) :
    contractExcept φ j = contractExcept ψ j :=
  PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ by
    simp only [LinearMap.compMultilinearMap_apply, contractExcept_tprod]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [h i (Finset.ne_of_mem_erase hi)]

/-- The contraction of all slots but `j` intertwines an endomorphism acting in the slot `j` with
the endomorphism itself. -/
theorem contractExcept_map_update (φ : ∀ i, Dual R (V i)) (j : ι) (f : V j →ₗ[R] V j)
    (x : ⨂[R] i, V i) :
    contractExcept φ j (map (update (fun _ ↦ LinearMap.id) j f) x) = f (contractExcept φ j x) := by
  rw [contractExcept_map, update_self, contractExcept_congr (ψ := φ) fun i hi ↦ by simp [hi]]

/-- A linear form applied to the contraction of all slots but `j` is a product form. -/
theorem apply_contractExcept (φ : ∀ i, Dual R (V i)) (j : ι) (ψ : Dual R (V j))
    (x : ⨂[R] i, V i) :
    ψ (contractExcept φ j x) = dualDistrib (tprod R (update φ j ψ)) x := by
  refine LinearMap.congr_fun (f := ψ ∘ₗ contractExcept φ j)
    (PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ ?_) x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, contractExcept_tprod,
    map_smul, dualDistrib_apply, smul_eq_mul]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]

/-- Replacing every slot but `j` by a multiple of a vector `v i`, the multiple being given by a
linear form `φ i`, produces the pure tensor with entries `v i` and, in the slot `j`, the
contraction. -/
theorem map_update_smulRight (φ : ∀ i, Dual R (V i)) (v : ∀ i, V i) (j : ι) (x : ⨂[R] i, V i) :
    map (update (fun i ↦ (φ i).smulRight (v i)) j LinearMap.id) x =
      tprod R (update v j (contractExcept φ j x)) := by
  refine LinearMap.congr_fun (f := map _) (g := (tprod R).toLinearMap v j ∘ₗ contractExcept φ j)
    (PiTensorProduct.ext <| MultilinearMap.ext fun u ↦ ?_) x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_tprod,
    contractExcept_tprod, map_smul, MultilinearMap.toLinearMap_apply]
  have h (i : ι) : update (fun i ↦ (φ i).smulRight (v i)) j LinearMap.id i (u i) =
      (if i = j then 1 else φ i (u i)) • update v j (u j) i := by
    obtain rfl | hi := eq_or_ne i j
    · simp
    · simp [hi]
  simp only [h, MultilinearMap.map_smul_univ]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl, map_one, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]

/-- A nonzero element of a tensor product of finitely many projective modules has a nonzero
contraction to any given slot. -/
theorem exists_contractExcept_ne_zero [∀ i, Projective R (V i)] {x : ⨂[R] i, V i} (hx : x ≠ 0)
    (j : ι) : ∃ φ : ∀ i, Dual R (V i), contractExcept φ j x ≠ 0 := by
  contrapose! hx
  refine eq_of_forall_dualDistrib_eq fun φ ↦ ?_
  rw [← update_eq_self j φ, ← apply_contractExcept, hx, map_zero, map_zero]

/-- **Membership in a tensor product of subspaces is tested by contractions.** Over a field, a
tensor lies in the image of `⨂ i, P i` exactly when each of its contractions to a slot `j` lies in
`P j`. -/
theorem mem_range_map_subtype_iff {k : Type*} [Field k] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {P : ∀ i, Submodule k (V i)}
    {x : ⨂[k] i, V i} :
    x ∈ LinearMap.range (map fun i ↦ (P i).subtype) ↔ ∀ j φ, contractExcept φ j x ∈ P j := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨y, rfl⟩ j φ
    rw [contractExcept_map]
    exact (contractExcept _ j y).property
  choose π hπ using fun i ↦ (P i).subtype.exists_leftInverse_of_injective (P i).ker_subtype
  -- The projection onto `P j`, acting in the slot `j`, fixes all contractions of `x`, hence `x`.
  have hslot (j : ι) :
      map (update (fun _ ↦ LinearMap.id) j ((P j).subtype ∘ₗ π j)) x = x := by
    by_contra hne
    obtain ⟨φ, hφ⟩ := exists_contractExcept_ne_zero (sub_ne_zero.2 hne) j
    refine hφ ?_
    have := LinearMap.congr_fun (hπ j) ⟨_, h j φ⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    rw [map_sub, contractExcept_map_update, LinearMap.comp_apply, this, Submodule.subtype_apply,
      sub_self]
  have hx : map (fun i ↦ (P i).subtype ∘ₗ π i) x = x :=
    mapsTo_map_of_mapsTo_map_update (P := {x}) (fun j y hy ↦ by rw [hy]; exact hslot j) rfl
  rw [← hx, map_comp]
  exact ⟨_, rfl⟩

section FactorMap

variable {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

/-- A linear map between tensor products induces linear maps between the factors: put `w` into the
slot `j` of a fixed pure tensor, apply the map, and contract the other slots against linear
forms. -/
noncomputable def factorMap (T : (⨂[R] i, V i) →ₗ[R] ⨂[R] i, W i) (v : ∀ i, V i)
    (φ : ∀ i, Dual R (W i)) (j : ι) : V j →ₗ[R] W j :=
  contractExcept φ j ∘ₗ T ∘ₗ (tprod R).toLinearMap v j

/-- The value of the induced map at `w` is the contraction of the image of a pure tensor with entry
`w` in the slot `j`. -/
@[simp]
theorem factorMap_apply (T : (⨂[R] i, V i) →ₗ[R] ⨂[R] i, W i) (v : ∀ i, V i)
    (φ : ∀ i, Dual R (W i)) (j : ι) (w : V j) :
    factorMap T v φ j w = contractExcept φ j (T (tprod R (update v j w))) :=
  (rfl)

/-- If `T` intertwines `f` and `g` acting in the slot `j`, then the induced map of the factors
intertwines `f` and `g`. -/
theorem factorMap_apply_comm {T : (⨂[R] i, V i) →ₗ[R] ⨂[R] i, W i} {j : ι}
    {f : V j →ₗ[R] V j} {g : W j →ₗ[R] W j}
    (h : ∀ x, T (map (update (fun _ ↦ LinearMap.id) j f) x) =
      map (update (fun _ ↦ LinearMap.id) j g) (T x))
    (v : ∀ i, V i) (φ : ∀ i, Dual R (W i)) (w : V j) :
    factorMap T v φ j (f w) = g (factorMap T v φ j w) := by
  have hw : tprod R (update v j (f w)) =
      map (update (fun _ ↦ LinearMap.id) j f) (tprod R (update v j w)) := by
    rw [map_update_tprod, update_self, update_idem]
  rw [factorMap_apply, factorMap_apply, hw, h, contractExcept_map_update]

end FactorMap

end Contract

end TauCeti.PiTensorProduct
