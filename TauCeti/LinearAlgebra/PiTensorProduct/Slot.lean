/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.PiTensorProduct.Dual

/-!
# Operating on one slot of a tensor product

Let `V i` be modules over a commutative semiring `R`. An endomorphism `f` of `V j` acts on the
tensor product `⨂ i, V i` in the slot `j`, as
`PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) j f)`. This file collects facts about
this action when the index type is finite.

* A set of tensors which is stable under `f i` acting in the slot `i`, for every `i`, is stable
  under the tensor map of the family `f` (`PiTensorProduct.mapsTo_map_of_mapsTo_map_update`).
* The action of `f` in the slot `j` on a given tensor depends only on the values of `f` at finitely
  many vectors (`PiTensorProduct.exists_finset_map_update_eq`).
* Contracting every slot but `j` against linear forms `φ i` is a linear map
  `⨂ i, V i → V j` (`PiTensorProduct.contractExcept`). It intertwines the action of `f` in the
  slot `j` with `f` (`PiTensorProduct.contractExcept_map_update`), and for projective modules these
  contractions detect whether a tensor is zero
  (`PiTensorProduct.exists_contractExcept_ne_zero`).
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

open Function Module

variable {ι R : Type*} [DecidableEq ι] [CommSemiring R] {V : ι → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- A set of tensors which is stable under `f i` acting in the slot `i`, for every `i`, is stable
under the tensor map of the family `f`. -/
theorem mapsTo_map_of_mapsTo_map_update [Finite ι] {f : ∀ i, V i →ₗ[R] V i} {P : Set (⨂[R] i, V i)}
    (h : ∀ i, Set.MapsTo (map (update (fun _ ↦ LinearMap.id) i (f i))) P P) :
    Set.MapsTo (map f) P P := by
  have := Fintype.ofFinite ι
  -- Apply the maps `f i` one slot at a time.
  have key (s : Finset ι) :
      Set.MapsTo (map fun i ↦ if i ∈ s then f i else LinearMap.id) P P := by
    induction s using Finset.induction_on with
    | empty => simpa using Set.mapsTo_id P
    | insert i s hi ih =>
      have : (map fun j ↦ if j ∈ insert i s then f j else LinearMap.id) =
          map (update (fun _ ↦ LinearMap.id) i (f i)) ∘ₗ
            map fun j ↦ if j ∈ s then f j else LinearMap.id := by
        rw [← map_comp]
        congr 1
        funext j
        obtain rfl | hj := eq_or_ne j i
        · simp [hi]
        · simp [hj]
      rw [this, LinearMap.coe_comp]
      exact (h i).comp ih
  simpa using key Finset.univ

/-- The action of an endomorphism in the slot `j` on a given tensor depends only on its values at
finitely many vectors. -/
theorem exists_finset_map_update_eq (j : ι) (x : ⨂[R] i, V i) :
    ∃ s : Finset (V j), ∀ f g : V j →ₗ[R] V j, (∀ v ∈ s, f v = g v) →
      map (update (fun _ ↦ LinearMap.id) j f) x = map (update (fun _ ↦ LinearMap.id) j g) x := by
  classical
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    refine ⟨{v j}, fun f g h ↦ ?_⟩
    rw [map_smul, map_smul, map_tprod, map_tprod]
    congr 2
    funext i
    obtain rfl | hi := eq_or_ne i j
    · simpa using h
    · simp [hi]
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
  lift <| MultilinearMap.mk' (fun v ↦ (∏ i ∈ Finset.univ.erase j, φ i (v i)) • v j)
    (fun v i x y ↦ by
      obtain rfl | hij := eq_or_ne i j
      · simp +contextual [Finset.prod_congr, smul_add]
      · have hi : i ∈ Finset.univ.erase j := by simp [hij]
        simp only [← Finset.mul_prod_erase _ _ hi, update_self, update_of_ne hij.symm, map_add,
          add_mul, add_smul]
        simp +contextual [Finset.prod_congr])
    fun v i c x ↦ by
      obtain rfl | hij := eq_or_ne i j
      · simp +contextual [Finset.prod_congr, smul_comm c]
      · have hi : i ∈ Finset.univ.erase j := by simp [hij]
        simp only [← Finset.mul_prod_erase _ _ hi, update_self, update_of_ne hij.symm, map_smul,
          smul_eq_mul, mul_assoc, mul_smul]
        simp +contextual [Finset.prod_congr]

/-- The contraction of a pure tensor. -/
@[simp]
theorem contractExcept_tprod (φ : ∀ i, Dual R (V i)) (j : ι) (v : ∀ i, V i) :
    contractExcept φ j (tprod R v) = (∏ i ∈ Finset.univ.erase j, φ i (v i)) • v j := by
  simp [contractExcept]

/-- The contraction of all slots but `j` intertwines an endomorphism acting in the slot `j` with
the endomorphism itself. -/
theorem contractExcept_map_update (φ : ∀ i, Dual R (V i)) (j : ι) (f : V j →ₗ[R] V j)
    (x : ⨂[R] i, V i) :
    contractExcept φ j (map (update (fun _ ↦ LinearMap.id) j f) x) = f (contractExcept φ j x) := by
  refine LinearMap.congr_fun (f := contractExcept φ j ∘ₗ map _) (g := f ∘ₗ contractExcept φ j)
    (PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ ?_) x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_tprod,
    contractExcept_tprod, map_smul, update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]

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

end Contract

end PiTensorProduct
