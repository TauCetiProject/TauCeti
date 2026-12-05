/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Polytabloid
public import Mathlib.RingTheory.Flat.Basic

/-!
# Coefficient extension of integral Young polytabloid submodules

Coefficient change carries the Young permutation basis and its column-reading polytabloid
to the same vectors at the new parameter. It therefore induces a surjective comparison from
the tensor extension of the cyclic polytabloid submodule to its construction over the new
ring. For a flat coefficient extension this comparison is an isomorphism: flatness preserves
the inclusion into the ambient Hecke algebra. The maps intertwine the Hecke actions.

No quantum integer is inverted. The comparison map exists for arbitrary coefficient changes,
including reduction to positive characteristic and specialization at roots of unity; only
injectivity requires flatness. These are the cyclic polytabloid submodules, without an
identification with cell modules.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {q : Rˣ} {q' : Sˣ} (h : algebraMap R S q = q') (μ : YoungDiagram)

/-- Coefficient change on the Young permutation module, induced by the coefficient map
on its ambient Hecke algebra. -/
noncomputable def youngPermutationModuleMap :
    youngPermutationModule (R := R) q (shapePartition μ) →ₗ[R]
      youngPermutationModule (R := S) q' (shapePartition μ) :=
  ((map μ.card h).toLinearMap.domRestrict
    ((youngPermutationModule q (shapePartition μ)).restrictScalars R)).codRestrict
    ((youngPermutationModule q' (shapePartition μ)).restrictScalars R) fun x => by
    obtain ⟨a, ha⟩ := (mem_youngPermutationModule_iff q _ _).1 x.property
    refine (mem_youngPermutationModule_iff q' _ _).2 ⟨map μ.card h a, ?_⟩
    simpa only [map_mul, map_youngRowSymmetrizer, LinearMap.domRestrict_apply,
      AlgHom.toLinearMap_apply] using congrArg (map μ.card h) ha

/-- The permutation-module coefficient map is the ambient algebra coefficient map. -/
@[simp]
theorem coe_youngPermutationModuleMap
    (x : youngPermutationModule (R := R) q (shapePartition μ)) :
    (youngPermutationModuleMap h μ x : TypeAHeckeAlgebra S q' μ.card) =
      map μ.card h x := (rfl)

/-- Coefficient change preserves each Dipper–James basis vector. -/
@[simp↓]
theorem youngPermutationModuleMap_basis (t : RowStandardTableau μ) :
    youngPermutationModuleMap h μ (youngPermutationModuleBasis q μ t) =
      youngPermutationModuleBasis q' μ t := by
  apply Subtype.ext
  simp only [coe_youngPermutationModuleMap, coe_youngPermutationModuleBasis,
    map_mul, map_Tw, map_youngRowSymmetrizer]

/-- The permutation-module coefficient map intertwines the Hecke actions. -/
theorem youngPermutationModuleMap_smul (a : TypeAHeckeAlgebra R q μ.card)
    (x : youngPermutationModule q (shapePartition μ)) :
    youngPermutationModuleMap h μ (a • x) =
      map μ.card h a • youngPermutationModuleMap h μ x := by
  apply Subtype.ext
  simp only [coe_youngPermutationModuleMap, Submodule.coe_smul, smul_eq_mul, map_mul]

/-- The integral column-reading polytabloid specializes to the column-reading polytabloid. -/
@[simp↓]
theorem youngPermutationModuleMap_youngPolytabloid :
    youngPermutationModuleMap h μ (youngPolytabloid q μ) = youngPolytabloid q' μ := by
  rw [youngPolytabloid_def, youngPolytabloid_def, youngPermutationModuleMap_smul,
    youngPermutationModuleMap_basis, map_parabolicEigenSum]
  have hq : Units.map (algebraMap R S : R →* S) q = q' := Units.ext h
  have hi : algebraMap R S (↑q⁻¹ : R) = (↑q'⁻¹ : S) := by
    simpa only [Units.coe_map_inv, MonoidHom.coe_ofClass] using
      congrArg (fun u : Sˣ => (↑u⁻¹ : S)) hq
  rw [map_neg, hi]

/-- Coefficient change takes the cyclic polytabloid submodule into its specialization. -/
theorem youngPermutationModuleMap_mem_youngPolytabloidSubmodule
    {x : youngPermutationModule (R := R) q (shapePartition μ)}
    (hx : x ∈ youngPolytabloidSubmodule q μ) :
    youngPermutationModuleMap h μ x ∈ youngPolytabloidSubmodule q' μ := by
  obtain ⟨a, rfl⟩ := (mem_youngPolytabloidSubmodule_iff q μ x).1 hx
  rw [youngPermutationModuleMap_smul, youngPermutationModuleMap_youngPolytabloid]
  exact Submodule.smul_mem _ _ (youngPolytabloid_mem_youngPolytabloidSubmodule q' μ)

/-- The coefficient map on cyclic integral polytabloid submodules. -/
noncomputable def youngPolytabloidSubmoduleMap :
    youngPolytabloidSubmodule (R := R) q μ →ₗ[R] youngPolytabloidSubmodule (R := S) q' μ :=
  ((youngPermutationModuleMap h μ).domRestrict
    ((youngPolytabloidSubmodule q μ).restrictScalars R)).codRestrict
    ((youngPolytabloidSubmodule q' μ).restrictScalars R) fun x =>
    youngPermutationModuleMap_mem_youngPolytabloidSubmodule h μ x.property

/-- On ambient permutation vectors, the restricted map is the permutation-module map. -/
@[simp]
theorem coe_youngPolytabloidSubmoduleMap (x : youngPolytabloidSubmodule (R := R) q μ) :
    (youngPolytabloidSubmoduleMap h μ x : youngPermutationModule q' (shapePartition μ)) =
      youngPermutationModuleMap h μ x := (rfl)

/-- The restricted coefficient map intertwines the Hecke actions. -/
theorem youngPolytabloidSubmoduleMap_smul (a : TypeAHeckeAlgebra R q μ.card)
    (x : youngPolytabloidSubmodule q μ) :
    youngPolytabloidSubmoduleMap h μ (a • x) =
      map μ.card h a • youngPolytabloidSubmoduleMap h μ x := by
  apply Subtype.ext
  simpa only [coe_youngPolytabloidSubmoduleMap, Submodule.coe_smul] using
    youngPermutationModuleMap_smul h μ a x

/-- The tensor coefficient-extension comparison for the cyclic polytabloid construction. -/
noncomputable def youngPolytabloidBaseChange :
    S ⊗[R] youngPolytabloidSubmodule (R := R) q μ →ₗ[S]
      youngPolytabloidSubmodule (R := S) q' μ :=
  (youngPolytabloidSubmoduleMap h μ).liftBaseChange S

/-- The comparison sends a pure tensor to the scalar multiple of its coefficient image. -/
@[simp]
theorem youngPolytabloidBaseChange_tmul (s : S)
    (x : youngPolytabloidSubmodule (R := R) q μ) :
    youngPolytabloidBaseChange h μ (s ⊗ₜ[R] x) =
      s • youngPolytabloidSubmoduleMap h μ x :=
  LinearMap.liftBaseChange_tmul S _ s x

/-- Scalar extension surjects onto the polytabloid construction, even for nonflat
coefficient changes. -/
theorem youngPolytabloidBaseChange_surjective :
    Function.Surjective (youngPolytabloidBaseChange h μ) := by
  classical
  intro y
  obtain ⟨a, ha⟩ := (mem_youngPolytabloidSubmodule_iff q' μ y.val).1 y.property
  let e : youngPolytabloidSubmodule (R := R) q μ :=
    ⟨youngPolytabloid q μ, youngPolytabloid_mem_youngPolytabloidSubmodule q μ⟩
  refine ⟨∑ w : Equiv.Perm (Fin μ.card),
    (basisTw q' (permCoxeterSystem μ.card)).repr a w ⊗ₜ[R]
      (Tw q (permCoxeterSystem μ.card) w • e), ?_⟩
  apply Subtype.ext
  simp only [map_sum, youngPolytabloidBaseChange_tmul, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, coe_youngPolytabloidSubmoduleMap,
    youngPermutationModuleMap_smul, map_Tw]
  simp only [e, youngPermutationModuleMap_youngPolytabloid]
  rw [← ha]
  simpa only [Finset.sum_smul, smul_assoc, coe_basisTw] using
    congrArg (fun b : TypeAHeckeAlgebra S q' μ.card => b • youngPolytabloid q' μ)
      ((basisTw q' (permCoxeterSystem μ.card)).sum_repr a)

/-- Flat scalar extension preserves the inclusion of the polytabloid submodule in its
ambient Hecke algebra, so the specialization comparison is injective. -/
theorem youngPolytabloidBaseChange_injective [Module.Flat R S] :
    Function.Injective (youngPolytabloidBaseChange h μ) := by
  let i : youngPolytabloidSubmodule (R := R) q μ →ₗ[R] TypeAHeckeAlgebra R q μ.card :=
    ((youngPermutationModule q (shapePartition μ)).restrictScalars R).subtype.comp
      ((youngPolytabloidSubmodule q μ).restrictScalars R).subtype
  have hi : Function.Injective i := Subtype.val_injective.comp Subtype.val_injective
  have hc (z : S ⊗[R] youngPolytabloidSubmodule (R := R) q μ) :
      (algebraTensorAlgEquiv μ.card h) (i.baseChange S z) =
        ((youngPolytabloidBaseChange h μ z : youngPermutationModule q' (shapePartition μ)) :
          TypeAHeckeAlgebra S q' μ.card) := by
    induction z with
    | tmul s x =>
      simp only [LinearMap.baseChange_tmul, algebraTensorAlgEquiv_tmul,
        youngPolytabloidBaseChange_tmul, Submodule.coe_smul_of_tower,
        coe_youngPolytabloidSubmoduleMap, coe_youngPermutationModuleMap]
      rfl
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  intro x y hxy
  apply Module.Flat.lTensor_preserves_injective_linearMap i hi
  apply (algebraTensorAlgEquiv μ.card h).injective
  simp only [LinearMap.baseChange_eq_lTensor] at hc
  rw [hc, hc, hxy]

/-- Flat coefficient extension commutes with the integral cyclic polytabloid construction. -/
noncomputable def youngPolytabloidBaseChangeEquiv [Module.Flat R S] :
    S ⊗[R] youngPolytabloidSubmodule (R := R) q μ ≃ₗ[S]
      youngPolytabloidSubmodule (R := S) q' μ :=
  LinearEquiv.ofBijective (youngPolytabloidBaseChange h μ)
    ⟨youngPolytabloidBaseChange_injective h μ, youngPolytabloidBaseChange_surjective h μ⟩

/-- On pure tensors the flat comparison is scalar multiplication after coefficient change. -/
@[simp]
theorem youngPolytabloidBaseChangeEquiv_tmul [Module.Flat R S] (s : S)
    (x : youngPolytabloidSubmodule (R := R) q μ) :
    youngPolytabloidBaseChangeEquiv h μ (s ⊗ₜ[R] x) =
      s • youngPolytabloidSubmoduleMap h μ x :=
  youngPolytabloidBaseChange_tmul h μ s x

/-- The inverse comparison recovers pure tensors from scalar multiples of coefficient images. -/
-- Apply before linearity moves the scalar outside the inverse comparison.
@[simp↓]
theorem youngPolytabloidBaseChangeEquiv_symm_smul [Module.Flat R S] (s : S)
    (x : youngPolytabloidSubmodule (R := R) q μ) :
    (youngPolytabloidBaseChangeEquiv h μ).symm
        (s • youngPolytabloidSubmoduleMap h μ x) = s ⊗ₜ[R] x :=
  (youngPolytabloidBaseChangeEquiv h μ).symm_apply_eq.mpr
    (youngPolytabloidBaseChangeEquiv_tmul h μ s x).symm

/-- The tensor comparison intertwines the Hecke action, without a flatness assumption. -/
theorem youngPolytabloidBaseChange_tmul_smul (s : S)
    (a : TypeAHeckeAlgebra R q μ.card) (x : youngPolytabloidSubmodule q μ) :
    youngPolytabloidBaseChange h μ (s ⊗ₜ[R] (a • x)) =
      map μ.card h a • youngPolytabloidBaseChange h μ (s ⊗ₜ[R] x) := by
  simp only [youngPolytabloidBaseChange_tmul, youngPolytabloidSubmoduleMap_smul, smul_comm s]

end TauCeti.TypeAHeckeAlgebra
