/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Adjunction
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Cofree
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Vanishing Hochschild cohomology of cofree and injective comodules

Tau Ceti has two models of the Hochschild complex `M ⊗ H^⊗•` of a comodule `M` over a bialgebra
`H`: `TauCeti.Comodule.Cohomology.cochainComplex`, which carries the long exact sequence and the
functoriality in `M`, and `TauCeti.Comodule.hochschildComplex`, the alternating coface complex of
a cosimplicial module, which carries the contraction of cofree coefficients. Both are built by
adding one factor `H` on the right at each step, with the same cofaces. This file identifies them
(`cochainComplexIsoHochschildComplex`), which transports the acyclicity of cofree comodules to
`cochainComplex`.

Consequently every injective comodule, a retract of the cofree comodule on its underlying module
through its coaction, has vanishing Hochschild cohomology in positive degrees
(`isZero_cohomology_succ_of_injective`). Together with the long exact sequence, this makes the
comodules with vanishing positive Hochschild cohomology a class adapted to the invariants functor,
which is how Hochschild cohomology is compared with its right derived functors.

## Main declarations

* `TauCeti.Comodule.Cohomology.cochainsEquiv`: the identification of the cochain modules.
* `TauCeti.Comodule.Cohomology.cochainComplexIsoHochschildComplex`: the isomorphism of complexes.
* `TauCeti.Comodule.Cohomology.exactAt_cochainComplex_cofree`,
  `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_cofree`: cofree comodules are acyclic.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_injective`: injective comodules are
  acyclic.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§3.9, 4.14–4.16.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule.Cohomology

universe u v

variable (R : Type u) [CommRing R] (H : Type v) [Ring H] [Bialgebra R H]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-! ### The two models of the Hochschild complex -/

/-- The cochains `M ⊗ H^⊗n` of `cochainComplex` are those of `hochschildComplex`: the two are
built by the same recursion, adding one factor `H` on the right at each step. -/
noncomputable def cochainsEquiv :
    (n : ℕ) → cochains R H M n ≃ₗ[R] hochschildCochains.{u, v, v} R H M n
  | 0 => LinearEquiv.refl R M
  | n + 1 => (cochainsEquiv n).rTensor H

/-- In degree zero, `cochainsEquiv` is the identity of `M`. -/
@[simp]
theorem cochainsEquiv_zero_apply (m : M) : cochainsEquiv R H M 0 m = m :=
  (rfl)

/-- In degree `n + 1`, `cochainsEquiv` is the identification in degree `n`, tensored with the
identity of `H`. -/
@[simp]
theorem cochainsEquiv_succ_tmul (n : ℕ) (x : cochains R H M n) (h : H) :
    cochainsEquiv R H M (n + 1) (x ⊗ₜ h) =
      (cochainsEquiv R H M n x ⊗ₜ h : hochschildCochains.{u, v, v} R H M (n + 1)) :=
  (rfl)

/-- In degree `n + 1`, `cochainsEquiv` is the identification in degree `n` tensored with `H`, as a
linear map. -/
theorem cochainsEquiv_succ (n : ℕ) :
    (cochainsEquiv R H M (n + 1)).toLinearMap = (cochainsEquiv R H M n).toLinearMap.rTensor H :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- The identification of the cochains is compatible with reassociating the last two factors. -/
private theorem cochainsEquiv_assoc_symm (n : ℕ) (x : cochains R H M n) (t : H ⊗[R] H) :
    cochainsEquiv R H M (n + 2) ((TensorProduct.assoc R (cochains R H M n) H H).symm (x ⊗ₜ t)) =
      (TensorProduct.assoc R (hochschildCochains.{u, v, v} R H M n) H H).symm
        (cochainsEquiv R H M n x ⊗ₜ t) := by
  induction t with
  | tmul a b => rfl
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]

variable [Comodule R H M]

/-- The identification of the cochains intertwines the cofaces. -/
theorem cochainsEquiv_comp_coface (n : ℕ) (i : Fin (n + 2)) :
    (cochainsEquiv R H M (n + 1)).toLinearMap ∘ₗ coface R H M n i =
      hochschildCoface.{u, v, v} R H M n i ∘ₗ (cochainsEquiv R H M n).toLinearMap := by
  induction i using Fin.lastCases with
  | last =>
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coface_last_apply, hochschildCoface_last_apply]
    rfl
  | cast i =>
    induction n with
    | zero =>
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rw [hochschildCoface_zero_castSucc, cochainsEquiv_succ, Fin.castSucc_zero, coface_zero_zero]
      ext m
      exact LinearMap.rTensor_id_apply _ _ _
    | succ n ih =>
      induction i using Fin.lastCases with
      | last =>
        rw [hochschildCoface_succ_castSucc_last]
        refine TensorProduct.ext' fun x h ↦ ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, coface_succ_castSucc_last_apply]
        refine (cochainsEquiv_assoc_symm R H M n x _).trans ?_
        exact (cofreeCoact_tmul (R := R) (C := H) _ h).symm
      | cast j =>
        rw [hochschildCoface_succ_castSucc_castSucc, coface_succ_castSucc_castSucc,
          cochainsEquiv_succ R H M (n + 1), ← LinearMap.rTensor_comp, ih j,
          LinearMap.rTensor_comp, ← cochainsEquiv_succ]

/-- An alternating sum with signs in `R` is one with signs in `ℤ`. -/
private theorem neg_one_pow_smul {X : Type*} [AddCommGroup X] [Module R X] (k : ℕ) (x : X) :
    ((-1 : R) ^ k) • x = ((-1 : ℤ) ^ k) • x := by
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

/-- The identification of the cochains intertwines the two Hochschild differentials. -/
theorem cochainsEquiv_comp_d (n : ℕ) :
    (cochainsEquiv R H M (n + 1)).toLinearMap ∘ₗ d R H M n =
      hochschildDifferential.{u, v, v} R H M n ∘ₗ (cochainsEquiv R H M n).toLinearMap := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, d_apply, hochschildDifferential_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, neg_one_pow_smul R]
  exact congrArg _ (LinearMap.congr_fun (cochainsEquiv_comp_coface R H M n i) x)

/-- The two models of the Hochschild complex of a comodule are isomorphic, through the
identification `cochainsEquiv` of their terms. -/
noncomputable def cochainComplexIsoHochschildComplex :
    cochainComplex R H M ≅ hochschildComplex.{u, v, v} R H M :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (cochainsEquiv R H M n).toModuleIso) <| by
    rintro n _ rfl
    rw [cochainComplex_d_succ, hochschildComplex_d]
    exact ModuleCat.hom_ext (cochainsEquiv_comp_d R H M n).symm

/-- The components of `cochainComplexIsoHochschildComplex` are the maps `cochainsEquiv`. -/
@[simp]
theorem cochainComplexIsoHochschildComplex_hom_f (n : ℕ) :
    (cochainComplexIsoHochschildComplex R H M).hom.f n =
      ModuleCat.ofHom (cochainsEquiv R H M n).toLinearMap :=
  (rfl)

/-! ### Acyclicity of cofree and injective comodules -/

section Acyclic

variable (N : Type v) [AddCommGroup N] [Module R N]

attribute [local instance] cofree

/-- The Hochschild complex of a cofree comodule `N ⊗ H` is exact in positive degrees. -/
theorem exactAt_cochainComplex_cofree (n : ℕ) :
    (cochainComplex R H (N ⊗[R] H)).ExactAt (n + 1) :=
  (exactAt_hochschildComplex_cofree.{u, v, v} R H N n).of_iso
    (cochainComplexIsoHochschildComplex R H (N ⊗[R] H)).symm

/-- A cofree comodule `N ⊗ H` has vanishing Hochschild cohomology in positive degrees. -/
theorem isZero_cohomology_succ_cofree (n : ℕ) :
    Limits.IsZero (cohomology R H (N ⊗[R] H) (n + 1)) :=
  (exactAt_cochainComplex_cofree R H N n).isZero_homology

end Acyclic

/-- A comodule which is an injective object of the category of comodules has vanishing Hochschild
cohomology in positive degrees. Its coaction embeds it in the cofree comodule on its underlying
module, of which it is then a retract. -/
theorem isZero_cohomology_succ_of_injective (I : ComoduleCat.{u, v, v} R H) [Injective I]
    (n : ℕ) : Limits.IsZero (cohomology R H I (n + 1)) := by
  let ι : I ⟶ _ := (ComoduleCat.cofreeAdjunction.{u, v, v} R H).unit.app I
  let F := cohomologyFunctor R H (n + 1)
  have hF : F.map ι ≫ F.map (Injective.factorThru (𝟙 I) ι) = 𝟙 (F.obj I) := by
    rw [← F.map_comp, Injective.comp_factorThru]
    exact F.map_id I
  have hz : F.map ι = 0 := Limits.IsZero.eq_of_tgt (isZero_cohomology_succ_cofree R H I n) _ _
  rw [Limits.IsZero.iff_id_eq_zero]
  refine hF.symm.trans ?_
  rw [hz, Limits.zero_comp]
  rfl

end TauCeti.Comodule.Cohomology
