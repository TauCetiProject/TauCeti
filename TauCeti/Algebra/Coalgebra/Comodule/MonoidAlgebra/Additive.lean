/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Internal
public import TauCeti.Algebra.Coalgebra.MonoidAlgebra

/-!
# Comodules over an additive monoid algebra are gradings

Let `R[ι]` be the additive monoid algebra `AddMonoidAlgebra R ι`, with its coalgebra structure in
which every `single i 1` is group-like. A right `R[ι]`-comodule `V` is the same thing as an
`ι`-indexed internal direct sum decomposition of the `R`-module `V`: the `i`-th summand is the
weight submodule `addWeightSpace R ι V i` of the vectors `v` with `coact v = v ⊗ single i 1`, and
conversely a vector in the `i`-th summand of a decomposition coacts as `v ↦ v ⊗ single i 1`.

For `ι = ℤ`, `R[ℤ]` is the Laurent polynomial ring `R[T;T⁻¹]`, the coordinate Hopf algebra of the
multiplicative group `𝔾_m`, so this says that a representation of `𝔾_m` is the same as a
`ℤ`-graded module, the degree-`d` part being where `𝔾_m` acts through the character `t ↦ tᵈ`.

Only the coalgebra structure of `R[ι]` is used, so `ι` carries no operation. The coalgebras
`R[ι]` and `MonoidAlgebra R ι` agree (`AddMonoidAlgebra.coalgEquivMonoidAlgebra`), and the results
are obtained by corestricting along this isomorphism from the multiplicative weight theory of
`TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic` and
`TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Internal`.

## Main definitions

* `TauCeti.Comodule.addMonoidCoeff R ι i`: the coefficient at `i`, as a linear functional on `R[ι]`.
* `TauCeti.Comodule.addWeightSpace R ι V i`: the weight submodule of the vectors coacting as
  `v ↦ v ⊗ single i 1`.
* `DirectSum.IsInternal.addMonoidAlgebraComodule`: the comodule structure of an internal direct
  sum, in which the `i`-th summand has weight `i`.
* `TauCeti.Comodule.addMonoidAlgebraEquiv`: the bijection between right `R[ι]`-comodule
  structures on `V` and internal direct sum decompositions of `V` indexed by `ι`.

## Main results

* `TauCeti.Comodule.isInternal_addWeightSpace`: **a comodule over `R[ι]` is the internal direct
  sum of its weight submodules.**
* `TauCeti.Comodule.map_id_comp_coact_eq_iff_forall_mem_addWeightSpace`: a linear map of comodules
  over `R[ι]` is colinear exactly when it preserves the weight submodules.
* `DirectSum.IsInternal.addWeightSpace_addMonoidAlgebraComodule`: the weight submodules of the
  comodule of a decomposition are its summands.
* `DirectSum.IsInternal.addMonoidAlgebraComodule_unique`: a coaction is determined by its values
  on the summands.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.11 (representations of
  diagonalizable groups as graded modules).
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §2.2.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable (R : Type*) (ι : Type*) (V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The coefficient functional at an element of an additive monoid algebra. -/
noncomputable def addMonoidCoeff (i : ι) : AddMonoidAlgebra R ι →ₗ[R] R :=
  FunLike.evalLinearMap R (ι →₀ R) i ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp]
theorem addMonoidCoeff_apply (i : ι) (x : AddMonoidAlgebra R ι) :
    addMonoidCoeff R ι i x = x.coeff i := by
  simp [addMonoidCoeff]

section WeightSpace

variable [Comodule R (AddMonoidAlgebra R ι) V]

/-- The `i`-weight submodule of a comodule over the additive monoid algebra `R[ι]`: the vectors
whose coaction is `v ↦ v ⊗ single i 1`. -/
def addWeightSpace (i : ι) : Submodule R V where
  carrier := {v | coact (R := R) (C := AddMonoidAlgebra R ι) v =
    v ⊗ₜ[R] AddMonoidAlgebra.single i (1 : R)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, TensorProduct.add_tmul]
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_smul, ha, TensorProduct.smul_tmul']

variable {R ι V}

/-- Membership in a weight submodule is the coaction formula `coact v = v ⊗ single i 1`. -/
@[simp]
theorem mem_addWeightSpace {i : ι} {v : V} :
    v ∈ addWeightSpace R ι V i ↔
      coact (R := R) (C := AddMonoidAlgebra R ι) v = v ⊗ₜ[R] AddMonoidAlgebra.single i (1 : R) :=
  Iff.rfl

omit [Comodule R (AddMonoidAlgebra R ι) V] in
/-- Tensoring `AddMonoidAlgebra.coalgEquivMonoidAlgebra` with the identity of `V` is the
equivalence `TensorProduct.congr (LinearEquiv.refl R V) _`. -/
private theorem map_id_coalgEquivMonoidAlgebra :
    TensorProduct.map (LinearMap.id (M := V))
        (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom.toLinearMap =
      (TensorProduct.congr (LinearEquiv.refl R V)
        (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toLinearEquiv).toLinearMap := by
  rw [TensorProduct.toLinearMap_congr, LinearEquiv.refl_toLinearMap,
    CoalgEquiv.toLinearEquiv_toLinearMap, CoalgHom.toLinearMap_eq_ofClass]

omit [Comodule R (AddMonoidAlgebra R ι) V] in
/-- Tensoring the inverse of `AddMonoidAlgebra.coalgEquivMonoidAlgebra` with the identity of `V`
is the inverse of `TensorProduct.congr (LinearEquiv.refl R V) _`. -/
private theorem map_id_coalgEquivMonoidAlgebra_symm :
    TensorProduct.map (LinearMap.id (M := V))
        (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).symm.toCoalgHom.toLinearMap =
      (TensorProduct.congr (LinearEquiv.refl R V)
        (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toLinearEquiv).symm.toLinearMap := by
  rw [TensorProduct.congr_symm, TensorProduct.toLinearMap_congr, LinearEquiv.refl_symm,
    LinearEquiv.refl_toLinearMap, ← CoalgEquiv.symm_toLinearEquiv,
    CoalgEquiv.toLinearEquiv_toLinearMap, CoalgHom.toLinearMap_eq_ofClass]

/-- Corestricting along `AddMonoidAlgebra.coalgEquivMonoidAlgebra` keeps the weight submodules:
the weight submodules over `R[ι]` are those of the corresponding comodule over
`MonoidAlgebra R ι`. -/
theorem weightSpace_corestrict_coalgEquivMonoidAlgebra (i : ι) :
    letI : Comodule R (MonoidAlgebra R ι) V :=
      Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom
    weightSpace R ι V i = addWeightSpace R ι V i := by
  let : Comodule R (MonoidAlgebra R ι) V :=
    Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom
  ext v
  rw [mem_weightSpace, mem_addWeightSpace, corestrict_coact_apply,
    ← AddMonoidAlgebra.coalgEquivMonoidAlgebra_single (R := R) i 1, map_id_coalgEquivMonoidAlgebra]
  exact (TensorProduct.congr (LinearEquiv.refl R V)
    (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toLinearEquiv).injective.eq_iff' (by simp)

variable (R ι V)

/-- **A comodule over `R[ι]` is the internal direct sum of its weight submodules.** For `ι = ℤ`,
this is the decomposition of a representation of `𝔾_m` into the parts on which `𝔾_m` acts
through a single character. -/
theorem isInternal_addWeightSpace [DecidableEq ι] :
    DirectSum.IsInternal (addWeightSpace R ι V) := by
  let : Comodule R (MonoidAlgebra R ι) V :=
    Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom
  -- `isInternal_weightSpace` is stated with classical decidable equality on the index.
  convert isInternal_weightSpace R ι V
  exact funext fun i ↦
    (weightSpace_corestrict_coalgEquivMonoidAlgebra (R := R) (ι := ι) (V := V) i).symm

/-- The weight submodules of a comodule over `R[ι]` span it. -/
theorem iSup_addWeightSpace_eq_top : ⨆ i : ι, addWeightSpace R ι V i = ⊤ := by
  classical
  exact (isInternal_addWeightSpace R ι V).submodule_iSup_eq_top

variable {R ι V} {W : Type*} [AddCommMonoid W] [Module R W] [Comodule R (AddMonoidAlgebra R ι) W]

/-- A morphism of comodules over `R[ι]` preserves the weight submodules. -/
theorem Hom.map_mem_addWeightSpace (f : Hom R (AddMonoidAlgebra R ι) V W) {i : ι} {v : V}
    (hv : v ∈ addWeightSpace R ι V i) : f v ∈ addWeightSpace R ι W i := by
  let e := (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom
  let : Comodule R (MonoidAlgebra R ι) V := Corestrict e
  let : Comodule R (MonoidAlgebra R ι) W := Corestrict e
  rw [← weightSpace_corestrict_coalgEquivMonoidAlgebra] at hv ⊢
  exact (corestrictHom e f).map_mem_weightSpace hv

/-- A linear map between comodules over `R[ι]` that preserves the weight submodules is a morphism
of comodules. -/
noncomputable def Hom.ofMapAddWeightSpace (f : V →ₗ[R] W)
    (hf : ∀ (i : ι) {v : V}, v ∈ addWeightSpace R ι V i → f v ∈ addWeightSpace R ι W i) :
    Hom R (AddMonoidAlgebra R ι) V W where
  toLinearMap := f
  map_coact := by
    let e := (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom
    let : Comodule R (MonoidAlgebra R ι) V := Corestrict e
    let : Comodule R (MonoidAlgebra R ι) W := Corestrict e
    have h := (Hom.ofMapWeightSpace (R := R) (G := ι) f fun i v hv ↦ by
      rw [weightSpace_corestrict_coalgEquivMonoidAlgebra] at hv ⊢
      exact hf i hv).map_coact
    refine LinearMap.ext fun v ↦ (TensorProduct.congr (LinearEquiv.refl R W)
      (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toLinearEquiv).injective ?_
    have hv := LinearMap.congr_fun h v
    rw [Hom.ofMapWeightSpace_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply,
      corestrict_coact_apply, corestrict_coact_apply, map_id_coalgEquivMonoidAlgebra,
      map_id_coalgEquivMonoidAlgebra] at hv
    refine Eq.trans ?_ hv
    rw [LinearMap.comp_apply]
    induction coact (R := R) (C := AddMonoidAlgebra R ι) v with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x c => simp

@[simp]
theorem Hom.ofMapAddWeightSpace_toLinearMap (f : V →ₗ[R] W)
    (hf : ∀ (i : ι) {v : V}, v ∈ addWeightSpace R ι V i → f v ∈ addWeightSpace R ι W i) :
    (Hom.ofMapAddWeightSpace f hf).toLinearMap = f :=
  (rfl)

/-- **A linear map between comodules over `R[ι]` is colinear exactly when it preserves the weight
submodules.** -/
theorem map_id_comp_coact_eq_iff_forall_mem_addWeightSpace (f : V →ₗ[R] W) :
    TensorProduct.map f LinearMap.id ∘ₗ coact (R := R) (C := AddMonoidAlgebra R ι) (M := V) =
        coact (R := R) (C := AddMonoidAlgebra R ι) (M := W) ∘ₗ f ↔
      ∀ i, ∀ v ∈ addWeightSpace R ι V i, f v ∈ addWeightSpace R ι W i :=
  ⟨fun h _ _ hv ↦ Hom.map_mem_addWeightSpace ⟨f, h⟩ hv,
    fun h ↦ (Hom.ofMapAddWeightSpace f fun i _ hv ↦ h i _ hv).map_coact⟩

end WeightSpace

end TauCeti.Comodule

namespace DirectSum.IsInternal

open TauCeti TauCeti.Comodule

variable {R ι V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [DecidableEq ι]
  {A : ι → Submodule R V}

/-- The comodule over `R[ι]` attached to an internal direct sum: a vector in the `i`-th summand
coacts as `v ↦ v ⊗ single i 1`. For `ι = ℤ`, this is the representation of `𝔾_m` in which
`t` acts on the degree-`d` part by `tᵈ`. -/
@[instance_reducible]
noncomputable def addMonoidAlgebraComodule (hA : IsInternal A) :
    Comodule R (AddMonoidAlgebra R ι) V :=
  letI := hA.monoidAlgebraComodule
  Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).symm.toCoalgHom

/-- The coaction on a vector in one of the summands.
Supply the weight explicitly when rewriting: the coaction of zero does not determine it. -/
theorem coact_addMonoidAlgebraComodule_of_mem (hA : IsInternal A) {i : ι} {v : V}
    (hv : v ∈ A i) :
    letI := hA.addMonoidAlgebraComodule
    coact (R := R) (C := AddMonoidAlgebra R ι) v = v ⊗ₜ[R] AddMonoidAlgebra.single i 1 := by
  let := hA.monoidAlgebraComodule
  simp [coact_monoidAlgebraComodule_of_mem hA hv]

/-- The comodule of an internal direct sum is corestricted from the multiplicative one. -/
private theorem coact_addMonoidAlgebraComodule (hA : IsInternal A) (v : V) :
    hA.addMonoidAlgebraComodule.coact v = TensorProduct.map LinearMap.id
      (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).symm.toCoalgHom.toLinearMap
        (hA.monoidAlgebraComodule.coact v) :=
  (rfl)

/-- Corestricting the comodule of an internal direct sum back to `MonoidAlgebra R ι` gives the
multiplicative comodule of the same decomposition. -/
private theorem corestrict_addMonoidAlgebraComodule (hA : IsInternal A) :
    (letI := hA.addMonoidAlgebraComodule;
      Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom) =
      hA.monoidAlgebraComodule := by
  let := hA.addMonoidAlgebraComodule
  ext v
  rw [corestrict_coact_apply, coact_addMonoidAlgebraComodule, map_id_coalgEquivMonoidAlgebra,
    map_id_coalgEquivMonoidAlgebra_symm]
  exact LinearEquiv.apply_symm_apply _ _

/-- The weight submodules of the comodule of an internal direct sum are its summands. -/
@[simp]
theorem addWeightSpace_addMonoidAlgebraComodule (hA : IsInternal A) (i : ι) :
    letI := hA.addMonoidAlgebraComodule
    addWeightSpace R ι V i = A i := by
  let := hA.addMonoidAlgebraComodule
  rw [← weightSpace_corestrict_coalgEquivMonoidAlgebra, corestrict_addMonoidAlgebraComodule,
    weightSpace_monoidAlgebraComodule]

/-- A coaction of `R[ι]` is determined by its values on the summands of an internal direct sum:
if it coacts on the `i`-th summand as `v ↦ v ⊗ single i 1`, it is
`DirectSum.IsInternal.addMonoidAlgebraComodule`. -/
theorem addMonoidAlgebraComodule_unique (hA : IsInternal A)
    (c : Comodule R (AddMonoidAlgebra R ι) V)
    (hc : ∀ i, ∀ v ∈ A i, c.coact v = v ⊗ₜ[R] AddMonoidAlgebra.single i 1) :
    c = hA.addMonoidAlgebraComodule := by
  let := c
  have hmul : Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom =
      hA.monoidAlgebraComodule :=
    hA.monoidAlgebraComodule_unique
      (Corestrict (AddMonoidAlgebra.coalgEquivMonoidAlgebra R ι).toCoalgHom)
      fun i v ↦ by simp [hc i v v.property]
  ext v
  rw [coact_addMonoidAlgebraComodule, ← hmul, corestrict_coact_apply,
    map_id_coalgEquivMonoidAlgebra, map_id_coalgEquivMonoidAlgebra_symm]
  exact (LinearEquiv.symm_apply_apply _ _).symm

end DirectSum.IsInternal

namespace TauCeti.Comodule

variable {R ι V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [DecidableEq ι]

/-- A comodule over `R[ι]` is the comodule of its own weight decomposition. -/
theorem addMonoidAlgebraComodule_isInternal_addWeightSpace
    [Comodule R (AddMonoidAlgebra R ι) V] :
    (isInternal_addWeightSpace R ι V).addMonoidAlgebraComodule =
      ‹Comodule R (AddMonoidAlgebra R ι) V› :=
  ((isInternal_addWeightSpace R ι V).addMonoidAlgebraComodule_unique _ fun _ _ ↦ id).symm

variable (R ι V) in
/-- **Comodules over `R[ι]` are `ι`-gradings.** Right `R[ι]`-comodule structures on `V`
correspond to internal direct sum decompositions of `V` indexed by `ι`, by taking the weight
submodules. For `ι = ℤ`, representations of `𝔾_m` on `V` are `ℤ`-gradings of `V`. -/
noncomputable def addMonoidAlgebraEquiv :
    Comodule R (AddMonoidAlgebra R ι) V ≃ {A : ι → Submodule R V // DirectSum.IsInternal A} where
  toFun c := letI := c; ⟨addWeightSpace R ι V, isInternal_addWeightSpace R ι V⟩
  invFun A := A.property.addMonoidAlgebraComodule
  left_inv c := by
    let := c
    exact addMonoidAlgebraComodule_isInternal_addWeightSpace
  right_inv A := Subtype.ext <| funext A.property.addWeightSpace_addMonoidAlgebraComodule

/-- The grading attached to a comodule is its family of weight submodules. -/
@[simp]
theorem coe_addMonoidAlgebraEquiv_apply (c : Comodule R (AddMonoidAlgebra R ι) V) :
    (addMonoidAlgebraEquiv R ι V c : ι → Submodule R V) =
      letI := c; addWeightSpace R ι V :=
  (rfl)

/-- The comodule attached to a grading is `DirectSum.IsInternal.addMonoidAlgebraComodule`. -/
@[simp]
theorem addMonoidAlgebraEquiv_symm_apply (A : {A : ι → Submodule R V // DirectSum.IsInternal A}) :
    (addMonoidAlgebraEquiv R ι V).symm A = A.property.addMonoidAlgebraComodule :=
  (rfl)

end TauCeti.Comodule
