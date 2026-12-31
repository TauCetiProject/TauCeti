/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Flat
public import TauCeti.Algebra.TensorProduct.BaseChange
public import Mathlib.RingTheory.Bialgebra.TensorProduct

import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.Coalgebra.Comodule.Fixed.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of comodule algebras and coinvariants

Extending both a bialgebra `H` and a comodule algebra `A` from `R` to `S` gives an
`S ⊗[R] H`-comodule algebra `S ⊗[R] A`. The underlying comodule is
`TauCeti.Comodule.baseChange`, equipped with its algebra structure by
`TauCeti.ComoduleAlgebra.scalarExtension`. The scalar extension of a homomorphism of comodule
algebras intertwines the extended coactions (`TauCeti.ComoduleAlgebra.coact_scalarExtension_map`).

For flat `S`, the canonical map on coinvariants is an algebra equivalence
`S ⊗[R] coinvariants R H A ≃ₐ[S] coinvariants S (S ⊗[R] H) (S ⊗[R] A)`.
This follows by expressing coinvariants as an equalizer and applying Mathlib's
`AlgHom.tensorEqualizerEquiv`. The equivalence identifies functions invariant under an
affine monoid action after flat base change with the scalar extension of the original
invariant algebra. As an equality of subalgebras of `S ⊗[R] A` this is
`TauCeti.ComoduleAlgebra.baseChange_coinvariants`.

For arbitrary `S` the same construction gives the canonical map
`TauCeti.ComoduleAlgebra.coinvariantsScalarExtension`, which is in general not bijective.

Over a commutative ring, the coinvariants after scalar extension are also the kernel of the scalar
extension of the difference from the trivial coaction. If the cokernel of that difference is flat,
then the canonical map on coinvariants is surjective even for nonflat `S`. These are
`mem_coinvariants_scalarExtension_iff` and `range_map_val_coinvariants_eq`. If the quotient of `A`
by the coinvariants is flat, then the canonical map is injective for every `S`
(`coinvariantsScalarExtension_injective`). If `H`, `A` and the cokernel are flat, then this quotient
is flat, and the canonical map is an isomorphism for every `S`
(`coinvariantsScalarExtensionEquivOfFlatCokernel`).

Over a Dedekind domain, the quotient of `A` by the coinvariants is flat for flat `H` and `A`
(`flat_quotient_coinvariants`). The canonical map is not surjective in general: for the group of
order two that acts on `ℤ[x]` by `x ↦ -x`, the element `x` is invariant modulo `2`, and it is not
the image of an invariant polynomial. Over a Dedekind domain, for flat `H` and `A`, the cokernel of
the difference is flat if the first Hochschild cohomology `H¹(H, A)` is torsion-free
(`TauCeti.Comodule.flat_quotient_range_coactSubTmulOne`).

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.4.18
* C. S. Seshadri, *Geometric reductivity over arbitrary base* (1977), Lemma 2,
  as cited by Böckle–Harris–Khare–Thorne for flat base change of invariants.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

open TauCeti.Algebra.TensorProduct (baseChangeTensorAlgEquiv
  baseChangeTensorAlgEquiv_comp_map_includeLeft baseChangeTensorAlgEquiv_toLinearEquiv)

universe u v w x

section Semiring

variable {R : Type u} {H : Type v} {A : Type w} (S : Type x)
  [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

private theorem baseChangeCoact_eq (z : S ⊗[R] A) :
    Comodule.baseChangeCoact (R := R) (H := H) S z =
      baseChangeTensorAlgEquiv R S A H
        (Algebra.TensorProduct.map (AlgHom.id S S) (coactAlgHom R H A) z) := by
  induction z with
  | tmul s a =>
    simpa only [← baseChangeTensorAlgEquiv_toLinearEquiv, AlgEquiv.coe_toLinearEquiv,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, coactAlgHom_apply] using
      Comodule.baseChangeCoact_tmul (R := R) (H := H) S s a
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- Extend the scalars of both the coefficient bialgebra and its comodule algebra.
The underlying comodule is `Comodule.baseChange`. Select the structure as a local
instance, since an algebra may carry several coactions. -/
@[instance_reducible]
noncomputable def scalarExtension : ComoduleAlgebra S (S ⊗[R] H) (S ⊗[R] A) where
  toComodule := Comodule.baseChange (R := R) (H := H) (M := A) S
  coact_one := by
    rw [Comodule.baseChange_coact, baseChangeCoact_eq]
    simp
  coact_mul z z' := by
    simp only [Comodule.baseChange_coact, baseChangeCoact_eq, map_mul]

/-- The comodule underlying the scalar extension of a comodule algebra is `Comodule.baseChange`. -/
theorem scalarExtension_toComodule :
    (scalarExtension (R := R) (H := H) (A := A) S).toComodule =
      Comodule.baseChange (R := R) (H := H) (M := A) S :=
  (rfl)

/-- The scalar-extended coaction is the original coaction tensored with `S`, followed by
distribution of scalar extension over the tensor product. -/
theorem coact_scalarExtension (z : S ⊗[R] A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    Comodule.coact (R := S) (C := S ⊗[R] H) z =
      baseChangeTensorAlgEquiv R S A H
        (Algebra.TensorProduct.map (AlgHom.id S S) (coactAlgHom R H A) z) := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  rw [Comodule.baseChange_coact]
  exact baseChangeCoact_eq (H := H) S z

/-- The scalar extension of an algebra map that intertwines the coactions intertwines the extended
coactions. -/
theorem coact_scalarExtension_map {B : Type*} [Semiring B] [Algebra R B] [ComoduleAlgebra R H B]
    (φ : A →ₐ[R] B)
    (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    (z : S ⊗[R] A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    letI := scalarExtension (R := R) (H := H) (A := B) S
    Comodule.coact (R := S) (C := S ⊗[R] H) (Algebra.TensorProduct.map (AlgHom.id S S) φ z) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id S S) φ) (AlgHom.id S _)
        (Comodule.coact (R := S) (C := S ⊗[R] H) z) := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  let := scalarExtension (R := R) (H := H) (A := B) S
  refine AlgHom.coact_apply_of_toLinearMap_eq _ (f := (φ.toComoduleHom hφ).baseChange S) ?_ z
  rw [Comodule.Hom.baseChange_toLinearMap]
  exact TensorProduct.AlgebraTensorModule.ext fun s a ↦ by simp

variable (R H A) in
/-- The canonical map from the scalar extension of the coinvariants to the coinvariants of the
scalar extension, for an arbitrary commutative algebra of scalars. For commutative `H` and `A` and
flat `S`, it agrees with the isomorphism `coinvariantsScalarExtensionEquiv`
(`coinvariantsScalarExtensionEquiv_apply`). -/
noncomputable def coinvariantsScalarExtension :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    S ⊗[R] coinvariants R H A →ₐ[S] coinvariants S (S ⊗[R] H) (S ⊗[R] A) := by
  letI := scalarExtension (R := R) (H := H) (A := A) S
  refine (Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val).codRestrict _ ?_
  intro z
  rw [mem_coinvariants, coact_scalarExtension]
  induction z with
  | tmul s a => simp [mem_coinvariants.mp a.property, Algebra.TensorProduct.one_def]
  | add z z' hz hz' => simp only [map_add, hz, hz', TensorProduct.add_tmul]

/-- Under the ambient inclusion, the canonical map is tensoring the inclusion of the original
coinvariants with `S`. -/
@[simp]
theorem coe_coinvariantsScalarExtension (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (coinvariantsScalarExtension R H A S z : S ⊗[R] A) =
      Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val z :=
  (rfl)

/-- Coinvariants of the extended algebra form the equalizer of the two extended maps. -/
theorem coinvariants_scalarExtension_eq_equalizer :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    coinvariants S (S ⊗[R] H) (S ⊗[R] A) =
      AlgHom.equalizer
        (Algebra.TensorProduct.map (AlgHom.id S S) (coactAlgHom R H A))
        (Algebra.TensorProduct.map (AlgHom.id S S)
          (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  ext z
  rw [mem_coinvariants, AlgHom.mem_equalizer, coact_scalarExtension]
  have h := AlgHom.congr_fun (baseChangeTensorAlgEquiv_comp_map_includeLeft R S A H) z
  rw [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgEquiv.coe_toAlgHom] at h
  rw [← h]
  exact (baseChangeTensorAlgEquiv R S A H).injective.eq_iff

end Semiring

section Difference

open TauCeti.Comodule

variable (R : Type u) (H : Type v) (A : Type w) [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

variable (S : Type x) [CommRing S] [Algebra R S]

/-- An element of `S ⊗ A` is invariant if and only if the scalar extension of the first Hochschild
differential `a ↦ coact a - a ⊗ 1` kills it. -/
theorem mem_coinvariants_scalarExtension_iff (z : S ⊗[R] A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    z ∈ coinvariants S (S ⊗[R] H) (S ⊗[R] A) ↔
      (coactSubTmulOne R H A).baseChange S z = 0 := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  rw [mem_coinvariants_iff_mem_fixedSubcomodule, ← LinearMap.mem_ker,
    ← fixedSubcomodule_baseChange_eq_ker, Subcomodule.mem_toSubmodule]

/-- **Surjectivity onto the invariants of a scalar extension.** If the cokernel of
`a ↦ coact a - a ⊗ 1` is flat, then for every coefficient algebra `S` the invariants of `S ⊗ A` are
the image of `S ⊗ A^{co H}`. -/
theorem range_map_val_coinvariants_eq
    [Module.Flat R ((A ⊗[R] H) ⧸ LinearMap.range (coactSubTmulOne R H A))] :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val).range =
      coinvariants S (S ⊗[R] H) (S ⊗[R] A) := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  ext z
  rw [mem_coinvariants_scalarExtension_iff, ← LinearMap.mem_ker,
    LinearMap.ker_baseChange_of_flat_quotient_range,
    ker_coactSubTmulOne, ← toSubmodule_coinvariants, ← Subalgebra.toSubmodule_baseChange,
    Subalgebra.mem_toSubmodule, Subalgebra.baseChange]

/-- For a flat bialgebra `H` and a flat comodule algebra `A` over a Dedekind domain, the quotient of
`A` by the coinvariants is flat. So `coinvariantsScalarExtension_injective` applies to every
coefficient algebra. The algebra of coinvariants itself is flat by the instances of Mathlib, because
it is torsion-free. -/
instance flat_quotient_coinvariants [IsDedekindDomain R] [Module.Flat R H] [Module.Flat R A] :
    Module.Flat R (A ⧸ Subalgebra.toSubmodule (coinvariants R H A)) := by
  rw [toSubmodule_coinvariants]
  infer_instance

/-- **Injectivity onto the invariants of a scalar extension.** If the quotient of `A` by the
coinvariants is flat, then for every coefficient algebra `S` the canonical map from `S ⊗ A^{co H}`
to the invariants of `S ⊗ A` is injective. Over a Dedekind domain, the quotient is flat for flat `H`
and `A` (`flat_quotient_coinvariants`). -/
theorem coinvariantsScalarExtension_injective
    [hA : Module.Flat R (A ⧸ Subalgebra.toSubmodule (coinvariants R H A))] :
    Function.Injective (coinvariantsScalarExtension R H A S) := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  have hinj : Function.Injective
      ((Subalgebra.toSubmodule (coinvariants R H A)).subtype.lTensor S) := by
    rw [toSubmodule_coinvariants] at hA ⊢
    exact lTensor_subtype_fixedSubcomodule_injective R H A S
  have h : Subtype.val ∘ coinvariantsScalarExtension R H A S =
      (Subalgebra.toSubmodule (coinvariants R H A)).subtype.lTensor S := by
    funext z
    rw [Function.comp_apply, coe_coinvariantsScalarExtension]
    exact congrFun (Subalgebra.coe_lTensor_val_eq_lTensor_subtype (S := S) (R' := S)
      (coinvariants R H A)) z
  refine Function.Injective.of_comp (f := Subtype.val) ?_
  rw [h]
  exact hinj

/-- **Invariants commute with every change of coefficients if the cokernel is flat.** If `H` and
`A` are flat and the cokernel of `a ↦ coact a - a ⊗ 1` is flat, then for every coefficient algebra
`S` the canonical map from `S ⊗ A^{co H}` to the invariants of `S ⊗ A` is an isomorphism of
`S`-algebras. -/
noncomputable def coinvariantsScalarExtensionEquivOfFlatCokernel [Module.Flat R H]
    [Module.Flat R A] [Module.Flat R ((A ⊗[R] H) ⧸ LinearMap.range (coactSubTmulOne R H A))] :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    S ⊗[R] coinvariants R H A ≃ₐ[S] coinvariants S (S ⊗[R] H) (S ⊗[R] A) :=
  letI := scalarExtension (R := R) (H := H) (A := A) S
  AlgEquiv.ofBijective (coinvariantsScalarExtension R H A S)
    ⟨by
      -- The range of `coactSubTmulOne` is flat: the module `A ⊗ H` is flat, and so is the cokernel.
      have : Module.Flat R (LinearMap.range (coactSubTmulOne R H A)) :=
        (LinearMap.range (coactSubTmulOne R H A)).flat_of_flat_quotient
      have : Module.Flat R (A ⧸ Subalgebra.toSubmodule (coinvariants R H A)) := by
        rw [toSubmodule_coinvariants]
        exact flat_quotient_fixedSubcomodule_of_flat_range_coactSubTmulOne R H A
      exact coinvariantsScalarExtension_injective R H A S, by
      rintro ⟨y, hy⟩
      rw [← range_map_val_coinvariants_eq R H A S] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext ((coe_coinvariantsScalarExtension S x).trans hx)⟩⟩

/-- The isomorphism for a flat cokernel is the canonical map induced by the inclusion of the
invariants. -/
@[simp]
theorem coe_coinvariantsScalarExtensionEquivOfFlatCokernel [Module.Flat R H] [Module.Flat R A]
    [Module.Flat R ((A ⊗[R] H) ⧸ LinearMap.range (coactSubTmulOne R H A))]
    (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (coinvariantsScalarExtensionEquivOfFlatCokernel R H A S z : S ⊗[R] A) =
      Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val z :=
  coe_coinvariantsScalarExtension S z

/-- The isomorphism for a flat cokernel agrees with the canonical map. -/
theorem coinvariantsScalarExtensionEquivOfFlatCokernel_apply [Module.Flat R H] [Module.Flat R A]
    [Module.Flat R ((A ⊗[R] H) ⧸ LinearMap.range (coactSubTmulOne R H A))]
    (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    coinvariantsScalarExtensionEquivOfFlatCokernel R H A S z =
      coinvariantsScalarExtension R H A S z :=
  (rfl)

end Difference

section Ring

variable {R : Type u} {H : Type v} {A : Type w} (S : Type x)
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing H] [Bialgebra R H] [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

variable (R H A) in
/-- Coinvariants of an arbitrary commutative comodule algebra commute with flat scalar
extension. The equivalence sends a scalar tensored with an invariant to the same tensor in
the extended algebra. -/
noncomputable def coinvariantsScalarExtensionEquiv [Module.Flat R S] :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    S ⊗[R] coinvariants R H A ≃ₐ[S]
      coinvariants S (S ⊗[R] H) (S ⊗[R] A) := by
  letI := scalarExtension (R := R) (H := H) (A := A) S
  exact ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
      (Subalgebra.equivOfEq (coinvariants R H A) _ (by
        ext a
        simp only [mem_coinvariants, AlgHom.mem_equalizer, coactAlgHom_apply,
          Algebra.TensorProduct.includeLeft_apply]))).trans
    (AlgHom.tensorEqualizerEquiv S S (coactAlgHom R H A)
      Algebra.TensorProduct.includeLeft)).trans
    (Subalgebra.equivOfEq _ _ (coinvariants_scalarExtension_eq_equalizer S).symm)

/-- Under the ambient inclusion, the flat scalar-extension equivalence is tensoring the
inclusion of the original coinvariants with `S`. -/
@[simp]
theorem coe_coinvariantsScalarExtensionEquiv [Module.Flat R S]
    (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (coinvariantsScalarExtensionEquiv R H A S z : S ⊗[R] A) =
      Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val z := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  simp only [coinvariantsScalarExtensionEquiv, AlgEquiv.trans_apply,
    Subalgebra.equivOfEq_apply, AlgHom.tensorEqualizerEquiv_apply,
    AlgHom.coe_tensorEqualizer]
  induction z with
  | tmul s a => simp [Algebra.TensorProduct.congr_apply, Subalgebra.equivOfEq_apply]
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The isomorphism for flat scalars is the canonical map. -/
theorem coinvariantsScalarExtensionEquiv_apply [Module.Flat R S]
    (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    coinvariantsScalarExtensionEquiv R H A S z = coinvariantsScalarExtension R H A S z := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  exact Subtype.ext (by
    rw [coe_coinvariantsScalarExtensionEquiv, coe_coinvariantsScalarExtension])

/-- **Coinvariants commute with flat scalar extension**, as an equality of subalgebras of
`S ⊗ A`. -/
theorem baseChange_coinvariants [Module.Flat R S] :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (coinvariants R H A).baseChange S = coinvariants S (S ⊗[R] H) (S ⊗[R] A) := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  ext z
  rw [Subalgebra.baseChange, AlgHom.mem_range]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact coe_coinvariantsScalarExtension S x ▸ (coinvariantsScalarExtension R H A S x).property
  · obtain ⟨x, hx⟩ := (coinvariantsScalarExtensionEquiv R H A S).surjective ⟨z, hz⟩
    exact ⟨x, by rw [← coe_coinvariantsScalarExtensionEquiv, hx]⟩

end Ring

end TauCeti.ComoduleAlgebra
