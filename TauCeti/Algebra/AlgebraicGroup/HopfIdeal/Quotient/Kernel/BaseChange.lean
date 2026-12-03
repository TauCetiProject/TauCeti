/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange

/-!
# Base change of scheme-theoretic kernels

The coordinate ring of the kernel of an affine group-scheme morphism is the quotient by
the kernel Hopf ideal `K·f(H⁺)`. This file identifies it with the base change
`K ⊗[H] R`, where `K` is an `H`-algebra through `f` and `R` an `H`-algebra through the
counit: this is Milne's description of the kernel as the fiber of `Spec K → Spec H` over
the identity point, `O(ker) = O(G) ⊗_{O(G')} R`, over an arbitrary commutative base ring
and with no flatness hypotheses.

The identification is assembled from Mathlib's
`Algebra.TensorProduct.quotIdealMapEquivTensorQuot` (right exactness of the tensor
product) and the first isomorphism theorem for the counit
(`Ideal.quotientKerAlgEquivOfSurjective`); the two canonical algebra structures are
introduced with `letI` in the statement, as they are determined by `f` and the counit
rather than by instance search.

Two consequences of the identification are recorded here: the kernel coordinate ring is
finite over the base as soon as the coordinate morphism is finite, and faithfully flat over
the base as soon as the coordinate morphism is faithfully flat. Both are the corresponding
base-change stability results transported across the identification.

Formation of the kernel Hopf ideal also commutes with extension of the base ring, including
its infinitesimal structure.

## Main declarations

* `TauCeti.CommHopfAlgCat.quotientKernelHopfIdealAlgEquiv`: the `K`-algebra equivalence
  from the kernel coordinate ring to `K ⊗[H] R`.
* `TauCeti.CommHopfAlgCat.moduleFinite_quotient_kernelHopfIdeal`: the kernel coordinate
  ring is finite over the base.
* `TauCeti.CommHopfAlgCat.moduleFaithfullyFlat_quotient_kernelHopfIdeal`: the kernel coordinate
  ring is faithfully flat over the base.
* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal`: the kernel Hopf ideal commutes
  with scalar extension.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti

universe u v w

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}

/-- The coordinate ring of the kernel of an affine group-scheme morphism is the base
change of the identity point: `K ⧸ K·f(H⁺) ≃ₐ[K] K ⊗[H] R`, with `K` an `H`-algebra
through `f` and `R` an `H`-algebra through the counit. -/
noncomputable def quotientKernelHopfIdealAlgEquiv (f : H ⟶ K) :
    letI : Algebra ↥H ↥K := f.hom.toAlgHom.toAlgebra
    letI : Algebra ↥H R := (Bialgebra.counitAlgHom R ↥H).toAlgebra
    (↥K ⧸ (kernelHopfIdeal f).toIdeal) ≃ₐ[↥K] TensorProduct ↥H ↥K R := by
  letI : Algebra ↥H ↥K := f.hom.toAlgHom.toAlgebra
  letI : Algebra ↥H R := (Bialgebra.counitAlgHom R ↥H).toAlgebra
  refine AlgEquiv.trans (AlgEquiv.trans ?_
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot ↥K
      (HopfIdeal.augmentation R ↥H).toIdeal))
    (Algebra.TensorProduct.congr AlgEquiv.refl ?_)
  · -- The kernel Hopf ideal is the extension of the augmentation ideal along `f`,
    -- whose ring homomorphism is `algebraMap ↥H ↥K` for the `letI` structure.
    exact Ideal.quotientEquivAlgOfEq ↥K (by
      rw [kernelHopfIdeal_toIdeal]
      -- `algebraMap ↥H ↥K` for the `letI` structure is the ring homomorphism of
      -- `f.hom`; `rfl` performs that identification.
      rfl)
  · -- The counit quotient `H ⧸ H⁺ ≃ₐ[H] R`, by the first isomorphism theorem for the
    -- unique `H`-algebra map to `R`, whose kernel is the augmentation ideal.
    refine AlgEquiv.trans (Ideal.quotientEquivAlgOfEq ↥H ?_)
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId ↥H R) ?_)
    · rw [HopfIdeal.augmentation_toIdeal]
      -- `Algebra.ofId ↥H R` for the `letI` structure is the counit algebra map;
      -- `rfl` performs that identification.
      rfl
    · exact Bialgebra.counit_surjective

/-- The identification sends a quotient representative to its pure tensor against `1`. -/
@[simp]
lemma quotientKernelHopfIdealAlgEquiv_mk (f : H ⟶ K) (k : ↥K) :
    letI : Algebra ↥H ↥K := f.hom.toAlgHom.toAlgebra
    letI : Algebra ↥H R := (Bialgebra.counitAlgHom R ↥H).toAlgebra
    quotientKernelHopfIdealAlgEquiv f (Ideal.Quotient.mk (kernelHopfIdeal f).toIdeal k) =
      k ⊗ₜ[↥H] (1 : R) := by
  let : Algebra ↥H ↥K := f.hom.toAlgHom.toAlgebra
  let : Algebra ↥H R := (Bialgebra.counitAlgHom R ↥H).toAlgebra
  -- Apply the component equivalences' computation lemmas explicitly: the quotient
  -- transport fixes representatives, right exactness sends `mk k` to `k ⊗ₜ 1`, and the
  -- counit equivalence fixes `1`.
  simp only [quotientKernelHopfIdealAlgEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
    Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom, map_one,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]

/-- The inverse of the identification sends `k ⊗ₜ r` to the class of `r`-scaled `k`. -/
@[simp]
lemma quotientKernelHopfIdealAlgEquiv_symm_tmul (f : H ⟶ K) (k : ↥K) (r : R) :
    letI : Algebra ↥H ↥K := f.hom.toAlgHom.toAlgebra
    letI : Algebra ↥H R := (Bialgebra.counitAlgHom R ↥H).toAlgebra
    (quotientKernelHopfIdealAlgEquiv f).symm (k ⊗ₜ[↥H] r) =
      Ideal.Quotient.mk (kernelHopfIdeal f).toIdeal (algebraMap R ↥K r * k) := by
  let : Algebra ↥H ↥K := f.hom.toAlgHom.toAlgebra
  let : Algebra ↥H R := (Bialgebra.counitAlgHom R ↥H).toAlgebra
  -- The counit/algebra-map bridges needed to normalize `r` (retained per review): the
  -- two algebra maps of the `letI` structures are `f.hom` and the counit.
  have hr : (Algebra.ofId ↥H R) (algebraMap R ↥H r) = r := Bialgebra.counit_algebraMap r
  have hK : (algebraMap ↥H ↥K) (algebraMap R ↥H r) = algebraMap R ↥K r :=
    AlgHomClass.commutes f.hom.toAlgHom r
  -- Compute the inverse through the component equivalences' own inverse formulas.
  rw [show (r : R) = (Algebra.ofId ↥H R) (algebraMap R ↥H r) from hr.symm]
  simp only [quotientKernelHopfIdealAlgEquiv, AlgEquiv.symm_trans_apply,
    ← Algebra.TensorProduct.congr_symm, AlgEquiv.refl_symm,
    Algebra.TensorProduct.congr_apply, AlgEquiv.coe_refl,
    Algebra.TensorProduct.map_tmul, id_eq, Ideal.quotientEquivAlgOfEq_symm,
    AlgEquiv.coe_toAlgHom]
  rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply (f := Algebra.ofId ↥H R)
    Bialgebra.counit_surjective (algebraMap R ↥H r)]
  simp only [Ideal.quotientEquivAlgOfEq_mk,
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, hr]
  rw [Algebra.smul_def, hK]
  rfl

/-- The coordinate ring of the kernel is finite as a module over the base when the coordinate
map is finite. -/
theorem moduleFinite_quotient_kernelHopfIdeal {f : H ⟶ K} (hf : f.hom.toAlgHom.Finite) :
    Module.Finite R (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  let : Algebra ↥H ↥K := f.hom.toAlgHom.toAlgebra
  let : Algebra ↥H R := (Bialgebra.counitAlgHom R ↥H).toAlgebra
  let _ : Module.Finite ↥H ↥K := hf
  let _ : Module.Finite R (TensorProduct ↥H R ↥K) := inferInstance
  let _ : Module.Finite R (TensorProduct ↥H ↥K R) :=
    Module.Finite.equiv
      ((_root_.TensorProduct.comm ↥H R ↥K).restrictScalars R)
  exact Module.Finite.equiv
    ((quotientKernelHopfIdealAlgEquiv f).restrictScalars R).toLinearEquiv.symm

/-- The coordinate ring of the kernel is faithfully flat over the base when the coordinate
map is faithfully flat. -/
theorem moduleFaithfullyFlat_quotient_kernelHopfIdeal {f : H ⟶ K}
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    Module.FaithfullyFlat R (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  let : Algebra ↥H ↥K := f.hom.toAlgHom.toAlgebra
  let : Algebra ↥H R := (Bialgebra.counitAlgHom R ↥H).toAlgebra
  let _ : Module.FaithfullyFlat ↥H ↥K := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff]
    exact hf
  let _ : Module.FaithfullyFlat R (TensorProduct ↥H R ↥K) := inferInstance
  let _ : Module.FaithfullyFlat R (TensorProduct ↥H ↥K R) :=
    Module.FaithfullyFlat.of_linearEquiv R _
      ((_root_.TensorProduct.comm ↥H R ↥K).symm.restrictScalars R)
  exact Module.FaithfullyFlat.of_linearEquiv R _
    ((quotientKernelHopfIdealAlgEquiv f).restrictScalars R).toLinearEquiv

/-- Extending an ideal along an affine-group coordinate map commutes with base change. -/
theorem baseChangeHopfIdeal_map {S : Type w} [CommRing S] [Algebra R S]
    (f : H ⟶ K) (I : HopfIdeal R H) :
    baseChangeHopfIdeal (K := S) (I.map f.hom) =
      (baseChangeHopfIdeal (K := S) I).map (baseChangeMap (K := S) f).hom := by
  have hmap : ((Algebra.TensorProduct.includeRight : K →ₐ[R] S ⊗[R] K) :
      K →+* S ⊗[R] K).comp (f.hom : H →+* K) =
      ((baseChangeMap (K := S) f).hom :
        S ⊗[R] H →+* S ⊗[R] K).comp
          (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H) := by
    ext x
    exact (baseChangeMap_apply_tmul f 1 x).symm
  ext y
  rw [← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal, baseChangeHopfIdeal_toIdeal,
    HopfIdeal.map_toIdeal, HopfIdeal.map_toIdeal, baseChangeHopfIdeal_toIdeal,
    ← Ideal.map_coe (f := (Algebra.TensorProduct.includeRight : K →ₐ[R] S ⊗[R] K)),
    ← Ideal.map_coe (f := (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H)),
    Ideal.map_map, Ideal.map_map, hmap]

/-- Formation of the kernel Hopf ideal commutes with extension of the base ring. -/
@[simp]
theorem baseChangeHopfIdeal_kernelHopfIdeal {S : Type w} [CommRing S] [Algebra R S]
    (f : H ⟶ K) :
    baseChangeHopfIdeal (K := S) (kernelHopfIdeal f) =
      kernelHopfIdeal (baseChangeMap (K := S) f) := by
  rw [kernelHopfIdeal_def, baseChangeHopfIdeal_map, baseChangeHopfIdeal_augmentation,
    kernelHopfIdeal_def]

end CommHopfAlgCat

end TauCeti
