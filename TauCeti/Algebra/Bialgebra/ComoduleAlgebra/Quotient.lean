/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# Quotients of comodule algebras

The quotient by a coaction-stable two-sided ideal inherits a comodule algebra structure, on the
ordinary ideal quotient. Its coaction is characterized on quotient classes by applying
the quotient map to the first tensor factor. The underlying comodule and its laws come
from the quotient by a subcomodule. An equivariant algebra map that vanishes on the ideal descends
to an equivariant map on the quotient (`TauCeti.ComoduleAlgebra.coact_liftₐ`).

If `H` is flat, the kernel of an equivariant algebra map is such an ideal
(`TauCeti.ComoduleAlgebra.coact_mem_map_includeLeft_ker`), and so is the annihilator of an invariant
element (`TauCeti.ComoduleAlgebra.coact_mem_map_includeLeft_colon_singleton`).
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

section Quotient

variable {R H A : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The comodule algebra structure on the quotient by a coaction-stable two-sided ideal. -/
@[implicit_reducible]
noncomputable def quotient (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) :
    ComoduleAlgebra R H (A ⧸ I) := by
  let N : Subcomodule R H A := idealSubcomodule I hI
  letI : Comodule R H (A ⧸ I) := Subcomodule.instComoduleQuotient N
  have hcoact (a : A) :
      Comodule.coact (R := R) (C := H) (Ideal.Quotient.mk I a) =
        Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (AlgHom.id R H)
          (Comodule.coact (R := R) (C := H) a) := by
    rw [Algebra.TensorProduct.map_apply_eq_map]
    exact N.quotientCoact_mk a
  exact
    { coact_one := by
        rw [← map_one (Ideal.Quotient.mk I), hcoact, coact_one, map_one]
      coact_mul := by
        intro a b
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [← map_mul, hcoact, coact_mul, map_mul, hcoact, hcoact] }

/-- The quotient coaction applies the quotient map to the first tensor factor. -/
@[simp]
theorem quotient_coact_mk (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) (a : A) :
    letI := quotient I hI
    Comodule.coact (R := R) (C := H) (Ideal.Quotient.mk I a) =
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a) := by
  rw [Algebra.TensorProduct.map_apply_eq_map]
  exact Subcomodule.quotientCoact_mk _ a

/-- The quotient map intertwines the original and quotient algebra coactions. -/
@[simp]
theorem quotient_coactAlgHom_comp_mk (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) :
    letI := quotient I hI
    (coactAlgHom R H (A ⧸ I)).comp (Ideal.Quotient.mkₐ R I) =
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (AlgHom.id R H)).comp
        (coactAlgHom R H A) := by
  ext a
  simp only [AlgHom.comp_apply, coactAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    quotient_coact_mk]

/-- An equivariant algebra map that vanishes on a stable ideal `I` descends to an equivariant
algebra map on the quotient by `I`. -/
theorem coact_liftₐ (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H))
    {B : Type*} [Semiring B] [Algebra R B] [Comodule R H B] (f : A →ₐ[R] B)
    (hf : ∀ a : A, Comodule.coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    (h : ∀ a ∈ I, f a = 0) (x : A ⧸ I) :
    letI := quotient I hI
    Comodule.coact (R := R) (C := H) (Ideal.Quotient.liftₐ I f h x) =
      Algebra.TensorProduct.map (Ideal.Quotient.liftₐ I f h) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotient_coact_mk, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp,
    Ideal.Quotient.liftₐ_comp, ← hf, ← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp]

end Quotient

section Kernel

variable {R H A : Type*} [CommRing R] [Semiring H] [Bialgebra R H]

/-- An ideal whose underlying submodule is a subcomodule is stable under the coaction. This is the
converse of `TauCeti.ComoduleAlgebra.idealSubcomodule`. -/
theorem coact_mem_map_includeLeft_of_toSubmodule_eq [Ring A] [Algebra R A] [ComoduleAlgebra R H A]
    (N : Subcomodule R H A) {I : Ideal A} (h : N.toSubmodule = I.restrictScalars R) {a : A}
    (ha : a ∈ I) :
    Comodule.coact (R := R) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  have ha' := N.coact_mem (m := a) (by rwa [← Subcomodule.mem_toSubmodule, h])
  rw [← Subcomodule.toSubmodule_carrier, h] at ha'
  exact (Ideal.map_includeLeft_eq I).ge ha'

variable [Module.Flat R H]

/-- **The kernel of an equivariant algebra map is a stable ideal**, for a flat bialgebra `H` over a
commutative ring. -/
theorem coact_mem_map_includeLeft_ker [Ring A] [Algebra R A] [ComoduleAlgebra R H A] {B : Type*}
    [Ring B] [Algebra R B] [Comodule R H B] (f : A →ₐ[R] B)
    (hf : ∀ a : A, Comodule.coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    {a : A} (ha : a ∈ RingHom.ker (f : A →+* B)) :
    Comodule.coact (R := R) (C := H) a ∈
      (RingHom.ker (f : A →+* B)).map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  let g : Comodule.Hom R H A B :=
    { f.toLinearMap with map_coact := LinearMap.ext fun a ↦ (hf a).symm }
  refine coact_mem_map_includeLeft_of_toSubmodule_eq (Comodule.Hom.ker g) ?_ ha
  rw [Comodule.Hom.ker_toSubmodule]
  ext b
  simp [g]

/-- **The annihilator of an invariant element is a stable ideal**, for a flat bialgebra `H` over a
commutative ring. -/
theorem coact_mem_map_includeLeft_colon_singleton [CommRing A] [Algebra R A]
    [ComoduleAlgebra R H A] {f : A} (hf : f ∈ coinvariants R H A) {a : A}
    (ha : a ∈ (⊥ : Ideal A).colon {f}) :
    Comodule.coact (R := R) (C := H) a ∈
      ((⊥ : Ideal A).colon {f}).map
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  refine coact_mem_map_includeLeft_of_toSubmodule_eq (Comodule.Hom.ker (mulLeftHom f hf)) ?_ ha
  ext b
  rw [Subcomodule.mem_toSubmodule, Comodule.Hom.mem_ker, mulLeftHom_apply,
    Submodule.restrictScalars_mem, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm,
    Submodule.mem_bot]

end Kernel

end TauCeti.ComoduleAlgebra
