/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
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
from the quotient by a subcomodule.

The kernel of an equivariant algebra map is such an ideal if `H` is flat
(`TauCeti.ComoduleAlgebra.coact_mem_map_includeLeft_ker`).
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

end Quotient

section Kernel

variable {R H A B : Type*} [CommRing R] [Ring H] [Bialgebra R H] [Module.Flat R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A] [Ring B] [Algebra R B] [Comodule R H B]

/-- **The kernel of an equivariant algebra map is a stable ideal**, for a flat bialgebra `H` over a
commutative ring. -/
theorem coact_mem_map_includeLeft_ker (f : A →ₐ[R] B)
    (hf : ∀ a : A, Comodule.coact (R := R) (C := H) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    {a : A} (ha : a ∈ RingHom.ker (f : A →+* B)) :
    Comodule.coact (R := R) (C := H) a ∈
      (RingHom.ker (f : A →+* B)).map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  let g : Comodule.Hom R H A B :=
    { f.toLinearMap with map_coact := LinearMap.ext fun a ↦ (hf a).symm }
  have hg : (Comodule.Hom.ker g).toSubmodule = (RingHom.ker (f : A →+* B)).restrictScalars R := by
    rw [Comodule.Hom.ker_toSubmodule]
    ext b
    simp [g]
  have h := (Comodule.Hom.ker g).coact_mem' (m := a) (Comodule.Hom.mem_ker.2 ha)
  have h' := Ideal.map_includeLeft_eq (R := R) (B := H) (RingHom.ker (f : A →+* B))
  rw [← hg] at h'
  exact h'.ge h

end Kernel

end TauCeti.ComoduleAlgebra
