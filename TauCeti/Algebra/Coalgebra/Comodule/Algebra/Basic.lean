/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-!
# Right comodule algebra laws

`IsRightComoduleAlgebra` expresses that a given `Comodule` coaction respects the algebra
structure on its domain and the tensor-product algebra structure on its codomain.
`isRightComoduleAlgebra_iff` characterizes these laws in terms of algebra homomorphisms.
`Comodule.trivial_coact_eq_includeLeft` identifies the trivial coaction with the left inclusion,
giving `Comodule.isRightComoduleAlgebra_trivial` and
`IsRightComoduleAlgebra.coactAlgHom_trivial`. The regular coaction of a bialgebra on itself is a
comodule-algebra coaction too (`Comodule.isRightComoduleAlgebra_regular`).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R C A : Type*} [CommSemiring R] [Semiring C] [Semiring A] [Algebra R A]

/-- A fixed right coaction `ρ : Comodule R C A` preserves the unit and multiplication
of the `R`-algebra `A`, with products computed in `A ⊗[R] C`. The algebra and coalgebra
structures on `C` need not form a bialgebra to state these laws. -/
structure IsRightComoduleAlgebra [Algebra R C] [Coalgebra R C] (ρ : Comodule R C A) : Prop where
  /-- The coaction takes the unit to the unit of the tensor-product algebra. -/
  coact_one : ρ.coact 1 = 1
  /-- The coaction preserves products in the tensor-product algebra. -/
  coact_mul (a b : A) : ρ.coact (a * b) = ρ.coact a * ρ.coact b

section

variable [Algebra R C] [Coalgebra R C] {ρ : Comodule R C A}

/-- The algebra homomorphism associated to a unital and multiplicative right coaction. -/
def IsRightComoduleAlgebra.coactAlgHom (h : IsRightComoduleAlgebra ρ) : A →ₐ[R] A ⊗[R] C :=
  AlgHom.ofLinearMap ρ.coact h.coact_one h.coact_mul

/-- The underlying linear map of the coaction algebra homomorphism is the given coaction. -/
@[simp]
theorem IsRightComoduleAlgebra.toLinearMap_coactAlgHom (h : IsRightComoduleAlgebra ρ) :
    h.coactAlgHom.toLinearMap = ρ.coact :=
  AlgHom.toLinearMap_ofLinearMap ρ.coact h.coact_one h.coact_mul

/-- The algebra homomorphism of a right comodule algebra acts by the given coaction. -/
@[simp]
theorem IsRightComoduleAlgebra.coactAlgHom_apply (h : IsRightComoduleAlgebra ρ) (a : A) :
    h.coactAlgHom a = ρ.coact a :=
  LinearMap.congr_fun h.toLinearMap_coactAlgHom a

/-- A right coaction is unital and multiplicative if it is the underlying linear map of an
algebra homomorphism. -/
theorem IsRightComoduleAlgebra.of_toLinearMap_eq_coact {f : A →ₐ[R] A ⊗[R] C}
    (hf : f.toLinearMap = ρ.coact) : IsRightComoduleAlgebra ρ :=
  ⟨hf ▸ map_one f, fun a b ↦ hf ▸ map_mul f a b⟩

-- Not @[simp]: keep the predicate rather than expanding it to an existential equality of maps.
/-- A fixed right coaction is unital and multiplicative exactly when it is the underlying linear
map of an algebra homomorphism. -/
theorem isRightComoduleAlgebra_iff :
    IsRightComoduleAlgebra ρ ↔ ∃ f : A →ₐ[R] A ⊗[R] C, f.toLinearMap = ρ.coact :=
  ⟨fun h ↦ ⟨h.coactAlgHom, h.toLinearMap_coactAlgHom⟩,
    fun ⟨_, hf⟩ ↦ IsRightComoduleAlgebra.of_toLinearMap_eq_coact hf⟩

end

/-- On an `R`-algebra, the trivial right coaction of an `R`-bialgebra is the underlying
linear map of the left tensor-product inclusion. -/
theorem Comodule.trivial_coact_eq_includeLeft [Bialgebra R C] :
    (Comodule.trivial (R := R) (C := C) (M := A)).coact =
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] C).toLinearMap := by
  ext a
  simp only [Comodule.trivial_coact_apply, AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.includeLeft_apply]

/-- Over an `R`-bialgebra `C`, the trivial right coaction on an `R`-algebra `A` is unital
and multiplicative. -/
theorem Comodule.isRightComoduleAlgebra_trivial [Bialgebra R C] :
    IsRightComoduleAlgebra (Comodule.trivial (R := R) (C := C) (M := A)) :=
  IsRightComoduleAlgebra.of_toLinearMap_eq_coact Comodule.trivial_coact_eq_includeLeft.symm

/-- Over an `R`-bialgebra `C`, the regular right coaction of `C` on itself, given by the
comultiplication, is unital and multiplicative. -/
theorem Comodule.isRightComoduleAlgebra_regular [Bialgebra R C] :
    IsRightComoduleAlgebra (Comodule.instSelf R C) :=
  IsRightComoduleAlgebra.of_toLinearMap_eq_coact
    (Bialgebra.toLinearMap_comulAlgHom.trans Comodule.instSelf_coact.symm)

/-- The algebra homomorphism associated to the trivial right coaction is the left inclusion. -/
@[simp]
theorem IsRightComoduleAlgebra.coactAlgHom_trivial [Bialgebra R C]
    (h : IsRightComoduleAlgebra (Comodule.trivial (R := R) (C := C) (M := A))) :
    h.coactAlgHom = Algebra.TensorProduct.includeLeft := by
  apply AlgHom.toLinearMap_injective
  rw [IsRightComoduleAlgebra.toLinearMap_coactAlgHom]
  exact Comodule.trivial_coact_eq_includeLeft

end TauCeti

open TauCeti

namespace AlgHom

/-- The composite of two algebra maps intertwining the coactions also intertwines them. -/
public theorem coact_comp {R : Type*} [CommSemiring R] {H : Type*} [Semiring H] [Algebra R H]
    [Coalgebra R H]
    {A B C : Type*} [Semiring A] [Algebra R A] [Comodule R H A]
    [Semiring B] [Algebra R B] [Comodule R H B]
    [Semiring C] [Algebra R C] [Comodule R H C]
    (φ : A →ₐ[R] B)
    (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    (ψ : B →ₐ[R] C)
    (hψ : ∀ b : B, Comodule.coact (R := R) (C := H) (ψ b) =
      Algebra.TensorProduct.map ψ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) b)) :
    ∀ a : A, Comodule.coact (R := R) (C := H) ((ψ.comp φ) a) =
      Algebra.TensorProduct.map (ψ.comp φ) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a) := by
  intro a
  rw [AlgHom.comp_apply, hψ, hφ]
  have e := Algebra.TensorProduct.map_comp ψ φ (AlgHom.id R H) (AlgHom.id R H)
  rw [AlgHom.id_comp] at e
  rw [e, AlgHom.comp_apply]

end AlgHom
