/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.RingTheory.TensorProduct.Basic

/-!
# Right comodule algebra laws

`IsRightComoduleAlgebra` expresses that a given `Comodule` coaction respects the algebra
structure on its domain and the tensor-product algebra structure on its codomain.
`isRightComoduleAlgebra_iff` characterizes these laws in terms of algebra homomorphisms.
`Comodule.trivial_coact_eq_includeLeft` identifies the trivial coaction with the left inclusion,
giving `Comodule.isRightComoduleAlgebra_trivial` and
`IsRightComoduleAlgebra.coactAlgHom_trivial`. The regular coaction of a bialgebra on itself is a
comodule-algebra coaction too (`Comodule.isRightComoduleAlgebra_regular`).

For algebras with coactions that need not respect the algebra structures, an algebra map that
intertwines the coactions is a morphism of comodules (`AlgHom.toComoduleHom`), and conversely
(`AlgHom.coact_apply_of_toLinearMap_eq`). A left ideal that is stable under the coaction is a
subcomodule (`Ideal.toSubcomodule`), and conversely an ideal that is a subcomodule is stable
(`TauCeti.Subcomodule.coact_mem_map_includeLeft_of_toSubmodule_eq`). The kernel of an algebra map
that intertwines the coactions is such an ideal if the inclusion of the range stays injective after
the tensor product with the coalgebra
(`AlgHom.coact_mem_map_includeLeft_ker_of_injective_rTensor`), for example if the coalgebra is flat
(`AlgHom.coact_mem_map_includeLeft_ker`).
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

section ComoduleHom

variable [Algebra R C] [Coalgebra R C] [Comodule R C A] {B : Type*} [Semiring B] [Algebra R B]
  [Comodule R C B]

/-- An algebra map that intertwines the coactions, as a morphism of comodules. The coactions need
not be multiplicative. -/
noncomputable def _root_.AlgHom.toComoduleHom (φ : A →ₐ[R] B)
    (hφ : ∀ a : A, Comodule.coact (R := R) (C := C) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R C) (Comodule.coact (R := R) (C := C) a)) :
    Comodule.Hom R C A B where
  toLinearMap := φ.toLinearMap
  map_coact := LinearMap.ext fun a ↦ by simp [hφ, Algebra.TensorProduct.map_apply_eq_map]

/-- The linear map of the comodule morphism of an algebra map is that of the algebra map. -/
@[simp]
theorem _root_.AlgHom.toComoduleHom_toLinearMap (φ : A →ₐ[R] B)
    (hφ : ∀ a : A, Comodule.coact (R := R) (C := C) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R C) (Comodule.coact (R := R) (C := C) a)) :
    (φ.toComoduleHom hφ).toLinearMap = φ.toLinearMap :=
  (rfl)

/-- The comodule morphism of an algebra map intertwining the coactions has the same values. -/
@[simp]
theorem _root_.AlgHom.toComoduleHom_apply (φ : A →ₐ[R] B)
    (hφ : ∀ a : A, Comodule.coact (R := R) (C := C) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R C) (Comodule.coact (R := R) (C := C) a))
    (a : A) : φ.toComoduleHom hφ a = φ a :=
  (rfl)

/-- If the linear map of a morphism of comodules is an algebra map `φ`, then `φ` intertwines the
coactions. This is the converse of `AlgHom.toComoduleHom`. -/
theorem _root_.AlgHom.coact_apply_of_toLinearMap_eq (φ : A →ₐ[R] B) {f : Comodule.Hom R C A B}
    (hf : f.toLinearMap = φ.toLinearMap) (a : A) :
    Comodule.coact (R := R) (C := C) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R C) (Comodule.coact (R := R) (C := C) a) := by
  simpa [Algebra.TensorProduct.map_apply_eq_map, LinearMap.rTensor_def] using
    f.coact_apply_of_toLinearMap_eq hf a

end ComoduleHom

section Ideal

variable [Algebra R C] [Coalgebra R C] [Comodule R C A]

/-- A coaction-stable left ideal as a subcomodule: an ideal `I` whose image under the coaction lies
in the ideal it generates in `A ⊗[R] C`. The coaction need not be multiplicative. When `R`, `C` and
`A` are commutative rings, `C` is a bialgebra and `A` is a comodule algebra, this says that the
closed subscheme that `I` cuts out is stable under the action. The body is exposed because the
quotient by this subcomodule is the ideal quotient `A ⧸ I` by definition, which
`TauCeti.ComoduleAlgebra.quotient` uses. -/
@[expose] noncomputable def _root_.Ideal.toSubcomodule (I : Ideal A)
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := C) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] C)) :
    Subcomodule R C A where
  carrier := I.restrictScalars R
  coact_mem' a ha := by
    rw [← LinearMap.rTensor_def, ← Ideal.map_includeLeft_eq]
    simpa only [Algebra.TensorProduct.toRingHom_includeLeft, Submodule.restrictScalars_mem] using
      hI a ha

/-- The underlying submodule of the subcomodule of a coaction-stable ideal is that of the ideal. -/
@[simp]
theorem _root_.Ideal.toSubcomodule_toSubmodule {I : Ideal A} {hI} :
    (I.toSubcomodule (R := R) (C := C) hI).toSubmodule = I.restrictScalars R :=
  (rfl)

/-- Membership in the subcomodule of a coaction-stable ideal is membership in the ideal. -/
@[simp]
theorem _root_.Ideal.mem_toSubcomodule {I : Ideal A} {hI} {a : A} :
    a ∈ I.toSubcomodule (R := R) (C := C) hI ↔ a ∈ I :=
  Iff.rfl

/-- An ideal whose underlying submodule is a subcomodule is stable under the coaction. The coaction
need not be multiplicative. -/
theorem Subcomodule.coact_mem_map_includeLeft_of_toSubmodule_eq
    (N : Subcomodule R C A) {I : Ideal A} (h : N.toSubmodule = I.restrictScalars R) {a : A}
    (ha : a ∈ I) :
    Comodule.coact (R := R) (C := C) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] C) := by
  have ha' := N.coact_mem (m := a) (by rwa [← Subcomodule.mem_toSubmodule, h])
  rw [Algebra.TensorProduct.toRingHom_includeLeft]
  rwa [← Subcomodule.toSubmodule_carrier, h, ← LinearMap.rTensor_def, ← Ideal.map_includeLeft_eq,
    Submodule.restrictScalars_mem] at ha'

end Ideal

/-- **The kernel of an equivariant algebra map `f : A → B` is a stable ideal**, if the inclusion of
the range of `f` into `B` stays injective after the tensor product with `C`. This holds if `C` is
flat (`AlgHom.coact_mem_map_includeLeft_ker`), and, for commutative `B`, if `B` is faithfully flat
over the range (`Subalgebra.isPure_val_of_faithfullyFlat`). The coactions need not be
multiplicative. -/
theorem _root_.AlgHom.coact_mem_map_includeLeft_ker_of_injective_rTensor {R C A B : Type*}
    [CommRing R] [Semiring C] [Algebra R C] [Coalgebra R C] [Semiring A] [Algebra R A]
    [Comodule R C A] [Semiring B] [Algebra R B] [Comodule R C B] (f : A →ₐ[R] B)
    (hinj : Function.Injective (f.range.val.toLinearMap.rTensor C))
    (hf : ∀ a : A, Comodule.coact (R := R) (C := C) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id R C) (Comodule.coact (R := R) (C := C) a))
    {a : A} (ha : a ∈ RingHom.ker (f : A →+* B)) :
    Comodule.coact (R := R) (C := C) a ∈
      (RingHom.ker (f : A →+* B)).map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] C) := by
  -- `Algebra.TensorProduct.rTensor_ker` is stated for rings. Algebras over the ring `R` are rings,
  -- with the given semiring structures.
  let : Ring A := Algebra.semiringToRing R
  let : Ring B := Algebra.semiringToRing R
  let : Ring C := Algebra.semiringToRing R
  have hcomp : f.range.val.toLinearMap.rTensor C ∘ₗ
      (Algebra.TensorProduct.map f.rangeRestrict (AlgHom.id R C)).toLinearMap =
        (Algebra.TensorProduct.map f (AlgHom.id R C)).toLinearMap := by
    ext
    simp
  have hker : Algebra.TensorProduct.map f.rangeRestrict (AlgHom.id R C)
      (Comodule.coact (R := R) (C := C) a) = 0 := by
    have ha' : f a = 0 := RingHom.mem_ker.mp ha
    refine hinj ((LinearMap.congr_fun hcomp _).trans ?_)
    rw [AlgHom.toLinearMap_apply, ← hf, ha', map_zero, map_zero]
  have h := Algebra.TensorProduct.rTensor_ker (R := R) (C := C) f.rangeRestrict
    f.rangeRestrict_surjective
  rw [AlgHom.ker_rangeRestrict] at h
  exact h.le (RingHom.mem_ker.mpr hker)

/-- **The kernel of an equivariant algebra map is a stable ideal**, if `C` is flat over the
commutative ring `R`. The coactions need not be multiplicative. -/
theorem _root_.AlgHom.coact_mem_map_includeLeft_ker {R C A B : Type*} [CommRing R] [Semiring C]
    [Algebra R C] [Coalgebra R C] [Module.Flat R C] [Semiring A] [Algebra R A] [Comodule R C A]
    [Semiring B] [Algebra R B] [Comodule R C B] (f : A →ₐ[R] B)
    (hf : ∀ a : A, Comodule.coact (R := R) (C := C) (f a) =
      Algebra.TensorProduct.map f (AlgHom.id R C) (Comodule.coact (R := R) (C := C) a))
    {a : A} (ha : a ∈ RingHom.ker (f : A →+* B)) :
    Comodule.coact (R := R) (C := C) a ∈
      (RingHom.ker (f : A →+* B)).map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] C) :=
  f.coact_mem_map_includeLeft_ker_of_injective_rTensor
    (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective) hf ha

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
