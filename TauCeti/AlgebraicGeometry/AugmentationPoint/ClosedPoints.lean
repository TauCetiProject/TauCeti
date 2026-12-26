/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Topology.JacobsonSpace
import Mathlib.RingTheory.FiniteStability
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct

/-!
# Closed points of an affine scheme over an algebraically closed field

For a finite-type algebra over an algebraically closed field, the closed points of its
spectrum are exactly the kernels of algebra homomorphisms to the base field. This affine
form of the weak Nullstellensatz connects the augmentation-point API to closed-point
arguments on schemes. It includes nonreduced algebras. In particular, every nonzero finite-type
algebra over an algebraically closed field has a rational point
(`TauCeti.nonempty_algHom_of_isAlgClosed`). The images of the spectra of two finite-type algebras in
the spectrum of an algebra `A` meet if and only if they have a common rational point, also when `A`
is of infinite type (`PrimeSpectrum.disjoint_range_comap_iff_forall_comp_ne`).

The construction uses Zariski's lemma `finite_of_finite_type_of_isJacobsonRing` and
`IsAlgClosed.algebraMap_bijective_of_isIntegral`.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Chapter 4.
-/

public section

open TopologicalSpace
open scoped TensorProduct

namespace AlgHom

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- The spectrum point defined by a base-field-valued algebra homomorphism is closed,
without a finite-type assumption. -/
@[simp]
theorem isClosed_singleton_kernelPoint (f : A →ₐ[k] k) :
    IsClosed ({kernelPoint f} :
      Set (AlgebraicGeometry.Spec (.of A))) := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal
    (kernelPoint f)).mpr
  rw [kernelPoint_asIdeal]
  exact RingHom.ker_isMaximal_of_surjective _
    (fun r ↦ ⟨algebraMap k A r, f.commutes r⟩)

end AlgHom

namespace PrimeSpectrum

variable {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- Every closed point of a finite-type algebra over an algebraically closed field is the
kernel point of a base-field-valued algebra homomorphism. -/
theorem exists_kernelPoint_eq_of_isClosed (x : PrimeSpectrum A) (hx : IsClosed {x}) :
    ∃ f : A →ₐ[k] k, AlgHom.kernelPoint f = x := by
  let : x.asIdeal.IsMaximal := x.isClosed_singleton_iff_isMaximal.mp hx
  let : Field (A ⧸ x.asIdeal) := Ideal.Quotient.field x.asIdeal
  let : Module.Finite k (A ⧸ x.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing k (A ⧸ x.asIdeal)
  let e : k ≃ₐ[k] A ⧸ x.asIdeal := AlgEquiv.ofBijective (Algebra.ofId k _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k x.asIdeal), ?_⟩
  apply PrimeSpectrum.ext
  rw [AlgHom.kernelPoint_asIdeal, AlgHom.comp_toRingHom,
    RingHom.ker_comp_of_injective _ e.symm.injective,
    Ideal.Quotient.mkₐ_ker]

end PrimeSpectrum

namespace TauCeti

variable {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- Rational augmentation points are exactly the closed points of a finite-type affine
scheme over an algebraically closed field. -/
theorem range_kernelPoint_eq_closedPoints :
    Set.range (AlgHom.kernelPoint (k := k) (H := A)) =
      closedPoints (AlgebraicGeometry.Spec (.of A)) := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    exact f.isClosed_singleton_kernelPoint
  · exact PrimeSpectrum.exists_kernelPoint_eq_of_isClosed x

/-- **Weak Nullstellensatz.** A nonzero finite-type algebra over an algebraically closed field has
an algebra homomorphism to the base field: a rational point of its spectrum. -/
theorem nonempty_algHom_of_isAlgClosed [Nontrivial A] : Nonempty (A →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  obtain ⟨f, -⟩ := PrimeSpectrum.exists_kernelPoint_eq_of_isClosed (k := k) ⟨m, hm.isPrime⟩
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hm)
  exact ⟨f⟩

/-- **Disjoint images are tested on rational points.** Let `B` and `C` be finite-type algebras over
an algebraically closed field `k`, and let `f : A → B` and `g : A → C` be homomorphisms of
`k`-algebras. The images of `Spec B` and `Spec C` in `Spec A` are disjoint if and only if no
rational point of `Spec B` has the same image as a rational point of `Spec C`. The algebra `A` can
be of infinite type. -/
theorem _root_.PrimeSpectrum.disjoint_range_comap_iff_forall_comp_ne {A B C : Type*}
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [CommRing C] [Algebra k C]
    [Algebra.FiniteType k C] (f : A →ₐ[k] B) (g : A →ₐ[k] C) :
    Disjoint (Set.range (PrimeSpectrum.comap (f : A →+* B)))
        (Set.range (PrimeSpectrum.comap (g : A →+* C))) ↔
      ∀ (φ : B →ₐ[k] k) (ψ : C →ₐ[k] k), φ.comp f ≠ ψ.comp g := by
  refine ⟨fun h φ ψ hφ ↦ Set.disjoint_left.1 h ⟨AlgHom.kernelPoint φ, AlgHom.comap_kernelPoint φ f⟩
    ⟨AlgHom.kernelPoint ψ, (AlgHom.comap_kernelPoint ψ g).trans (by rw [hφ])⟩, fun h ↦ ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ hy
  algebraize [(f : A →+* B), (g : A →+* C)]
  have : IsScalarTower k A B := .of_algHom f
  have : IsScalarTower k A C := .of_algHom g
  -- A common point of the images gives a point of `B ⊗[A] C`, which is of finite type over `k`.
  obtain ⟨z, -⟩ : y ∈ Set.range (PrimeSpectrum.comap (algebraMap B (B ⊗[A] C))) := by
    rw [PrimeSpectrum.range_comap_algebraMap_tensorProduct]
    exact hy
  have : Nontrivial (B ⊗[A] C) := z.nontrivial
  have : Algebra.FiniteType A C := .of_restrictScalars_finiteType k A C
  have : Algebra.FiniteType k (B ⊗[A] C) := .trans (S := B) inferInstance inferInstance
  obtain ⟨χ⟩ := nonempty_algHom_of_isAlgClosed (k := k) (A := B ⊗[A] C)
  refine h (χ.comp (Algebra.TensorProduct.includeLeft (S := k)))
    (χ.comp ((Algebra.TensorProduct.includeRight (R := A) (A := B)).restrictScalars k))
    (AlgHom.ext fun a ↦ congrArg χ ?_)
  exact Algebra.TensorProduct.tmul_one_eq_one_tmul a

end TauCeti
