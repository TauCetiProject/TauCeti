/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-!
# The Lie algebra of a representation kernel

For a finite free representation of an affine group, the differential of its coordinate
morphism is the differentiated comodule action. Consequently the Lie algebra of its
scheme-theoretic kernel consists exactly of the tangent vectors acting by zero. In particular
the differential of a faithful representation over a field is injective
(`TauCeti.Comodule.IsFaithful.differential_injective`). If the Lie algebra is finite-dimensional and
the differential of a representation is injective, it is already injective on a finite-dimensional
subrepresentation (`TauCeti.Comodule.exists_finite_subcomodule_differential_injective`).

The statements work over an arbitrary commutative base ring. A basis describes the coordinate
morphism to the general linear group; the vanishing criterion is intrinsic to the comodule.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 10.

The proof combines `Derivation.apply_matrixCoefficient`, the tangent-matrix equivalence for
the general linear group, and `TauCeti.CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal`.
-/

public section

namespace Derivation

open TauCeti TauCeti.Comodule

universe u v w

section Matrix

variable {R : Type u} {H : Type v} {M : Type w}
variable [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M] {n : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In a finite basis, differentiating the coordinate morphism of a representation gives
the matrix of the differentiated comodule action. -/
theorem tangentMatrix_comp_coordinateBialgHom
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (b : Module.Basis (Fin n) R M) :
    GeneralLinear.tangentMatrix n (derivationComp (coordinateBialgHom (H := H) b) d) =
      LinearMap.toMatrix b b (differential (R := R) (H := H) (M := M) d) := by
  ext i j
  rw [GeneralLinear.tangentMatrix_apply, algEquivSelf_derivationComp_apply,
    LinearMap.toMatrix_apply]
  erw [coordinateBialgHom_X, coefficientMatrix_apply]
  exact d.apply_matrixCoefficient (b.coord i) (b j)

end Matrix

section Kernel

variable {R H : Type u} {M : Type w}
variable [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M] {n : ℕ}

/-- A tangent vector lies in the Lie algebra of a representation's scheme-theoretic kernel
exactly when its differentiated action is zero. -/
@[simp↓]
theorem mem_lieSubalgebra_kernel_coordinateBialgHom_iff
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (b : Module.Basis (Fin n) R M) :
    d ∈ (CommHopfAlgCat.kernelHopfIdeal
      (CommHopfAlgCat.ofHom (coordinateBialgHom (H := H) b))).lieSubalgebra (B := R) ↔
      differential (R := R) (H := H) (M := M) d = 0 := by
  rw [CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal,
    LieIdeal.mem_toLieSubalgebra, LieHom.mem_ker, derivationCompLieHom_apply]
  rw [← (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := R) n).map_eq_zero_iff,
    GeneralLinear.tangentLinearEquivMatrix_apply,
    CommHopfAlgCat.hom_ofHom, tangentMatrix_comp_coordinateBialgHom]
  exact (LinearMap.toMatrix b b).map_eq_zero_iff

end Kernel

end Derivation

namespace TauCeti.Comodule

universe u

variable {k H V : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [Comodule k H V]

/-- **The differential of a faithful representation is injective.** -/
theorem IsFaithful.differential_injective (hV : IsFaithful (k := k) (H := H) (V := V)) :
    Function.Injective (differential (R := k) (H := H) (M := V)) := by
  have := hV.finite
  let b := Module.finBasis k V
  refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_
  refine (injective_iff_map_eq_zero _).mp (derivationCompLieHom_injective_of_surjective _
    ((coordinateBialgHom_surjective_iff_isFaithful b).mpr hV)) d ?_
  rwa [← Derivation.mem_lieSubalgebra_kernel_coordinateBialgHom_iff d b,
    CommHopfAlgCat.lieSubalgebra_kernelHopfIdeal, LieIdeal.mem_toLieSubalgebra,
    LieHom.mem_ker] at hd

section FiniteSubcomodule

variable {k : Type*} {H V : Type*} [Field k] [CommRing H] [Bialgebra k H] [AddCommGroup V]
  [Module k V] [Comodule k H V]
  [FiniteDimensional k (Derivation k H (Bialgebra.CounitAlgebra k H k))]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If the Lie algebra is finite-dimensional and the differential of a representation is injective,
then the differential of some finite-dimensional subrepresentation is injective. The Lie algebra has
to be finite-dimensional, because it embeds into the endomorphisms of the subrepresentation. -/
theorem exists_finite_subcomodule_differential_injective
    (hV : Function.Injective (differential (R := k) (H := H) (M := V))) :
    ∃ N : Subcomodule k H V, Module.Finite k N.toSubmodule ∧
      Function.Injective (differential (R := k) (H := H) (M := N)) := by
  -- Among the finite-dimensional subcomodules, take one with the smallest kernel.
  let S : Set (Submodule k (Derivation k H (Bialgebra.CounitAlgebra k H k))) :=
    {P | ∃ N : Subcomodule k H V, Module.Finite k N.toSubmodule ∧
      (differential (R := k) (H := H) (M := N)).toLinearMap.ker = P}
  obtain ⟨_, ⟨N, hN, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal S
    (let ⟨N, hN, _⟩ := Subcomodule.exists_finite_subcomodule_of_setFinite (R := k) (C := H)
      (Set.finite_empty (α := V)); ⟨_, N, hN, rfl⟩)
  refine ⟨N, hN, (injective_iff_map_eq_zero _).2 fun d hd ↦ (injective_iff_map_eq_zero _).1 hV d <|
    LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨N', hN', hle⟩ := Subcomodule.exists_finite_subcomodule_of_fg (R := k) (C := H)
    (N.toSubmodule ⊔ k ∙ v) ((Module.Finite.iff_fg.1 hN).sup (Submodule.fg_span_singleton v))
  have happ (P : Subcomodule k H V) (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) (x : P) :
      (differential (R := k) (H := H) (M := P) d x : V) =
        differential (R := k) (H := H) (M := V) d x := by
    simpa only [Subcomodule.subtype_apply] using P.subtype.map_differential d x
  have hker : (differential (R := k) (H := H) (M := N')).toLinearMap.ker ≤
      (differential (R := k) (H := H) (M := N)).toLinearMap.ker := fun d hd ↦
    LinearMap.ext fun x ↦ Subtype.ext <| (happ N d x).trans <|
      (happ N' d ⟨x, hle (Submodule.mem_sup_left x.property)⟩).symm.trans
        (congrArg Subtype.val (LinearMap.congr_fun hd _))
  have hd' : d ∈ (differential (R := k) (H := H) (M := N')).toLinearMap.ker :=
    eq_of_le_of_not_lt hker (hmin _ ⟨N', hN', rfl⟩) ▸ hd
  exact (happ N' d ⟨v, hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))⟩).symm
    |>.trans (congrArg Subtype.val (LinearMap.congr_fun hd' _))

end FiniteSubcomodule

end TauCeti.Comodule
