/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ContravariantDual
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Simple
import TauCeti.Algebra.Coalgebra.Subcomodule.Dual

/-!
# Simple representations of `GLₙ` are contravariantly self-dual

Let `k` be a field. The contravariant dual `TauCeti.GeneralLinear.contravariantDual` of a
finite-dimensional representation `M` of `GLₙ` is the dual space with the action
`(g · φ)(m) = φ(gᵀ m)`. A morphism of representations from `M` to its contravariant dual is the
same thing as a *contravariant form* on `M`: a bilinear form with `(g v, w) = (v, gᵀ w)`.

This file shows that a simple representation `L` of `GLₙ` is isomorphic to its contravariant
dual. The contravariant dual of `L` is simple, because transposition is an anti-automorphism of
`GLₙ`, and it has the same weights for the diagonal torus as `L`, because transposition fixes
the diagonal torus pointwise. So it has the same highest weight as `L`, and a simple
representation of `GLₙ` is determined up to isomorphism by its highest weight. The ordinary dual
of `L`, by contrast, has the inverse weights, and is in general not isomorphic to `L`.

Equivalently, `L` carries a nondegenerate contravariant form. As the weight space of the highest
weight is a line, this form is unique up to a scalar and it is symmetric, and it is determined by
its value at a highest weight vector paired with itself. The field need not be algebraically
closed.

A simple representation is finite-dimensional (`TauCeti.Comodule.finite_of_isSimpleOrder`); the
statements below take finite-dimensionality as a hypothesis because it is needed to form the
contravariant dual.

## Main results

* `TauCeti.GeneralLinear.isSimpleOrder_contravariantDual_iff`: the contravariant dual of a
  finite-dimensional representation of `GLₙ` is simple if and only if the representation is.
* `TauCeti.GeneralLinear.highestWeight_contravariantDual`: the contravariant dual of a simple
  representation has the same highest weight.
* `TauCeti.GeneralLinear.exists_bijective_hom_contravariantDual`: **a simple representation of
  `GLₙ` is isomorphic to its contravariant dual.**
* `TauCeti.GeneralLinear.exists_hom_contravariantDual_eq_smul`: the contravariant forms on a
  simple representation are the multiples of any nonzero one.
* `TauCeti.GeneralLinear.isSymm_hom_contravariantDual`: every contravariant form on a simple
  representation is symmetric.
* `TauCeti.GeneralLinear.existsUnique_hom_contravariantDual_apply_apply_eq_one`: there is exactly
  one contravariant form on a simple representation taking the value `1` at a given nonzero
  vector of the highest weight paired with itself.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§2.12–2.13,
  for the self-duality of the simple modules under the anti-automorphism `τ`.
-/

public section

open TauCeti.DiagonalizableGroup

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] (n : ℕ)

section Simplicity

variable (M : Type*) [AddCommGroup M] [Module k M] [Comodule k (coordinateHopfAlgebra k n) M]
  [FiniteDimensional k M]

/-- **Contravariant duality of representations of `GLₙ` preserves simplicity.** The contravariant
dual of a finite-dimensional representation `M` of `GLₙ` over a field is simple if and only if
`M` is simple. -/
theorem isSimpleOrder_contravariantDual_iff :
    (letI : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k M) := contravariantDual M
     IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) (Module.Dual k M))) ↔
      IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) M) := by
  rw [contravariantDual_def]
  exact Subcomodule.isSimpleOrder_contravariantDual_iff
    (Function.Involutive.injective fun a ↦ HopfAlgebra.antipode_antipode a)
    (Function.Involutive.injective inverseTransposeCoordinateIso_hom_hom_apply_apply)

end Simplicity

variable (L : Type*) [AddCommGroup L] [Module k L] [Comodule k (coordinateHopfAlgebra k n) L]
  [FiniteDimensional k L] [IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) L)]

/-- **The contravariant dual of a simple representation of `GLₙ` has the same highest weight.**
For a simple representation `L` of `GLₙ` over a field, the highest weight of the contravariant
dual of `L`, which is again simple, is the highest weight of `L`. -/
theorem highestWeight_contravariantDual :
    (letI : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k L) := contravariantDual L
     haveI : IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) (Module.Dual k L)) :=
       (isSimpleOrder_contravariantDual_iff k n L).mpr ‹_›
     highestWeight k n (Module.Dual k L)) = highestWeight k n L := by
  let _ : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k L) := contravariantDual L
  have : IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) (Module.Dual k L)) :=
    (isSimpleOrder_contravariantDual_iff k n L).mpr ‹_›
  -- The contravariant dual has the same weights for the diagonal torus, and the highest weight
  -- of a simple representation is determined by its weights.
  refine highestWeight_eq_of_forall_weightSpace_diagonalTorus_eq_bot_iff fun x ↦ ?_
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero,
    finrank_weightSpace_diagonalTorus_contravariantDual]

/-- **A simple representation of `GLₙ` is isomorphic to its contravariant dual.** For a simple
representation `L` of `GLₙ` over a field there is a bijective morphism of representations from
`L` to its contravariant dual, that is, a nondegenerate bilinear form on `L` with
`(g v, w) = (v, gᵀ w)`. -/
theorem exists_bijective_hom_contravariantDual :
    letI : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k L) := contravariantDual L
    ∃ φ : Comodule.Hom k (coordinateHopfAlgebra k n) L (Module.Dual k L),
      Function.Bijective φ := by
  let _ : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k L) := contravariantDual L
  have : IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k n) (Module.Dual k L)) :=
    (isSimpleOrder_contravariantDual_iff k n L).mpr ‹_›
  exact (highestWeight_eq_iff_exists_bijective k n L (Module.Dual k L)).mp
    (highestWeight_contravariantDual k n L).symm

variable {k n L}

/-- **Contravariant forms on a simple representation of `GLₙ` are proportional.** Every morphism
from a simple representation of `GLₙ` over a field to its contravariant dual is a multiple of any
nonzero one. The field need not be algebraically closed. -/
theorem exists_hom_contravariantDual_eq_smul
    {φ : letI : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k L) := contravariantDual L
      Comodule.Hom k (coordinateHopfAlgebra k n) L (Module.Dual k L)} (hφ : φ ≠ 0)
    (ψ : letI : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k L) := contravariantDual L
      Comodule.Hom k (coordinateHopfAlgebra k n) L (Module.Dual k L)) :
    ∃ c : k, ψ = c • φ := by
  -- Unfold the contravariant dual of `GLₙ` in the types of `φ` and `ψ`.
  revert φ ψ
  rw [contravariantDual_def]
  exact fun {φ} hφ ψ ↦ exists_hom_contravariantDual_eq_smul_of_finrank_weightSpace_eq_one _ _
    diagonalTorusCoordinateMap_inverseTransposeCoordinateIso_hom_antipode
    (finrank_weightSpace_highestWeight k n L) hφ ψ

/-- **Contravariant forms on a simple representation of `GLₙ` are symmetric.** Every morphism `φ`
from a simple representation of `GLₙ` over a field to its contravariant dual, that is, every
bilinear form `(v, w) ↦ φ v w` with `(g v, w) = (v, gᵀ w)`, satisfies `φ v w = φ w v`. -/
theorem isSymm_hom_contravariantDual
    (φ : letI : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k L) := contravariantDual L
      Comodule.Hom k (coordinateHopfAlgebra k n) L (Module.Dual k L)) :
    letI : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k L) := contravariantDual L
    LinearMap.IsSymm (φ.toLinearMap : L →ₗ[k] L →ₗ[k] k) := by
  -- Unfold the contravariant dual of `GLₙ` in the type of `φ`.
  revert φ
  rw [contravariantDual_def]
  exact fun φ ↦ isSymm_hom_contravariantDual_of_finrank_weightSpace_eq_one _ _
    diagonalTorusCoordinateMap_inverseTransposeCoordinateIso_hom_antipode
    inverseTransposeCoordinateIso_hom_antipode_apply_apply
    (finrank_weightSpace_highestWeight k n L) φ

/-- **The normalized contravariant form of a simple representation of `GLₙ`.** Let `v` be a
nonzero vector of the highest weight of a simple representation `L` of `GLₙ` over a field. There
is exactly one morphism `φ` from `L` to its contravariant dual, that is, exactly one bilinear
form `(u, w) ↦ φ u w` on `L` with `(g u, w) = (u, gᵀ w)`, such that `φ v v = 1`. -/
theorem existsUnique_hom_contravariantDual_apply_apply_eq_one {v : L}
    (hv : v ∈ weightSpace L (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
      (highestWeight k n L))
    (hv₀ : v ≠ 0) :
    letI : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k L) := contravariantDual L
    ∃! φ : Comodule.Hom k (coordinateHopfAlgebra k n) L (Module.Dual k L), φ v v = 1 := by
  have h := exists_bijective_hom_contravariantDual k n L
  rw [contravariantDual_def] at h ⊢
  let _ : Comodule k (coordinateHopfAlgebra k n) (Module.Dual k L) :=
    Comodule.contravariantDual L (inverseTransposeCoordinateIso k n).hom.hom.toCoalgHom
  obtain ⟨φ, hφ⟩ := h
  have hφ₀ : φ ≠ 0 := fun h ↦ hv₀ (hφ.injective (by simp [h]))
  have hx := finrank_weightSpace_highestWeight k n L
  have hφv : φ v v ≠ 0 := apply_ne_zero_of_mem_weightSpace_contravariantDual _ _
    diagonalTorusCoordinateMap_inverseTransposeCoordinateIso_hom_antipode hx
    (map_mem_weightSpace _ φ hv) ((map_ne_zero_iff φ hφ.injective).mpr hv₀) hv hv₀
  refine ⟨(φ v v)⁻¹ • φ, by simp [hφv], fun ψ hψ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := exists_hom_contravariantDual_eq_smul_of_finrank_weightSpace_eq_one _ _
    diagonalTorusCoordinateMap_inverseTransposeCoordinateIso_hom_antipode hx hφ₀ ψ
  rw [Comodule.Hom.smul_apply, LinearMap.smul_apply, smul_eq_mul] at hψ
  rw [eq_inv_of_mul_eq_one_left hψ]

end TauCeti.GeneralLinear
