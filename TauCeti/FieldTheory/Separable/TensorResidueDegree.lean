/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.IsTensorProduct
import TauCeti.RingTheory.Artinian.EquivPi

/-!
# Residue degrees after separable base change

Under a finite separable extension `L / F`, the sum of the degrees over `L` of the residue
fields of `K ⊗[F] L` is the degree of `K / F`. This includes infinite extensions `K / F`,
when every term is zero with the convention for `Module.finrank`.

This is the residue-degree identity needed for étale base change of proper pushforward
of algebraic cycles.

Adapted from Paul-Lez/GromovWitten,
`GromovWitten/Algebra/TensorFieldDecomposition.lean` (Apache 2.0).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (F K L A : Type*) [Field F] [Field K] [Field L] [CommRing A]
  [Algebra F K] [Algebra F L] [Algebra F A] [Algebra K A] [Algebra L A]
  [IsScalarTower F K A] [IsScalarTower F L A] [Algebra.IsPushout F K L A]

/-- Residue degrees in the base change of a field extension by a finite separable extension
sum to the original degree. The algebra `A` can be any realization of the tensor product. -/
theorem finsum_finrank_residueField_tensorProduct [Algebra.IsSeparable F L] [Module.Finite F L] :
    ∑ᶠ p : PrimeSpectrum A, Module.finrank L p.asIdeal.ResidueField = Module.finrank F K := by
  classical
  by_cases hK : Module.Finite F K
  · have : Algebra.FormallyUnramified F L := Algebra.FormallyUnramified.of_isSeparable F L
    have : IsReduced (K ⊗[F] L) := Algebra.FormallyUnramified.isReduced_of_field K _
    have : IsReduced A := isReduced_of_injective (Algebra.IsPushout.equiv F K L A).symm
      (Algebra.IsPushout.equiv F K L A).symm.injective
    have : Algebra.IsPushout F L K A := Algebra.IsPushout.symm inferInstance
    have : Module.Finite L A := Module.Finite.equiv (Algebra.IsPushout.equiv F L K A).toLinearEquiv
    have : IsArtinianRing A := IsArtinianRing.of_finite L A
    let := Fintype.ofFinite (PrimeSpectrum A)
    let := Fintype.ofFinite (MaximalSpectrum A)
    rw [finsum_eq_sum_of_fintype, ← Module.finrank_baseChange (R := L) (S := F) (M' := K),
      (Algebra.IsPushout.equiv F L K A).toLinearEquiv.finrank_eq,
      ← IsArtinianRing.sum_finrank_quotient_maximalSpectrum L]
    refine Fintype.sum_equiv (IsArtinianRing.primeSpectrumEquivMaximalSpectrum (R := A)) _ _ ?_
    intro p
    have : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
    let e := LinearEquiv.ofBijective (IsScalarTower.toAlgHom L (A ⧸ p.asIdeal)
      p.asIdeal.ResidueField).toLinearMap p.asIdeal.bijective_algebraMap_quotient_residueField
    exact e.finrank_eq.symm
  · rw [Module.finrank_of_not_finite hK]
    refine finsum_eq_zero_of_forall_eq_zero fun p ↦ Module.finrank_of_not_finite ?_
    intro hp
    have : Module.Finite F p.asIdeal.ResidueField := Module.Finite.trans L _
    let g : K →ₐ[F] p.asIdeal.ResidueField :=
      (IsScalarTower.toAlgHom F A p.asIdeal.ResidueField).comp (IsScalarTower.toAlgHom F K A)
    exact hK (FiniteDimensional.of_injective g.toLinearMap g.injective)

end TauCeti
