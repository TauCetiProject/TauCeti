/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Norm.Basic
import TauCeti.RingTheory.Artinian.EquivPi
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Residue-field norms under separable base change

For a field extension `K / F` and a finite separable extension `L / F`, the norm of an element
of `K` maps in `L` to the product of the norms of its images in the residue fields of
`K ⊗[F] L`. This is the norm identity for the étale base change of proper pushforward of cycles.
If `K / F` is infinite, each norm in the formula is one by the convention for `Algebra.norm`.

Adapted from Paul-Lez/GromovWitten,
`GromovWitten/Algebra/TensorFieldDecomposition.lean` (Apache 2.0).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (F K L A : Type*) [Field F] [Field K] [Field L] [CommRing A]
  [Algebra F K] [Algebra F L] [Algebra F A] [Algebra K A] [Algebra L A]
  [IsScalarTower F K A] [IsScalarTower F L A] [Algebra.IsPushout F K L A]

/-- The norm of an element after finite separable base change is the product of its norms in
the residue fields of the tensor product, for any realization `A` of that tensor product. -/
theorem algebraMap_norm_eq_finprod_residueField [Algebra.IsSeparable F L] [Module.Finite F L]
    (a : K) : algebraMap F L (Algebra.norm F a) =
      ∏ᶠ p : PrimeSpectrum A, Algebra.norm L
        (algebraMap A p.asIdeal.ResidueField (algebraMap K A a)) := by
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
    have he : Algebra.IsPushout.equiv F L K A (1 ⊗ₜ a) = algebraMap K A a := by
      rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    have hn : algebraMap F L (Algebra.norm F a) = Algebra.norm L (algebraMap K A a) := by
      rw [← he, Algebra.norm_eq_of_algEquiv, Algebra.norm_baseChange_tmul]
    rw [hn, IsArtinianRing.norm_eq_prod_norm_quotient L, finprod_eq_prod_of_fintype]
    refine (Fintype.prod_equiv (IsArtinianRing.primeSpectrumEquivMaximalSpectrum (R := A)) _ _
      ?_).symm
    intro p
    have : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
    rw [IsArtinianRing.primeSpectrumEquivMaximalSpectrum_apply_asIdeal,
      ← Ideal.algebraMap_quotient_residueField_mk]
    let e := AlgEquiv.ofBijective
      (IsScalarTower.toAlgHom L (A ⧸ p.asIdeal) p.asIdeal.ResidueField)
      p.asIdeal.bijective_algebraMap_quotient_residueField
    change Algebra.norm L (e (Ideal.Quotient.mk p.asIdeal (algebraMap K A a))) = _
    exact Algebra.norm_eq_of_algEquiv e _
  · rw [Algebra.norm_eq_one_of_not_module_finite hK, map_one]
    symm
    refine finprod_eq_one_of_forall_eq_one fun p ↦ Algebra.norm_eq_one_of_not_module_finite ?_ _
    intro hp
    have : Module.Finite F p.asIdeal.ResidueField := Module.Finite.trans L _
    let g : K →ₐ[F] p.asIdeal.ResidueField :=
      (IsScalarTower.toAlgHom F A p.asIdeal.ResidueField).comp (IsScalarTower.toAlgHom F K A)
    exact hK (FiniteDimensional.of_injective g.toLinearMap g.injective)

end TauCeti
