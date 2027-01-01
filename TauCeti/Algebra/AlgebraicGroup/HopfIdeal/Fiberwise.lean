/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.Ideal.Quotient.Ker.Equiv
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Trivial, full and equal closed subgroups, fibre by fibre

Let `N = Spec (H / J)` be a closed subgroup, of finite type over the base ring `R`, of an affine
group scheme `Spec H`. If every fibre of `N` over a point of `Spec R` is trivial, then `N` is
trivial. No flatness of `N` or of `H` is assumed.

The augmentation ideal `I` of `H / J` is finitely generated, because `N` is of finite type. It is
the kernel of the counit, a split surjection onto `R`, so its formation commutes with base change.
The fibre of `I` at a point of `N` lying over `p` is therefore a quotient of a base change of the
augmentation ideal of the fibre `N_p`, so it vanishes, and `I = 0` by Nakayama's lemma.

The same argument for `J` in place of `I` shows that a closed subgroup which is flat and finitely
presented is the whole group if it is the whole group in every fibre.

Triviality of a fibre passes to larger residue fields, so over a local domain of dimension at most
one, for example a discrete valuation ring, it is enough to look at the generic fibre and at the
special fibre. If `N` is finite over a local ring, then `I` is a finite module over the base, and
the special fibre is enough.

More generally, let `N' ⊆ N` be closed subgroups, with `N` of finite type and `N'` flat and of
finite presentation over `R`. If `N'` and `N` have the same fibres, then `N' = N`: the kernel of the
restriction of functions from `N` to `N'` is finitely generated, and by flatness of `N'` its
formation commutes with base change, so the same argument shows that it vanishes.

## Main results

* `TauCeti.HopfIdeal.eq_of_le_of_forall_residueField`: a flat finitely presented closed subgroup of
  a closed subgroup of finite type is equal to it if all fibres are equal.
* `TauCeti.HopfIdeal.eq_augmentation_of_forall_residueField`: a closed subgroup of finite type with
  trivial fibres is trivial.
* `TauCeti.HopfIdeal.eq_bot_of_forall_residueField`: a closed subgroup which is flat and cut out by
  finitely many equations is the whole group if its fibres are.
* `TauCeti.HopfIdeal.eq_augmentation_of_dimensionLEOne`: over a local domain of dimension at most
  one it is enough that the generic fibre and the special fibre are trivial.
* `TauCeti.HopfIdeal.eq_augmentation_of_finite`: over a local ring a finite closed subgroup is
  trivial if its special fibre is.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique* IV₄, Proposition 17.2.6
  (monomorphisms locally of finite type, fibre by fibre).
-/

public section

open TensorProduct TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u v

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

/-- If the closed subgroup `Spec (H / J)` becomes trivial over an `R`-algebra `K`, then the
augmentation ideal of `H / J` vanishes after base change to `K`. -/
theorem subsingleton_tensorProduct_ker_counit (J : HopfIdeal R H) {K : Type*} [CommRing K]
    [Algebra R K] (h : baseChangeHopfIdeal (K := K) J =
      augmentation K (baseChange (K := K) H)) :
    Subsingleton (K ⊗[R] LinearMap.ker (Coalgebra.counit (R := R) (A := H ⧸ J.toIdeal))) := by
  -- The base change of `H / J` is trivial, so its counit is injective.
  refine LinearMap.subsingleton_tensorProduct_ker Bialgebra.counit_surjective
    ((injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_)
  obtain ⟨w, rfl⟩ := baseChangeMap_surjective (K := K) (H.mkQuotient J)
    (H.mkQuotient_surjective J) z
  rw [← mem_baseChangeHopfIdeal_iff, h, mem_augmentation,
    ← CoalgHomClass.counit_comp_apply (baseChangeMap (K := K) (H.mkQuotient J)).hom]
  -- The coalgebra underlying `baseChange (H.quotient J)` is by definition `K ⊗ (H / J)`.
  refine (TauCeti.Coalgebra.baseChange_counit_eq_rid K _).trans ?_
  rw [← LinearMap.baseChange_eq_lTensor, hz, map_zero]

/-- **Closed subgroups with equal fibres are equal.** Let `Spec (H / J)` be a closed subgroup of
`Spec (H / I)`, where `H / I` is of finite type and `H / J` is flat and of finite presentation over
`R`. If the two subgroups have the same fibre at every prime of `R`, then they are equal. -/
theorem eq_of_le_of_forall_residueField {I J : HopfIdeal R H} [Algebra.FiniteType R (H ⧸ I.toIdeal)]
    [Algebra.FinitePresentation R (H ⧸ J.toIdeal)] [Module.Flat R (H ⧸ J.toIdeal)] (hle : I ≤ J)
    (h : ∀ p : PrimeSpectrum R, baseChangeHopfIdeal (K := p.asIdeal.ResidueField) I =
      baseChangeHopfIdeal (K := p.asIdeal.ResidueField) J) : I = J := by
  let f : H ⧸ I.toIdeal →ₐ[R] H ⧸ J.toIdeal := (H.quotientMapOfLe hle).hom
  have hf : ((H.quotientMapOfLe hle).hom : H ⧸ I.toIdeal →ₗ[R] H ⧸ J.toIdeal) =
      f.toLinearMap := by
    ext x
    simp [f]
  refine (H.quotientMapOfLe_injective_iff hle).mp
    (f.injective_of_surjective_of_forall_injective_lTensor_residueField
      (H.quotientMapOfLe_surjective hle) fun p ↦ (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_)
  -- The fibre of `f` is injective, since its source and its target are the same quotient.
  obtain ⟨w, rfl⟩ := baseChangeMap_surjective (K := p.asIdeal.ResidueField) (H.mkQuotient I)
    (H.mkQuotient_surjective I) z
  rwa [← mem_baseChangeHopfIdeal_iff, h, mem_baseChangeHopfIdeal_iff,
    ← H.mkQuotient_comp_quotientMapOfLe hle, baseChangeMap_comp, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, hom_baseChangeMap_apply, hf]

/-- **A closed subgroup of finite type with trivial fibres is trivial.** Here `Spec (H / J)` is a
closed subgroup of finite type, not necessarily flat, of an affine group scheme over any commutative
ring. -/
theorem eq_augmentation_of_forall_residueField (J : HopfIdeal R H)
    [Algebra.FiniteType R (H ⧸ J.toIdeal)]
    (h : ∀ p : PrimeSpectrum R, baseChangeHopfIdeal (K := p.asIdeal.ResidueField) J =
      augmentation p.asIdeal.ResidueField (baseChange (K := p.asIdeal.ResidueField) H)) :
    J = augmentation R H := by
  -- The coordinate ring of the trivial subgroup is `R`.
  let e : (H ⧸ (augmentation R H).toIdeal) ≃ₐ[R] R :=
    Ideal.quotientAlgEquivOfKerEq (f := Bialgebra.counitAlgHom R H) Bialgebra.counit_surjective
      (augmentation_toIdeal R H).symm
  have : Module.Flat R (H ⧸ (augmentation R H).toIdeal) := .of_linearEquiv e.toLinearEquiv
  have : Algebra.FinitePresentation R (H ⧸ (augmentation R H).toIdeal) := .equiv e.symm
  exact eq_of_le_of_forall_residueField (le_augmentation R H J) fun p ↦
    (h p).trans (baseChangeHopfIdeal_augmentation ..).symm

/-- **A flat closed subgroup which is everything in each fibre is everything.** Let `Spec (H / J)`
be a closed subgroup, flat over the base `R` and cut out by finitely many equations, of an affine
group scheme. If it is equal to the whole group in every fibre over `Spec R`, then `J = 0`. -/
theorem eq_bot_of_forall_residueField (J : HopfIdeal R H) (hJ : J.toIdeal.FG)
    [Module.Flat R (H ⧸ J.toIdeal)]
    (h : ∀ p : PrimeSpectrum R, baseChangeHopfIdeal (K := p.asIdeal.ResidueField) J = ⊥) :
    J = ⊥ := by
  have : Module.Finite H J.toIdeal := Module.Finite.iff_fg.mpr hJ
  rw [← toIdeal_eq_bot_iff, ← Submodule.subsingleton_iff_eq_bot]
  refine Module.subsingleton_of_forall_subsingleton_residueField_tensorProduct (R := R) (A := H)
    fun p ↦ ?_
  let f : H →ₗ[R] H ⧸ J.toIdeal := (H.mkQuotient J).hom.toAlgHom.toLinearMap
  have hf : LinearMap.ker f = J.toIdeal.restrictScalars R := by
    ext x
    simp [f, Ideal.Quotient.eq_zero_iff_mem]
  have := LinearMap.subsingleton_tensorProduct_ker (A := p.asIdeal.ResidueField) (f := f)
    (H.mkQuotient_surjective J) <| (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      have hz : z ∈ baseChangeHopfIdeal (K := p.asIdeal.ResidueField) J :=
        (mem_baseChangeHopfIdeal_iff _ _).mpr hz
      rwa [h, mem_bot] at hz
  rw [hf] at this
  exact (((J.toIdeal.restrictScalarsEquiv R H).restrictScalars R).lTensor _).symm.injective
    |>.subsingleton

/-- **A finite closed subgroup over a local ring is trivial if its special fibre is.** The subgroup
need not be flat. -/
theorem eq_augmentation_of_finite [IsLocalRing R] (J : HopfIdeal R H)
    [Module.Finite R (H ⧸ J.toIdeal)]
    (h : baseChangeHopfIdeal (K := IsLocalRing.ResidueField R) J =
      augmentation (IsLocalRing.ResidueField R) (baseChange (K := IsLocalRing.ResidueField R) H)) :
    J = augmentation R H := by
  have : Module.Finite R (LinearMap.ker (Coalgebra.counit (R := R) (A := H ⧸ J.toIdeal))) :=
    Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker _ Bialgebra.counit_surjective)
  have hbot := Submodule.subsingleton_iff_eq_bot.mp
    (IsLocalRing.subsingleton_tensorProduct.mp (J.subsingleton_tensorProduct_ker_counit h))
  rw [← augmentation_quotient_eq_bot_iff]
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [mem_augmentation, ← LinearMap.mem_ker, hbot, Submodule.mem_bot] at hx
  exact hx ▸ zero_mem _

/-- **A closed subgroup over a local domain of dimension at most one is trivial if its generic and
special fibres are.** The base may for example be a discrete valuation ring. The subgroup is of
finite type but need not be flat. -/
theorem eq_augmentation_of_dimensionLEOne [IsLocalRing R] [Ring.DimensionLEOne R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (J : HopfIdeal R H)
    [Algebra.FiniteType R (H ⧸ J.toIdeal)]
    (hK : baseChangeHopfIdeal (K := K) J = augmentation K (baseChange (K := K) H))
    (hκ : baseChangeHopfIdeal (K := IsLocalRing.ResidueField R) J =
      augmentation (IsLocalRing.ResidueField R) (baseChange (K := IsLocalRing.ResidueField R) H)) :
    J = augmentation R H := by
  refine J.eq_augmentation_of_forall_residueField fun p ↦ ?_
  by_cases hp : p.asIdeal = ⊥
  · have hinj : Function.Injective (Algebra.ofId R p.asIdeal.ResidueField) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have := Ideal.algebraMap_residueField_eq_zero.mp hx
      rwa [hp, Ideal.mem_bot] at this
    exact J.baseChangeHopfIdeal_eq_augmentation_of_algHom (IsFractionRing.liftAlgHom hinj) hK
  · have hm : p.asIdeal = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal hp)
    -- `IsLocalRing.ResidueField R` is by definition the quotient of `R` by its maximal ideal.
    exact J.baseChangeHopfIdeal_eq_augmentation_of_algHom
      (Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal R) (Algebra.ofId R p.asIdeal.ResidueField)
        fun x hx ↦ Ideal.algebraMap_residueField_eq_zero.mpr (hm ▸ hx)) hκ

end TauCeti.HopfIdeal
