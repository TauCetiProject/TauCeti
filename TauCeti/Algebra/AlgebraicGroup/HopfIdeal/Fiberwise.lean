/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.FiniteType.EqualizerIdeal
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Trivial closed subgroups, fibre by fibre

Let `N = Spec (H / J)` be a closed subgroup, of finite type over the base ring `R`, of an affine
group scheme `Spec H`. If every fibre of `N` over a point of `Spec R` is trivial, then `N` is
trivial. No flatness of `N` or of `H` is assumed.

The augmentation ideal `I` of `H / J` is finitely generated, because `N` is of finite type. It is
the kernel of the counit, a split surjection onto `R`, so its formation commutes with base change.
The fibre of `I` at a point of `N` lying over `p` is therefore a quotient of a base change of the
augmentation ideal of the fibre `N_p`, so it vanishes, and `I = 0` by Nakayama's lemma.

Triviality of a fibre passes to larger residue fields, so over a local domain of dimension at most
one, for example a discrete valuation ring, it is enough to look at the generic fibre and at the
special fibre.

## Main results

* `TauCeti.HopfIdeal.eq_augmentation_of_forall_residueField`: a closed subgroup of finite type with
  trivial fibres is trivial.
* `TauCeti.HopfIdeal.eq_augmentation_of_dimensionLEOne`: over a local domain of dimension at most
  one it is enough that the generic fibre and the special fibre are trivial.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique* IV₄, Proposition 17.2.6
  (monomorphisms locally of finite type, fibre by fibre).
-/

public section

open TensorProduct TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u v

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

/-- **A closed subgroup of finite type with trivial fibres is trivial.** Here `Spec (H / J)` is a
closed subgroup of finite type, not necessarily flat, of an affine group scheme over any commutative
ring. -/
theorem eq_augmentation_of_forall_residueField (J : HopfIdeal R H)
    [Algebra.FiniteType R (H ⧸ J.toIdeal)]
    (h : ∀ p : PrimeSpectrum R, baseChangeHopfIdeal (K := p.asIdeal.ResidueField) J =
      augmentation p.asIdeal.ResidueField (baseChange (K := p.asIdeal.ResidueField) H)) :
    J = augmentation R H := by
  let N := H ⧸ J.toIdeal
  let I : Ideal N := RingHom.ker (Bialgebra.counitAlgHom R N : N →+* R)
  have : Module.Finite N I :=
    Module.Finite.iff_fg.mpr (AlgHom.fg_ker_of_finiteType (Bialgebra.counitAlgHom R N))
  rw [← augmentation_quotient_eq_bot_iff, ← toIdeal_eq_bot_iff, augmentation_toIdeal,
    ← Submodule.subsingleton_iff_eq_bot,
    Module.subsingleton_iff_forall_subsingleton_residueField_tensorProduct (R := N)]
  intro q
  let κ := q.asIdeal.ResidueField
  have hκ := J.baseChangeHopfIdeal_eq_augmentation_of_algHom
    (Ideal.ResidueField.mapₐ (q.asIdeal.comap (algebraMap R N)) q.asIdeal (Algebra.ofId R N) rfl)
    (h (q.comap (algebraMap R N)))
  have hcounit (y : κ ⊗[R] N) : Coalgebra.counit (R := κ) y =
      AlgebraTensorModule.rid R κ κ ((Coalgebra.counit (R := R) (A := N)).baseChange κ y) := by
    induction y with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a x => simp
  -- The fibre of `N` over `κ` is trivial, so its counit is injective.
  have hinj : Function.Injective ((Coalgebra.counit (R := R) (A := N)).baseChange κ) := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
    obtain ⟨w, rfl⟩ := baseChangeMap_surjective (K := κ) (H.mkQuotient J)
      (H.mkQuotient_surjective J) z
    rw [← mem_baseChangeHopfIdeal_iff, hκ, mem_augmentation,
      ← CoalgHomClass.counit_comp_apply (baseChangeMap (K := κ) (H.mkQuotient J)).hom]
    -- The coalgebra underlying `baseChange (H.quotient J)` is by definition `κ ⊗ N`.
    exact (hcounit _).trans (by rw [hz, map_zero])
  have hI : I.restrictScalars R = LinearMap.ker (Coalgebra.counit (R := R) (A := N)) := by
    ext x
    simp [I]
  have : Subsingleton (κ ⊗[R] I.restrictScalars R) := by
    rw [hI]
    exact LinearMap.subsingleton_tensorProduct_ker Bialgebra.counit_surjective hinj
  exact ((TensorProduct.mapOfCompatibleSMul_surjective N R R κ I).comp
    (((I.restrictScalarsEquiv R N).restrictScalars R).lTensor κ).surjective).subsingleton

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
    exact J.baseChangeHopfIdeal_eq_augmentation_of_algHom
      (Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal R) (Algebra.ofId R p.asIdeal.ResidueField)
        fun x hx ↦ Ideal.algebraMap_residueField_eq_zero.mpr (hm ▸ hx)) hκ

end TauCeti.HopfIdeal
