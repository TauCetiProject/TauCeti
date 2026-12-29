/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.Field
import TauCeti.FieldTheory.IntermediateField.Adjoin.PrimitiveElement
import TauCeti.RingTheory.AdjoinRoot.Minpoly
import TauCeti.RingTheory.Spectrum.Prime.FiberDimension

/-!
# Fibres of finite étale algebras and specializations of a polynomial

Let `A` be a localization of a domain `R` and `B` a finite étale `A`-algebra that is a domain.
There is one monic polynomial `f ∈ R[X]`, irreducible over the fraction field of `R`, that controls
the fibres of `B`: for every homomorphism from `A` to a field `k` such that the image of `f` in
`k[X]` is irreducible, the fibre `k ⊗[A] B` is a field. One takes for `f` the minimal polynomial of
an element `b` of `B` that generates the extension of fraction fields, scaled by an element of `R`
so that `f` has coefficients in `R`. The degree of `f` is the rank of `B` over `A`, which is also
the dimension of `k ⊗[A] B`, and `f` vanishes at the image of `b`, so `k ⊗[A] B` is `k[X] ⧸ (f)` as
soon as `f` is irreducible over `k`.

Thus an irreducible finite étale cover of a principal open subset of an affine space specializes to
a field extension wherever a single polynomial stays irreducible. This reduces Hilbert
irreducibility for covers to Hilbert's irreducibility theorem for polynomials.

## Main results

* `TauCeti.exists_monic_irreducible_map_forall_isField_tensorProduct`: the polynomial `f`.

## References

* J.-P. Serre, *Topics in Galois Theory*, §§3.1 and 3.3.
-/

public section

open Polynomial Module
open scoped TensorProduct IntermediateField nonZeroDivisors

namespace TauCeti

/-- **One polynomial controls the fibres of a finite étale domain.** Let `A` be a localization of a
domain `R`, and let `B` be a domain finite étale over `A`. There is a monic polynomial `f` over `R`,
irreducible over the fraction field of `R`, such that `k ⊗[A] B` is a field for every field `k` over
`A` over which `f` is irreducible. -/
theorem exists_monic_irreducible_map_forall_isField_tensorProduct {R A B : Type*} [CommRing R]
    [IsDomain R] (M : Submonoid R) [CommRing A] [Algebra R A] [IsLocalization M A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B] :
    ∃ f : R[X], f.Monic ∧ Irreducible (f.map (algebraMap R (FractionRing R))) ∧
      ∀ (k : Type*) [Field k] [Algebra R k] [Algebra A k] [IsScalarTower R A k],
        Irreducible (f.map (algebraMap R k)) → IsField (k ⊗[A] B) := by
  have hM : M ≤ R⁰ := le_nonZeroDivisors_of_noZeroDivisors fun h0 ↦
    have := IsLocalization.subsingleton (S := A) h0
    not_subsingleton B (Module.subsingleton A B)
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A hM
  -- The fraction fields `F` of `R` and `A`, and `L` of `B`.
  let F := FractionRing R
  let L := FractionRing B
  let : Algebra A F := (IsLocalization.lift (M := M) (S := A) (g := algebraMap R F)
    fun y : M ↦ IsLocalization.map_units F (⟨y, hM y.property⟩ : R⁰)).toAlgebra
  have : IsScalarTower R A F := .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq _ x).symm
  have : IsFractionRing A F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M A F
  let : Algebra R B := Algebra.compHom B (algebraMap R A)
  -- The `R`-algebra structure of `B` is this composite by definition.
  have : IsScalarTower R A B := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra F L := (IsFractionRing.lift (K := F) (g := algebraMap A L)
    ((IsFractionRing.injective B L).comp (FaithfulSMul.algebraMap_injective A B))).toAlgebra
  have : IsScalarTower A F L := .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap _ x).symm
  have : IsScalarTower R F L := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R A F, ← IsScalarTower.algebraMap_apply A F L,
      ← IsScalarTower.algebraMap_apply R A L]
  -- `L` is the base change of `B` to `F`, hence finite and separable over `F`.
  let e := Algebra.IsPushout.equiv A F B L
  have : Module.Finite F L := .equiv e.toLinearEquiv
  have : Algebra.FormallyUnramified F L := .of_equiv e
  have : Algebra.IsSeparable F L := Algebra.FormallyUnramified.isSeparable F L
  obtain ⟨b, f, hf, hfb, hbL⟩ :=
    Field.exists_monic_map_eq_minpoly_and_adjoin_simple_eq_top R F (B := B) (E := L)
  have hbF : IsIntegral F (algebraMap B L b) := Algebra.IsIntegral.isIntegral _
  have hbf : aeval b f = 0 := IsFractionRing.injective B L <| by
    rw [map_zero, ← aeval_algebraMap_apply, ← aeval_map_algebraMap F, hfb, minpoly.aeval]
  have hdeg : f.natDegree = finrank A B := by
    rw [← IsFractionRing.finrank_eq A F B L, ← IntermediateField.finrank_top', ← hbL,
      IntermediateField.adjoin.finrank hbF, ← hfb, hf.natDegree_map]
  refine ⟨f, hf, hfb ▸ minpoly.irreducible hbF, fun k _ _ _ _ hk ↦ ?_⟩
  have hrank : finrank k (k ⊗[A] B) = f.natDegree :=
    (Module.finrank_tensorProduct_of_flat B k).trans hdeg.symm
  have : Nontrivial (k ⊗[A] B) :=
    nontrivial_of_finrank_pos (R := k) <|
      hrank ▸ hf.natDegree_map (algebraMap R k) ▸ hk.natDegree_pos
  refine isField_of_irreducible_of_aeval_eq_zero hk (a := 1 ⊗ₜ b) ?_
    (hrank.trans (hf.natDegree_map _).symm).le
  rw [aeval_map_algebraMap]
  simpa [hbf] using aeval_algHom_apply ((Algebra.TensorProduct.includeRight :
    B →ₐ[A] k ⊗[A] B).restrictScalars R) b f

end TauCeti
