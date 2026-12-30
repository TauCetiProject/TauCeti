/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Chain
public import TauCeti.RingTheory.Henselian.Strict
public import TauCeti.RingTheory.IntegralOrder.Uniformizer

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.EndOrder
import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.LocallyStandard
import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Comparison
import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.StandardHom
import TauCeti.RingTheory.Etale.NthRoot
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Polarized chains of modules are étale-locally isomorphic to the standard chain

Let `(B, V, O_B, 𝓛)` with an involution and an alternating form be a PEL datum over a henselian
discrete valuation ring `O`, such that the order `O_B` has a uniformizer. Let `R` be an `O`-algebra
in which `2` is invertible. This file proves the theorem of Rapoport and Zink that every polarized
chain of modules `Λ ↦ M_Λ` over `R`, with values in a line `L`, is locally for the étale topology
on `Spec R` isomorphic to the standard polarized chain `Λ ↦ R ⊗ Λ`, by an isomorphism of the chains
and of the lines. If `R` is strictly henselian, the chain is isomorphic to the standard one over `R`
itself. This holds in particular over a separably closed field of characteristic different from `2`.

## The proof

Zariski-locally on `Spec R` the chain without its polarization is isomorphic to the standard chain
(`TauCeti.ELDatum.ModuleChain.exists_iso_standard`), and the line is trivial. So there are two
polarizations `ψ` and `ψ'` of the standard chain with values in `R`, and we look for an automorphism
`s` with `ψ(s m, s n) = ψ'(m, n)`. The comparison `u` of `ψ` with `ψ'`, for which
`ψ(u m, n) = ψ'(m, n)`, is an automorphism of the standard chain which is self-adjoint for `ψ`. The
algebra of endomorphisms of the standard chain is finite over `R`. As `2` is invertible, `u` has a
square root `s` over a faithfully flat étale `R`-algebra, and `s` can be chosen as a polynomial in
`u` (`TauCeti.exists_faithfullyFlat_etale_aeval_pow_eq`). Then `s` is self-adjoint too, and
`ψ(s m, s n) = ψ(s² m, n) = ψ'(m, n)`.

The hypothesis on `2` cannot be omitted. Let `B` be the algebra of `2 × 2` matrices over `K` and
`V = K² ⊗ K²`, where `B` acts on the first factor and the form is the product of the alternating
form of the first and of the form `x x' + y y'` of the second. For the multiples of the lattice
`O² ⊗ O²`, a polarized chain over a field `R` is a nondegenerate symmetric bilinear form on `R²`, up
to a scalar, and the standard one is `x x' + y y'`. If `R` has characteristic `2`, the form
`x y' + y x'` is not isomorphic to it up to a scalar over any extension of `R`, because it is
alternating and `x x' + y y'` is not.

## Main results

* `TauCeti.PELDatum.PolarizedModuleChain.exists_etale_iso_standard`: polarized chains are
  étale-locally isomorphic to the standard polarized chain.
* `TauCeti.PELDatum.PolarizedModuleChain.nonempty_iso_standard`: over a strictly henselian local
  ring every polarized chain is isomorphic to the standard polarized chain.
* `TauCeti.PELDatum.PolarizedModuleChain.exists_etale_iso_standard_of_isDomain`,
  `TauCeti.PELDatum.PolarizedModuleChain.nonempty_iso_standard_of_isDomain`: the same for a division
  algebra `B` over a complete discretely valued field, without a condition on the order.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Theorem 3.16 and Appendix to
  Chapter 3.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4.
-/

public section

open IsLocalRing TauCeti.IntegralOrder TensorProduct

universe u w x

namespace TauCeti.PELDatum

open ELDatum ELDatum.PeriodicSystem

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V} {R : Type u} [CommRing R]
  [Algebra O R]

/-- Two polarizations of a periodic system with values in the same module become isometric over a
faithfully flat étale algebra, if `2` is invertible and the endomorphisms of the system are integral
over `R`. -/
private theorem Polarization.exists_faithfullyFlat_etale_isometry
    {P : ELDatum.PeriodicSystem.{u, w} D.toELDatum R} {L : Type x} [AddCommGroup L] [Module R L]
    (ψ ψ' : D.Polarization P L) [Algebra.IsIntegral R (P.Hom P)]
    [∀ Λ, Module.Finite R (P.obj Λ)] [∀ Λ, Module.Projective R (P.obj Λ)] (h2 : IsUnit (2 : R)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra O S) (_ : IsScalarTower O R S)
      (_ : Module.FaithfullyFlat R S) (_ : Algebra.Etale R S),
      ∃ e : (P.baseChange S).Iso (P.baseChange S), ∀ Λ m n,
        (ψ.baseChange S).pairing Λ (e.equiv Λ m) (e.equiv _ n) =
          (ψ'.baseChange S).pairing Λ m n := by
  let u := (Iso.unitsHomEquiv P).symm (ψ.comparison ψ')
  obtain ⟨S, _, _, _, _, q, hq⟩ := exists_faithfullyFlat_etale_aeval_pow_eq (n := 2)
    (by simpa using h2) u.isUnit (Algebra.IsIntegral.isIntegral _) (Algebra.IsIntegral.isIntegral _)
  let : Algebra O S := Algebra.compHom S (algebraMap O R)
  have : IsScalarTower O R S := .of_algebraMap_eq' rfl
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  -- `s` is a square root of the comparison over `S`, and a polynomial in it
  let c := ((ψ.comparison ψ').baseChange S).toHom
  have hc : Hom.tensorProductEnd S P (1 ⊗ₜ (u : P.Hom P)) = c := by simp [c, u]
  let s := Polynomial.aeval c q
  have hs : s ^ 2 = c := by
    rw [← hc, ← hq, map_pow, ← Polynomial.aeval_algHom_apply, hc]
  have hadj : (ψ.baseChange S).adjoint s = s := by
    simp only [s, c, ← comparison_baseChange, adjoint_aeval, adjoint_toHom_comparison]
  have hu : IsUnit s := by
    refine (isUnit_pow_iff two_ne_zero).1 (hs ▸ ?_)
    simpa [c] using ((Iso.unitsHomEquiv _).symm ((ψ.comparison ψ').baseChange S)).isUnit
  refine ⟨Iso.unitsHomEquiv _ hu.unit, fun Λ m n ↦ ?_⟩
  simp only [Iso.unitsHomEquiv_equiv_apply, IsUnit.unit_spec]
  refine adjoint_mul_self_eq_comparison_iff.1 ?_ Λ m n
  rw [hadj, ← sq, hs, comparison_baseChange]

namespace PolarizedModuleChain

section Near

variable [IsFractionRing O K] [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]

/-- The property that `M` becomes isomorphic to the standard polarized chain over an étale
`R`-algebra whose spectrum has `p` in its image. -/
private def IsStandardNear (M : PolarizedModuleChain.{u, w, x} D R) (p : PrimeSpectrum R) : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra O S) (_ : IsScalarTower O R S)
    (_ : Algebra.Etale R S), p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
    Nonempty ((M.baseChange S).Iso (standard D S))

/-- The property may be checked after extension of scalars to an étale `R`-algebra. -/
private theorem IsStandardNear.of_baseChange {M : PolarizedModuleChain.{u, w, x} D R} {R' : Type u}
    [CommRing R'] [Algebra R R'] [Algebra O R'] [IsScalarTower O R R'] [Algebra.Etale R R']
    {p : PrimeSpectrum R'} (h : (M.baseChange R').IsStandardNear p) :
    M.IsStandardNear (p.comap (algebraMap R R')) := by
  obtain ⟨S, _, _, _, _, _, ⟨q, rfl⟩, ⟨i⟩⟩ := h
  let : Algebra R S := Algebra.compHom S (algebraMap R R')
  have : IsScalarTower R R' S := .of_algebraMap_eq' rfl
  have : IsScalarTower O R S := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply R R' S, ← IsScalarTower.algebraMap_apply O R R',
      ← IsScalarTower.algebraMap_apply O R' S]
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, .comp R R' S, ⟨q, ?_⟩,
    ⟨(M.baseChangeTowerIso R' S).symm.trans i⟩⟩
  rw [IsScalarTower.algebraMap_eq R R' S, PrimeSpectrum.comap_comp_apply]

end Near

section Uniformizer

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)
include hϖ

/-- The case of a polarized chain with trivial line whose underlying chain is isomorphic to the
standard chain. A single faithfully flat étale algebra suffices. -/
private theorem exists_faithfullyFlat_etale_iso_standard (M : PolarizedModuleChain.{u, w, x} D R)
    (e : M.toPeriodicSystem.Iso (D.standard R)) (l : M.line ≃ₗ[R] R) (h2 : IsUnit (2 : R)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra O S) (_ : IsScalarTower O R S)
      (_ : Module.FaithfullyFlat R S) (_ : Algebra.Etale R S),
      Nonempty ((M.baseChange S).Iso (standard D S)) := by
  have : Module.Finite O (D.latticeSystem.Hom D.latticeSystem) :=
    .equiv D.endOrderEquiv.toLinearEquiv
  have : Algebra.IsIntegral R ((D.standard R).Hom (D.standard R)) :=
    .of_surjective (standardEndEquiv hϖ R).toAlgHom (standardEndEquiv hϖ R).surjective
  -- `D.standard R` is the periodic system of the standard chain of modules by definition
  have (Λ : D.Lattice) : Module.Finite R ((D.standard R).obj Λ) :=
    inferInstanceAs (Module.Finite R ((ModuleChain.standard D.toELDatum R).obj Λ))
  have (Λ : D.Lattice) : Module.Projective R ((D.standard R).obj Λ) :=
    inferInstanceAs (Module.Projective R ((ModuleChain.standard D.toELDatum R).obj Λ))
  -- transport the polarization of `M` to the standard chain
  let ψ : D.Polarization (D.standard R) R := (M.polarization.congr e).congrLine l
  have hψ (Λ : D.Lattice) (m : M.obj Λ) (n : M.obj (D.dual Λ)) :
      ψ.pairing Λ (e.equiv Λ m) (e.equiv _ n) = l (M.polarization.pairing Λ m n) := by
    simp [ψ]
  let N : PolarizedModuleChain D R :=
    { toModuleChain := .standard D.toELDatum R
      line := R
      polarization := ψ }
  let i : M.Iso N := ⟨e, l, hψ⟩
  obtain ⟨S, _, _, _, _, _, _, e', he'⟩ :=
    Polarization.exists_faithfullyFlat_etale_isometry (P := D.standard R)
      (standard D R).polarization ψ h2
  let i' : (N.baseChange S).Iso ((standard D R).baseChange S) := ⟨e', .refl _ _, he'⟩
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨((i.baseChange S).trans i').trans (standardBaseChangeIso D R S)⟩⟩

/-- **Polarized chains of modules are étale-locally isomorphic to the standard chain.** Let `D` be a
PEL datum over a henselian discrete valuation ring `O` such that `O_B` has a uniformizer, and let
`M` be a polarized chain of modules over an `O`-algebra `R` in which `2` is invertible. For every
prime `p` of `R` there is an étale `R`-algebra `S`, with `p` in the image of `Spec S → Spec R`, such
that `M` becomes isomorphic to the standard polarized chain over `S`. -/
theorem exists_etale_iso_standard (M : PolarizedModuleChain.{u, w, x} D R) (h2 : IsUnit (2 : R))
    (p : PrimeSpectrum R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra O S) (_ : IsScalarTower O R S)
      (_ : Algebra.Etale R S), p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
      Nonempty ((M.baseChange S).Iso (standard D S)) := by
  -- the underlying chain is isomorphic to the standard one over a localization `R₁` of `R`
  obtain ⟨f, hf, ⟨e⟩⟩ := M.toModuleChain.exists_iso_standard hϖ p
  let R₁ := Localization.Away f
  obtain ⟨p₁, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R R₁)) := by
    rwa [PrimeSpectrum.localization_away_comap_range R₁ f]
  have : Algebra.Etale R R₁ := .of_isLocalizationAway f
  let M₁ := M.baseChange R₁
  -- the line is trivial over a localization `R₂` of `R₁`
  obtain ⟨g, hg, hfree⟩ := Module.exists_free_tensor_away {()} (fun _ : Unit ↦ M₁.line) p₁
    fun _ _ ↦ ⟨Module.finitePresentation_of_projective R₁ M₁.line,
      by simp [Module.freeLocus_eq_univ]⟩
  let R₂ := Localization.Away g
  obtain ⟨p₂, rfl⟩ : p₁ ∈ Set.range (PrimeSpectrum.comap (algebraMap R₁ R₂)) := by
    rwa [PrimeSpectrum.localization_away_comap_range R₂ g]
  have : Algebra.Etale R₁ R₂ := .of_isLocalizationAway g
  let M₂ := M₁.baseChange R₂
  suffices h : M₂.IsStandardNear p₂ from (h.of_baseChange (M := M₁)).of_baseChange (M := M)
  have : Module.Free R₂ M₂.line := hfree () (Finset.mem_singleton_self _)
  obtain ⟨S, _, _, _, _, _, _, i⟩ := M₂.exists_faithfullyFlat_etale_iso_standard hϖ
    ((e.baseChange R₂).trans (D.latticeSystem.baseChangeTowerIso R₁ R₂))
    (Module.Invertible.free_iff_linearEquiv.1 inferInstance).some
    (map_ofNat (algebraMap R R₂) 2 ▸ h2.map (algebraMap R R₂))
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    PrimeSpectrum.comap_surjective_of_faithfullyFlat p₂, i⟩

/-- **Polarized chains of modules over a strictly henselian local ring are standard.** Let `D` be a
PEL datum over a henselian discrete valuation ring `O` such that `O_B` has a uniformizer. Over a
strictly henselian local `O`-algebra `R` in which `2` is invertible, for example a separably closed
field, every polarized chain of modules is isomorphic to the standard polarized chain. -/
theorem nonempty_iso_standard [IsStrictlyHenselianLocalRing R]
    (M : PolarizedModuleChain.{u, w, x} D R) (h2 : IsUnit (2 : R)) :
    Nonempty (M.Iso (standard D R)) := by
  obtain ⟨S, _, _, _, _, _, ⟨q, hq⟩, ⟨i⟩⟩ :=
    M.exists_etale_iso_standard hϖ h2 ⟨maximalIdeal R, inferInstance⟩
  -- extend the scalars of the isomorphism over `S` along a section `S → R`
  obtain ⟨τ, -⟩ := IsStrictlyHenselianLocalRing.existsUnique_algHom_comap_maximalIdeal_of_etale
    q.asIdeal (congrArg PrimeSpectrum.asIdeal hq)
  let : Algebra S R := τ.toAlgebra
  have : IsScalarTower R S R := .of_algebraMap_eq fun r ↦ (τ.commutes r).symm
  have : IsScalarTower O S R := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply O R S]
    exact (τ.commutes _).symm
  exact ⟨((M.baseChangeSelfIso.symm.trans (M.baseChangeTowerIso S R).symm).trans
    (i.baseChange R)).trans (standardBaseChangeIso D S R)⟩

end Uniformizer

section DivisionAlgebra

variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [IsAdicComplete (maximalIdeal O) O] [IsDomain B]

/-- **Polarized chains of modules for a division algebra are étale-locally isomorphic to the
standard chain.** Let `B` be a division algebra over the fraction field of a complete discrete
valuation ring, and let `M` be a polarized chain of modules over an `O`-algebra `R` in which `2` is
invertible. For every prime `p` of `R` there is an étale `R`-algebra `S`, with `p` in the image of
`Spec S → Spec R`, such that `M` becomes isomorphic to the standard polarized chain over `S`. -/
theorem exists_etale_iso_standard_of_isDomain (M : PolarizedModuleChain.{u, w, x} D R)
    (h2 : IsUnit (2 : R)) (p : PrimeSpectrum R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra O S) (_ : IsScalarTower O R S)
      (_ : Algebra.Etale R S), p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
      Nonempty ((M.baseChange S).Iso (standard D S)) :=
  let ⟨_, hϖ⟩ := D.isMaximalOrder.exists_isUniformizer
  M.exists_etale_iso_standard hϖ h2 p

/-- Let `B` be a division algebra over the fraction field of a complete discrete valuation ring.
Over a strictly henselian local `O`-algebra `R` in which `2` is invertible, every polarized chain of
modules is isomorphic to the standard polarized chain. -/
theorem nonempty_iso_standard_of_isDomain [IsStrictlyHenselianLocalRing R]
    (M : PolarizedModuleChain.{u, w, x} D R) (h2 : IsUnit (2 : R)) :
    Nonempty (M.Iso (standard D R)) :=
  let ⟨_, hϖ⟩ := D.isMaximalOrder.exists_isUniformizer
  M.nonempty_iso_standard hϖ h2

end DivisionAlgebra

end PolarizedModuleChain

end TauCeti.PELDatum
