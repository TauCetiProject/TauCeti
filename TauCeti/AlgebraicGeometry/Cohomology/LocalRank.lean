/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.Topology.QuasiSeparated

/-!
# Local ranks of zeroth cohomology

For a quasi-coherent module with finitely generated zeroth cohomology and flat sections on a
cover by two affine opens with affine intersection, vanishing of first cohomology over a local
base identifies the rank of global sections with the rank after extension to a nontrivial
scalar ring.
Localization gives the stalk rank formula when first cohomology is finite and
vanishes on the residue fibre.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open Module (finrank rankAtStalk)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace CategoryTheory.IsPullback

universe u

noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- Let `M` be a quasi-coherent module on a scheme over a local ring. Suppose two affine opens
with affine intersection cover the scheme and the sections of `M` on both opens are flat over
the base. If zeroth cohomology is finitely generated and first cohomology vanishes, the rank
of zeroth cohomology agrees with its rank after any nontrivial scalar extension. -/
theorem finrank_cohomology_zero_pullback_eq_of_isLocalRing_of_subsingleton_cohomology_one
    {S : Type u} [CommRing S] [Nontrivial S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {j : Y ⟶ X} (hY : IsPullback j (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    [IsLocalRing R] (M : X.Modules) [M.IsQuasicoherent] [Subsingleton (Cohomology M 1)]
    [Module.Finite R (Cohomology M 0)] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V))
    (hUV : U ⊔ V = ⊤)
    [hFlatU : Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (Opposite.op U))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (Opposite.op V))] :
    finrank R (Cohomology M 0) = finrank S (Cohomology ((Scheme.Modules.pullback j).obj M) 0) := by
  have hUflat : Module.Flat R Γ(M, U) := hFlatU
  have hInterFlat : Module.Flat R Γ(M, U ⊓ V) :=
    flat_sections_of_le R M hU hInter inf_le_left
  have : Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj
      (Opposite.op (U ⊓ V))) := hInterFlat
  have := flat_cohomology_zero_of_subsingleton_cohomology_one (R := R) M U V hUV
  have : Module.Free R (Cohomology M 0) := Module.free_of_flat_of_isLocalRing
  have hbij := bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
    hY M hU hV hInter hUV
  let e := LinearEquiv.ofBijective _ hbij
  rw [← e.finrank_eq, Module.finrank_baseChange]

end

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- Let `M` be a quasi-coherent module with finitely generated zeroth and first cohomology.
Suppose two affine opens with affine intersection cover the scheme and the sections of `M` on
both opens are flat over the base. At a prime where first cohomology vanishes on the residue
fibre, the stalk rank of zeroth cohomology equals the dimension of the fibre's global sections. -/
theorem rankAtStalk_cohomology_zero_eq_finrank_residueFiber
    (M : X.Modules) [M.IsQuasicoherent]
    [Module.Finite R (Cohomology M 0)] [Module.Finite R (Cohomology M 1)] (p : PrimeSpectrum R)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V))
    (hUV : U ⊔ V = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (Opposite.op U))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (Opposite.op V))]
    (h₁ : Subsingleton (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField))).obj M) 1)) :
    rankAtStalk (Cohomology M 0) p = finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback
        (pullback.fst (X ↘ Spec (.of R))
          (Spec.algebraMap R p.asIdeal.ResidueField))).obj M) 0) := by
  let A := Localization.AtPrime p.asIdeal
  let K := p.asIdeal.ResidueField
  let f := X ↘ Spec (.of R)
  let a := Spec.algebraMap R A
  let b := Spec.algebraMap R K
  let W := Limits.pullback (X ↘ Spec (.of R)) a
  let Y := Limits.pullback (X ↘ Spec (.of R)) b
  let d : W ⟶ X := pullback.fst f a
  let hW : IsPullback d (W ↘ Spec (.of A)) f a := IsPullback.of_hasPullback f a
  let hY := IsPullback.of_hasPullback f b
  let φ := IsScalarTower.toAlgHom R A K
  let j : Y ⟶ W := TauCeti.genericFiberMap R φ f
  have hj : IsPullback j (Y ↘ Spec (.of K)) (W ↘ Spec (.of A)) (Spec.algebraMap A K) :=
    TauCeti.isPullback_genericFiberMap R φ f
  have hjd : j ≫ d = pullback.fst f b := TauCeti.genericFiberMap_genericFiberι R φ f
  let Mw := (Scheme.Modules.pullback d).obj M
  have : CompactSpace X := ⟨by
    simpa only [← TopologicalSpace.Opens.coe_sup, hUV, TopologicalSpace.Opens.coe_top] using
      hU.isCompact.union hV.isCompact⟩
  have := QuasiSeparatedSpace.of_sup_eq_top hU.isQuasiSeparated hV.isQuasiSeparated
    hInter.isCompact hUV
  have : Module.Flat R A := IsLocalization.flat A p.asIdeal.primeCompl
  have hsub : Subsingleton (LocalizedModule p.asIdeal.primeCompl (Cohomology M 1)) := by
    apply Module.notMem_support_iff.mp
    exact (subsingleton_cohomology_one_pullback_iff_notMem_support M hU hV hInter hUV p hY).mp h₁
  let e (n : ℕ) : A ⊗[R] Cohomology M n ≃ₗ[A] Cohomology Mw n :=
    cohomologyBaseChangeLinearEquiv hW M n
  let e₁ : LocalizedModule p.asIdeal.primeCompl (Cohomology M 1) ≃ₗ[A]
      A ⊗[R] Cohomology M 1 := LocalizedModule.equivTensorProduct _ _
  have : Subsingleton (Cohomology Mw 1) := (e₁ ≪≫ₗ e 1).toEquiv.subsingleton_congr.mp hsub
  have : Module.Finite A (Cohomology Mw 0) :=
    Module.Finite.of_surjective (e 0).toLinearMap (e 0).surjective
  have hAffine : IsAffineHom a := isAffineHom_of_isAffine a
  have : IsAffineHom d := isAffineHom_isStableUnderBaseChange.of_isPullback hW.flip hAffine
  have := d.flat_sectionsBase_pullback M _ hW hU
  have := d.flat_sectionsBase_pullback M _ hW hV
  have hUW : IsAffineOpen (d ⁻¹ᵁ U ⊓ d ⁻¹ᵁ V) := by
    simpa only [Scheme.Hom.preimage_inf] using hInter.preimage d
  have hr := hj.finrank_cohomology_zero_pullback_eq_of_isLocalRing_of_subsingleton_cohomology_one Mw
    (hU.preimage d) (hV.preimage d) hUW (d.preimage_sup_eq_top hUV)
  let eY : ((Scheme.Modules.pullback j).obj Mw) ≅
      ((Scheme.Modules.pullback (pullback.fst f b)).obj M) :=
    (Scheme.Modules.pullbackComp j d).app M ≪≫ eqToIso (by rw [hjd])
  rw [Module.rankAtStalk_eq_finrank_tensorProduct, (e 0).finrank_eq, hr]
  exact finrank_cohomology_congr K eY 0

end

end AlgebraicGeometry.Scheme.Modules
