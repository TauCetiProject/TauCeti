/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.SpreadingOut
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rational
public import TauCeti.AlgebraicGeometry.Modules.Differentials.SimplePole.Basic
import TauCeti.RingTheory.Kaehler.SimplePole
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Uniqueness of the residue at a simple pole

Let `ω` be a differential on an open subset `W` of a scheme `X`, with at most a simple pole at the
point `y`: near `y` one has `f ω = a df`, where the germ of `f` at `y` is a nonzerodivisor
generating the maximal ideal. We show that the residue `a(y) ∈ κ(y)` is determined by `ω` if the
local ring `𝒪_{X,y}` is essentially of finite type over a field `K`, the residue field `κ(y)` is
separable over `K` and `y` lies in the closure of `W`. If `X` is integral, the last condition says
that `W` is not empty, and we compare the two equations in the differentials of the function field.
In general we assume that the germ map at `y` is injective on some affine open neighbourhood. The
local ring at `y` is a domain, so this neighbourhood is integral, and residues are compatible with
restriction to it. If `X` is locally of finite type over `K`, then `𝒪_{X,y}` is essentially of
finite type over `K`, and the germ map at `y` is injective on some affine open neighbourhood. The
separability of `κ(y)` remains a hypothesis.

## Main results

* `HasAtMostSimplePoleWithResidue.unique`: uniqueness of the residue on an integral scheme.
* `HasAtMostSimplePoleWithResidue.unique_of_mem_closure`: uniqueness of the residue at a point in
  the closure of `W`, not assuming `X` integral.

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter II, for the
  independence of the residue of the local coordinate, over an algebraically closed field.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped nonZeroDivisors

namespace TauCeti.AlgebraicGeometry

universe u

/-- The rational form of the equation defining a simple pole on an integral scheme `X` over `R`: if
the section `ω` of `Ω_{X/R}` over a nonempty open subset `W` has at most a simple pole at `y`, with
residue `c`, then in `Ω[k(X)⁄R]` one has `p ω = a dp` for a nonzero generator `p` of the maximal
ideal of `𝒪_{X,y}` and `a ∈ 𝒪_{X,y}` with `a(y) = c`. -/
theorem HasAtMostSimplePoleWithResidue.exists_smul_rationalDifferential_eq {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsIntegral X] {W : X.Opens} [Nonempty W]
    {ω : Γ(X.relativeDifferentials R, W)} {y : X} {c : X.residueField y}
    (h : HasAtMostSimplePoleWithResidue R ω y c) :
    ∃ p a : X.presheaf.stalk y, Ideal.span {p} = maximalIdeal (X.presheaf.stalk y) ∧
      p ∈ (X.presheaf.stalk y)⁰ ∧
      algebraMap (X.presheaf.stalk y) X.functionField p • rationalDifferential R W ω =
        algebraMap (X.presheaf.stalk y) X.functionField a •
          KaehlerDifferential.D R X.functionField
            (algebraMap (X.presheaf.stalk y) X.functionField p) ∧
      X.residue y a = c := by
  obtain ⟨N, hy, f, a, hspan, hreg, hω, hc⟩ := hasAtMostSimplePoleWithResidue_iff.mp h
  refine ⟨_, _, hspan, hreg, ?_, hc⟩
  have : Nonempty N := ⟨⟨y, hy⟩⟩
  have : Nonempty (N ⊓ W : X.Opens) :=
    ⟨⟨genericPoint X, Scheme.genericPoint_mem N, Scheme.genericPoint_mem W⟩⟩
  have hF := (rationalDifferential_smul R (N ⊓ W) _ _).symm.trans
    ((congrArg (rationalDifferential R (N ⊓ W)) hω).trans
      (rationalDifferential_map R (homOfLE inf_le_left) _))
  rw [rationalDifferential_map] at hF
  rw [X.algebraMap_germ_eq_germToFunctionField, X.algebraMap_germ_eq_germToFunctionField]
  refine Eq.trans (congrArg (· • _) ?_) (hF.trans ?_)
  · exact (X.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ f).symm
  · exact (rationalDifferential_smul R N a _).trans
      (congrArg _ (rationalDifferential_d R N f))

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

/-- **Uniqueness of residues.** Let `X` be an integral scheme over a field `K`, and `y` a point such
that `𝒪_{X,y}` is essentially of finite type and `κ(y)` is separable over `K`. If a differential `ω`
on a nonempty open subset `W` has at most a simple pole at `y`, with residue `c` and with residue
`c'`, then `c = c'`. -/
theorem HasAtMostSimplePoleWithResidue.unique [IsIntegral X] {W : X.Opens} [Nonempty W]
    {ω : Γ(X.relativeDifferentials K, W)} {y : X}
    [Algebra.EssFiniteType K (X.presheaf.stalk y)]
    [Algebra.IsSeparable K (X.residueField y)] {c c' : X.residueField y}
    (h : HasAtMostSimplePoleWithResidue K ω y c) (h' : HasAtMostSimplePoleWithResidue K ω y c') :
    c = c' := by
  have hA := h.not_isField_stalk
  obtain ⟨p, a, hp, -, hω, rfl⟩ := h.exists_smul_rationalDifferential_eq
  obtain ⟨p', a', hp', -, hω', rfl⟩ := h'.exists_smul_rationalDifferential_eq
  -- The function field is a localization of the local ring at `y`.
  have : Algebra.EssFiniteType (X.presheaf.stalk y) X.functionField :=
    .of_isLocalization _ (X.presheaf.stalk y)⁰
  have : Algebra.EssFiniteType K X.functionField := .comp K (X.presheaf.stalk y) _
  have : Nontrivial Ω[X.functionField⁄K] :=
    nontrivial_kaehlerDifferential_of_injective_of_not_isField K
      (IsFractionRing.injective (X.presheaf.stalk y) X.functionField) hA
  have : Algebra.IsSeparable K (ResidueField (X.presheaf.stalk y)) :=
    inferInstanceAs (Algebra.IsSeparable K (X.residueField y))
  have : Algebra.FormallyUnramified K (ResidueField (X.presheaf.stalk y)) :=
    Algebra.FormallyUnramified.of_isSeparable K _
  have : Algebra.FormallyUnramified (X.presheaf.stalk y) X.functionField :=
    .of_isLocalization (X.presheaf.stalk y)⁰
  exact KaehlerDifferential.residue_eq_residue_of_smul_eq_smul_D K hp hp' hω hω'

/-- **Uniqueness of residues, not assuming `X` integral.** Let `X` be a scheme over a field `K`, and
`y` a point such that `𝒪_{X,y}` is essentially of finite type and `κ(y)` is separable over `K`, and
such that the germ map at `y` is injective on some affine open neighbourhood. If a differential `ω`
on an open subset `W` with `y` in its closure has at most a simple pole at `y`, with residue `c` and
with residue `c'`, then `c = c'`. -/
theorem HasAtMostSimplePoleWithResidue.unique_of_mem_closure {W : X.Opens}
    {ω : Γ(X.relativeDifferentials K, W)} {y : X}
    [Algebra.EssFiniteType K (X.presheaf.stalk y)] [X.IsGermInjectiveAt y]
    [Algebra.IsSeparable K (X.residueField y)] (hy : y ∈ closure (W : Set X))
    {c c' : X.residueField y} (h : HasAtMostSimplePoleWithResidue K ω y c)
    (h' : HasAtMostSimplePoleWithResidue K ω y c') : c = c' := by
  have := Algebra.EssFiniteType.isNoetherianRing K (X.presheaf.stalk y)
  obtain ⟨N, hyN, f, _, hspan, hreg, -⟩ := hasAtMostSimplePoleWithResidue_iff.mp h
  -- The local ring at `y` is regular, so it is a domain, and `y` has an integral neighbourhood `C`.
  have := IsRegularLocalRing.of_maximalIdeal_eq_span_singleton hreg hspan.symm
  obtain ⟨C, hyC, hC, hinj⟩ := X.exists_germ_injective y
  have : IsDomain Γ(X, C) := hinj.isDomain (X.presheaf.germ C y hyC).hom
  have : IsDomain Γ(C.toScheme, ⊤) := C.topIso.commRingCatIsoToRingEquiv.symm.isDomain_iff.mp ‹_›
  have : IsAffine C.toScheme := hC
  have : Nonempty C.toScheme := ⟨⟨y, hyC⟩⟩
  have : IsIntegral C.toScheme := isIntegral_of_isAffine_of_isDomain _
  have hCι {z : X} (hz : z ∈ C) : ∃ x : C.toScheme, C.ι x = z := by
    rwa [← Set.mem_range, C.range_ι]
  have : Nonempty (C.ι ⁻¹ᵁ W : C.toScheme.Opens) := by
    obtain ⟨z, hzC, hzW⟩ := mem_closure_iff.mp hy C C.isOpen hyC
    obtain ⟨x, rfl⟩ := hCι hzC
    exact ⟨⟨x, (C.ι.mem_preimage).mpr hzW⟩⟩
  obtain ⟨x, rfl⟩ := hCι hyC
  have : Algebra.EssFiniteType K (C.toScheme.presheaf.stalk x) :=
    (Algebra.EssFiniteType.iff_of_algEquiv (C.ι.stalkAlgEquivOfIsOpenImmersion K x)).mp ‹_›
  have : Algebra.IsSeparable K (C.toScheme.residueField x) :=
    AlgEquiv.Algebra.isSeparable (C.ι.residueFieldAlgEquivOfIsIsoResidueFieldMap K x)
  exact (C.ι.residueFieldMap x).hom.injective
    ((C.ι.hasAtMostSimplePoleWithResidue_restrict K h).unique
      (C.ι.hasAtMostSimplePoleWithResidue_restrict K h'))

end TauCeti.AlgebraicGeometry
