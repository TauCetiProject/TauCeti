/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeakApproximation.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Topology
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Topology
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeakApproximation.AdditiveGroup
import TauCeti.Topology.Algebra.IsOpenUnits

/-!
# Weak approximation for `𝔾ₘ` and split tori

Let `K` be the fraction field of a Dedekind domain `R`, for instance a number field with its ring of
integers, let `S` be a finite set of places of `K`, given by infinite places and height one primes
of `R`, and let `K_S` be the product of the completions at the places of `S`. Then `Kˣ` is dense in
`K_Sˣ`, because `K` is dense in `K_S` and `K_Sˣ` is open in `K_S` (`DenseRange.units_map`), so the
multiplicative group has weak approximation with respect to `S`. The points of the split torus
`𝔾ₘ^σ` are the families of units indexed by `σ`, so it has weak approximation as well. Here `σ` may
be infinite, although `𝔾ₘ^σ` is then not of finite type. In particular every split torus of finite
rank, given as an affine group isomorphic to some `𝔾ₘ^r`, has weak approximation.

This contrasts with strong approximation, which fails for `𝔾ₘ` over `ℚ` with respect to the
infinite place.

## Main results

* `TauCeti.AdelicPoints.denseRange_units_map_completionsProd`: `Kˣ` is dense in `K_Sˣ`.
* `TauCeti.AdelicPoints.hasWeakApproximation_multiplicativeGroup`: weak approximation for `𝔾ₘ`.
* `TauCeti.AdelicPoints.hasWeakApproximation_splitTorus`: weak approximation for `𝔾ₘ^σ`.
* `TauCeti.splitTorusCommHopfAlgProperty.hasWeakApproximation`: weak approximation for every split
  torus of finite rank.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  §7.1.
-/

public section

open CategoryTheory IsDedekindDomain NumberField
open scoped LaurentPolynomial

namespace TauCeti.AdelicPoints

universe u

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K]
  (Sinf : Finset (InfinitePlace K)) (Sf : Finset (HeightOneSpectrum R))

/-- The units of `K` are dense in the units of the product `K_S` of the completions at the places of
a finite set `S`. -/
theorem denseRange_units_map_completionsProd :
    DenseRange (Units.map (algebraMap K (CompletionsProd R K Sinf Sf)).toMonoidHom) :=
  DenseRange.units_map (f := (algebraMap K (CompletionsProd R K Sinf Sf)).toMonoidWithZeroHom)
    (denseRange_algebraMap_completionsProd R K Sinf Sf)

/-- **Weak approximation for `𝔾ₘ`**, with respect to every finite set of places. -/
theorem hasWeakApproximation_multiplicativeGroup :
    HasWeakApproximation R K K[T;T⁻¹] Sinf Sf := by
  refine (hasWeakApproximation_iff_denseRange_of_apply_eq
    (MultiplicativeGroup.pointsContinuousMulEquiv K _)
    MultiplicativeGroup.pointsMulEquiv.symm.surjective
    fun u ↦ ?_).2 (denseRange_units_map_completionsProd R K Sinf Sf)
  rw [completionsProdDiagonal_def, MultiplicativeGroup.mapValue_pointsMulEquiv_symm_apply,
    MultiplicativeGroup.pointsContinuousMulEquiv_apply, MulEquiv.apply_symm_apply]
  ext1
  simp

/-- **Weak approximation for the split torus `𝔾ₘ^σ`**, with respect to every finite set of places.
The index type `σ` may be infinite. -/
theorem hasWeakApproximation_splitTorus (σ : Type*) :
    HasWeakApproximation R K (MonoidAlgebra K (Multiplicative (σ →₀ ℤ))) Sinf Sf := by
  refine (hasWeakApproximation_iff_denseRange_of_apply_eq
    (SplitTorus.pointsContinuousMulEquiv K σ _) SplitTorus.pointsMulEquiv.symm.surjective
    fun u ↦ ?_).2 (DenseRange.piMap fun _ : σ ↦ denseRange_units_map_completionsProd R K Sinf Sf)
  rw [completionsProdDiagonal_def, SplitTorus.mapValue_pointsMulEquiv_symm_apply,
    SplitTorus.pointsContinuousMulEquiv_apply, MulEquiv.apply_symm_apply]
  funext i
  ext1
  simp

variable {R K Sinf Sf} in
/-- **Weak approximation for split tori of finite rank**, with respect to every finite set of
places. -/
theorem _root_.TauCeti.splitTorusCommHopfAlgProperty.hasWeakApproximation
    {H : FiniteTypeCommHopfAlgCat.{u, u} K} (hH : splitTorusCommHopfAlgProperty K H) :
    HasWeakApproximation R K H.obj Sinf Sf := by
  obtain ⟨n, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff K H).1 hH
  let e := _root_.CommHopfAlgCat.ofIso <|
    (forget₂ (FiniteTypeCommHopfAlgCat.{u, u} K) (_root_.CommHopfAlgCat.{u} K)).mapIso i
  exact (hasWeakApproximation_congr e).1 (hasWeakApproximation_splitTorus R K Sinf Sf _)

end TauCeti.AdelicPoints
