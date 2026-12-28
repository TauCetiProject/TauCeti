/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Cyclic.GeometricPoints
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Representability
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.RingTheory.Flat.OpenSpectrum
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Flatness and degree of the cyclic forgetful map

Over a field in which 2, 3 and N are units the coarse cyclic scheme is affine and normal.
Openness of the map to the j-line implies that the coordinate algebra is torsion-free
over the polynomial ring, hence flat.
The generic fibre is reduced, so its coordinate ring embeds in that of the scheme of
cyclic subgroups of a curve with generic j-invariant. The latter has rank `ψ(N)`.
Flatness transports this bound to every point of the j-line.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Polynomial ArithmeticFunction
open scoped TensorProduct nonZeroDivisors

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry ModuliProblem

universe u

/-- The ring of regular functions on the coarse cyclic scheme over the coefficient ring. -/
noncomputable abbrev cyclicCoarseCoordinateRing (R : Type u) [CommRing R] (N : ℕ) : Type u :=
  Γ(cyclicInvariantQuotient (Spec (.of R)) N, ⊤)

/-- The algebra structure given by pullback along the j-map of the underlying curve. -/
@[instance_reducible]
noncomputable def cyclicJCoordinateAlgebra (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Invertible (3 : R)] (N : ℕ) [Invertible (N : R)] :
    Algebra R[X] (cyclicCoarseCoordinateRing R N) :=
  (cyclicForgetLevel R N ≫ (jLineNormalizationIso R).inv).specHomRingHom.toAlgebra

attribute [local instance] cyclicJCoordinateAlgebra

section

variable (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Invertible (3 : R)] (N : ℕ) [Invertible (N : R)]

/-- Pullback of polynomials along the j-map of the underlying elliptic curve. -/
theorem algebraMap_cyclicJCoordinateAlgebra :
    algebraMap R[X] (cyclicCoarseCoordinateRing R N) =
      (cyclicForgetLevel R N ≫ (jLineNormalizationIso R).inv).specHomRingHom :=
  (rfl)

/-- The map of spectra of the coordinate algebras agrees with the forgetful map under the
two affine identifications. -/
theorem specMap_cyclicJCoordinateAlgebra :
    Spec.algebraMap R[X] (cyclicCoarseCoordinateRing R N) =
      (cyclicInvariantQuotient (Spec (.of R)) N).isoSpec.inv ≫
        cyclicForgetLevel R N ≫ (jLineNormalizationIso R).inv := by
  rw [Iso.eq_inv_comp]
  let f := cyclicForgetLevel R N ≫ (jLineNormalizationIso R).inv
  exact f.isoSpec_hom_comp_specAlgebraMap
    ((algebraMap_cyclicJCoordinateAlgebra R N).trans f.specHomRingHom_def)

variable [Invertible (2 : R)] [IsNoetherianRing R]

instance finite_cyclicJCoordinateAlgebra : Module.Finite R[X] (cyclicCoarseCoordinateRing R N) := by
  let f := cyclicForgetLevel R N ≫ (jLineNormalizationIso R).inv
  exact f.moduleFinite_appTop
    ((algebraMap_cyclicJCoordinateAlgebra R N).trans f.specHomRingHom_def)

end

variable (k : Type u) [Field k] (N : ℕ)

local notation "B" => Spec (CommRingCat.of k)
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 k)
  (genericPoint (modularPolynomialPlane 1 k))

local instance [Invertible (N : k)] : IsNormalScheme (cyclicInvariantQuotient B N) :=
  isNormalScheme_cyclicInvariantQuotient B N
    ((EllObj.universalLevelThree B).structureMap.natCast_residueField_ne_zero_of_invertible N)

variable [Invertible (2 : k)] [Invertible (3 : k)] [Invertible (N : k)]

instance flat_cyclicJCoordinateAlgebra : Module.Flat k[X] (cyclicCoarseCoordinateRing k N) := by
  have h : IsOpenMap (Spec.algebraMap k[X] (cyclicCoarseCoordinateRing k N)) := by
    rw [specMap_cyclicJCoordinateAlgebra]
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp]
    exact ((jLineNormalizationIso k).inv.isOpenMap.comp (isOpenMap_cyclicForgetLevel k N)).comp
      (cyclicInvariantQuotient B N).isoSpec.inv.isOpenMap
  apply Module.Flat.of_isOpenMap_comap_of_valuationRing_localization_isMaximal
    (fun _ ↦ inferInstance)
  -- The topology on the carrier of Spec is the Zariski topology on PrimeSpectrum.
  simpa only [Spec.algebraMap, Spec.map_base, CommRingCat.hom_ofHom] using! h

/-- Forgetting the cyclic subgroup is flat even at the exceptional j-invariants. -/
instance : Flat (cyclicForgetLevel k N) := by
  apply (MorphismProperty.cancel_right_of_respectsIso (P := @Flat)
    (cyclicForgetLevel k N) (jLineNormalizationIso k).inv).mp
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @Flat)
    (cyclicInvariantQuotient B N).isoSpec.inv _).mp
  rw [← specMap_cyclicJCoordinateAlgebra]
  exact TauCeti.flat_specAlgebraMap _ _

/-- The rank at every point of the j-line equals the vector-space dimension of the generic
fibre's coordinate algebra over `FractionRing k[X]`. -/
theorem finrank_cyclicForgetLevel_eq_finrank_genericFiber (y : (η).normalization) :
    (cyclicForgetLevel k N).finrank y = Module.finrank (FractionRing k[X])
      (FractionRing k[X] ⊗[k[X]] cyclicCoarseCoordinateRing k N) := by
  let A := cyclicCoarseCoordinateRing k N
  rw [← Scheme.Hom.finrank_comp_right_of_isIso _ (jLineNormalizationIso k).inv,
    ← Scheme.Hom.finrank_comp_left_of_isIso (cyclicInvariantQuotient B N).isoSpec.inv,
    ← specMap_cyclicJCoordinateAlgebra]
  refine (Scheme.Hom.finrank_SpecMap_algebraMap k[X] A _).trans ?_
  refine (Module.rankAtStalk_eq_finrank_of_isDomain (R := k[X]) A _).trans ?_
  exact (TensorProduct.isBaseChange k[X] A (FractionRing k[X])).finrank_eq.symm

/-- The generic rank over the j-line is positive and bounded by Dedekind's psi function. -/
theorem finrank_genericFiber_cyclicForgetLevel_pos_and_le_dedekindPsi :
    let d := Module.finrank (FractionRing k[X])
      (FractionRing k[X] ⊗[k[X]] cyclicCoarseCoordinateRing k N)
    0 < d ∧ (d : ℤ) ≤ dedekindPsi N := by
  let F := FractionRing k[X]
  let p := Spec.algebraMap k[X] F ≫ (jLineNormalizationIso k).hom
  obtain ⟨s⟩ : Nonempty (Spec (.of F)) := inferInstance
  dsimp only
  rw [← finrank_cyclicForgetLevel_eq_finrank_genericFiber k N (p s)]
  refine ⟨(Scheme.Hom.one_le_finrank_iff_surjective _).mpr inferInstance (p s), ?_⟩
  -- Pulling back the generic point preserves reducedness since it is a flat preimmersion.
  have : IsPreimmersion (Spec.algebraMap k[X] F) := .of_isLocalization k[X]⁰
  have : AlgebraicGeometry.IsReduced (pullback (cyclicForgetLevel k N) p) :=
    Scheme.Hom.isReduced_of_flat_of_surjectiveOnStalks (pullback.fst _ _)
  obtain ⟨E, hE⟩ := exists_toLevelOneModularPolynomialNormalization_eq p
  let X : EllObj B := ⟨_, p ≫ (η).fromNormalization ≫ modularPolynomialPlaneToSpec 1 k, E⟩
  have hn := (𝟙 B : B ⟶ B).natCast_residueField_ne_zero_of_invertible N
  let D := gammaZeroRelRepData B N hn
  obtain ⟨π, -, hπ, hsurj⟩ := exists_surjective_gammaZero_rep_to_pullback_cyclicForgetLevel
    k N D X p hE
  -- Surjectivity onto this reduced fibre makes pullback on functions injective.
  have : IsSchemeTheoreticallyDominant π := .of_isDominant _
  have := D.hasProperty_iff.mp (hasProperty_isFinite_gammaZeroRelRepData B N hn) X
  have := D.hasProperty_iff.mp (hasProperty_etale_gammaZeroRelRepData B N hn) X
  have : IsFinite (π ≫ pullback.snd _ _) := by rw [hπ]; infer_instance
  have : Flat (π ≫ pullback.snd _ _) := by rw [hπ]; infer_instance
  rw [← Scheme.Hom.finrank_pullback_snd, ← finrank_gammaZero_rep_hom hn D X s, ← hπ]
  exact Int.ofNat_le.mpr (Scheme.Hom.finrank_le_of_isSchemeTheoreticallyDominant π _ s)

/-- At every point the degree of the finite flat forgetful map is between one and `ψ(N)`. -/
theorem finrank_cyclicForgetLevel_pos_and_le_dedekindPsi (y : (η).normalization) :
    0 < (cyclicForgetLevel k N).finrank y ∧
      ((cyclicForgetLevel k N).finrank y : ℤ) ≤ dedekindPsi N := by
  rw [finrank_cyclicForgetLevel_eq_finrank_genericFiber]
  exact finrank_genericFiber_cyclicForgetLevel_pos_and_le_dedekindPsi k N

end TauCeti.ModularForm
