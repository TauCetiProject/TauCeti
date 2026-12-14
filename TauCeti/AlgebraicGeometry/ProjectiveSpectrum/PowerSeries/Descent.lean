/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.FieldExtension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PowerSeries
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Descent of the closed subscheme of a power-series image

The homogeneous relations define an integral closed subscheme over the ground
field. Over a perfect ground field its scalar extension to a complete valued
field is the reduced closure of the analytic image. With finitely many
coordinates the dimension therefore does not depend on the valued extension.
-/

public section

open AlgebraicGeometry CategoryTheory ProjectiveSpectrum
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

open TauCeti.Huber Topology

variable {σ K F : Type u} [Field K]
  [NontriviallyNormedField F] [CompleteSpace F] [Algebra K F]
  {k : ℕ} {U : Set (Fin k → F)} (hU : U ∈ 𝓝 0)
  (B : σ → MvPowerSeries (Fin k) K)
  (hs : ∀ z ∈ U, ∀ i, Summable fun d ↦ ‖weightedEvalTerm (algebraMap K F) z (B i) d‖)
  (hn : ∀ z ∈ U, (fun i ↦ weightedEval (algebraMap K F) z (B i)) ≠ 0)

/-- The ideal sheaf of the reduced projective closure of the convergent image. -/
noncomputable def weightedEvalImageIdeal :
    (Proj (homogeneousSubmodule σ F)).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure
    (Set.range fun z : U ↦ projectivePoint F
      (fun i ↦ weightedEval (algebraMap K F) z.val (B i)) (hn z z.property)))

include hU hs in
/-- The projective closure of the convergent image is integral. -/
theorem isIntegral_weightedEvalImageIdeal :
    AlgebraicGeometry.IsIntegral (weightedEvalImageIdeal B hn).subscheme :=
  isIntegral_subscheme_vanishingIdeal
    (isIrreducible_range_projectivePoint_weightedEval hU B hs hn).closure

include hU hs in
/-- The homogeneous quotient over the ground field has the analytic image
closure as its scheme-theoretic inverse image. -/
theorem comap_ker_polyQuotientι_homogeneousRelations [PerfectField K] :
    (polyQuotientι σ K (homogeneousRelations K B)).ker.comap (projectiveCoeffMap σ K F) =
      weightedEvalImageIdeal B hn := by
  rw [ker_polyQuotientι, comap_projectiveVanishingIdeal]
  exact congrArg Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.ext
    (closure_range_projectivePoint_weightedEval hU B hs hn).symm)

include hU hs in
/-- The closure has the dimension of the single ground-field model. -/
theorem topologicalKrullDim_weightedEvalImageIdeal [PerfectField K] [Finite σ] :
    topologicalKrullDim (weightedEvalImageIdeal B hn).subscheme =
      topologicalKrullDim (polyQuotientι σ K (homogeneousRelations K B)).ker.subscheme := by
  rw [← comap_ker_polyQuotientι_homogeneousRelations hU B hs hn, ker_polyQuotientι,
    comap_projectiveVanishingIdeal]
  exact topologicalKrullDim_projectiveVanishingIdeal_map σ K F _

omit [CompleteSpace F] in
include hU hn in
/-- The closed subscheme defined by the homogeneous relations over the
ground field is integral. Nonvanishing at the origin makes the prime relevant. -/
theorem isIntegral_subscheme_homogeneousRelations :
    AlgebraicGeometry.IsIntegral (polyQuotientι σ K (homogeneousRelations K B)).ker.subscheme := by
  rw [ker_polyQuotientι]
  have hb : B ≠ 0 := by
    intro h
    apply hn 0 (mem_of_mem_nhds hU)
    funext i
    rw [h]
    exact weightedEval_zero _ _
  exact isIntegral_subscheme_projectiveVanishingIdeal _ _ _
    (irrelevant_not_le_homogeneousRelations hb)

include hU hs in
/-- The square exhibiting the analytic image closure as a base change of
the closed subscheme defined by the homogeneous relations is cartesian. -/
theorem isPullback_weightedEval [PerfectField K] :
    ∃ π : (weightedEvalImageIdeal B hn).subscheme ⟶
      (polyQuotientι σ K (homogeneousRelations K B)).ker.subscheme,
      IsPullback π ((weightedEvalImageIdeal B hn).subschemeι ≫
        Proj.toSpecCoeff (homogeneousSubmodule σ F))
        ((polyQuotientι σ K (homogeneousRelations K B)).ker.subschemeι ≫
          Proj.toSpecCoeff (homogeneousSubmodule σ K))
        (Spec.map (CommRingCat.ofHom (algebraMap K F))) := by
  rw [← comap_ker_polyQuotientι_homogeneousRelations hU B hs hn]
  exact ⟨_, (polyQuotientι σ K (homogeneousRelations K B)).ker.isPullback_subschemeMap_comap _
    (isPullback_projectiveCoeffMap σ K F)⟩

end MvPolynomial
