/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.FiniteSet
import TauCeti.AlgebraicGeometry.Morphisms.Affine.QuasiAffine

/-!
# Line bundles with a finite-dimensional space of sections

Let `L` be a line bundle on a scheme `X` over a field `k`, such that the nonvanishing loci of the
global sections of `L` form a basis of the topology. Then `Γ(X, L)` is finite-dimensional over `k`
only if `X` is finite over `k`
(`InvertibleSheaf.finiteDimensional_sections_iff_of_isBasis_nonvanishingLocus`). In particular it is
infinite-dimensional if `X` has positive dimension
(`InvertibleSheaf.not_finiteDimensional_sections_of_isBasis_nonvanishingLocus`).

The hypothesis on `L` holds for every line bundle on a quasi-affine scheme, and for every ample line
bundle on a perfect scheme. It fails for `𝒪(1)` on the projective line, whose space of sections has
dimension two.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X) (k : Type u) [Field k] [X.Over (Spec (.of k))]
  (h : Opens.IsBasis (Set.range fun s : Γ(L.obj, ⊤) ↦ L.obj.nonvanishingLocus s))

include h

/-- **Finite-dimensional spaces of sections.** Let `L` be a line bundle on a scheme `X` over a field
`k`, such that the nonvanishing loci of the global sections of `L` form a basis of the topology. The
space of global sections of `L` is finite-dimensional over `k` exactly when `X` is finite over
`k`. -/
theorem finiteDimensional_sections_iff_of_isBasis_nonvanishingLocus :
    FiniteDimensional k Γ(L.obj, ⊤) ↔ IsFinite (X ↘ Spec (.of k)) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · -- `X` has finitely many points, so some section `s` of `L` vanishes nowhere. Hence `𝒪_X` is
    -- ample, and multiplication by `s` embeds the global functions on `X` in the sections of `L`.
    have := L.finite_of_isBasis_nonvanishingLocus k h
    obtain ⟨s, hs⟩ := L.exists_nonvanishingLocus_eq_top_of_isBasis_nonvanishingLocus h
    have : X.IsQuasiAffine := LineBundleClass.isAmple_one_iff.mp <|
      (mk_eq_one_iff_exists_nonvanishingLocus_eq_top L).mpr ⟨s, hs⟩ ▸
        LineBundleClass.isAmple_of_isBasis_nonvanishingLocus h
    let _ : Algebra k Γ(X, ⊤) := (Modules.baseRingToGlobalSections k X).toAlgebra
    have := IsScalarTower.of_compHom k Γ(X, ⊤) Γ(L.obj, ⊤)
    have : Module.Finite k Γ(X, ⊤) :=
      .of_injective ((LinearMap.toSpanSingleton Γ(X, ⊤) Γ(L.obj, ⊤) s).restrictScalars k)
        (Modules.injective_smul_of_le_nonvanishingLocus hs.ge)
    have : IsArtinianRing Γ(X, ⊤) := .of_finite k _
    have hfin := RingHom.finite_algebraMap.mpr ‹Module.Finite k Γ(X, ⊤)›
    rw [RingHom.algebraMap_toAlgebra,
      ← CommRingCat.hom_ofHom (Modules.baseRingToGlobalSections k X),
      Modules.ofHom_baseRingToGlobalSections] at hfin
    exact .of_isQuasiAffine_of_finite_appTop _ <|
      (RingHom.finite_respectsIso.cancel_left_isIso _ _).mp hfin
  · have := Scheme.Modules.finite_cohomology_of_isProper k L.obj 0
    exact .equiv (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X L.obj)

/-- Let `X` be a scheme of positive dimension over a field `k` and let `L` be a line bundle on `X`,
such that the nonvanishing loci of the global sections of `L` form a basis of the topology. The
space of global sections of `L` has infinite dimension over `k`. -/
theorem not_finiteDimensional_sections_of_isBasis_nonvanishingLocus
    (hX : 0 < topologicalKrullDim X) : ¬ FiniteDimensional k Γ(L.obj, ⊤) := fun hL ↦ by
  have := (L.finiteDimensional_sections_iff_of_isBasis_nonvanishingLocus k h).mp hL
  have := IsLocallyArtinian.of_locallyQuasiFinite (X ↘ Spec (.of k))
  exact (topologicalKrullDim_zero_of_discreteTopology X).not_gt hX

end TauCeti.AlgebraicGeometry.InvertibleSheaf
