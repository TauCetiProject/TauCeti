/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.Bianchi.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Basic
import TauCeti.NumberTheory.Bianchi.Discrete
import TauCeti.NumberTheory.Bianchi.Torsion

/-!
# Bianchi principal congruence subgroups as Kleinian groups

For an imaginary quadratic field the Bianchi group is discrete
(`TauCeti.discreteTopology_bianchi_of_isTotallyComplex`), and a principal congruence subgroup
at a level containing neither `2` nor `3` is torsion free
(`TauCeti.isMulTorsionFree_bianchiGamma_of_finrank_le_two`). Hence such a principal congruence
subgroup is a torsion-free Kleinian group (`TauCeti.isTorsionFreeKleinian_bianchiGamma`):
it acts properly discontinuously and freely on hyperbolic three-space.
-/

public section

open NumberField
open scoped MatrixGroups

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- For an imaginary quadratic field `K`, the Bianchi principal congruence subgroup at a level
containing neither `2` nor `3` is a torsion-free Kleinian group: it is a subgroup of the discrete
group `bianchi K ι`, and it is torsion free. -/
theorem isTorsionFreeKleinian_bianchiGamma [IsTotallyComplex K] (ι : K →+* ℂ)
    (hK : Module.finrank ℚ K = 2) {I : Ideal (𝓞 K)} (h₂ : (2 : 𝓞 K) ∉ I) (h₃ : (3 : 𝓞 K) ∉ I) :
    (bianchiGamma K ι I).IsTorsionFreeKleinian := by
  have := discreteTopology_bianchi_of_isTotallyComplex ι hK
  have hle : bianchiGamma K ι I ≤ bianchi K ι := bianchiGamma_top K ι ▸ bianchiGamma_mono K ι le_top
  have := isMulTorsionFree_bianchiGamma_of_finrank_le_two ι hK.le h₂ h₃
  exact Subgroup.isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree.2
    ⟨.of_subset (s := (bianchi K ι : Set PSL(2, ℂ))) ‹_› hle, this⟩

end TauCeti
