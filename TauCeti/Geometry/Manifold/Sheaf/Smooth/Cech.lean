/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Basic
public import TauCeti.Topology.Sheaves.Cech.Colimit
import TauCeti.Geometry.Manifold.Sheaf.Smooth.Cohomology
import TauCeti.Topology.Sheaves.Cech.Fine

/-!
# The sheaf of smooth functions has no higher Čech cohomology

Let `M` be a Hausdorff, `σ`-compact real manifold, modelled on a finite-dimensional space, and let
`V` be a normed space over a normed field `𝕜` which is a normed `ℝ`-algebra. This file shows that
the sheaf `TauCeti.smoothSheafModule I M 𝕜 V` of smooth `V`-valued functions is acyclic for every
open cover of `M`: the augmented Čech complex `0 ⟶ ℰ(M) ⟶ Č⁰(U, ℰ) ⟶ Č¹(U, ℰ) ⟶ ⋯` is exact.
Hence its Čech cohomology vanishes in every positive degree, while in degree `0` it is the space of
global smooth functions (`TauCeti.Topology.cechCohomologyZeroIso`). For a Riemann surface, viewed
as a real surface, and `𝕜 = V = ℂ`, this is the vanishing `H¹(X, ℰ) = 0` used with the
Dolbeault lemma to compute `H¹(X, 𝒪)` on discs.

Multiplication by the functions of a smooth partition of unity `ρ i` subordinate to the cover `U` is
a partition of unity of this sheaf (`SmoothPartitionOfUnity.isPartitionOfUnity_smoothSheafModule`),
so the Čech acyclicity of sheaves with a partition of unity
(`TopCat.Sheaf.IsPartitionOfUnity.quasiIso_cechAugmentation`) applies. In cochain terms this is the
classical contracting homotopy `(h c)_{i₀ ⋯ iₙ} = ∑ₖ ρ k • c_{k i₀ ⋯ iₙ}`.

## Main results

* `TauCeti.smoothSheafModule.quasiIso_cechAugmentation`: the sheaf of smooth functions is acyclic
  for every open cover.
* `TauCeti.smoothSheafModule.isZero_cechCohomology_obj_succ`: the Čech cohomology of the sheaf of
  smooth functions vanishes in every positive degree.
* `TauCeti.smoothSheafAddCommGroup.isZero_homology_cechComplex_succ`: the Čech complex of Mathlib's
  sheaf of abelian groups `smoothSheafAddCommGroup` for any open cover has no cohomology in
  positive degrees.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  Theorem 12.6 (`H¹(X, ℰ) = 0`, by the same partition-of-unity formula).
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer, 1982, Proposition 8.5 (the contracting homotopy of the Čech complex of a sheaf with
  partitions of unity, in all degrees).
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

universe u v

namespace smoothSheafModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]

/-! ### Čech acyclicity -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

variable (I 𝕜 V) in
/-- **The sheaf of smooth functions is acyclic for every open cover.** For an open cover `U` of a
Hausdorff, `σ`-compact manifold modelled on a finite-dimensional space, the augmented Čech complex
`0 ⟶ ℰ(M) ⟶ Č⁰(U, ℰ) ⟶ Č¹(U, ℰ) ⟶ ⋯` of the sheaf `ℰ` of smooth `V`-valued functions is exact. -/
theorem quasiIso_cechAugmentation {ι : Type u} (U : ι → Opens (TopCat.of M))
    (hU : IsOpenCover U) :
    QuasiIso (CategoryTheory.cechAugmentation U isTerminalTop (smoothSheafModule I M 𝕜 V).obj) := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i ↦ (U i : Set M)) (fun i ↦ (U i).isOpen) hU.iSup_set_eq_univ.ge
  exact (ρ.isPartitionOfUnity_smoothSheafModule hρ 𝕜 V).quasiIso_cechAugmentation

variable (I M 𝕜 V) in
/-- **The sheaf of smooth functions has no higher Čech cohomology.** On a Hausdorff, `σ`-compact
manifold modelled on a finite-dimensional space, the Čech cohomology of the sheaf of smooth
`V`-valued functions vanishes in every positive degree. -/
theorem isZero_cechCohomology_obj_succ (n : ℕ) :
    IsZero ((Topology.cechCohomology (TopCat.of M) (ModuleCat.{max u v} 𝕜) (n + 1)).obj
      (smoothSheafModule I M 𝕜 V).obj) :=
  CategoryTheory.isZero_cechCohomology_obj_succ_of_quasiIso _ _ n isTerminalTop _ fun U ↦
    quasiIso_cechAugmentation I 𝕜 V U.opens U.isOpenCover

end smoothSheafModule

/-! ### The sheaf of abelian groups of smooth functions -/

namespace smoothSheafAddCommGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The sheaf of abelian groups of smooth functions has no higher Čech cohomology on any cover.**
For an open cover `U` of a Hausdorff, `σ`-compact manifold modelled on a finite-dimensional space,
the Čech complex `Č(U, C^∞(-, V))` of the presheaf of abelian groups of smooth `V`-valued functions
has zero cohomology in every positive degree. -/
theorem isZero_homology_cechComplex_succ {ι : Type u}
    (U : ι → Opens (TopCat.of M)) (hU : IsOpenCover U) (n : ℕ) :
    IsZero (((cechComplexFunctor U).obj
      (smoothSheafAddCommGroup I 𝓘(ℝ, V) M V).obj).homology (n + 1)) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 <|
    ((CategoryTheory.quasiIso_cechAugmentation_iff U isTerminalTop _).1
      (TopCat.Sheaf.quasiIso_cechAugmentation_of_isFine
        (smoothSheafAddCommGroup I 𝓘(ℝ, V) M V) U hU.iSup_eq_top)).2 n

end smoothSheafAddCommGroup

end TauCeti
