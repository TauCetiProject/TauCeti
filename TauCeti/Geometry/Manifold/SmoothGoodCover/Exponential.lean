/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Cech
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Circle
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Constant.Exponential
public import TauCeti.Geometry.Manifold.SmoothGoodCover.ConstantSheaf
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Topology.Sheaves.SheafCondition.Sites

/-!
# The exponential sequences on the Čech complexes of a smooth good cover

Let `C` be a smooth good cover of a manifold `M` (`TauCeti.SmoothGoodCover`) and `p > 0`. This file
shows that the two exponential sequences of sheaves of abelian groups on `M`,

* the smooth sequence `0 → ℤ_M → C^∞(-, ℝ) → C^∞(-, ℝ/pℤ) → 0`
  (`TauCeti.smoothSheafAddCommGroup.exponentialShortComplex`), and
* the sequence `0 → ℤ → ℝ → ℝ/pℤ → 0` of constant sheaves
  (`CategoryTheory.Sheaf.constantAddCircleShortComplex`),

stay short exact on the native Čech complexes `Č(C, -)` of `C`
(`CategoryTheory.cechComplexFunctor C.openSet`), in every degree and on every ordered tuple of
indices, repetitions allowed. Writing `Hⁿ(C; F)` for the degree `n` cohomology of the Čech
complex `Č(C, F)`, their connecting maps

`δ_sm : Hⁿ(C; C^∞(-, ℝ/pℤ)) ⟶ Hⁿ⁺¹(C; ℤ_M)` and `δ_const : Hⁿ(C; ℝ/pℤ) ⟶ Hⁿ⁺¹(C; ℤ)`,

are Mathlib's connecting maps `CategoryTheory.ShortComplex.ShortExact.δ` of short exact sequences
of cochain complexes, so they are computed by lifting cochains: a cocycle `g` is lifted degreewise
to a cochain `f`, its alternating Čech coboundary `δf` comes from a cochain `c` of the left term,
and `δ [g] = [c]` (Mathlib's `CategoryTheory.ShortComplex.ShortExact.δ_apply`).

**Local lifts.** The Čech factor of a tuple `i` is the group of sections over the intersection
`C.openSet (i 0) ∩ ⋯ ∩ C.openSet (i n)`, which is either empty or smoothly contractible, hence
simply connected (`TauCeti.SmoothGoodCover.simplyConnectedSpace_pi_openSet`).

* On a simply connected open set every smooth function with values in `ℝ/pℤ` has a smooth
  logarithm (`TauCeti.smoothSheafAddCommGroup.coeAddCircle_app_surjective`), so the smooth
  sequence is surjective on every Čech factor
  (`TauCeti.SmoothGoodCover.coeAddCircle_app_pi_surjective`). A smooth circle-valued function on an
  arbitrary open set need not have a logarithm, for instance `z ↦ z` on the circle, and the
  intersections of a good cover are what make the lift global on each factor.
* On a connected open set every section of a constant sheaf is constant, and a constant in `ℝ/pℤ`
  lifts to a constant in `ℝ`, so the constant sequence is surjective on every Čech factor as well
  (`TauCeti.SmoothGoodCover.constantSheaf_map_hom_app_pi_surjective`).

Over an empty intersection every factor is zero. Together with the left exactness of sections of
sheaves (`CategoryTheory.Sheaf.shortExact_map_sheafSections_of_surjective`), this gives the short
exactness of both sequences on every Čech factor, hence of the sequences of Čech complexes
(`TauCeti.CategoryTheory.shortExact_map_cechComplexFunctor`).

**The comparison.** Including constant functions into smooth functions maps the constant sequence
to the smooth one (`TauCeti.smoothSheafAddCommGroup.constantAddCircleToExponential`), with the
identity of `ℤ` read through `ℤ_M`. By naturality of connecting maps, in every degree `n`,

`δ_sm ∘ Hⁿ(j) = Hⁿ⁺¹(ℤ ≅ ℤ_M) ∘ δ_const : Hⁿ(C; ℝ/pℤ) ⟶ Hⁿ⁺¹(C; ℤ_M)`

(`TauCeti.SmoothGoodCover.δ_cechComplex_exponentialShortComplex_naturality`), where `j` is the
inclusion of the constant sheaf `ℝ/pℤ` into the smooth functions. The map `Hⁿ(j)` need not be an
isomorphism. This is the fixed-cover form of
`TauCeti.smoothSheafAddCommGroup.δ_exponentialShortComplex_map_ofConstantSheaf` for sheaf
cohomology. In degree one, `δ_sm` sends the class of the circle-valued transition cocycle of a
principal circle bundle trivialized over `C` to the integral class through which its first Chern
class is read off.

**The positive degrees.** On a Hausdorff, `σ`-compact finite-dimensional manifold the Čech complex
of `C^∞(-, ℝ)` has no cohomology in positive degrees
(`TauCeti.smoothSheafAddCommGroup.isZero_homology_cechComplex_succ`), so `δ_sm` is an
epimorphism in every degree (`TauCeti.SmoothGoodCover.epi_δ_cechComplex_exponentialShortComplex`)
and an isomorphism `Hⁿ(C; C^∞(-, ℝ/pℤ)) ≅ Hⁿ⁺¹(C; ℤ_M)` for `n ≥ 1`
(`TauCeti.SmoothGoodCover.isIso_δ_cechComplex_exponentialShortComplex`). This is the fixed-cover
form of `TauCeti.smoothSheafAddCommGroup.exponentialδAddEquiv`.

**Values in the circle.** Transported along the isomorphism
`C^∞(-, ℝ/pℤ) ≅ C^∞(-, Circle)` induced by `[t] ↦ exp (2π i t / p)`
(`TauCeti.smoothSheafAddCommGroup.exponentialShortComplexIsoCircle`), the same holds for the
sequence `0 → ℤ_M → C^∞(-, ℝ) → C^∞(-, Circle) → 0`, whose third term carries the transition
functions of principal circle bundles: it is short exact on the Čech complexes of `C`
(`TauCeti.SmoothGoodCover.shortExact_cechComplex_circleExponentialShortComplex`), and its connecting
map is an isomorphism `Hⁿ(C; C^∞(-, Circle)) ≅ Hⁿ⁺¹(C; ℤ_M)` for `n ≥ 1`
(`TauCeti.SmoothGoodCover.isIso_δ_cechComplex_circleExponentialShortComplex`).

## Main results

* `TauCeti.SmoothGoodCover.shortExact_cechComplex_exponentialShortComplex` and
  `TauCeti.SmoothGoodCover.shortExact_cechComplex_constantAddCircleShortComplex`: the smooth and
  the constant exponential sequences are short exact on the Čech complexes of `C`.
* `TauCeti.SmoothGoodCover.δ_cechComplex_exponentialShortComplex_naturality`: the square
  `δ_sm ∘ Hⁿ(j) = δ_const` on the Čech cohomology of `C`.
* `TauCeti.SmoothGoodCover.epi_δ_cechComplex_exponentialShortComplex` and
  `TauCeti.SmoothGoodCover.isIso_δ_cechComplex_exponentialShortComplex`: `δ_sm` is onto in every
  degree and an isomorphism in positive degrees.
* `TauCeti.SmoothGoodCover.shortExact_cechComplex_circleExponentialShortComplex` and
  `TauCeti.SmoothGoodCover.isIso_δ_cechComplex_circleExponentialShortComplex`: the same for the
  exponential sequence with values in `Circle`.

## References

* Liviu I. Nicolaescu, *Lectures on the Geometry of Manifolds*, third edition, World Scientific,
  2021, Theorem 7.5.28 (naturality of connecting maps) and Remark 8.2.2 (the smooth exponential
  sequence and its Čech connecting map).
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §5 and
  §10 (Čech cohomology of good covers).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothGoodCover

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] (C : SmoothGoodCover IM (M := M))

variable (p : ℝ) [Fact (0 < p)]

/-- **Smooth logarithms on the tuple intersections of a smooth good cover.** Over every finite
intersection of members of a smooth good cover, every smooth function with values in `ℝ/pℤ` is the
class of a smooth real function. -/
theorem coeAddCircle_app_pi_surjective {n : ℕ} (i : Fin (n + 1) → C.Index) :
    Function.Surjective ((smoothSheafAddCommGroup.coeAddCircle IM M p).hom.app
      (op (∏ᶜ fun j ↦ C.openSet (i j) : Opens (TopCat.of M)))) :=
  TopCat.Sheaf.surjective_app_of_nonempty_imp _ fun hW ↦
    have := C.simplyConnectedSpace_pi_openSet i hW
    smoothSheafAddCommGroup.coeAddCircle_app_surjective

/-- **The smooth exponential sequence on the Čech complexes of a smooth good cover.** The sequence
`0 → Č(C; ℤ_M) → Č(C; C^∞(-, ℝ)) → Č(C; C^∞(-, ℝ/pℤ)) → 0` of Čech complexes is short exact. -/
theorem shortExact_cechComplex_exponentialShortComplex :
    (((smoothSheafAddCommGroup.exponentialShortComplex IM M p).map
      (sheafToPresheaf _ _)).map
        (cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet)).ShortExact :=
  CategoryTheory.shortExact_map_cechComplexFunctor _ _ fun _ i ↦
    Sheaf.shortExact_map_sheafSections_of_surjective
      (smoothSheafAddCommGroup.exponentialShortComplex_shortExact IM M p) _
      (C.coeAddCircle_app_pi_surjective p i)

/-- **The constant exponential sequence on the Čech complexes of a smooth good cover.** The
sequence `0 → Č(C; ℤ) → Č(C; ℝ) → Č(C; ℝ/pℤ) → 0` of Čech complexes of constant sheaves is short
exact. -/
theorem shortExact_cechComplex_constantAddCircleShortComplex :
    (((Sheaf.constantAddCircleShortComplex (Opens.grothendieckTopology (TopCat.of M)) p).map
      (sheafToPresheaf _ _)).map
        (cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet)).ShortExact :=
  CategoryTheory.shortExact_map_cechComplexFunctor _ _ fun _ i ↦
    Sheaf.shortExact_map_sheafSections_of_surjective
      (Sheaf.constantAddCircleShortComplex_shortExact _ (Fact.out : 0 < p).ne') _
      (C.constantSheaf_map_hom_app_pi_surjective (QuotientAddGroup.mk'_surjective _) i)

/-- **The circle-valued exponential sequence on the Čech complexes of a smooth good cover.** The
sequence `0 → Č(C; ℤ_M) → Č(C; C^∞(-, ℝ)) → Č(C; C^∞(-, Circle)) → 0` of Čech complexes, with
second map `f ↦ exp (2π i f / p)`, is short exact. -/
theorem shortExact_cechComplex_circleExponentialShortComplex :
    (((smoothSheafAddCommGroup.circleExponentialShortComplex IM M p).map
      (sheafToPresheaf _ _)).map
        (cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet)).ShortExact :=
  ShortComplex.shortExact_of_iso
    ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).mapShortComplex.mapIso
      ((sheafToPresheaf _ _).mapShortComplex.mapIso
        (smoothSheafAddCommGroup.exponentialShortComplexIsoCircle IM M p)))
    (C.shortExact_cechComplex_exponentialShortComplex p)

/-- **The Čech connecting maps of the constant and smooth exponential sequences agree.** On the
Čech cohomology of a smooth good cover `C`, in every degree `n`, the smooth exponential connecting
map `δ_sm : Hⁿ(C; C^∞(-, ℝ/pℤ)) ⟶ Hⁿ⁺¹(C; ℤ_M)` after the map induced by the inclusion `j` of
constant into smooth functions is the constant-coefficient connecting map
`δ_const : Hⁿ(C; ℝ/pℤ) ⟶ Hⁿ⁺¹(C; ℤ)` read in `Hⁿ⁺¹(C; ℤ_M)`:
`δ_sm ∘ Hⁿ(j) = δ_const`. -/
@[reassoc]
theorem δ_cechComplex_exponentialShortComplex_naturality (n : ℕ) :
    HomologicalComplex.homologyMap
        ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).map
          (smoothSheafAddCommGroup.ofConstantSheaf IM 𝓘(ℝ) M (AddCircle p)).hom) n ≫
      (C.shortExact_cechComplex_exponentialShortComplex p).δ n (n + 1) rfl =
    (C.shortExact_cechComplex_constantAddCircleShortComplex p).δ n (n + 1) rfl ≫
      HomologicalComplex.homologyMap
        ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).map
          (TopCat.constantSheafIsoLocallyConstant (TopCat.of M) ℤ).hom.hom) (n + 1) :=
  (HomologicalComplex.HomologySequence.δ_naturality
    ((cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).mapShortComplex.map
      ((sheafToPresheaf _ _).mapShortComplex.map
        (smoothSheafAddCommGroup.constantAddCircleToExponential IM M p)))
    (C.shortExact_cechComplex_constantAddCircleShortComplex p)
    (C.shortExact_cechComplex_exponentialShortComplex p) n (n + 1) rfl).symm

section Acyclic

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The smooth exponential connecting map is onto on the Čech cohomology of a good cover.** On a
Hausdorff, `σ`-compact finite-dimensional manifold, for every smooth good cover `C` and every `n`,
the connecting map `δ_sm : Hⁿ(C; C^∞(-, ℝ/pℤ)) ⟶ Hⁿ⁺¹(C; ℤ_M)` is an epimorphism, since the Čech
cohomology `Hⁿ⁺¹(C; C^∞(-, ℝ))` vanishes. -/
theorem epi_δ_cechComplex_exponentialShortComplex (n : ℕ) :
    Epi ((C.shortExact_cechComplex_exponentialShortComplex p).δ n (n + 1) rfl) :=
  (C.shortExact_cechComplex_exponentialShortComplex p).epi_δ _ _ _
    (smoothSheafAddCommGroup.isZero_homology_cechComplex_succ IM ℝ C.openSet
      C.isOpenCover n)

/-- **The smooth exponential connecting map is an isomorphism in positive degrees on the Čech
cohomology of a good cover.** On a Hausdorff, `σ`-compact finite-dimensional manifold, for every
smooth good cover `C` and every `n ≥ 1`, the connecting map
`δ_sm : Hⁿ(C; C^∞(-, ℝ/pℤ)) ⟶ Hⁿ⁺¹(C; ℤ_M)` is an isomorphism, since the Čech cohomology of
`C^∞(-, ℝ)` vanishes in positive degrees. For `n = 1` it identifies `H¹(C; C^∞(-, ℝ/pℤ))`, the
group of classes of smooth circle-valued Čech `1`-cocycles on `C`, with `H²(C; ℤ_M)`. -/
theorem isIso_δ_cechComplex_exponentialShortComplex {n : ℕ} (hn : 0 < n) :
    IsIso ((C.shortExact_cechComplex_exponentialShortComplex p).δ n (n + 1) rfl) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (C.shortExact_cechComplex_exponentialShortComplex p).isIso_δ _ _ _
    (smoothSheafAddCommGroup.isZero_homology_cechComplex_succ IM ℝ C.openSet
      C.isOpenCover m)
    (smoothSheafAddCommGroup.isZero_homology_cechComplex_succ IM ℝ C.openSet
      C.isOpenCover (m + 1))

/-- **The connecting map of the circle-valued exponential sequence is an isomorphism in positive
degrees on the Čech cohomology of a good cover.** On a Hausdorff, `σ`-compact finite-dimensional
manifold, for every smooth good cover `C` and every `n ≥ 1`, the connecting map
`Hⁿ(C; C^∞(-, Circle)) ⟶ Hⁿ⁺¹(C; ℤ_M)` of `0 → ℤ_M → C^∞(-, ℝ) → C^∞(-, Circle) → 0`, with
second map `f ↦ exp (2π i f / p)`, is an isomorphism. For `n = 1` it identifies the classes of
smooth circle-valued Čech `1`-cocycles on `C` with `H²(C; ℤ_M)`. -/
theorem isIso_δ_cechComplex_circleExponentialShortComplex {n : ℕ} (hn : 0 < n) :
    IsIso ((C.shortExact_cechComplex_circleExponentialShortComplex p).δ n (n + 1) rfl) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (C.shortExact_cechComplex_circleExponentialShortComplex p).isIso_δ _ _ _
    (smoothSheafAddCommGroup.isZero_homology_cechComplex_succ IM ℝ C.openSet
      C.isOpenCover m)
    (smoothSheafAddCommGroup.isZero_homology_cechComplex_succ IM ℝ C.openSet
      C.isOpenCover (m + 1))

end Acyclic

end SmoothGoodCover

end TauCeti
