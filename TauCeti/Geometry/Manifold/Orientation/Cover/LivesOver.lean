/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.LivesOver
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import TauCeti.Geometry.Manifold.Orientation.Cover.FundamentalClass
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology.Twisted

/-!
# The twisted fundamental class lives over the fundamental class, and generates locally

Let `M` be a compact boundaryless smooth manifold of dimension `n + 1`, orientable or not, with
orientation double cover `π : M' → M` and orientation-twisted fundamental class
`[M]_or ∈ Hₙ₊₁(M; o(TM))` (`TauCeti.Manifold.OrientationCover.twistedFundamentalClass`). This file
shows that `[M]_or` lives over the fundamental class of `M` at every point `b`: its localization

`Hₙ₊₁(M; o(TM)) → Hₙ₊₁(M, M ∖ {b}; o(TM))`

is nonzero
(`TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_id_twistedFundamentalClass`).
More generally, for any map `p : M → N` and any `b` in its range, the localization
`Hₙ₊₁(M; o(TM)) → Hₙ₊₁(M, M ∖ p⁻¹(b); o(TM))` of `[M]_or` is nonzero
(`TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_twistedFundamentalClass`).
These are instances of `TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`, which is
stated for an arbitrary local system `K`. Here `K` is `o(TM)`, so the statement makes sense even
when `M` has no integral fundamental class: for a compact connected `M` with no homological
orientation, such as `ℝP²`, the integral top homology `Hₙ₊₁(M; ℤ)` vanishes
(`TauCeti.subsingleton_singularHomology_of_isEmpty_homologicalOrientation`).

The proof reads `[M]_or` on the cover. Reading functions on the fibres of `π` as formal sums of
sheets carries `[M]_or` to the class of `[M']` in the homology of `M` twisted by the permutation
local system `ℤ[π⁻¹ x]`, and localization commutes with this change of coefficients. Relative to
the complement of the fibre `p⁻¹(b)`, the twisted homology of `M` with coefficients in `ℤ[π⁻¹ x]`
is the relative singular homology of `(M', M' ∖ π⁻¹(p⁻¹(b)))`, compatibly with the absolute
comparison (`IsCoveringMap.singularHomologyπ_comp_singularPairHomologyPermutationIso_hom`). So the
localization of `[M]_or` at `b` vanishes only if the image of `[M']` in
`Hₙ₊₁(M', M' ∖ π⁻¹(p⁻¹(b)); ℤ)` does, and then so does its further image in the local homology
`Hₙ₊₁(M', M' ∖ {x}; ℤ)` at a point `x` over `p⁻¹(b)`. That image is the local orientation of `M'`
at `x`, which is nonzero.

At a single point `b` more is true: the localization of `[M]_or` generates
`Hₙ₊₁(M, M ∖ {b}; o(TM))`
(`TauCeti.Manifold.OrientationCover.span_fiberLocalization_twistedFundamentalClass_eq_top`), so
`[M]_or` is a fundamental class with coefficients twisted by `o(TM)`, in the sense of Hatcher,
Section 3.H. That group is the fibre of `o(TM)` at `b`
(`TauCeti.TopCat.twistedHomologyComplSingletonIso`), a copy of `ℤ`, and so is the local homology
`Hₙ₊₁(M', M' ∖ {x}; ℤ)` of the cover at a point `x` over `b`. The comparison above, followed by
restriction to `x`, is a linear map between these two copies of `ℤ` which sends the localization of
`[M]_or` to the local image of `[M']`, a generator since `[M']` is a fundamental class
(`TauCeti.Manifold.OrientationCover.isFundamentalClass_coverFundamentalClass`). A class whose image
under such a map generates is itself a generator
(`LinearMap.span_singleton_eq_top_of_span_singleton_apply_eq_top`).

## Main results

* `TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_twistedFundamentalClass`: the
  orientation-twisted fundamental class lives over the fundamental class along any map, at every
  point of its range.
* `TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_id_twistedFundamentalClass`: the
  orientation-twisted fundamental class lives over the fundamental class at every point.
* `TauCeti.Manifold.OrientationCover.span_fiberLocalization_twistedFundamentalClass_eq_top`: its
  localization at every point generates the twisted local homology there.
* `TauCeti.Manifold.OrientationCover.isFundamentalClass_coverFundamentalClass`: the fundamental
  class of the orientation cover with integer coefficients is a fundamental class.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H, the orientation
  local system and the fundamental class of a nonorientable manifold with twisted coefficients.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Definition 2.3).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module TauCeti.LocalCoefficientSystem
open scoped Manifold

namespace TauCeti.Manifold.OrientationCover

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ}
  (hE : finrank ℝ E = n + 1) [CompactSpace M]

/-- The fundamental class `[M']` of the orientation cover, with coefficients in `ℤ`, is a
fundamental class: its image in the local homology of the cover at every point generates it. -/
theorem isFundamentalClass_coverFundamentalClass :
    IsFundamentalClass (coverFundamentalClass M hE) := by
  rw [coverFundamentalClass_def, uliftIntHomologyIso_hom]
  exact (isFundamentalClass_singularHomologyFunctor_map_app_iff uliftIntIso _).2
    ((homologicalOrientation hE).isFundamentalClass_fundamentalClass hE)

/-- The image of the fundamental class `[M']` of the orientation cover in the relative homology
`Hₙ₊₁(M', M' ∖ π⁻¹(p⁻¹(b)); ℤ)` is nonzero for a map `p : M → N` and a point `b` in its range: its
further image in the local homology at a point of the cover over `p⁻¹(b)` is a local
orientation. -/
private theorem singularHomologyπ_coverFundamentalClass_ne_zero {N : Type*} (p : M → N) {b : N}
    (hb : b ∈ Set.range p) :
    ((TopPair.ofSubset (projHom (E := E) M ⁻¹' (p ⁻¹' {b})ᶜ)).singularHomologyπ
      (ModuleCat.of ℤ ℤ) (n + 1)).hom (coverFundamentalClass M hE) ≠ 0 := by
  obtain ⟨a, rfl⟩ := hb
  obtain ⟨x, hx⟩ := VectorBundleOrientationCover.surjective_proj (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : M → Type)) (Fintype.card_fin _) a
  have hloc := (isFundamentalClass_coverFundamentalClass hE).singularHomologyToLocalHomology_ne_zero
    hE x
  intro h
  apply hloc
  -- The point `x` lies in the fibre over `p⁻¹(b)`, so the local image at `x` factors through the
  -- relative class over the complement of the fibre.
  have hx' : ({x} : Set (OrientationCover 𝓘(ℝ, E) M)) ⊆ projHom (E := E) M ⁻¹' (p ⁻¹' {p a}) :=
    Set.singleton_subset_iff.2 (congrArg p hx)
  rw [singularHomologyToLocalHomology_eq_singularHomologyπ]
  exact (singularHomologyπ_localHomologyRestriction_apply _ hx' _ _).symm.trans
    ((congrArg (localHomologyRestriction (ModuleCat.of ℤ ℤ) hx' (n + 1)).hom h).trans
      (map_zero _))

/-- **The twisted fundamental class lives over the fundamental class along any map**: for a map
`p : M → N` and a point `b` in its range, the localization
`Hₙ₊₁(M; o(TM)) → Hₙ₊₁(M, M ∖ p⁻¹(b); o(TM))` sends the orientation-twisted fundamental class
`[M]_or` to a nonzero class. This holds whether or not `M` is orientable. -/
theorem livesOverFundamentalClass_twistedFundamentalClass {N : Type*} (p : M → N) {b : N}
    (hb : b ∈ Set.range p) :
    ((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck).LivesOverFundamentalClass p b
        (twistedFundamentalClass M hE) := by
  refine LivesOverFundamentalClass.of_twistedHomologyCoefficientMap
    ((isCoveringMap_projHom E M).signLocalSystemToPermutation ℤ
      VectorBundleOrientationCover.proj_comp_deck (finite_preimage_projHom M)) ?_
  -- Read on the cover, the twisted fundamental class is `[M']`.
  have hcover := congrArg ((isCoveringMap_projHom E M).singularHomologyPermutationIso ℤ
    (n + 1)).hom.hom (singularHomologyPermutationIso_inv_twistedFundamentalClass hE)
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] at hcover
  -- Relative to the complement of the fibre, the homology of `M` twisted by the permutation system
  -- is the relative homology of the cover, so a vanishing localization would kill the image of
  -- `[M']`.
  refine (LocalCoefficientSystem.livesOverFundamentalClass_iff
    ((isCoveringMap_projHom E M).permutationLocalSystem ℤ) p b _).2 fun h ↦ ?_
  refine singularHomologyπ_coverFundamentalClass_ne_zero hE p hb <|
    (ModuleCat.mono_iff_injective ((isCoveringMap_projHom E M).singularPairHomologyPermutationIso
      ℤ (p ⁻¹' {b})ᶜ (n + 1)).hom).1 inferInstance ?_
  exact (congrArg (fun φ ↦ φ.hom (coverFundamentalClass M hE))
    ((isCoveringMap_projHom E M).singularHomologyπ_comp_singularPairHomologyPermutationIso_hom ℤ
      (p ⁻¹' {b})ᶜ (n + 1))).trans <|
    ((congrArg _ hcover.symm).trans h).trans (map_zero (ModuleCat.Hom.hom
      ((isCoveringMap_projHom E M).singularPairHomologyPermutationIso ℤ (p ⁻¹' {b})ᶜ
        (n + 1)).hom)).symm

/-- **The twisted fundamental class lives over the fundamental class at every point**: the
localization `Hₙ₊₁(M; o(TM)) → Hₙ₊₁(M, M ∖ {b}; o(TM))` sends the orientation-twisted fundamental
class `[M]_or` to a nonzero class, for every point `b` of `M`. This holds whether or not `M` is
orientable. -/
theorem livesOverFundamentalClass_id_twistedFundamentalClass (b : M) :
    ((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck).LivesOverFundamentalClass (id : M → M) b
        (twistedFundamentalClass M hE) :=
  livesOverFundamentalClass_twistedFundamentalClass hE id ⟨b, rfl⟩

/-- Reading the localization of `[M]_or` at `b` on the cover, at a point `x` of the cover over
`b`, gives the local image of `[M']` at `x`: changing the coefficients from `o(TM)` to the
permutation local system `ℤ[π⁻¹ y]`, identifying the homology of `M` relative to `M ∖ {b}` with
these coefficients with the homology of `(M', M' ∖ π⁻¹(b))`, and restricting to the local homology
of the cover at `x` sends the localization of `[M]_or` to the image of `[M']` in
`Hₙ₊₁(M', M' ∖ {x}; ℤ)`. -/
private theorem localHomologyRestriction_fiberLocalization_twistedFundamentalClass {b : M}
    {x : OrientationCover 𝓘(ℝ, E) M} (hx : projHom M x = b) :
    (localHomologyRestriction (ModuleCat.of ℤ ℤ)
        (Set.singleton_subset_iff.2 hx : {x} ⊆ projHom (E := E) M ⁻¹' (id ⁻¹' {b})) (n + 1)).hom
      (((isCoveringMap_projHom E M).singularPairHomologyPermutationIso ℤ (id ⁻¹' {b})ᶜ
          (n + 1)).inv.hom
        ((TopPair.twistedHomologyCoefficientMap _
            ((isCoveringMap_projHom E M).signLocalSystemToPermutation ℤ
              VectorBundleOrientationCover.proj_comp_deck (finite_preimage_projHom M))
            (n + 1)).hom
          ((((isCoveringMap_projHom E M).signLocalSystem ℤ _
            VectorBundleOrientationCover.proj_comp_deck).fiberLocalization (id : M → M) b
              (n + 1)).hom (twistedFundamentalClass M hE)))) =
      singularHomologyToLocalHomology (ModuleCat.of ℤ ℤ) x (n + 1)
        (coverFundamentalClass M hE) := by
  set η := (isCoveringMap_projHom E M).signLocalSystemToPermutation ℤ
    VectorBundleOrientationCover.proj_comp_deck (finite_preimage_projHom M)
  set eP := (isCoveringMap_projHom E M).singularPairHomologyPermutationIso ℤ (id ⁻¹' {b})ᶜ (n + 1)
  -- Read on the cover, the twisted fundamental class is `[M']`.
  have hcover : (twistedHomologyCoefficientMap η (n + 1)).hom (twistedFundamentalClass M hE) =
      ((isCoveringMap_projHom E M).singularHomologyPermutationIso ℤ (n + 1)).hom.hom
        (coverFundamentalClass M hE) := by
    rw [← singularHomologyPermutationIso_inv_twistedFundamentalClass hE, ← ModuleCat.comp_apply,
      Iso.inv_hom_id, ModuleCat.id_apply]
  -- Localization commutes with the change of coefficients and with the comparison with the cover.
  have hnat := congrArg (fun φ ↦ φ.hom (twistedFundamentalClass M hE))
    (twistedHomologyCoefficientMap_comp_fiberLocalization η (id : M → M) b (n + 1))
  have hπ : eP.hom.hom (((TopPair.ofSubset (projHom (E := E) M ⁻¹' (id ⁻¹' {b})ᶜ)).singularHomologyπ
      (ModuleCat.of ℤ ℤ) (n + 1)).hom (coverFundamentalClass M hE)) =
      (((isCoveringMap_projHom E M).permutationLocalSystem ℤ).fiberLocalization (id : M → M) b
        (n + 1)).hom (((isCoveringMap_projHom E M).singularHomologyPermutationIso ℤ (n + 1)).hom.hom
          (coverFundamentalClass M hE)) :=
    congrArg (fun φ ↦ φ.hom (coverFundamentalClass M hE))
      ((isCoveringMap_projHom E M).singularHomologyπ_comp_singularPairHomologyPermutationIso_hom ℤ
        (id ⁻¹' {b})ᶜ (n + 1))
  have hinv (y) : eP.inv.hom (eP.hom.hom y) = y := by
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  rw [← hnat, hcover, ← hπ, hinv]
  exact (singularHomologyToLocalHomology_eq_localHomologyRestriction (ModuleCat.of ℤ ℤ)
    (Set.mem_preimage.2 hx) _).symm

/-- **The twisted fundamental class generates the twisted local homology at every point**: the
localization `Hₙ₊₁(M; o(TM)) → Hₙ₊₁(M, M ∖ {b}; o(TM))` sends the orientation-twisted fundamental
class `[M]_or` to a generator of the target, which is infinite cyclic
(`TauCeti.TopCat.twistedHomologyComplSingletonIso`). This is the twisted form of a fundamental
class, and holds whether or not `M` is orientable. -/
theorem span_fiberLocalization_twistedFundamentalClass_eq_top (b : M) :
    (ℤ ∙ (((isCoveringMap_projHom E M).signLocalSystem ℤ _
      VectorBundleOrientationCover.proj_comp_deck).fiberLocalization (id : M → M) b (n + 1)).hom
        (twistedFundamentalClass M hE)) = ⊤ := by
  obtain ⟨x, hx⟩ := VectorBundleOrientationCover.surjective_proj (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : M → Type)) (Fintype.card_fin _) b
  obtain ⟨ε, hε₀, hε⟩ := Metric.isOpen_iff.1 (chartAt E b).open_target (chartAt E b b)
    ((chartAt E b).map_source (mem_chart_source E b))
  -- The twisted local homology at `b` is the fibre of `o(TM)` at `b`, a copy of `ℤ` by evaluation
  -- at the orientation `x` of the tangent space at `b`.
  have e₁ : (TopPair.ofSubset ((id ⁻¹' {b})ᶜ : Set (TopCat.of M))).twistedHomology
        ((isCoveringMap_projHom E M).signLocalSystem ℤ _
          VectorBundleOrientationCover.proj_comp_deck) (n + 1) ≅
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
          VectorBundleOrientationCover.proj_comp_deck).obj (FundamentalGroupoid.mk b) :=
    hE ▸ TopCat.twistedHomologyComplSingletonIso _ (chartAt E b) (mem_chart_source E b) hε hε₀
  let eM := (e₁.toLinearEquiv.trans ((isCoveringMap_projHom E M).signLocalSystemObjEquiv _
    VectorBundleOrientationCover.proj_comp_deck (FundamentalGroupoid.mk b))).trans
      (signFiberEquiv VectorBundleOrientationCover.deck_ne_self
        (fun _ _ h ↦ VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _) h) ⟨x, hx⟩)
  -- The local homology of the cover at `x` is a copy of `ℤ`.
  let eN := localHomologySingletonLinearEquiv (M := OrientationCover 𝓘(ℝ, E) M)
    (ModuleCat.of ℤ ℤ) hE (LinearEquiv.refl ℤ ℤ) x
  refine LinearMap.span_singleton_eq_top_of_span_singleton_apply_eq_top
    ((localHomologyRestriction (ModuleCat.of ℤ ℤ)
        (Set.singleton_subset_iff.2 hx : {x} ⊆ projHom (E := E) M ⁻¹' (id ⁻¹' {b})) (n + 1)).hom ∘ₗ
      ((isCoveringMap_projHom E M).singularPairHomologyPermutationIso ℤ (id ⁻¹' {b})ᶜ
          (n + 1)).inv.hom ∘ₗ
        (TopPair.twistedHomologyCoefficientMap _
            ((isCoveringMap_projHom E M).signLocalSystemToPermutation ℤ
              VectorBundleOrientationCover.proj_comp_deck (finite_preimage_projHom M))
            (n + 1)).hom) eM eN ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    localHomologyRestriction_fiberLocalization_twistedFundamentalClass hE hx]
  exact (isFundamentalClass_iff _).1 (isFundamentalClass_coverFundamentalClass hE) x

end TauCeti.Manifold.OrientationCover
