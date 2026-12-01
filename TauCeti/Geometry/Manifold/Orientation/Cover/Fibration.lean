/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.FundamentalClass.Twisted
public import TauCeti.Geometry.Manifold.Orientation.Cover.LivesOver
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# The twisted fundamental class of the total space of a fibration

Let `M` be a compact boundaryless smooth manifold of dimension `n + 1`, orientable or not, with
orientation local system `o(TM)` and orientation-twisted fundamental class
`[M]_or ∈ Hₙ₊₁(M; o(TM))` (`TauCeti.Manifold.OrientationCover.twistedFundamentalClass`). Let
`p : M ⟶ B` be a Serre fibration over a `T₁` space with a chart of dimension `r` at `b`, and `L` a
local system on `B` whose pullback is the orientation system of `M`, through an isomorphism
`η : o(TM) ≅ p*L`. For `L` the orientation system of a manifold base `B`, such an `η` says that the
fibres of `p` are oriented coherently along `B`. The class `η_*[M]_or ∈ Hₙ₊₁(M; p*L)` is the twisted
top class of the total space, and the twisted shriek map of the inclusion of `b`

`j_! : Hₙ₊₁(M; p*L) → Hₙ₊₁(M, M ∖ p⁻¹(b); p*L) ≅ Hₖ(p⁻¹(b); L_b)`, `k + r = n + 1`,

sends it to a generator of `Hₖ(p⁻¹(b); L_b)` whenever that group is isomorphic to `ℤ`
(`span_twistedHomologyComplFiberIso_hom_twistedFundamentalClass_eq_top` in the namespace
`TauCeti.Manifold.OrientationCover`): the twisted top class of the total space restricts to the
top class of the fibre, up to sign. This is the orientation-twisted form of the identity
`j_![E] = [F]` of Barraud, Damian, Humilière and Oancea (Remark 2.10), which the untwisted
`TauCeti.IsFundamentalClass.span_singularHomologyComplFiberIso_hom_fiberLocalization_eq_top`
states for an integral fundamental class.

The input is local. The localization of `[M]_or` at a point `y` of the fibre generates the twisted
local homology `Hₙ₊₁(M, M ∖ {y}; o(TM))`
(`TauCeti.Manifold.OrientationCover.span_fiberLocalization_twistedFundamentalClass_eq_top`), which
is a copy of `ℤ`: it is the fibre of `o(TM)` at `y`
(`TauCeti.TopCat.twistedHomologyComplSingletonIso`), identified with `ℤ` by evaluation at a local
orientation over `y`. The isomorphism `η` carries both facts to the coefficients `p*L`, and the
general statement for pulled-back coefficients
(`TauCeti.LocalCoefficientSystem.span_twistedHomologyComplFiberIso_hom_fiberLocalization_eq_top`)
applies.

With the naturality of the twisted shriek map this gives Corollary 2.13 for the twisted top class:
for a map `f : M ⟶ E'` over `B` to a second Serre fibration whose restriction to the fibres does not
kill a generator of `Hₖ(p⁻¹(b); L_b)`, the class `f_* η_*[M]_or ∈ Hₙ₊₁(E'; p'*L)` lives over the
fundamental class at `b`
(`TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_homologyMap_twistedFundamentalClass`).
No integral fundamental class of `M` or of the base is used.

## Main results

* `span_twistedHomologyComplFiberIso_hom_twistedFundamentalClass_eq_top`, in the namespace
  `TauCeti.Manifold.OrientationCover`: the twisted shriek image of the twisted top class of the
  total space generates the homology of the fibre.
* `TauCeti.Manifold.OrientationCover.livesOverFundamentalClass_homologyMap_twistedFundamentalClass`:
  its image under a map of fibrations lives over the fundamental class when the restriction to the
  fibres does not kill a generator.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Remark 2.10 and Corollary 2.13).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H, the orientation
  local system and the fundamental class of a nonorientable manifold with twisted coefficients.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Metric Module TauCeti.LocalCoefficientSystem
open scoped Manifold

namespace TauCeti.Manifold.OrientationCover

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ}
  (hE : finrank ℝ E = n + 1) [CompactSpace M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {B : _root_.TopCat.{0}} [T1Space B] {p : _root_.TopCat.of M ⟶ B}
  {L : LocalCoefficientSystem.{0, 0, 0} ℤ B}
  (η : (isCoveringMap_projHom E M).signLocalSystem ℤ _
    VectorBundleOrientationCover.proj_comp_deck ≅ (pullback p.hom).obj L)
  (e : OpenPartialHomeomorph B V) {b : B} (hb : b ∈ e.source) {k : ℕ}
  (h : k + finrank ℝ V = n + 1)

/-- An isomorphism of local systems carries generators of relative twisted homology to
generators. -/
private theorem span_twistedHomologyCoefficientMap_eq_top {P : TopPair.{0}}
    {K K' : LocalCoefficientSystem.{0, 0, 0} ℤ P.fst} (θ : K ≅ K') {d : ℕ}
    {z : P.twistedHomology K d} (hz : (ℤ ∙ z) = ⊤) :
    (ℤ ∙ (P.twistedHomologyCoefficientMap θ.hom d).hom z) = ⊤ := by
  have h := (P.twistedHomologyCoefficientIso θ d).toLinearEquiv.span_singleton_apply_eq_top_iff.2 hz
  rwa [Iso.toLinearEquiv_apply, TopPair.twistedHomologyCoefficientIso_hom] at h

omit [T1Space B] in
include hE in
/-- **The twisted local homology of `M` at a point is infinite cyclic, with coefficients pulled
back to the orientation system**: for `η : o(TM) ≅ p*L` and a point `y` of `M`, the twisted local
homology `Hₙ₊₁(M, M ∖ {y}; p*L)` is a copy of `ℤ`, and the localization of `η_*[M]_or` at `y`
generates it. -/
private theorem exists_linearEquiv_and_span_fiberLocalization_eq_top (y : M) :
    ∃ _ : (TopPair.ofSubset (((id : M → M) ⁻¹' {y})ᶜ : Set (_root_.TopCat.of M))).twistedHomology
        ((pullback p.hom).obj L) (n + 1) ≃ₗ[ℤ] ℤ,
      (ℤ ∙ (((pullback p.hom).obj L).fiberLocalization id y (n + 1)).hom
        ((twistedHomologyCoefficientMap η.hom (n + 1)).hom (twistedFundamentalClass M hE))) =
        ⊤ := by
  obtain ⟨x, hx⟩ := VectorBundleOrientationCover.surjective_proj (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : M → Type)) (Fintype.card_fin _) y
  obtain ⟨δ, hδ₀, hδ⟩ := Metric.isOpen_iff.1 (chartAt E y).open_target (chartAt E y y)
    ((chartAt E y).map_source (mem_chart_source E y))
  -- The twisted local homology with coefficients `o(TM)` is the fibre of `o(TM)` at `y`, a copy of
  -- `ℤ` by evaluation at the orientation `x` of the tangent space at `y`.
  have e₁ : (TopPair.ofSubset (((id : M → M) ⁻¹' {y})ᶜ : Set (_root_.TopCat.of M))).twistedHomology
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck) (n + 1) ≅
      ((isCoveringMap_projHom E M).signLocalSystem ℤ _
        VectorBundleOrientationCover.proj_comp_deck).obj (FundamentalGroupoid.mk y) :=
    hE ▸ TopCat.twistedHomologyComplSingletonIso _ (chartAt E y) (mem_chart_source E y) hδ hδ₀
  let eM := (e₁.toLinearEquiv.trans ((isCoveringMap_projHom E M).signLocalSystemObjEquiv _
    VectorBundleOrientationCover.proj_comp_deck (FundamentalGroupoid.mk y))).trans
      (signFiberEquiv VectorBundleOrientationCover.deck_ne_self
        (fun _ _ h ↦ VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _) h) ⟨x, hx⟩)
  -- The isomorphism `η` carries the coefficients `o(TM)` to `p*L`, compatibly with localization.
  refine ⟨((TopPair.ofSubset (((id : M → M) ⁻¹' {y})ᶜ : Set (_root_.TopCat.of M))
    ).twistedHomologyCoefficientIso η (n + 1)).toLinearEquiv.symm.trans eM, ?_⟩
  have hloc := congrArg (fun φ ↦ φ.hom (twistedFundamentalClass M hE))
    (twistedHomologyCoefficientMap_comp_fiberLocalization η.hom (id : M → M) y (n + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hloc
  rw [hloc]
  exact span_twistedHomologyCoefficientMap_eq_top
    (P := TopPair.ofSubset (((id : M → M) ⁻¹' {y})ᶜ : Set (_root_.TopCat.of M))) η
    (span_fiberLocalization_twistedFundamentalClass_eq_top hE y)

omit [T2Space M] [CompactSpace M] [T1Space B] in
/-- A fibre whose homology in some degree is a copy of `ℤ` is nonempty, since the homology of the
empty space vanishes. -/
private theorem exists_apply_eq_of_linearEquiv {N : ModuleCat.{0} ℤ}
    (ψ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj N).obj
      (_root_.TopCat.of (p ⁻¹' {b})) : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ) :
    ∃ y : M, p y = b := by
  rcases isEmpty_or_nonempty (p ⁻¹' {b}) with h | ⟨⟨y, hy⟩⟩
  · have : IsEmpty (_root_.TopCat.of (p ⁻¹' {b})) := h
    have := ModuleCat.isZero_iff_subsingleton.1
      (isZero_singularHomology_of_isEmpty N (_root_.TopCat.of (p ⁻¹' {b})) k)
    exact absurd (ψ.symm.injective (Subsingleton.elim _ _)) zero_ne_one
  · exact ⟨y, hy⟩

include hE in
/-- **The twisted shriek image of the twisted top class of the total space generates the homology
of the fibre** (the orientation-twisted form of `j_![E] = [F]`, Barraud–Damian–Humilière–Oancea,
Remark 2.10). Let `M` be a compact boundaryless manifold of dimension `n + 1`, `p : M ⟶ B` a Serre
fibration over a `T₁` space with a chart `e` of dimension `r` at `b`, and `L` a
local system on `B` with an isomorphism `η : o(TM) ≅ p*L`. If the homology `Hₖ(p⁻¹(b); L_b)` of the
fibre, `k + r = n + 1`, is isomorphic to `ℤ`, then the twisted shriek map
`Hₙ₊₁(M; p*L) → Hₙ₊₁(M, M ∖ p⁻¹(b); p*L) ≅ Hₖ(p⁻¹(b); L_b)` sends `η_*[M]_or` to a generator. -/
theorem span_twistedHomologyComplFiberIso_hom_twistedFundamentalClass_eq_top {ε : ℝ}
    (hε : ball (e b) ε ⊆ e.target) (hε₀ : 0 < ε) (hp : TopCat.serreFibrations p)
    (ψ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (L.obj (FundamentalGroupoid.mk b))).obj
      (_root_.TopCat.of (p ⁻¹' {b})) : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ) :
    Submodule.span ℤ
        {(TopCat.twistedHomologyComplFiberIso L e hb hε hε₀ hp k (n + 1) h).hom.hom
          ((((pullback p.hom).obj L).fiberLocalization p b (n + 1)).hom
            ((twistedHomologyCoefficientMap η.hom (n + 1)).hom (twistedFundamentalClass M hE)))} =
      ⊤ := by
  obtain ⟨y, hy⟩ := exists_apply_eq_of_linearEquiv ψ
  obtain ⟨φ, hμ⟩ := exists_linearEquiv_and_span_fiberLocalization_eq_top hE η y
  exact span_twistedHomologyComplFiberIso_hom_fiberLocalization_eq_top e hb h hy hε hε₀ φ ψ hp hμ

include hE hb h in
/-- **The image of the twisted top class under a map of fibrations lives over the fundamental
class** (Barraud–Damian–Humilière–Oancea, Corollary 2.13, in its orientation-twisted form). Let `M`
be a compact boundaryless manifold of dimension `n + 1`, `p : M ⟶ B` and `p' : E' ⟶ B` Serre
fibrations over a `T₁` space with a chart `e` of dimension `r` at `b`,
`L` a local system on `B` with an isomorphism `η : o(TM) ≅ p*L`, and `f : M ⟶ E'` a map over `B`.
Suppose that the homology `Hₖ(p⁻¹(b); L_b)` of the fibre, `k + r = n + 1`, is isomorphic to `ℤ`. If
the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f` does not kill a generator `ν` of `Hₖ(p⁻¹(b); L_b)`, then
`f_* η_*[M]_or ∈ Hₙ₊₁(E'; p'*L)` lives over the fundamental class at `b`. -/
theorem livesOverFundamentalClass_homologyMap_twistedFundamentalClass
    {E' : _root_.TopCat.{0}} {p' : E' ⟶ B} {f : _root_.TopCat.of M ⟶ E'} (hf : f ≫ p' = p)
    (ψ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (L.obj (FundamentalGroupoid.mk b))).obj
      (_root_.TopCat.of (p ⁻¹' {b})) : ModuleCat.{0} ℤ) ≃ₗ[ℤ] ℤ)
    (hp : TopCat.serreFibrations p) (hp' : TopCat.serreFibrations p')
    {ν : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (L.obj (FundamentalGroupoid.mk b))).obj (_root_.TopCat.of (p ⁻¹' {b})) : ModuleCat.{0} ℤ)}
    (hν : Submodule.span ℤ {ν} = ⊤)
    (hfν : (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (L.obj (FundamentalGroupoid.mk b))).map (f.preimageMap hf {b})).hom ν ≠ 0) :
    ((pullback p'.hom).obj L).LivesOverFundamentalClass p' b
      ((HomologicalComplex.homologyMap (overTwistedChainComplexMap L f hf) (n + 1)).hom
        ((twistedHomologyCoefficientMap η.hom (n + 1)).hom (twistedFundamentalClass M hE))) := by
  obtain ⟨y, hy⟩ := exists_apply_eq_of_linearEquiv ψ
  obtain ⟨φ, hμ⟩ := exists_linearEquiv_and_span_fiberLocalization_eq_top hE η y
  exact livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap e hb h hy hf φ ψ hp hp' hμ
    hν hfν

end TauCeti.Manifold.OrientationCover
