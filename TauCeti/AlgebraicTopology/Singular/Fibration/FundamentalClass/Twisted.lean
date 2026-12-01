/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology.Twisted
public import TauCeti.AlgebraicTopology.Singular.Twisted.Over
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# Twisted top classes under the shriek map of a point

Let `p : E ⟶ B` be a Serre fibration over a `T₁` space, `e : B → V` a chart of dimension `r` at
`b`, and `L` a local coefficient system on `B` with values in modules over a commutative ring `R`.
The twisted shriek map of the inclusion of `b` is the localization at the fibre `F = p⁻¹(b)`
followed by the identification of the local homology along the fibre
(`TauCeti.TopCat.twistedHomologyComplFiberIso`),

`j_! : Hₙ₊ᵣ(E; p*L) → Hₙ₊ᵣ(E, E ∖ F; p*L) ≅ Hₙ(F; L_b)`.

For `L` the orientation local system of a base that need not be orientable, a closed manifold `E`
has no integral fundamental class in general, only a top class twisted by its orientation system;
when that system is `p*L`, this is a class `μ ∈ Hₙ₊ᵣ(E; p*L)` whose localization at every point
generates the twisted local homology there. This file shows that `j_!` sends such a class to a
generator of `Hₙ(F; L_b)`
(`TauCeti.LocalCoefficientSystem.span_twistedHomologyComplFiberIso_hom_fiberLocalization_eq_top`):
the twisted shriek image of the twisted top class of `E` is, up to a unit, the top class of the
fibre. Only the localization of `μ` at one point `y` of the fibre is used, together with the
hypotheses that `Hₙ(F; L_b)` and the twisted local homology `Hₙ₊ᵣ(E, E ∖ {y}; p*L)` are both
isomorphic to `R`. The localization of `μ` at `y` factors through its localization at the fibre
(`TauCeti.LocalCoefficientSystem.fiberLocalization_comp_twistedHomologyComplRestriction`), and a
linear map between two copies of `R` reflects generators
(`LinearMap.span_singleton_eq_top_of_span_singleton_apply_eq_top`).

Combined with the naturality of the twisted shriek map
(`livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap_iff` in the namespace
`TauCeti.LocalCoefficientSystem`) this is Corollary 2.13 of Barraud, Damian, Humilière and Oancea
with local coefficients: for a map `f : E ⟶ E'` over `B` to a second Serre fibration, `f_* μ` lives
over the fundamental class at `b` as soon as the restriction of `f` to the fibres does not kill a
generator of `Hₙ(F; L_b)`
(`livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap` in the namespace
`TauCeti.LocalCoefficientSystem`).
These are the twisted forms of the constant-coefficient statements
`TauCeti.IsFundamentalClass.span_singularHomologyComplFiberIso_hom_fiberLocalization_eq_top` and
`TauCeti.IsFundamentalClass.livesOverFundamentalClass_homologyMap`.

## Main results

* `TauCeti.LocalCoefficientSystem.span_fiberLocalization_eq_top`: the localization at the fibre of
  a class generating the twisted local homology at a point of the fibre generates.
* `TauCeti.LocalCoefficientSystem.span_twistedHomologyComplFiberIso_hom_fiberLocalization_eq_top`:
  the twisted shriek image of such a class generates the homology of the fibre.
* `livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap`, in the namespace
  `TauCeti.LocalCoefficientSystem`: its image under a map of fibrations lives over the fundamental
  class when the restriction to the fibres does not kill a generator.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4 (Remark 2.10 and Corollary 2.13).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H (the
  fundamental class of a manifold with coefficients in its orientation local system).
-/

public section

noncomputable section

open CategoryTheory Metric Module Set

universe u

namespace TauCeti.LocalCoefficientSystem

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E B : _root_.TopCat.{u}} [T1Space B] {p : E ⟶ B} {R : Type*} [CommRing R]
  {L : LocalCoefficientSystem.{_, u, u} R B} (e : OpenPartialHomeomorph B V) {b : B}
  (hb : b ∈ e.source) {n m : ℕ} (h : n + finrank ℝ V = m)
  {μ : ((pullback p.hom).obj L).twistedHomology m} {y : E} (hy : p y = b)

include hb h hy in
/-- **The localization at the fibre of a twisted top class generates.** Let `p : E ⟶ B` be a Serre
fibration over a `T₁` space, with a chart `e` of dimension `r` at `b`, and `L` a local system on
`B` over a commutative ring `R`. Let `μ ∈ Hₙ₊ᵣ(E; p*L)` be a class whose localization at a point
`y` of the fibre generates the twisted local homology `Hₙ₊ᵣ(E, E ∖ {y}; p*L)`. If that local
homology and the homology `Hₙ(p⁻¹(b); L_b)` of the fibre are both isomorphic to `R`, then the
localization of `μ` at the fibre generates `Hₙ₊ᵣ(E, E ∖ p⁻¹(b); p*L)`. -/
theorem span_fiberLocalization_eq_top
    (φ : (TopPair.ofSubset (((id : E → E) ⁻¹' {y})ᶜ : Set E)).twistedHomology
      ((pullback p.hom).obj L) m ≃ₗ[R] R)
    (ψ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (L.obj (FundamentalGroupoid.mk b))).obj (_root_.TopCat.of (p ⁻¹' {b})) :
        ModuleCat.{u} R) ≃ₗ[R] R)
    (hp : TopCat.serreFibrations p)
    (hμ : Submodule.span R {(((pullback p.hom).obj L).fiberLocalization id y m).hom μ} = ⊤) :
    Submodule.span R {(((pullback p.hom).obj L).fiberLocalization p b m).hom μ} = ⊤ := by
  obtain ⟨ε, hε₀, hε⟩ := Metric.isOpen_iff.1 e.open_target (e b) (e.map_source hb)
  have hyb : ((id : E → E) ⁻¹' {y}) ⊆ p ⁻¹' {b} := by
    rintro _ rfl
    exact hy
  -- The localization along the fibre is a copy of `R`, through the homology of the fibre, and it
  -- restricts to the localization at `y`.
  refine LinearMap.span_singleton_eq_top_of_span_singleton_apply_eq_top
    (((pullback p.hom).obj L).twistedHomologyComplRestriction hyb m).hom
    ((TopCat.twistedHomologyComplFiberIso L e hb hε hε₀ hp n m h).toLinearEquiv.trans ψ) φ ?_
  rw [← ModuleCat.comp_apply, fiberLocalization_comp_twistedHomologyComplRestriction]
  exact hμ

include hy in
/-- **The twisted shriek image of a twisted top class generates the homology of the fibre.** Let
`p : E ⟶ B` be a Serre fibration over a `T₁` space, with a chart `e` of dimension `r` at `b`, and
`L` a local system on `B` over a commutative ring `R`. Let `μ ∈ Hₙ₊ᵣ(E; p*L)` be a class whose
localization at a point `y` of the fibre generates the twisted local homology
`Hₙ₊ᵣ(E, E ∖ {y}; p*L)`. If that local homology and the homology `Hₙ(p⁻¹(b); L_b)` of the fibre are
both isomorphic to `R`, then the image `j_! μ` of `μ` under the twisted shriek map
`Hₙ₊ᵣ(E; p*L) → Hₙ₊ᵣ(E, E ∖ p⁻¹(b); p*L) ≅ Hₙ(p⁻¹(b); L_b)` generates `Hₙ(p⁻¹(b); L_b)`. For a
closed manifold `E` whose orientation local system is `p*L`, this is `j_![E]_or = ±[p⁻¹(b)]`. -/
theorem span_twistedHomologyComplFiberIso_hom_fiberLocalization_eq_top {ε : ℝ}
    (hε : ball (e b) ε ⊆ e.target) (hε₀ : 0 < ε)
    (φ : (TopPair.ofSubset (((id : E → E) ⁻¹' {y})ᶜ : Set E)).twistedHomology
      ((pullback p.hom).obj L) m ≃ₗ[R] R)
    (ψ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (L.obj (FundamentalGroupoid.mk b))).obj (_root_.TopCat.of (p ⁻¹' {b})) :
        ModuleCat.{u} R) ≃ₗ[R] R)
    (hp : TopCat.serreFibrations p)
    (hμ : Submodule.span R {(((pullback p.hom).obj L).fiberLocalization id y m).hom μ} = ⊤) :
    Submodule.span R
        {(TopCat.twistedHomologyComplFiberIso L e hb hε hε₀ hp n m h).hom.hom
          ((((pullback p.hom).obj L).fiberLocalization p b m).hom μ)} = ⊤ := by
  rw [← (TopCat.twistedHomologyComplFiberIso L e hb hε hε₀ hp n m h).toLinearEquiv_apply,
    LinearEquiv.span_singleton_apply_eq_top_iff]
  exact span_fiberLocalization_eq_top e hb h hy φ ψ hp hμ

include hb h hy in
/-- **The image of a twisted top class under a map of fibrations** (Barraud–Damian–Humilière–Oancea,
Corollary 2.13, with local coefficients). Let `p : E ⟶ B` and `p' : E' ⟶ B` be Serre fibrations
over a `T₁` space, with a chart `e` of dimension `r` at `b`, let `L` be a local system on `B` over a
commutative ring `R`, and let `f : E ⟶ E'` be a map over `B`. Let `μ ∈ Hₙ₊ᵣ(E; p*L)` be a class
whose localization at a point `y` of the fibre generates the twisted local homology
`Hₙ₊ᵣ(E, E ∖ {y}; p*L)`, and suppose that this local homology and the homology `Hₙ(p⁻¹(b); L_b)` of
the fibre are both isomorphic to `R`. If the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f` does not kill a
generator `ν` of `Hₙ(p⁻¹(b); L_b)`, then `f_* μ ∈ Hₙ₊ᵣ(E'; p'*L)` lives over the fundamental class
at `b`. -/
theorem livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap
    {E' : _root_.TopCat.{u}} {p' : E' ⟶ B} {f : E ⟶ E'} (hf : f ≫ p' = p)
    (φ : (TopPair.ofSubset (((id : E → E) ⁻¹' {y})ᶜ : Set E)).twistedHomology
      ((pullback p.hom).obj L) m ≃ₗ[R] R)
    (ψ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (L.obj (FundamentalGroupoid.mk b))).obj (_root_.TopCat.of (p ⁻¹' {b})) :
        ModuleCat.{u} R) ≃ₗ[R] R)
    (hp : TopCat.serreFibrations p) (hp' : TopCat.serreFibrations p')
    (hμ : Submodule.span R {(((pullback p.hom).obj L).fiberLocalization id y m).hom μ} = ⊤)
    {ν : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (L.obj (FundamentalGroupoid.mk b))).obj (_root_.TopCat.of (p ⁻¹' {b})) : ModuleCat.{u} R)}
    (hν : Submodule.span R {ν} = ⊤)
    (hfν : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (L.obj (FundamentalGroupoid.mk b))).map (f.preimageMap hf {b})).hom ν ≠ 0) :
    ((pullback p'.hom).obj L).LivesOverFundamentalClass p' b
      ((HomologicalComplex.homologyMap (overTwistedChainComplexMap L f hf) m).hom μ) := by
  obtain ⟨ε, hε₀, hε⟩ := Metric.isOpen_iff.1 e.open_target (e b) (e.map_source hb)
  rw [livesOverFundamentalClass_homologyMap_overTwistedChainComplexMap_iff e hb hε hε₀ hp hp' hf h]
  -- The twisted shriek of `μ` is a unit multiple of `ν`.
  obtain ⟨c, hc⟩ := ψ.exists_units_smul_eq_of_span_singleton_eq_top hν
    (span_twistedHomologyComplFiberIso_hom_fiberLocalization_eq_top e hb h hy hε hε₀ φ ψ hp hμ)
  rw [← hc, map_smul]
  exact fun h0 ↦ hfν (c.isUnit.smul_eq_zero.1 h0)

end TauCeti.LocalCoefficientSystem
