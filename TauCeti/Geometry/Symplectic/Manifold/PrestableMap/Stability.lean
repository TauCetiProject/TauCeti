/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.MapGroupoid
public import TauCeti.Geometry.Symplectic.Manifold.PrestableMap
import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface

/-!
# The stability theorem for prestable maps

Let `u` be a prestable map (`TauCeti.IsPrestableMap`) from a marked nodal curve, with finitely many
compact connected Hausdorff normalization components `C i`, finitely many flag pairs and finitely
many auxiliary labels, to a finite-dimensional boundaryless manifold `X` with a smooth almost
complex structure `J`. Its automorphisms are the automorphisms of the marked curve intertwining it,
the isotropy group `TauCeti.NodalGluing.AuxiliaryAut.isotropy`. This file proves the **stability
theorem** (`TauCeti.IsPrestableMap.finite_isotropy_iff`): the isotropy group of `u` is finite
exactly when every component on which `u` is constant has finitely many `C^n` diffeomorphisms
(biholomorphisms when `n ≥ 1`) fixing its special points; for `n ≥ 1` this says that every
constant component is a stable pointed curve. Nothing is asked of the components on which `u` is
not constant: a nonconstant unmarked sphere or torus is allowed. No taming form, compactness or
Hausdorffness of `X`, and no genericity of `J` enters.

* **Constant components.** If the isotropy group is finite, every `C^n` diffeomorphism of a
  constant component fixing its special points, extended by the identity, is an isotropy element,
  so there are finitely many
  (`TauCeti.NodalGluing.AuxiliaryAut.finite_fixingSubgroup_of_finite_isotropy`).
* **Nonconstant components.** On a component `C i` where `u` is not constant, only finitely many
  homeomorphisms `φ` satisfy `u ∘ φ = u`
  (`TauCeti.finite_setOf_comp_eq_of_isPseudoholomorphic`): such a `φ` is determined by the image of
  one point `z` at which `u` is immersed, and that image lies in the finite fibre `u⁻¹(u z)`.
* **Assembly.** An isotropy element permutes the finitely many components, branches and auxiliary
  labels. One acting trivially on them restricts on every component to a `C^n` diffeomorphism
  fixing the special points and intertwining `u`, and is determined by these restrictions; on each
  component there are finitely many by the two previous points
  (`TauCeti.NodalGluing.AuxiliaryAut.finite_isotropy_of_forall_finite_setOf`).

Pardon stabilizes the nonconstant components by adding the preimages of finitely many transverse
target discs as auxiliary marks (Lemmas 9.2.7 and 9.2.8); for the finiteness of the isotropy group
of one map the fibres of single immersed points suffice.

## Main results

* `TauCeti.IsPrestableMap.finite_isotropy_iff`: the stability theorem.

## References

* Dusa McDuff and Dietmar Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), §5.1, for stable maps and their automorphism groups.
* John Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, §9.2.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

open NodalGluing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {ι Flag : Type*} {C : ι → Type*} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (C i)] {d : FlagPairData ι Flag C} {u : (Σ i, C i) → X}
  {N R : Type*} {m : Marking d (N ⊕ R)} {n : ℕ∞ω}

namespace IsPrestableMap

/-- **The stability theorem.** For a prestable map `u` from a marked nodal curve with finitely many
compact connected Hausdorff normalization components, finitely many flag pairs and finitely many
auxiliary labels, to a finite-dimensional boundaryless manifold with a smooth almost complex
structure, the automorphisms of the marked curve intertwining `u` form a finite group exactly when
every component on which `u` is constant has finitely many `C^n` diffeomorphisms fixing its
special points. -/
theorem finite_isotropy_iff [Finite ι] [Finite Flag] [Finite R] [∀ i, CompactSpace (C i)]
    [∀ i, ConnectedSpace (C i)] [∀ i, T2Space (C i)] (hu : IsPrestableMap J d u) :
    Finite (AuxiliaryAut.isotropy 𝓘(ℂ) n m u) ↔
      ∀ i, (∀ x y : C i, u ⟨i, x⟩ = u ⟨i, y⟩) →
        Finite (Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := n) (m.specialPoints i)) := by
  refine ⟨fun _ i hi ↦ AuxiliaryAut.finite_fixingSubgroup_of_finite_isotropy hi,
    fun h ↦ AuxiliaryAut.finite_isotropy_of_forall_finite_setOf fun i ↦ ?_⟩
  by_cases hi : ∀ x y : C i, u ⟨i, x⟩ = u ⟨i, y⟩
  · have := h i hi
    exact Set.toFinite _
  -- On a component where `u` is not constant, finitely many homeomorphisms intertwine `u`.
  push Not at hi
  refine ((finite_setOf_comp_eq_of_isPseudoholomorphic ((hu.contMDiff i).of_le (by simp))
    (hu.isPseudoholomorphic i) hi).preimage
      (f := fun φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := n) (m.specialPoints i) ↦
        (φ : C i ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ C i).toHomeomorph) fun φ _ ψ _ hφψ ↦ ?_).subset fun φ hφ ↦ ?_
  · exact Subtype.ext <| Diffeomorph.ext fun x ↦ by simpa using DFunLike.congr_fun hφψ x
  · exact funext fun x ↦ by simpa using hφ x

end IsPrestableMap

end TauCeti
