/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Product
import TauCeti.AlgebraicGeometry.Group.Cartier
import TauCeti.AlgebraicGeometry.GroupScheme.Equidimensional
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Group
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Smooth
import TauCeti.Topology.Algebra.PointTopology.Scheme.Proper
import TauCeti.Topology.Algebra.PointTopology.Scheme.SecondCountable
import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation

/-!
# Examples of manifolds and Lie groups of points

Checks for the manifold `X(K)` of points of a smooth scheme and the Lie group `G(K)` of points of a
smooth group scheme:

* the base `Spec K` gives the one-point manifold of dimension `0`;
* on affine space the coordinate functions are étale charts around every point;
* the inclusion of an open subscheme is a local diffeomorphism on points;
* the complex points of a smooth group scheme of finite type over `ℂ` are a Hausdorff,
  second-countable complex Lie group of dimension `dim G`, without a choice of dimension;
* the complex points of an affine group scheme of finite type over `ℂ` are a complex Lie group, with
  no smoothness hypothesis;
* the complex points of an abelian variety, which is not affine unless it is trivial, are a compact
  complex Lie group.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing

open scoped ContDiff Manifold TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]

/-- The base `Spec K` has one point, and it is an analytic manifold of dimension `0`. -/
example : IsManifold 𝓘(K, Fin 0 → K) ω (Points (R := K) (𝟙 (Spec (.of K)))) ∧
    Nonempty (Unique (Points (R := K) (𝟙 (Spec (.of K))))) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

/-- On affine space the coordinate functions are an étale chart around every point. -/
example (n : ℕ) (x : Points (R := K) (𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K))) :
    ∃ e : OpenPartialHomeomorph _ (Fin n → K), IsEtaleChart e ∧ x ∈ e.source ∧
      ∀ p ∈ e.source, ∀ i, e p i = p.val.sectionValue (AffineSpace.coord (Spec (.of K)) ⟨i⟩) := by
  obtain ⟨e, he, hx, hev, -⟩ := exists_isEtaleChart_of_isEtaleCoordinates
    (f := 𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K)) (U := ⊤)
    (z := fun i ↦ AffineSpace.coord (Spec (.of K)) ⟨i⟩)
    (AffineSpace.isEtaleCoordinates_coord (Spec (.of K)) (ULift.{u} (Fin n))) (x := x) trivial
  exact ⟨e, he, hx, fun p hp ↦ (hev p hp).2⟩

/-- The inclusion of an open subscheme is a local diffeomorphism on points. -/
example {n : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension n f]
    (U : X.Opens) [SmoothOfRelativeDimension n (U.ι ≫ f)] :
    IsLocalDiffeomorph 𝓘(K, Fin n → K) 𝓘(K, Fin n → K) ω
      (map (R := K) (fX := U.ι ≫ f) (fY := f) U.ι rfl) :=
  isLocalDiffeomorph_map_of_etale _ _

/-- The complex points of a smooth group scheme `G` of finite type over `ℂ` are a Hausdorff,
second-countable complex Lie group, of dimension the dimension of `G`. -/
example (G : Over (Spec (.of ℂ))) [GrpObj G] [Smooth G.hom] [QuasiCompact G.hom] :
    T2Space (Points (R := ℂ) G.hom) ∧ SecondCountableTopology (Points (R := ℂ) G.hom) ∧
      ∃ (n : ℕ) (_ : SmoothOfRelativeDimension n G.hom), topologicalKrullDim G.left = n ∧
        LieGroup 𝓘(ℂ, Fin n → ℂ) ω (Points (R := ℂ) G.hom) := by
  obtain ⟨n, hn, hd⟩ := GroupScheme.exists_smoothOfRelativeDimension G
  exact ⟨inferInstance, inferInstance, n, hn, hd, inferInstance⟩

/-- By Cartier's theorem smoothness is automatic for an affine group scheme of finite type over `ℂ`:
its complex points are a complex Lie group. -/
example (G : Over (Spec (.of ℂ))) [GrpObj G] [IsAffine G.left] [LocallyOfFiniteType G.hom] :
    ∃ (n : ℕ) (_ : SmoothOfRelativeDimension n G.hom),
      LieGroup 𝓘(ℂ, Fin n → ℂ) ω (Points (R := ℂ) G.hom) := by
  have := TauCeti.AlgebraicGeometry.smooth_of_grpObj_of_charZero G
  obtain ⟨n, hn, -⟩ := GroupScheme.exists_smoothOfRelativeDimension G
  exact ⟨n, hn, inferInstance⟩

/-- The complex points of an abelian variety, for instance of an elliptic curve, are a compact
Hausdorff complex Lie group of dimension the dimension of the tangent space at zero. -/
example (A : AlgebraicGeometry.AbelianVariety ℂ) :
    CompactSpace (Points (R := ℂ) A.toOver.hom) ∧ T2Space (Points (R := ℂ) A.toOver.hom) ∧
      LieGroup 𝓘(ℂ, Fin (Module.finrank ℂ A.TangentSpace) → ℂ) ω
        (Points (R := ℂ) A.toOver.hom) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end TauCeti.SchemePointTopology
