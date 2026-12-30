/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal

/-!
# Lifting a principal bundle along a homomorphism of structure groups

Let `φ : G →* H` be a homomorphism of Lie groups and `P` a smooth principal `H`-bundle over `B`.
The bundle `P` *lifts along* `φ` (`TauCeti.PrincipalBundle.LiftsAlong`) if it receives a smooth map
over `B`, equivariant along `φ`, from a smooth principal `G`-bundle. For the double cover
`SU(2) → SO(3)` this is the vanishing of the second Stiefel-Whitney class of `P`.

## Main definitions

* `TauCeti.PrincipalBundle.LiftsAlong`: the principal `H`-bundle `P` lifts along `φ : G →* H`.

## Main results

* `TauCeti.PrincipalBundle.liftsAlong_iff`: a lift is a principal `G`-bundle with an equivariant
  smooth map to `P` over the base.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Volume I, Interscience,
  1963, Chapter I, §5 (homomorphisms of principal bundles along a homomorphism of structure groups).
-/

public section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

universe u

variable {B H : Type*} {G : Type u}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {P : B → Type*} [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)]

variable (IB IG IH P) in
/-- A principal `H`-bundle `P` over `B` **lifts along** a homomorphism `φ : G →* H` if there is a
smooth principal `G`-bundle `Q` over `B` with a smooth map of total spaces `F : Q → P` over the
identity of `B` which is equivariant along `φ`,
`F (x · g) = F x · φ g`. The fibres of `Q` are taken in the universe of `G`. -/
def LiftsAlong (φ : G →* H) : Prop :=
  ∃ (Q : B → Type u) (_ : TopologicalSpace (TotalSpace G Q)) (_ : ∀ b, TopologicalSpace (Q b))
    (_ : FiberBundle G Q) (_ : ∀ b, MulAction Gᵐᵒᵖ (Q b)) (_ : PrincipalBundle G Q)
    (_ : ContMDiffFiberBundle ∞ G Q IB IG) (F : ManifoldTotalSpace G Q → ManifoldTotalSpace H P),
    ContMDiff (IB.prod IG) (IB.prod IH) ∞ F ∧
      (∀ (g : G) x, F (op g • x) = op (φ g) • F x) ∧
      ∀ x, ManifoldTotalSpace.proj H P (F x) = ManifoldTotalSpace.proj G Q x

/-- A principal `H`-bundle lifts along `φ : G →* H` exactly when some smooth principal `G`-bundle
maps to it smoothly over the base and equivariantly along `φ`. This is the definition of
`TauCeti.PrincipalBundle.LiftsAlong`, for constructing a lift and for taking one apart. -/
theorem liftsAlong_iff {φ : G →* H} :
    LiftsAlong IB IG IH P φ ↔
      ∃ (Q : B → Type u) (_ : TopologicalSpace (TotalSpace G Q)) (_ : ∀ b, TopologicalSpace (Q b))
        (_ : FiberBundle G Q) (_ : ∀ b, MulAction Gᵐᵒᵖ (Q b)) (_ : PrincipalBundle G Q)
        (_ : ContMDiffFiberBundle ∞ G Q IB IG)
        (F : ManifoldTotalSpace G Q → ManifoldTotalSpace H P),
        ContMDiff (IB.prod IG) (IB.prod IH) ∞ F ∧
          (∀ (g : G) x, F (op g • x) = op (φ g) • F x) ∧
          ∀ x, ManifoldTotalSpace.proj H P (F x) = ManifoldTotalSpace.proj G Q x :=
  Iff.rfl

end TauCeti.PrincipalBundle
