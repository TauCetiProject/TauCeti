/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Vector fields which project near infinity

Let `q : U → S` be a map from an open subset `U` of a manifold `M` to a manifold `S`. A vector field
`X` on `M` **projects at infinity** to a vector field `V` on `S` along `q`
(`TauCeti.ProjectsAtInfinity`) when `dq (X x) = V (q x)` for all `x ∈ U` outside a compact subset of
`M`: near infinity the two fields are `q`-related. An example is the Hamiltonian field of a smooth
function linear at infinity on the completion of a Liouville domain, with `q` the projection to the
ideal contact boundary, which is defined only off the skeleton.

## Main definitions

* `TauCeti.ProjectsAtInfinity`: a vector field on `M` projects, outside a compact set, to a vector
  field on `S` along a map to `S` defined on an open subset of `M`.

## Main results

* `TauCeti.ProjectsAtInfinity.congr`: projecting at infinity depends only on the values of the
  vector field outside a compact set.
* `TauCeti.ProjectsAtInfinity.unique`: the projection is unique when `q` takes every value outside
  every compact set.
* `TauCeti.projectsAtInfinity_zero`, `TauCeti.ProjectsAtInfinity.add`,
  `TauCeti.ProjectsAtInfinity.neg`, `TauCeti.ProjectsAtInfinity.const_smul`: the projection is
  linear in the vector field.
-/

public section

open Filter TopologicalSpace
open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  {U : Opens M} {q : U → S} {X X' : (x : M) → TangentSpace I x}
  {V V' : (s : S) → TangentSpace J s}

/-- A vector field `X` on `M` **projects at infinity** to a vector field `V` along a map `q : U → S`
defined on an open subset of `M` when `dq (X x) = V (q x)` for all `x ∈ U` outside a compact subset
of `M`. -/
def ProjectsAtInfinity (q : U → S) (X : (x : M) → TangentSpace I x)
    (V : (s : S) → TangentSpace J s) : Prop :=
  ∀ᶠ x in cocompact M, ∀ hx : x ∈ U,
    mfderiv I J q ⟨x, hx⟩ ((Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, hx⟩).symm (X x)) =
      V (q ⟨x, hx⟩)

/-- The defining property of a vector field which projects at infinity. -/
theorem projectsAtInfinity_def :
    ProjectsAtInfinity q X V ↔ ∀ᶠ x in cocompact M, ∀ hx : x ∈ U,
      mfderiv I J q ⟨x, hx⟩ ((Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, hx⟩).symm (X x)) =
        V (q ⟨x, hx⟩) :=
  Iff.rfl

/-- Whether a vector field projects at infinity to `V` depends only on its values outside a compact
set. -/
theorem ProjectsAtInfinity.congr (hX : ProjectsAtInfinity q X V)
    (hXX' : ∀ᶠ x in cocompact M, X x = X' x) : ProjectsAtInfinity q X' V := by
  filter_upwards [hX, hXX'] with x hx hxX' hxU
  rw [← hxX', hx hxU]

/-- **The projection of a vector field is unique**, along a map `q` which takes every value outside
every compact set. -/
theorem ProjectsAtInfinity.unique (hX : ProjectsAtInfinity q X V) (hX' : ProjectsAtInfinity q X V')
    (hq : ∀ s, ∃ᶠ x in cocompact M, ∃ hx : x ∈ U, q ⟨x, hx⟩ = s) : V = V' := by
  funext s
  obtain ⟨x, ⟨hxU, rfl⟩, hx, hx'⟩ := ((hq s).and_eventually (hX.and hX')).exists
  exact (hx hxU).symm.trans (hx' hxU)

/-! ### Linear operations -/

/-- The zero vector field projects at infinity to the zero vector field. -/
@[simp]
theorem projectsAtInfinity_zero :
    ProjectsAtInfinity q (0 : (x : M) → TangentSpace I x) (0 : (s : S) → TangentSpace J s) :=
  .of_forall fun x hx ↦ by simp only [Pi.zero_apply, map_zero]

/-- If `X` and `X'` project at infinity to `V` and `V'`, then `X + X'` projects to `V + V'`. -/
theorem ProjectsAtInfinity.add (hX : ProjectsAtInfinity q X V)
    (hX' : ProjectsAtInfinity q X' V') : ProjectsAtInfinity q (X + X') (V + V') := by
  filter_upwards [hX, hX'] with x hx hx' hxU
  simp only [Pi.add_apply, map_add, hx hxU, hx' hxU]

/-- If `X` projects at infinity to `V`, then `-X` projects to `-V`. -/
theorem ProjectsAtInfinity.neg (hX : ProjectsAtInfinity q X V) :
    ProjectsAtInfinity q (-X) (-V) := by
  filter_upwards [hX] with x hx hxU
  simp only [Pi.neg_apply, map_neg, hx hxU]

/-- If `X` projects at infinity to `V`, then `c • X` projects to `c • V`. -/
theorem ProjectsAtInfinity.const_smul (hX : ProjectsAtInfinity q X V) (c : 𝕜) :
    ProjectsAtInfinity q (c • X) (c • V) := by
  filter_upwards [hX] with x hx hxU
  simp only [Pi.smul_apply, map_smul, hx hxU]

end TauCeti
