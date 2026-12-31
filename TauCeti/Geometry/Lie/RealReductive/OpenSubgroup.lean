/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.OpenSubgroup
public import TauCeti.Geometry.Lie.RealReductive.Conjugation
public import TauCeti.Geometry.Lie.RealReductive.Polar
public import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Subgroup.FiniteIndex

/-!
# Open subgroups of real reductive groups

Let `U` be an open subgroup of a real Lie group `G`, for instance the identity component `G⁰`, and
let `θ` be the involution of a Cartan involution datum of `G`, with fixed subgroup `K`. Every
element of `G` is `k * exp X` with `k ∈ K` and `X ∈ 𝔭`, and `θ (k * exp X) = k * (exp X)⁻¹`. Since
`exp X ∈ G⁰`, the subgroup `U` is stable under `θ`. The restriction of `θ` to `U`, with the
restriction of the matrix-cover model, is a Cartan involution datum of `U`
(`TauCeti.Lie.CartanInvolution.restrict`), for any Lie group structure on the topological group `U`.
Its fixed subgroup is `K ∩ U`. So open subgroups of real reductive groups are real reductive.

The inclusion `U → G` identifies the Lie algebras of `U` and `G`, together with their subspaces `𝔨`
and `𝔭`, and a compatible form for `θ` pulls back to one for its restriction to `U`
(`TauCeti.Lie.ReductiveCartanDatum.restrict`).

For `U = G⁰` the fixed subgroup `K ∩ G⁰` is the identity component `K⁰`
(`TauCeti.Lie.CartanInvolution.connectedComponentOfOne_inf_fixedSubgroup`), since
`G⁰ = K⁰ · exp 𝔭`.

## Main definitions

* `TauCeti.Lie.CartanInvolution.restrict`: the restriction of a Cartan involution datum to an open
  subgroup.
* `TauCeti.Lie.ReductiveCartanDatum.restrict`: the restriction of a reductive Cartan datum to an
  open subgroup.

## Main results

* `TauCeti.Lie.CartanInvolution.mul_lieExp_mem_connectedComponentOfOne_iff`: `k * exp X ∈ G⁰`
  exactly when `k ∈ K⁰`.
* `TauCeti.Lie.CartanInvolution.connectedComponentOfOne_inf_fixedSubgroup`: `G⁰ ∩ K = K⁰`.
* `TauCeti.Lie.IsRealReductive.of_isOpen`: open subgroups of real reductive groups are real
  reductive.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VII, Section 2.
-/

public section

noncomputable section

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace CartanInvolution

variable (D : CartanInvolution I G)

/-! ### The identity component -/

section IdentityComponent

variable [IsTopologicalGroup G]

/-- **`G⁰ ∩ K = K⁰`**: the elements of the fixed subgroup `K` of a Cartan involution in the identity
component of `G` form the identity component of `K`. -/
theorem connectedComponentOfOne_inf_fixedSubgroup :
    Subgroup.connectedComponentOfOne G ⊓ D.fixedSubgroup =
      D.fixedSubgroup.ambientConnectedComponentOfOne := by
  rw [fixedSubgroup_eq_compactSubgroup]
  exact D.model.connectedComponentOfOne_inf_compactSubgroup

/-- **`G⁰ = K⁰ · exp 𝔭`**: for `k ∈ K` and `X ∈ 𝔭`, the element `k * exp X` lies in the identity
component of `G` exactly when `k` lies in the identity component of `K`. -/
theorem mul_lieExp_mem_connectedComponentOfOne_iff [FiniteDimensional ℝ E] [T2Space G] {k : G}
    (hk : k ∈ D.fixedSubgroup) (X : LeftInvariantDerivation I G) :
    k * lieExp X ∈ Subgroup.connectedComponentOfOne G ↔
      k ∈ D.fixedSubgroup.ambientConnectedComponentOfOne := by
  rw [Subgroup.mul_mem_cancel_right _ (lieExp_mem_connectedComponent_one X),
    ← connectedComponentOfOne_inf_fixedSubgroup, Subgroup.mem_inf, and_iff_left hk]

/-- **A subgroup containing the identity component is stable under a Cartan involution.** -/
theorem θ_mem_iff {U : Subgroup G} (hU : Subgroup.connectedComponentOfOne G ≤ U) {g : G} :
    D.θ g ∈ U ↔ g ∈ U := by
  rw [coe_θ, D.model.cartanInvolution_mem_iff hU]

end IdentityComponent

/-! ### Open subgroups -/

section Restrict

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {U : Subgroup G} [ChartedSpace H' U] [LieGroup I' ∞ U] (hU : IsOpen (U : Set G))

/-- **The restriction of a Cartan involution datum to an open subgroup** `U`, for any Lie group
structure on the topological group `U`. Its involution is the restriction of `θ`
(`TauCeti.Lie.CartanInvolution.coe_restrict_θ_apply`), and its model is the covering
`U → π(U)`. -/
def restrict : CartanInvolution I' U :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  .ofModel I' (D.model.restrict hU)

@[simp]
theorem restrict_model [IsTopologicalGroup G] :
    (D.restrict I' hU).model = D.model.restrict hU :=
  ofModel_model ..

/-- The restricted Cartan involution is the restriction of the Cartan involution. -/
@[simp]
theorem coe_restrict_θ_apply (u : U) : ((D.restrict I' hU).θ u : G) = D.θ u := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  rw [restrict, ofModel_θ_apply, FiniteCartanMatrixModel.coe_restrict_cartanInvolution_apply,
    ← coe_θ]

/-- The fixed subgroup of the restricted Cartan involution is `U ∩ K`. -/
@[simp]
theorem restrict_fixedSubgroup :
    (D.restrict I' hU).fixedSubgroup = D.fixedSubgroup.subgroupOf U :=
  Subgroup.ext fun u ↦ by
    rw [mem_fixedSubgroup, Subgroup.mem_subgroupOf, mem_fixedSubgroup, Subtype.ext_iff,
      coe_restrict_θ_apply]

/-- **The fixed subgroup of the Cartan involution of the identity component is `K⁰`.** -/
theorem map_subtype_restrict_connectedComponentOfOne_fixedSubgroup [IsTopologicalGroup G]
    [ChartedSpace H' (Subgroup.connectedComponentOfOne G)]
    [LieGroup I' ∞ (Subgroup.connectedComponentOfOne G)] :
    (D.restrict I' (Subgroup.isOpen_connectedComponentOfOne I)).fixedSubgroup.map
        (Subgroup.connectedComponentOfOne G).subtype =
      D.fixedSubgroup.ambientConnectedComponentOfOne := by
  rw [restrict_fixedSubgroup, Subgroup.subgroupOf_map_subtype, inf_comm,
    connectedComponentOfOne_inf_fixedSubgroup]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The differential of the inclusion `U → G` intertwines the differentials of the restricted
Cartan involution and of the Cartan involution. -/
theorem lieMap_subgroupSubtype_restrict_differential (X : LeftInvariantDerivation I' U) :
    (ContinuousMonoidHom.subgroupSubtype U).lieMap (I' := I) ((D.restrict I' hU).differential X) =
      D.differential ((ContinuousMonoidHom.subgroupSubtype U).lieMap X) :=
  lieMap_differential (D.coe_restrict_θ_apply I' hU) X

/-- The differential of the inclusion `U → G` identifies the subspaces `𝔭` of the restricted Cartan
involution and of the Cartan involution. -/
theorem lieMap_subgroupSubtype_mem_cartanP_iff {X : LeftInvariantDerivation I' U} :
    (ContinuousMonoidHom.subgroupSubtype U).lieMap X ∈ D.differential.cartanP ↔
      X ∈ (D.restrict I' hU).differential.cartanP :=
  have := I.t2Space_of_lieGroup (G := G) ∞
  lieMap_mem_cartanP_iff (D.coe_restrict_θ_apply I' hU)
    (bijective_lieMap_subgroupSubtype_of_isOpen hU).injective

/-- The differential of the inclusion `U → G` identifies the subalgebras `𝔨` of the restricted
Cartan involution and of the Cartan involution. -/
theorem lieMap_subgroupSubtype_mem_fixedSubalgebra_iff {X : LeftInvariantDerivation I' U} :
    (ContinuousMonoidHom.subgroupSubtype U).lieMap X ∈
        D.differential.toLieHom.fixedSubalgebra ↔
      X ∈ (D.restrict I' hU).differential.toLieHom.fixedSubalgebra :=
  have := I.t2Space_of_lieGroup (G := G) ∞
  lieMap_mem_fixedSubalgebra_iff (D.coe_restrict_θ_apply I' hU)
    (bijective_lieMap_subgroupSubtype_of_isOpen hU).injective

end Restrict

end CartanInvolution

section Restrict

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {U : Subgroup G} [ChartedSpace H' U] [LieGroup I' ∞ U] (hU : IsOpen (U : Set G))

include hU in
/-- **An open subgroup of a real reductive group is real reductive**, for any Lie group structure on
it. In particular this holds for the identity component. -/
theorem IsRealReductive.of_isOpen (h : IsRealReductive I G) : IsRealReductive I' U :=
  isRealReductive_iff_nonempty_cartanInvolution.2 <|
    (isRealReductive_iff_nonempty_cartanInvolution.1 h).map fun D ↦ D.restrict I' hU

namespace ReductiveCartanDatum

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (D : ReductiveCartanDatum I G)

/-- **The restriction of a reductive Cartan datum to an open subgroup** `U`, for any Lie group
structure on the topological group `U`. The form is that of `D`, on the Lie algebra of `U`
identified with that of `G` by the differential of the inclusion. -/
def restrict : ReductiveCartanDatum I' U :=
  D.comap (D.toCartanInvolution.restrict I' hU) (ContinuousMonoidHom.subgroupSubtype U)
    (have := I.t2Space_of_lieGroup (G := G) ∞
     (bijective_lieMap_subgroupSubtype_of_isOpen hU).injective)
    (D.coe_restrict_θ_apply I' hU)

@[simp]
theorem restrict_toCartanInvolution :
    (D.restrict I' hU).toCartanInvolution = D.toCartanInvolution.restrict I' hU :=
  comap_toCartanInvolution ..

/-- The form of the restricted datum is the form of the datum, on the image of the Lie algebra. -/
@[simp]
theorem restrict_form_apply (X Y : LeftInvariantDerivation I' U) :
    (D.restrict I' hU).form X Y =
      D.form ((ContinuousMonoidHom.subgroupSubtype U).lieMap X)
        ((ContinuousMonoidHom.subgroupSubtype U).lieMap Y) :=
  comap_form_apply ..

-- High priority, so that `simp` tries this before unfolding `B_θ` with `innerForm_apply`.
/-- The inner product of the restricted datum is that of the datum, on the image of the Lie
algebra. -/
@[simp high]
theorem restrict_innerForm_apply (X Y : LeftInvariantDerivation I' U) :
    (D.restrict I' hU).innerForm X Y =
      D.innerForm ((ContinuousMonoidHom.subgroupSubtype U).lieMap X)
        ((ContinuousMonoidHom.subgroupSubtype U).lieMap Y) := by
  rw [restrict]
  exact comap_innerForm_apply ..

end ReductiveCartanDatum

end Restrict

end TauCeti.Lie
