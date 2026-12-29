/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Discrete
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Adelic points of the unipotent radical of a closed subgroup

Let `G` be an affine group of finite type over a number field `K` and let `P` be a closed subgroup
of `G`, for instance a parabolic subgroup. The adelic points `N(𝔸_K)` of the unipotent radical `N`
of `P` form a closed subgroup of `G(𝔸_K)`, hence a second countable locally compact group, and
conjugating `P` by a rational point `γ ∈ G(K)` conjugates `N(𝔸_K)` by `γ`.

## Main declarations

* `TauCeti.AdelicPoints.unipotentRadicalPoints`: the adelic points of the unipotent radical of `P`.
* `TauCeti.AdelicPoints.isClosed_unipotentRadicalPoints`: they are closed in `G(𝔸_K)`.
* `TauCeti.AdelicPoints.map_conj_unipotentRadicalPoints`: the conjugate of `N(𝔸_K)` by
  `γ ∈ G(K)` is the group of adelic points of the unipotent radical of `γ P γ⁻¹`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.CommHopfAlgCat

universe u

namespace TauCeti

namespace AdelicPoints

variable {K : Type u} [Field K] [NumberField K] {G : FiniteTypeCommHopfAlgCat.{u, u} K}

/-- The adelic points `N(𝔸_K)` of the unipotent radical `N` of a closed subgroup `P` of `G`. -/
def unipotentRadicalPoints (P : HopfIdeal K G) : Subgroup (AdelicPoints (𝓞 K) K G) :=
  quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K (AdeleRing (𝓞 K) K))

/-- The adelic points of the unipotent radical as the points cut out by its Hopf ideal. -/
theorem unipotentRadicalPoints_def (P : HopfIdeal K G) :
    unipotentRadicalPoints P =
      quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K (AdeleRing (𝓞 K) K)) :=
  (rfl)

/-- The adelic points of the unipotent radical are closed in `G(𝔸_K)`. -/
theorem isClosed_unipotentRadicalPoints (P : HopfIdeal K G) :
    IsClosed (unipotentRadicalPoints P : Set (AdelicPoints (𝓞 K) K G)) := by
  rw [unipotentRadicalPoints_def]
  exact PointTopology.isClosed_quotientPointsSubgroup _ G.obj P.unipotentRadical

instance (P : HopfIdeal K G) : LocallyCompactSpace (unipotentRadicalPoints P) :=
  (isClosed_unipotentRadicalPoints P).isClosedEmbedding_subtypeVal.locallyCompactSpace

instance (P : HopfIdeal K G) : SecondCountableTopology (unipotentRadicalPoints P) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- For a rational point `γ`, the adelic points of the unipotent radical of `γ P γ⁻¹` are the
conjugate by `γ` of those of the unipotent radical of `P`. -/
theorem map_conj_unipotentRadicalPoints (P : HopfIdeal K G) (γ : WithConv (G →ₐ[K] K)) :
    (unipotentRadicalPoints P).map (MulAut.conj (diagonal (𝓞 K) K G γ)) =
      unipotentRadicalPoints (P.conjugate γ) := by
  rw [unipotentRadicalPoints_def, unipotentRadicalPoints_def, HopfIdeal.unipotentRadical_conjugate,
    quotientPointsSubgroup_conjugate, diagonal_eq_mapValue]
  exact map_conj_eq_conj_smul _ _

end AdelicPoints

end TauCeti
