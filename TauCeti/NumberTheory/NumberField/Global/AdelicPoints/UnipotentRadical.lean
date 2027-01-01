/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Discrete
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePlacesFinite
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HopfIdeal
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Unipotent
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Adelic points of the unipotent radical of a closed subgroup

Let `G` be an affine group of finite type over a number field `K` and let `P` be a closed subgroup
of `G`, for instance a parabolic subgroup. The adelic points `N(𝔸_K)` of the unipotent radical `N`
of `P` form a closed subgroup of `G(𝔸_K)`, hence a second countable locally compact group, and
conjugating `P` by a rational point `γ ∈ G(K)` conjugates `N(𝔸_K)` by `γ`. The rational points of
`G` in `N(𝔸_K)` are those of `N`, and they form a cocompact subgroup of `N(𝔸_K)`.

## Main declarations

* `TauCeti.AdelicPoints.unipotentRadicalPoints`: the adelic points of the unipotent radical of `P`.
* `TauCeti.AdelicPoints.isClosed_unipotentRadicalPoints`: they are closed in `G(𝔸_K)`.
* `TauCeti.AdelicPoints.map_conj_unipotentRadicalPoints`: the conjugate of `N(𝔸_K)` by
  `γ ∈ G(K)` is the group of adelic points of the unipotent radical of `γ P γ⁻¹`.
* `TauCeti.AdelicPoints.unipotentRadicalPoints_bot`: they are trivial for `P = G` if the unipotent
  radical of `G` is trivial.
* `TauCeti.AdelicPoints.unipotentRadicalPoints_le_of_le`: if `R_u(Q) ⊆ P ⊆ Q`, the adelic points of
  the unipotent radical `R_u(Q)` lie in those of `R_u(P)`. The inclusion `R_u(Q) ⊆ P` is automatic
  if `P` is parabolic (`TauCeti.HopfIdeal.IsParabolic.le_unipotentRadical_of_le`).
* `TauCeti.AdelicPoints.map_diagonal_quotientPointsSubgroup_le_normalizer`: `P(K)` normalises
  `N(𝔸_K)`. So if `P ⊆ Q`, the rational points in the adelic points of `R_u(P)` normalise the adelic
  points of `R_u(Q)`
  (`TauCeti.AdelicPoints.range_diagonal_inf_unipotentRadicalPoints_le_normalizer`).
* `TauCeti.AdelicPoints.diagonal_mem_unipotentRadicalPoints_iff`: a rational point lies in `N(𝔸_K)`
  exactly when it lies in `N(K)`. The same statement as a preimage and as an intersection is
  `TauCeti.AdelicPoints.comap_diagonal_unipotentRadicalPoints` and
  `TauCeti.AdelicPoints.unipotentRadicalPoints_inf_range_diagonal`.
* `TauCeti.AdelicPoints.compactSpace_unipotentRadicalPoints_quotient`: `N(𝔸_K) / N(K)` is compact.
* `TauCeti.AdelicPoints.unipotentRadicalPointsOfInfinitePlacesFinite`: `N(𝔸_K)` as a subgroup of
  `∏_w G(K_w) × G(𝔸_{K,f})`.
* `TauCeti.AdelicPoints.infinitePlacesFiniteContinuousMulEquiv_diagonal_mem_normalizer`,
  `TauCeti.AdelicPoints.infinitePlacesFiniteContinuousMulEquiv_diagonal_mapDomain_mem_sup`: in this
  form, `P(K)` normalises `N(𝔸_K)`, and a homomorphism `M → P` maps `M(K)` into the group generated
  by `N(𝔸_K)` and the rational points normalising it.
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

/-- If the unipotent radical of `G` is trivial, for instance if `G` is reductive, its group of
adelic points is trivial. The whole group `G` is cut out by the zero ideal. -/
theorem unipotentRadicalPoints_bot
    (hG : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation K G) :
    unipotentRadicalPoints (⊥ : HopfIdeal K G) = ⊥ := by
  rw [unipotentRadicalPoints_def, HopfIdeal.unipotentRadical_bot, hG, eq_bot_iff]
  exact fun _ hx ↦ eq_one_of_mem_quotientPointsSubgroup_augmentation G.obj _ hx

/-- For closed subgroups `R_u(Q) ⊆ P ⊆ Q` of `G`, the adelic points of the unipotent radical of `Q`
are contained in those of the unipotent radical of `P`. The inclusions of subgroups are reversed on
defining ideals. -/
theorem unipotentRadicalPoints_le_of_le {P Q : HopfIdeal K G} (hQP : Q ≤ P)
    (hPQ : P ≤ Q.unipotentRadical) : unipotentRadicalPoints Q ≤ unipotentRadicalPoints P := by
  rw [unipotentRadicalPoints_def, unipotentRadicalPoints_def]
  exact quotientPointsSubgroup_le_of_le _
    ((HopfIdeal.unipotentRadical_le_unipotentRadical_iff hQP).mpr hPQ) _

/-- A rational point lies in `N(𝔸_K)` exactly when it lies in `N(K)`. -/
@[simp]
theorem diagonal_mem_unipotentRadicalPoints_iff (P : HopfIdeal K G) (γ : WithConv (G →ₐ[K] K)) :
    diagonal (𝓞 K) K G γ ∈ unipotentRadicalPoints P ↔
      γ ∈ quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K) := by
  rw [unipotentRadicalPoints_def, diagonal_mem_quotientPointsSubgroup_iff]

/-- `N(K) = N(𝔸_K) ∩ G(K)`, as the preimage of `N(𝔸_K)` under the rational diagonal. -/
theorem comap_diagonal_unipotentRadicalPoints (P : HopfIdeal K G) :
    (unipotentRadicalPoints P).comap (diagonal (𝓞 K) K G) =
      quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K) := by
  rw [unipotentRadicalPoints_def, comap_diagonal_quotientPointsSubgroup]

/-- `N(K) = N(𝔸_K) ∩ G(K)`: the intersection of `N(𝔸_K)` with the image of `G(K)` is the image of
`N(K)` under the rational diagonal. -/
theorem unipotentRadicalPoints_inf_range_diagonal (P : HopfIdeal K G) :
    unipotentRadicalPoints P ⊓ (diagonal (𝓞 K) K G).range =
      (quotientPointsSubgroup G.obj P.unipotentRadical (CommAlgCat.of K K)).map
        (diagonal (𝓞 K) K G) := by
  rw [unipotentRadicalPoints_def, map_diagonal_quotientPointsSubgroup]

/-- The rational points of a closed subgroup `P` of `G` normalise the adelic points of the unipotent
radical of `P`. -/
theorem map_diagonal_quotientPointsSubgroup_le_normalizer (P : HopfIdeal K G) :
    (quotientPointsSubgroup G.obj P (CommAlgCat.of K K)).map (diagonal (𝓞 K) K G) ≤
      Subgroup.normalizer (unipotentRadicalPoints P : Set (AdelicPoints (𝓞 K) K G)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, map_conj_unipotentRadicalPoints,
    HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup P hγ]

/-- For closed subgroups `P ⊆ Q` of `G`, the rational points in the adelic points of the unipotent
radical of `P` normalise the adelic points of the unipotent radical of `Q`, because they lie in
`Q(K)`. The inclusion is reversed on defining ideals. -/
theorem range_diagonal_inf_unipotentRadicalPoints_le_normalizer {P Q : HopfIdeal K G}
    (hQP : Q ≤ P) :
    (diagonal (𝓞 K) K G).range ⊓ unipotentRadicalPoints P ≤
      Subgroup.normalizer (unipotentRadicalPoints Q : Set (AdelicPoints (𝓞 K) K G)) := by
  rw [inf_comm, unipotentRadicalPoints_inf_range_diagonal]
  refine le_trans (Subgroup.map_mono ?_) (map_diagonal_quotientPointsSubgroup_le_normalizer Q)
  exact quotientPointsSubgroup_le_of_le _ (hQP.trans P.le_unipotentRadical) _

/-- The space `N(𝔸_K) / N(K)` of left cosets is compact, for the unipotent radical `N` of a closed
subgroup of `G`. Here `N(K)` is the group of the rational points of `G` in `N(𝔸_K)`. -/
instance compactSpace_unipotentRadicalPoints_quotient (P : HopfIdeal K G) :
    CompactSpace (unipotentRadicalPoints P ⧸
      (diagonal (𝓞 K) K G).range.subgroupOf (unipotentRadicalPoints P)) := by
  rw [unipotentRadicalPoints_def]
  infer_instance

/-! ### Coordinates over the infinite places and the finite adeles -/

/-- The adelic points `N(𝔸_K)` of the unipotent radical of `P` as a subgroup of
`∏_w G(K_w) × G(𝔸_{K,f})`. -/
def unipotentRadicalPointsOfInfinitePlacesFinite (P : HopfIdeal K G) :
    Subgroup ((∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G) :=
  (unipotentRadicalPoints P).map (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G : _ →* _)

theorem unipotentRadicalPointsOfInfinitePlacesFinite_def (P : HopfIdeal K G) :
    unipotentRadicalPointsOfInfinitePlacesFinite P = (unipotentRadicalPoints P).map
      (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G : _ →* _) :=
  (rfl)

theorem coe_unipotentRadicalPointsOfInfinitePlacesFinite (P : HopfIdeal K G) :
    (unipotentRadicalPointsOfInfinitePlacesFinite P : Set _) =
      infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G '' unipotentRadicalPoints P := by
  rw [unipotentRadicalPointsOfInfinitePlacesFinite_def, Subgroup.coe_map, MonoidHom.coe_ofClass]

@[simp]
theorem mem_unipotentRadicalPointsOfInfinitePlacesFinite_iff {P : HopfIdeal K G}
    {g : (∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G} :
    g ∈ unipotentRadicalPointsOfInfinitePlacesFinite P ↔
      (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G).symm g ∈ unipotentRadicalPoints P := by
  rw [← SetLike.mem_coe, coe_unipotentRadicalPointsOfInfinitePlacesFinite]
  refine ⟨?_, fun h ↦ ⟨_, h, ContinuousMulEquiv.apply_symm_apply _ g⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [ContinuousMulEquiv.symm_apply_apply]

/-- The rational points of a closed subgroup `P` of `G` normalise the adelic points of the unipotent
radical of `P`, in the coordinates over the infinite places and the finite adeles. -/
theorem infinitePlacesFiniteContinuousMulEquiv_diagonal_mem_normalizer {P : HopfIdeal K G}
    {γ : WithConv (G →ₐ[K] K)} (hγ : γ ∈ quotientPointsSubgroup G.obj P (CommAlgCat.of K K)) :
    infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G (diagonal (𝓞 K) K G γ) ∈
      Subgroup.normalizer (unipotentRadicalPointsOfInfinitePlacesFinite P : Set _) := by
  rw [unipotentRadicalPointsOfInfinitePlacesFinite_def]
  exact Subgroup.le_normalizer_map _ (Subgroup.mem_map_of_mem _
    (map_diagonal_quotientPointsSubgroup_le_normalizer P (Subgroup.mem_map_of_mem _ hγ)))

/-- A homomorphism `M → P` maps the rational points of `M` into the group generated by `N(𝔸_K)` and
the rational points of `G` normalising it. Constant terms along `P` are left invariant under this
group. -/
theorem infinitePlacesFiniteContinuousMulEquiv_diagonal_mapDomain_mem_sup {P : HopfIdeal K G}
    {L : Type*} [Semiring L] [Bialgebra K L] {φ : G →ₐc[K] L} (hφ : ∀ h ∈ P, φ h = 0)
    (γ : WithConv (L →ₐ[K] K)) :
    infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G
        (diagonal (𝓞 K) K G (BialgHom.mapDomain φ γ)) ∈
      unipotentRadicalPointsOfInfinitePlacesFinite P ⊔
        rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G ⊓
          Subgroup.normalizer (unipotentRadicalPointsOfInfinitePlacesFinite P : Set _) :=
  Subgroup.mem_sup_right ⟨infinitePlacesFiniteContinuousMulEquiv_diagonal_mem _,
    infinitePlacesFiniteContinuousMulEquiv_diagonal_mem_normalizer <|
      (mem_quotientPointsSubgroup_iff ..).2 fun h hh ↦ by simp [hφ h hh]⟩

theorem isClosed_unipotentRadicalPointsOfInfinitePlacesFinite (P : HopfIdeal K G) :
    IsClosed (unipotentRadicalPointsOfInfinitePlacesFinite P : Set
      ((∀ w, InfiniteLocalPoints K G w) × FiniteAdelicPoints (𝓞 K) K G)) := by
  rw [coe_unipotentRadicalPointsOfInfinitePlacesFinite]
  exact (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G).toHomeomorph.isClosedMap _
    (isClosed_unipotentRadicalPoints P)

instance (P : HopfIdeal K G) :
    LocallyCompactSpace (unipotentRadicalPointsOfInfinitePlacesFinite P) :=
  (isClosed_unipotentRadicalPointsOfInfinitePlacesFinite P).isClosedEmbedding_subtypeVal
    |>.locallyCompactSpace

instance (P : HopfIdeal K G) :
    SecondCountableTopology (unipotentRadicalPointsOfInfinitePlacesFinite P) :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- The rational points form a cocompact subgroup of `N(𝔸_K)`, in the coordinates over the infinite
places and the finite adeles. -/
instance (P : HopfIdeal K G) : CompactSpace (unipotentRadicalPointsOfInfinitePlacesFinite P ⧸
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K G).subgroupOf
      (unipotentRadicalPointsOfInfinitePlacesFinite P)) := by
  rw [rationalSubgroupOfInfinitePlacesFinite_def, unipotentRadicalPointsOfInfinitePlacesFinite_def]
  exact Subgroup.compactSpace_map_quotient_subgroupOf
    (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K G).continuous _ _

end AdelicPoints

end TauCeti
