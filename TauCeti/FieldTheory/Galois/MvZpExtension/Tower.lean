/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.MvZpExtension
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Classification

/-!
# Multivariate ℤ_p-extensions over intermediate fields

In a tower `K → M → L` with `L / K` a multivariate ℤ_p-extension, the coordinates on
`Gal(L/K)` identify `Gal(L/M)` with the closed subgroup fixing the image of `M`.
The closed and open subgroup classifications in
`TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Classification` give product
coordinates on `Gal(L/M)` of at most the original rank, and of the same rank when
`M / K` is finite.

For any choice of coordinates on both groups, `towerTopHom` expresses restriction of
scalars in these coordinates. It records how the two products fit together even when
there is no preferred basis of the subgroup.
-/

public section

namespace TauCeti.MvZpExtension

universe u v

variable {p : ℕ} [Fact p.Prime] {ι : Type u} {κ : Type v} {K L : Type*}
    [Field K] [Field L] [Algebra K L] (E : MvZpExtension p ι K L)
    (M : Type*) [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]

/-- The original coordinates identify the Galois group over `M` with the image of the
subgroup fixing `M` in the product of p-adic integers. -/
noncomputable def towerTopEquiv :
    Gal(L/M) ≃ₜ* (embeddingSubgroup K M L).map
      (MonoidHom.ofClass (E.galEquiv : Gal(L/K) ≃* Multiplicative (ι → ℤ_[p]))) := by
  have := E.isGalois
  have : Algebra.IsAlgebraic K M := .tower_bot K M L
  let e := algEquivEquivEmbeddingSubgroup K M L
  have he : Topology.IsEmbedding e := by
    apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    rw [show Subtype.val ∘ e = (AlgEquiv.restrictScalarsHom K : Gal(L/M) →* Gal(L/K)) from
      funext (coe_algEquivEquivEmbeddingSubgroup_apply K M L)]
    exact AlgEquiv.isEmbedding_restrictScalarsHom K M L
  have h := isHomeomorph_iff_isEmbedding_surjective.mpr ⟨he, e.surjective⟩
  exact (e.toContinuousMulEquiv fun _ ↦ h.isQuotientMap.isOpen_preimage).trans
    (E.galEquiv.subgroupMap _)

/-- The identification with the fixing subgroup sends an automorphism to its original
coordinates after restriction of scalars. -/
@[simp]
theorem coe_towerTopEquiv_apply (σ : Gal(L/M)) :
    (E.towerTopEquiv M σ : Multiplicative (ι → ℤ_[p])) = E.galEquiv (σ.restrictScalars K) := by
  dsimp only [towerTopEquiv]
  rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.coe_subgroupMap_apply]
  exact congrArg E.galEquiv (coe_algEquivEquivEmbeddingSubgroup_apply K M L σ)

/-- The subgroup fixing `M` is closed in product coordinates. -/
theorem isClosed_map_embeddingSubgroup :
    IsClosed ((embeddingSubgroup K M L).map E.galEquiv.toMonoidHom :
      Set (Multiplicative (ι → ℤ_[p]))) := by
  have := E.isGalois
  have : Algebra.IsAlgebraic K M := .tower_bot K M L
  exact E.galEquiv.toHomeomorph.isClosedMap _ (isClosed_embeddingSubgroup K M L)

/-- The subgroup fixing `M` is open in product coordinates exactly when `M / K` is finite. -/
theorem isOpen_map_embeddingSubgroup_iff :
    IsOpen ((embeddingSubgroup K M L).map E.galEquiv.toMonoidHom :
      Set (Multiplicative (ι → ℤ_[p]))) ↔ FiniteDimensional K M := by
  have := E.isGalois
  refine E.galEquiv.toHomeomorph.isOpen_image.trans ?_
  rw [embeddingSubgroup_def]
  exact (InfiniteGalois.isOpen_iff_finite _).trans
    (Module.Finite.equiv_iff (IsScalarTower.toAlgHom K M L).equivFieldRange.toLinearEquiv).symm

include E in
/-- The extension over any intermediate field admits product coordinates with an index
type in the original universe of cardinality at most the original rank. -/
theorem nonempty_towerTop :
    ∃ κ : Type u, Cardinal.mk κ ≤ Cardinal.mk ι ∧ Nonempty (MvZpExtension p κ M L) := by
  have := E.isGalois
  obtain ⟨κ, hκι, ⟨e⟩⟩ := Subgroup.exists_continuousMulEquiv_pi_padicInt_of_isClosed _
    (E.isClosed_map_embeddingSubgroup M)
  exact ⟨κ, hκι, ⟨⟨IsGalois.tower_top_of_isGalois K M L, (E.towerTopEquiv M).trans e⟩⟩⟩

include E in
/-- A finite extension of the base preserves the full index type, even in infinite rank. -/
theorem nonempty_towerTop_of_finite [FiniteDimensional K M] :
    Nonempty (MvZpExtension p ι M L) := by
  have := E.isGalois
  obtain ⟨e⟩ := Subgroup.nonempty_continuousMulEquiv_pi_padicInt_of_isOpen _
    ((E.isOpen_map_embeddingSubgroup_iff M).mpr inferInstance)
  exact ⟨⟨IsGalois.tower_top_of_isGalois K M L, (E.towerTopEquiv M).trans e⟩⟩

variable {M} (E' : MvZpExtension p κ M L)

/-- The inclusion of Galois groups in the chosen product coordinates on both extensions. -/
noncomputable def towerTopHom :
    Multiplicative (κ → ℤ_[p]) →ₜ* Multiplicative (ι → ℤ_[p]) :=
  (ContinuousMonoidHom.subgroupSubtype _).comp
    (E'.galEquiv.symm.trans (E.towerTopEquiv M)).toContinuousMonoidHom

/-- The coordinate diagram commutes with restriction of scalars. -/
@[simp]
theorem towerTopHom_galEquiv (σ : Gal(L/M)) :
    E.towerTopHom E' (E'.galEquiv σ) = E.galEquiv (σ.restrictScalars K) := by
  simp [towerTopHom, ContinuousMulEquiv.coe_toContinuousMonoidHom]

/-- The image in the original coordinates is exactly the subgroup fixing `M`. -/
theorem range_towerTopHom :
    (E.towerTopHom E').toMonoidHom.range =
      (embeddingSubgroup K M L).map E.galEquiv.toMonoidHom :=
  (MonoidHom.range_comp_of_surjective _ _
    (E'.galEquiv.symm.trans (E.towerTopEquiv M)).surjective).trans (Subgroup.range_subtype _)

/-- Restriction of scalars is a closed embedding in any product coordinates. -/
theorem isClosedEmbedding_towerTopHom : Topology.IsClosedEmbedding (E.towerTopHom E') :=
  (E.isClosed_map_embeddingSubgroup M).isClosedEmbedding_subtypeVal.comp
    (E'.galEquiv.symm.trans (E.towerTopEquiv M)).toHomeomorph.isClosedEmbedding

/-- In any coordinates the inclusion is open exactly when the intermediate field is finite
over the base. -/
theorem isOpenEmbedding_towerTopHom_iff :
    Topology.IsOpenEmbedding (E.towerTopHom E') ↔ FiniteDimensional K M := by
  rw [← E.isOpen_map_embeddingSubgroup_iff M, ← E.range_towerTopHom E']
  exact ⟨fun h ↦ h.isOpen_range, fun h ↦ ⟨(E.isClosedEmbedding_towerTopHom E').isEmbedding, h⟩⟩

include E E' in
/-- The rank over the intermediate field is bounded by the original rank for arbitrary
choices of coordinates, including index types in different universes. -/
theorem lift_cardinalMk_towerTop_le :
    Cardinal.lift.{u} (Cardinal.mk κ) ≤ Cardinal.lift.{v} (Cardinal.mk ι) :=
  (E.towerTopHom E').lift_cardinalMk_le_of_injective_padicIntPi
    (E.isClosedEmbedding_towerTopHom E').injective

end TauCeti.MvZpExtension
