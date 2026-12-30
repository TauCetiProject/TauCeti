/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Reciprocity

/-!
# The quotient of the local Weil group by the commutators of a finite layer

Let `L/K` be a finite normal extension of nonarchimedean local fields, embedded in `Kˢ` by `ι`. The
Weil group `W_L` is the kernel of the restriction `W_K → Gal(L/K)`, and `W_K / closure [W_L, W_L]`
is an extension of `Gal(L/K)` by `W_L^ab`. The local Artin map identifies `W_L^ab` with `Lˣ`, so
this is a group extension

`1 → Lˣ → W_K / closure [W_L, W_L] → Gal(L/K) → 1`.

This file constructs the extension, shows that it induces the Galois action on `Lˣ`, and compares
the extensions of the layers of a tower `K ⊆ L ⊆ M`: the projection between the middle groups is
restriction `Gal(M/K) → Gal(L/K)` on the quotients and the norm `Mˣ → Lˣ` on the kernels.

The Artin map is normalized arithmetically: uniformizers correspond to arithmetic Frobenius lifts.

## Main definitions

* `TauCeti.ClassFieldTheory.weilCommutatorSubgroup`: the closed commutator subgroup of the kernel of
  `W_K → Gal(L/K)`.
* `TauCeti.ClassFieldTheory.WeilQuotient`: the quotient of `W_K` by it.
* `TauCeti.ClassFieldTheory.weilQuotientExtension`: the extension of `Gal(L/K)` by `Lˣ`.
* `TauCeti.ClassFieldTheory.weilQuotientMap`: the projection between the quotients of a tower.

## Main results

* `TauCeti.ClassFieldTheory.map_weilTransfer_topologicalClosure_commutator`: the subgroup is the
  image of `closure [W_L, W_L]`.
* `TauCeti.ClassFieldTheory.inducesAction_weilQuotientExtension`: the extension induces the Galois
  action on `Lˣ`.
* `TauCeti.ClassFieldTheory.isOpenEmbedding_weilQuotientExtension_inl`: `Lˣ` is an open subgroup of
  the middle group, with its own topology.
* `TauCeti.ClassFieldTheory.weilQuotientMap_inl`: the projection of a tower is the norm on the
  kernels.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open Topology

namespace TauCeti.ClassFieldTheory

/-! ### The quotient of the Weil group -/

section Quotient

universe u v

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable (L : Type v) [Field L] [Algebra K L] [Normal K L] (ι : L →ₐ[K] SeparableClosure K)

/-- The closed commutator subgroup of the kernel of the restriction `W_K → Gal(L/K)`. For a finite
extension `L/K` of local fields it is the closed commutator subgroup of `W_L`, by
`map_weilTransfer_topologicalClosure_commutator`. -/
def weilCommutatorSubgroup : Subgroup (WeilGroup K) :=
  ⁅(weilRestrict K L ι).ker, (weilRestrict K L ι).ker⁆.topologicalClosure

/-- The defining equation of `weilCommutatorSubgroup`. -/
theorem weilCommutatorSubgroup_def :
    weilCommutatorSubgroup K L ι =
      ⁅(weilRestrict K L ι).ker, (weilRestrict K L ι).ker⁆.topologicalClosure :=
  (rfl)

instance normal_weilCommutatorSubgroup : (weilCommutatorSubgroup K L ι).Normal :=
  Subgroup.is_normal_topologicalClosure _

/-- The subgroup `weilCommutatorSubgroup K L ι` is closed. -/
theorem isClosed_weilCommutatorSubgroup :
    IsClosed (weilCommutatorSubgroup K L ι : Set (WeilGroup K)) :=
  Subgroup.isClosed_topologicalClosure _

/-- Elements of `weilCommutatorSubgroup K L ι` restrict to the identity on `L`. -/
theorem weilCommutatorSubgroup_le_ker_weilRestrict :
    weilCommutatorSubgroup K L ι ≤ (weilRestrict K L ι).ker :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left _ _)
    (isClosed_singleton.preimage (continuous_weilRestrict K L ι))

/-- The quotient `W_K / closure [W_L, W_L]` of the Weil group of `K`, for a normal extension `L/K`
embedded in `Kˢ` by `ι`. -/
abbrev WeilQuotient : Type u := WeilGroup K ⧸ weilCommutatorSubgroup K L ι

instance t2Space_weilQuotient : T2Space (WeilQuotient K L ι) :=
  have : IsClosed (weilCommutatorSubgroup K L ι : Set (WeilGroup K)) :=
    isClosed_weilCommutatorSubgroup K L ι
  inferInstance

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]

/-- For a finite normal extension `L/K` of local fields, `weilCommutatorSubgroup K L ι` is the image
in `W_K` of the closed commutator subgroup of `W_L`. -/
theorem map_weilTransfer_topologicalClosure_commutator :
    (commutator (WeilGroup L)).topologicalClosure.map (weilTransfer K L ι) =
      weilCommutatorSubgroup K L ι := by
  have hcl : IsClosedEmbedding (weilTransfer K L ι) :=
    ⟨isEmbedding_weilTransfer K L ι,
      Subgroup.isClosed_of_isOpen _ (isOpen_range_weilTransfer K L ι)⟩
  rw [weilCommutatorSubgroup, ← range_weilTransfer_eq_ker_weilRestrict, ← map_commutator_eq]
  exact SetLike.coe_injective (hcl.closure_image_eq _).symm

end Quotient

/-! ### The extension -/

section Extension

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [Normal K L] (ι : L →ₐ[K] SeparableClosure K)

/-- The inclusion `W_L^ab → W_K / closure [W_L, W_L]`, composed with the Artin map of `L`. -/
private def weilQuotientInl : Lˣ →* WeilQuotient K L ι :=
  (QuotientGroup.map _ _ (weilTransfer K L ι) (Subgroup.map_le_iff_le_comap.1
    (map_weilTransfer_topologicalClosure_commutator K L ι).le)).comp (weilArtinMap L)

variable {K L} in
private theorem weilQuotientInl_eq_mk {x : Lˣ} {w : WeilGroup L}
    (hw : (w : TopologicalAbelianization (WeilGroup L)) = weilArtinMap L x) :
    weilQuotientInl K L ι x = (weilTransfer K L ι w : WeilQuotient K L ι) := by
  rw [weilQuotientInl, MonoidHom.comp_apply, ← hw]
  exact QuotientGroup.map_mk _ _ _ _ w

/-- **The extension `1 → Lˣ → W_K / closure [W_L, W_L] → Gal(L/K) → 1`** of a finite normal
extension `L/K` of nonarchimedean local fields embedded in `Kˢ` by `ι`. The projection is induced by
the restriction `W_K → Gal(L/K)`, and the inclusion is the Artin map `Lˣ ≃ W_L^ab` followed by the
map that `W_L → W_K` induces. -/
def weilQuotientExtension : GroupExtension Lˣ (WeilQuotient K L ι) Gal(L/K) where
  inl := weilQuotientInl K L ι
  rightHom := QuotientGroup.lift _ (weilRestrict K L ι)
    (weilCommutatorSubgroup_le_ker_weilRestrict K L ι)
  inl_injective := by
    refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap L x)
    rw [weilQuotientInl_eq_mk ι hw, QuotientGroup.eq_one_iff,
      ← map_weilTransfer_topologicalClosure_commutator,
      Subgroup.mem_map_iff_mem (injective_weilTransfer K L ι), ← QuotientGroup.eq_one_iff] at hx
    exact (map_eq_one_iff _ (injective_weilArtinMap L)).1 (hw.symm.trans hx)
  range_inl_eq_ker_rightHom := by
    ext y
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective y
    rw [MonoidHom.mem_ker, QuotientGroup.lift_mk, ← MonoidHom.mem_ker,
      ← range_weilTransfer_eq_ker_weilRestrict]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective (weilArtinMap L x)
      rw [weilQuotientInl_eq_mk ι hv, QuotientGroup.eq] at hx
      have h := weilCommutatorSubgroup_le_ker_weilRestrict K L ι hx
      rw [← range_weilTransfer_eq_ker_weilRestrict] at h
      exact (Subgroup.mul_mem_cancel_left _ (inv_mem (MonoidHom.mem_range.2 ⟨v, rfl⟩))).1 h
    · rintro ⟨v, rfl⟩
      obtain ⟨x, hx⟩ := surjective_weilArtinMap L v
      exact ⟨x, weilQuotientInl_eq_mk ι hx.symm⟩
  rightHom_surjective := by
    have : FiniteDimensional K L := finite_of_valuativeExtension K L
    exact QuotientGroup.lift_surjective_of_surjective _ _ (surjective_weilRestrict K L ι) _

variable {K L}

/-- The projection of the class of `w ∈ W_K` is the restriction of `w` to `L`. -/
@[simp]
theorem weilQuotientExtension_rightHom_mk (w : WeilGroup K) :
    (weilQuotientExtension K L ι).rightHom (w : WeilQuotient K L ι) = weilRestrict K L ι w :=
  QuotientGroup.lift_mk _ (weilCommutatorSubgroup_le_ker_weilRestrict K L ι) w

/-- The inclusion takes `x ∈ Lˣ` to the class of any `w ∈ W_L` that represents its Artin symbol. -/
theorem weilQuotientExtension_inl_eq_mk {x : Lˣ} {w : WeilGroup L}
    (hw : (w : TopologicalAbelianization (WeilGroup L)) = weilArtinMap L x) :
    (weilQuotientExtension K L ι).inl x = (weilTransfer K L ι w : WeilQuotient K L ι) :=
  weilQuotientInl_eq_mk ι hw

/-- **The extension induces the Galois action**: conjugation in `W_K / closure [W_L, W_L]` acts on
`Lˣ` through `Gal(L/K)`. -/
theorem inducesAction_weilQuotientExtension : (weilQuotientExtension K L ι).InducesAction := by
  rw [GroupExtension.inducesAction_iff]
  intro e x
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective e
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (weilArtinMap L x)
  -- `W_L` is normal in `W_K`
  obtain ⟨τ', hτ'⟩ : w * weilTransfer K L ι τ * w⁻¹ ∈ (weilTransfer K L ι).range := by
    rw [range_weilTransfer_eq_ker_weilRestrict]
    refine (MonoidHom.normal_ker _).conj_mem _ ?_ w
    rw [← range_weilTransfer_eq_ker_weilRestrict]
    exact ⟨τ, rfl⟩
  apply (weilQuotientExtension K L ι).inl_injective
  rw [GroupExtension.inl_conjAct_comm, weilQuotientExtension_rightHom_mk,
    weilQuotientExtension_inl_eq_mk ι hτ,
    weilQuotientExtension_inl_eq_mk ι (mk_eq_weilArtinMap_smul ι hτ hτ'), hτ', QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv]

/-- The projection `W_K / closure [W_L, W_L] → Gal(L/K)` is continuous. -/
theorem continuous_weilQuotientExtension_rightHom :
    Continuous (weilQuotientExtension K L ι).rightHom :=
  continuous_quot_lift _ (continuous_weilRestrict K L ι)

/-- **`Lˣ` is an open subgroup of `W_K / closure [W_L, W_L]`**, with its own topology. -/
theorem isOpenEmbedding_weilQuotientExtension_inl :
    IsOpenEmbedding (weilQuotientExtension K L ι).inl := by
  let f : TopologicalAbelianization (WeilGroup L) →* WeilQuotient K L ι :=
    QuotientGroup.map _ _ (weilTransfer K L ι) (Subgroup.map_le_iff_le_comap.1
      (map_weilTransfer_topologicalClosure_commutator K L ι).le)
  have hcomp : ⇑f ∘ QuotientGroup.mk = QuotientGroup.mk ∘ weilTransfer K L ι := rfl
  have hf : Continuous f := continuous_quot_lift _
    (QuotientGroup.continuous_mk.comp (continuous_weilTransfer K L ι))
  have hfo : IsOpenMap f := by
    refine .of_comp QuotientGroup.continuous_mk QuotientGroup.mk_surjective ?_
    rw [hcomp]
    exact QuotientGroup.isOpenMap_coe.comp (isOpenMap_weilTransfer K L ι)
  refine .of_continuous_injective_isOpenMap (hf.comp (continuous_weilArtinMap L))
    (weilQuotientExtension K L ι).inl_injective (hfo.comp ?_)
  exact isOpenMap_weilArtinMap L

end Extension

/-! ### Towers -/

section Tower

section Map

universe u v w

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable (L : Type v) [Field L] [Algebra K L] [Normal K L]
variable (M : Type w) [Field M] [Algebra K M] [Normal K M] [Algebra L M] [IsScalarTower K L M]
  (κ : M →ₐ[K] SeparableClosure K)

/-- In a tower `K ⊆ L ⊆ M` the restriction `W_K → Gal(L/K)` is the restriction `W_K → Gal(M/K)`
followed by `Gal(M/K) → Gal(L/K)`. -/
theorem restrictNormalHom_weilRestrict (w : WeilGroup K) :
    AlgEquiv.restrictNormalHom L (weilRestrict K M κ w) =
      weilRestrict K L (κ.comp (IsScalarTower.toAlgHom K L M)) w := by
  ext x
  refine (κ.comp (IsScalarTower.toAlgHom K L M)).injective ?_
  refine Eq.trans ?_ (weilRestrict_commutes _ w x).symm
  exact (congrArg κ (AlgEquiv.restrictNormal_commutes _ L x)).trans
    (weilRestrict_commutes κ w (algebraMap L M x))

/-- In a tower `K ⊆ L ⊆ M` the closed commutator subgroup of the layer `M` lies in that of `L`. -/
theorem weilCommutatorSubgroup_le :
    weilCommutatorSubgroup K M κ ≤
      weilCommutatorSubgroup K L (κ.comp (IsScalarTower.toAlgHom K L M)) := by
  have h : (weilRestrict K M κ).ker ≤
      (weilRestrict K L (κ.comp (IsScalarTower.toAlgHom K L M))).ker := fun w hw ↦ by
    rw [MonoidHom.mem_ker] at hw ⊢
    rw [← restrictNormalHom_weilRestrict, hw, map_one]
  exact Subgroup.topologicalClosure_mono (Subgroup.commutator_mono h h)

/-- The projection `W_K / closure [W_M, W_M] → W_K / closure [W_L, W_L]` of a tower
`K ⊆ L ⊆ M`. -/
def weilQuotientMap :
    WeilQuotient K M κ →* WeilQuotient K L (κ.comp (IsScalarTower.toAlgHom K L M)) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (weilCommutatorSubgroup_le K L M κ)

@[simp]
theorem weilQuotientMap_mk (w : WeilGroup K) :
    weilQuotientMap K L M κ (w : WeilQuotient K M κ) = w :=
  (rfl)

/-- The projection between the quotients of a tower is continuous. -/
theorem continuous_weilQuotientMap : Continuous (weilQuotientMap K L M κ) :=
  continuous_quot_lift _ QuotientGroup.continuous_mk

/-- The projection between the quotients of a tower is surjective. -/
theorem surjective_weilQuotientMap : Function.Surjective (weilQuotientMap K L M κ) := fun y ↦ by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨w, rfl⟩

end Map

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [Normal K L]
variable {M : Type} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [ValuativeExtension K M] [Normal K M] [Algebra L M] [IsScalarTower K L M]
  (κ : M →ₐ[K] SeparableClosure K)

/-- The projection of a tower lies over the restriction `Gal(M/K) → Gal(L/K)`. -/
@[simp]
theorem weilQuotientExtension_rightHom_weilQuotientMap (e : WeilQuotient K M κ) :
    (weilQuotientExtension K L (κ.comp (IsScalarTower.toAlgHom K L M))).rightHom
        (weilQuotientMap K L M κ e) =
      AlgEquiv.restrictNormalHom L ((weilQuotientExtension K M κ).rightHom e) := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective e
  rw [weilQuotientMap_mk, weilQuotientExtension_rightHom_mk, weilQuotientExtension_rightHom_mk,
    restrictNormalHom_weilRestrict]

/-- **The projection of a tower is the norm on the kernels.** -/
@[simp]
theorem weilQuotientMap_inl (x : Mˣ) :
    weilQuotientMap K L M κ ((weilQuotientExtension K M κ).inl x) =
      (weilQuotientExtension K L (κ.comp (IsScalarTower.toAlgHom K L M))).inl
        (Algebra.normUnits L x) := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap M x)
  obtain ⟨v, hv, hv'⟩ := exists_weilTransfer_eq_and_mk_eq_weilArtinMap_normUnits (L := L) κ hw
  rw [weilQuotientExtension_inl_eq_mk κ hw, weilQuotientMap_mk,
    weilQuotientExtension_inl_eq_mk _ hv', hv]

end Tower

end TauCeti.ClassFieldTheory
