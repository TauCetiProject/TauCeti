/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.FieldTheory.Galois.FiniteIndex
public import TauCeti.FieldTheory.Galois.Quotient
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

/-!
# Corresponding intermediate fields under an isomorphism of Galois groups

Let `E/K` and `E'/L` be Galois extensions, finite or infinite, and let
`σ : Gal(E/K) ≃ₜ* Gal(E'/L)` be an isomorphism of topological groups. No relation between the
fields themselves is assumed. By the fundamental theorem of infinite Galois theory `σ` matches the
intermediate fields of the two extensions: the field *corresponding* to `F`, often written `F^σ`,
is the fixed field of `σ(Gal(E/F))`. This file defines the correspondence and records what it
preserves: inclusions, composita, intersections, degrees, and being Galois.

Corresponding fields `F` and `F'` carry their own Galois groups along. The isomorphism `σ`
restricts to `Gal(E/F) ≃ₜ* Gal(E'/F')`, and when `F/K` and `F'/L` are normal it descends to
`Gal(F/K) ≃ₜ* Gal(F'/L)`. Both constructions take the target field `F'` as an argument, together
with the hypothesis that `σ` carries the fixing subgroup of `F` onto that of `F'`, so that they
apply when `F'` is given by a description of its own (a maximal subextension of some kind, say);
`ContinuousMulEquiv.map_fixingSubgroup` supplies the hypothesis for `F' = F^σ`. The correspondences
attached to the restricted and to the descended isomorphism agree with that of `σ`.

An isomorphism `σ` need not come from the fields. When it is conjugation by a field isomorphism
`τ : E ≃+* E'`, the corresponding field is the image `τ(F)`; for conjugation by `g ∈ Gal(E/K)` it
is the conjugate field `g(F)`.

## Main definitions

* `ContinuousMulEquiv.intermediateFieldOrderIso`: the order isomorphism `F ↦ F^σ` between the
  intermediate fields of `E/K` and those of `E'/L`. Its compatibility with composita and
  intersections, also infinite ones, is `OrderIso.map_sup`, `OrderIso.map_inf`,
  `OrderIso.map_iSup` and `OrderIso.map_iInf`, and `OrderIso.map_bot`, `OrderIso.map_top` give
  `K ↦ L` and `E ↦ E'`.
* `ContinuousMulEquiv.ofFixingSubgroups`: the restriction `Gal(E/F) ≃ₜ* Gal(E'/F')`.
* `ContinuousMulEquiv.restrictNormal`: the induced isomorphism `Gal(F/K) ≃ₜ* Gal(F'/L)`.

## Main results

* `ContinuousMulEquiv.map_fixingSubgroup`: `σ(Gal(E/F)) = Gal(E'/F^σ)`.
* `ContinuousMulEquiv.finrank_intermediateFieldOrderIso`,
  `ContinuousMulEquiv.relfinrank_intermediateFieldOrderIso`: `[F^σ : L] = [F : K]` and
  `[F₂^σ : F₁^σ] = [F₂ : F₁]`.
* `ContinuousMulEquiv.isGalois_intermediateFieldOrderIso_iff`,
  `ContinuousMulEquiv.isGalois_extendScalars_intermediateFieldOrderIso_iff`: `F^σ/L` is Galois
  exactly when `F/K` is, and `F₂^σ/F₁^σ` exactly when `F₂/F₁` is.
* `ContinuousMulEquiv.lift_intermediateFieldOrderIso_restrictNormal`: for `M` between `K` and `F`,
  the isomorphism induced on `Gal(F/K)` gives the same corresponding field as `σ`.
* `ContinuousMulEquiv.map_mem_intermediateFieldOrderIso_iff`: if `σ` is compatible with a field
  homomorphism `τ : E → E'`, then `τ x ∈ F^σ` exactly when `x ∈ F`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter IV, §1, for the Galois correspondence of an
  infinite extension.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter XII, §2,
  where the correspondence `F ↦ F^σ` is applied to absolute Galois groups of number fields.
-/

public section

open IntermediateField

namespace ContinuousMulEquiv

variable {K L E E' : Type*} [Field K] [Field L] [Field E] [Field E'] [Algebra K E] [Algebra L E']
  (σ : Gal(E/K) ≃ₜ* Gal(E'/L))

section OrderIso

variable [IsGalois K E] [IsGalois L E']

/-- **The correspondence of intermediate fields** attached to an isomorphism
`σ : Gal(E/K) ≃ₜ* Gal(E'/L)` of topological groups: the order isomorphism sending `F` to the fixed
field of `σ(Gal(E/F))`. -/
def intermediateFieldOrderIso : IntermediateField K E ≃o IntermediateField L E' :=
  InfiniteGalois.IntermediateFieldEquivClosedSubgroup.trans
    (σ.closedSubgroupOrderIso.dual.trans
      InfiniteGalois.IntermediateFieldEquivClosedSubgroup.symm)

/-- The field corresponding to `F` is the fixed field of `σ(Gal(E/F))`. -/
theorem intermediateFieldOrderIso_apply (F : IntermediateField K E) :
    σ.intermediateFieldOrderIso F =
      fixedField (F.fixingSubgroup.map σ.toMulEquiv.toMonoidHom) :=
  -- By the definitions of `intermediateFieldOrderIso` and of Mathlib's Galois correspondence, the
  -- left side is the fixed field of the image of `Gal(E/F)` as a closed subgroup. This is the only
  -- place where the definition is unfolded.
  congrArg fixedField (σ.closedSubgroupOrderIso_apply_toSubgroup
    ⟨F.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed F⟩)

/-- **The image of `Gal(E/F)` is the Galois group over the corresponding field**: `σ` carries the
fixing subgroup of `F` onto that of `F^σ`. -/
theorem map_fixingSubgroup (F : IntermediateField K E) :
    F.fixingSubgroup.map σ.toMulEquiv.toMonoidHom =
      (σ.intermediateFieldOrderIso F).fixingSubgroup := by
  rw [intermediateFieldOrderIso_apply, ← σ.closedSubgroupOrderIso_apply_toSubgroup
    ⟨F.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed F⟩,
    InfiniteGalois.fixingSubgroup_fixedField]

variable {σ} in
/-- The field `F'` corresponds to `F` exactly when `σ` carries the fixing subgroup of `F` onto the
fixing subgroup of `F'`. -/
theorem intermediateFieldOrderIso_eq_iff {F : IntermediateField K E}
    {F' : IntermediateField L E'} :
    σ.intermediateFieldOrderIso F = F' ↔
      F.fixingSubgroup.map σ.toMulEquiv.toMonoidHom = F'.fixingSubgroup := by
  refine ⟨fun h ↦ h ▸ σ.map_fixingSubgroup F, fun h ↦ ?_⟩
  rw [intermediateFieldOrderIso_apply, h, InfiniteGalois.fixedField_fixingSubgroup]

/-- The elements of `F^σ` are those fixed by `σ g` for every `g` fixing `F`. -/
theorem mem_intermediateFieldOrderIso {F : IntermediateField K E} {x : E'} :
    x ∈ σ.intermediateFieldOrderIso F ↔ ∀ g ∈ F.fixingSubgroup, σ g x = x := by
  simp [intermediateFieldOrderIso_apply, mem_fixedField_iff]

/-- `σ g` fixes `F^σ` exactly when `g` fixes `F`. -/
theorem apply_mem_fixingSubgroup_intermediateFieldOrderIso {F : IntermediateField K E}
    {g : Gal(E/K)} :
    σ g ∈ (σ.intermediateFieldOrderIso F).fixingSubgroup ↔ g ∈ F.fixingSubgroup := by
  simp [← map_fixingSubgroup, -IntermediateField.mem_fixingSubgroup_iff]

/-- Under the identity of `Gal(E/K)` every field corresponds to itself. -/
@[simp]
theorem intermediateFieldOrderIso_refl :
    (ContinuousMulEquiv.refl Gal(E/K)).intermediateFieldOrderIso = OrderIso.refl _ :=
  OrderIso.ext <| funext fun _ ↦ intermediateFieldOrderIso_eq_iff.2 <| by ext; simp

/-- The inverse of the correspondence of `σ` is the correspondence of `σ⁻¹`. -/
@[simp]
theorem intermediateFieldOrderIso_symm :
    σ.intermediateFieldOrderIso.symm = σ.symm.intermediateFieldOrderIso := by
  refine OrderIso.ext <| funext fun F' ↦ ?_
  obtain ⟨F, rfl⟩ := σ.intermediateFieldOrderIso.surjective F'
  rw [OrderIso.symm_apply_apply, eq_comm, intermediateFieldOrderIso_eq_iff, ← map_fixingSubgroup]
  ext
  simp

/-- The field corresponding under `σ⁻¹` to `F^σ` is `F`. -/
@[simp]
theorem intermediateFieldOrderIso_symm_apply_apply (F : IntermediateField K E) :
    σ.symm.intermediateFieldOrderIso (σ.intermediateFieldOrderIso F) = F := by
  rw [← intermediateFieldOrderIso_symm, OrderIso.symm_apply_apply]

/-- The field corresponding under `σ` to the field that corresponds to `F'` under `σ⁻¹` is
`F'`. -/
@[simp]
theorem intermediateFieldOrderIso_apply_symm_apply (F' : IntermediateField L E') :
    σ.intermediateFieldOrderIso (σ.symm.intermediateFieldOrderIso F') = F' := by
  rw [← intermediateFieldOrderIso_symm, OrderIso.apply_symm_apply]

/-- Correspondences compose: `F^(τ ∘ σ) = (F^σ)^τ`. -/
@[simp]
theorem intermediateFieldOrderIso_trans {M E'' : Type*} [Field M] [Field E''] [Algebra M E'']
    [IsGalois M E''] (τ : Gal(E'/L) ≃ₜ* Gal(E''/M)) :
    (σ.trans τ).intermediateFieldOrderIso =
      σ.intermediateFieldOrderIso.trans τ.intermediateFieldOrderIso :=
  OrderIso.ext <| funext fun F ↦ intermediateFieldOrderIso_eq_iff.2 <| by
    rw [OrderIso.trans_apply, ← map_fixingSubgroup, ← map_fixingSubgroup]
    ext
    simp

/-- The fixed field of a subgroup `H`, closed or not, corresponds to the fixed field of `σ(H)`. -/
@[simp]
theorem intermediateFieldOrderIso_fixedField (H : Subgroup Gal(E/K)) :
    σ.intermediateFieldOrderIso (fixedField H) =
      fixedField (H.map σ.toMulEquiv.toMonoidHom) :=
  eq_of_forall_le_iff fun F' ↦ by
    rw [← OrderIso.symm_apply_le, intermediateFieldOrderIso_symm,
      le_fixedField_iff_le_fixingSubgroup, le_fixedField_iff_le_fixingSubgroup,
      ← map_fixingSubgroup, Subgroup.map_le_iff_le_comap]
    refine iff_of_eq (congrArg (H ≤ ·) ?_)
    ext
    simp [symm_apply_eq]

/-! ### Degrees and the Galois property -/

/-- **Corresponding extensions have the same relative degree**: `[F₂^σ : F₁^σ] = [F₂ : F₁]`. As
always for `IntermediateField.relfinrank`, the inclusion `F₁ ≤ F₂` is not needed, and infinite
degrees count as `0`. -/
@[simp]
theorem relfinrank_intermediateFieldOrderIso (F₁ F₂ : IntermediateField K E) :
    (σ.intermediateFieldOrderIso F₁).relfinrank (σ.intermediateFieldOrderIso F₂) =
      F₁.relfinrank F₂ := by
  rw [← inf_relfinrank_right, ← inf_relfinrank_right F₁, ← OrderIso.map_inf,
    ← relIndex_fixingSubgroup_eq_relfinrank (inf_le_right : F₁ ⊓ F₂ ≤ F₂),
    ← relIndex_fixingSubgroup_eq_relfinrank (σ.intermediateFieldOrderIso.monotone inf_le_right),
    ← map_fixingSubgroup, ← map_fixingSubgroup,
    Subgroup.relIndex_map_map_of_injective _ _ σ.injective]

/-- **Corresponding fields have the same degree**: `[F^σ : L] = [F : K]`, where infinite degrees
count as `0`. -/
@[simp]
theorem finrank_intermediateFieldOrderIso (F : IntermediateField K E) :
    Module.finrank L (σ.intermediateFieldOrderIso F) = Module.finrank K F := by
  simpa using σ.relfinrank_intermediateFieldOrderIso ⊥ F

/-- `F^σ/L` is finite exactly when `F/K` is. -/
@[simp]
theorem finiteDimensional_intermediateFieldOrderIso_iff {F : IntermediateField K E} :
    FiniteDimensional L (σ.intermediateFieldOrderIso F) ↔ FiniteDimensional K F := by
  have h := σ.finrank_intermediateFieldOrderIso F
  exact ⟨fun _ ↦ .of_finrank_pos (h ▸ Module.finrank_pos),
    fun _ ↦ .of_finrank_pos (h ▸ Module.finrank_pos)⟩

/-- `F^σ/L` is Galois exactly when `F/K` is. -/
@[simp]
theorem isGalois_intermediateFieldOrderIso_iff {F : IntermediateField K E} :
    IsGalois L (σ.intermediateFieldOrderIso F) ↔ IsGalois K F := by
  rw [← InfiniteGalois.normal_iff_isGalois, ← InfiniteGalois.normal_iff_isGalois,
    ← map_fixingSubgroup, toMulEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe, MulEquiv.normal_map_iff]

instance (F : IntermediateField K E) [FiniteDimensional K F] :
    FiniteDimensional L (σ.intermediateFieldOrderIso F) :=
  σ.finiteDimensional_intermediateFieldOrderIso_iff.2 inferInstance

instance (F : IntermediateField K E) [IsGalois K F] :
    IsGalois L (σ.intermediateFieldOrderIso F) :=
  σ.isGalois_intermediateFieldOrderIso_iff.2 inferInstance

/-! ### Isomorphisms induced by isomorphisms of fields -/

variable {σ} in
/-- **Isomorphisms induced by a map of fields**: if a field homomorphism `τ : E → E'` intertwines
each `g ∈ Gal(E/K)` with `σ g`, then `τ x` lies in `F^σ` exactly when `x` lies in `F`. -/
theorem map_mem_intermediateFieldOrderIso_iff {τ : E →+* E'}
    (hτ : ∀ g x, σ g (τ x) = τ (g x)) {F : IntermediateField K E} {x : E} :
    τ x ∈ σ.intermediateFieldOrderIso F ↔ x ∈ F := by
  simp_rw [mem_intermediateFieldOrderIso, hτ, τ.injective.eq_iff]
  rw [← mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup]

/-- For the isomorphism `g ↦ τ ∘ g ∘ τ⁻¹` induced by an isomorphism `τ : E ≃+* E'` carrying `K` onto
`L`, the field corresponding to `F` is `τ(F)`. -/
@[simp]
theorem mem_intermediateFieldOrderIso_algAutCongrContinuousMulEquiv (e : K ≃+* L) (τ : E ≃+* E')
    (hτ : ∀ c : K, τ (algebraMap K E c) = algebraMap L E' (e c)) {F : IntermediateField K E}
    {x : E'} :
    x ∈ (RingEquiv.algAutCongrContinuousMulEquiv e τ hτ).intermediateFieldOrderIso F ↔
      τ.symm x ∈ F := by
  obtain ⟨x, rfl⟩ := τ.surjective x
  rw [RingEquiv.symm_apply_apply]
  exact map_mem_intermediateFieldOrderIso_iff (τ := (τ : E →+* E')) fun g x ↦ by simp

/-- For the isomorphism `g ↦ e ∘ g ∘ e⁻¹` induced by an isomorphism `e : E ≃ₐ[K] M` over `K`, the
field corresponding to `F` is its image `e(F)`. -/
@[simp]
theorem intermediateFieldOrderIso_autCongrContinuousMulEquiv {M : Type*} [Field M] [Algebra K M]
    [IsGalois K M] (e : E ≃ₐ[K] M) (F : IntermediateField K E) :
    e.autCongrContinuousMulEquiv.intermediateFieldOrderIso F = F.map (e : E →ₐ[K] M) := by
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  refine (map_mem_intermediateFieldOrderIso_iff (τ := (e : E →+* M)) fun g x ↦ by simp).trans ?_
  simp [mem_map]

/-- Under conjugation by `g ∈ Gal(E/K)` the field `F` corresponds to its conjugate `g(F)`. -/
@[simp]
theorem intermediateFieldOrderIso_conj (g : Gal(E/K)) (F : IntermediateField K E) :
    (TauCeti.ContinuousAut.conj g).intermediateFieldOrderIso F = F.map (g : E →ₐ[K] E) := by
  rw [← intermediateFieldOrderIso_autCongrContinuousMulEquiv]
  congr 2
  ext1 τ
  rw [AlgEquiv.autCongrContinuousMulEquiv_apply, TauCeti.ContinuousAut.conj_apply]
  exact AlgEquiv.ext fun x ↦ by simp [AlgEquiv.autCongr_apply, AlgEquiv.mul_apply]

/-- **Conjugate fields correspond to conjugate fields**: `g(F)^σ = (σ g)(F^σ)`. -/
@[simp]
theorem intermediateFieldOrderIso_map (g : Gal(E/K)) (F : IntermediateField K E) :
    σ.intermediateFieldOrderIso (F.map (g : E →ₐ[K] E)) =
      (σ.intermediateFieldOrderIso F).map (σ g : E' →ₐ[L] E') := by
  rw [← intermediateFieldOrderIso_conj, ← intermediateFieldOrderIso_conj,
    ← OrderIso.trans_apply, ← OrderIso.trans_apply, ← intermediateFieldOrderIso_trans,
    ← intermediateFieldOrderIso_trans]
  congr 2
  ext1 x
  simp

end OrderIso

section Restriction

variable (F : IntermediateField K E) (F' : IntermediateField L E')
  (h : F.fixingSubgroup.map σ.toMulEquiv.toMonoidHom = F'.fixingSubgroup)

/-! ### Restriction to the Galois group over an intermediate field -/

section Base

variable [Algebra.IsAlgebraic K F] [Algebra.IsAlgebraic L F']

/-- An isomorphism `σ : Gal(E/K) ≃ₜ* Gal(E'/L)` carrying the fixing subgroup of `F` onto that of
`F'` restricts to an isomorphism `Gal(E/F) ≃ₜ* Gal(E'/F')` of topological groups. -/
def ofFixingSubgroups : Gal(E/F) ≃ₜ* Gal(E'/F') :=
  F.fixingSubgroupContinuousMulEquiv.symm.trans <|
    (σ.ofSubgroups F.fixingSubgroup F'.fixingSubgroup h).trans
      F'.fixingSubgroupContinuousMulEquiv

/-- The restriction `ofFixingSubgroups` acts as `σ` on automorphisms, viewed over the base
fields. -/
@[simp]
theorem restrictScalars_ofFixingSubgroups (g : Gal(E/F)) :
    (σ.ofFixingSubgroups F F' h g).restrictScalars L = σ (g.restrictScalars K) := by
  simp only [ofFixingSubgroups, trans_apply, coe_fixingSubgroupContinuousMulEquiv,
    coe_fixingSubgroupContinuousMulEquiv_symm, restrictScalars_fixingSubgroupEquiv,
    coe_ofSubgroups_apply, coe_fixingSubgroupEquiv_symm]

/-- The value of `σ.ofFixingSubgroups F F' h g` at a point of `E'` is that of `σ g`. -/
@[simp]
theorem ofFixingSubgroups_apply_apply (g : Gal(E/F)) (x : E') :
    σ.ofFixingSubgroups F F' h g x = σ (g.restrictScalars K) x := by
  rw [← restrictScalars_ofFixingSubgroups σ F F' h, AlgEquiv.restrictScalars_apply]

-- `by exact` makes the hypothesis for `σ⁻¹` an auxiliary lemma. A bare term there type-checks only
-- after unfolding coercions, which makes `rw` fail on terms containing the right-hand side.
/-- The inverse of the restriction of `σ` is the restriction of `σ⁻¹`. -/
@[simp]
theorem ofFixingSubgroups_symm :
    (σ.ofFixingSubgroups F F' h).symm =
      σ.symm.ofFixingSubgroups F' F (by exact (Subgroup.map_symm_eq_iff_map_eq _).2 h) := by
  refine ContinuousMulEquiv.ext fun g ↦ ?_
  rw [ContinuousMulEquiv.symm_apply_eq]
  refine AlgEquiv.restrictScalars_injective L ?_
  rw [restrictScalars_ofFixingSubgroups, restrictScalars_ofFixingSubgroups, apply_symm_apply]

/-- The identity of `Gal(E/K)` restricts to the identity of `Gal(E/F)`. -/
@[simp]
theorem ofFixingSubgroups_refl
    (h : F.fixingSubgroup.map (refl Gal(E/K)).toMulEquiv.toMonoidHom = F.fixingSubgroup) :
    (refl Gal(E/K)).ofFixingSubgroups F F h = refl Gal(E/F) := by
  ext
  simp

/-- The restriction of a composite is the composite of the restrictions. -/
@[simp]
theorem ofFixingSubgroups_trans {M E'' : Type*} [Field M] [Field E''] [Algebra M E'']
    (τ : Gal(E'/L) ≃ₜ* Gal(E''/M)) (F'' : IntermediateField M E'') [Algebra.IsAlgebraic M F'']
    (h' : F'.fixingSubgroup.map τ.toMulEquiv.toMonoidHom = F''.fixingSubgroup) :
    (σ.ofFixingSubgroups F F' h).trans (τ.ofFixingSubgroups F' F'' h') =
      (σ.trans τ).ofFixingSubgroups F F'' (by rw [← h', ← h]; ext; simp) := by
  ext
  simp

variable {F F'} in
/-- The restriction of `σ` to `Gal(E/F)` carries `Gal(E/F₁)` onto `Gal(E'/F₁')`, for `F ≤ F₁` and
`F' ≤ F₁'`, as soon as `σ` does. With `restrictNormal` this gives the isomorphism
`Gal(F₁/F) ≃ₜ* Gal(F₁'/F')` for `F₁/F` and `F₁'/F'` normal. -/
theorem map_ofFixingSubgroups_fixingSubgroup_extendScalars {F₁ : IntermediateField K E}
    {F₁' : IntermediateField L E'}
    (h₁ : F₁.fixingSubgroup.map σ.toMulEquiv.toMonoidHom = F₁'.fixingSubgroup)
    (hle : F ≤ F₁) (hle' : F' ≤ F₁') :
    (extendScalars hle).fixingSubgroup.map
        (σ.ofFixingSubgroups F F' h).toMulEquiv.toMonoidHom =
      (extendScalars hle').fixingSubgroup := by
  ext g
  obtain ⟨g, rfl⟩ := (σ.ofFixingSubgroups F F' h).surjective g
  have key : g.restrictScalars K ∈ F₁.fixingSubgroup ↔
      σ (g.restrictScalars K) ∈ F₁'.fixingSubgroup := by
    simp [← h₁, -IntermediateField.mem_fixingSubgroup_iff]
  simpa using key

/-- An intermediate field of `E/F` has the same corresponding field under the restriction of `σ` to
`Gal(E/F)` as under `σ`. -/
@[simp]
theorem restrictScalars_intermediateFieldOrderIso_ofFixingSubgroups [IsGalois K E] [IsGalois L E']
    (M : IntermediateField F E) :
    ((σ.ofFixingSubgroups F F' h).intermediateFieldOrderIso M).restrictScalars L =
      σ.intermediateFieldOrderIso (M.restrictScalars K) := by
  have hle : F ≤ M.restrictScalars K := fun x hx ↦ M.algebraMap_mem ⟨x, hx⟩
  have hle' : F' ≤ σ.intermediateFieldOrderIso (M.restrictScalars K) :=
    intermediateFieldOrderIso_eq_iff.2 h ▸ σ.intermediateFieldOrderIso.monotone hle
  have hM : extendScalars hle = M :=
    restrictScalars_injective K (extendScalars_restrictScalars hle)
  rw [← hM, intermediateFieldOrderIso_eq_iff.2
    (σ.map_ofFixingSubgroups_fixingSubgroup_extendScalars h (σ.map_fixingSubgroup _) hle hle'),
    extendScalars_restrictScalars, hM]

/-- For `F₁ ≤ F₂`, the extension `F₂^σ/F₁^σ` is Galois exactly when `F₂/F₁` is. -/
@[simp]
theorem isGalois_extendScalars_intermediateFieldOrderIso_iff [IsGalois K E] [IsGalois L E']
    {F₁ F₂ : IntermediateField K E} (hle : F₁ ≤ F₂) :
    IsGalois (σ.intermediateFieldOrderIso F₁)
        (extendScalars (σ.intermediateFieldOrderIso.monotone hle)) ↔
      IsGalois F₁ (extendScalars hle) := by
  rw [← isGalois_intermediateFieldOrderIso_iff
      (σ.ofFixingSubgroups F₁ (σ.intermediateFieldOrderIso F₁) (σ.map_fixingSubgroup F₁)),
    intermediateFieldOrderIso_eq_iff.2 (σ.map_ofFixingSubgroups_fixingSubgroup_extendScalars
      (σ.map_fixingSubgroup F₁) (σ.map_fixingSubgroup F₂) hle
      (σ.intermediateFieldOrderIso.monotone hle))]

end Base

/-! ### The induced isomorphism on a normal level -/

section Normal

variable [Normal K E] [Normal L E'] [Normal K F] [Normal L F']

/-- An isomorphism `σ : Gal(E/K) ≃ₜ* Gal(E'/L)` carrying the fixing subgroup of `F` onto that of
`F'`, where `F/K` and `F'/L` are normal, induces an isomorphism `Gal(F/K) ≃ₜ* Gal(F'/L)` of
topological groups. It is characterised by `restrictNormal_restrictNormalHom`. -/
noncomputable def restrictNormal : Gal(F/K) ≃ₜ* Gal(F'/L) :=
  (TauCeti.quotientFixingSubgroupEquiv K E F).symm.trans <|
    (σ.quotientCongr F.fixingSubgroup F'.fixingSubgroup h).trans
      (TauCeti.quotientFixingSubgroupEquiv L E' F')

/-- **Compatibility with restriction**: the induced isomorphism sends `g|F` to `(σ g)|F'`. -/
@[simp]
theorem restrictNormal_restrictNormalHom (g : Gal(E/K)) :
    σ.restrictNormal F F' h (AlgEquiv.restrictNormalHom F g) =
      AlgEquiv.restrictNormalHom F' (σ g) := by
  simp [restrictNormal]

variable {σ F F'} in
/-- The isomorphism induced by `σ` is the only one compatible with restriction. -/
theorem eq_restrictNormal {τ : Gal(F/K) ≃ₜ* Gal(F'/L)}
    (hτ : ∀ g, τ (AlgEquiv.restrictNormalHom F g) = AlgEquiv.restrictNormalHom F' (σ g)) :
    τ = σ.restrictNormal F F' h := by
  refine ContinuousMulEquiv.ext fun g ↦ ?_
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective E g
  rw [hτ, restrictNormal_restrictNormalHom]

-- `by exact` has the same purpose here as in `ofFixingSubgroups_symm`.
/-- The inverse of the isomorphism induced by `σ` is the one induced by `σ⁻¹`. -/
@[simp]
theorem restrictNormal_symm :
    (σ.restrictNormal F F' h).symm =
      σ.symm.restrictNormal F' F (by exact (Subgroup.map_symm_eq_iff_map_eq _).2 h) :=
  eq_restrictNormal _ fun g ↦ by
    rw [ContinuousMulEquiv.symm_apply_eq, restrictNormal_restrictNormalHom, apply_symm_apply]

/-- The identity of `Gal(E/K)` induces the identity of `Gal(F/K)`. -/
@[simp]
theorem restrictNormal_refl
    (h : F.fixingSubgroup.map (refl Gal(E/K)).toMulEquiv.toMonoidHom = F.fixingSubgroup) :
    (refl Gal(E/K)).restrictNormal F F h = refl Gal(F/K) :=
  (eq_restrictNormal h fun _ ↦ by simp only [refl_apply]).symm

/-- The isomorphism induced by a composite is the composite of the induced isomorphisms. -/
@[simp]
theorem restrictNormal_trans {M E'' : Type*} [Field M] [Field E''] [Algebra M E''] [Normal M E'']
    (τ : Gal(E'/L) ≃ₜ* Gal(E''/M)) (F'' : IntermediateField M E'') [Normal M F'']
    (h' : F'.fixingSubgroup.map τ.toMulEquiv.toMonoidHom = F''.fixingSubgroup) :
    (σ.restrictNormal F F' h).trans (τ.restrictNormal F' F'' h') =
      (σ.trans τ).restrictNormal F F'' (by rw [← h', ← h]; ext; simp) :=
  eq_restrictNormal _ fun g ↦ by simp

/-- The isomorphisms induced on two levels `F₁ ≤ F` are compatible with restriction from `F` to
`F₁`. -/
theorem restrictNormalHom_inclusion_restrictNormal {F₁ : IntermediateField K E}
    {F₁' : IntermediateField L E'} [Normal K F₁] [Normal L F₁']
    (h₁ : F₁.fixingSubgroup.map σ.toMulEquiv.toMonoidHom = F₁'.fixingSubgroup)
    (hle : F₁ ≤ F) (hle' : F₁' ≤ F') (g : Gal(F/K)) :
    (inclusion hle').restrictNormalHom (σ.restrictNormal F F' h g) =
      σ.restrictNormal F₁ F₁' h₁ ((inclusion hle).restrictNormalHom g) := by
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective E g
  simp

end Normal

/-- **The correspondence can be read off at a normal level**: for `K ≤ M ≤ F`, the field
corresponding to `M` under the isomorphism `Gal(F/K) ≃ₜ* Gal(F'/L)` induced by `σ` is the field
corresponding to `M` under `σ`. -/
@[simp]
theorem lift_intermediateFieldOrderIso_restrictNormal [IsGalois K E] [IsGalois L E']
    [IsGalois K F] [IsGalois L F'] (M : IntermediateField K F) :
    lift ((σ.restrictNormal F F' h).intermediateFieldOrderIso M) =
      σ.intermediateFieldOrderIso (lift M) := by
  refine (intermediateFieldOrderIso_eq_iff.2 ?_).symm
  ext g
  obtain ⟨g, rfl⟩ := σ.surjective g
  rw [map_fixingSubgroup, apply_mem_fixingSubgroup_intermediateFieldOrderIso,
    fixingSubgroup_lift, fixingSubgroup_lift, Subgroup.mem_comap, Subgroup.mem_comap,
    ← restrictNormal_restrictNormalHom σ F F' h,
    apply_mem_fixingSubgroup_intermediateFieldOrderIso]

end Restriction

end ContinuousMulEquiv
