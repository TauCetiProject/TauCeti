/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.Algebra.GroupAction.AlgHom
import TauCeti.Algebra.Group.Subgroup.Ker
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.IntermediateField.Inclusion
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.GroupTheory.Coset.Transport
import TauCeti.GroupTheory.IsPerfect
import TauCeti.RingTheory.Norm.Embeddings

/-!
# Restricting automorphisms along an embedding of a normal extension

Mathlib's `AlgEquiv.restrictNormalHom` restricts automorphisms of `K/F` to a normal subextension
`M/F` given by a scalar tower `F → M → K`. This file restricts along an arbitrary embedding
`f : M →ₐ[F] K` instead, which is convenient when `M` is an intermediate field sitting inside `K`
through a map other than the algebra map (for example an `IntermediateField.inclusion`).

In an abstract scalar tower with a normal intermediate field, restriction to the intermediate
field is the identity precisely when the automorphism fixes it pointwise; its kernel is the image
of restriction of scalars. For any scalar tower `M/L/K`, `TauCeti.embeddingSubgroup K L M` packages
the subgroup of `Gal(M/K)` fixing the image of `L`, together with its Galois-correspondence,
restriction, and conjugation transport properties.

## Main definitions and results

* `AlgHom.restrictNormalHom`: restriction `Gal(K/F) →* Gal(M/F)` along `f : M →ₐ[F] K`.
* `AlgHom.restrictNormalHom_eq_iff`: `f.restrictNormalHom σ` is the unique automorphism of `M`
  intertwined with `σ` by `f`.
* `AlgHom.restrictNormalHom_toAlgHom`: for the algebra map of a scalar tower this is
  `AlgEquiv.restrictNormalHom`.
* `AlgHom.restrictNormalHom_id`: restriction along the identity is the identity.
* `IntermediateField.restrictNormalHom_val`: for the inclusion of an intermediate field this is
  `AlgEquiv.restrictNormalHom`.
* `AlgHom.restrictNormalHom_eq_autCongr_comp`: restriction along `f` is restriction to the
  intermediate field `f.fieldRange`, transported along the isomorphism `M ≃ f.fieldRange`.
* `IntermediateField.fixingSubgroup_lift`: an automorphism fixes an intermediate field of a normal
  intermediate field exactly when its restriction does.
* `IntermediateField.restrictNormalHom_mem_fixingSubgroup_restrict_iff`: its membership form, for
  an intermediate field `E` of `K/F` inside a normal intermediate field `M`.
* `IntermediateField.restrictRestrictAlgEquivMapHom_eq_restrictNormal`: Mathlib's restriction
  `Gal(L/K) →* Gal(H/F)` is `AlgEquiv.restrictNormal` applied after restricting scalars to `F`.
* `IntermediateField.algebraMap_restrictRestrictAlgEquivMapHom_apply`: the restriction `σ|_H` is
  intertwined with `σ` by the algebra map `H → L`. For `H = L` it is `σ` itself
  (`IntermediateField.restrictRestrictAlgEquivMapHom_self_apply`), so restriction is injective
  (`IntermediateField.restrictRestrictAlgEquivMapHom_self_injective`).
* `IntermediateField.continuous_restrictRestrictAlgEquivMapHom`: this restriction is continuous for
  the Krull topologies.
* `IntermediateField.restrictRestrictAlgEquivMapHom_comp_restrictNormalHom`: restricting through a
  normal intermediate extension does not change the restriction.
* `IntermediateField.restrictNormalHom_mul_restrictRestrictAlgEquivMapHom`: an automorphism `φ` of
  `L` that extends an automorphism of `K` conjugates the restriction of `γ ∈ Gal(L/K)` to the
  restriction of the conjugate of `γ` by `φ`.
* `IntermediateField.units_map_val_restrictNormalHom`: the inclusion of units of a normal
  intermediate field intertwines restriction with the action on units.
* `AlgHom.restrictNormalHom_comp`: precomposing the embedding with an automorphism conjugates
  restriction.
* `AlgHom.restrictNormalHom_restrictNormalHom`: restriction along a composite of embeddings is
  the composite of the restrictions.
* `AlgHom.restrictNormalHom_restrictScalars`: restriction along an embedding commutes with
  restriction of scalars to a smaller base field.
* `IntermediateField.restrictNormalHom_inclusion`: restricting through a larger normal
  intermediate field agrees with direct restriction.
* `IntermediateField.restrictNormalHom_inclusion_restrictNormalHom_inclusion`: restriction along
  inclusions of intermediate fields is transitive.
* `IntermediateField.normalClosure_eq_fieldRange`, `AlgHom.exists_comp_eq_of_normal` and
  `AlgHom.existsUnique_comp_eq_of_normal` show that embeddings of a normal extension
  have the same image and differ by a unique automorphism.
* `AlgHom.restrictNormalHom_surjective` and `AlgHom.ker_restrictNormalHom`: for a normal `K/F`
  restriction is surjective, and its kernel is the subgroup fixing the image of `f`.
* `IntermediateField.fixingSubgroup_normal`: the fixing subgroup of a normal intermediate field is
  a normal subgroup.
* `IntermediateField.exists_restrictScalars_eq_conj`: hence for a normal intermediate field `L`,
  conjugation by `Gal(K/F)` preserves `Gal(K/L)`.
* `AlgHom.normal_fieldRange`: the image of a normal extension is normal.
* `AlgHom.continuous_restrictNormalHom` and `AlgHom.restrictNormalContinuousMonoidHom`: restriction
  along an embedding of a normal extension into any extension of `F` is continuous for the Krull
  topologies, and the resulting continuous homomorphism, which is surjective if the larger extension
  is normal (`AlgHom.restrictNormalContinuousMonoidHom_surjective`).
* `AlgHom.isOpen_ker_restrictNormalHom_comp_restrictScalarsHom`: restriction of `Gal(Ω/F)` to
  `Gal(L/K)` along an embedding of a normal extension `L/K` into an extension `Ω` of `F` has open
  kernel if `Gal(L/K)` is discrete, for instance if `L/K` is finite.
* `AlgHom.restrictNormalHomOfLE`: in the other direction, restriction `Gal(M/F) →* Gal(N/F)` to a
  normal intermediate field `N` of `K` lying in the image of `f`, with
  `AlgHom.coe_restrictNormalHomOfLE_apply` and `AlgHom.restrictNormalHomOfLE_surjective`.
* `TauCeti.embeddingSubgroup`: the subgroup `Gal(M/L) ≤ Gal(M/K)` fixing the image of `L` in `M`,
  with `TauCeti.stabilizer_toAlgHom_eq_embeddingSubgroup`,
  `TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup`,
  `TauCeti.embeddingSubgroup_normal`, `TauCeti.isClosed_embeddingSubgroup`,
  `TauCeti.algEquivEquivEmbeddingSubgroup`,
  `TauCeti.equivFixedFieldEmbeddingSubgroup`, `TauCeti.coe_equivFixedFieldEmbeddingSubgroup_apply`,
  `TauCeti.autCongr_equivFixedFieldEmbeddingSubgroup_comp_restrictNormalHom`,
  `TauCeti.embeddingSubgroup_intermediateField`, `TauCeti.fixedField_embeddingSubgroup`,
  `TauCeti.natCard_embeddingSubgroup`, `TauCeti.index_embeddingSubgroup`,
  `TauCeti.index_embeddingSubgroup_eq_finSepDegree`, `TauCeti.finiteIndex_embeddingSubgroup`,
  `TauCeti.comap_restrictNormalHom_embeddingSubgroup`, and
  `TauCeti.map_autCongr_embeddingSubgroup`.
* `TauCeti.fixingSubgroup_restrict_eq_embeddingSubgroup`: for intermediate fields `E ≤ M`, the
  subgroup of `Gal(M/K)` fixing `E` is `TauCeti.embeddingSubgroup K E M`.
* `InfiniteGalois.normalAutEquivQuotient_eq_isGalois`: for any closed normal subgroup of a finite
  Galois group, the infinite Galois quotient equivalence agrees with
  `IsGalois.normalAutEquivQuotient`.
* `AlgEquiv.restrictNormal_eq_one_iff_algebraMap`: restriction is trivial precisely when the
  automorphism fixes the intermediate field pointwise.
* `AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one` and
  `AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom`: the restriction kernel is
  the image of restriction of scalars.
* `TauCeti.normal_iff_restrictNormalHom_surjective` and
  `TauCeti.isGalois_iff_restrictNormalHom_surjective`: a tower of normal (Galois) extensions is
  normal (Galois) exactly when the automorphisms of the lower extension extend to the top field.
* `AlgEquiv.restrictScalarsHom_algAutCongr`: for a normal intermediate field, conjugation by an
  automorphism `c` of the top field restricts to conjugation by `c`.
* `AlgEquiv.isOpen_range_restrictScalarsHom`, `AlgEquiv.isOpenEmbedding_restrictScalarsHom`: in a
  tower `K ⊆ L ⊆ M` with `L/K` finite, the image of `Gal(M/L)` in `Gal(M/K)` is open and
  restriction of scalars is an open embedding.
* `AlgEquiv.isOpenEmbedding_of_apply_apply_eq`: for an isomorphism `c : Ω' ≃ₐ[F] Ω`, `E' / F` finite
  and `E / F` algebraic, a homomorphism `φ : Gal(Ω'/E') →* Gal(Ω/E)` with `φ g (c x) = c (g x)` is
  an open embedding.
* `AlgEquiv.range_restrictScalarsHom_mem_nhds_one`: in such a tower, the image of `Gal(M/L)` is a
  neighbourhood of `1` in `Gal(M/K)`.
* `AlgEquiv.index_range_restrictScalarsHom`: in a tower `K ⊆ L ⊆ M` with `M/K` normal and `L/K`
  separable, `Subgroup.index` of the image of `Gal(M/L)` in `Gal(M/K)` equals `Module.finrank K L`
  (both return `0` when `L/K` is infinite).
* `MonoidHom.map_eq_map_of_restrictScalarsHom_eq_one`: a homomorphism on `Gal(M/K)` which is
  trivial on `Gal(M/L)` depends only on the action on the image of `L`.
* `AlgEquiv.algebraMap_norm_eq_prod_of_bijective`: in a tower `K ⊆ L ⊆ M` with `M/K` normal and
  `L/K` separable, the norm of `L/K` is the product over representatives of the cosets of
  `Gal(M/L)` in `Gal(M/K)`.
* `AlgEquiv.restrictNormalHom_comp_restrictScalarsHom`: in a tower `K ⊆ E ⊆ L ⊆ M`, restriction
  from `M` to `L` commutes with the inclusions of the automorphisms over `E` in those over `K`.
* `MonoidHom.kerEquivOfRestrictNormalHom`: if `f : G →* G'` corresponds to restriction
  `Gal(M/K) →* Gal(L/K)` under `e : G ≃* Gal(M/K)` and an injective `e' : G' →* Gal(L/K)`, then
  `e` identifies `f.ker` with `Gal(M/L)`. When `M / L` is Galois, `Module.finrank L M` equals
  `Nat.card f.ker` (both zero for infinite extensions) by
  `MonoidHom.finrank_eq_natCard_ker_of_restrictNormalHom`.
* `AlgEquiv.restrictNormal_mul_restrictScalars`: multiplying by an automorphism of the top field
  over the intermediate one does not change the restriction.
* `AlgEquiv.mem_range_restrictScalarsHom_iff_of_algHom`: for a normal intermediate extension, an
  automorphism comes from the relative Galois group exactly when it fixes the image of any
  embedding of the intermediate field, whatever the scalar tower.
* `AlgHom.restrictNormalHomOfNormal`: restriction `Gal(F/Q) →* Gal(M/Q)` along a `K`-embedding
  `M →ₐ[K] F`, for normal `Q/K` and `M/K` and arbitrary `Q`-algebra structures on `M` and `F`.
* `AlgEquiv.restrictNormalHom_of_compatible`: a compatible pair of maps between normal
  subextensions of `Ω/K` carries restriction to the larger field to restriction to the smaller
  field.
* `AlgEquiv.restrictNormalHom_adjoin_eq_one_iff`: restriction to a normal subextension generated by
  `S` is trivial precisely when the automorphism fixes `S` pointwise.
* `MonoidHom.le_range_comp_restrictScalarsHom`: a perfect subgroup of the image of a homomorphism
  on `Gal(L/K)` lies in the image of its restriction to an abelian extension of `K` contained in
  `L`. `MonoidHom.le_range_comp_restrictNormalHom_comp_restrictScalarsHom` is the version for an
  abelian extension not contained in `L`, read on a larger field.
* `IntermediateField.subsingleton_algEquiv_of_eq_bot`: an intermediate field equal to the base
  field has only the trivial automorphism.

`AlgEquiv.isOpenEmbedding_restrictScalarsHom` is adapted from `New.Selmer.isOpenEmbedding_toGalPlus`
in `src/New/Congruences/FirstOrder/KummerMaps.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the tower is that of a CM field over its
maximal real subfield inside the algebraic closure of `ℚ`.
-/

public section

section RestrictAlong

variable {F K M : Type*} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M]

/-- The image of a normal extension `M/F` under an `F`-embedding is normal over `F`. -/
instance AlgHom.normal_fieldRange (f : M →ₐ[F] K) [Normal F M] : Normal F f.fieldRange :=
  Normal.of_algEquiv f.equivFieldRange

/-- Restriction of automorphisms along an embedding `f : M →ₐ[F] K` of a normal extension `M/F`.
Every `σ : Gal(K/F)` maps the image of `f` to itself, and `f.restrictNormalHom σ` is the
automorphism of `M` it induces, so that `f (f.restrictNormalHom σ x) = σ (f x)`
(`AlgHom.restrictNormalHom_commutes`). For the algebra map of a scalar tower this is
`AlgEquiv.restrictNormalHom` (`AlgHom.restrictNormalHom_toAlgHom`). -/
noncomputable def AlgHom.restrictNormalHom (f : M →ₐ[F] K) [Normal F M] :
    Gal(K/F) →* Gal(M/F) :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  AlgEquiv.restrictNormalHom M

@[simp]
theorem AlgHom.restrictNormalHom_commutes (f : M →ₐ[F] K) [Normal F M] (σ : Gal(K/F))
    (x : M) : f (f.restrictNormalHom σ x) = σ (f x) :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  AlgEquiv.restrictNormal_commutes σ M x

/-- `f.restrictNormalHom σ` is the unique automorphism of `M` intertwined with `σ` by `f`. -/
theorem AlgHom.restrictNormalHom_eq_iff (f : M →ₐ[F] K) [Normal F M] {σ : Gal(K/F)}
    {τ : Gal(M/F)} : f.restrictNormalHom σ = τ ↔ ∀ x, σ (f x) = f (τ x) := by
  refine ⟨fun h x ↦ by rw [← h, AlgHom.restrictNormalHom_commutes], fun h ↦ ?_⟩
  ext x
  exact f.injective ((f.restrictNormalHom_commutes σ x).trans (h x))

/-- For the algebra map of a scalar tower, restriction along it is Mathlib's
`AlgEquiv.restrictNormalHom`. -/
@[simp]
theorem AlgHom.restrictNormalHom_toAlgHom [Algebra M K] [IsScalarTower F M K]
    [Normal F M] :
    (IsScalarTower.toAlgHom F M K).restrictNormalHom = AlgEquiv.restrictNormalHom M :=
  MonoidHom.ext fun σ ↦ (IsScalarTower.toAlgHom F M K).restrictNormalHom_eq_iff.2
    fun y ↦ (AlgEquiv.restrictNormal_commutes σ M y).symm

/-- Restriction along the identity is the identity. -/
@[simp]
theorem AlgHom.restrictNormalHom_id [Normal F M] :
    (AlgHom.id F M).restrictNormalHom = MonoidHom.id Gal(M/F) :=
  MonoidHom.ext fun _ ↦ (AlgHom.id F M).restrictNormalHom_eq_iff.2 fun _ ↦ by simp

/-- For a normal `K/F`, every automorphism of `M/F` is the restriction of one of `K/F`. -/
theorem AlgHom.restrictNormalHom_surjective (f : M →ₐ[F] K) [Normal F M] [Normal F K] :
    Function.Surjective f.restrictNormalHom :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  AlgEquiv.restrictNormalHom_surjective K

/-- The kernel of restriction along `f` is the subgroup fixing the image of `f` pointwise. -/
theorem AlgHom.ker_restrictNormalHom (f : M →ₐ[F] K) [Normal F M] :
    f.restrictNormalHom.ker = f.fieldRange.fixingSubgroup := by
  ext σ
  simp [f.restrictNormalHom_eq_iff]

/-- **The fixing subgroup of a normal intermediate field is normal**, being the kernel of
restriction. Neither separability nor normality of the ambient extension `K/F` is used. -/
instance IntermediateField.fixingSubgroup_normal (L : IntermediateField F K) [Normal F L] :
    L.fixingSubgroup.Normal :=
  L.restrictNormalHom_ker (K := F) (L := K) ▸ (AlgEquiv.restrictNormalHom L).normal_ker

/-- For a normal intermediate field `L` of `K / F`, the conjugate `σ τ σ⁻¹` of an automorphism `τ`
of `K / L` by `σ ∈ Gal(K/F)` is again an automorphism of `K / L`. -/
theorem IntermediateField.exists_restrictScalars_eq_conj (L : IntermediateField F K)
    [Normal F L] (σ : Gal(K/F)) (τ : Gal(K/L)) :
    ∃ τ' : Gal(K/L), τ'.restrictScalars F = σ * τ.restrictScalars F * σ⁻¹ :=
  have hn := L.fixingSubgroup_normal.conj_mem _ (L.restrictScalars_mem_fixingSubgroup τ) σ
  ⟨L.fixingSubgroupEquiv ⟨_, hn⟩, L.restrictScalars_fixingSubgroupEquiv ⟨_, hn⟩⟩

/-- Restriction along the inclusion of an intermediate field is Mathlib's
`AlgEquiv.restrictNormalHom`. -/
@[simp]
theorem IntermediateField.restrictNormalHom_val (L : IntermediateField F K) [Normal F L] :
    L.val.restrictNormalHom = AlgEquiv.restrictNormalHom L :=
  MonoidHom.ext fun σ ↦ L.val.restrictNormalHom_eq_iff.2 fun x ↦
    (AlgEquiv.restrictNormal_commutes σ L x).symm

/-- **Restriction factors through the image.** Restriction along an embedding `f` of a normal
extension is restriction to the intermediate field `f.fieldRange`, transported along the isomorphism
of `M` with it. The ambient extension `K/F` need not be normal. -/
theorem AlgHom.restrictNormalHom_eq_autCongr_comp (f : M →ₐ[F] K) [Normal F M] :
    f.restrictNormalHom = (f.equivFieldRange.symm.autCongr : Gal(f.fieldRange/F) →* Gal(M/F)).comp
      (AlgEquiv.restrictNormalHom f.fieldRange) :=
  MonoidHom.ext fun σ ↦ f.restrictNormalHom_eq_iff.2 fun x ↦ by
    simpa [← AlgHom.equivFieldRange_apply_coe] using
      (AlgEquiv.restrictNormalHom_apply f.fieldRange σ (f.equivFieldRange x)).symm

/-- An automorphism of `K` fixes an intermediate field `L'` of a normal intermediate field `L`
exactly when its restriction to `L` does. -/
theorem IntermediateField.fixingSubgroup_lift {L : IntermediateField F K} [Normal F L]
    (L' : IntermediateField F L) :
    (IntermediateField.lift L').fixingSubgroup =
      L'.fixingSubgroup.comap (AlgEquiv.restrictNormalHom (K₁ := K) L) := by
  -- `lift` maps along the inclusion; `map_fixingSubgroup` names it via the scalar tower.
  have hval : L.val = IsScalarTower.toAlgHom F L K := (rfl)
  rw [IntermediateField.lift, hval, IntermediateField.map_fixingSubgroup]

/-- The restriction of `σ ∈ Gal(K/F)` to a normal intermediate field `M ⊇ E` fixes `E`, viewed
inside `M`, exactly when `σ` fixes `E`. This is the membership form of
`IntermediateField.fixingSubgroup_lift`. -/
theorem IntermediateField.restrictNormalHom_mem_fixingSubgroup_restrict_iff
    {E M : IntermediateField F K} [Normal F M] (hEM : E ≤ M) (σ : Gal(K/F)) :
    AlgEquiv.restrictNormalHom M σ ∈ (IntermediateField.restrict hEM).fixingSubgroup ↔
      σ ∈ E.fixingSubgroup := by
  have h := IntermediateField.fixingSubgroup_lift (IntermediateField.restrict hEM)
  rw [IntermediateField.lift_restrict] at h
  rw [h, Subgroup.mem_comap]

/-- Including the units of a normal intermediate field `L` into `Kˣ` intertwines the action of
`Gal(L/F)` on `Lˣ`, through restriction, with the action of `Gal(K/F)` on `Kˣ`. -/
theorem IntermediateField.units_map_val_restrictNormalHom (L : IntermediateField F K)
    [Normal F L] (σ : Gal(K/F)) (u : Lˣ) :
    Units.map L.val.toRingHom.toMonoidHom (Units.map (AlgEquiv.restrictNormalHom L σ) u) =
      σ • Units.map L.val.toRingHom.toMonoidHom u := by
  rw [AlgEquiv.smul_units_def]
  exact Units.ext (AlgEquiv.restrictNormal_commutes σ L u)

/-- **Restriction along a twisted embedding is conjugate**: precomposing `f` with an automorphism
`τ` of `M/F` conjugates restriction along `f` by `τ`. -/
theorem AlgHom.restrictNormalHom_comp (f : M →ₐ[F] K) [Normal F M] (τ : Gal(M/F))
    (σ : Gal(K/F)) :
    (f.comp (τ : M →ₐ[F] M)).restrictNormalHom σ = τ⁻¹ * f.restrictNormalHom σ * τ := by
  rw [AlgHom.restrictNormalHom_eq_iff]
  intro x
  simp [AlgEquiv.aut_inv]

/-- **Restriction is transitive along composed embeddings**: restricting `σ` along `f : M → K`
and then along `h : N → M` is restricting `σ` along `f ∘ h`. -/
@[simp]
theorem AlgHom.restrictNormalHom_restrictNormalHom {N : Type*} [Field N] [Algebra F N]
    (f : M →ₐ[F] K) (h : N →ₐ[F] M) [Normal F M] [Normal F N] (σ : Gal(K/F)) :
    h.restrictNormalHom (f.restrictNormalHom σ) = (f.comp h).restrictNormalHom σ :=
  ((f.comp h).restrictNormalHom_eq_iff.2 fun x ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h.restrictNormalHom_commutes,
      f.restrictNormalHom_commutes]).symm

/-- **Restriction commutes with restriction of scalars**: for a tower `k ⊆ F`, restricting
`σ ∈ Gal(K/F)` along `f : M →ₐ[F] K` and then restricting scalars to `k` is restricting
`σ.restrictScalars k` along `f.restrictScalars k`. -/
@[simp]
theorem AlgHom.restrictNormalHom_restrictScalars {k : Type*} [Field k] [Algebra k F]
    [Algebra k K] [Algebra k M] [IsScalarTower k F K] [IsScalarTower k F M] [Normal F M]
    [Normal k M] (f : M →ₐ[F] K) (σ : Gal(K/F)) :
    (f.restrictScalars k).restrictNormalHom (σ.restrictScalars k) =
      (f.restrictNormalHom σ).restrictScalars k := by
  rw [AlgHom.restrictNormalHom_eq_iff]
  intro x
  rw [AlgHom.restrictScalars_apply, AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply,
    AlgHom.restrictScalars_apply, AlgHom.restrictNormalHom_commutes]

/-- Restricting first to a normal intermediate field and then along an inclusion is the same
as restricting directly to the smaller field. -/
@[simp]
theorem IntermediateField.restrictNormalHom_inclusion
    {M N : IntermediateField F K} [Normal F M] [Normal F N] (h : M ≤ N) (σ : Gal(K/F)) :
    (IntermediateField.inclusion h).restrictNormalHom (AlgEquiv.restrictNormalHom N σ) =
      AlgEquiv.restrictNormalHom M σ := by
  rw [← IntermediateField.restrictNormalHom_val N,
    AlgHom.restrictNormalHom_restrictNormalHom, IntermediateField.val_comp_inclusion,
    IntermediateField.restrictNormalHom_val]

/-- **Restriction along inclusions is transitive**: for normal intermediate fields `E₁ ≤ E₂ ≤ E₃`
of `K / F`, restricting from `E₃` to `E₂` and then to `E₁` is restricting from `E₃` to `E₁`. -/
theorem IntermediateField.restrictNormalHom_inclusion_restrictNormalHom_inclusion
    {E₁ E₂ E₃ : IntermediateField F K} [Normal F E₁] [Normal F E₂] (h₁₂ : E₁ ≤ E₂) (h₂₃ : E₂ ≤ E₃)
    (σ : Gal(E₃/F)) :
    (IntermediateField.inclusion h₁₂).restrictNormalHom
        ((IntermediateField.inclusion h₂₃).restrictNormalHom σ) =
      (IntermediateField.inclusion (h₁₂.trans h₂₃)).restrictNormalHom σ := by
  rw [AlgHom.restrictNormalHom_restrictNormalHom, IntermediateField.inclusion_comp_inclusion]

/-- **The normal closure of a normal extension is its image**: every `F`-embedding of a normal
extension `M/F` into `K` has image the normal closure of `M` in `K`, so all of them have the
same image. -/
theorem IntermediateField.normalClosure_eq_fieldRange (f : M →ₐ[F] K)
    [Normal F M] : IntermediateField.normalClosure F M K = f.fieldRange := by
  refine le_antisymm (iSup_le fun g y hy ↦ ?_) f.fieldRange_le_normalClosure
  -- `g` factors through the image of `f`, whose `F`-embeddings into `K` all have that image.
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  rw [← (g.comp f.equivFieldRange.symm.toAlgHom).fieldRange_of_normal]
  exact ⟨f.equivFieldRange x, by simp⟩

/-- **Two embeddings of a normal extension differ by an automorphism**: for `F`-embeddings
`f g : M →ₐ[F] K` of a normal extension `M/F`, there is `τ ∈ Gal(M/F)` with `g = f ∘ τ`. -/
theorem AlgHom.exists_comp_eq_of_normal (f g : M →ₐ[F] K) [Normal F M] :
    ∃ τ : Gal(M/F), f.comp (τ : M →ₐ[F] M) = g := by
  have h : g.fieldRange = f.fieldRange :=
    (IntermediateField.normalClosure_eq_fieldRange g).symm.trans
      (IntermediateField.normalClosure_eq_fieldRange f)
  refine ⟨g.equivFieldRange.trans
    ((IntermediateField.equivOfEq h).trans f.equivFieldRange.symm), ?_⟩
  ext x
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    ← AlgHom.equivFieldRange_apply_coe, AlgEquiv.apply_symm_apply,
    IntermediateField.equivOfEq_apply, AlgHom.equivFieldRange_apply_coe]

/-- For a normal extension `M/F`, any two embeddings into the same field differ by a unique
automorphism of `M` over `F`. -/
theorem AlgHom.existsUnique_comp_eq_of_normal (f g : M →ₐ[F] K) [Normal F M] :
    ∃! τ : Gal(M/F), f.comp (τ : M →ₐ[F] M) = g := by
  obtain ⟨τ, rfl⟩ := f.exists_comp_eq_of_normal g
  refine ⟨τ, rfl, fun σ hσ ↦ ?_⟩
  exact AlgEquiv.ext fun x ↦ f.injective (DFunLike.congr_fun hσ x)

/-- Restriction of automorphisms of `M/F` to a normal intermediate field `N` of `K` lying in the
image of an embedding `f : M →ₐ[F] K`. Through `f`, the field `N` is a
subextension of `M`, and `f.restrictNormalHomOfLE h σ` is the automorphism of `N` induced by `σ`:
it sends `f x` to `f (σ x)` (`AlgHom.coe_restrictNormalHomOfLE_apply`). -/
noncomputable def AlgHom.restrictNormalHomOfLE (f : M →ₐ[F] K)
    {N : IntermediateField F K} [Normal F N] (h : N ≤ f.fieldRange) : Gal(M/F) →* Gal(N/F) :=
  ((f.equivFieldRange.symm : f.fieldRange →ₐ[F] M).comp
    (IntermediateField.inclusion h)).restrictNormalHom

/-- `f.restrictNormalHomOfLE h σ` sends `f x` to `f (σ x)`. -/
theorem AlgHom.coe_restrictNormalHomOfLE_apply (f : M →ₐ[F] K)
    {N : IntermediateField F K} [Normal F N] (h : N ≤ f.fieldRange) (σ : Gal(M/F)) {x : M}
    {y : N} (hxy : f x = y) : (f.restrictNormalHomOfLE h σ y : K) = f (σ x) := by
  set g := (f.equivFieldRange.symm : f.fieldRange →ₐ[F] M).comp (IntermediateField.inclusion h)
  -- `g` is the inverse of `f` on `N`.
  have hg (z : N) : f (g z) = z := by
    simpa [g] using (AlgHom.equivFieldRange_apply_coe f
      (f.equivFieldRange.symm (IntermediateField.inclusion h z))).symm
  have hgy : g y = x := f.injective ((hg y).trans hxy.symm)
  rw [← hg, AlgHom.restrictNormalHomOfLE, AlgHom.restrictNormalHom_commutes, hgy]

/-- Restriction to a normal intermediate field in the image of `f` is surjective. -/
theorem AlgHom.restrictNormalHomOfLE_surjective (f : M →ₐ[F] K) [Normal F M]
    {N : IntermediateField F K} [Normal F N] (h : N ≤ f.fieldRange) :
    Function.Surjective (f.restrictNormalHomOfLE h) :=
  AlgHom.restrictNormalHom_surjective _

/-- **Restriction along an embedding of a normal extension is continuous** for the Krull
topologies. The larger extension `K/F` need not be normal or algebraic. -/
theorem AlgHom.continuous_restrictNormalHom (f : M →ₐ[F] K) [Normal F M] :
    Continuous f.restrictNormalHom :=
  f.restrictNormalHom_eq_autCongr_comp ▸
    f.equivFieldRange.symm.continuous_autCongr.comp (InfiniteGalois.restrictNormalHom_continuous _)

/-- Restriction of automorphisms along an embedding `f : M →ₐ[F] K` of a normal extension `M/F`, as
a continuous homomorphism for the Krull topologies. It is `AlgHom.restrictNormalHom` with its
continuity recorded. -/
noncomputable def AlgHom.restrictNormalContinuousMonoidHom (f : M →ₐ[F] K) [Normal F M] :
    Gal(K/F) →ₜ* Gal(M/F) where
  toMonoidHom := f.restrictNormalHom
  continuous_toFun := f.continuous_restrictNormalHom

/-- The function underlying `f.restrictNormalContinuousMonoidHom` is `f.restrictNormalHom`. -/
@[simp]
theorem AlgHom.coe_restrictNormalContinuousMonoidHom (f : M →ₐ[F] K) [Normal F M] :
    ⇑f.restrictNormalContinuousMonoidHom = f.restrictNormalHom :=
  (rfl)

/-- The homomorphism underlying `f.restrictNormalContinuousMonoidHom` is `f.restrictNormalHom`. -/
@[simp]
theorem AlgHom.toMonoidHom_restrictNormalContinuousMonoidHom (f : M →ₐ[F] K) [Normal F M] :
    (f.restrictNormalContinuousMonoidHom : Gal(K/F) →* Gal(M/F)) = f.restrictNormalHom :=
  (rfl)

/-- Restriction along an embedding of normal extensions, as a continuous homomorphism, is
surjective. -/
theorem AlgHom.restrictNormalContinuousMonoidHom_surjective (f : M →ₐ[F] K) [Normal F M]
    [Normal F K] : Function.Surjective f.restrictNormalContinuousMonoidHom := by
  rw [f.coe_restrictNormalContinuousMonoidHom]
  exact f.restrictNormalHom_surjective

/-- Let `F/K` be an extension, `Ω` an extension of `F` and `K`, and `L/K` a normal extension whose
Galois group is discrete, for instance a finite normal extension. Restriction of `Gal(Ω/F)` to
`Gal(L/K)` along a `K`-embedding `j : L →ₐ[K] Ω` has open kernel, because it is continuous. -/
theorem AlgHom.isOpen_ker_restrictNormalHom_comp_restrictScalarsHom
    {K F L Ω : Type*} [Field K] [Field F] [Field L] [Field Ω] [Algebra K F] [Algebra K L]
    [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω]
    [DiscreteTopology Gal(L/K)] [Normal K L] (j : L →ₐ[K] Ω) :
    IsOpen ((j.restrictNormalHom.comp
      (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K))).ker : Set Gal(Ω/F)) :=
  (MonoidHom.continuous_iff_isOpen_ker _).1 <|
    j.continuous_restrictNormalHom.comp (AlgEquiv.continuous_restrictScalarsHom K F Ω)

end RestrictAlong

section RestrictNormalApply

variable (K L M : Type*) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Normal K L]

/-- Restriction as a group homomorphism agrees with restriction of an automorphism. -/
theorem AlgEquiv.restrictNormalHom_apply_eq_restrictNormal (σ : M ≃ₐ[K] M) :
    (AlgEquiv.restrictNormalHom L) σ = σ.restrictNormal L :=
  rfl

end RestrictNormalApply

section RestrictRestrict

variable {F K H L : Type*} [Field F] [Field K] [Field H] [Field L]
  [Algebra F K] [Algebra F H] [Algebra F L] [Algebra K L] [Algebra H L]
  [IsScalarTower F K L] [IsScalarTower F H L] [Normal F H]

/-- **Restriction to `H` is restriction to a normal subextension.** For `σ ∈ Gal(L/K)`, the
restriction `σ|_H ∈ Gal(H/F)` is the restriction to `H` of `σ` viewed in `Gal(L/F)`, so the
`AlgEquiv.restrictNormal` API applies to it. -/
theorem IntermediateField.restrictRestrictAlgEquivMapHom_eq_restrictNormal (σ : L ≃ₐ[K] L) :
    IntermediateField.restrictRestrictAlgEquivMapHom F H K L σ =
      (σ.restrictScalars F).restrictNormal H :=
  AlgEquiv.ext fun x ↦ (algebraMap H L).injective <| by
    simp [IntermediateField.restrictRestrictAlgEquivMapHom, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.smul_def]

/-- **The restriction `σ|_H` acts on `H` as `σ` acts on its image in `L`.** -/
@[simp]
theorem IntermediateField.algebraMap_restrictRestrictAlgEquivMapHom_apply (σ : L ≃ₐ[K] L)
    (x : H) :
    algebraMap H L (IntermediateField.restrictRestrictAlgEquivMapHom F H K L σ x) =
      σ (algebraMap H L x) := by
  rw [IntermediateField.restrictRestrictAlgEquivMapHom_eq_restrictNormal]
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) H x

/-- Restriction `Gal(L/K) → Gal(H/F)` is continuous for the Krull topologies. -/
@[fun_prop]
theorem IntermediateField.continuous_restrictRestrictAlgEquivMapHom :
    Continuous (IntermediateField.restrictRestrictAlgEquivMapHom F H K L) :=
  MonoidHom.continuous_of_algebraMap_apply_eq _
    IntermediateField.algebraMap_restrictRestrictAlgEquivMapHom_apply

omit [Algebra F H] [Algebra H L] [IsScalarTower F H L] [Normal F H] in
/-- For `H = L`, the restriction `Gal(L/K) → Gal(L/F)` only forgets that an automorphism fixes
`K`. -/
@[simp]
theorem IntermediateField.restrictRestrictAlgEquivMapHom_self_apply [Normal F L]
    (σ : L ≃ₐ[K] L) (x : L) :
    IntermediateField.restrictRestrictAlgEquivMapHom F L K L σ x = σ x :=
  IntermediateField.algebraMap_restrictRestrictAlgEquivMapHom_apply (F := F) (H := L) σ x

omit [Algebra F H] [Algebra H L] [IsScalarTower F H L] [Normal F H] in
/-- For `H = L`, the restriction `Gal(L/K) → Gal(L/F)` is injective. -/
theorem IntermediateField.restrictRestrictAlgEquivMapHom_self_injective [Normal F L] :
    Function.Injective (IntermediateField.restrictRestrictAlgEquivMapHom F L K L) := fun σ τ h ↦
  AlgEquiv.ext fun x ↦ by
    rw [← IntermediateField.restrictRestrictAlgEquivMapHom_self_apply (F := F), h,
      IntermediateField.restrictRestrictAlgEquivMapHom_self_apply]

/-- **Restriction through a normal intermediate extension.** For a tower `K ⊆ L ⊆ L'` with `L / K`
normal and `H` contained in `L`, restricting `σ ∈ Gal(L'/K)` to `Gal(H/F)` is the same as first
restricting `σ` to `Gal(L/K)`. -/
@[simp]
theorem IntermediateField.restrictRestrictAlgEquivMapHom_comp_restrictNormalHom {L' : Type*}
    [Field L'] [Algebra F L'] [Algebra K L'] [Algebra L L'] [Algebra H L'] [IsScalarTower F K L']
    [IsScalarTower F H L'] [IsScalarTower K L L'] [IsScalarTower H L L'] [Normal K L] :
    (IntermediateField.restrictRestrictAlgEquivMapHom F H K L).comp
        (AlgEquiv.restrictNormalHom (F := K) (K₁ := L') L) =
      IntermediateField.restrictRestrictAlgEquivMapHom F H K L' :=
  MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ (algebraMap H L').injective <| by
    rw [MonoidHom.comp_apply, IsScalarTower.algebraMap_apply H L L',
      IntermediateField.algebraMap_restrictRestrictAlgEquivMapHom_apply,
      AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_commutes,
      ← IsScalarTower.algebraMap_apply,
      IntermediateField.algebraMap_restrictRestrictAlgEquivMapHom_apply]

/-- Restricting `σ ∈ Gal(L'/K)` first to `Gal(L/K)`, for a normal intermediate extension `L`, and
then to `Gal(H/F)` is restricting `σ` to `Gal(H/F)`. -/
@[simp]
theorem IntermediateField.restrictRestrictAlgEquivMapHom_restrictNormalHom {L' : Type*}
    [Field L'] [Algebra F L'] [Algebra K L'] [Algebra L L'] [Algebra H L'] [IsScalarTower F K L']
    [IsScalarTower F H L'] [IsScalarTower K L L'] [IsScalarTower H L L'] [Normal K L]
    (σ : L' ≃ₐ[K] L') :
    IntermediateField.restrictRestrictAlgEquivMapHom F H K L (AlgEquiv.restrictNormalHom L σ) =
      IntermediateField.restrictRestrictAlgEquivMapHom F H K L' σ :=
  DFunLike.congr_fun IntermediateField.restrictRestrictAlgEquivMapHom_comp_restrictNormalHom σ

/-- **Restriction of a conjugate.** Let `φ` be an automorphism of `L` over `F` that extends an
automorphism `σ` of `K`. For `γ ∈ Gal(L/K)`, the restriction to `H` of the conjugate `φ γ φ⁻¹`
(`RingEquiv.algAutCongr`) is the conjugate of the restriction of `γ` by the restriction of `φ`. -/
theorem IntermediateField.restrictNormalHom_mul_restrictRestrictAlgEquivMapHom {σ : K ≃ₐ[F] K}
    {φ : L ≃ₐ[F] L} (hφ : ∀ x, φ (algebraMap K L x) = algebraMap K L (σ x)) (γ : L ≃ₐ[K] L) :
    AlgEquiv.restrictNormalHom H φ * IntermediateField.restrictRestrictAlgEquivMapHom F H K L γ =
      IntermediateField.restrictRestrictAlgEquivMapHom F H K L
          (RingEquiv.algAutCongr σ.toRingEquiv φ.toRingEquiv hφ γ) *
        AlgEquiv.restrictNormalHom H φ :=
  AlgEquiv.ext fun x ↦ (algebraMap H L).injective <| by
    simp [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_commutes]

end RestrictRestrict

/-! ### The fixing subgroup of an intermediate extension -/

namespace TauCeti

section EmbeddingSubgroup

variable (K L M : Type*) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- The subgroup `H = Gal(M/L)` of `G = Gal(M/K)` fixing the image of `L` inside `M`. -/
noncomputable def embeddingSubgroup : Subgroup (M ≃ₐ[K] M) :=
  (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup

/-- Defining formula for `embeddingSubgroup` as the fixing subgroup of the image of `L` in `M`. -/
theorem embeddingSubgroup_def :
    embeddingSubgroup K L M = (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup := (rfl)

/-- The stabilizer of the inclusion of `L` in `M` under postcomposition is `Gal(M/L)` as a
subgroup of `Gal(M/K)`. -/
@[simp]
theorem stabilizer_toAlgHom_eq_embeddingSubgroup :
    MulAction.stabilizer (M ≃ₐ[K] M) (IsScalarTower.toAlgHom K L M) = embeddingSubgroup K L M := by
  rw [FieldTheory.stabilizer_algHom_eq_fixingSubgroup, embeddingSubgroup_def]

variable {K L M} in
/-- An automorphism `σ : M ≃ₐ[K] M` belongs to `embeddingSubgroup K L M` iff it fixes every
element in the image of `L`. -/
@[simp]
theorem mem_embeddingSubgroup_iff {σ : M ≃ₐ[K] M} :
    σ ∈ embeddingSubgroup K L M ↔ ∀ x : L, σ (algebraMap L M x) = algebraMap L M x := by
  rw [embeddingSubgroup_def, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x ↦ h _ ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ ↦ hx ▸ h x⟩

/-- `embeddingSubgroup K L M` is the image of
`AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)`. No normality or finiteness is needed. -/
theorem range_restrictScalarsHom_eq_embeddingSubgroup :
    (AlgEquiv.restrictScalarsHom (S := L) K : (M ≃ₐ[L] M) →* (M ≃ₐ[K] M)).range =
      embeddingSubgroup K L M := by
  ext σ; rw [MonoidHom.mem_range, mem_embeddingSubgroup_iff]
  exact ⟨fun ⟨τ, h⟩ x ↦ h ▸ τ.commutes x, fun h ↦ ⟨.ofCommutes σ.toRingEquiv h, rfl⟩⟩

/-- For `L = M`, the fixing subgroup of `M` in `Gal(M/K)` is trivial. -/
@[simp]
theorem embeddingSubgroup_self : embeddingSubgroup K M M = ⊥ := by ext; simp [AlgEquiv.ext_iff]

/-- For `L = K`, every `K`-automorphism of `M` fixes the image of `K`. -/
@[simp]
theorem embeddingSubgroup_base : embeddingSubgroup K K M = ⊤ := by ext; simp

/-- For an intermediate field `E : IntermediateField K M`, `embeddingSubgroup K E M` is
`E.fixingSubgroup`. -/
@[simp]
theorem embeddingSubgroup_intermediateField (E : IntermediateField K M) :
    embeddingSubgroup K E M = E.fixingSubgroup := by
  ext σ; rw [mem_embeddingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x.val x.property⟩

/-- In a tower `M/L/K` with `M/L` Galois, the fixed field of `embeddingSubgroup K L M` is the image
of `L` in `M`. -/
@[simp]
theorem fixedField_embeddingSubgroup [IsGalois L M] :
    IntermediateField.fixedField (embeddingSubgroup K L M) =
      (IsScalarTower.toAlgHom K L M).fieldRange := by
  ext x
  simpa [← range_restrictScalarsHom_eq_embeddingSubgroup] using
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) x).symm

/-- In a tower `M / L / E / K`, the fixing subgroup of `L` is contained in that of `E`. -/
theorem embeddingSubgroup_antitone (E : Type*) [Field E] [Algebra K E] [Algebra E L]
    [Algebra E M] [IsScalarTower K E M] [IsScalarTower E L M] :
    embeddingSubgroup K L M ≤ embeddingSubgroup K E M := fun _ hσ ↦
  mem_embeddingSubgroup_iff.2 fun x ↦ by
    rw [IsScalarTower.algebraMap_apply E L M]; exact mem_embeddingSubgroup_iff.1 hσ _

/-- In a tower `M/L/K` with `M/L` Galois, `Nat.card (embeddingSubgroup K L M)` equals
`Module.finrank L M`; both return `0` when `M/L` is infinite. -/
theorem natCard_embeddingSubgroup [IsGalois L M] :
    Nat.card (embeddingSubgroup K L M) = Module.finrank L M := by
  rw [← range_restrictScalarsHom_eq_embeddingSubgroup K L M, ← Subgroup.map_top,
    Subgroup.card_map_of_injective (AlgEquiv.restrictScalarsHom_injective K),
    ← Subgroup.finrank_fixedField_eq_card (⊤ : Subgroup (M ≃ₐ[L] M)),
    InfiniteGalois.fixedField_bot, IntermediateField.finrank_bot']

/-- In a tower `M/L/K` with `M/K` normal, the index of `embeddingSubgroup K L M` is the separable
degree of `L/K`: its cosets are the embeddings of `L` into `M` over `K`. Both sides are `0` when
there are infinitely many embeddings. -/
theorem index_embeddingSubgroup_eq_finSepDegree [Normal K M] :
    (embeddingSubgroup K L M).index = Field.finSepDegree K L := by
  have : Algebra.IsAlgebraic K L := .tower_bot K L M
  let φ := IsScalarTower.toAlgHom K L M
  rw [Field.finSepDegree_eq_of_adjoin_splits K L M (IntermediateField.adjoin_univ K L) fun x _ ↦
      ⟨Algebra.IsIntegral.isIntegral x, φ.splits_map_minpoly x⟩,
    ← Nat.card_congr (FieldTheory.fixingSubgroupQuotientEquivAlgHom φ), embeddingSubgroup_def,
    Subgroup.index_eq_card]

/-- In a tower `M/L/K` with `M/K` normal and `L/K` separable,
`Subgroup.index (embeddingSubgroup K L M)` equals `Module.finrank K L`; both return `0` when
`L/K` is infinite. -/
@[simp]
theorem index_embeddingSubgroup [Normal K M] [Algebra.IsSeparable K L] :
    (embeddingSubgroup K L M).index = Module.finrank K L := by
  rw [index_embeddingSubgroup_eq_finSepDegree, Field.finSepDegree_eq_finrank_of_isSeparable]

/-- For `L/K` finite, `embeddingSubgroup K L M` has finite index in `Gal(M/K)`, with no hypothesis
on `M/K`. -/
instance finiteIndex_embeddingSubgroup [FiniteDimensional K L] :
    (embeddingSubgroup K L M).FiniteIndex := by
  have := (IsScalarTower.toAlgHom K L M).equivFieldRange.toLinearEquiv.finiteDimensional
  rw [embeddingSubgroup_def]
  infer_instance

/-- In a tower `M' / M / L / K` with `M/K` normal, pulling `embeddingSubgroup K L M` back along
restriction `Gal(M'/K) →* Gal(M/K)` recovers `embeddingSubgroup K L M'`. -/
theorem comap_restrictNormalHom_embeddingSubgroup (M' : Type*) [Field M']
    [Algebra K M'] [Algebra L M'] [Algebra M M']
    [IsScalarTower K M M'] [IsScalarTower L M M'] [IsScalarTower K L M'] [Normal K M] :
    (embeddingSubgroup K L M).comap
        (AlgEquiv.restrictNormalHom M : (M' ≃ₐ[K] M') →* (M ≃ₐ[K] M)) =
      embeddingSubgroup K L M' := by
  rw [embeddingSubgroup_def, embeddingSubgroup_def, ← IntermediateField.map_fixingSubgroup M',
    AlgHom.map_fieldRange]
  congr 2
  exact AlgHom.ext fun x ↦ (IsScalarTower.algebraMap_apply L M M' x).symm

/-- Transport of `embeddingSubgroup` along an `L`-algebra equivalence `e : M ≃ₐ[L] M'`. -/
theorem map_autCongr_embeddingSubgroup {M' : Type*} [Field M'] [Algebra K M'] [Algebra L M']
    [IsScalarTower K L M'] (e : M ≃ₐ[L] M') :
    (embeddingSubgroup K L M).map ((e.restrictScalars K).autCongr :
        (M ≃ₐ[K] M) →* (M' ≃ₐ[K] M')) = embeddingSubgroup K L M' := by
  have hcomp : ((e.restrictScalars K : M ≃ₐ[K] M').toAlgHom).comp (IsScalarTower.toAlgHom K L M) =
      IsScalarTower.toAlgHom K L M' := AlgHom.ext fun x ↦ e.commutes x
  ext σ'
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, embeddingSubgroup_def,
    embeddingSubgroup_def, AlgEquiv.autCongr_symm, AlgEquiv.autCongr_mem_fixingSubgroup_iff,
    AlgEquiv.symm_symm, AlgHom.map_fieldRange, hcomp]

/-- For a normal subextension `L / K` inside `M / K`, `embeddingSubgroup K L M` is normal. -/
instance embeddingSubgroup_normal [Normal K L] : (embeddingSubgroup K L M).Normal :=
  (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup_normal

/-- For an algebraic subextension `L / K` inside `M / K`, `embeddingSubgroup K L M` is closed in
the Krull topology on `Gal(M/K)`. -/
theorem isClosed_embeddingSubgroup [Algebra.IsAlgebraic K L] :
    IsClosed (embeddingSubgroup K L M : Set (M ≃ₐ[K] M)) :=
  have := (IsScalarTower.toAlgHom K L M).equivFieldRange.isAlgebraic
  IntermediateField.fixingSubgroup_isClosed_of_isAlgebraic _

/-- Restriction of scalars identifies `Gal(M/L)` with `embeddingSubgroup K L M`. -/
noncomputable def algEquivEquivEmbeddingSubgroup : (M ≃ₐ[L] M) ≃* embeddingSubgroup K L M :=
  (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K)).trans
    (MulEquiv.subgroupCongr (range_restrictScalarsHom_eq_embeddingSubgroup K L M))

/-- `algEquivEquivEmbeddingSubgroup` acts on `M` as `AlgEquiv.restrictScalars`. -/
@[simp]
theorem coe_algEquivEquivEmbeddingSubgroup_apply (σ : M ≃ₐ[L] M) :
    ((algEquivEquivEmbeddingSubgroup K L M σ : M ≃ₐ[K] M)) = σ.restrictScalars K := by
  simp [algEquivEquivEmbeddingSubgroup, MonoidHom.ofInjective_apply]

/-- In a tower `M/L/K` with `M/L` Galois, `L` is `K`-isomorphic to the fixed field of
`embeddingSubgroup K L M`. -/
noncomputable def equivFixedFieldEmbeddingSubgroup [IsGalois L M] :
    L ≃ₐ[K] IntermediateField.fixedField (embeddingSubgroup K L M) :=
  (IsScalarTower.toAlgHom K L M).equivFieldRange.trans
    (IntermediateField.equivOfEq (fixedField_embeddingSubgroup K L M).symm)

/-- The equivalence `equivFixedFieldEmbeddingSubgroup K L M` preserves coercion into `M`. -/
@[simp]
theorem coe_equivFixedFieldEmbeddingSubgroup_apply [IsGalois L M] (x : L) :
    ((equivFixedFieldEmbeddingSubgroup K L M x :
      IntermediateField.fixedField (embeddingSubgroup K L M)) : M) = algebraMap L M x := by
  simp [equivFixedFieldEmbeddingSubgroup]

/-- Coercing `(equivFixedFieldEmbeddingSubgroup K L M).symm y` into `M` recovers `(y : M)`. -/
@[simp]
theorem algebraMap_equivFixedFieldEmbeddingSubgroup_symm_apply [IsGalois L M]
    (y : IntermediateField.fixedField (embeddingSubgroup K L M)) :
    algebraMap L M ((equivFixedFieldEmbeddingSubgroup K L M).symm y) = y := by
  rw [← coe_equivFixedFieldEmbeddingSubgroup_apply K L M,
    (equivFixedFieldEmbeddingSubgroup K L M).apply_symm_apply]

/-- Restricting `Gal(M/K)` to a normal intermediate field `L` and conjugating along
`equivFixedFieldEmbeddingSubgroup K L M` equals quotienting by `embeddingSubgroup K L M` followed
by `InfiniteGalois.normalAutEquivQuotient`. -/
theorem autCongr_equivFixedFieldEmbeddingSubgroup_comp_restrictNormalHom
    [Normal K L] [IsGalois K M] :
    have := IsGalois.tower_top_of_isGalois K L M
    MonoidHom.comp (MonoidHom.ofClass (equivFixedFieldEmbeddingSubgroup K L M).autCongr)
        (AlgEquiv.restrictNormalHom L) =
      MonoidHom.comp (MonoidHom.ofClass (InfiniteGalois.normalAutEquivQuotient
          ⟨embeddingSubgroup K L M, isClosed_embeddingSubgroup K L M⟩))
        (QuotientGroup.mk' (embeddingSubgroup K L M)) := by
  refine MonoidHom.ext fun σ ↦ AlgEquiv.ext fun y ↦ Subtype.ext ?_
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, AlgEquiv.autCongr_apply,
    AlgEquiv.trans_apply, coe_equivFixedFieldEmbeddingSubgroup_apply,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_commutes,
    algebraMap_equivFixedFieldEmbeddingSubgroup_symm_apply, QuotientGroup.coe_mk']
  rw [InfiniteGalois.normalAutEquivQuotient_apply
    ⟨embeddingSubgroup K L M, isClosed_embeddingSubgroup K L M⟩ σ,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]
  exact (σ.restrictNormal_commutes (IntermediateField.fixedField (embeddingSubgroup K L M)) y).symm

end EmbeddingSubgroup

/-- For intermediate fields `E ≤ M` of `Ω / K`, with `M` an `E`-algebra through the inclusion, the
subgroup of `Gal(M/K)` fixing `E`, viewed inside `M`, is `TauCeti.embeddingSubgroup K E M`. -/
theorem fixingSubgroup_restrict_eq_embeddingSubgroup {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {E M : IntermediateField K Ω} (hEM : E ≤ M) [Algebra E M] [IsScalarTower K E M]
    (h : ∀ c : E, (algebraMap E M c : Ω) = c) :
    (IntermediateField.restrict hEM).fixingSubgroup = embeddingSubgroup K E M := by
  rw [embeddingSubgroup_def]
  congr 1
  ext x
  rw [IntermediateField.mem_restrict, AlgHom.mem_fieldRange]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, Subtype.ext (h _)⟩, fun ⟨c, hc⟩ ↦ hc ▸ (h c).symm ▸ c.property⟩

end TauCeti

/-- In a finite Galois extension `E/F`, `InfiniteGalois.normalAutEquivQuotient` on a closed normal
subgroup agrees with `IsGalois.normalAutEquivQuotient` on its underlying subgroup. -/
theorem InfiniteGalois.normalAutEquivQuotient_eq_isGalois {F E : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] [FiniteDimensional F E]
    (H : ClosedSubgroup Gal(E/F)) [H.Normal] :
    InfiniteGalois.normalAutEquivQuotient H = IsGalois.normalAutEquivQuotient H.toSubgroup :=
  MulEquiv.toMonoidHom_injective <| QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun σ ↦ by
    simp [InfiniteGalois.normalAutEquivQuotient_apply, IsGalois.normalAutEquivQuotient_apply]

/-! ### Restriction along compatible normal subextensions -/

/-- Along a pair of maps `(pi, iota)` between normal subextensions `E` and `M` of `Ω/K`, where
`iota` is compatible with the algebra maps into `Ω` and intertwined with `pi` at the restriction
of `g` to `M`, `pi` carries restriction to `M` to restriction to `E`. Only the underlying functions
are used: a monoid hom `pi` and an algebra hom `iota` apply through their coercions. -/
theorem AlgEquiv.restrictNormalHom_of_compatible {K Ω E M : Type*} [Field K] [Field Ω] [Field E]
    [Field M] [Algebra K Ω] [Algebra K E] [Algebra E Ω] [IsScalarTower K E Ω]
    [Algebra K M] [Algebra M Ω] [IsScalarTower K M Ω] [Normal K E] [Normal K M]
    (pi : (M ≃ₐ[K] M) → (E ≃ₐ[K] E)) (iota : E → M) (g : Ω ≃ₐ[K] Ω)
    (hpiiota : ∀ x, iota (pi (AlgEquiv.restrictNormalHom M g) x) =
      AlgEquiv.restrictNormalHom M g (iota x))
    (hiota : ∀ x, algebraMap M Ω (iota x) = algebraMap E Ω x) :
    pi (AlgEquiv.restrictNormalHom M g) = AlgEquiv.restrictNormalHom E g := by
  ext x
  apply (algebraMap E Ω).injective
  rw [← hiota, hpiiota]
  simp only [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_commutes,
    hiota]

/-! ### Restriction to an intermediate field in a tower -/

section Tower

variable (K L M : Type*) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- In a tower `K ⊆ L ⊆ M` with `M/K` normal and `L/K` separable, `Subgroup.index` of the image
of `Gal(M/L)` in `Gal(M/K)` under restriction of scalars equals `Module.finrank K L`; both return
`0` when `L/K` is infinite. -/
@[simp]
theorem AlgEquiv.index_range_restrictScalarsHom [Normal K M] [Algebra.IsSeparable K L] :
    (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)).range.index =
      Module.finrank K L := by
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.index_embeddingSubgroup]

variable {K L M} in
/-- If a homomorphism `f` on `Gal(M/K)` is trivial on `Gal(M/L)`, then `f g` depends only on the
action of `g` on the image of `L`. -/
theorem MonoidHom.map_eq_map_of_restrictScalarsHom_eq_one {N : Type*} [Monoid N]
    (f : Gal(M/K) →* N) (hf : ∀ γ : Gal(M/L), f (AlgEquiv.restrictScalarsHom K γ) = 1)
    {g g' : Gal(M/K)} (h : ∀ x : L, g (algebraMap L M x) = g' (algebraMap L M x)) :
    f g = f g' := by
  have hg : g'⁻¹ * g ∈ (AlgEquiv.restrictScalarsHom (S := L) K).range := by
    rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.mem_embeddingSubgroup_iff]
    intro x
    simp [h]
  obtain ⟨γ, hγ⟩ := hg
  rw [← mul_inv_cancel_left g' g, map_mul, ← hγ, hf, mul_one]

variable {K L M} in
/-- **The norm as a product over coset representatives.** Let `K ⊆ L ⊆ M` with `M/K` normal and
`L/K` separable. If every element of `Gal(M/K)` is `f i * σ` for exactly one `i` in a finite type
and exactly one `σ ∈ Gal(M/L)`, then the image of `N_{L/K} y` in `M` is the product of the
`f i y`. -/
theorem AlgEquiv.algebraMap_norm_eq_prod_of_bijective [Normal K M] [Algebra.IsSeparable K L]
    {ι : Type*} [Fintype ι] {f : ι → Gal(M/K)}
    (hf : Function.Bijective fun x : ι × Gal(M/L) ↦ f x.1 * restrictScalarsHom K x.2) (y : L) :
    algebraMap K M (Algebra.norm K y) = ∏ i, f i (algebraMap L M y) := by
  let H := TauCeti.embeddingSubgroup K L M
  have hH : (restrictScalarsHom K : Gal(M/L) →* Gal(M/K)).range = H :=
    TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup K L M
  -- The `f i` represent the cosets of `H`, which are the embeddings of `L` into `M`.
  have he : Function.Bijective fun i ↦ (f i : Gal(M/K) ⧸ H) :=
    (MonoidHom.bijective_mul_iff_bijective_mk (restrictScalarsHom_injective K) hH).1 hf
  let φ := IsScalarTower.toAlgHom K L M
  let e : ι ≃ (L →ₐ[K] M) := (Equiv.ofBijective _ he).trans <|
    (Subgroup.quotientEquivOfEq (TauCeti.embeddingSubgroup_def K L M)).trans
      (TauCeti.FieldTheory.fixingSubgroupQuotientEquivAlgHom φ)
  have hι : Fintype.card ι = Module.finrank K L := by
    rw [← TauCeti.index_embeddingSubgroup K L M, Subgroup.index_eq_card,
      ← Nat.card_congr (Equiv.ofBijective _ he), Nat.card_eq_fintype_card]
  have : Nonempty ι := (hf.2 1).nonempty.map Prod.fst
  have : FiniteDimensional K L := .of_finrank_pos (hι ▸ Fintype.card_pos)
  have := Fintype.ofEquiv ι e
  rw [Algebra.algebraMap_norm_eq_prod_algHom_of_card_eq ((Fintype.card_congr e).symm.trans hι)]
  refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
  simp [e, φ]

/-- In a tower `K ⊆ L ⊆ M` with `L/K` finite, the image of `Gal(M/L)` in `Gal(M/K)` is open. -/
theorem AlgEquiv.isOpen_range_restrictScalarsHom [FiniteDimensional K L] :
    IsOpen ((AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)).range : Set Gal(M/K)) := by
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup,
    ← TauCeti.stabilizer_toAlgHom_eq_embeddingSubgroup]
  exact AlgHom.stabilizer_isOpen _

/-- In a tower `K ⊆ L ⊆ M` with `L/K` finite, restriction of scalars is an open embedding of
`Gal(M/L)` in `Gal(M/K)`; `M` may be transcendental over `L`. -/
theorem AlgEquiv.isOpenEmbedding_restrictScalarsHom [FiniteDimensional K L] :
    Topology.IsOpenEmbedding (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)) :=
  ⟨isEmbedding_restrictScalarsHom K L M, by
    simpa [← MonoidHom.coe_range] using isOpen_range_restrictScalarsHom K L M⟩

/-- **Conjugation is an open embedding of Galois groups.** Let `F ⊆ E ⊆ Ω` and `F ⊆ E' ⊆ Ω'` be
towers of fields with `E / F` algebraic and `E' / F` finite, and let `c : Ω' ≃ Ω` be an isomorphism
over `F`. A homomorphism `φ : Gal(Ω'/E') →* Gal(Ω/E)` with `φ g (c x) = c (g x)` is an open
embedding. -/
theorem AlgEquiv.isOpenEmbedding_of_apply_apply_eq {F E E' Ω Ω' : Type*} [Field F] [Field E]
    [Field E'] [Field Ω] [Field Ω'] [Algebra F E] [Algebra F E'] [Algebra F Ω] [Algebra F Ω']
    [Algebra E Ω] [Algebra E' Ω'] [IsScalarTower F E Ω] [IsScalarTower F E' Ω']
    [Algebra.IsAlgebraic F E] [FiniteDimensional F E'] (c : Ω' ≃ₐ[F] Ω)
    (φ : Gal(Ω'/E') →* Gal(Ω/E)) (hφ : ∀ g x, φ g (c x) = c (g x)) :
    Topology.IsOpenEmbedding φ := by
  have h : ⇑(AlgEquiv.restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)) ∘ φ =
      c.autCongrContinuousMulEquiv ∘ (AlgEquiv.restrictScalarsHom F : Gal(Ω'/E') →* Gal(Ω'/F)) := by
    ext g x
    simpa using hφ g (c.symm x)
  have hE := AlgEquiv.isEmbedding_restrictScalarsHom F E Ω
  have hφ' : Topology.IsOpenEmbedding
      (⇑(AlgEquiv.restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)) ∘ φ) := by
    rw [h]
    exact c.autCongrContinuousMulEquiv.toHomeomorph.isOpenEmbedding.comp
      (AlgEquiv.isOpenEmbedding_restrictScalarsHom F E' Ω')
  refine ⟨hE.of_comp_iff.1 hφ'.isEmbedding, ?_⟩
  rw [← hE.injective.preimage_image (Set.range φ), ← Set.range_comp]
  exact hφ'.isOpen_range.preimage hE.continuous

open scoped Topology in
/-- In a tower `K ⊆ L ⊆ M` with `L/K` finite, the image of `Gal(M/L)` in `Gal(M/K)` is a
neighbourhood of `1`. -/
theorem AlgEquiv.range_restrictScalarsHom_mem_nhds_one [FiniteDimensional K L] :
    Set.range (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)) ∈ 𝓝 1 :=
  (isOpenEmbedding_restrictScalarsHom K L M).isOpen_range.mem_nhds ⟨1, map_one _⟩

variable [Normal K L]

/-- **`σ` restricts to the identity on `L` exactly when it fixes `L` pointwise.** Mathlib's
`AlgEquiv.restrictNormal_eq_one_iff` says this for an `IntermediateField`, while
`AlgEquiv.restrictNormal` itself is already stated for an abstract algebra `L`, so only the
characterisation needs transporting to a tower `K ⊆ L ⊆ M`. -/
theorem AlgEquiv.restrictNormal_eq_one_iff_algebraMap (σ : M ≃ₐ[K] M) :
    σ.restrictNormal L = 1 ↔ ∀ x : L, σ (algebraMap L M x) = algebraMap L M x := by
  constructor
  · intro h x
    rw [← AlgEquiv.restrictNormal_commutes σ L x, h, AlgEquiv.one_apply]
  · intro h
    ext x
    have hx := AlgEquiv.restrictNormal_commutes σ L x
    rw [h x] at hx
    exact (algebraMap L M).injective hx

/-- An automorphism of `M/K` comes from an automorphism of `M/L` exactly when its restriction to
`L` is the identity. -/
theorem AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one
    (σ : M ≃ₐ[K] M) :
    σ ∈ (AlgEquiv.restrictScalarsHom (S := L) K).range ↔ σ.restrictNormal L = 1 := by
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.mem_embeddingSubgroup_iff,
    AlgEquiv.restrictNormal_eq_one_iff_algebraMap]

/-- The image of `Gal(M/L)` in `Gal(M/K)` under restriction of scalars is the kernel of
restriction to `L`. -/
theorem AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom :
    (AlgEquiv.restrictScalarsHom (S := L) K).range =
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L).ker := by
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.embeddingSubgroup_def,
    AlgEquiv.ker_restrictNormalHom]

/-- **Restriction commutes with restriction of scalars**: in a tower `K ⊆ E ⊆ L ⊆ M`, the two
homomorphisms `Gal(M/E) → Gal(L/K)`, through `Gal(M/K)` and through `Gal(L/E)`, agree. -/
theorem AlgEquiv.restrictNormalHom_comp_restrictScalarsHom (E : Type*) [Field E] [Algebra K E]
    [Algebra E L] [Algebra E M] [IsScalarTower K E L] [IsScalarTower K E M] [IsScalarTower E L M]
    [Normal E L] :
    (restrictNormalHom L).comp (restrictScalarsHom K : Gal(M/E) →* Gal(M/K)) =
      (restrictScalarsHom K : Gal(L/E) →* Gal(L/K)).comp (restrictNormalHom L) := by
  refine MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ (algebraMap L M).injective ?_
  exact ((σ.restrictScalars K).restrictNormal_commutes L x).trans
    (σ.restrictNormal_commutes L x).symm

/-- **A tower of normal extensions is normal exactly when automorphisms extend.** For `L/K` and
`M/L` normal, `M/K` is normal exactly when every element of `Gal(L/K)` is the restriction of an
element of `Gal(M/K)`. The extensions may be infinite. -/
theorem TauCeti.normal_iff_restrictNormalHom_surjective [Normal L M] :
    Normal K M ↔
      Function.Surjective (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)) := by
  refine ⟨fun _ ↦ AlgEquiv.restrictNormalHom_surjective M, fun h ↦ ?_⟩
  have : Algebra.IsAlgebraic K M := .trans K L M
  let Ω := AlgebraicClosure M
  have : IsAlgClosure K Ω := ⟨inferInstance, .trans K M Ω⟩
  have : Normal K Ω := IsAlgClosure.normal K Ω
  let ι : M →ₐ[K] Ω := IsScalarTower.toAlgHom K M Ω
  -- It suffices that every embedding `σ : M → Ω` over `K` has image in `M`.
  suffices H : ∀ (σ : M →ₐ[K] Ω) (x : M), σ x ∈ ι.fieldRange by
    have : Normal K ι.fieldRange := IntermediateField.normal_iff_forall_fieldRange_le.2 fun σ ↦ by
      rintro _ ⟨⟨_, x, rfl⟩, rfl⟩
      exact H (σ.comp ι.rangeRestrict) x
    exact .of_algEquiv ι.equivFieldRange.symm
  intro σ x
  -- `σ` restricts to some `τ ∈ Gal(L/K)`, which extends to `M`; divide `σ` by this extension.
  obtain ⟨τ, hτ⟩ := AlgHom.exists_comp_eq_of_normal
    (IsScalarTower.toAlgHom K L Ω) (σ.comp (IsScalarTower.toAlgHom K L M))
  obtain ⟨τ, rfl⟩ := h τ
  let ρ : M →ₐ[L] Ω :=
    { (σ.comp (τ.symm : M →ₐ[K] M) : M →+* Ω) with
      commutes' := fun y ↦ by
        let τ' := AlgEquiv.restrictNormalHom L τ
        have h₁ : algebraMap L Ω (τ' (τ'.symm y)) = σ (algebraMap L M (τ'.symm y)) :=
          DFunLike.congr_fun hτ (τ'.symm y)
        have h₂ : algebraMap L M (τ' (τ'.symm y)) = τ (algebraMap L M (τ'.symm y)) :=
          AlgEquiv.restrictNormal_commutes τ L _
        rw [AlgEquiv.apply_symm_apply] at h₁ h₂
        exact (congrArg σ (τ.symm_apply_eq.2 h₂)).trans h₁.symm }
  obtain ⟨g, hg⟩ := AlgHom.exists_comp_eq_of_normal (IsScalarTower.toAlgHom L M Ω) ρ
  exact ⟨g (τ x), (DFunLike.congr_fun hg (τ x)).trans (congrArg σ (τ.symm_apply_apply x))⟩

/-- **A tower of Galois extensions is Galois exactly when automorphisms extend.** For `L/K` and
`M/L` Galois, `M/K` is Galois exactly when every element of `Gal(L/K)` is the restriction of an
element of `Gal(M/K)`. The extensions may be infinite. -/
theorem TauCeti.isGalois_iff_restrictNormalHom_surjective [IsGalois K L] [IsGalois L M] :
    IsGalois K M ↔
      Function.Surjective (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)) := by
  have : Algebra.IsSeparable K M := .trans K L M
  rw [← TauCeti.normal_iff_restrictNormalHom_surjective, isGalois_iff, and_iff_right this]

variable {K L M} in
/-- **Conjugation on `Gal(M/L)` restricts to conjugation in `Gal(M/K)`**, for `L/K` normal: the
conjugate of `τ` by `c ∈ Gal(M/K)`, that is `RingEquiv.algAutCongr` along `c` and its restriction to
`L`, restricts to `c τ c⁻¹`. -/
theorem AlgEquiv.restrictScalarsHom_algAutCongr (c : Gal(M/K)) (τ : Gal(M/L)) :
    restrictScalarsHom K ((c.restrictNormal L).toRingEquiv.algAutCongr c.toRingEquiv
        (fun x ↦ (c.restrictNormal_commutes L x).symm) τ) =
      c * restrictScalarsHom K τ * c⁻¹ := by
  ext x
  simp [RingEquiv.algAutCongr_apply]

/-- Multiplying by an automorphism of `M/L` does not change the restriction to `L`. -/
@[simp]
theorem AlgEquiv.restrictNormal_mul_restrictScalars (σ : M ≃ₐ[K] M) (τ : M ≃ₐ[L] M) :
    (σ * τ.restrictScalars K).restrictNormal L = σ.restrictNormal L := by
  ext x
  exact (algebraMap L M).injective (by simp)

/-- **Automorphisms over a normal subextension do not depend on the tower.** For `L/K` normal, an
automorphism of `M/K` comes from one of `M/L` exactly when it fixes the image of `L` under some, or
equivalently any, `K`-embedding `j : L →ₐ[K] M`: all such embeddings have the same image. -/
theorem AlgEquiv.mem_range_restrictScalarsHom_iff_of_algHom (j : L →ₐ[K] M) (σ : M ≃ₐ[K] M) :
    σ ∈ (AlgEquiv.restrictScalarsHom (S := L) K).range ↔ ∀ x, σ (j x) = j x := by
  obtain ⟨τ, rfl⟩ := (IsScalarTower.toAlgHom K L M).exists_comp_eq_of_normal j
  rw [TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup, TauCeti.mem_embeddingSubgroup_iff]
  exact ⟨fun h x ↦ h (τ x), fun h x ↦ by simpa using h (τ.symm x)⟩

end Tower

/-! ### Restriction over a normal base -/

section NormalBase

variable {K Q M F : Type*} [Field K] [Field Q] [Field M] [Field F] [Algebra K Q] [Algebra K M]
  [Algebra K F] [Algebra Q M] [IsScalarTower K Q M] [Algebra Q F] [IsScalarTower K Q F]
  [Normal K Q] [Normal K M]

variable (Q) in
/-- Restriction `Gal(F/Q) →* Gal(M/Q)` along a `K`-embedding `f : M →ₐ[K] F` of a normal
extension `M/K`, over a normal extension `Q/K`. The `Q`-algebra structures of `M` and `F` need
not be compatible with `f`: since `Q/K` is normal, an automorphism of `F/Q` fixes every
`K`-embedded copy of `Q` in `F`, in particular the one inside the image of `f`. -/
noncomputable def AlgHom.restrictNormalHomOfNormal (f : M →ₐ[K] F) : Gal(F/Q) →* Gal(M/Q) :=
  (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K (S := Q) (A := M))).symm
      |>.toMonoidHom.comp <|
    (f.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K)).codRestrict _ fun σ ↦ by
      rw [AlgEquiv.mem_range_restrictScalarsHom_iff_of_algHom K Q M
        (IsScalarTower.toAlgHom K Q M)]
      exact fun x ↦ f.toRingHom.injective <| (f.restrictNormalHom_commutes _ _).trans <|
        (AlgEquiv.mem_range_restrictScalarsHom_iff_of_algHom K Q F
          (f.comp (IsScalarTower.toAlgHom K Q M)) _).1 ⟨σ, rfl⟩ x

/-- Over `K`, `f.restrictNormalHomOfNormal Q σ` is the restriction of `σ` along `f`. -/
@[simp]
theorem AlgHom.restrictScalars_restrictNormalHomOfNormal (f : M →ₐ[K] F) (σ : Gal(F/Q)) :
    (f.restrictNormalHomOfNormal Q σ).restrictScalars K =
      f.restrictNormalHom (σ.restrictScalars K) :=
  -- The defining property of `MonoidHom.ofInjective`, applied to the `codRestrict` value.
  congrArg Subtype.val <| MulEquiv.apply_symm_apply
    (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K (S := Q) (A := M))) _

/-- `f.restrictNormalHomOfNormal Q σ` is intertwined with `σ` by `f`. -/
@[simp]
theorem AlgHom.restrictNormalHomOfNormal_commutes (f : M →ₐ[K] F) (σ : Gal(F/Q)) (x : M) :
    f (f.restrictNormalHomOfNormal Q σ x) = σ (f x) := by
  rw [← AlgEquiv.restrictScalars_apply K, AlgHom.restrictScalars_restrictNormalHomOfNormal,
    AlgHom.restrictNormalHom_commutes, AlgEquiv.restrictScalars_apply]

end NormalBase

/-! ### Relative Galois groups from a restriction square -/

section KerEquiv

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M] [Normal K L] {G G' : Type*} [Group G] [Group G']
  (f : G →* G') (e : G ≃* Gal(M/K)) (e' : G' →* Gal(L/K)) (he' : Function.Injective e')
  (hf : ∀ x, AlgEquiv.restrictNormalHom L (e x) = e' (f x))
include he' hf

/-- Under `e`, the kernel of `f` maps onto the subgroup `embeddingSubgroup K L M` of `Gal(M/K)`
fixing `L`. -/
private theorem MonoidHom.map_ker_eq_embeddingSubgroup :
    f.ker.map (e : G →* Gal(M/K)) = TauCeti.embeddingSubgroup K L M := by
  rw [← TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup,
    AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K L M]
  ext σ
  obtain ⟨x, rfl⟩ := e.surjective σ
  rw [Subgroup.mem_map, MonoidHom.mem_ker, hf]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, ?_, rfl⟩⟩
  · obtain rfl := e.injective hyx
    simp [MonoidHom.mem_ker.mp hy]
  · exact MonoidHom.mem_ker.mpr (he' (hx.trans e'.map_one.symm))

/-- **The relative Galois group of a restriction square.** Let `M / L / K` be a tower with `L / K`
normal, let `e : G ≃* Gal(M/K)` and let `e' : G' →* Gal(L/K)` be injective. If a hom `f : G →* G'`
corresponds under `e` and `e'` to restriction `Gal(M/K) →* Gal(L/K)`, then `e` identifies the
kernel of `f` with `Gal(M/L)`. -/
noncomputable def MonoidHom.kerEquivOfRestrictNormalHom : f.ker ≃* Gal(M/L) :=
  ((e.subgroupMap f.ker).trans
    (MulEquiv.subgroupCongr (f.map_ker_eq_embeddingSubgroup e e' he' hf))).trans
    (TauCeti.algEquivEquivEmbeddingSubgroup K L M).symm

/-- Restricting scalars of `f.kerEquivOfRestrictNormalHom e e' he' hf x` to `K` recovers `e x`. -/
@[simp]
theorem MonoidHom.restrictScalars_kerEquivOfRestrictNormalHom (x : f.ker) :
    (f.kerEquivOfRestrictNormalHom e e' he' hf x).restrictScalars K = e x := by
  rw [← TauCeti.coe_algEquivEquivEmbeddingSubgroup_apply K L M]
  simp [MonoidHom.kerEquivOfRestrictNormalHom]

/-- Pointwise evaluation of `f.kerEquivOfRestrictNormalHom e e' he' hf` agrees with `e`. -/
@[simp]
theorem MonoidHom.kerEquivOfRestrictNormalHom_apply (x : f.ker) (y : M) :
    f.kerEquivOfRestrictNormalHom e e' he' hf x y = e x y := by
  rw [← AlgEquiv.restrictScalars_apply K, f.restrictScalars_kerEquivOfRestrictNormalHom]

/-- **The relative degree of a restriction square.** In the situation of
`MonoidHom.kerEquivOfRestrictNormalHom`, if `M / L` is Galois then `Module.finrank L M` equals
`Nat.card f.ker`. Both return `0` when `M / L` is infinite. -/
theorem MonoidHom.finrank_eq_natCard_ker_of_restrictNormalHom [IsGalois L M] :
    Module.finrank L M = Nat.card f.ker := by
  rw [← TauCeti.natCard_embeddingSubgroup K L M,
    ← f.map_ker_eq_embeddingSubgroup e e' he' hf, Subgroup.card_map_of_injective e.injective]

end KerEquiv

/-! ### Restriction to a generated normal subextension -/

section Adjoin

open IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **`σ` restricts to the identity on `adjoin F S` exactly when it fixes `S` pointwise**, for a
normal subextension `adjoin F S` of `E/F`. -/
theorem AlgEquiv.restrictNormalHom_adjoin_eq_one_iff {S : Set E} [Normal F (adjoin F S)]
    (σ : Gal(E/F)) : AlgEquiv.restrictNormalHom (adjoin F S) σ = 1 ↔ ∀ x ∈ S, σ x = x := by
  rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, AlgEquiv.restrictNormal_eq_one_iff]
  simpa only [AlgEquiv.smul_def] using
    IntermediateField.forall_mem_adjoin_smul_eq_self_iff F (S := S) σ

end Adjoin

/-! ### Restriction to an abelian extension -/

section Abelian

variable {K L F M G : Type*} [Field K] [Field L] [Field F] [Field M] [Algebra K L] [Algebra K F]
  [Algebra K M] [Algebra L M] [Algebra F M] [IsScalarTower K L M] [IsScalarTower K F M]
  [IsAbelianGalois K F] [Group G]

/-- **The image stays large on an abelian extension.** Let `F / K` be an abelian extension
contained in an extension `M / K`, which need not be normal. A perfect subgroup of the image of
`r : Gal(M/K) →* G` lies in the image of the restriction of `r` to `Gal(M/F)`: the commutator
subgroup of `Gal(M/K)` fixes `F`, and its image under `r` contains every perfect subgroup of the
image of `r`. -/
theorem MonoidHom.le_range_comp_restrictScalarsHom {r : Gal(M/K) →* G} {P : Subgroup G}
    [Group.IsPerfect P] (h : P ≤ r.range) :
    P ≤ (r.comp (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K))).range := by
  rw [MonoidHom.range_comp, AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom]
  exact (Group.IsPerfect.le_map_commutator h).trans
    (Subgroup.map_mono (Group.Abelianization.commutator_le_ker _))

/-- **The image stays large on an abelian extension, by inflation.** Let `M / K` be a normal
extension containing a normal extension `L` and an abelian extension `F` of `K`. A perfect subgroup
of the image of `r : Gal(L/K) →* G` lies in the image of the restriction of `r` to `F`, read on
`Gal(M/F)`. -/
theorem MonoidHom.le_range_comp_restrictNormalHom_comp_restrictScalarsHom [Normal K L] [Normal K M]
    {r : Gal(L/K) →* G} {P : Subgroup G} [Group.IsPerfect P] (h : P ≤ r.range) :
    P ≤ ((r.comp (AlgEquiv.restrictNormalHom L)).comp
      (AlgEquiv.restrictScalarsHom K : Gal(M/F) →* Gal(M/K))).range :=
  MonoidHom.le_range_comp_restrictScalarsHom <| by
    rwa [MonoidHom.range_comp_of_surjective _ _ (AlgEquiv.restrictNormalHom_surjective M)]

end Abelian

/-! ### Automorphisms of the trivial subextension -/

section Bot

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- An intermediate field equal to the base field has only the trivial automorphism, so every
restriction to it is trivial. -/
theorem IntermediateField.subsingleton_algEquiv_of_eq_bot {L : IntermediateField F E}
    (hL : L = ⊥) : Subsingleton Gal(L/F) := by
  refine ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (hL.le x.property)
  obtain rfl : algebraMap F L c = x := Subtype.ext hc
  rw [AlgEquiv.commutes, AlgEquiv.commutes]

end Bot
