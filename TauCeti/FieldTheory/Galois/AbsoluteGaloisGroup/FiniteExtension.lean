/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
public import TauCeti.FieldTheory.Galois.Quotient
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Galois.OpenSubgroup

/-!
# The absolute Galois group of a finite separable extension as an open subgroup

Let `L/K` be a finite separable extension and `σ : L →ₐ[K] Kˢ` a `K`-embedding of `L` into a
separable closure `Kˢ` of `K`. The automorphisms of `Kˢ` that fix `σ(L)` pointwise form an open
subgroup

```text
galoisSubgroup K L σ ≤ G_K = AbsoluteGaloisGroup K
```

of index `[L : K]`, and it is the absolute Galois group of `L`: the isomorphism of topological
groups `absoluteGaloisGroupEquivFixingSubgroup K L σ : G_L ≃ₜ* σ.fieldRange.fixingSubgroup` of
`TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension`, read at the open subgroup, is an
isomorphism `G_L ≃ₜ* galoisSubgroup K L σ` for the Krull topologies, which is what continuous
cohomology depends on.

The embedding is genuine data. Without one there is no homomorphism `G_L → G_K` induced by the
extension `L/K`, hence no realization of `G_L` as a subgroup of `G_K`, and two embeddings cut out
conjugate subgroups. Restriction, corestriction and the other subgroup-indexed operations of
Galois cohomology along `L/K` are the operations at `galoisSubgroup K L σ`, read through
`galoisSubgroupEquiv K L σ`, and their independence of `σ` is a statement about those operations
rather than about the subgroup. The index formula is what discharges the finite-index and
index-two hypotheses those operations carry.

Finiteness of `L/K` enters in three places: it makes the fixing subgroup open, so that it can be
packaged as the `OpenSubgroup` `galoisSubgroup K L σ`; it is the hypothesis of the finite-degree
index formula `galoisSubgroup_index`; and, through the packaging, it is carried by
`galoisSubgroupEquiv K L σ` and its application lemmas. The identification of separable closures
and the isomorphism of Galois groups themselves need no finiteness and live in the imported
module. Separability of `L/K` is a consequence of the existence of `σ` and is not assumed.

When `L/K` is normal, every automorphism of `Kˢ` preserves `σ(L)`, so restriction
`σ.restrictNormalHom : G_K →* Gal(L/K)` along `σ` is defined; it is surjective with kernel the
subgroup fixing `σ(L)`, and `quotientFixingSubgroupFieldRangeEquiv K L σ` is the induced
isomorphism `G_K ⧸ Gal(Kˢ/σ(L)) ≃* Gal(L/K)`. This part uses normality but not finiteness. When
`L/K` is both finite and normal, the subgroup fixing `σ(L)` is packaged as the open normal subgroup
`galoisOpenNormalSubgroup K L σ`, the level of `L` among the finite quotients of `G_K`. When
`L/K` is finite Galois, all embeddings have the same image, the normal closure of `L` in `Kˢ`, and
`fixingOpenNormalSubgroup K L` is this subgroup with no embedding chosen.

## Main definitions

* `TauCeti.galoisSubgroup K L σ`: the open subgroup of `G_K` fixing `σ(L)` pointwise, for a
  finite `L/K`.
* `TauCeti.galoisSubgroupEquiv K L σ`: the isomorphism of topological groups
  `G_L ≃ₜ* galoisSubgroup K L σ`.
* `TauCeti.quotientFixingSubgroupFieldRangeEquiv K L σ`: for a normal `L/K`, the isomorphism
  `G_K ⧸ Gal(Kˢ/σ(L)) ≃* Gal(L/K)` induced by restriction `σ.restrictNormalHom`.
* `TauCeti.galoisOpenNormalSubgroup K L σ`: for a finite normal `L/K`, the subgroup fixing
  `σ(L)` as an open normal subgroup of `G_K`; for such `L/K`, `galoisSubgroup K L σ` is normal
  (`TauCeti.normal_galoisSubgroup`).
* `TauCeti.quotientGaloisSubgroupEquiv K L σ`: for a finite normal `L/K`, the isomorphism of
  topological groups `G_K ⧸ galoisSubgroup K L σ ≃ₜ* Gal(L/K)`.
* `TauCeti.fixingOpenNormalSubgroup K L`: for a finite `L/K`, the open normal subgroup of `G_K`
  fixing the normal closure of `L` in `Kˢ`, with no embedding chosen; isomorphic extensions give
  the same subgroup (`AlgEquiv.fixingOpenNormalSubgroup_eq`), and for `M/L` separable the
  subgroup of `M` lies in that of `L` (`TauCeti.fixingOpenNormalSubgroup_le_of_isScalarTower`).
* `TauCeti.absoluteGaloisGroupExtend K L σ`: the injective continuous homomorphism
  `Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K` between Mathlib's absolute Galois
  groups, `galoisSubgroupEquiv K L σ` followed by the inclusion of `galoisSubgroup K L σ`;
  `TauCeti.continuousAbsoluteGaloisGroupExtend K L σ` bundles it as `G_L →ₜ* G_K`.
* `TauCeti.absoluteGaloisGroupExtendEquiv K L σ hU`: for a subgroup `U` of
  `Field.absoluteGaloisGroup K` that is the image of `absoluteGaloisGroupExtend K L σ`, the
  isomorphism of topological groups `Field.absoluteGaloisGroup L ≃ₜ* U`.
* `TauCeti.absoluteGaloisGroupRestrictSubgroupEquiv K L σ hU`: for such a `U`, the restriction
  isomorphism `U ≃ₜ* Gal(Kˢ/σ(L))` onto the subgroup of Tau Ceti's `G_K` fixing `σ(L)`.
* `TauCeti.absoluteGaloisGroupExtendQuotientEquiv K L σ hU`: for such a `U` and a finite normal
  `L/K`, the isomorphism `Field.absoluteGaloisGroup K ⧸ U ≃* Gal(L/K)`.

## Main results

* `TauCeti.exists_le_hasEnoughRootsOfUnity`: below every open subgroup, there is an open subgroup
  whose fixed field contains the `p`-th roots of unity when `p` is nonzero in the base field.

* `TauCeti.mem_galoisSubgroup_iff_apply_eq_of_adjoin_eq_top`,
  `TauCeti.mem_galoisSubgroup_iff_apply_eq_of_finrank_eq_two`: when `x` generates `L`, for instance
  any `x ∉ K` in a quadratic `L`, membership in `galoisSubgroup K L σ` is fixing `σ x`.
* `TauCeti.galoisSubgroup_index`: the index of `galoisSubgroup K L σ` in `G_K` is `[L : K]`, so
  the subgroup fixing `σ(L)` has finite index
  (`TauCeti.finiteIndex_fixingSubgroup_fieldRange`, `TauCeti.finiteIndex_galoisSubgroup`).
* `TauCeti.galoisSubgroupEquiv_apply_separableClosureRingEquiv`: the isomorphism intertwines the
  actions of `G_L` on `Lˢ` and of `G_K` on `Kˢ` through `separableClosureRingEquiv K L σ`.
* `TauCeti.absoluteGaloisGroupExtend_apply_separableClosureRingEquiv`: the embedding of Mathlib's
  absolute Galois groups intertwines the actions on the identified separable closures.
* `TauCeti.mem_range_absoluteGaloisGroupExtend_iff`,
  `TauCeti.isOpen_range_absoluteGaloisGroupExtend`,
  `TauCeti.index_range_absoluteGaloisGroupExtend`: the image of `G_L` in Mathlib's `G_K` is the
  open subgroup `galoisSubgroup K L σ`, of index `[L : K]`, in particular of finite index
  (`TauCeti.finiteIndex_range_absoluteGaloisGroupExtend`); its image under the restriction
  isomorphism is the subgroup fixing `σ(L)` (`TauCeti.map_range_absoluteGaloisGroupExtend`).
* `TauCeti.range_absoluteGaloisGroupExtend_eq_fixingSubgroup`: for a finite intermediate field `M`
  of `Kᵃˡᵍ/K` embedded into `Kˢ` by the inclusion, the image of `G_M` in `G_K` is
  `M.fixingSubgroup`; `IntermediateField.coe_absoluteGaloisGroupEquivFixingSubgroup_apply`: for
  such `M` separable, the isomorphism `G_M ≃ₜ* M.fixingSubgroup` followed by the inclusion is
  `absoluteGaloisGroupExtend`.
* `TauCeti.quotientFixingSubgroupFieldRangeEquiv_mk`,
  `TauCeti.quotientGaloisSubgroupEquiv_mk`,
  `TauCeti.absoluteGaloisGroupExtendQuotientEquiv_mk`: the three quotient isomorphisms send the
  class of `g` to its restriction along `σ`.
* `TauCeti.toSubgroup_eq_fixingSubgroup_of_fixedField_eq`: an open subgroup of `G_K` is the
  subgroup fixing its fixed field, which is finite over `K`
  (`TauCeti.finiteDimensional_fixedField_toSubgroup`); `TauCeti.fixedField_toSubgroup_top`: the
  fixed field of `G_K` is `K`.
* `TauCeti.prod_restrictNormal_out`: if the fixed field `E` of an open subgroup `U` is normal over
  `K`, then a product over `G_K ⧸ U` of a function of the restricted coset representatives is the
  product over `Gal(E/K)`.
* `TauCeti.exists_galoisOpenNormalSubgroup_eq`: every open normal subgroup of `G_K` is
  `galoisOpenNormalSubgroup K E E.val` for a finite Galois intermediate field `E` of `Kˢ/K`.
* `AlgHom.isOpenEmbedding_absoluteGaloisGroupMap`, `AlgHom.index_range_absoluteGaloisGroupMap`: for
  a finite extension `L/K`, separable or not, the map `G_L → G_K` along an embedding `Kˢ → Lˢ` is an
  open embedding whose image has index the separable degree of `L/K`.
* `TauCeti.fixingOpenNormalSubgroup_eq_galoisOpenNormalSubgroup`: for a finite Galois `L/K`,
  `fixingOpenNormalSubgroup K L` is `galoisOpenNormalSubgroup K L σ` for every embedding `σ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I §5 for
  restriction and corestriction along a finite extension, and Ch. VI §1 for the absolute Galois
  group at the separable closure.
-/

public section

noncomputable section

namespace TauCeti

open IntermediateField

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K) [FiniteDimensional K L]

/-! ### The open subgroup -/

/-- **The open subgroup of `G_K` cut out by a `K`-embedding of `L` into `Kˢ`**: the automorphisms
of `Kˢ` fixing `σ(L)` pointwise. It is open because `L/K` is finite, and `galoisSubgroupEquiv`
identifies it with the absolute Galois group of `L`. -/
def galoisSubgroup : OpenSubgroup (AbsoluteGaloisGroup K) where
  toSubgroup := σ.fieldRange.fixingSubgroup
  isOpen' :=
    haveI : FiniteDimensional K σ.fieldRange := σ.toLinearMap.finiteDimensional_range
    σ.fieldRange.fixingSubgroup_isOpen

/-- The subgroup underlying `galoisSubgroup K L σ` is the fixing subgroup of the image of `σ`. -/
@[simp]
theorem galoisSubgroup_toSubgroup :
    (galoisSubgroup K L σ).toSubgroup = σ.fieldRange.fixingSubgroup :=
  (rfl)

/-- An automorphism of `Kˢ` lies in `galoisSubgroup K L σ` exactly when it fixes `σ x` for every
`x : L`. -/
@[simp]
theorem mem_galoisSubgroup_iff {g : AbsoluteGaloisGroup K} :
    g ∈ galoisSubgroup K L σ ↔ ∀ x : L, g (σ x) = σ x := by
  rw [← OpenSubgroup.mem_toSubgroup, galoisSubgroup_toSubgroup,
    IntermediateField.mem_fixingSubgroup_iff]
  simp

/-- If `x` generates `L` as a `K`-algebra, an automorphism of `Kˢ` lies in
`galoisSubgroup K L σ` exactly when it fixes `σ x`. -/
theorem mem_galoisSubgroup_iff_apply_eq_of_adjoin_eq_top {x : L}
    (hx : Algebra.adjoin K {x} = ⊤) {g : AbsoluteGaloisGroup K} :
    g ∈ galoisSubgroup K L σ ↔ g (σ x) = σ x := by
  refine ⟨fun hg => (mem_galoisSubgroup_iff K L σ).1 hg x, fun hg => ?_⟩
  have h : (g : SeparableClosure K →ₐ[K] SeparableClosure K).comp σ = σ :=
    AlgHom.ext_of_adjoin_eq_top hx (Set.eqOn_singleton.2 hg)
  exact (mem_galoisSubgroup_iff K L σ).2 fun y => DFunLike.congr_fun h y

/-- **In a quadratic extension `L/K`**, an automorphism of `Kˢ` lies in `galoisSubgroup K L σ`
exactly when it fixes `σ x`, for any `x ∈ L` not in `K`: such an `x` generates `L`. -/
theorem mem_galoisSubgroup_iff_apply_eq_of_finrank_eq_two (hdeg : Module.finrank K L = 2) {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) {g : AbsoluteGaloisGroup K} :
    g ∈ galoisSubgroup K L σ ↔ g (σ x) = σ x :=
  mem_galoisSubgroup_iff_apply_eq_of_adjoin_eq_top K L σ <|
    ((Subalgebra.isSimpleOrder_of_finrank hdeg).eq_bot_or_eq_top _).resolve_left fun h =>
      hx (Algebra.mem_bot.1 (h ▸ Algebra.self_mem_adjoin_singleton K x))

/-- **The index of `galoisSubgroup K L σ` is the degree `[L : K]`.** -/
theorem galoisSubgroup_index : (galoisSubgroup K L σ).toSubgroup.index = Module.finrank K L := by
  rw [galoisSubgroup_toSubgroup, ← finrank_eq_fixingSubgroup_index]
  exact (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finrank_eq.symm

/-- **The subgroup of `G_K` fixing `σ(L)` has finite index**, namely `[L : K]`. This is what
discharges the finite-index hypothesis of corestriction and of the other operations of Galois
cohomology indexed by a subgroup of `G_K`. -/
instance finiteIndex_fixingSubgroup_fieldRange :
    (σ.fieldRange.fixingSubgroup : Subgroup (AbsoluteGaloisGroup K)).FiniteIndex :=
  ⟨by rw [← galoisSubgroup_toSubgroup, galoisSubgroup_index]; exact Module.finrank_pos.ne'⟩

/-- **`galoisSubgroup K L σ` has finite index**, namely `[L : K]`: the instance
`finiteIndex_fixingSubgroup_fieldRange` read through `galoisSubgroup_toSubgroup`. -/
instance finiteIndex_galoisSubgroup : (galoisSubgroup K L σ).toSubgroup.FiniteIndex :=
  inferInstanceAs (σ.fieldRange.fixingSubgroup : Subgroup (AbsoluteGaloisGroup K)).FiniteIndex

/-- **The subgroup of `G_K` fixing `σ(L)` is open**, `galoisSubgroup K L σ` read as a plain
subgroup. -/
theorem isOpen_fixingSubgroup_fieldRange :
    IsOpen (σ.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup K)) :=
  galoisSubgroup_toSubgroup K L σ ▸ (galoisSubgroup K L σ).isOpen

/-- `galoisSubgroup K L σ` is all of `G_K` exactly when `L/K` is trivial, that is `[L : K] = 1`. -/
theorem galoisSubgroup_eq_top_iff : galoisSubgroup K L σ = ⊤ ↔ Module.finrank K L = 1 := by
  rw [← galoisSubgroup_index, Subgroup.index_eq_one, ← OpenSubgroup.toSubgroup_top,
    OpenSubgroup.toSubgroup_injective.eq_iff]

/-! ### The isomorphism with the absolute Galois group of `L` -/

/-- **The absolute Galois group of `L` is the open subgroup of `G_K` cut out by `σ`**, as
topological groups: conjugation by the identification `separableClosureRingEquiv K L σ` of separable
closures is an isomorphism `G_L ≃ₜ* galoisSubgroup K L σ` for the Krull topologies. It is
`absoluteGaloisGroupEquivFixingSubgroup K L σ` read at the open subgroup. -/
def galoisSubgroupEquiv : AbsoluteGaloisGroup L ≃ₜ* ↥(galoisSubgroup K L σ).toSubgroup :=
  absoluteGaloisGroupEquivFixingSubgroup K L σ

/-- `galoisSubgroupEquiv K L σ` conjugates by the identification of separable closures. -/
@[simp]
theorem galoisSubgroupEquiv_apply (g : AbsoluteGaloisGroup L) (y : SeparableClosure K) :
    (galoisSubgroupEquiv K L σ g : AbsoluteGaloisGroup K) y =
      separableClosureRingEquiv K L σ (g ((separableClosureRingEquiv K L σ).symm y)) :=
  absoluteGaloisGroupEquivFixingSubgroup_apply K L σ g y

/-- **The isomorphism intertwines the Galois actions**: the image of `g : G_L` acts on
`e x ∈ Kˢ` as `g` acts on `x ∈ Lˢ`, where `e = separableClosureRingEquiv K L σ`. -/
theorem galoisSubgroupEquiv_apply_separableClosureRingEquiv (g : AbsoluteGaloisGroup L)
    (x : SeparableClosure L) :
    (galoisSubgroupEquiv K L σ g : AbsoluteGaloisGroup K) (separableClosureRingEquiv K L σ x) =
      separableClosureRingEquiv K L σ (g x) := by
  rw [galoisSubgroupEquiv_apply, RingEquiv.symm_apply_apply]

/-- The inverse of `galoisSubgroupEquiv K L σ` conjugates back by the identification of separable
closures. -/
@[simp]
theorem galoisSubgroupEquiv_symm_apply (h : ↥(galoisSubgroup K L σ).toSubgroup)
    (x : SeparableClosure L) :
    (galoisSubgroupEquiv K L σ).symm h x =
      (separableClosureRingEquiv K L σ).symm
        ((h : AbsoluteGaloisGroup K) (separableClosureRingEquiv K L σ x)) :=
  absoluteGaloisGroupEquivFixingSubgroup_symm_apply K L σ h x

/-! ### The embedding of Mathlib's absolute Galois groups -/

/-- **The absolute Galois group of a finite extension inside that of `K`**, along a `K`-embedding
`σ : L →ₐ[K] Kˢ`: identify `G_L` with the open subgroup of `G_K` fixing `σ(L)`, and include that
subgroup in `G_K`. The two absolute Galois groups use Mathlib's algebraic closures, while the
subgroup identification uses Tau Ceti's separable closures; `absoluteGaloisGroupRestrictEquiv`
transports between the two models. -/
def absoluteGaloisGroupExtend : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K :=
  (absoluteGaloisGroupRestrictEquiv K).symm.toMulEquiv.toMonoidHom.comp
    ((galoisSubgroup K L σ).toSubgroup.subtype.comp
      ((galoisSubgroupEquiv K L σ).toMulEquiv.toMonoidHom.comp
        (absoluteGaloisGroupRestrictEquiv L).toMulEquiv.toMonoidHom))

/-- Reading `absoluteGaloisGroupExtend` on separable closures gives the inclusion of the open
subgroup identified with `G_L`. -/
@[simp]
theorem absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend
    (τ : Field.absoluteGaloisGroup L) :
    absoluteGaloisGroupRestrictEquiv K (absoluteGaloisGroupExtend K L σ τ) =
      (galoisSubgroupEquiv K L σ (absoluteGaloisGroupRestrictEquiv L τ) :
        AbsoluteGaloisGroup K) :=
  (absoluteGaloisGroupRestrictEquiv K).apply_symm_apply _

/-- The embedding of absolute Galois groups intertwines the actions on the identified separable
closures. -/
theorem absoluteGaloisGroupExtend_apply_separableClosureRingEquiv
    (τ : Field.absoluteGaloisGroup L) (x : SeparableClosure L) :
    absoluteGaloisGroupRestrictEquiv K (absoluteGaloisGroupExtend K L σ τ)
        (separableClosureRingEquiv K L σ x) =
      separableClosureRingEquiv K L σ (absoluteGaloisGroupRestrictEquiv L τ x) := by
  rw [absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend]
  exact galoisSubgroupEquiv_apply_separableClosureRingEquiv K L σ _ x

/-- On the image of a separable element in the algebraic closure, the extended automorphism
acts by transporting the original action along the identification of separable closures. -/
theorem absoluteGaloisGroupExtend_apply_coe_separableClosureRingEquiv
    (τ : Field.absoluteGaloisGroup L) (z : SeparableClosure L) :
    DFunLike.coe (F := Gal(AlgebraicClosure K/K)) (absoluteGaloisGroupExtend K L σ τ)
        (separableClosureRingEquiv K L σ z : AlgebraicClosure K) =
      (separableClosureRingEquiv K L σ (absoluteGaloisGroupRestrictEquiv L τ z) :
        AlgebraicClosure K) :=
  (coe_absoluteGaloisGroupRestrictEquiv_apply K _ (separableClosureRingEquiv K L σ z)).symm.trans
    (congrArg Subtype.val (absoluteGaloisGroupExtend_apply_separableClosureRingEquiv K L σ τ z))

/-- The embedding `G_L → G_K` induced by an embedding of a finite extension is continuous. -/
theorem continuous_absoluteGaloisGroupExtend : Continuous (absoluteGaloisGroupExtend K L σ) :=
  (absoluteGaloisGroupRestrictEquiv K).symm.continuous_toFun.comp <|
    continuous_subtypeVal.comp <|
      (galoisSubgroupEquiv K L σ).continuous_toFun.comp
        (absoluteGaloisGroupRestrictEquiv L).continuous_toFun

/-- **The absolute Galois group of a finite extension inside that of `K`**, as a continuous
homomorphism `G_L →ₜ* G_K` along a `K`-embedding `σ : L →ₐ[K] Kˢ`
(`TauCeti.absoluteGaloisGroupExtend`). -/
def continuousAbsoluteGaloisGroupExtend :
    Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K :=
  ⟨absoluteGaloisGroupExtend K L σ, continuous_absoluteGaloisGroupExtend K L σ⟩

/-- `continuousAbsoluteGaloisGroupExtend` is `absoluteGaloisGroupExtend`. -/
@[simp]
theorem continuousAbsoluteGaloisGroupExtend_apply (τ : Field.absoluteGaloisGroup L) :
    continuousAbsoluteGaloisGroupExtend K L σ τ = absoluteGaloisGroupExtend K L σ τ :=
  (rfl)

/-- `continuousAbsoluteGaloisGroupExtend`, as a homomorphism, is `absoluteGaloisGroupExtend`. -/
@[simp]
theorem coe_continuousAbsoluteGaloisGroupExtend :
    (continuousAbsoluteGaloisGroupExtend K L σ :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) =
      absoluteGaloisGroupExtend K L σ :=
  (rfl)

/-- The map `G_L → G_K` induced by an embedding of a finite extension is injective. -/
theorem injective_absoluteGaloisGroupExtend :
    Function.Injective (absoluteGaloisGroupExtend K L σ) :=
  (absoluteGaloisGroupRestrictEquiv K).symm.injective.comp <|
    Subtype.val_injective.comp <|
      (galoisSubgroupEquiv K L σ).injective.comp
        (absoluteGaloisGroupRestrictEquiv L).injective

/-- **The image of `G_L` in `G_K`** is the open subgroup `galoisSubgroup K L σ` fixing `σ(L)`,
read in Mathlib's absolute Galois group through `absoluteGaloisGroupRestrictEquiv K`. -/
theorem mem_range_absoluteGaloisGroupExtend_iff {g : Field.absoluteGaloisGroup K} :
    g ∈ (absoluteGaloisGroupExtend K L σ).range ↔
      absoluteGaloisGroupRestrictEquiv K g ∈ galoisSubgroup K L σ := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨τ, rfl⟩
    rw [absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend]
    exact (galoisSubgroupEquiv K L σ _).property
  · refine ⟨(absoluteGaloisGroupRestrictEquiv L).symm
      ((galoisSubgroupEquiv K L σ).symm ⟨absoluteGaloisGroupRestrictEquiv K g, hg⟩),
      (absoluteGaloisGroupRestrictEquiv K).injective ?_⟩
    rw [absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend,
      ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The image of `G_L` in `G_K` is open. -/
theorem isOpen_range_absoluteGaloisGroupExtend :
    IsOpen ((absoluteGaloisGroupExtend K L σ).range : Set (Field.absoluteGaloisGroup K)) := by
  have h : ((absoluteGaloisGroupExtend K L σ).range : Set (Field.absoluteGaloisGroup K)) =
      absoluteGaloisGroupRestrictEquiv K ⁻¹' (galoisSubgroup K L σ : Set (AbsoluteGaloisGroup K)) :=
    Set.ext fun _ ↦ mem_range_absoluteGaloisGroupExtend_iff K L σ
  rw [h]
  exact (galoisSubgroup K L σ).isOpen.preimage (absoluteGaloisGroupRestrictEquiv K).continuous

/-- **The image of `G_L` in `G_K` has index `[L : K]`.** -/
theorem index_range_absoluteGaloisGroupExtend :
    (absoluteGaloisGroupExtend K L σ).range.index = Module.finrank K L := by
  have h : (absoluteGaloisGroupExtend K L σ).range =
      (galoisSubgroup K L σ).toSubgroup.comap
        (absoluteGaloisGroupRestrictEquiv K).toMulEquiv.toMonoidHom :=
    Subgroup.ext fun _ ↦ mem_range_absoluteGaloisGroupExtend_iff K L σ
  rw [h, Subgroup.index_comap_of_surjective _ (absoluteGaloisGroupRestrictEquiv K).surjective,
    galoisSubgroup_index]

/-- **The image of `G_L` in `G_K` has finite index**; the index is `[L : K]` by
`TauCeti.index_range_absoluteGaloisGroupExtend`. -/
instance finiteIndex_range_absoluteGaloisGroupExtend :
    (absoluteGaloisGroupExtend K L σ).range.FiniteIndex :=
  ⟨by rw [index_range_absoluteGaloisGroupExtend]; exact Module.finrank_pos.ne'⟩

/-- **`G_L` as a subgroup of `G_K`.** The embedding `absoluteGaloisGroupExtend K L σ` is an
isomorphism of topological groups onto any subgroup `U` of `G_K` that is its image: it is a
continuous injection from a compact group to a Hausdorff one. -/
def absoluteGaloisGroupExtendEquiv {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : (absoluteGaloisGroupExtend K L σ).range = U) : Field.absoluteGaloisGroup L ≃ₜ* U :=
  haveI : T2Space (Field.absoluteGaloisGroup K) := krullTopology_t2
  let f := continuousAbsoluteGaloisGroupExtend K L σ
  have hf : (f : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range = U := by
    rw [coe_continuousAbsoluteGaloisGroupExtend, hU]
  hf ▸ f.equivRangeOfIsEmbedding ((continuous_absoluteGaloisGroupExtend K L σ).isClosedEmbedding
    (injective_absoluteGaloisGroupExtend K L σ)).isEmbedding

/-- `absoluteGaloisGroupExtendEquiv` is `absoluteGaloisGroupExtend` with its codomain restricted
to the image. -/
@[simp]
theorem coe_absoluteGaloisGroupExtendEquiv_apply {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : (absoluteGaloisGroupExtend K L σ).range = U) (g : Field.absoluteGaloisGroup L) :
    (absoluteGaloisGroupExtendEquiv K L σ hU g : Field.absoluteGaloisGroup K) =
      absoluteGaloisGroupExtend K L σ g := by
  subst hU
  unfold absoluteGaloisGroupExtendEquiv
  exact congrArg Subtype.val (ContinuousMonoidHom.equivRangeOfIsEmbedding_apply _ _ g)

/-- **The image of `G_L` in Tau Ceti's model of `G_K` is the subgroup fixing `σ(L)`**: the
restriction isomorphism `absoluteGaloisGroupRestrictEquiv K` carries the image of
`absoluteGaloisGroupExtend K L σ` onto `galoisSubgroup K L σ`. -/
theorem map_range_absoluteGaloisGroupExtend :
    (absoluteGaloisGroupExtend K L σ).range.map (absoluteGaloisGroupRestrictEquiv K :
      Field.absoluteGaloisGroup K →* AbsoluteGaloisGroup K) = σ.fieldRange.fixingSubgroup := by
  ext h
  rw [Subgroup.mem_map]
  refine ⟨fun ⟨g, hg, hgh⟩ ↦ hgh ▸ (mem_range_absoluteGaloisGroupExtend_iff K L σ).1 hg,
    fun hh ↦ ⟨(absoluteGaloisGroupRestrictEquiv K).symm h,
      (mem_range_absoluteGaloisGroupExtend_iff K L σ).2 ?_,
      (absoluteGaloisGroupRestrictEquiv K).apply_symm_apply h⟩⟩
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact hh

/-- **`G_L` in the two models of `G_K`**: if `U` is the image of `G_L` in `G_K` along `σ`, the
restriction isomorphism `absoluteGaloisGroupRestrictEquiv K` carries `U` onto the subgroup of
`Gal(Kˢ/K)` fixing `σ(L)`, as topological groups. -/
def absoluteGaloisGroupRestrictSubgroupEquiv {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : (absoluteGaloisGroupExtend K L σ).range = U) : U ≃ₜ* σ.fieldRange.fixingSubgroup :=
  (absoluteGaloisGroupRestrictEquiv K).ofSubgroups U _
    (hU ▸ map_range_absoluteGaloisGroupExtend K L σ)

/-- `absoluteGaloisGroupRestrictSubgroupEquiv` is the restriction isomorphism
`absoluteGaloisGroupRestrictEquiv K`. -/
@[simp]
theorem coe_absoluteGaloisGroupRestrictSubgroupEquiv_apply
    {U : Subgroup (Field.absoluteGaloisGroup K)} (hU : (absoluteGaloisGroupExtend K L σ).range = U)
    (g : U) :
    (absoluteGaloisGroupRestrictSubgroupEquiv K L σ hU g : AbsoluteGaloisGroup K) =
      absoluteGaloisGroupRestrictEquiv K g :=
  ContinuousMulEquiv.coe_ofSubgroups_apply _ _ _

variable {K} in
/-- **The image of `G_M` in `G_K` is the fixing subgroup of `M`**, for a finite subextension `M`
of `Kᵃˡᵍ/K` embedded into `SeparableClosure K` by a map `σ` that is the inclusion on elements. -/
theorem range_absoluteGaloisGroupExtend_eq_fixingSubgroup
    (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M]
    (σ : M →ₐ[K] SeparableClosure K) (hσ : ∀ x : M, (σ x : AlgebraicClosure K) = x) :
    (absoluteGaloisGroupExtend K M σ).range = M.fixingSubgroup := by
  ext g
  refine (mem_range_absoluteGaloisGroupExtend_iff K M σ).trans <|
    (mem_galoisSubgroup_iff K M σ).trans <| Iff.trans ?_ (mem_fixingSubgroup_iff M g).symm
  rw [Subtype.forall]
  refine forall₂_congr fun x hx ↦ Subtype.ext_iff.trans (Eq.congr ?_ (hσ ⟨x, hx⟩))
  exact (coe_absoluteGaloisGroupRestrictEquiv_apply K g _).trans
    (congrArg (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) g) (hσ ⟨x, hx⟩))

variable {K} in
/-- **The isomorphism `G_M ≃ₜ* M.fixingSubgroup` followed by the inclusion is
`absoluteGaloisGroupExtend`** along the inclusion of the finite separable `M` into
`SeparableClosure K`. -/
theorem _root_.IntermediateField.coe_absoluteGaloisGroupEquivFixingSubgroup_apply
    (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M]
    [Algebra.IsSeparable K M] (g : Field.absoluteGaloisGroup M) :
    (M.absoluteGaloisGroupEquivFixingSubgroup g : Gal(AlgebraicClosure K/K)) =
      absoluteGaloisGroupExtend K M
        (inclusion (le_separableClosure K (AlgebraicClosure K) M)) g := by
  refine (absoluteGaloisGroupRestrictEquiv K).injective (AlgEquiv.ext fun y ↦ Subtype.ext ?_)
  rw [absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend, galoisSubgroupEquiv_apply,
    coe_absoluteGaloisGroupRestrictEquiv_apply]
  exact M.absoluteGaloisGroupEquivFixingSubgroup_apply g y

/-! ### Normal extensions: the quotient by the open subgroup -/

section Normal

variable [Normal K L]

omit [FiniteDimensional K L] in
/-- **The Galois group of a normal extension `L` embedded by `σ` is the quotient of `G_K` by the
subgroup fixing `σ(L)`**: `TauCeti.quotientFixingSubgroupEquiv` for the intermediate field `σ(L)`,
read on `L` through `σ`. It sends the class of `g` to its restriction `σ.restrictNormalHom g`
along `σ` (`quotientFixingSubgroupFieldRangeEquiv_mk`). -/
def quotientFixingSubgroupFieldRangeEquiv :
    AbsoluteGaloisGroup K ⧸ σ.fieldRange.fixingSubgroup ≃* Gal(L/K) :=
  (quotientFixingSubgroupEquiv K (SeparableClosure K) σ.fieldRange).toMulEquiv.trans
    (AlgEquiv.autCongr σ.equivFieldRange).symm

omit [FiniteDimensional K L] in
/-- The isomorphism `quotientFixingSubgroupFieldRangeEquiv` sends the class of `g` to its
restriction `σ.restrictNormalHom g`. -/
@[simp]
theorem quotientFixingSubgroupFieldRangeEquiv_mk (g : AbsoluteGaloisGroup K) :
    quotientFixingSubgroupFieldRangeEquiv K L σ g = σ.restrictNormalHom g := by
  rw [quotientFixingSubgroupFieldRangeEquiv, MulEquiv.trans_apply, AlgEquiv.autCongr_symm,
    σ.restrictNormalHom_eq_autCongr_comp]
  exact congrArg σ.equivFieldRange.symm.autCongr (quotientFixingSubgroupEquiv_mk g)

end Normal

/-! ### Finite normal extensions: the open normal subgroup -/

section OpenNormal

variable [Normal K L]

/-- **The level of a finite normal extension**: the subgroup `Gal(Kˢ/σ(L))` of automorphisms of
`Kˢ` fixing `σ(L)`, an open normal subgroup of `Gal(Kˢ/K)` because `L/K` is finite and normal.
Its underlying subgroup is the fixing subgroup of `σ(L)` by definition, so the quotient by it is
the domain of `quotientFixingSubgroupFieldRangeEquiv K L σ`. -/
@[expose] def galoisOpenNormalSubgroup : OpenNormalSubgroup (AbsoluteGaloisGroup K) where
  toSubgroup := σ.fieldRange.fixingSubgroup
  isOpen' := isOpen_fixingSubgroup_fieldRange K L σ
  isNormal' := inferInstance

/-- The subgroup underlying `galoisOpenNormalSubgroup K L σ` is the fixing subgroup of `σ(L)`. -/
@[simp]
theorem galoisOpenNormalSubgroup_toSubgroup :
    (galoisOpenNormalSubgroup K L σ).toSubgroup = σ.fieldRange.fixingSubgroup :=
  (rfl)

/-- **For a finite normal extension `L/K`, `galoisSubgroup K L σ` is normal in `G_K`**: its
underlying subgroup is the fixing subgroup of the normal intermediate field `σ(L)`. -/
instance normal_galoisSubgroup : (galoisSubgroup K L σ).toSubgroup.Normal :=
  inferInstanceAs (σ.fieldRange.fixingSubgroup : Subgroup (AbsoluteGaloisGroup K)).Normal

/-- The quotient by the open subgroup fixing a finite normal extension, identified
topologically with its finite Galois group. -/
noncomputable def quotientGaloisSubgroupEquiv :
    AbsoluteGaloisGroup K ⧸ (galoisSubgroup K L σ).toSubgroup ≃ₜ* Gal(L/K) :=
  .mk ((QuotientGroup.quotientMulEquivOfEq (galoisSubgroup_toSubgroup K L σ)).trans
      (quotientFixingSubgroupFieldRangeEquiv K L σ))
    (have := QuotientGroup.discreteTopology (galoisSubgroup K L σ).isOpen
     continuous_of_discreteTopology)
    continuous_of_discreteTopology

/-- The quotient identification sends the class of an absolute Galois automorphism to its
restriction along the chosen embedding of the finite extension. -/
@[simp]
theorem quotientGaloisSubgroupEquiv_mk (g : AbsoluteGaloisGroup K) :
    quotientGaloisSubgroupEquiv K L σ g = σ.restrictNormalHom g := by
  simp [quotientGaloisSubgroupEquiv, quotientFixingSubgroupFieldRangeEquiv_mk]

/-- **The finite Galois quotient of `G_K` cut out by a finite normal extension**: if the image of
`G_L` in `G_K = Field.absoluteGaloisGroup K` along `σ` is the normal subgroup `U`, then
`G_K ⧸ U ≃* Gal(L/K)`, sending the class of `g` to the restriction along `σ` of its action on
`Kˢ` (`absoluteGaloisGroupExtendQuotientEquiv_mk`). It is `quotientFixingSubgroupFieldRangeEquiv`
read in Mathlib's model of `G_K`; for an intermediate field of the algebraic closure itself, the
corresponding isomorphism is `TauCeti.absoluteGaloisGroupQuotientEquiv`. -/
def absoluteGaloisGroupExtendQuotientEquiv {U : Subgroup (Field.absoluteGaloisGroup K)} [U.Normal]
    (hU : (absoluteGaloisGroupExtend K L σ).range = U) :
    Field.absoluteGaloisGroup K ⧸ U ≃* Gal(L/K) :=
  ((absoluteGaloisGroupRestrictEquiv K).quotientCongr U σ.fieldRange.fixingSubgroup
    (hU ▸ map_range_absoluteGaloisGroupExtend K L σ)).toMulEquiv.trans
    (quotientFixingSubgroupFieldRangeEquiv K L σ)

/-- `absoluteGaloisGroupExtendQuotientEquiv` sends the class of `g` to the restriction along `σ`
of `g` read on the separable closure. -/
@[simp]
theorem absoluteGaloisGroupExtendQuotientEquiv_mk {U : Subgroup (Field.absoluteGaloisGroup K)}
    [U.Normal] (hU : (absoluteGaloisGroupExtend K L σ).range = U)
    (g : Field.absoluteGaloisGroup K) :
    absoluteGaloisGroupExtendQuotientEquiv K L σ hU g =
      σ.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K g) := by
  rw [absoluteGaloisGroupExtendQuotientEquiv, MulEquiv.trans_apply]
  exact (congrArg _ (ContinuousMulEquiv.quotientCongr_mk _ _ _ _ g)).trans
    (quotientFixingSubgroupFieldRangeEquiv_mk K L σ _)

end OpenNormal

/-! ### Open subgroups and their fixed fields -/

variable {K} in
/-- **An open subgroup of `G_K` is the subgroup fixing its fixed field**: if the fixed field of
`U` is the intermediate field `E` of `Kˢ/K`, then `U` is the subgroup of `G_K` fixing `E`. -/
theorem toSubgroup_eq_fixingSubgroup_of_fixedField_eq {U : OpenSubgroup (AbsoluteGaloisGroup K)}
    {E : IntermediateField K (SeparableClosure K)} (hU : fixedField U.toSubgroup = E) :
    U.toSubgroup = E.fixingSubgroup := by
  rw [← hU]
  exact (InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩).symm

variable {K} in
/-- **The fixed field of an open subgroup of `G_K` is a finite extension of `K`**: the subgroup
fixing it is the open subgroup itself. -/
instance finiteDimensional_fixedField_toSubgroup (U : OpenSubgroup (AbsoluteGaloisGroup K)) :
    FiniteDimensional K (fixedField U.toSubgroup) :=
  IntermediateField.finiteDimensional_fixedField_of_isOpen U.isOpen

variable {K} in
/-- Below every open subgroup `W` of `G_K` lies an open subgroup whose fixed field contains the
`p`-th roots of unity: the subgroup fixing `F(ζ_p)`, for `F` the fixed field of `W`. -/
theorem exists_le_hasEnoughRootsOfUnity (p : ℕ) [NeZero (p : K)]
    (W : OpenSubgroup (AbsoluteGaloisGroup K)) :
    ∃ (W' : OpenSubgroup (AbsoluteGaloisGroup K)) (E : IntermediateField K (SeparableClosure K)),
      W' ≤ W ∧ fixedField W'.toSubgroup = E ∧ FiniteDimensional K E ∧
        HasEnoughRootsOfUnity E p := by
  have : NeZero p := ⟨by
    intro hp
    exact NeZero.ne (p : K) (by simp only [hp, Nat.cast_zero])⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) p
  have : FiniteDimensional K K⟮ζ⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  let E := fixedField W.toSubgroup ⊔ K⟮ζ⟯
  refine ⟨⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩, E, ?_,
    InfiniteGalois.fixedField_fixingSubgroup E, inferInstance, ?_⟩
  · exact OpenSubgroup.toSubgroup_le.1 <|
      (IntermediateField.fixingSubgroup_antitone le_sup_left).trans
        (toSubgroup_eq_fixingSubgroup_of_fixedField_eq (U := W) rfl).ge
  · have hζE : IsPrimitiveRoot
        (⟨ζ, (le_sup_right : K⟮ζ⟯ ≤ E) (mem_adjoin_simple_self K ζ)⟩ : E) p :=
      hζ.of_map_of_injective (f := E.val) Subtype.val_injective
    exact .of_card_le hζE.card_rootsOfUnity.ge

variable {K} in
/-- **Products over `G_K ⧸ U` are products over `Gal(E/K)`**: if the fixed field of the open
subgroup `U` is a normal intermediate field `E` of `Kˢ/K`, then restricting coset representatives
to `E` is a bijection `G_K ⧸ U → Gal(E/K)`. So a product over the cosets of `U` of a function of
the restricted representatives is the product of that function over `Gal(E/K)`. -/
theorem prod_restrictNormal_out {M : Type*} [CommMonoid M]
    {U : OpenSubgroup (AbsoluteGaloisGroup K)} {E : IntermediateField K (SeparableClosure K)}
    [Normal K E] (hU : fixedField U.toSubgroup = E)
    [Fintype (AbsoluteGaloisGroup K ⧸ U.toSubgroup)] [Fintype Gal(E/K)] (f : Gal(E/K) → M) :
    ∏ q : AbsoluteGaloisGroup K ⧸ U.toSubgroup,
        f ((q.out : AbsoluteGaloisGroup K).restrictNormal E) = ∏ σ, f σ := by
  let e : AbsoluteGaloisGroup K ⧸ U.toSubgroup ≃ Gal(E/K) :=
    (Subgroup.quotientEquivOfEq (toSubgroup_eq_fixingSubgroup_of_fixedField_eq hU)).trans
      (quotientFixingSubgroupEquiv K (SeparableClosure K) E).toEquiv
  refine Fintype.prod_equiv e _ _ fun q ↦ congrArg f ?_
  -- `e` sends the class of `q.out`, which is `q`, to the restriction of `q.out`.
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk]
  exact (quotientFixingSubgroupEquiv_mk _).symm

/-- **The fixed field of `G_K` is `K`**: the whole of `G_K`, as an open subgroup, has fixed field
the bottom intermediate field of `Kˢ/K`. -/
theorem fixedField_toSubgroup_top :
    fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup = ⊥ := by
  rw [OpenSubgroup.toSubgroup_top]
  exact InfiniteGalois.fixedField_bot

variable {K} in
/-- **Every open normal subgroup of `G_K` is the level of a finite Galois subextension**: it is
`galoisOpenNormalSubgroup K E E.val` for its fixed field `E`, an intermediate field of `Kˢ/K`
finite and Galois over `K`. -/
theorem exists_galoisOpenNormalSubgroup_eq (U : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    ∃ (E : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K E)
      (_ : IsGalois K E), galoisOpenNormalSubgroup K E E.val = U := by
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField K (SeparableClosure K),
      E.fixingSubgroup = U.toSubgroup :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩⟩
  have : FiniteDimensional K E := by
    rw [← InfiniteGalois.isOpen_iff_finite, hE]
    exact U.isOpen
  have : IsGalois K E := by
    rw [← InfiniteGalois.normal_iff_isGalois, hE]
    infer_instance
  refine ⟨E, inferInstance, inferInstance, OpenNormalSubgroup.toSubgroup_injective ?_⟩
  dsimp only
  rw [galoisOpenNormalSubgroup_toSubgroup, IntermediateField.fieldRange_val, hE]

/-! ### The fixing subgroup of the normal closure -/

section FixingNormalClosure

/-- **The open normal subgroup cut out by a finite extension** `L/K`: the subgroup of
`G_K = Gal(Kˢ/K)` fixing the normal closure of `L` in `Kˢ`, that is, fixing the image of every
`K`-embedding of `L` into `Kˢ`. When `L/K` is normal all these images coincide, so this is
`TauCeti.galoisOpenNormalSubgroup K L ι` for every embedding `ι`
(`fixingOpenNormalSubgroup_eq_galoisOpenNormalSubgroup`), with no embedding chosen. -/
def fixingOpenNormalSubgroup : OpenNormalSubgroup (AbsoluteGaloisGroup K) where
  toSubgroup := (normalClosure K L (SeparableClosure K)).fixingSubgroup
  isOpen' := (normalClosure K L (SeparableClosure K)).fixingSubgroup_isOpen
  isNormal' := (InfiniteGalois.normal_iff_isGalois _).2 inferInstance

variable {K L} in
/-- Isomorphic finite extensions of `K` cut out the same open normal subgroup of `G_K`. -/
theorem _root_.AlgEquiv.fixingOpenNormalSubgroup_eq {M : Type*} [Field M] [Algebra K M]
    [FiniteDimensional K M] (e : L ≃ₐ[K] M) :
    fixingOpenNormalSubgroup K L = fixingOpenNormalSubgroup K M := by
  have h : normalClosure K L (SeparableClosure K) = normalClosure K M (SeparableClosure K) := by
    rw [normalClosure_def, normalClosure_def]
    exact (e.arrowCongr AlgEquiv.refl).iSup_congr fun f ↦
      SetLike.coe_injective (e.symm.surjective.range_comp f)
  refine OpenNormalSubgroup.toSubgroup_injective ?_
  -- The subgroup underlying `fixingOpenNormalSubgroup` is by definition the fixing subgroup of the
  -- normal closure; the lemma that states this assumes that the extension is normal.
  exact congrArg IntermediateField.fixingSubgroup h

/-- For finite extensions `K ⊆ L ⊆ M` with `M/L` separable, the open normal subgroup of `G_K` cut
out by `M` lies in the one cut out by `L`. -/
theorem fixingOpenNormalSubgroup_le_of_isScalarTower (M : Type*) [Field M] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] [FiniteDimensional K M] [Algebra.IsSeparable L M] :
    fixingOpenNormalSubgroup K M ≤ fixingOpenNormalSubgroup K L := by
  have h : normalClosure K L (SeparableClosure K) ≤ normalClosure K M (SeparableClosure K) := by
    refine normalClosure_le_iff.2 fun f ↦ ?_
    -- Every embedding `f` of `L` into `Kˢ` extends to `M`.
    obtain ⟨g, rfl⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (E := M) L f
    rintro _ ⟨x, rfl⟩
    exact g.fieldRange_le_normalClosure ⟨algebraMap L M x, rfl⟩
  -- The subgroup underlying `fixingOpenNormalSubgroup` is by definition the fixing subgroup of the
  -- normal closure; the lemma that states this assumes that the extension is normal.
  exact IntermediateField.fixingSubgroup_antitone h

variable {K L} [Normal K L]

/-- The subgroup underlying `fixingOpenNormalSubgroup K L` is the fixing subgroup of the image of
any `K`-embedding `ι` of the normal extension `L` into `Kˢ`. -/
theorem fixingOpenNormalSubgroup_toSubgroup (ι : L →ₐ[K] SeparableClosure K) :
    (fixingOpenNormalSubgroup K L).toSubgroup = ι.fieldRange.fixingSubgroup := by
  rw [← IntermediateField.normalClosure_eq_fieldRange ι]
  rfl

/-- **The fixing subgroup of a normal extension does not depend on the embedding**: it is the
subgroup `TauCeti.galoisOpenNormalSubgroup K L ι` fixing the image of any `K`-embedding `ι`. -/
theorem fixingOpenNormalSubgroup_eq_galoisOpenNormalSubgroup (ι : L →ₐ[K] SeparableClosure K) :
    fixingOpenNormalSubgroup K L = galoisOpenNormalSubgroup K L ι :=
  OpenNormalSubgroup.toSubgroup_injective <|
    (fixingOpenNormalSubgroup_toSubgroup ι).trans (galoisOpenNormalSubgroup_toSubgroup K L ι).symm

/-- An element of `G_K` lies in `fixingOpenNormalSubgroup K L` exactly when it fixes the image
of a (any) `K`-embedding `ι` of the normal extension `L` into `Kˢ`. -/
theorem mem_fixingOpenNormalSubgroup_iff (ι : L →ₐ[K] SeparableClosure K)
    {σ : AbsoluteGaloisGroup K} :
    σ ∈ fixingOpenNormalSubgroup K L ↔ ∀ x : L, σ (ι x) = ι x := by
  -- Membership in an open normal subgroup is by definition membership in its underlying subgroup;
  -- Mathlib states no lemma for this.
  change σ ∈ (fixingOpenNormalSubgroup K L).toSubgroup ↔ _
  rw [fixingOpenNormalSubgroup_toSubgroup ι, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x => h _ ⟨x, rfl⟩, fun h _ ⟨x, hx⟩ => hx ▸ h x⟩

end FixingNormalClosure

/-! ### The map along an embedding of separable closures -/

section EmbeddingMap

variable {K L} (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- **The image of `G_L` in `G_K` has index the separable degree of `L / K`.** -/
theorem _root_.AlgHom.index_range_absoluteGaloisGroupMap :
    (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range.index =
      Field.finSepDegree K L := by
  obtain ⟨σ, hσ⟩ := τ.exists_algHom_separableClosure
  rw [τ.range_absoluteGaloisGroupMap_eq_fixingSubgroup_separableClosure hσ,
    ← galoisSubgroup_toSubgroup, galoisSubgroup_index, Field.finSepDegree_eq, Field.sepDegree,
    Module.finrank]

/-- The image of `G_L` in `G_K` has finite index for a finite extension `L / K`. -/
instance _root_.AlgHom.finiteIndex_range_absoluteGaloisGroupMap :
    (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range.FiniteIndex :=
  ⟨by rw [τ.index_range_absoluteGaloisGroupMap]; exact NeZero.ne _⟩

/-- **For a finite extension `L / K`, separable or not, the map `G_L → G_K` is an open embedding.**
It is injective because `Lˢ` is purely inseparable over the image of `Kˢ`. -/
theorem _root_.AlgHom.isOpenEmbedding_absoluteGaloisGroupMap :
    Topology.IsOpenEmbedding (absoluteGaloisGroupMap τ) := by
  obtain ⟨σ, hσ⟩ := τ.exists_algHom_separableClosure
  have hinj : Function.Injective (absoluteGaloisGroupMap τ) := fun g g' h ↦ by
    let := τ.toRingHom.toAlgebra
    have : IsScalarTower K (SeparableClosure K) (SeparableClosure L) :=
      .of_algebraMap_eq fun x ↦ (τ.commutes x).symm
    have : Algebra.IsAlgebraic K (SeparableClosure L) := .trans K L _
    have : Algebra.IsAlgebraic (SeparableClosure K) (SeparableClosure L) :=
      .tower_top (K := K) _
    refine AlgEquiv.ext fun x ↦ DFunLike.congr_fun
      (IsPurelyInseparable.injective_comp_algebraMap (SeparableClosure K) (SeparableClosure L)
        (SeparableClosure L) (a₁ := (g : SeparableClosure L →+* SeparableClosure L))
        (a₂ := (g' : SeparableClosure L →+* SeparableClosure L)) (RingHom.ext fun y ↦ ?_)) x
    have := (absoluteGaloisGroupMap_commutes τ g y).symm.trans
      (h ▸ absoluteGaloisGroupMap_commutes τ g' y)
    exact this
  refine ⟨((absoluteGaloisGroupMap τ).continuous.isClosedEmbedding hinj).isEmbedding, ?_⟩
  rw [← MonoidHom.coe_ofClass, ← MonoidHom.coe_range,
    τ.range_absoluteGaloisGroupMap_eq_fixingSubgroup_separableClosure hσ]
  exact isOpen_fixingSubgroup_fieldRange K _ σ

end EmbeddingMap

end TauCeti
