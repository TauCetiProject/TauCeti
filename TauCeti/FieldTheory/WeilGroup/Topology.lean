/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import TauCeti.FieldTheory.WeilGroup.Basic
public import TauCeti.Topology.Algebra.Group.CompactlyGenerated
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.Topology.Algebra.Group.Neighborhood
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# The topology of the Weil group of a field over a finite field

Let `k` be a finite field, `F` a field over `k`, for instance the function field of a curve over
`k`, and `E` an extension of `F`, usually a separable or algebraic closure. The Weil group
`TauCeti.weilSubgroup k F E` is a subgroup of `Gal(E/F)`, and its degree map to `ℤ` has the
geometric subgroup `TauCeti.geometricSubgroup k F E` as kernel. The **Weil topology** is the unique
group topology for which the geometric subgroup, with its Krull topology, is an open subgroup.

It is in general not the subspace topology of `Gal(E/F)`: if `F` has finitely many constants, `E`
has infinitely many and `E / F` is normal, then the geometric subgroup is not open for the subspace
topology (`TauCeti.WeilGroup.not_isInducing_toGal`). The Weil topology is therefore defined on a
type synonym `TauCeti.WeilGroup k F E` of the subgroup. As for the Weil group of a local field, in
`TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology`, it is induced by the injective
homomorphism `w ↦ (w, deg w)` to `Gal(E/F) × ℤ`, with `ℤ` discrete.

The degree and the Weil topology are only defined if `E` has infinitely many constants, for instance
if `E` is separably closed.

## Main definitions

* `TauCeti.WeilGroup k F E`: the Weil group as a topological group, with its inclusion
  `TauCeti.WeilGroup.toGal` in `Gal(E/F)` and its degree `TauCeti.WeilGroup.degree`.
* `TauCeti.WeilGroup.ofGeometric`: the inclusion of the geometric subgroup.
* `TauCeti.WeilGroup.groupExtension`: the extension of `ℤ` by the geometric subgroup.

## Main results

* `TauCeti.WeilGroup.isOpenEmbedding_ofGeometric` and `TauCeti.WeilGroup.topology_unique`: the
  characterization of the Weil topology.
* `TauCeti.WeilGroup.continuous_toGal`: the inclusion in `Gal(E/F)` is continuous. As a continuous
  homomorphism it is `TauCeti.WeilGroup.continuousToGal`.
* `TauCeti.WeilGroup.denseRange_toGal` and `TauCeti.WeilGroup.not_isInducing_toGal`: if `F` has
  finitely many constants and `E / F` is normal, then the inclusion has dense image, and it is not a
  topological embedding if `E` has infinitely many constants.
* `TauCeti.WeilGroup.continuous_iff_continuous_comp_ofGeometric`: continuity of a homomorphism can
  be tested on the geometric subgroup.
* The Weil group is Hausdorff and totally disconnected if `E / F` is algebraic, and locally compact
  if `E / F` is normal. In this case it is also compactly generated
  (`TauCeti.WeilGroup.isCompactlyGeneratedGroup`).

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and `L`-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Amer. Math. Soc., 1979, Section 1.
* P. Deligne, *La conjecture de Weil II*, Publ. Math. IHÉS 52 (1980), 137–252, Section 1.1.
-/

public section

noncomputable section

open Topology

namespace TauCeti

variable (k F E : Type*) [Field k] [Fintype k] [Field F] [Field E] [Algebra F E] [Algebra k E]

/-- **The Weil group as a type**: a type synonym for the subgroup `weilSubgroup k F E` of
`Gal(E/F)`. If `E` has infinitely many constants, it carries the Weil topology instead of the
subspace topology of `Gal(E/F)`. The two differ if moreover `F` has finitely many constants and
`E / F` is normal. -/
def WeilGroup : Type _ := weilSubgroup k F E

namespace WeilGroup

instance instGroup : Group (WeilGroup k F E) := inferInstanceAs (Group (weilSubgroup k F E))

/-- The group isomorphism from the Weil group as a type to the subgroup `weilSubgroup k F E` of
`Gal(E/F)`. -/
def equivWeilSubgroup : WeilGroup k F E ≃* weilSubgroup k F E := MulEquiv.refl (weilSubgroup k F E)

/-- The inclusion of the Weil group in `Gal(E/F)`. -/
def toGal : WeilGroup k F E →* Gal(E/F) :=
  (weilSubgroup k F E).subtype.comp (equivWeilSubgroup k F E).toMonoidHom

variable {k F E} in
-- `equivWeilSubgroup` is the identity of the underlying type, so this and the next lemma hold by
-- definition. The other lemmas use them instead of unfolding.
@[simp]
theorem coe_equivWeilSubgroup (w : WeilGroup k F E) :
    (equivWeilSubgroup k F E w : Gal(E/F)) = toGal k F E w := (rfl)

variable {k F E} in
@[simp]
theorem toGal_equivWeilSubgroup_symm (τ : weilSubgroup k F E) :
    toGal k F E ((equivWeilSubgroup k F E).symm τ) = τ := (rfl)

theorem toGal_injective : Function.Injective (toGal k F E) :=
  fun v w h ↦ (equivWeilSubgroup k F E).injective <| Subtype.ext <| by
    rw [coe_equivWeilSubgroup, coe_equivWeilSubgroup, h]

variable {k F E} in
@[simp]
theorem toGal_inj {v w : WeilGroup k F E} : toGal k F E v = toGal k F E w ↔ v = w :=
  (toGal_injective k F E).eq_iff

variable {k F E} in
/-- Two elements of the Weil group with the same image in `Gal(E/F)` are equal. -/
@[ext]
theorem ext {v w : WeilGroup k F E} (h : toGal k F E v = toGal k F E w) : v = w :=
  toGal_injective k F E h

variable {k F E} in
/-- The image in `Gal(E/F)` of an element of the Weil group lies in the Weil subgroup. -/
@[simp]
theorem toGal_mem_weilSubgroup (w : WeilGroup k F E) : toGal k F E w ∈ weilSubgroup k F E := by
  rw [← coe_equivWeilSubgroup]
  exact (equivWeilSubgroup k F E w).property

@[simp]
theorem range_toGal : (toGal k F E).range = weilSubgroup k F E := by
  ext τ
  refine ⟨?_, fun hτ ↦ ⟨(equivWeilSubgroup k F E).symm ⟨τ, hτ⟩, toGal_equivWeilSubgroup_symm _⟩⟩
  rintro ⟨w, rfl⟩
  exact toGal_mem_weilSubgroup w

/-- **The inclusion in `Gal(E/F)` has dense image** if `F` has finitely many constants and `E / F`
is normal. -/
theorem denseRange_toGal [Algebra k F] [IsScalarTower k F E] [Normal F E]
    [FiniteDimensional k (algebraicClosure k F)] : DenseRange (toGal k F E) := by
  rw [DenseRange, ← MonoidHom.coe_range, range_toGal]
  exact dense_weilSubgroup k F E

/-- **The inclusion of the geometric subgroup in the Weil group.** -/
def ofGeometric : geometricSubgroup k F E →* WeilGroup k F E :=
  (equivWeilSubgroup k F E).symm.toMonoidHom.comp
    (Subgroup.inclusion (geometricSubgroup_le_weilSubgroup k F E))

variable {k F E} in
@[simp]
theorem toGal_ofGeometric (τ : geometricSubgroup k F E) :
    toGal k F E (ofGeometric k F E τ) = τ := by
  simp [ofGeometric]

theorem ofGeometric_injective : Function.Injective (ofGeometric k F E) := fun σ τ h ↦
  Subtype.ext <| by rw [← toGal_ofGeometric, h, toGal_ofGeometric]

/-! ### The degree -/

section Degree

variable [Infinite (algebraicClosure k E)]

/-- **The degree of the Weil group**, normalized so that an element that acts on the constants of
`E` as the geometric Frobenius has degree `1`. -/
def degree : WeilGroup k F E →* Multiplicative ℤ :=
  (weilSubgroup.degree k F E).comp (equivWeilSubgroup k F E).toMonoidHom

variable {k F E}

@[simp]
theorem degree_equivWeilSubgroup_symm (τ : weilSubgroup k F E) :
    degree k F E ((equivWeilSubgroup k F E).symm τ) = weilSubgroup.degree k F E τ := by
  simp [degree]

/-- The characterization of the degree. -/
theorem degree_eq_iff {w : WeilGroup k F E} {n : Multiplicative ℤ} :
    degree k F E w = n ↔ HasWeilDegree k (toGal k F E w) n := by
  simp [degree, weilSubgroup.degree_eq_iff]

/-- An element of the Weil group has its degree as Weil degree. -/
theorem hasWeilDegree_degree (w : WeilGroup k F E) :
    HasWeilDegree k (toGal k F E w) (degree k F E w) :=
  degree_eq_iff.1 rfl

@[simp]
theorem degree_ofGeometric (τ : geometricSubgroup k F E) :
    degree k F E (ofGeometric k F E τ) = 1 := by
  rw [degree_eq_iff, toGal_ofGeometric, ← mem_geometricSubgroup_iff_hasWeilDegree_one]
  exact τ.property

variable (k F E)

/-- **Exactness in the middle**: the geometric subgroup is the kernel of the degree. -/
theorem range_ofGeometric : (ofGeometric k F E).range = (degree k F E).ker := by
  ext w
  refine ⟨fun ⟨τ, hτ⟩ ↦ hτ ▸ degree_ofGeometric τ, fun hw ↦ ?_⟩
  rw [MonoidHom.mem_ker, degree_eq_iff, ← mem_geometricSubgroup_iff_hasWeilDegree_one] at hw
  exact ⟨⟨_, hw⟩, WeilGroup.ext (toGal_ofGeometric _)⟩

/-- **Exactness on the right**: the degree is surjective if `k` is algebraically closed in `F` and
`E / F` is normal. -/
theorem degree_surjective [Algebra k F] [IsScalarTower k F E] [Normal F E]
    (hk : IsIntegrallyClosedIn k F) : Function.Surjective (degree k F E) :=
  (weilSubgroup.degree_surjective hk).comp (equivWeilSubgroup k F E).surjective

/-- **The Weil extension** `1 → Gal(E/F)^geom → W → ℤ → 1`, if `k` is algebraically closed in `F`
and `E / F` is normal. -/
def groupExtension [Algebra k F] [IsScalarTower k F E] [Normal F E]
    (hk : IsIntegrallyClosedIn k F) :
    GroupExtension (geometricSubgroup k F E) (WeilGroup k F E) (Multiplicative ℤ) where
  inl := ofGeometric k F E
  rightHom := degree k F E
  inl_injective := ofGeometric_injective k F E
  range_inl_eq_ker_rightHom := range_ofGeometric k F E
  rightHom_surjective := degree_surjective k F E hk

@[simp]
theorem groupExtension_inl [Algebra k F] [IsScalarTower k F E] [Normal F E]
    (hk : IsIntegrallyClosedIn k F) : (groupExtension k F E hk).inl = ofGeometric k F E := (rfl)

@[simp]
theorem groupExtension_rightHom [Algebra k F] [IsScalarTower k F E] [Normal F E]
    (hk : IsIntegrallyClosedIn k F) : (groupExtension k F E hk).rightHom = degree k F E := (rfl)

/-! ### The Weil topology -/

/-- **The Weil topology**: the topology induced by `w ↦ (w, deg w)` from `Gal(E/F) × ℤ`, with `ℤ`
discrete. It is the unique group topology for which the geometric subgroup, with its Krull topology,
is an open subgroup (`isOpenEmbedding_ofGeometric`, `topology_unique`). -/
instance instTopologicalSpace : TopologicalSpace (WeilGroup k F E) :=
  .induced ((toGal k F E).prod (degree k F E)) inferInstance

/-- The map `w ↦ (w, deg w)` is a topological embedding of the Weil group in `Gal(E/F) × ℤ`. -/
theorem isEmbedding_toGal_prod_degree : IsEmbedding ((toGal k F E).prod (degree k F E)) :=
  Function.Injective.isEmbedding_induced fun _ _ h ↦ toGal_injective k F E (congrArg Prod.fst h)

instance instIsTopologicalGroup : IsTopologicalGroup (WeilGroup k F E) :=
  isTopologicalGroup_induced ((toGal k F E).prod (degree k F E))

/-- **The inclusion in `Gal(E/F)` is continuous.** -/
@[fun_prop]
theorem continuous_toGal : Continuous (toGal k F E) :=
  continuous_fst.comp (isEmbedding_toGal_prod_degree k F E).continuous

/-- The inclusion in `Gal(E/F)` as a continuous homomorphism. -/
def continuousToGal : WeilGroup k F E →ₜ* Gal(E/F) := ⟨toGal k F E, continuous_toGal k F E⟩

@[simp]
theorem coe_continuousToGal : ⇑(continuousToGal k F E) = toGal k F E := (rfl)

@[simp]
theorem toMonoidHom_continuousToGal :
    (continuousToGal k F E : WeilGroup k F E →* Gal(E/F)) = toGal k F E := (rfl)

/-- **The degree is continuous** for the discrete topology on `ℤ`. -/
@[fun_prop]
theorem continuous_degree : Continuous (degree k F E) :=
  continuous_snd.comp (isEmbedding_toGal_prod_degree k F E).continuous

/-- The kernel of the degree, which is the geometric subgroup, is open. -/
theorem isOpen_ker_degree : IsOpen ((degree k F E).ker : Set (WeilGroup k F E)) :=
  (isOpen_discrete {1}).preimage (continuous_degree k F E)

/-- **The geometric subgroup, with its Krull topology, is an open subgroup of the Weil group.** -/
theorem isOpenEmbedding_ofGeometric : IsOpenEmbedding (ofGeometric k F E) := by
  refine (ofGeometric k F E).isOpenEmbedding_of_isEmbedding_prod
    (isEmbedding_toGal_prod_degree k F E) ?_ (range_ofGeometric k F E)
  rw [MonoidHom.coe_comp,
    show toGal k F E ∘ ofGeometric k F E = Subtype.val from funext toGal_ofGeometric]
  exact .subtypeVal

/-- **Uniqueness of the Weil topology**: it is the only topology with continuous left translations,
and so the only group topology, for which the inclusion of the geometric subgroup, with its Krull
topology, is an open embedding. -/
theorem topology_unique (t : TopologicalSpace (WeilGroup k F E))
    (ht : @ContinuousConstSMul (WeilGroup k F E) (WeilGroup k F E) t _)
    (hopen : @IsOpenEmbedding _ _ _ t (ofGeometric k F E)) :
    t = instTopologicalSpace k F E :=
  hopen.topology_unique_of_continuousConstSMul ht inferInstance (isOpenEmbedding_ofGeometric k F E)

variable {k F E} in
/-- **A homomorphism from the Weil group is continuous if and only if its restriction to the
geometric subgroup is continuous.** -/
theorem continuous_iff_continuous_comp_ofGeometric {M : Type*} [MulOneClass M] [TopologicalSpace M]
    [ContinuousConstSMul M M] (ψ : WeilGroup k F E →* M) :
    Continuous ψ ↔ Continuous (ψ.comp (ofGeometric k F E)) :=
  ψ.continuous_iff_continuous_comp_of_isOpenEmbedding (isOpenEmbedding_ofGeometric k F E)

/-- **The inclusion in `Gal(E/F)` is not a topological embedding** if `F` has finitely many
constants, `E` has infinitely many and `E / F` is normal: the geometric subgroup is open in the Weil
group, but not for the subspace topology of `Gal(E/F)`. -/
theorem not_isInducing_toGal [Algebra k F] [IsScalarTower k F E] [Normal F E]
    [FiniteDimensional k (algebraicClosure k F)] : ¬ IsInducing (toGal k F E) := fun h ↦ by
  obtain ⟨U, hU, hUker⟩ := h.isOpen_iff.1 (isOpen_ker_degree k F E)
  have h1 : toGal k F E 1 ∈ U := hUker.ge (one_mem (degree k F E).ker)
  obtain ⟨τ, hτU, n, hn, hτ⟩ := exists_mem_hasWeilDegree_ne_one_of_isOpen (k := k) hU
    (map_one (toGal k F E) ▸ h1)
  obtain ⟨w, rfl⟩ : τ ∈ (toGal k F E).range := by
    rw [range_toGal]
    exact hτ.mem_weilSubgroup
  have hw : degree k F E w = 1 := hUker.le hτU
  exact hn ((degree_eq_iff.2 hτ).symm.trans hw)

/-! ### The Weil group is locally profinite -/

instance instT2Space [Algebra.IsAlgebraic F E] : T2Space (WeilGroup k F E) :=
  have : T2Space Gal(E/F) := krullTopology_t2
  (isEmbedding_toGal_prod_degree k F E).t2Space

instance instTotallyDisconnectedSpace [Algebra.IsAlgebraic F E] :
    TotallyDisconnectedSpace (WeilGroup k F E) :=
  (isEmbedding_toGal_prod_degree k F E).isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The kernel of the degree is compact if `E / F` is normal. -/
theorem isCompact_ker_degree [Normal F E] :
    IsCompact ((degree k F E).ker : Set (WeilGroup k F E)) := by
  have : CompactSpace (geometricSubgroup k F E) :=
    isCompact_iff_compactSpace.1 (isClosed_geometricSubgroup k F E).isCompact
  rw [← range_ofGeometric, MonoidHom.coe_range]
  exact isCompact_range (isOpenEmbedding_ofGeometric k F E).continuous

/-- **The Weil group is locally compact** if `E / F` is normal: the kernel of the degree is a
compact open neighbourhood of `1`. -/
instance instLocallyCompactSpace [Normal F E] : LocallyCompactSpace (WeilGroup k F E) :=
  (isCompact_ker_degree k F E).locallyCompactSpace_of_mem_nhds_of_group
    ((isOpen_ker_degree k F E).mem_nhds (one_mem _))

/-- **The Weil group is compactly generated** if `E / F` is normal: the kernel of the degree is
compact, and the image of the degree is cyclic. -/
theorem isCompactlyGeneratedGroup [Normal F E] : IsCompactlyGeneratedGroup (WeilGroup k F E) :=
  .of_isCompact_ker (isCompact_ker_degree k F E)

end Degree

end WeilGroup

end TauCeti
