/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Basic
import TauCeti.Algebra.Group.Hom.Powers
public import TauCeti.NumberTheory.LocalField.WildInertia.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.LocallyConstant.Compact
public import TauCeti.Topology.Algebra.Group.Neighborhood

/-!
# The Weil topology on the local Weil group

Let `K` be a nonarchimedean local field, `G_K` its absolute Galois group, `I_K ≤ G_K` the inertia
subgroup and `W_K = TauCeti.ClassFieldTheory.WeilGroup K` the local Weil group, with its degree
`weilDegree K : W_K →* ℤ` and kernel `I_K`. The **Weil topology** on `W_K` is the unique group
topology in which `I_K`, with the profinite topology it carries as a closed subgroup of `G_K`, is an
open subgroup. It is not the topology induced from `G_K`, in which inertia is not open
(`TauCeti.not_isOpen_inertiaSubgroup`).

We define it without choosing a Frobenius lift, as the topology induced by the injective
homomorphism

`W_K → G_K × ℤ, w ↦ (w, deg w)`,

with `ℤ` discrete (`isEmbedding_weilToAbsolute_prod_weilDegree`). A neighbourhood basis of `1` is
then `{w | deg w = 0, w ∈ U} = I_K ∩ U` for `U` open in `G_K`, so inertia is open with its own
profinite topology. Weil's description of the same topology goes through a choice of arithmetic
Frobenius lift, writing `W_K` as `I_K ⋊ ℤ` with the product of the profinite and the discrete
topologies; the description used here needs no choice.

## Main definitions

* `TauCeti.ClassFieldTheory.instTopologicalSpaceWeilGroup`: the Weil topology on `WeilGroup K`.
* `TauCeti.ClassFieldTheory.wildInertiaToWeil`: the inclusion of wild inertia into `W_K`, as a
  continuous homomorphism.

## Main results

* `TauCeti.ClassFieldTheory.isOpenEmbedding_inertiaToWeil`: `I_K`, with its profinite topology,
  is an open topological subgroup of `W_K` via the inclusion `inertiaToWeil K : I_K →* W_K`.
* `TauCeti.ClassFieldTheory.exists_openSubgroup_forall_iff_inertia`: a property holds on an open
  subgroup of `W_K` exactly when it holds on an open subgroup of `I_K`.
* `TauCeti.ClassFieldTheory.continuous_iff_continuous_comp_inertiaToWeil`: a homomorphism from
  `W_K` is continuous exactly when its restriction to inertia is continuous.
* `TauCeti.ClassFieldTheory.weilTopology_unique`: the Weil topology is the only group topology on
  `W_K` with this property.
* `TauCeti.ClassFieldTheory.isEmbedding_wildInertiaToWeil`: wild inertia, with its profinite
  topology, is a topological subgroup of `W_K`.
* `TauCeti.ClassFieldTheory.continuous_weilToAbsolute`,
  `TauCeti.ClassFieldTheory.denseRange_weilToAbsolute`: the inclusion `W_K → G_K` is a continuous
  injection with dense image.
* `TauCeti.ClassFieldTheory.continuous_weilDegree`: the degree `W_K → ℤ` is continuous, so the exact
  sequence `1 → I_K → W_K → ℤ → 1` is one of topological groups.
* `TauCeti.ClassFieldTheory.exists_normal_isOpen_le_ker_weilDegree`: the open normal subgroups of
  `W_K` that lie in inertia form a basis of neighbourhoods of `1`.
* `TauCeti.ClassFieldTheory.exists_normal_isOpen_forall_wildInertiaToWeil`: they can be chosen so
  that a property that holds near `1` on wild inertia holds on their wild elements.
* `TauCeti.ClassFieldTheory.isCompact_ker_weilDegree`: the kernel of the degree is compact.
* `TauCeti.ClassFieldTheory.finite_image_ker_weilDegree`: a homomorphism from `W_K` with open kernel
  has finite inertia image.
* `TauCeti.ClassFieldTheory.isOfFinOrder_apply_iff_of_weilDegree_eq`: for such a homomorphism,
  whether the image of an element has finite order depends only on the degree. In particular, every
  element of the inertia group is sent to an element of finite order
  (`TauCeti.ClassFieldTheory.isOfFinOrder_apply_of_weilDegree_eq_one`), and if one element of
  nonzero degree is sent to an element of finite order, then so is every element
  (`TauCeti.ClassFieldTheory.isOfFinOrder_apply_of_weilDegree_ne_one_of_isOfFinOrder`).
* `TauCeti.ClassFieldTheory.exists_pow_mem_of_weilDegree_eq_one`: an open subgroup of `W_K`
  contains a nontrivial power of each element of the inertia group.
* `W_K` is a locally compact, totally disconnected Hausdorff group
  (`TauCeti.ClassFieldTheory.instLocallyCompactSpaceWeilGroup`,
  `TauCeti.ClassFieldTheory.instTotallyDisconnectedSpaceWeilGroup`), and it is not compact
  (`TauCeti.ClassFieldTheory.not_compactSpace_weilGroup`).

## References

* A. Weil, *Sur la théorie du corps de classes*, J. Math. Soc. Japan 3 (1951).
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4.
-/

public section

noncomputable section

open Topology

namespace TauCeti.ClassFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-! ### The topology -/

/-- **The Weil topology** on the local Weil group: the topology induced by
`w ↦ (w, deg w) : W_K → G_K × ℤ`, with `ℤ` discrete. It is the unique group topology in which
inertia, with its profinite topology, is an open subgroup (`isOpenEmbedding_inertiaToWeil`,
`weilTopology_unique`), and it is finer than the topology induced from `G_K`
(`continuous_weilToAbsolute`). -/
instance instTopologicalSpaceWeilGroup : TopologicalSpace (WeilGroup K) :=
  .induced ((weilToAbsolute K).prod (weilDegree K)) inferInstance

/-- **The characterization of the Weil topology**: `w ↦ (w, deg w)` is a topological embedding of
`W_K` into `G_K × ℤ`, with `ℤ` discrete. -/
theorem isEmbedding_weilToAbsolute_prod_weilDegree :
    IsEmbedding ((weilToAbsolute K).prod (weilDegree K)) :=
  Function.Injective.isEmbedding_induced fun _ _ h ↦
    injective_weilToAbsolute K (congrArg Prod.fst h)

/-- The Weil topology makes `W_K` a topological group. -/
instance instIsTopologicalGroupWeilGroup : IsTopologicalGroup (WeilGroup K) :=
  isTopologicalGroup_induced ((weilToAbsolute K).prod (weilDegree K))

/-- **The inclusion `W_K → G_K` is continuous**: the Weil topology is finer than the topology
induced from `G_K`. -/
@[fun_prop]
theorem continuous_weilToAbsolute : Continuous (weilToAbsolute K) :=
  continuous_fst.comp (isEmbedding_weilToAbsolute_prod_weilDegree K).continuous

/-- **The degree `W_K → ℤ` is continuous** for the discrete topology on `ℤ`. -/
@[fun_prop]
theorem continuous_weilDegree : Continuous (weilDegree K) :=
  continuous_snd.comp (isEmbedding_weilToAbsolute_prod_weilDegree K).continuous

/-- **The inclusion `W_K → G_K` has dense image**, since `W_K` is dense in `G_K`. -/
theorem denseRange_weilToAbsolute : DenseRange (weilToAbsolute K) := by
  rw [DenseRange, ← MonoidHom.coe_range, range_weilToAbsolute]
  exact dense_localWeilGroup K

/-- The Weil topology is Hausdorff. -/
instance instT2SpaceWeilGroup : T2Space (WeilGroup K) :=
  (isEmbedding_weilToAbsolute_prod_weilDegree K).t2Space

/-! ### Inertia is open, with its own topology -/

/-- **Inertia is open in the Weil group**, being the kernel of the continuous degree map to the
discrete group `ℤ`. -/
theorem isOpen_inertia_weil :
    IsOpen ((inertiaSubgroup K).comap (weilToAbsolute K) : Set (WeilGroup K)) := by
  rw [← ker_weilDegree, MonoidHom.coe_ker]
  exact (continuous_weilDegree K).isOpen_preimage _ (isOpen_discrete _)

/-- **The characterization of the Weil topology, first half.** The inclusion of `I_K`, with its
profinite topology as a closed subgroup of `G_K`, into `W_K` is an open topological embedding. -/
theorem isOpenEmbedding_inertiaToWeil : IsOpenEmbedding (inertiaToWeil K) := by
  have hcomp : Continuous ((weilToAbsolute K).prod (weilDegree K) ∘ inertiaToWeil K) := by
    have : (weilToAbsolute K).prod (weilDegree K) ∘ inertiaToWeil K = fun σ : inertiaSubgroup K ↦
        ((σ : Field.absoluteGaloisGroup K), (1 : Multiplicative ℤ)) := by
      ext σ <;> simp
    rw [this]
    fun_prop
  have hcont := (isEmbedding_weilToAbsolute_prod_weilDegree K).continuous_iff.2 hcomp
  refine ⟨.of_comp hcont (continuous_weilToAbsolute K) ?_, ?_⟩
  · have : weilToAbsolute K ∘ inertiaToWeil K = Subtype.val := funext weilToAbsolute_inertiaToWeil
    rw [this]
    exact .subtypeVal
  · rw [← MonoidHom.coe_range, range_inertiaToWeil]
    exact isOpen_inertia_weil K

/-- **It is enough to test on inertia.** A property holds on an open subgroup of the Weil group if
and only if it holds on an open subgroup of inertia, because inertia is open in the Weil group. -/
theorem exists_openSubgroup_forall_iff_inertia {p : WeilGroup K → Prop} :
    (∃ U : OpenSubgroup (WeilGroup K), ∀ w ∈ U, p w) ↔
      ∃ U : OpenSubgroup (inertiaSubgroup K), ∀ σ ∈ U, p (inertiaToWeil K σ) :=
  (inertiaToWeil K).exists_openSubgroup_forall_iff (isOpenEmbedding_inertiaToWeil K).continuous
    (isOpenEmbedding_inertiaToWeil K).isOpenMap

variable {K} in
/-- **Small open normal subgroups.** Each neighbourhood of `1` in the Weil group contains an open
normal subgroup of the Weil group that lies in inertia, the kernel of the degree. -/
theorem exists_normal_isOpen_le_ker_weilDegree {U : Set (WeilGroup K)} (hU : U ∈ 𝓝 1) :
    ∃ N : Subgroup (WeilGroup K), N.Normal ∧ IsOpen (N : Set (WeilGroup K)) ∧
      N ≤ (weilDegree K).ker ∧ (N : Set (WeilGroup K)) ⊆ U := by
  rw [(isEmbedding_weilToAbsolute_prod_weilDegree K).nhds_eq_comap, map_one, Prod.one_eq_mk,
    nhds_prod_eq, nhds_discrete (Multiplicative ℤ), Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [Filter.prod_pure, Filter.mem_map] at hV
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
  refine ⟨N.toSubgroup.comap (weilToAbsolute K) ⊓ (weilDegree K).ker, inferInstance,
    (N.isOpen'.preimage (continuous_weilToAbsolute K)).inter
      ((continuous_weilDegree K).isOpen_preimage {1} (isOpen_discrete _)), inf_le_right, ?_⟩
  rintro w ⟨hw, hw1⟩
  have hwV := interior_subset (hN hw)
  refine hVU ?_
  rw [Set.mem_preimage, MonoidHom.prod_apply, MonoidHom.mem_ker.1 hw1]
  exact hwV

/-- **The characterization of the Weil topology, second half: uniqueness.** The Weil topology
is the only topology on `W_K` with continuous left translations, and so the only group topology, in
which `I_K`, with its profinite topology, includes as an open embedding. -/
theorem weilTopology_unique (t : TopologicalSpace (WeilGroup K))
    (ht : @ContinuousConstSMul (WeilGroup K) (WeilGroup K) t _)
    (hopen : @IsOpenEmbedding _ _ _ t (inertiaToWeil K)) :
    t = instTopologicalSpaceWeilGroup K :=
  hopen.topology_unique_of_continuousConstSMul ht inferInstance (isOpenEmbedding_inertiaToWeil K)

variable {K} in
/-- **A homomorphism from the local Weil group is continuous exactly when its restriction to
inertia is continuous.** -/
theorem continuous_iff_continuous_comp_inertiaToWeil {M : Type*} [MulOneClass M]
    [TopologicalSpace M] [ContinuousConstSMul M M] (ψ : WeilGroup K →* M) :
    Continuous ψ ↔ Continuous (ψ.comp (inertiaToWeil K)) :=
  ψ.continuous_iff_continuous_comp_of_isOpenEmbedding (isOpenEmbedding_inertiaToWeil K)

/-- The inclusion of the wild inertia group, with its profinite topology, into the Weil group, as a
continuous homomorphism. -/
def wildInertiaToWeil : wildInertiaSubgroup K →ₜ* WeilGroup K where
  toMonoidHom := (inertiaToWeil K).comp
    (Subgroup.inclusion (wildInertiaSubgroup_le_inertiaSubgroup K))
  continuous_toFun := (isOpenEmbedding_inertiaToWeil K).continuous.comp
    (continuous_inclusion (wildInertiaSubgroup_le_inertiaSubgroup K))

variable {K} in
@[simp]
theorem wildInertiaToWeil_apply (σ : wildInertiaSubgroup K) :
    wildInertiaToWeil K σ =
      inertiaToWeil K (Subgroup.inclusion (wildInertiaSubgroup_le_inertiaSubgroup K) σ) :=
  (rfl)

/-- Wild inertia, with its profinite topology, is a topological subgroup of the Weil group. -/
theorem isEmbedding_wildInertiaToWeil : IsEmbedding (wildInertiaToWeil K) :=
  (isOpenEmbedding_inertiaToWeil K).isEmbedding.comp
    (IsEmbedding.inclusion (wildInertiaSubgroup_le_inertiaSubgroup K))

variable {K} in
/-- Let `U` be a neighbourhood of `1` in the Weil group and let `p` hold near `1` on wild inertia.
Then some open normal subgroup of the Weil group in `U` lies in inertia, and `p` holds on its wild
elements. -/
theorem exists_normal_isOpen_forall_wildInertiaToWeil {U : Set (WeilGroup K)} (hU : U ∈ 𝓝 1)
    {p : wildInertiaSubgroup K → Prop} (hp : ∀ᶠ w in 𝓝 1, p w) :
    ∃ N : Subgroup (WeilGroup K), N.Normal ∧ IsOpen (N : Set (WeilGroup K)) ∧
      N ≤ (weilDegree K).ker ∧ (N : Set (WeilGroup K)) ⊆ U ∧
        ∀ w, wildInertiaToWeil K w ∈ N → p w := by
  rw [(isEmbedding_wildInertiaToWeil K).nhds_eq_comap, map_one, Filter.eventually_comap] at hp
  obtain ⟨N, hN, hNo, hNI, hNU⟩ := exists_normal_isOpen_le_ker_weilDegree (Filter.inter_mem hU hp)
  exact ⟨N, hN, hNo, hNI, fun _ hx ↦ (hNU hx).1, fun w hw ↦ (hNU hw).2 w rfl⟩

/-! ### Local compactness and noncompactness -/

/-- The kernel of the degree of the local Weil group, which is the inertia, is compact. -/
theorem isCompact_ker_weilDegree : IsCompact ((weilDegree K).ker : Set (WeilGroup K)) := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  rw [ker_weilDegree, ← range_inertiaToWeil, MonoidHom.coe_range]
  exact isCompact_range (isOpenEmbedding_inertiaToWeil K).continuous

variable {K} in
/-- A homomorphism from the Weil group of a local field with open kernel has finite inertia image,
because the inertia group is compact. -/
theorem finite_image_ker_weilDegree {M : Type*} [MulOneClass M] (φ : WeilGroup K →* M)
    (hφ : IsOpen (φ.ker : Set (WeilGroup K))) :
    (φ '' ((weilDegree K).ker : Set (WeilGroup K))).Finite :=
  (φ.isLocallyConstant_of_isOpen_ker hφ).finite_image_of_isCompact (isCompact_ker_weilDegree K)

variable {K} in
/-- For a homomorphism with open kernel from the Weil group, whether the image of an element has
finite order depends only on the degree of the element. -/
theorem isOfFinOrder_apply_iff_of_weilDegree_eq {M : Type*} [Monoid M] {φ : WeilGroup K →* M}
    (hφ : IsOpen (φ.ker : Set (WeilGroup K))) {v w : WeilGroup K}
    (h : weilDegree K v = weilDegree K w) : IsOfFinOrder (φ v) ↔ IsOfFinOrder (φ w) := by
  obtain ⟨n, hn, h⟩ := φ.exists_pow_eq_pow_of_finite_image_ker (weilDegree K)
    (finite_image_ker_weilDegree φ hφ) h
  exact ⟨fun hv ↦ .of_pow (h ▸ hv.pow) hn, fun hw ↦ .of_pow (h ▸ hw.pow) hn⟩

variable {K} in
/-- A homomorphism with open kernel from the Weil group sends every element of degree `0`, that is
every element of the inertia group, to an element of finite order. -/
theorem isOfFinOrder_apply_of_weilDegree_eq_one {M : Type*} [Monoid M] {φ : WeilGroup K →* M}
    (hφ : IsOpen (φ.ker : Set (WeilGroup K))) {w : WeilGroup K} (hw : weilDegree K w = 1) :
    IsOfFinOrder (φ w) :=
  (isOfFinOrder_apply_iff_of_weilDegree_eq hφ (hw.trans (map_one _).symm)).2 <|
    map_one φ ▸ .one

variable {K} in
/-- If a homomorphism with open kernel from the Weil group sends one element of nonzero degree to an
element of finite order, then it sends every element to an element of finite order. -/
theorem isOfFinOrder_apply_of_weilDegree_ne_one_of_isOfFinOrder {M : Type*} [Monoid M]
    {φ : WeilGroup K →* M} (hφ : IsOpen (φ.ker : Set (WeilGroup K))) {v : WeilGroup K}
    (hv : weilDegree K v ≠ 1) (hφv : IsOfFinOrder (φ v)) (w : WeilGroup K) :
    IsOfFinOrder (φ w) := by
  -- The powers `w ^ deg v` and `v ^ deg w` have the same degree.
  have h : weilDegree K (w ^ (weilDegree K v).toAdd) = weilDegree K (v ^ (weilDegree K w).toAdd) :=
    Multiplicative.toAdd.injective <| by simp [mul_comm]
  -- The values of `φ` are units of `M`, so they have integer powers.
  have key := isOfFinOrder_apply_iff_of_weilDegree_eq hφ h
  simp only [← φ.coe_toHomUnits, Units.isOfFinOrder_val, map_zpow] at key hφv ⊢
  have hw := (key.2 hφv.zpow).zpow (i := (weilDegree K v).toAdd.sign)
  rw [← zpow_mul, Int.mul_sign_self, zpow_natCast] at hw
  exact hw.of_pow (Int.natAbs_ne_zero.2 (toAdd_eq_zero.not.2 hv))

variable {K} in
/-- If a homomorphism with open kernel from the Weil group sends one arithmetic Frobenius lift to an
element of finite order, then it sends every element to an element of finite order. -/
theorem isOfFinOrder_apply_of_isArithFrobeniusLift_of_isOfFinOrder {M : Type*} [Monoid M]
    {φ : WeilGroup K →* M} (hφ : IsOpen (φ.ker : Set (WeilGroup K))) {v : WeilGroup K}
    (hv : IsArithFrobeniusLift K (weilToAbsolute K v)) (hφv : IsOfFinOrder (φ v))
    (w : WeilGroup K) : IsOfFinOrder (φ w) :=
  isOfFinOrder_apply_of_weilDegree_ne_one_of_isOfFinOrder hφ
    (by simp [weilDegree_eq_ofAdd_one_iff.2 hv]) hφv w

variable {K} in
/-- An open subgroup of the Weil group contains a nontrivial power of each element of degree `0`,
that is of each element of the inertia group. -/
theorem exists_pow_mem_of_weilDegree_eq_one {N : Subgroup (WeilGroup K)}
    (hN : IsOpen (N : Set (WeilGroup K))) {w : WeilGroup K} (hw : weilDegree K w = 1) :
    ∃ n ≠ 0, w ^ n ∈ N := by
  obtain ⟨n, hn, -, h⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hN (isCompact_ker_weilDegree K))
    (MonoidHom.mem_ker.2 hw)
  exact ⟨n, hn.ne', h.1⟩

/-- **The Weil group is locally compact**: inertia is a compact open neighbourhood of `1`. -/
instance instLocallyCompactSpaceWeilGroup : LocallyCompactSpace (WeilGroup K) := by
  refine (isCompact_ker_weilDegree K).locallyCompactSpace_of_mem_nhds_of_group (x := 1) ?_
  rw [ker_weilDegree, ← range_inertiaToWeil, MonoidHom.coe_range]
  exact (isOpenEmbedding_inertiaToWeil K).isOpen_range.mem_nhds ⟨1, map_one _⟩

/-- **The Weil group is totally disconnected**, as it embeds into the totally disconnected group
`G_K × ℤ`. -/
instance instTotallyDisconnectedSpaceWeilGroup : TotallyDisconnectedSpace (WeilGroup K) :=
  (isEmbedding_weilToAbsolute_prod_weilDegree K).isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- **The Weil group is not compact**, although `G_K` is compact and `W_K` is dense in it: the
degree is a continuous surjection onto the infinite discrete group `ℤ`. -/
theorem not_compactSpace_weilGroup : ¬ CompactSpace (WeilGroup K) := fun _ ↦ by
  have hfin := (isCompact_range (continuous_weilDegree K)).finite_of_discrete
  rw [(surjective_weilDegree K).range_eq] at hfin
  have : Finite (Multiplicative ℤ) := Set.finite_univ_iff.1 hfin
  exact not_finite (Multiplicative ℤ)

end TauCeti.ClassFieldTheory
