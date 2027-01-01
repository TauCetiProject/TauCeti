/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Elliptic subgroups: centralizers that are finite modulo the centre

Let `N` and `Γ` be subgroups of a group `J`. The elements of `N` that centralize `Γ` always include
the elements of `N` that are central in `J`. The subgroup `Γ` is **elliptic in `N`** if the first
group is finite modulo the second, that is, if `Z(J) ⊓ N` has finite index in `C_J(Γ) ⊓ N`.

The example to have in mind is a Langlands parameter `σ : Q → M ⋊ Q` with values in the `L`-group
`J = M ⋊ Q`, where `N = M` is the dual group and `Γ` is the image of `σ`. Then `C_J(Γ) ⊓ N` is the
group `S_σ` of the elements of `M` that commute with `σ`. By `SemidirectProduct.inl_mem_center_iff`
the group `Z(J) ⊓ N` is the group `Z(M)^Q` of the central elements of `M` that `Q` fixes. So `Γ` is
elliptic in `N` exactly when `S_σ / Z(M)^Q` is finite, which is the usual definition of an elliptic
parameter.

An elliptic subgroup does not commute with a nontrivial torus of `N`, except for the tori that are
central in `J`. In the group-theoretic form below, a homomorphism to `N` whose values commute with
an elliptic subgroup has central values on a subgroup of finite index.

## Main definitions

* `Subgroup.IsEllipticIn`: the subgroup `Γ` is elliptic in `N`.
* `Subgroup.CentralizerModCenter`: the quotient `𝒮 = (C_J(Γ) ⊓ N) / (Z(J) ⊓ N)`.

## Main results

* `Subgroup.isEllipticIn_iff_finite`: `Γ` is elliptic in `N` exactly when `𝒮` is finite.
* `Subgroup.finite_centralizer_inf_iff`: `C_J(Γ) ⊓ N` itself is finite exactly when `Γ` is elliptic
  in `N` and `Z(J) ⊓ N` is finite.
* `Subgroup.IsEllipticIn.mono`: a subgroup that contains an elliptic one is elliptic.
* `Subgroup.isEllipticIn_iff_of_isFiniteRelIndex`: `N` matters only up to finite index.
* `Subgroup.centralizerModCenterMapEquiv` and `Subgroup.isEllipticIn_map_iff_of_surjective`: the
  group `𝒮` and ellipticity do not change along a surjection whose kernel is disjoint from `[N, J]`.
  So they do not depend on the form `M ⋊ W` of the `L`-group.
* `Subgroup.isEllipticIn_map_iff`: invariance under group isomorphisms.
* `Subgroup.isEllipticIn_of_sup_eq_top`: if `N` is commutative and `Γ ⊔ N = J`, then `Γ` is elliptic
  in `N`. For tori every parameter is elliptic.
* `Subgroup.IsEllipticIn.finiteIndex_comap_center`: a homomorphism to `N` whose values commute with
  an elliptic subgroup has central values on a subgroup of finite index.

## References

* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §1.
* [D. Ciubotaru, M. Harris, *On the generalized Ramanujan conjecture over function
  fields*](https://arxiv.org/abs/2311.15300), §5.
-/

public section

open scoped commutatorElement

namespace Subgroup

variable {J J' : Type*} [Group J] [Group J'] {Γ Γ' N N' : Subgroup J}

/-- The subgroup `Γ` of `J` is **elliptic in `N`** if the group of the elements of `N` that
centralize `Γ` is finite modulo the subgroup of the elements of `N` that are central in `J`. -/
def IsEllipticIn (Γ N : Subgroup J) : Prop :=
  (center J ⊓ N).IsFiniteRelIndex (centralizer (Γ : Set J) ⊓ N)

theorem isEllipticIn_def :
    IsEllipticIn Γ N ↔ (center J ⊓ N).IsFiniteRelIndex (centralizer (Γ : Set J) ⊓ N) :=
  Iff.rfl

/-- The intersection with `N` can be omitted in the smaller group. -/
theorem isEllipticIn_iff_isFiniteRelIndex_center :
    IsEllipticIn Γ N ↔ (center J).IsFiniteRelIndex (centralizer (Γ : Set J) ⊓ N) := by
  rw [isEllipticIn_def, isFiniteRelIndex_iff_relIndex_ne_zero,
    isFiniteRelIndex_iff_relIndex_ne_zero, ← inf_relIndex_right (center J ⊓ N),
    ← inf_relIndex_right (center J), inf_assoc, inf_eq_right.mpr (inf_le_right (b := N))]

@[simp]
theorem isEllipticIn_top_right_iff :
    IsEllipticIn Γ ⊤ ↔ (center J).IsFiniteRelIndex (centralizer (Γ : Set J)) := by
  rw [isEllipticIn_iff_isFiniteRelIndex_center, inf_top_eq]

/-- The elements of `N` that are central in `J` form a normal subgroup of the elements of `N` that
centralize `Γ`. -/
instance normal_center_inf_subgroupOf_centralizer_inf (Γ N : Subgroup J) :
    ((center J ⊓ N).subgroupOf (centralizer (Γ : Set J) ⊓ N)).Normal :=
  inf_subgroupOf_inf_normal_of_left N

/-- The group `𝒮 = (C_J(Γ) ⊓ N) / (Z(J) ⊓ N)` of the elements of `N` that centralize `Γ`, modulo
those that are central in `J`. For a Langlands parameter with dual group `M` this is
`S_σ / Z(M)^Q`. -/
abbrev CentralizerModCenter (Γ N : Subgroup J) : Type _ :=
  ↥(centralizer (Γ : Set J) ⊓ N) ⧸ (center J ⊓ N).subgroupOf (centralizer (Γ : Set J) ⊓ N)

/-- A subgroup is elliptic in `N` exactly when its centralizer in `N` modulo the centre is a finite
group. -/
theorem isEllipticIn_iff_finite : IsEllipticIn Γ N ↔ Finite (CentralizerModCenter Γ N) := by
  rw [isEllipticIn_def, isFiniteRelIndex_iff_finiteIndex, finiteIndex_iff_finite_quotient]

/-- The group `𝒮` is trivial exactly when only central elements of `N` centralize `Γ`. -/
theorem subsingleton_centralizerModCenter_iff :
    Subsingleton (CentralizerModCenter Γ N) ↔ centralizer (Γ : Set J) ⊓ N ≤ center J := by
  rw [QuotientGroup.subsingleton_iff, subgroupOf_eq_top, le_inf_iff, and_iff_left inf_le_right]

/-- If only central elements of `N` centralize `Γ`, then `Γ` is elliptic in `N`. -/
theorem isEllipticIn_of_centralizer_inf_le (h : centralizer (Γ : Set J) ⊓ N ≤ center J) :
    IsEllipticIn Γ N :=
  have := subsingleton_centralizerModCenter_iff.mpr h
  isEllipticIn_iff_finite.mpr inferInstance

/-- If `C_J(Γ) ⊓ N` is finite, then `Γ` is elliptic in `N`. -/
theorem isEllipticIn_of_finite [Finite ↥(centralizer (Γ : Set J) ⊓ N)] : IsEllipticIn Γ N :=
  isEllipticIn_iff_finite.mpr inferInstance

/-- **Ellipticity and finite centralizers.** The group `C_J(Γ) ⊓ N` is finite exactly when `Γ` is
elliptic in `N` and only finitely many elements of `N` are central in `J`. -/
theorem finite_centralizer_inf_iff : Finite ↥(centralizer (Γ : Set J) ⊓ N) ↔
    IsEllipticIn Γ N ∧ Finite ↥(center J ⊓ N) := by
  rw [finite_iff_finite_and_finiteIndex ((center J ⊓ N).subgroupOf (centralizer (Γ : Set J) ⊓ N)),
    ← isFiniteRelIndex_iff_finiteIndex, ← isEllipticIn_def, and_comm,
    (subgroupOfEquivOfLe (inf_le_inf_right N (center_le_centralizer _))).toEquiv.finite_iff]

/-- The whole group is elliptic in each of its subgroups. -/
@[simp]
theorem isEllipticIn_top_left : IsEllipticIn (⊤ : Subgroup J) N :=
  isEllipticIn_of_centralizer_inf_le <| by
    rw [coe_top, centralizer_univ]
    exact inf_le_left

/-- A subgroup that contains an elliptic subgroup is elliptic. -/
theorem IsEllipticIn.mono (h : IsEllipticIn Γ N) (hΓ : Γ ≤ Γ') : IsEllipticIn Γ' N :=
  have := isEllipticIn_def.mp h
  isFiniteRelIndex_of_le_right _ (inf_le_inf_right N (centralizer_le hΓ))

/-- A subgroup that is elliptic in `N` is elliptic in each subgroup of `N`. -/
theorem IsEllipticIn.anti (h : IsEllipticIn Γ N) (hN : N' ≤ N) : IsEllipticIn Γ N' := by
  rw [isEllipticIn_iff_isFiniteRelIndex_center] at h ⊢
  exact isFiniteRelIndex_of_le_right _ (inf_le_inf_left _ hN)

/-- Ellipticity in `N` depends on `N` only up to finite index. For example `N` can be replaced by
the points of the identity component of an algebraic group. -/
theorem isEllipticIn_iff_of_isFiniteRelIndex (hN : N' ≤ N) [N'.IsFiniteRelIndex N] :
    IsEllipticIn Γ N' ↔ IsEllipticIn Γ N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.anti hN⟩
  rw [isEllipticIn_iff_isFiniteRelIndex_center] at h ⊢
  have hC : (centralizer (Γ : Set J) ⊓ N').IsFiniteRelIndex (centralizer (Γ : Set J) ⊓ N) := by
    have := isFiniteRelIndex_of_le_right N' (inf_le_right : centralizer (Γ : Set J) ⊓ N ≤ N)
    exact (isFiniteRelIndex_of_le_left (H := centralizer (Γ : Set J) ⊓ N) _ inf_le_left).inf this
  exact h.trans hC

section Map

variable {f : J →* J'}

/-- If the kernel of `f` is disjoint from `[N, J]`, then an element of `N` commutes with an element
of `J` exactly when their images commute. -/
theorem commute_map_iff_of_disjoint (h : Disjoint f.ker ⁅N, ⊤⁆) {n g : J} (hn : n ∈ N) :
    Commute (f n) (f g) ↔ Commute n g := by
  refine ⟨fun hng ↦ ?_, fun hng ↦ hng.map f⟩
  rw [← commutatorElement_eq_one_iff_commute] at hng ⊢
  exact disjoint_def.mp h (by rw [f.mem_ker, map_commutatorElement, hng])
    (commutator_mem_commutator hn (mem_top g))

/-- If the kernel of `f` is disjoint from `[N, J]`, then its elements in `N` are central. -/
theorem ker_inf_le_center_of_disjoint (h : Disjoint f.ker ⁅N, ⊤⁆) : f.ker ⊓ N ≤ center J :=
  fun z hz ↦ mem_center_iff.mpr fun g ↦ ((commute_map_iff_of_disjoint h hz.2).mp
    (by rw [f.mem_ker.mp hz.1]; exact .one_left _)).eq.symm

/-- If the kernel of `f` is disjoint from `[N, J]`, then `f` maps the centralizer of `Γ` in `N` onto
the centralizer of `f Γ` in `f N`. -/
theorem map_centralizer_inf_eq_of_disjoint (h : Disjoint f.ker ⁅N, ⊤⁆) :
    (centralizer (Γ : Set J) ⊓ N).map f = centralizer (Γ.map f : Set J') ⊓ N.map f := by
  refine le_antisymm (le_inf ?_ (map_mono inf_le_right)) ?_
  · rintro _ ⟨z, ⟨hz, -⟩, rfl⟩ _ ⟨γ, hγ, rfl⟩
    exact (Commute.map (hz γ hγ) f).eq
  · rintro _ ⟨hz, z, hzN, rfl⟩
    exact mem_map_of_mem f ⟨fun γ hγ ↦ ((commute_map_iff_of_disjoint h hzN).mp
      (hz _ (mem_map_of_mem f hγ)).symm).eq.symm, hzN⟩

/-- If `f` is surjective with kernel disjoint from `[N, J]`, then `f` maps the elements of `N` that
are central in `J` onto the elements of `f N` that are central in `J'`. -/
theorem map_center_inf_eq_of_disjoint (hf : Function.Surjective f) (h : Disjoint f.ker ⁅N, ⊤⁆) :
    (center J ⊓ N).map f = center J' ⊓ N.map f := by
  rw [← centralizer_univ, ← centralizer_univ, ← coe_top, map_centralizer_inf_eq_of_disjoint h,
    map_top_of_surjective f hf, coe_top]

/-- If `f` is surjective with kernel disjoint from `[N, J]`, then an element of `N` is central
exactly when its image is. -/
theorem map_mem_center_iff_of_disjoint (hf : Function.Surjective f) (h : Disjoint f.ker ⁅N, ⊤⁆)
    {z : J} (hz : z ∈ N) : f z ∈ center J' ↔ z ∈ center J := by
  rw [mem_center_iff, mem_center_iff, hf.forall]
  exact forall_congr' fun g ↦ eq_comm.trans ((commute_map_iff_of_disjoint h hz).trans eq_comm)

/-- **The group `𝒮` along a surjection.** If `f` is surjective with kernel disjoint from `[N, J]`,
then it induces an isomorphism from `𝒮` for `Γ` and `N` to `𝒮` for their images. For example `f` can
be the surjection between two forms `M ⋊ W → M ⋊ W'` of the `L`-group. -/
noncomputable def centralizerModCenterMapEquiv (hf : Function.Surjective f)
    (h : Disjoint f.ker ⁅N, ⊤⁆) :
    CentralizerModCenter Γ N ≃* CentralizerModCenter (Γ.map f) (N.map f) :=
  let p : ↥(centralizer (Γ : Set J) ⊓ N) →* ↥(centralizer (Γ.map f : Set J') ⊓ N.map f) :=
    (f.comp (Subgroup.subtype _)).codRestrict _ fun z ↦
      (map_centralizer_inf_eq_of_disjoint h).le (mem_map_of_mem f z.property)
  have hp (z) : p z ∈ (center J' ⊓ N.map f).subgroupOf (centralizer (Γ.map f : Set J') ⊓ N.map f) ↔
      z ∈ (center J ⊓ N).subgroupOf (centralizer (Γ : Set J) ⊓ N) := by
    rw [mem_subgroupOf, mem_subgroupOf, mem_inf, mem_inf,
      and_iff_left (mem_inf.mp z.property).2, and_iff_left (mem_inf.mp (p z).property).2]
    exact map_mem_center_iff_of_disjoint hf h (mem_inf.mp z.property).2
  MulEquiv.ofBijective (QuotientGroup.map ((center J ⊓ N).subgroupOf _)
    ((center J' ⊓ N.map f).subgroupOf _) p
      (IsMemLE.le_iff_mem_imp_mem.mpr fun {z} hz ↦ mem_comap.mpr ((hp z).mpr hz))) <| by
    constructor
    · refine (injective_iff_map_eq_one _).mpr fun z ↦ ?_
      induction z using QuotientGroup.induction_on with
      | H z =>
        rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
        exact (hp z).mp
    · refine QuotientGroup.map_surjective_of_surjective _ _ _
        ((QuotientGroup.mk'_surjective _).comp fun y ↦ ?_) _
      obtain ⟨z, hz, hzy⟩ := (map_centralizer_inf_eq_of_disjoint h).ge y.property
      exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩

/-- The isomorphism `Subgroup.centralizerModCenterMapEquiv` is induced by `f`. -/
@[simp]
theorem centralizerModCenterMapEquiv_mk (hf : Function.Surjective f) (h : Disjoint f.ker ⁅N, ⊤⁆)
    (z : ↥(centralizer (Γ : Set J) ⊓ N)) :
    centralizerModCenterMapEquiv hf h (z : CentralizerModCenter Γ N) =
      ((⟨f z, (map_centralizer_inf_eq_of_disjoint h).le (mem_map_of_mem f z.property)⟩ :
        ↥(centralizer (Γ.map f : Set J') ⊓ N.map f)) : CentralizerModCenter (Γ.map f) (N.map f)) :=
  (rfl)

/-- **Ellipticity along a surjection.** If `f` is surjective with kernel disjoint from `[N, J]`,
then `f Γ` is elliptic in `f N` exactly when `Γ` is elliptic in `N`. -/
theorem isEllipticIn_map_iff_of_surjective (hf : Function.Surjective f)
    (h : Disjoint f.ker ⁅N, ⊤⁆) : IsEllipticIn (Γ.map f) (N.map f) ↔ IsEllipticIn Γ N := by
  rw [isEllipticIn_iff_finite, isEllipticIn_iff_finite,
    (centralizerModCenterMapEquiv (Γ := Γ) hf h).toEquiv.finite_iff]

/-- Ellipticity is invariant under isomorphisms of the ambient group. -/
@[simp]
theorem isEllipticIn_map_iff (e : J ≃* J') :
    IsEllipticIn (Γ.map (e : J →* J')) (N.map (e : J →* J')) ↔ IsEllipticIn Γ N :=
  isEllipticIn_map_iff_of_surjective e.surjective <| by
    rw [(MonoidHom.ker_eq_bot_iff _).mpr e.injective]
    exact disjoint_bot_left

end Map

/-- If `g` normalizes `N`, then conjugation by `g` preserves ellipticity in `N`. In particular
ellipticity of a Langlands parameter depends only on its class up to conjugation by the dual
group. -/
theorem isEllipticIn_map_conj_iff {g : J} (hg : g ∈ normalizer (N : Set J)) :
    IsEllipticIn (Γ.map (MulAut.conj g : J →* J)) N ↔ IsEllipticIn Γ N := by
  rw [← isEllipticIn_map_iff (Γ := Γ) (N := N) (MulAut.conj g),
    mem_normalizer_iff_map_conj_eq.mp hg]

/-- If `N` is commutative and generates `J` together with `Γ`, then `Γ` is elliptic in `N`: an
element of `N` that commutes with `Γ` is already central. This is why every Langlands parameter of
a torus is elliptic. -/
theorem isEllipticIn_of_sup_eq_top [IsMulCommutative N] (h : Γ ⊔ N = ⊤) : IsEllipticIn Γ N := by
  refine isEllipticIn_of_centralizer_inf_le fun z hz ↦ ?_
  have hz' : (⊤ : Subgroup J) ≤ centralizer {z} := by
    rw [← h, sup_le_iff]
    refine ⟨fun γ hγ ↦ mem_centralizer_singleton_iff.mpr (hz.1 γ hγ), fun n hn ↦ ?_⟩
    exact mem_centralizer_singleton_iff.mpr (le_centralizer N hz.2 n hn)
  exact mem_center_iff.mpr fun g ↦ mem_centralizer_singleton_iff.mp (hz' (mem_top g))

/-- If a homomorphism `f : A → N` has values that commute with an elliptic subgroup, then the
elements of `A` with central image form a subgroup of finite index. For example `f` can be a
cocharacter `kˣ → N`. -/
theorem IsEllipticIn.finiteIndex_comap_center (h : IsEllipticIn Γ N) {A : Type*} [Group A]
    {f : A →* J} (hΓ : f.range ≤ centralizer (Γ : Set J)) (hN : f.range ≤ N) :
    ((center J).comap f).FiniteIndex := by
  rw [isEllipticIn_iff_isFiniteRelIndex_center] at h
  have := isFiniteRelIndex_of_le_right (center J) (le_inf hΓ hN)
  rwa [MonoidHom.range_eq_map, ← isFiniteRelIndex_comap_iff, isFiniteRelIndex_top_iff] at this

end Subgroup
