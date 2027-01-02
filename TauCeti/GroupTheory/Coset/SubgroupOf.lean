/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Support
public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Coset.Basic

/-!
# The coset space of a subgroup inside the coset space of the group

For subgroups `H` and `K` of a group `G`, the inclusion of `H` induces a map
`H ⧸ K.subgroupOf H → G ⧸ K`, sending the coset of `h` to the coset of `h`
(`Subgroup.quotientSubgroupOfToQuotient`). It is injective
(`Subgroup.quotientSubgroupOfToQuotient_injective`). The subgroup `K` need not be contained in `H`.
Mathlib's `Subgroup.quotientSubgroupOfEmbeddingOfLE` and `Subgroup.quotientSubgroupOfMapOfLE`
compare the coset spaces of two subgroups, not of a subgroup and the group.

For `M ≤ H` the fibre of the projection `G ⧸ M → G ⧸ H` over the coset of `k` is the translate by
`k` of the image of `H ⧸ M` (`Subgroup.quotientMapOfLE_eq_mk_iff`).

For right cosets, that is orbits of the left multiplication action, `Subgroup.quotientMk_out_mul`
says that the coset `K (h * g)` depends on `h : H` only through its coset in the orbit space of
`K.subgroupOf H`.

If a right `K`-invariant function on `G` is supported on finitely many left cosets of `K`, then on
every translate `g H` it is supported on finitely many cosets of `K.subgroupOf H`
(`Subgroup.finite_support_apply_mul_out`), and it is nonzero somewhere on only finitely many of the
members of a family of translates `g H` of a subset `H` for which the sets `g H K` are pairwise
disjoint (`Subgroup.finite_setOf_exists_apply_mul_ne_zero`).
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` induced by the inclusion of a subgroup `H` of `G`: the
case of the inclusion `H.subtype` in `TauCeti.QuotientGroup.mapComap`, as `K.subgroupOf H` is by
definition `K.comap H.subtype`. -/
def quotientSubgroupOfToQuotient (K H : Subgroup G) : H ⧸ K.subgroupOf H → G ⧸ K :=
  TauCeti.QuotientGroup.mapComap H.subtype K

/-- The induced map is `TauCeti.QuotientGroup.mapComap` along the inclusion of `H`. The two sides
have the same type because `K.subgroupOf H` is by definition `K.comap H.subtype`. -/
theorem quotientSubgroupOfToQuotient_eq_mapComap (K H : Subgroup G) :
    quotientSubgroupOfToQuotient K H = TauCeti.QuotientGroup.mapComap H.subtype K :=
  (rfl)

/-- The induced map sends the coset of `h` to the coset of `h`. -/
@[simp]
theorem quotientSubgroupOfToQuotient_apply_mk (K H : Subgroup G) (h : H) :
    quotientSubgroupOfToQuotient K H (h : H ⧸ K.subgroupOf H) = ((h : G) : G ⧸ K) :=
  TauCeti.QuotientGroup.mapComap_mk H.subtype K h

/-- The induced map is compatible with the projections `H → H ⧸ K.subgroupOf H` and `G → G ⧸ K`. -/
theorem quotientSubgroupOfToQuotient_comp_mk (K H : Subgroup G) :
    quotientSubgroupOfToQuotient K H ∘ (QuotientGroup.mk : H → H ⧸ K.subgroupOf H) =
      (QuotientGroup.mk : G → G ⧸ K) ∘ Subtype.val :=
  funext (quotientSubgroupOfToQuotient_apply_mk K H)

/-- The map `H ⧸ K.subgroupOf H → G ⧸ K` is injective. -/
theorem quotientSubgroupOfToQuotient_injective (K H : Subgroup G) :
    Function.Injective (quotientSubgroupOfToQuotient K H) :=
  TauCeti.QuotientGroup.injective_mapComap H.subtype K

/-- **The fibres of the projection `G ⧸ M → G ⧸ H`** for `M ≤ H`: the fibre over the coset of `k` is
the translate by `k` of the image of `H ⧸ M`. -/
theorem quotientMapOfLE_eq_mk_iff {M H : Subgroup G} (h : M ≤ H) {c : G ⧸ M} {k : G} :
    quotientMapOfLE h c = k ↔
      ∃ q : H ⧸ M.subgroupOf H, k • quotientSubgroupOfToQuotient M H q = c := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [quotientMapOfLE_apply_mk, eq_comm, QuotientGroup.eq]
  refine ⟨fun hk ↦ ⟨((⟨_, hk⟩ : H) : H ⧸ M.subgroupOf H), ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  · rw [quotientSubgroupOfToQuotient_apply_mk, MulAction.Quotient.smul_coe, smul_eq_mul,
      mul_inv_cancel_left]
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [quotientSubgroupOfToQuotient_apply_mk, MulAction.Quotient.smul_coe, smul_eq_mul,
      QuotientGroup.eq] at hq
    simpa [mul_assoc] using H.mul_mem x.property (h hq)

/-- For `M ≤ H`, the preimage in `G` of the image in `G ⧸ H` of a subset `C` of `G ⧸ M` is the union
over `H ⧸ M` of the preimages of `C` under the orbit maps. -/
theorem preimage_mk_image_quotientMapOfLE {M H : Subgroup G} (h : M ≤ H) (C : Set (G ⧸ M)) :
    (QuotientGroup.mk : G → G ⧸ H) ⁻¹' (quotientMapOfLE h '' C) =
      ⋃ q : H ⧸ M.subgroupOf H, (fun k : G ↦ k • quotientSubgroupOfToQuotient M H q) ⁻¹' C := by
  ext k
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, quotientMapOfLE_eq_mk_iff h]
  exact ⟨fun ⟨_, hc, q, hq⟩ ↦ ⟨q, hq ▸ hc⟩, fun ⟨q, hq⟩ ↦ ⟨_, hq, q, rfl⟩⟩

/-- The right coset `K (h * g)` depends on `h : H` only through the right coset of `h` for
`K.subgroupOf H`: the chosen representative of that coset gives the same coset. -/
@[to_additive /-- The right coset `K + (h + g)` depends on `h : H` only through the right coset of
`h` for `K.addSubgroupOf H`: the chosen representative of that coset gives the same coset. -/]
theorem quotientMk_out_mul {K H : Subgroup G} (h : H) (g : G) :
    Quotient.mk (MulAction.orbitRel K G)
        ((Quotient.mk (MulAction.orbitRel (K.subgroupOf H) H) h).out * g) =
      Quotient.mk (MulAction.orbitRel K G) (h * g) := by
  obtain ⟨a, ha⟩ := TauCeti.MulAction.exists_smul_out_eq (G := K.subgroupOf H) (y := h) rfl
  refine (Quotient.sound
    (MulAction.mem_orbit_iff.2 ⟨⟨(a : H), mem_subgroupOf.1 a.property⟩, ?_⟩)).symm
  conv_rhs => rw [← ha]
  simp [Subgroup.smul_def, mul_assoc]

/-- Let `f` be right `K`-invariant and supported on finitely many left cosets of `K`. For a subgroup
`H` and `g : G`, only finitely many cosets of `K.subgroupOf H` in `H` contribute to the sum of
`f (g * h)` over `h ∈ H ⧸ K.subgroupOf H`. -/
@[to_additive /-- Let `f` be right `K`-invariant and supported on finitely many left cosets of `K`.
For a subgroup `H` and `g : G`, only finitely many cosets of `K.addSubgroupOf H` in `H` contribute
to the sum of `f (g + h)` over `h ∈ H ⧸ K.addSubgroupOf H`. -/]
theorem finite_support_apply_mul_out {A : Type*} [Zero A] {K : Subgroup G}
    {f : G → A} (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (Function.support fun q : G ⧸ K ↦ f q.out).Finite) (H : Subgroup G) (g : G) :
    (Function.support fun h : H ⧸ K.subgroupOf H ↦ f (g * (h.out : G))).Finite := by
  refine ((QuotientGroup.finite_support_comp_inv_mul hf hf_fin g⁻¹).preimage
    (f := fun h : H ⧸ K.subgroupOf H ↦ ((h.out : G) : G ⧸ K)) fun _ _ _ _ h ↦
      QuotientGroup.eq_of_out_inv_mul_out_mem (QuotientGroup.eq.1 h)).subset fun h hh ↦ ?_
  have hout := QuotientGroup.apply_out_mk (H := K) (f := fun x ↦ f (g * x))
    (fun x k hk ↦ by rw [← mul_assoc, hf _ k hk]) (h.out : G)
  simpa only [Set.mem_preimage, Function.mem_support, inv_inv, hout] using hh

/-- Let `H` be a subset of `G` and `t` a family of elements of `G` such that the sets `t a * H * K`
are pairwise disjoint. If a right `K`-invariant function `f` on `G` is supported on finitely many
left cosets of `K`, then for only finitely many `a` is `f` nonzero somewhere on `t a * H`. -/
@[to_additive /-- Let `H` be a subset of `G` and `t` a family of elements of `G` such that the sets
`t a + H + K` are pairwise disjoint. If a right `K`-invariant function `f` on `G` is supported on
finitely many left cosets of `K`, then for only finitely many `a` is `f` nonzero somewhere on
`t a + H`. -/]
theorem finite_setOf_exists_apply_mul_ne_zero {Λ A : Type*} [Zero A] {K : Subgroup G} {H : Set G}
    {t : Λ → G} (ht : ∀ ⦃a b u u'⦄, u ∈ H → u' ∈ H → (t a * u)⁻¹ * (t b * u') ∈ K → a = b)
    {f : G → A}
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (Function.support fun q : G ⧸ K ↦ f q.out).Finite) :
    {a : Λ | ∃ u ∈ H, f (t a * u) ≠ 0}.Finite := by
  choose! u hu using fun a (ha : a ∈ {a : Λ | ∃ u ∈ H, f (t a * u) ≠ 0}) ↦ ha
  refine Set.Finite.of_finite_image (f := fun a ↦ ((t a * u a : G) : G ⧸ K)) (hf_fin.subset ?_)
    fun a ha b hb hab ↦ ht (hu a ha).1 (hu b hb).1 (QuotientGroup.eq.1 hab)
  rintro _ ⟨a, ha, rfl⟩
  exact (QuotientGroup.apply_out_mk hf _).trans_ne (hu a ha).2

end Subgroup
