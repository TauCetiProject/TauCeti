/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Coset.Basic
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Conjugating subgroups and joining with a normalizing subgroup

Mathlib writes the conjugate `sHs⁻¹` of a subgroup `H` of a group `G` as the pointwise scalar
action `MulAut.conj s • H`.  This file records the membership criterion for that subgroup; the
laws making `s ↦ MulAut.conj s • (-)` an action of `G`, on subgroups as on any type on which
`MulAut G` acts, are in `TauCeti.Algebra.Group.Action.End`.

`Subgroup.mem_pointwise_smul_iff_inv_smul_mem` fixes the orientation: membership of `x` in
`MulAut.conj s • H` is `s⁻¹ * x * s ∈ H`, so `MulAut.conj s • H` is `sHs⁻¹` and not `s⁻¹Hs`.
`TauCeti.mem_conj_smul` pins that reading in the form the conjugate representation
(`TauCeti.RepresentationTheory.Induction.Conjugate`) and the Mackey subgroup
(`TauCeti.RepresentationTheory.Induction.Mackey.Subgroup`) consume, so neither can be silently
orientation-reversed.

When `K` normalizes `H`, Mathlib computes the carrier of the join `H ⊔ K` as the pointwise product
`H * K` (`Subgroup.coe_mul_of_right_le_normalizer_left`). This file also records the elementwise
form of that computation: every element of `H ⊔ K` is a product `x * t` with `x ∈ H` and `t ∈ K`.

## Main statements

* `TauCeti.mem_conj_smul`: membership in `sHs⁻¹` is `s⁻¹ * x * s ∈ H`.
* `TauCeti.mul_mem_mul_subgroup_iff`: right multiplication by an element of `H` preserves
  `s * H`.
* `TauCeti.card_conj_smul_eq`: conjugation preserves the number of elements of a subgroup.
* `TauCeti.map_conj_eq_conj_smul`: the image of `H` under the inner automorphism of `s` is
  `MulAut.conj s • H`, which converts Mathlib's statements phrased with `Subgroup.map`, such as
  `MulAction.stabilizer_smul_eq_stabilizer_map_conj` and `Ideal.inertia_smul`, to this convention.
* `Subgroup.conjAct_inv_smul_inf_conjAct_smul`, `Subgroup.conjAct_inv_smul_inf_conjAct_smul_le`:
  the intersection `U ∩ gUg⁻¹`, conjugated back by `g⁻¹`, is `g⁻¹Ug ∩ U`, so it lies in `U`.
* `Subgroup.subset_mul_inf_of_subset_mul`: if `V ≤ U` and `U ⊆ V K`, then `U ⊆ V (U ∩ K)`.
* `Subgroup.subset_mul_comm`: a subgroup lies in `J L` exactly when it lies in `L J`.
* `Subgroup.equivSMul_conj_symm_apply_coe`: pulling an element of `sHs⁻¹` back to `H` along
  `Subgroup.equivSMul (MulAut.conj s) H` is conjugation by `s⁻¹`.
* `Subgroup.mem_sup_of_right_le_normalizer_left`: if `K` normalizes `H`, an element of `H ⊔ K` is
  a product of an element of `H` followed by an element of `K`.
* `Subgroup.mem_sup_range_iff_of_le_normalizer` tests membership in `H ⊔ f.range` by multiplying
  on the right by a value of `f` when its range normalizes `H`.
* `Subgroup.exists_mul_eq_of_mul_eq_univ`: if `G = H K`, every element of `G` is a product of an
  element of `H` followed by an element of `K`.
* `Subgroup.conj_smul_eq_of_conj_smul_subgroupOf_eq`: subgroups of `L` that are conjugate inside
  `L` are conjugate in `G`.
* `Subgroup.conj_smul_sup_eq_sup_of_map_mk'`, `Subgroup.exists_conj_smul_eq_of_map_mk'`: if the
  images of `H` and `K` in `G ⧸ Q` are conjugate by the image of `g`, then `gHg⁻¹ ⊔ Q = K ⊔ Q`;
  so subgroups containing `Q` with conjugate images in `G ⧸ Q` are conjugate.
* `Subgroup.mem_smul_set_iff_exists_smul_mem`: a point lies in the translate `H • t` of a set by a
  subgroup exactly when some element of `H` moves it into `t`.
* `TauCeti.inv_mul_mem_of_mem_smul_set` and `TauCeti.div_mem_of_mem_smul_set` (with additive
  versions `TauCeti.neg_add_mem_of_mem_vadd_set` and `TauCeti.sub_mem_of_mem_vadd_set`): two
  elements in the same left coset `g • (H : Set G)` satisfy `x⁻¹ * y ∈ H`, and `x / y ∈ H` in a
  commutative group.
* `Subgroup.Normal.pow_subset_pow_smul_of_subset_smul` (with additive version
  `AddSubgroup.Normal.nsmul_subset_nsmul_vadd_of_subset_vadd`): if `S` lies in the coset `g • N` of
  a normal subgroup `N`, then `S ^ t` lies in the coset `g ^ t • N`.
-/

public section

open scoped Pointwise

namespace TauCeti

section Group

variable {G : Type*} [Group G]

/-- Membership in `sHs⁻¹`, in the conjugation convention `MulAut.conj s • H`. -/
@[simp]
theorem mem_conj_smul (s : G) (H : Subgroup G) (x : G) :
    x ∈ (MulAut.conj s • H : Subgroup G) ↔ s⁻¹ * x * s ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp

/-- The image of a subgroup under the inner automorphism of `s` is its conjugate
`MulAut.conj s • H`. -/
theorem map_conj_eq_conj_smul (s : G) (H : Subgroup G) :
    H.map (MulAut.conj s : G →* G) = MulAut.conj s • H :=
  -- The pointwise action of `MulAut G` on subgroups is defined as `Subgroup.map`.
  (rfl)

/-- Conjugation preserves the number of elements of a subgroup. -/
theorem card_conj_smul_eq (s : G) (H : Subgroup G) :
    Nat.card (MulAut.conj s • H : Subgroup G) = Nat.card H :=
  Nat.card_congr (Subgroup.equivSMul (MulAut.conj s) H).toEquiv.symm

/-- The image of a finite subgroup under a pointwise action, such as its conjugate
`MulAut.conj s • H`, is finite. -/
instance {α : Type*} [Group α] [MulDistribMulAction α G] (a : α) (H : Subgroup G) [Finite H] :
    Finite (a • H : Subgroup G) :=
  Finite.of_equiv _ (Subgroup.equivSMul a H).toEquiv

/-- Right multiplication by an element of `H` preserves the set `s * H`. -/
@[to_additive /-- Right addition of an element of `H` preserves the set `s + H`. -/]
theorem mul_mem_mul_subgroup_iff {s : Set G} {H : Subgroup G} {g m : G} (hm : m ∈ H) :
    g * m ∈ s * (H : Set G) ↔ g ∈ s * (H : Set G) := by
  refine ⟨fun ⟨k, hk, u, hu, h⟩ ↦ ⟨k, hk, u * m⁻¹, H.mul_mem hu (H.inv_mem hm), ?_⟩,
    fun ⟨k, hk, u, hu, h⟩ ↦ ⟨k, hk, u * m, H.mul_mem hu hm, ?_⟩⟩
  · dsimp only at h ⊢
    rw [← mul_assoc, h, mul_inv_cancel_right]
  · dsimp only at h ⊢
    rw [← mul_assoc, h]

/-- Two elements of the same left coset `g • (H : Set G)` satisfy `x⁻¹ * y ∈ H`. -/
@[to_additive /-- Two elements of the same left additive coset `g +ᵥ (H : Set G)` satisfy
`-x + y ∈ H`. -/]
theorem inv_mul_mem_of_mem_smul_set {S : Type*} [SetLike S G] [SubgroupClass S G]
    {H : S} {g x y : G} (hx : x ∈ g • (H : Set G)) (hy : y ∈ g • (H : Set G)) : x⁻¹ * y ∈ H := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe] at hx hy
  simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using mul_mem (inv_mem hx) hy

end Group

/-- Two elements of the same left coset `g • (H : Set G)` in a commutative group satisfy
`x / y ∈ H`. -/
@[to_additive /-- Two elements of the same left additive coset `g +ᵥ (H : Set G)` in an additive
commutative group satisfy `x - y ∈ H`. -/]
theorem div_mem_of_mem_smul_set {G S : Type*} [CommGroup G] [SetLike S G] [SubgroupClass S G]
    {H : S} {g x y : G} (hx : x ∈ g • (H : Set G)) (hy : y ∈ g • (H : Set G)) : x / y ∈ H := by
  rw [div_eq_inv_mul]
  exact inv_mul_mem_of_mem_smul_set hy hx

end TauCeti

namespace Subgroup

/-- Pulling an element of `gHg⁻¹` back to `H` along `equivSMul (MulAut.conj g) H` is conjugation
by `g⁻¹`. -/
theorem equivSMul_conj_symm_apply_coe {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (x : ↥(MulAut.conj g • H)) :
    ((equivSMul (MulAut.conj g) H).symm x : G) = g⁻¹ * x * g :=
  (equivSMul_symm_apply_coe _ _ _).trans (MulAut.conj_inv_apply g x)

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- An element of `H ⊔ K` is a product of an element of `H` followed by an element of `K`, as soon
as `K` normalizes `H`. -/
@[to_additive /-- An element of `H ⊔ K` is a sum of an element of `H` followed by an element of
`K`, as soon as `K` normalizes `H`. -/]
theorem mem_sup_of_right_le_normalizer_left (hLE : K ≤ normalizer (H : Set G)) {g : G} :
    g ∈ H ⊔ K ↔ ∃ x ∈ H, ∃ t ∈ K, x * t = g := by
  rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left H K hLE, Set.mem_mul]
  simp only [SetLike.mem_coe]

/-- If the range of `f` normalizes `H`, an element belongs to their join exactly when
right multiplication by some value of `f` takes it into `H`. -/
theorem mem_sup_range_iff_of_le_normalizer {D : Type*} [Group D] {f : D →* G}
    (hLE : f.range ≤ normalizer H) {g : G} :
    g ∈ H ⊔ f.range ↔ ∃ d, g * f d ∈ H := by
  rw [mem_sup_of_right_le_normalizer_left hLE]
  constructor
  · rintro ⟨x, hx, _, ⟨d, rfl⟩, rfl⟩
    exact ⟨d⁻¹, by rw [map_inv, mul_inv_cancel_right]; exact hx⟩
  · rintro ⟨d, hd⟩
    exact ⟨_, hd, _, ⟨d⁻¹, rfl⟩, by rw [map_inv, mul_inv_cancel_right]⟩

/-- The intersection of `U` with its conjugate `gUg⁻¹`, translated back by `g⁻¹`, is
`g⁻¹Ug ∩ U`. -/
theorem conjAct_inv_smul_inf_conjAct_smul (U : Subgroup G) (g : G) :
    ConjAct.toConjAct g⁻¹ • (U ⊓ ConjAct.toConjAct g • U) = ConjAct.toConjAct g⁻¹ • U ⊓ U := by
  rw [smul_inf, map_inv, inv_smul_smul]

/-- The intersection of `U` with its conjugate `gUg⁻¹`, translated back by `g⁻¹`, lies in `U`. -/
theorem conjAct_inv_smul_inf_conjAct_smul_le (U : Subgroup G) (g : G) :
    ConjAct.toConjAct g⁻¹ • (U ⊓ ConjAct.toConjAct g • U) ≤ U :=
  (conjAct_inv_smul_inf_conjAct_smul U g).trans_le inf_le_right

/-- If `V ≤ U` and `U` is covered by the products `V K`, then it is covered by the products
`V (U ∩ K)`, since `V (K ∩ U) = V K ∩ U` (`Subgroup.mul_inf_assoc`). -/
theorem subset_mul_inf_of_subset_mul {U V : Subgroup G} (hle : V ≤ U)
    (h : (U : Set G) ⊆ V * K) : (U : Set G) ⊆ V * (U ⊓ K : Subgroup G) := by
  rw [inf_comm, mul_inf_assoc V K U hle]
  exact Set.subset_inter h subset_rfl

/-- A subgroup lies in the products `J L` exactly when it lies in the products `L J`: inversion
maps the one set of products onto the other and preserves every subgroup. -/
@[to_additive /-- An additive subgroup lies in the sums `J + L` exactly when it lies in the sums
`L + J`. -/]
theorem subset_mul_comm {J L : Subgroup G} :
    (K : Set G) ⊆ (J : Set G) * L ↔ (K : Set G) ⊆ (L : Set G) * J := by
  rw [← Set.inv_subset_inv, mul_inv_rev, inv_coe_set, inv_coe_set, inv_coe_set]

/-- If `G = H K`, every element of `G` is a product of an element of `H` followed by an element of
`K`. -/
@[to_additive /-- If `G = H + K`, every element of `G` is a sum of an element of `H` followed by an
element of `K`. -/]
theorem exists_mul_eq_of_mul_eq_univ (hHK : (H : Set G) * (K : Set G) = Set.univ) (g : G) :
    ∃ (h : H) (k : K), (h * k : G) = g := by
  obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.1 (by rw [hHK]; exact Set.mem_univ g)
  exact ⟨⟨h, hh⟩, ⟨k, hk⟩, rfl⟩

/-- A point lies in the translate `H • t` of a set `t` by a subgroup `H` exactly when some element
of `H` moves it into `t`. -/
@[to_additive /-- A point lies in the translate `H +ᵥ t` of a set `t` by an additive subgroup `H`
exactly when some element of `H` moves it into `t`. -/]
theorem mem_smul_set_iff_exists_smul_mem {α : Type*} [MulAction G α] {t : Set α} {x : α} :
    x ∈ (H : Set G) • t ↔ ∃ g ∈ H, g • x ∈ t := by
  rw [Set.mem_smul]
  constructor
  · rintro ⟨g, hg, y, hy, rfl⟩
    exact ⟨g⁻¹, H.inv_mem hg, by rwa [inv_smul_smul]⟩
  · rintro ⟨g, hg, hx⟩
    exact ⟨g⁻¹, H.inv_mem hg, g • x, hx, inv_smul_smul g x⟩

/-- If a set `S` lies in the left coset `g • N` of a normal subgroup `N`, then every product of `t`
elements of `S` lies in the coset `g ^ t • N`. -/
@[to_additive /-- If a set `S` lies in the left coset `g +ᵥ N` of a normal additive subgroup `N`,
then every sum of `t` elements of `S` lies in the coset `t • g +ᵥ N`. -/]
theorem Normal.pow_subset_pow_smul_of_subset_smul {N : Subgroup G} (hN : N.Normal) {S : Set G}
    {g : G} (h : S ⊆ g • (N : Set G)) (t : ℕ) : S ^ t ⊆ g ^ t • (N : Set G) := by
  -- The coset `a • N` is the fibre over `a` of the quotient map `G → G ⧸ N`, a homomorphism.
  have hfib (a : G) : a • (N : Set G) = QuotientGroup.mk' N ⁻¹' {(a : G ⧸ N)} := by
    ext x
    rw [← QuotientGroup.eq_class_eq_leftCoset, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, QuotientGroup.mk'_apply]
  rw [hfib] at h
  rw [hfib, QuotientGroup.mk_pow, ← Set.singleton_pow]
  exact (Set.pow_subset_pow_left h).trans (Set.preimage_pow_subset _ _ t)

/-- Subgroups `X, Y ≤ L` whose versions in `L` are conjugate by `y ∈ L` are conjugate by `y` in
`G`. -/
theorem conj_smul_eq_of_conj_smul_subgroupOf_eq {L X Y : Subgroup G} (hX : X ≤ L) (hY : Y ≤ L)
    (y : L) (h : MulAut.conj y • X.subgroupOf L = Y.subgroupOf L) :
    MulAut.conj (y : G) • X = Y := by
  rwa [conj_smul_subgroupOf hX, subgroupOf_inj, inf_of_le_left (conj_smul_le_of_le hX y),
    inf_of_le_left hY] at h

section Quotient

variable {Q : Subgroup G} [Q.Normal]

/-- If the images of `H` and `K` in `G ⧸ Q` are conjugate by the image of `g`, then `gHg⁻¹` and `K`
have the same join with `Q`. -/
theorem conj_smul_sup_eq_sup_of_map_mk' (g : G)
    (h : MulAut.conj (QuotientGroup.mk' Q g) • H.map (QuotientGroup.mk' Q) =
      K.map (QuotientGroup.mk' Q)) :
    MulAut.conj g • H ⊔ Q = K ⊔ Q := by
  have h' := map_map_conj H (QuotientGroup.mk' Q) g
  rw [MulEquiv.toMonoidHom_eq_coe, MulEquiv.toMonoidHom_eq_coe, TauCeti.map_conj_eq_conj_smul,
    TauCeti.map_conj_eq_conj_smul, h] at h'
  have := congrArg (comap (QuotientGroup.mk' Q)) h'
  rwa [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk'] at this

/-- If two subgroups containing a normal subgroup `Q` have conjugate images in `G ⧸ Q`, they are
conjugate. -/
theorem exists_conj_smul_eq_of_map_mk' (hQH : Q ≤ H) (hQK : Q ≤ K) (x : G ⧸ Q)
    (hx : MulAut.conj x • H.map (QuotientGroup.mk' Q) = K.map (QuotientGroup.mk' Q)) :
    ∃ g : G, MulAut.conj g • H = K := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q x
  have hQg : Q ≤ MulAut.conj g • H := by
    rw [← Normal.conj_smul_eq_self g Q]
    exact pointwise_smul_le_pointwise_smul_iff.mpr hQH
  have h := conj_smul_sup_eq_sup_of_map_mk' g hx
  rw [sup_eq_left.mpr hQg, sup_eq_left.mpr hQK] at h
  exact ⟨g, h⟩

end Quotient

end Subgroup
