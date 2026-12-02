/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Complement.Basic
public import TauCeti.Algebra.Group.Subgroup.ModularLaw
public import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Algebra.Group.Subgroup.Normalizer

/-!
# Local complements of subgroups

A local complement of `N` in `H` is a subgroup `K` with `N ⊓ K = ⊥` and `N ⊔ K = H`.
Normality of `N` in `H` is then equivalent to `K` normalizing `N`, and in that case `K` is
equivalently a complement of `N.subgroupOf H` inside `H`.
In particular every element of `H` has a unique decomposition as a product from `N` and `K`.
The right component is a homomorphism with kernel `N.subgroupOf H`; the left component
is a projection satisfying the conjugation-twisted product law `leftProjection_mul_eq`, without
any assertion that it is a homomorphism. Restricting a local complement to an intermediate
subgroup containing `N` restricts both projections, and on `⊤` the local decomposition and
projections agree with Mathlib's global complement decomposition. For `N` normal in `G`,
conjugating a local complement `K` of `N` in `H` by `g` gives a local complement of `N` in
`g H g⁻¹` whose left projection is `x ↦ g • c (g⁻¹ * x * g)`, where `c` is the left projection
along `K` and `G` acts on `N` by conjugation. Every conjugate of a global complement `K` of `N`
is already a conjugate of `K` by an element of `N`.

A global complement `K` of `N` also restricts to a complement of `N.subgroupOf L` in any subgroup
`L ≥ K` (`Subgroup.IsComplement'.subgroupOf_of_le`). If the order of `N` is coprime to its
index, so is the order of `N ⊓ L` to its index in such an `L`
(`Subgroup.IsComplement'.coprime_card_subgroupOf_of_le`, through
`Subgroup.coprime_card_subgroupOf_of_index_eq`). The complement `K` is also carried to a complement
by a surjective homomorphism whose kernel lies in `N` or in `K`
(`Subgroup.IsComplement'.map_of_ker_le_left`, `Subgroup.IsComplement'.map_of_ker_le_right`).

These constructions reuse Mathlib's `Subgroup.IsComplement.equiv` for global complements.
Restriction of a complement to an intermediate subgroup uses Dedekind's modular law, and local
complements pull back along injective homomorphisms (`Subgroup.exists_isLocalComplement_map_iff`).
Global and local complements transport along a group isomorphism `e : G ≃* G'`
(`Subgroup.isComplement'_map_iff`, `Subgroup.isLocalComplement_map_iff`), and both projections
of a local complement are natural: they commute with `e` and the induced equivalences
`MulEquiv.subgroupMap` (`Subgroup.IsLocalComplement.leftProjection_map_subgroupMap`,
`Subgroup.IsLocalComplement.rightProjection_map_subgroupMap`), compatibly with the identity and
with composition of isomorphisms.
-/

public section

open scoped Pointwise

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G'] {N K H L : Subgroup G}

/-- `K` is a local complement of `N` in `H` if their intersection is trivial and their join is
`H`. Normality is not part of this lattice-theoretic definition. -/
structure IsLocalComplement (N K H : Subgroup G) : Prop where
  /-- The two subgroups meet trivially. -/
  inf_eq_bot : N ⊓ K = ⊥
  /-- The two subgroups generate the specified ambient subgroup. -/
  sup_eq : N ⊔ K = H

/-- The defining intersection and join conditions for a local complement. -/
theorem isLocalComplement_iff : N.IsLocalComplement K H ↔ N ⊓ K = ⊥ ∧ N ⊔ K = H :=
  ⟨fun h => ⟨h.inf_eq_bot, h.sup_eq⟩, fun h => ⟨h.1, h.2⟩⟩

namespace IsLocalComplement

variable (h : N.IsLocalComplement K H)

include h

/-- The first subgroup lies in the ambient subgroup of a local complement. -/
theorem left_le : N ≤ H := h.sup_eq ▸ le_sup_left

/-- The complementary subgroup lies in the ambient subgroup. -/
theorem right_le : K ≤ H := h.sup_eq ▸ le_sup_right

/-- The subgroups in a local complement are disjoint. -/
theorem disjoint : Disjoint N K := disjoint_iff.mpr h.inf_eq_bot

/-- The lattice-theoretic local-complement relation is symmetric. -/
theorem symm : K.IsLocalComplement N H :=
  ⟨inf_comm N K ▸ h.inf_eq_bot, sup_comm N K ▸ h.sup_eq⟩

/-- Injective homomorphisms preserve local complements. -/
theorem map {f : G →* G'} (hf : Function.Injective f) :
    (N.map f).IsLocalComplement (K.map f) (H.map f) := by
  constructor
  · rw [← map_inf _ _ f hf, h.inf_eq_bot, map_bot]
  · rw [← map_sup, h.sup_eq]

/-- When `N` is normal in `H`, the complementary subgroup `K` normalizes `N` in the ambient
group. -/
theorem right_le_normalizer [(N.subgroupOf H).Normal] : K ≤ normalizer (N : Set G) :=
  h.right_le.trans (le_normalizer_of_normal_subgroupOf h.left_le)

/-- Restrict a local complement to an intermediate subgroup containing the normal subgroup. -/
theorem restrict [(N.subgroupOf H).Normal] (hNL : N ≤ L) (hLH : L ≤ H) :
    N.IsLocalComplement (K ⊓ L) L := by
  constructor
  · exact disjoint_iff.mp (h.disjoint.mono_right inf_le_left)
  · rw [inf_comm K L, sup_comm,
      inf_sup_assoc_of_le (coe_mul_of_left_le_normalizer_right _ _ h.right_le_normalizer) hNL,
      sup_comm K N, h.sup_eq, inf_eq_left.mpr hLH]

/-- For a local complement `K` of `N` in `H`, `N` is normal in `H` precisely when `K`
normalizes `N`. -/
theorem normal_subgroupOf_iff_right_le_normalizer :
    (N.subgroupOf H).Normal ↔ K ≤ normalizer (N : Set G) :=
  h.sup_eq ▸ normal_subgroupOf_sup_iff_le_normalizer

end IsLocalComplement

/-- Local complements transport in both directions along a group isomorphism. -/
theorem isLocalComplement_map_iff (e : G ≃* G') :
    (N.map e.toMonoidHom).IsLocalComplement (K.map e.toMonoidHom) (H.map e.toMonoidHom) ↔
      N.IsLocalComplement K H := by
  refine ⟨fun h => ?_, fun h => h.map e.injective⟩
  have hm := h.map (f := e.symm.toMonoidHom) e.symm.injective
  have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x
    exact e.symm_apply_apply x
  simpa only [map_map, he, map_id] using hm

/-- A local complement in `⊤` is a global complement whenever the second subgroup normalizes the
first. -/
theorem isLocalComplement_top_iff_of_le_normalizer (hK : K ≤ normalizer (N : Set G)) :
    N.IsLocalComplement K ⊤ ↔ N.IsComplement' K := by
  constructor
  · intro h
    apply isComplement'_of_disjoint_and_mul_eq_univ h.disjoint
    rw [← coe_mul_of_right_le_normalizer_left N K hK, h.sup_eq, coe_top]
  · intro h
    exact ⟨disjoint_iff.mp h.disjoint, h.sup_eq_top⟩

/-- A local complement in the whole group is a global complement when the first subgroup is
normal. -/
@[simp]
theorem isLocalComplement_top_iff [N.Normal] :
    N.IsLocalComplement K ⊤ ↔ N.IsComplement' K :=
  isLocalComplement_top_iff_of_le_normalizer (N.normalizer_eq_top ▸ le_top)

/-- A conjugate `g K g⁻¹` of a local complement of the normal subgroup `N` in `H` is a local
complement of `N` in `g H g⁻¹`. -/
theorem IsLocalComplement.conj_smul [N.Normal] (h : N.IsLocalComplement K H) (g : G) :
    N.IsLocalComplement (MulAut.conj g • K) (MulAut.conj g • H) := by
  have hN := Normal.conj_smul_eq_self g N
  constructor
  · rw [← hN, ← smul_inf, h.inf_eq_bot, smul_bot]
  · rw [← hN, ← smul_sup, h.sup_eq]

/-- A conjugate `g K g⁻¹` of a local complement of the normal subgroup `N` in `H` by an element
`g ∈ H` is again a local complement of `N` in `H`. -/
theorem IsLocalComplement.conj_smul_of_mem [N.Normal] (h : N.IsLocalComplement K H) {g : G}
    (hg : g ∈ H) : N.IsLocalComplement (MulAut.conj g • K) H := by
  simpa only [conj_smul_eq_self_of_mem hg] using h.conj_smul g

/-- A conjugate of a complement of the normal subgroup `N` is again a complement of `N`. -/
theorem IsComplement'.conj_smul [N.Normal] {D : Subgroup G} (h : N.IsComplement' D) (g : G) :
    N.IsComplement' (MulAut.conj g • D) := by
  rw [← isLocalComplement_top_iff] at h ⊢
  simpa only [conj_smul_eq_self_of_mem (mem_top g)] using h.conj_smul g

/-- Every conjugate of a complement `H` of `N` is conjugate to `H` by an element of `N`, since
`G = N H`. -/
theorem IsComplement'.exists_mem_conj_smul_eq_conj_smul (hH : N.IsComplement' H) (g : G) :
    ∃ n ∈ N, MulAut.conj n • H = MulAut.conj g • H := by
  obtain ⟨⟨n, h⟩, rfl⟩ := hH.surjective g
  exact ⟨n, n.property, by rw [map_mul, mul_smul, conj_smul_eq_self_of_mem h.property]⟩

/-- A global complement restricts to a local complement in every intermediate subgroup. -/
theorem IsComplement'.isLocalComplement_inf (h : N.IsComplement' K) (hNH : N ≤ H) :
    N.IsLocalComplement (K ⊓ H) H := by
  refine ⟨disjoint_iff.mp (h.disjoint.mono_right inf_le_left), le_antisymm ?_ ?_⟩
  · exact sup_le hNH inf_le_right
  · intro x hx
    obtain ⟨⟨n, k⟩, hnk, _⟩ := h.existsUnique x
    have hkH : (k : G) ∈ H := by
      rw [eq_inv_mul_iff_mul_eq.mpr hnk]
      exact H.mul_mem (H.inv_mem (hNH n.property)) hx
    rw [← hnk]
    exact (N ⊔ K ⊓ H).mul_mem (mem_sup_left n.property)
      (mem_sup_right ⟨k.property, hkH⟩)

/-- A complement `K` of `N` contained in a subgroup `L` is, inside `L`, a complement of
`N ⊓ L`. -/
theorem IsComplement'.subgroupOf_of_le (hK : N.IsComplement' K) (hKL : K ≤ L) :
    (N.subgroupOf L).IsComplement' (K.subgroupOf L) := by
  refine isComplement'_of_disjoint_and_mul_eq_univ ?_ (Set.eq_univ_of_forall fun x => ?_)
  · exact disjoint_def.mpr fun hxN hxK => Subtype.ext (disjoint_def.mp hK.disjoint hxN hxK)
  -- Write `x = n k` in `G`; then `k ∈ L`, hence also `n = x k⁻¹ ∈ L`.
  obtain ⟨⟨n, k⟩, hnk⟩ := hK.surjective x
  have hkL : (k : G) ∈ L := hKL k.property
  have hnL : (n : G) ∈ L := by
    simpa [← hnk] using L.mul_mem x.property (L.inv_mem hkL)
  exact Set.mem_mul.mpr ⟨⟨n, hnL⟩, n.property, ⟨k, hkL⟩, k.property, Subtype.ext hnk⟩

/-- If `N ⊓ L` has the same index in `L` as `N` has in `G`, its order is coprime to that index as
soon as the order of `N` is, because it divides the order of `N`. -/
theorem coprime_card_subgroupOf_of_index_eq (hcop : Nat.Coprime (Nat.card N) N.index)
    (hindex : (N.subgroupOf L).index = N.index) :
    Nat.Coprime (Nat.card (N.subgroupOf L)) (N.subgroupOf L).index := by
  rw [hindex]
  refine hcop.coprime_dvd_left ?_
  rw [← card_map_of_injective L.subtype_injective, subgroupOf_map_subtype]
  exact card_dvd_of_le inf_le_left

/-- If the order of `N` is coprime to its index and a complement `K` of `N` lies in `L`, then
inside `L` the order of `N ⊓ L` is coprime to its index, which is the order of `K`. -/
theorem IsComplement'.coprime_card_subgroupOf_of_le (hcop : Nat.Coprime (Nat.card N) N.index)
    (hK : N.IsComplement' K) (hKL : K ≤ L) :
    Nat.Coprime (Nat.card (N.subgroupOf L)) (N.subgroupOf L).index :=
  coprime_card_subgroupOf_of_index_eq hcop <| by
    rw [(hK.subgroupOf_of_le hKL).symm.index_eq_card,
      Nat.card_congr (subgroupOfEquivOfLe hKL).toEquiv, hK.symm.index_eq_card]

/-- A complement of the image of a subgroup pulls back along an injective homomorphism. -/
theorem IsComplement'.of_map {f : G →* G'} {D : Subgroup G'}
    (h : (N.map f).IsComplement' D) (hf : Function.Injective f) :
    N.IsComplement' (D.comap f) := by
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff_inf_le]
    intro x hx
    apply hf
    exact (disjoint_iff_inf_le.mp h.disjoint
      ⟨mem_map.mpr ⟨x, hx.1, rfl⟩, hx.2⟩).trans (map_one f).symm
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨⟨n, d⟩, hd⟩ := h.surjective (f x)
    obtain ⟨n, hn, he⟩ := n.property
    have hfd : f (n⁻¹ * x) = d := by
      rw [map_mul, map_inv, he, ← hd, inv_mul_cancel_left]
    refine ⟨n, hn, n⁻¹ * x, ?_, by simp⟩
    exact mem_comap.mpr (hfd.symm ▸ d.property)

/-- A surjective homomorphism whose kernel lies in `N` carries complements of `N` to complements
of the image of `N`. -/
theorem IsComplement'.map_of_ker_le_left (h : N.IsComplement' K) {f : G →* G'}
    (hf : Function.Surjective f) (hker : f.ker ≤ N) :
    (N.map f).IsComplement' (K.map f) := by
  refine isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_def]
    rintro _ ⟨n, hn, rfl⟩ ⟨k, hk, hkn⟩
    have hkN : k ∈ N := by
      have : n⁻¹ * k ∈ f.ker := by simp [MonoidHom.mem_ker, hkn]
      simpa using N.mul_mem hn (hker this)
    rw [← hkn, disjoint_def.mp h.disjoint hkN hk, map_one]
  · rw [coe_map, coe_map, ← Set.image_mul, h.mul_eq, Set.image_univ_of_surjective hf]

/-- A surjective homomorphism whose kernel lies in `K` carries complements `K` of `N` to
complements of the image of `N`. -/
theorem IsComplement'.map_of_ker_le_right (h : N.IsComplement' K) {f : G →* G'}
    (hf : Function.Surjective f) (hker : f.ker ≤ K) :
    (N.map f).IsComplement' (K.map f) :=
  (h.symm.map_of_ker_le_left hf hker).symm

/-- Complements transport in both directions along a group isomorphism. -/
theorem isComplement'_map_iff {D : Subgroup G} (e : G ≃* G') :
    (N.map (e : G →* G')).IsComplement' (D.map (e : G →* G')) ↔ N.IsComplement' D := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [comap_map_eq_self_of_injective (f := (e : G →* G')) e.injective] using
      h.of_map (f := (e : G →* G')) e.injective
  · exact h.map_of_ker_le_left e.surjective fun x hx => by
      simp [show x = 1 from e.injective (by simpa using hx)]

/-- A local complement of the image of a subgroup in the image of an ambient subgroup pulls back
along an injective homomorphism. -/
theorem IsLocalComplement.of_map {f : G →* G'} {K : Subgroup G'}
    (h : (N.map f).IsLocalComplement K (H.map f)) (hf : Function.Injective f) :
    N.IsLocalComplement (K.comap f) H := by
  have hK : (K.comap f).map f = K := map_comap_eq_self (h.right_le.trans (map_le_range f H))
  refine ⟨map_injective hf ?_, map_injective hf ?_⟩
  · rw [map_inf _ _ f hf, hK, h.inf_eq_bot, map_bot]
  · rw [map_sup, hK, h.sup_eq]

/-- Along an injective homomorphism, the image of `N` has a local complement in the image of `H`
precisely when `N` has a local complement in `H`. -/
theorem exists_isLocalComplement_map_iff {f : G →* G'} (hf : Function.Injective f) :
    (∃ K : Subgroup G', (N.map f).IsLocalComplement K (H.map f)) ↔
      ∃ K : Subgroup G, N.IsLocalComplement K H :=
  ⟨fun ⟨_, hK⟩ => ⟨_, hK.of_map hf⟩, fun ⟨_, hK⟩ => ⟨_, hK.map hf⟩⟩

/-- Normality of `N` inside `H` transports along a group isomorphism. This makes the projections
of a local complement transported along `e` available. -/
instance normal_map_subgroupOf_map [hN : (N.subgroupOf H).Normal] (e : G ≃* G') :
    ((N.map (e : G →* G')).subgroupOf (H.map (e : G →* G'))).Normal where
  conj_mem n hn k := by
    have h := hN.conj_mem ((e.subgroupMap H).symm n) ((mem_map_equiv (f := e)).mp hn)
      ((e.subgroupMap H).symm k)
    exact (mem_map_equiv (f := e)).mpr (by simpa [mem_subgroupOf] using h)

/-- Local complementation is global complementation inside the specified subgroup. -/
theorem isLocalComplement_iff_isComplement'_subgroupOf [(N.subgroupOf H).Normal]
    (hNH : N ≤ H) (hKH : K ≤ H) :
    N.IsLocalComplement K H ↔ (N.subgroupOf H).IsComplement' (K.subgroupOf H) := by
  rw [← isLocalComplement_top_iff, isLocalComplement_iff]
  constructor
  · intro h
    constructor
    · rw [subgroupOf, subgroupOf, ← comap_inf, h.1, comap_subtype, bot_subgroupOf]
    · rw [← subgroupOf_sup hNH hKH, h.2, subgroupOf_self]
  · rintro ⟨hi, hs⟩
    constructor
    · have hm := congrArg (Subgroup.map H.subtype) hi
      rw [map_inf _ _ H.subtype H.subtype_injective,
        map_subgroupOf_eq_of_le hNH, map_subgroupOf_eq_of_le hKH, map_bot] at hm
      exact hm
    · have hm := congrArg (Subgroup.map H.subtype) hs
      simpa only [map_sup, map_subgroupOf_eq_of_le hNH, map_subgroupOf_eq_of_le hKH,
        map_top, range_subtype] using hm

/-- A local complement of `N` in `H` exists precisely when `N.subgroupOf H` has a complement in
the group `H`. -/
theorem exists_isLocalComplement_iff_exists_isComplement'_subgroupOf [(N.subgroupOf H).Normal]
    (hNH : N ≤ H) :
    (∃ K : Subgroup G, N.IsLocalComplement K H) ↔
      ∃ K : Subgroup H, (N.subgroupOf H).IsComplement' K := by
  constructor
  · rintro ⟨K, h⟩
    exact ⟨_, (isLocalComplement_iff_isComplement'_subgroupOf hNH h.right_le).mp h⟩
  · rintro ⟨K, hK⟩
    refine ⟨K.map H.subtype, ?_⟩
    have h := (isLocalComplement_top_iff.mpr hK).map H.subtype_injective
    simpa only [map_subgroupOf_eq_of_le hNH, map_top, range_subtype] using h

/-- The whole ambient subgroup complements the trivial subgroup locally. -/
@[simp]
theorem isLocalComplement_bot_left : (⊥ : Subgroup G).IsLocalComplement K H ↔ K = H := by
  simp [isLocalComplement_iff]

/-- A local complement of the ambient subgroup itself must be trivial. -/
@[simp]
theorem isLocalComplement_self_left : H.IsLocalComplement K H ↔ K = ⊥ := by
  constructor
  · intro h
    simpa only [inf_eq_right.mpr h.right_le] using h.inf_eq_bot
  · rintro rfl
    exact ⟨inf_bot_eq _, sup_bot_eq _⟩

/-- The trivial subgroup `⊥` is a local complement of any subgroup `H` inside `H` itself. -/
theorem isLocalComplement_bot_self (H : Subgroup G) : H.IsLocalComplement ⊥ H :=
  isLocalComplement_self_left.mpr rfl

namespace IsLocalComplement

variable [(N.subgroupOf H).Normal] (h : N.IsLocalComplement K H)

include h

/-- View a local complement as a global complement inside its ambient subgroup. -/
theorem isComplement'_subgroupOf : (N.subgroupOf H).IsComplement' (K.subgroupOf H) :=
  (isLocalComplement_iff_isComplement'_subgroupOf h.left_le h.right_le).mp h

/-- The unique decomposition of an element of `H` into its `N` and `K` components. -/
noncomputable def equiv : H ≃ N × K :=
  h.isComplement'_subgroupOf.equiv.trans
    ((subgroupOfEquivOfLe h.left_le).toEquiv.prodCongr
      (subgroupOfEquivOfLe h.right_le).toEquiv)

/-- Multiplication reconstructs an element from its decomposition. -/
@[simp]
theorem coe_equiv_symm_apply (x : N × K) :
    (h.equiv.symm x : G) = (x.1 : G) * (x.2 : G) := by
  simp only [equiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, IsComplement.equiv_symm_apply, coe_mul, Prod.map_fst,
    Prod.map_snd, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv_symm]
  exact congrArg₂ (· * ·) (subgroupOfEquivOfLe_symm_apply_coe_coe h.left_le x.1)
    (subgroupOfEquivOfLe_symm_apply_coe_coe h.right_le x.2)

/-- The two components multiply to the original element. -/
theorem equiv_fst_mul_equiv_snd (x : H) :
    ((h.equiv x).1 : G) * ((h.equiv x).2 : G) = x := by
  simpa only [coe_equiv_symm_apply] using congrArg Subtype.val (h.equiv.symm_apply_apply x)

/-- The decomposition of an explicitly given product. -/
@[simp]
theorem equiv_mul (n : N) (k : K) :
    h.equiv ⟨(n : G) * k, H.mul_mem (h.left_le n.property) (h.right_le k.property)⟩ = (n, k) := by
  apply h.equiv.symm.injective
  apply Subtype.ext
  simp only [Equiv.symm_apply_apply, coe_equiv_symm_apply]

/-- Every element of the ambient subgroup has a unique product decomposition. -/
theorem existsUnique (x : H) : ∃! p : N × K, (p.1 : G) * p.2 = x := by
  refine ⟨h.equiv x, h.equiv_fst_mul_equiv_snd x, fun p hp => ?_⟩
  apply h.equiv.symm.injective
  apply Subtype.ext
  simpa only [coe_equiv_symm_apply] using hp.trans (h.equiv_fst_mul_equiv_snd x).symm

/-- The order of the ambient subgroup is the product of the orders of the two factors.
This uses `Nat.card`, so it also holds for infinite groups. -/
theorem card_mul_card : Nat.card N * Nat.card K = Nat.card H :=
  (Nat.card_prod N K).symm.trans (Nat.card_congr h.equiv.symm)

/-- Projection to the complementary subgroup, through the quotient by the normal subgroup. -/
noncomputable def rightProjection : H →* K :=
  (subgroupOfEquivOfLe h.right_le).toMonoidHom.comp
    (h.isComplement'_subgroupOf.symm.QuotientMulEquiv.toMonoidHom.comp
      (QuotientGroup.mk' (N.subgroupOf H)))

/-- The right projection kills the normal subgroup. -/
@[simp]
theorem rightProjection_left (n : N) :
    h.rightProjection ⟨n, h.left_le n.property⟩ = 1 := by
  have hn : (QuotientGroup.mk' (N.subgroupOf H)) ⟨n, h.left_le n.property⟩ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr n.property
  simp only [rightProjection, MonoidHom.comp_apply, hn, map_one]

/-- The right projection fixes the complementary subgroup. -/
@[simp]
theorem rightProjection_right (k : K) :
    h.rightProjection ⟨k, h.right_le k.property⟩ = k := by
  simp only [rightProjection, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    IsComplement'.QuotientMulEquiv_apply]
  -- Mathlib has no representative formula for the inverse of leftQuotientEquiv;
  -- its definition is the quotient map restricted to the complementary subgroup.
  change (subgroupOfEquivOfLe h.right_le)
    (h.isComplement'_subgroupOf.symm.leftQuotientEquiv
      (h.isComplement'_subgroupOf.symm.leftQuotientEquiv.symm
        ((subgroupOfEquivOfLe h.right_le).symm k))) = k
  rw [Equiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- The right projection extracts the second factor of a product. -/
@[simp]
theorem rightProjection_mul (n : N) (k : K) :
    h.rightProjection ⟨(n : G) * k, H.mul_mem (h.left_le n.property) (h.right_le k.property)⟩ =
      k := by
  exact (h.rightProjection.map_mul ⟨n, h.left_le n.property⟩
    ⟨k, h.right_le k.property⟩).trans (by rw [rightProjection_left, rightProjection_right, one_mul])

/-- The right projection is the second component of the decomposition. -/
theorem rightProjection_apply (x : H) : h.rightProjection x = (h.equiv x).2 := by
  obtain ⟨p, rfl⟩ := h.equiv.symm.surjective x
  rw [Equiv.apply_symm_apply]
  have hp : h.equiv.symm p =
      ⟨(p.1 : G) * p.2, H.mul_mem (h.left_le p.1.property) (h.right_le p.2.property)⟩ :=
    Subtype.ext (h.coe_equiv_symm_apply p)
  rw [hp, rightProjection_mul]

/-- The left projection extracts the normal-subgroup component of the decomposition. -/
noncomputable def leftProjection (x : H) : N := (h.equiv x).1

/-- The left projection is the first component of the decomposition. -/
theorem leftProjection_apply (x : H) : h.leftProjection x = (h.equiv x).1 := (rfl)

/-- The two projections reconstruct the input. -/
theorem leftProjection_mul_rightProjection (x : H) :
    (h.leftProjection x : G) * h.rightProjection x = x := by
  rw [leftProjection_apply, rightProjection_apply]
  exact h.equiv_fst_mul_equiv_snd x

/-- The left projection extracts the first factor of a product. -/
@[simp]
theorem leftProjection_mul (n : N) (k : K) :
    h.leftProjection ⟨(n : G) * k, H.mul_mem (h.left_le n.property) (h.right_le k.property)⟩ =
      n := by
  simp only [leftProjection_apply, equiv_mul]

/-- The left projection fixes the normal subgroup. -/
@[simp]
theorem leftProjection_left (n : N) :
    h.leftProjection ⟨n, h.left_le n.property⟩ = n := by
  simpa only [OneMemClass.coe_one, mul_one] using h.leftProjection_mul n 1

/-- The left projection kills the complementary subgroup. -/
@[simp]
theorem leftProjection_right (k : K) :
    h.leftProjection ⟨k, h.right_le k.property⟩ = 1 := by
  simpa only [OneMemClass.coe_one, one_mul] using h.leftProjection_mul 1 k

/-- The kernel of the right projection is the normal subgroup in the ambient subgroup. -/
@[simp]
theorem ker_rightProjection : h.rightProjection.ker = N.subgroupOf H := by
  rw [rightProjection, MulEquiv.toMonoidHom_eq_coe,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.ker_mulEquiv_comp, MonoidHom.ker_mulEquiv_comp,
    QuotientGroup.ker_mk']

/-- The left projection of `x` is `n` exactly when `n⁻¹ * x` lies in the complementary
subgroup. -/
theorem leftProjection_eq_iff (x : H) (n : N) :
    h.leftProjection x = n ↔ (n : G)⁻¹ * x ∈ K := by
  constructor
  · rintro rfl
    rw [← h.leftProjection_mul_rightProjection x, inv_mul_cancel_left]
    exact (h.rightProjection x).property
  · intro hk
    have hx : x = ⟨(n : G) * (⟨_, hk⟩ : K), H.mul_mem (h.left_le n.property) (h.right_le hk)⟩ :=
      Subtype.ext (mul_inv_cancel_left _ _).symm
    rw [hx, leftProjection_mul]

/-- The left projection is trivial exactly on the complementary subgroup. -/
@[simp]
theorem leftProjection_eq_one_iff (x : H) : h.leftProjection x = 1 ↔ (x : G) ∈ K := by
  constructor
  · intro hx
    have heq : (h.rightProjection x : G) = x := by
      simpa only [hx, OneMemClass.coe_one, one_mul] using
        h.leftProjection_mul_rightProjection x
    exact heq ▸ (h.rightProjection x).property
  · intro hx
    exact h.leftProjection_right ⟨x, hx⟩

/-- Restricting a local complement to an intermediate subgroup `N ≤ L ≤ H` restricts its left
projection. -/
theorem leftProjection_restrict [(N.subgroupOf L).Normal] (hNL : N ≤ L) (hLH : L ≤ H) (x : L) :
    (h.restrict hNL hLH).leftProjection x = h.leftProjection (inclusion hLH x) := by
  rw [leftProjection_eq_iff]
  refine ⟨(h.leftProjection_eq_iff _ _).mp rfl, ?_⟩
  exact L.mul_mem (L.inv_mem (hNL (h.leftProjection _).property)) x.property

/-- Restricting a local complement to an intermediate subgroup `N ≤ L ≤ H` restricts its right
projection. -/
theorem rightProjection_restrict [(N.subgroupOf L).Normal] (hNL : N ≤ L) (hLH : L ≤ H) (x : L) :
    inclusion inf_le_left ((h.restrict hNL hLH).rightProjection x) =
      h.rightProjection (inclusion hLH x) := by
  apply Subtype.ext
  apply mul_left_cancel (a := ((h.restrict hNL hLH).leftProjection x : G))
  rw [coe_inclusion, (h.restrict hNL hLH).leftProjection_mul_rightProjection,
    h.leftProjection_restrict hNL hLH x, h.leftProjection_mul_rightProjection, coe_inclusion]

/-- For any local complement `K` of a subgroup `N` normal in `H` (not necessarily abelian), the
left projection of a product twists the second factor by conjugation by the right projection of the
first. -/
theorem leftProjection_mul_eq (x y : H) :
    h.leftProjection (x * y) =
      h.leftProjection x *
        ((N.normalizerMonoidHom).comp (inclusion h.right_le_normalizer)
          (h.rightProjection x) (h.leftProjection y)) := by
  have hmul := congrArg (subgroupOfEquivOfLe h.left_le)
    (h.isComplement'_subgroupOf.equiv_fst_mul x y)
  rw [map_mul (subgroupOfEquivOfLe h.left_le)] at hmul
  refine hmul.trans (congrArg (h.leftProjection x * ·) ?_)
  ext
  simp [leftProjection, rightProjection_apply, equiv]

end IsLocalComplement

/-! ### Naturality under group isomorphisms

Both projections commute with a group isomorphism `e : G ≃* G'` and the induced equivalences
`e.subgroupMap`. The local-complement hypothesis on the image is an arbitrary proof, so the
statements apply whatever proof of `(N.map e).IsLocalComplement (K.map e) (H.map e)` is at hand;
the `simp` forms recover the original local complement from it with `isLocalComplement_map_iff`.
-/

section Map

variable [(N.subgroupOf H).Normal] (e : G ≃* G')

/-- The left projection along the image of a local complement under `e` is the image under `e` of
the left projection along the original local complement. -/
@[simp]
theorem IsLocalComplement.leftProjection_map
    (h : (N.map (e : G →* G')).IsLocalComplement (K.map (e : G →* G')) (H.map (e : G →* G')))
    (x : H.map (e : G →* G')) :
    h.leftProjection x = e.subgroupMap N
      (((isLocalComplement_map_iff e).mp h).leftProjection ((e.subgroupMap H).symm x)) := by
  rw [leftProjection_eq_iff]
  refine (mem_map_equiv (f := e)).mpr ?_
  simpa using (((isLocalComplement_map_iff e).mp h).leftProjection_eq_iff _ _).mp rfl

/-- The right projection along the image of a local complement under `e` is the image under `e`
of the right projection along the original local complement. -/
@[simp]
theorem IsLocalComplement.rightProjection_map
    (h : (N.map (e : G →* G')).IsLocalComplement (K.map (e : G →* G')) (H.map (e : G →* G')))
    (x : H.map (e : G →* G')) :
    h.rightProjection x = e.subgroupMap K
      (((isLocalComplement_map_iff e).mp h).rightProjection ((e.subgroupMap H).symm x)) := by
  apply Subtype.ext
  apply mul_left_cancel (a := (h.leftProjection x : G'))
  rw [h.leftProjection_mul_rightProjection, leftProjection_map, MulEquiv.coe_subgroupMap_apply,
    MulEquiv.coe_subgroupMap_apply, ← map_mul, leftProjection_mul_rightProjection]
  simp

/-- **Naturality of the left projection.** Transporting a local complement `K` of `N` in `H` along
`e : G ≃* G'`, the left projection of `e x` is `e` applied to the left projection of `x`. -/
theorem IsLocalComplement.leftProjection_map_subgroupMap (h : N.IsLocalComplement K H)
    (h' : (N.map (e : G →* G')).IsLocalComplement (K.map (e : G →* G')) (H.map (e : G →* G')))
    (x : H) : h'.leftProjection (e.subgroupMap H x) = e.subgroupMap N (h.leftProjection x) := by
  rw [leftProjection_map, MulEquiv.symm_apply_apply]

/-- **Naturality of the right projection.** Transporting a local complement `K` of `N` in `H`
along `e : G ≃* G'`, the right projection of `e x` is `e` applied to the right projection of `x`. -/
theorem IsLocalComplement.rightProjection_map_subgroupMap (h : N.IsLocalComplement K H)
    (h' : (N.map (e : G →* G')).IsLocalComplement (K.map (e : G →* G')) (H.map (e : G →* G')))
    (x : H) : h'.rightProjection (e.subgroupMap H x) = e.subgroupMap K (h.rightProjection x) := by
  rw [rightProjection_map, MulEquiv.symm_apply_apply]

/-- Transport along the identity does not change the values of the left projection. -/
theorem IsLocalComplement.coe_leftProjection_map_refl (h : N.IsLocalComplement K H)
    (h' : (N.map (MulEquiv.refl G : G →* G)).IsLocalComplement (K.map (MulEquiv.refl G : G →* G))
      (H.map (MulEquiv.refl G : G →* G))) (x : H) :
    (h'.leftProjection ((MulEquiv.refl G).subgroupMap H x) : G) = h.leftProjection x := by
  rw [h.leftProjection_map_subgroupMap, MulEquiv.coe_subgroupMap_apply, MulEquiv.refl_apply]

/-- Transport along the identity does not change the values of the right projection. -/
theorem IsLocalComplement.coe_rightProjection_map_refl (h : N.IsLocalComplement K H)
    (h' : (N.map (MulEquiv.refl G : G →* G)).IsLocalComplement (K.map (MulEquiv.refl G : G →* G))
      (H.map (MulEquiv.refl G : G →* G))) (x : H) :
    (h'.rightProjection ((MulEquiv.refl G).subgroupMap H x) : G) = h.rightProjection x := by
  rw [h.rightProjection_map_subgroupMap, MulEquiv.coe_subgroupMap_apply, MulEquiv.refl_apply]

variable {G'' : Type*} [Group G''] (e' : G' ≃* G'')

/-- Transporting along `e` and then `e'` gives the same values of the left projection as
transporting along `e.trans e'`. -/
theorem IsLocalComplement.coe_leftProjection_map_map
    (h : ((N.map (e : G →* G')).map (e' : G' →* G'')).IsLocalComplement
      ((K.map (e : G →* G')).map (e' : G' →* G'')) ((H.map (e : G →* G')).map (e' : G' →* G'')))
    (h' : (N.map (e.trans e' : G →* G'')).IsLocalComplement (K.map (e.trans e' : G →* G''))
      (H.map (e.trans e' : G →* G''))) (x : H) :
    (h.leftProjection (e'.subgroupMap _ (e.subgroupMap H x)) : G'') =
      h'.leftProjection ((e.trans e').subgroupMap H x) := by
  simp only [leftProjection_map, MulEquiv.symm_apply_apply, MulEquiv.coe_subgroupMap_apply,
    MulEquiv.trans_apply]

/-- Transporting along `e` and then `e'` gives the same values of the right projection as
transporting along `e.trans e'`. -/
theorem IsLocalComplement.coe_rightProjection_map_map
    (h : ((N.map (e : G →* G')).map (e' : G' →* G'')).IsLocalComplement
      ((K.map (e : G →* G')).map (e' : G' →* G'')) ((H.map (e : G →* G')).map (e' : G' →* G'')))
    (h' : (N.map (e.trans e' : G →* G'')).IsLocalComplement (K.map (e.trans e' : G →* G''))
      (H.map (e.trans e' : G →* G''))) (x : H) :
    (h.rightProjection (e'.subgroupMap _ (e.subgroupMap H x)) : G'') =
      h'.rightProjection ((e.trans e').subgroupMap H x) := by
  simp only [rightProjection_map, MulEquiv.symm_apply_apply, MulEquiv.coe_subgroupMap_apply,
    MulEquiv.trans_apply]

end Map

/-- For `H = ⊤`, the local product decomposition agrees with Mathlib's global complement
decomposition. -/
@[simp]
theorem IsLocalComplement.equiv_top [N.Normal] (h : N.IsLocalComplement K ⊤)
    (x : (⊤ : Subgroup G)) :
    h.equiv x = (isLocalComplement_top_iff.mp h).equiv x := by
  set p := (isLocalComplement_top_iff.mp h).equiv (x : G)
  have hx : x = ⟨(p.1 : G) * p.2, mem_top _⟩ :=
    Subtype.ext ((isLocalComplement_top_iff.mp h).equiv_fst_mul_equiv_snd x).symm
  exact hx ▸ h.equiv_mul p.1 p.2

/-- For `H = ⊤`, the local left projection agrees with the left component of Mathlib's global
complement decomposition. -/
@[simp]
theorem IsLocalComplement.leftProjection_top [N.Normal] (h : N.IsLocalComplement K ⊤)
    (x : (⊤ : Subgroup G)) :
    h.leftProjection x = ((isLocalComplement_top_iff.mp h).equiv x).1 :=
  congrArg Prod.fst (h.equiv_top x)

/-- For `H = ⊤`, the local right projection agrees with the right component of Mathlib's global
complement decomposition. -/
@[simp]
theorem IsLocalComplement.rightProjection_top [N.Normal] (h : N.IsLocalComplement K ⊤)
    (x : (⊤ : Subgroup G)) :
    h.rightProjection x = ((isLocalComplement_top_iff.mp h).equiv x).2 :=
  (h.rightProjection_apply x).trans (congrArg Prod.snd (h.equiv_top x))

section Conjugation

variable [N.Normal]

attribute [local instance] conjugationAction

/-- On `N` the left projection is the identity, hence equivariant for conjugation by `G`. -/
theorem IsLocalComplement.smul_leftProjection_of_mem (h : N.IsLocalComplement K H) (g : G)
    (x y : H) (hx : (x : G) ∈ N) (hy : (y : G) = g * x * g⁻¹) :
    g • h.leftProjection x = h.leftProjection y := by
  obtain ⟨x, hxH⟩ := x
  obtain ⟨y, hyH⟩ := y
  dsimp only at hx hy
  subst hy
  have hx' : h.leftProjection ⟨x, hxH⟩ = ⟨x, hx⟩ := h.leftProjection_left ⟨x, hx⟩
  have hy' : h.leftProjection ⟨_, hyH⟩ = ⟨_, ‹N.Normal›.conj_mem x hx g⟩ :=
    h.leftProjection_left ⟨_, ‹N.Normal›.conj_mem x hx g⟩
  rw [hx', hy']
  exact Subtype.ext (coe_conjugationAction_smul N g _)

/-- Conjugating a local complement by `g` conjugates its left projection `c`: the left projection
along `g K g⁻¹` in `g H g⁻¹` sends `g * x * g⁻¹` to `g • c x`. -/
@[simp]
theorem IsLocalComplement.leftProjection_conj_smul (h : N.IsLocalComplement K H) (g : G)
    (x : H) :
    (h.conj_smul g).leftProjection (equivSMul (MulAut.conj g) H x) = g • h.leftProjection x := by
  rw [leftProjection_eq_iff, coe_conjugationAction_smul, equivSMul_apply_coe,
    mem_pointwise_smul_iff_inv_smul_mem, ← MulAut.conj_apply, ← MulAut.smul_def, ← smul_inv',
    ← smul_mul', inv_smul_smul]
  exact (h.leftProjection_eq_iff x _).mp rfl

end Conjugation

end Subgroup
