/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Algebra.BigOperators.Group.List
public import TauCeti.Algebra.Group.Subgroup.Finite
public import TauCeti.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# Left translation on a coset space

A group `G` acts on the quotient `G ⧸ H` by translation.  This file records the stabilizer of a
coset for that action, and, for the trivial subgroup, the compatibility of the identification
`QuotientGroup.quotientBot : G ⧸ ⊥ ≃* G` with translation.

The stabilizer of the coset `sH` is the conjugate subgroup `sHs⁻¹`
(`TauCeti.stabilizer_quotientGroup_mk`); this is Mathlib's `MulAction.stabilizer_quotient`, which
covers the trivial coset, transported along `MulAction.stabilizer_smul_eq_stabilizer_map_conj`.
Read on elements, it says that `g` fixes `sH` exactly when `s⁻¹ g s` lies in `H`
(`TauCeti.smul_quotientGroup_mk_eq_self_iff`), which is the form a fixed-coset count is checked
in.  Reading that criterion over all of `G` counts the elements `x` with `x⁻¹ g x ∈ H`: they form
the preimage of the `g`-fixed cosets, a union of `|(G ⧸ H)^g|` cosets of `H`, hence there are
`|H| * |(G ⧸ H)^g|` of them (`Subgroup.natCard_mul_natCard_fixedBy`).

The cosets of `⊥` in a group `G` are the elements of `G`, and Mathlib's
`QuotientGroup.quotientBot` is that identification.  The identification is equivariant for left
translation, and the only element of `G` fixing a coset of `⊥` is the identity.

For a finite group, a sum can also be split over the left or right cosets of a subgroup by using
`Quotient.out` as a transversal.

## Main statements

* `TauCeti.stabilizer_quotientGroup_mk`: the stabilizer of `sH` in `G` is `sHs⁻¹`.
* `Subgroup.card_orbit_quotientGroup_mk`: the size of the `K`-orbit of `sH` is the relative
  index of `H` in the conjugate of `K` by `s⁻¹`.
* `Subgroup.card_orbit_quotientGroup_mk_eq_relIndex_inf`: the same size as the index of `K ⊓ sHs⁻¹`
  in `K`.
* `TauCeti.smul_quotientGroup_mk_eq_self_iff`: `g` fixes the coset `sH` exactly when `s⁻¹ g s`
  lies in `H`.
* `Subgroup.natCard_mul_natCard_fixedBy`: the elements conjugating `g` into `H` number
  `|H| * |(G ⧸ H)^g|`.
* `Subgroup.natCard_stabilizer_mul_natCard_mem_carrier`: counted by the conjugate they produce,
  the same elements number `|C_G(g)| * #(H ∩ [g])`.
* `Subgroup.natCard_fixedBy_mul_natCard`: the fixed-coset identity
  `#(G ⧸ H)^g · |H| = |C_G(g)| · #(H ∩ [g])`.
* `Subgroup.eq_of_forall_mem_natCard_fixedBy_le`: comparison of fixed-coset counts on a
  finite-index subgroup detects equality with a normal subgroup.
* `QuotientGroup.smul_eq_mk_mul`: for `N` normal, `G` acts on `G ⧸ N` by left multiplication
  through `G → G ⧸ N`.
* `TauCeti.smul_quotient_eq_self_of_mem`: an element of a normal subgroup fixes every coset.
* `TauCeti.quotientBot_equivariant`: `QuotientGroup.quotientBot` intertwines left translation on
  `G ⧸ ⊥` with left translation in `G`.
* `TauCeti.quotientBot_smul_eq_self_iff`: a group element fixes a coset of the trivial subgroup
  only when it is the identity.
* `Subgroup.sum_eq_sum_leftCosets` and `Subgroup.sum_eq_sum_rightCosets`: split a finite sum
  along the left or right cosets of a subgroup.
* `QuotientGroup.eq_subgroupOf`: two elements of a subgroup `H` lie in the same left coset of
  `N.subgroupOf H` exactly when they lie in the same left coset of `N`.
* `QuotientGroup.nontrivial_subgroupOf_of_inf_eq_bot`: `H ⧸ (Z ∩ H)` is nontrivial when `H`
  contains a nontrivial subgroup meeting `Z` trivially.
* `QuotientGroup.out_mul_out_mul_inv_mem`: the defect of the representatives chosen by
  `Quotient.out` from preserving multiplication lies in the subgroup.
* `QuotientGroup.op_out_inv_smul_injective`: distinct left cosets `t` of `H` give distinct right
  cosets `H t.out⁻¹`.
* `QuotientGroup.mk_list_prod`: the class of a list product is the product of the classes.
* `QuotientGroup.inv_mul_mul_list_prod_map_mul_mem`: central corrections can be absorbed into the
  two tail products of a word, modulo a normal subgroup.
* `QuotientGroup.mk_inv_eq_self_of_sq_mem`: the class of `s` is its own inverse when `s ^ 2`
  lies in the normal subgroup.
* `QuotientGroup.additiveQuotientEquiv`: the additive type tag carries group quotients to
  quotients of tagged groups.
* `QuotientAddGroup.congr_mk`: the additive form of Mathlib's `QuotientGroup.congr_mk`.
* `QuotientGroup.image_mk_eq_univ_iff`: a set `K` meets every left coset of `Γ` exactly when
  `K * Γ = G`.
* `QuotientAddGroup.image_mk_eq_univ_iff`: the additive form, `K + Γ = G`.
* `QuotientGroup.mk'_bot_injective` and `QuotientAddGroup.mk'_bot_injective`: the quotient map by
  the trivial subgroup is injective.
* `QuotientGroup.map_mk'_le_comap_map` and `QuotientAddGroup.map_mk'_le_comap_map`: a homomorphism
  of pairs `(G, H) → (G', H')` with `f(N) ≤ N'` is a homomorphism of the quotient pairs.
* `QuotientGroup.rightRel_conj_smul_mul_mul_iff`: multiplying by `c` on the left and by `d` on the
  right carries the right coset relation of `K` to that of its conjugate `c K c⁻¹`.
* `QuotientGroup.quotientBot_mk` and `QuotientAddGroup.quotientBot_mk`: the identification
  `G ⧸ ⊥ ≃ G` sends the class of an element to that element.
* `QuotientAddGroup.mk'_eq_mk'_add_of_coe_sub_eq`: if `p - q ≡ c (mod Λ)` and
  `a + e - b = p - q - c`, then `b ≡ a + e (mod Λ)`.
-/

public section

open MulAction
open scoped Pointwise

-- Mathlib's `Subgroup.quotientEquivOfEq_mk` (a `rfl` lemma) is not a `simp` lemma. With it, `simp`
-- carries the class of a representative across an equality of subgroups.
attribute [simp] Subgroup.quotientEquivOfEq_mk

/-- The additive type tag carries a group quotient to the quotient of the tagged group. -/
def QuotientGroup.additiveQuotientEquiv {G : Type*} [CommGroup G] (H : Subgroup G) :
    Additive (G ⧸ H) ≃+ Additive G ⧸ H.toAddSubgroup :=
  AddEquiv.refl _

/-- The additive quotient comparison retains the representative under the additive type tag. -/
@[simp] theorem QuotientGroup.additiveQuotientEquiv_mk {G : Type*} [CommGroup G]
    (H : Subgroup G) (x : G) :
    additiveQuotientEquiv H (Additive.ofMul (QuotientGroup.mk x)) =
      QuotientAddGroup.mk (Additive.ofMul x) :=
  AddEquiv.refl_apply _

namespace TauCeti

variable {G : Type*} [Group G]

/-- For `N` normal, the action of `G` on `G ⧸ N` is left multiplication through `G → G ⧸ N`. -/
theorem _root_.QuotientGroup.smul_eq_mk_mul {N : Subgroup G} [N.Normal] (g : G) (q : G ⧸ N) :
    g • q = (g : G ⧸ N) * q := by
  induction q using QuotientGroup.induction_on
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.mk_mul]

/-- An element of a normal subgroup `N` fixes every coset of `N`. -/
@[simp]
theorem smul_quotient_eq_self_of_mem {N : Subgroup G} [N.Normal] {γ : G} (hγ : γ ∈ N)
    (u : G ⧸ N) : γ • u = u := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective u
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff γ).2 hγ, one_mul]

/-- The stabilizer of the coset `sH`, for the translation action of `G` on `G ⧸ H`, is the
conjugate subgroup `sHs⁻¹`.  This is Mathlib's `MulAction.stabilizer_quotient` transported off the
trivial coset along `MulAction.stabilizer_smul_eq_stabilizer_map_conj`. -/
@[simp]
theorem stabilizer_quotientGroup_mk (H : Subgroup G) (s : G) :
    stabilizer G ((s : G ⧸ H)) = MulAut.conj s • H := by
  have hs : ((s : G) : G ⧸ H) = s • ((1 : G) : G ⧸ H) := by
    rw [Quotient.smul_coe, smul_eq_mul, mul_one]
  rw [hs, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
  -- `stabilizer_smul_eq_stabilizer_map_conj` leaves the conjugate as `H.map (MulAut.conj s)`,
  -- so the two descriptions are compared on elements rather than as subgroup maps.
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_symm_apply, MulAut.conj_apply, inv_inv]

/-- **A group element fixes the coset `sH` exactly when its conjugate `s⁻¹gs` lies in `H`.**  This
is `TauCeti.stabilizer_quotientGroup_mk` read on elements.

Not a `simp` lemma: `MulAction.Quotient.smul_coe` rewrites the translation inside the left-hand
side first, so the left-hand side is not in `simp`-normal form. -/
theorem smul_quotientGroup_mk_eq_self_iff (H : Subgroup G) (g s : G) :
    g • (s : G ⧸ H) = s ↔ s⁻¹ * g * s ∈ H := by
  rw [← mem_stabilizer_iff, stabilizer_quotientGroup_mk,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply]
  simp

/-- The size of the orbit of `sH` under a subgroup `K` is the relative index of `H` in the
conjugate of `K` by `s⁻¹`. -/
theorem _root_.Subgroup.card_orbit_quotientGroup_mk (K H : Subgroup G) (s : G) :
    Nat.card (orbit K ((s : G) : G ⧸ H)) =
      H.relIndex (MulAut.conj s⁻¹ • K) := by
  -- The stabilizer of `sH` in `K` is `sHs⁻¹` read inside `K`; orbit-stabilizer then gives the
  -- index of `sHs⁻¹` in `K`, which conjugation by `s⁻¹` turns into the stated relative index.
  have hstab : stabilizer K ((s : G) : G ⧸ H) = (MulAut.conj s • H).subgroupOf K := by
    ext k
    simp [← stabilizer_quotientGroup_mk]
  rw [← Subgroup.relIndex_pointwise_smul (MulAut.conj s), map_inv, smul_inv_smul,
    Subgroup.relIndex, ← hstab, Nat.card_coe_set_eq, index_stabilizer]

/-- **Orbit-stabilizer for the intersection with a conjugate**: the `K`-orbit of the coset `sH` has
as many elements as `K ⊓ sHs⁻¹` has index in `K`. -/
theorem _root_.Subgroup.card_orbit_quotientGroup_mk_eq_relIndex_inf (K H : Subgroup G) (s : G) :
    Nat.card (orbit K ((s : G) : G ⧸ H)) = (K ⊓ MulAut.conj s • H).relIndex K := by
  rw [Subgroup.card_orbit_quotientGroup_mk, Subgroup.inf_relIndex_left]
  simpa using (Subgroup.relIndex_pointwise_smul (MulAut.conj s) H (MulAut.conj s⁻¹ • K)).symm

/-- The elements `x` of `G` with `x⁻¹ g x ∈ H` are the preimage of the `g`-fixed points of `G ⧸ H`,
a union of `|(G ⧸ H)^g|` cosets of `H`. -/
theorem _root_.Subgroup.natCard_mul_natCard_fixedBy (H : Subgroup G) (g : G) :
    Nat.card H * Nat.card (MulAction.fixedBy (G ⧸ H) g) =
      Nat.card {x : G // x⁻¹ * g * x ∈ H} := by
  have hmem : ∀ x : G,
      x ∈ QuotientGroup.mk ⁻¹' (MulAction.fixedBy (G ⧸ H) g) ↔ x⁻¹ * g * x ∈ H := by
    intro x
    rw [Set.mem_preimage, MulAction.mem_fixedBy]
    exact smul_quotientGroup_mk_eq_self_iff H g x
  calc Nat.card H * Nat.card (MulAction.fixedBy (G ⧸ H) g)
      = Nat.card (H × MulAction.fixedBy (G ⧸ H) g) := (Nat.card_prod _ _).symm
    _ = Nat.card (QuotientGroup.mk ⁻¹' (MulAction.fixedBy (G ⧸ H) g) : Set G) :=
        (Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H _)).symm
    _ = Nat.card {x : G // x⁻¹ * g * x ∈ H} := Nat.card_congr (Equiv.subtypeEquivRight hmem)

/-- The elements `x` of `G` with `x⁻¹ g x ∈ H`, counted by the conjugate they produce: there are
`|C_G(g)|` of them over each element of `H` conjugate to `g`, where the centralizer `C_G(g)` is the
stabilizer of `g` for the conjugation action. This is the companion of
`Subgroup.natCard_mul_natCard_fixedBy`, which counts the same elements by their cosets. -/
theorem _root_.Subgroup.natCard_stabilizer_mul_natCard_mem_carrier (H : Subgroup G) (g : G) :
    Nat.card (stabilizer (ConjAct G) g) *
        Nat.card {x : G // x ∈ (ConjClasses.mk g).carrier ∧ x ∈ H} =
      Nat.card {x : G // x⁻¹ * g * x ∈ H} := by
  -- Reparametrize by `c = x⁻¹` in `ConjAct G`, for which `x⁻¹ * g * x = c • g`.
  have e₁ : {x : G // x⁻¹ * g * x ∈ H} ≃ {c : ConjAct G // c • g ∈ H} :=
    (Equiv.inv G).trans ConjAct.toConjAct.toEquiv |>.subtypeEquiv fun x ↦ by
      simp [ConjAct.smul_def]
  -- The conjugates `c • g` are the points of the orbit of `g`, identified with `G ⧸ C_G(g)`.
  set T : Set (ConjAct G ⧸ stabilizer (ConjAct G) g) :=
    {q | ofQuotientStabilizer (ConjAct G) g q ∈ H}
  have hset : {c : ConjAct G | c • g ∈ H} = QuotientGroup.mk ⁻¹' T := by
    ext c
    simp [T, ofQuotientStabilizer_mk]
  have e₂ : T ≃ {x : G // x ∈ (ConjClasses.mk g).carrier ∧ x ∈ H} :=
    ((orbitEquivQuotientStabilizer (ConjAct G) g).symm.subtypeEquiv
        (p := (· ∈ T)) (q := fun y : orbit (ConjAct G) g ↦ (y : G) ∈ H) fun q ↦ by
          induction q using QuotientGroup.induction_on
          simp [T, ofQuotientStabilizer_mk]).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ orbit (ConjAct G) g) (· ∈ H)).trans <|
        Equiv.subtypeEquivRight fun x ↦ by rw [ConjAct.orbit_eq_carrier_conjClasses]
  rw [Nat.card_congr e₁, ← Nat.card_congr e₂, ← Nat.card_prod,
    ← Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet _ T), ← hset, Set.coe_ofPred]

/-- **The fixed-coset identity.** For a subgroup `H` of a group `G` and `g : G`,

`#(G ⧸ H)^g · |H| = |C_G(g)| · #(H ∩ [g])`,

where the centralizer `C_G(g)` is the stabilizer of `g` for the conjugation action and `[g]` is
the conjugacy class of `g`. Both sides count the `x : G` with `x⁻¹ g x ∈ H`; no finiteness is
needed, with the convention that `Nat.card` of an infinite type is `0`. -/
theorem _root_.Subgroup.natCard_fixedBy_mul_natCard (H : Subgroup G) (g : G) :
    Nat.card (fixedBy (G ⧸ H) g) * Nat.card H =
      Nat.card (stabilizer (ConjAct G) g) *
        Nat.card {x : G // x ∈ (ConjClasses.mk g).carrier ∧ x ∈ H} := by
  rw [mul_comm, Subgroup.natCard_mul_natCard_fixedBy,
    Subgroup.natCard_stabilizer_mul_natCard_mem_carrier]

open Subgroup in
/-- A normal subgroup `H` equals a finite-index subgroup `K` if each element of `K` fixes
at least as many left cosets of `H` as of `K`. -/
theorem _root_.Subgroup.eq_of_forall_mem_natCard_fixedBy_le {H K : Subgroup G}
    [H.Normal] [K.FiniteIndex]
    (h : ∀ g ∈ K, Nat.card (fixedBy (G ⧸ K) g) ≤ Nat.card (fixedBy (G ⧸ H) g)) :
    H = K := by
  have hle : K ≤ H := by
    intro g hg
    have hfix : Nonempty (fixedBy (G ⧸ K) g) :=
      ⟨⟨QuotientGroup.mk 1, by
        rw [mem_fixedBy, smul_quotientGroup_mk_eq_self_iff, inv_one, one_mul, mul_one]
        exact hg⟩⟩
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp
      (lt_of_lt_of_le (Nat.card_pos (α := fixedBy (G ⧸ K) g)) (h g hg))).1
    rw [mem_fixedBy, QuotientGroup.smul_eq_mk_mul] at hx
    exact (QuotientGroup.eq_one_iff g).mp (mul_eq_right.mp hx)
  have hi : K.index ≤ H.index := by
    simpa [index_eq_card, fixedBy_one_eq_univ, Nat.card_univ] using h 1 K.one_mem
  exact (hle.eq_of_not_lt fun hlt ↦ hi.not_gt (index_strictAnti hlt)).symm

/-- Left translation on the cosets of the trivial subgroup is left translation in the group.

Not a `simp` lemma: `simp` rewrites the left-hand side further, to
`QuotientGroup.quotientBot (↑g * ↑x)`. -/
theorem quotientBot_smul (g x : G) :
    QuotientGroup.quotientBot (g • (x : G ⧸ (⊥ : Subgroup G))) =
      g * QuotientGroup.quotientBot (x : G ⧸ (⊥ : Subgroup G)) :=
  rfl

/-- Identifying the cosets of the trivial subgroup with the group is equivariant for left
translation.

Not a `simp` lemma: `simp` rewrites `MulEquiv.toEquiv` away in the left-hand side. -/
theorem quotientBot_equivariant (g : G) (q : G ⧸ (⊥ : Subgroup G)) :
    QuotientGroup.quotientBot.toEquiv (g • q) =
      g • QuotientGroup.quotientBot.toEquiv q := by
  induction q using QuotientGroup.induction_on with
  | H x => exact quotientBot_smul g x

/-- A group element fixes a coset of the trivial subgroup exactly when it is the identity. -/
@[simp]
theorem quotientBot_smul_eq_self_iff (g : G) (q : G ⧸ (⊥ : Subgroup G)) :
    g • q = q ↔ g = 1 := by
  constructor
  · intro h
    have := congrArg QuotientGroup.quotientBot h
    induction q using QuotientGroup.induction_on with
    | H x => simpa [quotientBot_smul] using this
  · rintro rfl
    exact one_smul _ _

/-- Two elements of a subgroup `H` lie in the same left coset of `N.subgroupOf H` exactly when they
lie in the same left coset of `N`. -/
theorem _root_.QuotientGroup.eq_subgroupOf {H N : Subgroup G} {x y : H} :
    (QuotientGroup.mk x : H ⧸ N.subgroupOf H) = QuotientGroup.mk y ↔
      ((x : G) : G ⧸ N) = ((y : G) : G ⧸ N) := by
  rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    Subgroup.coe_inv]

/-- If `H` contains a subgroup `U ≠ 1` meeting `Z` trivially, then `H ⧸ (Z ∩ H)` is nontrivial,
since otherwise `U ≤ H ≤ Z`. -/
theorem _root_.QuotientGroup.nontrivial_subgroupOf_of_inf_eq_bot {H U Z : Subgroup G}
    (hUH : U ≤ H) (hZU : Z ⊓ U = ⊥) (hU : U ≠ ⊥) : Nontrivial (H ⧸ Z.subgroupOf H) := by
  rw [QuotientGroup.nontrivial_iff, Ne, Subgroup.subgroupOf_eq_top]
  exact fun h ↦ hU (eq_bot_iff.mpr (hZU ▸ le_inf (hUH.trans h) le_rfl))

/-- The representatives chosen by `Quotient.out` preserve multiplication up to an element of the
normal subgroup: `q.out * r.out * (q * r).out⁻¹ ∈ N`. -/
theorem _root_.QuotientGroup.out_mul_out_mul_inv_mem (N : Subgroup G) [N.Normal]
    (q r : G ⧸ N) : q.out * r.out * (q * r).out⁻¹ ∈ N := by
  rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem, QuotientGroup.mk_mul,
    QuotientGroup.out_eq', QuotientGroup.out_eq', QuotientGroup.out_eq']

/-- Distinct left cosets `t` of `H` give distinct right cosets `H t.out⁻¹`. -/
theorem _root_.QuotientGroup.op_out_inv_smul_injective (H : Subgroup G) :
    Function.Injective fun t : G ⧸ H ↦ MulOpposite.op ((t.out)⁻¹ : G) • (H : Set G) := by
  intro t s hts
  have h := (rightCoset_eq_iff H).1 hts
  rw [inv_inv] at h
  rw [← QuotientGroup.out_eq' t, ← QuotientGroup.out_eq' s]
  exact (QuotientGroup.eq.2 h).symm

/-- The class modulo a normal subgroup of a list product is the product of the classes. -/
@[simp]
theorem _root_.QuotientGroup.mk_list_prod (K : Subgroup G) [K.Normal] (l : List G) :
    ((l.prod : G) : G ⧸ K) = (l.map ((↑) : G → G ⧸ K)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- **Absorbing central corrections into a word.** Let `K` be a normal subgroup of `G` and let
the classes of the `u_i` modulo `K` be central. If the class of
`(∏_{l₁} t_i) * w * (∏_{l₂} t_i) * ∏_{l₁ ++ l₂} u_i` modulo `K` is the class of `b`, then
`b⁻¹ * (∏_{l₁} t_i u_i) * w * (∏_{l₂} t_i u_i)` lies in `K`. -/
theorem _root_.QuotientGroup.inv_mul_mul_list_prod_map_mul_mem {ι : Type*} (K : Subgroup G)
    [K.Normal] {t u : ι → G} (hu : ∀ i, (u i : G ⧸ K) ∈ Submonoid.center (G ⧸ K))
    {l₁ l₂ : List ι} {b w : G}
    (h : (((l₁.map t).prod * w * (l₂.map t).prod * ((l₁ ++ l₂).map u).prod : G) : G ⧸ K) =
      (b : G ⧸ K)) :
    b⁻¹ * ((l₁.map fun i ↦ t i * u i).prod * w * (l₂.map fun i ↦ t i * u i).prod) ∈ K := by
  refine (QuotientGroup.eq_one_iff _).mp ?_
  have hprod : ∀ l : List ι, (((l.map fun i ↦ t i * u i).prod : G) : G ⧸ K) =
      ((l.map t).prod : G ⧸ K) * ((l.map u).prod : G ⧸ K) := fun l ↦ by
    simpa [Function.comp_def] using
      List.prod_map_mul_of_pairwise_commute (l := l) (f := fun i ↦ ((t i : G) : G ⧸ K))
        (List.pairwise_of_forall fun i j ↦ (Submonoid.mem_center_iff.mp (hu i) _).symm)
  have hUcen : ∀ l : List ι, (((l.map u).prod : G) : G ⧸ K) ∈ Submonoid.center _ := fun l ↦ by
    rw [QuotientGroup.mk_list_prod, List.map_map]
    exact Submonoid.list_prod_mem _ fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact hu i
  simp only [QuotientGroup.mk_mul, List.map_append, List.prod_append] at h
  set W := (w : G ⧸ K)
  set P₁ := (((l₁.map t).prod : G) : G ⧸ K)
  set P₂ := (((l₂.map t).prod : G) : G ⧸ K)
  set U₁ := (((l₁.map u).prod : G) : G ⧸ K)
  set U₂ := (((l₂.map u).prod : G) : G ⧸ K)
  have e₁ : ∀ q, q * U₁ = U₁ * q := Submonoid.mem_center_iff.mp (hUcen l₁)
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hprod, ← h, inv_mul_eq_one]
  calc P₁ * W * P₂ * (U₁ * U₂) = P₁ * (W * P₂ * U₁) * U₂ := by simp only [mul_assoc]
    _ = P₁ * (U₁ * (W * P₂)) * U₂ := by rw [e₁]
    _ = P₁ * U₁ * W * (P₂ * U₂) := by simp only [mul_assoc]

/-- The class of `s` in `G ⧸ N` is its own inverse when `s ^ 2 ∈ N`. -/
theorem _root_.QuotientGroup.mk_inv_eq_self_of_sq_mem {N : Subgroup G} [N.Normal] {s : G}
    (hs : s ^ 2 ∈ N) : (s : G ⧸ N)⁻¹ = s :=
  inv_eq_of_mul_eq_one_right <| by
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, ← sq]
    exact hs

section Finite

attribute [local instance] Subgroup.fintypeOfFinite Subgroup.fintypeQuotientOfFiniteIndex

variable {M : Type*} [AddCommMonoid M] [Fintype G] (H : Subgroup G)

/-- Every element of a finite group `G` is uniquely the product of the `Quotient.out`
representative of a left coset of `H` and an element of `H`. -/
theorem _root_.Subgroup.sum_eq_sum_leftCosets (f : G → M) :
    ∑ g : G, f g = ∑ q : G ⧸ H, ∑ h : H, f (q.out * h) := by
  have hmk (q : G ⧸ H) (h : H) : ((q.out * h : G) : G ⧸ H) = q := by
    rw [QuotientGroup.mk_mul_of_mem _ h.property, QuotientGroup.out_eq']
  have hbij : Function.Bijective fun p : (G ⧸ H) × H => (p.1.out : G) * (p.2 : G) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun g => ((g : G ⧸ H),
      ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩),
      fun p => ?_, fun g => ?_⟩
    · refine Prod.ext (hmk p.1 p.2) (Subtype.ext ?_)
      simp [hmk p.1 p.2]
    · simp
  have key := Fintype.sum_bijective _ hbij
    (fun p : (G ⧸ H) × H => f ((p.1.out : G) * (p.2 : G))) f fun _ => rfl
  rw [← key, Fintype.sum_prod_type]

/-- The right-coset form of `Subgroup.sum_eq_sum_leftCosets`. -/
theorem _root_.Subgroup.sum_eq_sum_rightCosets (f : G → M) :
    ∑ g : G, f g = ∑ q : G ⧸ H, ∑ h : H, f ((h : G) * (q.out : G)⁻¹) := by
  have h1 : ∑ g : G, f g = ∑ g : G, f g⁻¹ :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => by simp
  rw [h1, H.sum_eq_sum_leftCosets fun g => f g⁻¹]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (Fintype.sum_equiv (Equiv.inv H) (fun h => f ((h : G) * (q.out : G)⁻¹))
    (fun h => f ((q.out * (h : G))⁻¹)) fun _ => by simp).symm

end Finite

/-- `QuotientAddGroup.congr` sends the class of an element to the class of its image. This is the
additive form of `QuotientGroup.congr_mk`, which Mathlib states only for groups. -/
@[simp]
theorem _root_.QuotientAddGroup.congr_mk {G H : Type*} [AddGroup G] [AddGroup H]
    (G' : AddSubgroup G) (H' : AddSubgroup H) [G'.Normal] [H'.Normal] (e : G ≃+ H)
    (he : G'.map (e : G →+ H) = H') (x : G) :
    QuotientAddGroup.congr G' H' e he (x : G ⧸ G') = (e x : H ⧸ H') :=
  rfl

attribute [to_additive existing] QuotientGroup.congr_mk

end TauCeti

namespace QuotientGroup

open Set

variable {G : Type*} [Group G] {Γ : Subgroup G}

/-- A set `K` meets every left coset of `Γ` exactly when `K * Γ = G`. -/
@[to_additive /-- A set `K` meets every coset of `Γ` exactly when `K + Γ = G`. -/]
theorem image_mk_eq_univ_iff {K : Set G} :
    ((↑) '' K : Set (G ⧸ Γ)) = univ ↔ K * (Γ : Set G) = univ := by
  rw [← preimage_image_mk_eq_mul]
  refine ⟨fun h ↦ by rw [h, preimage_univ], fun h ↦ eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨g, rfl⟩ := mk_surjective x
  exact (h ▸ mem_univ g : g ∈ _)

/-- The quotient map of a group by its trivial subgroup is injective. -/
@[to_additive /-- The quotient map of an additive group by its trivial subgroup is injective. -/]
theorem mk'_bot_injective : Function.Injective (mk' (⊥ : Subgroup G)) :=
  (mk' ⊥).ker_eq_bot_iff.mp (ker_mk' ⊥)

/-- A homomorphism of pairs `(G, H) → (G', H')` with `f(N) ≤ N'` induces a homomorphism of the
quotient pairs `(G ⧸ N, HN ⧸ N) → (G' ⧸ N', H'N' ⧸ N')`. -/
@[to_additive /-- A homomorphism of pairs `(G, H) → (G', H')` with `f(N) ≤ N'` induces a
homomorphism of the quotient pairs `(G ⧸ N, (H + N) ⧸ N) → (G' ⧸ N', (H' + N') ⧸ N')`. -/]
theorem map_mk'_le_comap_map {G' : Type*} [Group G'] {H N : Subgroup G} {H' N' : Subgroup G'}
    [N.Normal] [N'.Normal] (f : G →* G') (hH : H ≤ H'.comap f) (hN : N ≤ N'.comap f) :
    H.map (mk' N) ≤ (H'.map (mk' N')).comap (map N N' f hN) :=
  Subgroup.map_le_iff_le_comap.2 fun h hh ↦ ⟨f h, hH hh, rfl⟩

/-- Multiplying by `c` on the left and by `d` on the right carries the right coset relation of a
subgroup `K` to that of its conjugate `c K c⁻¹`. -/
theorem rightRel_conj_smul_mul_mul_iff {K : Subgroup G} {a b c d : G} :
    rightRel (MulAut.conj c • K) (c * a * d) (c * b * d) ↔ rightRel K a b := by
  rw [rightRel_apply, rightRel_apply,
    show c * b * d * (c * a * d)⁻¹ = MulAut.conj c • (b * a⁻¹) by
      simp only [MulAut.smul_def, MulAut.conj_apply, mul_inv_rev, mul_assoc, mul_inv_cancel_left],
    Subgroup.smul_mem_pointwise_smul_iff]

/-- The canonical equivalence `G ⧸ ⊥ ≃* G` sends the class of an element to that element. -/
@[to_additive (attr := simp) /-- The canonical equivalence `G ⧸ ⊥ ≃+ G` sends the class of an
element to that element. -/]
theorem quotientBot_mk (x : G) : quotientBot (x : G ⧸ (⊥ : Subgroup G)) = x :=
  rfl

end QuotientGroup

namespace QuotientAddGroup

variable {G : Type*} [AddCommGroup G] {Λ : AddSubgroup G}

/-- If `p - q ≡ c (mod Λ)` and `a + e - b = p - q - c`, then `b ≡ a + e (mod Λ)`. -/
theorem mk'_eq_mk'_add_of_coe_sub_eq {p q c a b e : G} (h : ((p - q : G) : G ⧸ Λ) = c)
    (hab : a + e - b = p - q - c) : mk' Λ b = mk' Λ a + mk' Λ e := by
  rw [← map_add, mk'_apply, mk'_apply, eq_iff_sub_mem, ← neg_sub, hab]
  exact neg_mem (eq_iff_sub_mem.mp h)

end QuotientAddGroup

namespace QuotientGroup

/-- Two elements of the same left coset of a finite cyclic subgroup differ by
right multiplication by a power with exponent below the generator's order. -/
@[to_additive
  /-- Two elements of the same left coset of a finite cyclic subgroup differ by
  right translation by a multiple below the generator's order. -/]
theorem exists_fin_mul_pow_eq {G : Type*} [Group G] {t : G} (ht : IsOfFinOrder t) (i j : G)
    (hij : (i : G ⧸ Subgroup.zpowers t) = j) :
    ∃ m : Fin (orderOf t), i * t ^ m.val = j := by
  classical
  obtain ⟨m, hm, he⟩ := Finset.mem_image.mp
    (ht.mem_zpowers_iff_mem_range_orderOf.mp (QuotientGroup.eq.mp hij))
  exact ⟨⟨m, Finset.mem_range.mp hm⟩, by simp only [he, mul_inv_cancel_left]⟩

end QuotientGroup
