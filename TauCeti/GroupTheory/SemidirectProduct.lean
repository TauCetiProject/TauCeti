/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Star.Basic
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Solvable
public import TauCeti.Algebra.Group.Prod
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.SemidirectProduct.Action

/-!
# Semidirect products and multiplication of normalizing subgroups

Let `H` and `K` be subgroups of a group `G` with `K ≤ Subgroup.normalizer H`. Multiplication then
carries the external semidirect product `H ⋊ K` into `G` (`SemidirectProduct.monoidHomSubgroup`),
and its image is the join `H ⊔ K`. The corresponding elementwise normal form of `H ⊔ K` is
`Subgroup.mem_sup_of_right_le_normalizer_left` in `TauCeti.Algebra.Group.Subgroup.Pointwise`.
An invariant normal subgroup of the first factor is normal in the full semidirect product
(`Subgroup.normal_map_inl`). When `D` is a complement of the normal subgroup `N`, the inverse
of Mathlib's isomorphism `SemidirectProduct.mulEquivSubgroup : N ⋊ D ≃* G` is the unique
decomposition `g = n * d` of `Subgroup.IsComplement.equiv`. More generally, when `K` normalizes
`H` and the two meet trivially, multiplication is an isomorphism `H ⋊ K ≃* H ⊔ K`, with no
normality of `H` in the ambient group (`SemidirectProduct.mulEquivSup`).

## Main results

* `SemidirectProduct.mul_inl_mul_inv`: conjugating the normal factor by an element `g` applies
  the action of `g.right` and conjugation by `g.left`.
* `SemidirectProduct.inr_mul_inl`: moving the acting group past the normal factor applies the
  action.
* `SemidirectProduct.commute_inr_inl`: when `a` fixes `t`, `inr a` commutes with `inl t`;
  `SemidirectProduct.commute_inr_inl_of_mem_fixedPoints`: the case of a fixed point of a
  `MulDistribMulAction`.
* `SemidirectProduct.prodFixedPointsHom`: the homomorphism `S × C → X ⋊ S`,
  `(s, t) ↦ inr s * inl t`, for the fixed-point subgroup `C` of a `MulDistribMulAction`.
* `SemidirectProduct.inr_mul_inl_pow`: when `a` fixes `t`, powers of `inr a * inl t` are computed
  coordinatewise; `SemidirectProduct.inr_mul_inl_pow_of_pow_eq_one`: if moreover `t ^ n = 1`, the
  `n`-th power is `inr (a ^ n)`.
* `SemidirectProduct.exists_pow_eq_pow_and_pow_eq`: for `|N|` and `|Q|` coprime, a power map of
  `N ⋊ Q` agreeing with prescribed power maps on `N` and on `Q` (Chinese remainder theorem).
* `TauCeti.inl_mul_inr_pow`: the powers of `inl n * inr g` are given by the twisted norms of `n`
  under `φ g`.
* `SemidirectProduct.pow_left`, `SemidirectProduct.pow_right`: the coordinates of a power; the first
  one is a twisted norm.
* `SemidirectProduct.mul_eq_pow_mul_iff`: the relation `x * y = y ^ q * x` as one equation in `N`.
* `MonoidHom.map_left_pow`: for any `s : N ⋊[φ] Q` and `k : ℕ`, applying a homomorphism `ν : N →* A`
  into a commutative monoid to `(s ^ k).left` gives
  `∏ i ∈ Finset.range k, ν ((φ s.right ^ i) s.left)`.
* `TauCeti.inl_mul_inl_mul_inr_mul_inv`: conjugating `inl a * inr g` by `inl x` replaces
  `a` by `x * a * (φ g x)⁻¹`; `TauCeti.inl_mul_inl_mul_inr_mul_inv_eq_of_eq` reads it backwards.
* `SemidirectProduct.conj_inl_mk`: the conjugate of `(n, s)` by `g` in `N`, in coordinates.
* `SemidirectProduct.conj_inl_left` and `SemidirectProduct.conj_inl_right`: the two coordinates of
  the conjugate of an element by `g` in `N`.
* `SemidirectProduct.conj_inl_left_of_one`: the coordinate in `N` of such a conjugate, when the
  action is trivial.
* `SemidirectProduct.inl_left_of_right_eq_one`: recover an element with trivial acting coordinate.
* `SemidirectProduct.right_apply_of_rightHom_comp`: a homomorphism over the acting group preserves
  the coordinate in the acting group.
* `SemidirectProduct.map_surjective`: a map of semidirect products that is surjective on both
  factors is surjective.
* `SemidirectProduct.ker_map_of_injective_left`: the kernel of a map of semidirect products that is
  injective on the normal factors is the kernel on the acting groups.
* `SemidirectProduct.ker_map_of_injective_right`: the kernel of a map of semidirect products that is
  injective on the acting groups is the kernel on the normal factors.
* `SemidirectProduct.map_injective`, `SemidirectProduct.mem_range_map_iff`: a map of semidirect
  products is injective if it is injective on both factors, and its image is described in
  coordinates.
* `SemidirectProduct.existsUnique_map_eq`: a map of semidirect products that is bijective on the
  normal factors is a pullback of the map on the acting groups.
* `SemidirectProduct.commute_inr_iff`: commuting with `inr a` in coordinates.
* `SemidirectProduct.inl_mem_center_iff`: `inl n` is central exactly when `n` is central in the
  normal factor and fixed by the action.
* `SemidirectProduct.mul_inl_mul_inv_of_comm`: when the normal factor is commutative, conjugating
  a translation applies the action of the acting component.
* `SemidirectProduct.instFinite`, `SemidirectProduct.instFintype`: a semidirect product of finite
  groups is finite.
* `SemidirectProduct.leftSubgroup`, `SemidirectProduct.leftSubgroupEquiv`: the subgroup
  `{s : N ⋊[φ] Q | s.left ∈ T}` for a `φ`-stable `T ≤ N`, and its isomorphism with `N' ⋊[φ'] Q`
  along an injective equivariant homomorphism `f : N' →* N`.
* `SemidirectProduct.leftSubgroup_eq_sup`,
  `SemidirectProduct.comap_inl_map_inl_sup_range_inr_eq_iff`: the subgroup generated by `T ≤ N` and
  `Q` is `{s | s.left ∈ T}` if `T` is `φ`-stable, and it meets `N` in `T` only in this case.
* `SemidirectProduct.exists_inl_mul_eq_of_map_rightHom_eq_top`: if a subgroup `P` surjects onto the
  acting group, then `N ⋊[φ] Q = N P`.
* `SemidirectProduct.comap_inl_conj_smul`: the intersection of the normal factor with a conjugate of
  a subgroup.
* `SemidirectProduct.normalizer_map_inl_comap_inl_eq_self`: a subgroup `P` surjecting onto the
  acting group, with `P ∩ N` self-normalizing in `N`, is the normalizer of `P ∩ N`.
* `SemidirectProduct.mem_iff_left_mem_comap_inl`: if such a `P` contains the normal coordinates
  of its elements, then `P` is the subgroup of all elements with normal coordinate in `P`.
* `SemidirectProduct.map_mem_of_forall_mem_iff`,
  `SemidirectProduct.natCard_eq_natCard_mul_natCard_of_forall_mem_iff`: if the elements of a
  subgroup `P` are the `g` with `g.left ∈ B`, then `B` is stable under the acting group and
  `|P| = |B| · |Q|`.
* `SemidirectProduct.lift_apply`: the external lift evaluates a pair by multiplying the
  images of its components.
* `SemidirectProduct.monoidHom_ext`: a homomorphism from `N ⋊[φ] Q` to a monoid is determined by its
  restrictions to `N` and to `Q`.
* `SemidirectProduct.liftOfInvariant`: extend an invariant homomorphism from the normal factor
  trivially across the acting group. `SemidirectProduct.liftOfInvariant_unique` characterizes
  the extension by its restrictions to the two factors.
* `SemidirectProduct.range_monoidHomSubgroup`: the range of the semidirect-product
  multiplication homomorphism is `H ⊔ K`.
* `SemidirectProduct.ker_rightHom_sup_range_inr`: the kernel of the projection to the acting group
  and the acting group generate the semidirect product.
* `SemidirectProduct.index_ker_rightHom`: the kernel of the projection to the acting group has
  index the order of the acting group.
* `SemidirectProduct.isComplement'_ker_rightHom_range_inr`: that kernel and the image of the acting
  group are complements.
* `SemidirectProduct.conj_smul_range_inr_eq_iff`: an element of the normal factor normalizes the
  image of the acting group exactly when it is fixed by the action.
* `SemidirectProduct.mulEquivKerRightHom`: `SemidirectProduct.inl` is an isomorphism from the
  normal factor onto the kernel of the projection to the acting group.
* `SemidirectProduct.card_ker_rightHom`: that kernel has the cardinality of the normal factor.
* `SemidirectProduct.isComplement'_ker_rightHom_of_card_eq`: for finite factors of coprime orders,
  a subgroup of the order of the acting group complements that kernel.
* `SemidirectProduct.coprime_card_index_ker_rightHom`: if the two factors have coprime orders, that
  kernel has order coprime to its index.
* `SemidirectProduct.isSolvable_ker_rightHom` and
  `SemidirectProduct.isSolvable_quotient_ker_rightHom`: that kernel is solvable if the normal
  factor is, and the quotient by it is solvable if the acting group is.
* `SemidirectProduct.isSolvable`: a semidirect product of solvable groups is solvable.
* `SemidirectProduct.infinite_range_inl`: the image of the normal factor is infinite whenever the
  normal factor is infinite.
* `SemidirectProduct.mem_ker_monoidHomSubgroup_iff`: its kernel consists of antidiagonal pairs.
* `SemidirectProduct.ker_monoidHomSubgroup_le_ker_lift_iff`: an external lift kills this kernel
  exactly when the two maps agree on the intersection.
* `SemidirectProduct.injective_monoidHomSubgroup_iff`,
  `SemidirectProduct.surjective_monoidHomSubgroup_iff`, and
  `SemidirectProduct.bijective_monoidHomSubgroup_iff`: injectivity, surjectivity, and bijectivity
  criteria for `SemidirectProduct.monoidHomSubgroup`.
* `SemidirectProduct.mulEquivSup`: when moreover `H ⊓ K = ⊥`, multiplication is an isomorphism
  `H ⋊ K ≃* H ⊔ K`.
* `SemidirectProduct.mulEquivSubgroup_symm_trans_equivProd`,
  `SemidirectProduct.toEquiv_mulEquivSubgroup`, and
  `SemidirectProduct.toEquiv_mulEquivSubgroup_symm`: for a complement `D` of a normal subgroup `N`,
  `SemidirectProduct.mulEquivSubgroup` and `Subgroup.IsComplement.equiv` are mutually inverse
  modulo `SemidirectProduct.equivProd`.
* `SemidirectProduct.mulEquivSubgroup_symm_apply_left`,
  `SemidirectProduct.mulEquivSubgroup_symm_apply_right`,
  `SemidirectProduct.mulEquivSubgroup_symm_eq_inl_mul_inr`, and
  `SemidirectProduct.rightHom_comp_mulEquivSubgroup_symm`: projections and quotient description
  of `(SemidirectProduct.mulEquivSubgroup h).symm`.
* `SemidirectProduct.comapRightHomMap`: for `H ≤ Q`, an `H`-equivariant homomorphism `q : N →* N'`
  extends to `(n, h) ↦ (q n, h)` from the preimage of `H` in `N ⋊ Q` to `N' ⋊ H`.
* `SemidirectProduct.congrHom`: the coordinatewise action on `N ⋊[φ] Q` of a monoid that acts
  compatibly on `N` and `Q`.
* `SemidirectProduct.sum_univ_eq_sum_sum`: a sum over a finite semidirect product as an iterated sum
  over its two factors.
* `MonoidHom.secondFactorAction` and `MonoidHom.prodActionMulEquiv`: for a product action
  `φ : P × E →* MulAut Γ`, the second factor acts on `Γ ⋊ P` through `Γ`, and the iterated
  semidirect product `(Γ ⋊ P) ⋊ E` is isomorphic to `Γ ⋊[φ] (P × E)` in the original
  coordinates.
-/

public section

variable {G : Type*} [Group G] {H K : Subgroup G}

namespace SemidirectProduct

/-- **Conjugation of the normal factor**: `g * inl n * g⁻¹ = inl (g.left * φ g.right n * g.left⁻¹)`
for every element `g` of the semidirect product. -/
theorem mul_inl_mul_inv {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} (g : N ⋊[φ] Q)
    (n : N) : g * inl n * g⁻¹ = inl (g.left * φ g.right n * g.left⁻¹) := by
  ext <;> simp [mul_assoc]

end SemidirectProduct

namespace Subgroup

open SemidirectProduct

/-- A normal subgroup of the first factor remains normal in the semidirect product if the
acting group preserves it. -/
theorem normal_map_inl {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    (S : Subgroup N) [S.Normal] (hS : ∀ q n, n ∈ S → φ q n ∈ S) :
    (S.map (inl : N →* N ⋊[φ] Q)).Normal := by
  constructor
  rintro _ ⟨n, hn, rfl⟩ x
  rw [mul_inl_mul_inv]
  exact mem_map_of_mem _ (‹S.Normal›.conj_mem _ (hS _ _ hn) _)

end Subgroup

namespace SemidirectProduct

open scoped AffineAction in
/-- The range of the acting factor inclusion consists exactly of the elements with trivial
normal coordinate. -/
theorem range_inr_eq_preimage_left {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} :
    Set.range (inr : Q → N ⋊[φ] Q) = left ⁻¹' {1} := by
  rw [← MonoidHom.coe_range, ← stabilizer_one]
  ext x
  simp [MulAction.mem_stabilizer_iff, smul_def]

/-- Moving an element of the acting group past an element of the normal factor applies the action
to the latter: `inr g * inl n = inl (φ g n) * inr g`. This is Mathlib's `SemidirectProduct.inl_aut`
with `inr g` moved to the right. -/
theorem inr_mul_inl {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} (g : Q) (n : N) :
    (inr g * inl n : N ⋊[φ] Q) = inl (φ g n) * inr g := by
  rw [inl_aut, map_inv, inv_mul_cancel_right]

/-- When `a` fixes `t`, the elements `inr a` and `inl t` commute. -/
theorem commute_inr_inl {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {a : Q} {t : N}
    (ht : φ a t = t) : Commute (inr a : N ⋊[φ] Q) (inl t) := by
  ext <;> simp [ht]

/-- For an action by `MulDistribMulAction`, every element of the acting group commutes with the
image of a fixed point. -/
theorem commute_inr_inl_of_mem_fixedPoints {X S : Type*} [Group X] [Group S]
    [MulDistribMulAction S X] (s : S) {t : X} (ht : t ∈ FixedPoints.subgroup S X) :
    Commute (inr s : X ⋊[MulDistribMulAction.toMulAut S X] S) (inl t) :=
  commute_inr_inl ((FixedPoints.mem_subgroup S X t).1 ht s)

/-- For an action by `MulDistribMulAction`, the homomorphism `S × C → X ⋊ S`,
`(s, t) ↦ inr s * inl t`, where `C = FixedPoints.subgroup S X`: the images of `S` and of `C`
commute. -/
def prodFixedPointsHom (X S : Type*) [Group X] [Group S] [MulDistribMulAction S X] :
    S × FixedPoints.subgroup S X →* X ⋊[MulDistribMulAction.toMulAut S X] S :=
  inr.noncommCoprod (inl.comp (FixedPoints.subgroup S X).subtype) fun s t =>
    commute_inr_inl_of_mem_fixedPoints s t.property

@[simp]
theorem prodFixedPointsHom_apply {X S : Type*} [Group X] [Group S] [MulDistribMulAction S X]
    (x : S × FixedPoints.subgroup S X) :
    prodFixedPointsHom X S x = inr x.1 * inl (x.2 : X) :=
  MonoidHom.noncommCoprod_apply _ _ _ x

/-- When `a` fixes `t`, the powers of `inr a * inl t` are computed coordinatewise:
`(inr a * inl t) ^ n = inr (a ^ n) * inl (t ^ n)`. -/
theorem inr_mul_inl_pow {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {a : Q} {t : N}
    (ht : φ a t = t) (n : ℕ) : (inr a * inl t : N ⋊[φ] Q) ^ n = inr (a ^ n) * inl (t ^ n) := by
  rw [(commute_inr_inl ht).mul_pow, map_pow, map_pow]

/-- When `a` fixes `t` and `t ^ n = 1`, the `n`-th power of `inr a * inl t` is `inr (a ^ n)`. -/
theorem inr_mul_inl_pow_of_pow_eq_one {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    {a : Q} {t : N} (ht : φ a t = t) {n : ℕ} (htn : t ^ n = 1) :
    (inr a * inl t : N ⋊[φ] Q) ^ n = inr (a ^ n) := by
  rw [inr_mul_inl_pow ht, htn, map_one, mul_one]

/-- **Chinese remainder for power maps of `N ⋊ Q`.** For `|N|` and `|Q|` coprime, `i` coprime to
`|N|` and `j` coprime to `|Q|`, there is a power `j'` coprime to `|N ⋊ Q|` that agrees with `i` on
`N` and with `j` on `Q`. -/
theorem exists_pow_eq_pow_and_pow_eq {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    (hcop : (Nat.card N).Coprime (Nat.card Q)) {i j : ℕ} (hi : i.Coprime (Nat.card N))
    (hj : j.Coprime (Nat.card Q)) :
    ∃ j' : ℕ, j'.Coprime (Nat.card (N ⋊[φ] Q)) ∧ (∀ g : N, g ^ j' = g ^ i) ∧
      ∀ s : Q, s ^ j' = s ^ j := by
  obtain ⟨j', h₁, h₂⟩ := Nat.chineseRemainder hcop i j
  rw [card]
  refine ⟨j', Nat.Coprime.mul_right ?_ ?_, fun g => ?_, fun s => ?_⟩
  · rwa [Nat.Coprime, h₁.gcd_eq]
  · rwa [Nat.Coprime, h₂.gcd_eq]
  · rw [← pow_mod_natCard, h₁, pow_mod_natCard]
  · rw [← pow_mod_natCard, h₂, pow_mod_natCard]

/-- An element with trivial acting coordinate is the inclusion of its normal coordinate. -/
theorem inl_left_of_right_eq_one {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    {g : N ⋊[φ] Q} (h : g.right = 1) : inl g.left = g := by
  simpa only [h, map_one, mul_one] using inl_left_mul_inr_right g

/-- An element `g` commutes with `inr a` exactly when `a` fixes the normal coordinate of `g` and
commutes with its acting coordinate. -/
theorem commute_inr_iff {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {g : N ⋊[φ] Q}
    {a : Q} : Commute g (inr a) ↔ φ a g.left = g.left ∧ Commute g.right a := by
  simp only [Commute, SemiconjBy, SemidirectProduct.ext_iff, mul_left, mul_right, left_inr,
    right_inr, map_one, mul_one, one_mul]
  exact and_congr_left' eq_comm

/-- An element `n` of the normal factor is central in the semidirect product exactly when it is
central in the normal factor and fixed by the action. -/
theorem inl_mem_center_iff {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {n : N} :
    (inl n : N ⋊[φ] Q) ∈ Subgroup.center (N ⋊[φ] Q) ↔ n ∈ Subgroup.center N ∧ ∀ q, φ q n = n := by
  refine ⟨fun h ↦ ⟨Subgroup.mem_center_iff.mpr fun m ↦ inl_injective (φ := φ) ?_, fun q ↦ ?_⟩,
    fun ⟨hn, hq⟩ ↦ Subgroup.mem_center_iff.mpr fun g ↦ ?_⟩
  · rw [map_mul, map_mul, Subgroup.mem_center_iff.mp h]
  · exact (commute_inr_iff.mp (Subgroup.mem_center_iff.mp h (inr q)).symm).1
  · rw [← inl_left_mul_inr_right g]
    have hl : Commute g.left n := Subgroup.mem_center_iff.mp hn g.left
    exact (hl.map inl).mul_left (commute_inr_inl (hq g.right))

/-- When the normal factor is commutative, conjugating `inl n` by `x` applies the action of the
acting component of `x` to `n`: `x * inl n * x⁻¹ = inl (φ x.right n)`. -/
theorem mul_inl_mul_inv_of_comm {N Q : Type*} [CommGroup N] [Group Q] {φ : Q →* MulAut N}
    (x : N ⋊[φ] Q) (n : N) : x * inl n * x⁻¹ = inl (φ x.right n) := by
  rw [mul_inl_mul_inv, mul_inv_cancel_comm]

/-- A semidirect product of finite groups is finite. -/
instance instFinite {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} [Finite N]
    [Finite Q] : Finite (N ⋊[φ] Q) :=
  Finite.of_equiv _ equivProd.symm

/-- A semidirect product of finite types is a finite type, enumerated through the underlying
product of sets `SemidirectProduct.equivProd`. -/
instance instFintype {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} [Fintype N]
    [Fintype Q] : Fintype (N ⋊[φ] Q) :=
  Fintype.ofEquiv _ equivProd.symm

/-- If the elements of a subgroup `P` of `N ⋊[φ] Q` are the `g` with `g.left ∈ B`, then `B` is
stable under the action of `Q`, as `P` contains `inr q` and `inl b` for `b ∈ B`. -/
theorem map_mem_of_forall_mem_iff {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    {B : Subgroup N} {P : Subgroup (N ⋊[φ] Q)} (hP : ∀ g, g ∈ P ↔ g.left ∈ B) (q : Q) {b : N}
    (hb : b ∈ B) : φ q b ∈ B := by
  have hq (q : Q) : (inr q : N ⋊[φ] Q) ∈ P := (hP _).mpr (by simp)
  have hconj := P.mul_mem (P.mul_mem (hq q) ((hP (inl b)).mpr hb)) (hq q⁻¹)
  simpa [hP] using hconj

/-- A subgroup of `N ⋊[φ] Q` whose elements are the `g` with `g.left ∈ B` has `|B| · |Q|`
elements. -/
theorem natCard_eq_natCard_mul_natCard_of_forall_mem_iff {N Q : Type*} [Group N] [Group Q]
    {φ : Q →* MulAut N} {B : Subgroup N} {P : Subgroup (N ⋊[φ] Q)}
    (hP : ∀ g, g ∈ P ↔ g.left ∈ B) : Nat.card P = Nat.card B * Nat.card Q :=
  (Nat.card_congr ((equivProd.subtypeEquiv fun g ↦ by rw [hP, equivProd_apply]).trans
    Equiv.prodSubtypeFstEquivSubtypeProd)).trans (Nat.card_prod _ _)

/-- The lift of compatible homomorphisms evaluates a pair by multiplying the images of its
components. -/
@[simp]
theorem lift_apply {N D : Type*} [Group N] [Group D] {φ : G →* MulAut N}
    (f : N →* D) (g : G →* D)
    (h : ∀ b, f.comp (φ b).toMonoidHom = (MulAut.conj (g b)).toMonoidHom.comp f)
    (x : N ⋊[φ] G) : lift f g h x = f x.left * g x.right := by
  calc
    lift f g h x = lift f g h (inl x.left * inr x.right) := by
      rw [inl_left_mul_inr_right]
    _ = f x.left * g x.right := by rw [map_mul, lift_inl, lift_inr]

/-- Two homomorphisms from `N ⋊[φ] G` to a monoid `M` are equal if they agree after composition with
both `inl` and `inr`. This is `SemidirectProduct.hom_ext` for a target that is only a monoid, such
as the endomorphisms `Module.End k V` receiving a representation. -/
theorem monoidHom_ext {N M : Type*} [Group N] [MulOneClass M] {φ : G →* MulAut N}
    {f g : N ⋊[φ] G →* M} (hl : f.comp inl = g.comp inl) (hr : f.comp inr = g.comp inr) : f = g :=
  MonoidHom.ext fun x ↦ by
    rw [← inl_left_mul_inr_right x, map_mul, map_mul]
    exact congr_arg₂ (· * ·) (DFunLike.congr_fun hl x.left) (DFunLike.congr_fun hr x.right)

section LiftOfInvariant

variable {N D : Type*} [Group N] [MulOneClass D] {φ : G →* MulAut N}
  (f : N →* D) (hf : ∀ g n, f (φ g n) = f n)

/-- Extend an invariant homomorphism on the normal factor trivially across the acting group. -/
def liftOfInvariant : N ⋊[φ] G →* D where
  toFun x := f x.left
  map_one' := by simp
  map_mul' x y := by simp [hf]

/-- The extension of an invariant homomorphism uses only the normal coordinate. -/
@[simp]
theorem liftOfInvariant_apply (x : N ⋊[φ] G) :
    liftOfInvariant f hf x = f x.left := (rfl)

/-- Restriction to the normal factor recovers the given homomorphism. -/
@[simp]
theorem liftOfInvariant_comp_inl : (liftOfInvariant f hf).comp inl = f :=
  MonoidHom.ext fun n ↦ by simp

/-- The extension is trivial on the acting group. -/
@[simp]
theorem liftOfInvariant_comp_inr : (liftOfInvariant f hf).comp inr = 1 :=
  MonoidHom.ext fun g ↦ by simp

/-- The two restrictions determine the extension, even without associativity in the target. -/
theorem liftOfInvariant_unique (F : N ⋊[φ] G →* D) (hl : F.comp inl = f)
    (hr : F.comp inr = 1) : F = liftOfInvariant f hf :=
  monoidHom_ext (by simp [hl]) (by simp [hr])

end LiftOfInvariant

section ComapRightHomMap

variable {N N' Q : Type*} [Group N] [Group N'] [Group Q] {φ : Q →* MulAut N}
  {H : Subgroup Q} {ψ : H →* MulAut N'} (q : N →* N')
  (hq : ∀ (h : H) (n : N), q (φ h n) = ψ h (q n))

/-- **The projection to a semidirect product over a subgroup.** Let `Q` act on `N` by `φ` and let
a subgroup `H ≤ Q` act on `N'` by `ψ`. An `H`-equivariant homomorphism `q : N →* N'` extends to a
homomorphism `(n, h) ↦ (q n, h)` from the preimage of `H` in `N ⋊[φ] Q` to `N' ⋊[ψ] H`. -/
def comapRightHomMap : H.comap (rightHom : N ⋊[φ] Q →* Q) →* N' ⋊[ψ] H where
  toFun x := ⟨q x.val.left, ⟨x.val.right, x.property⟩⟩
  map_one' := by ext <;> simp
  map_mul' x y := SemidirectProduct.ext
    (by simpa using hq ⟨x.val.right, x.property⟩ y.val.left) (Subtype.ext (by simp))

@[simp]
theorem comapRightHomMap_left (x : H.comap (rightHom : N ⋊[φ] Q →* Q)) :
    (comapRightHomMap q hq x).left = q x.val.left :=
  (rfl)

@[simp]
theorem coe_comapRightHomMap_right (x : H.comap (rightHom : N ⋊[φ] Q →* Q)) :
    ((comapRightHomMap q hq x).right : Q) = x.val.right :=
  (rfl)

end ComapRightHomMap

/-- The image of the lift of compatible homomorphisms is generated by the images of the two
homomorphisms. -/
@[simp]
theorem range_lift {N D : Type*} [Group N] [Group D] {φ : G →* MulAut N}
    (f : N →* D) (g : G →* D)
    (h : ∀ b, f.comp (φ b).toMonoidHom = (MulAut.conj (g b)).toMonoidHom.comp f) :
    (lift f g h).range = f.range ⊔ g.range := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    rw [lift_apply]
    exact Subgroup.mul_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨inl n, lift_inl ..⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨inr b, lift_inr ..⟩

/-- Restricting subgroup multiplication to the left factor gives the subgroup inclusion. -/
@[simp]
theorem monoidHomSubgroup_comp_inl (hLE : K ≤ Subgroup.normalizer (H : Set G)) :
    (monoidHomSubgroup hLE).comp inl = H.subtype := by
  ext x
  simp

/-- Restricting subgroup multiplication to the right factor gives the subgroup inclusion. -/
@[simp]
theorem monoidHomSubgroup_comp_inr (hLE : K ≤ Subgroup.normalizer (H : Set G)) :
    (monoidHomSubgroup hLE).comp inr = K.subtype := by
  ext x
  simp

/-- Multiplication from the semidirect product of a subgroup with a subgroup normalizing it is onto
the join of the two subgroups. -/
@[simp]
theorem range_monoidHomSubgroup (hLE : K ≤ Subgroup.normalizer (H : Set G)) :
    (monoidHomSubgroup hLE).range = H ⊔ K := by
  rw [monoidHomSubgroup, range_lift, Subgroup.range_subtype, Subgroup.range_subtype]

/-- A homomorphism of semidirect products over the acting group preserves the coordinate in the
acting group. -/
theorem right_apply_of_rightHom_comp {N N' Q : Type*} [Group N] [Group N'] [Group Q]
    {φ : Q →* MulAut N} {φ' : Q →* MulAut N'} {f : N ⋊[φ] Q →* N' ⋊[φ'] Q}
    (hf : rightHom.comp f = rightHom) (x : N ⋊[φ] Q) : (f x).right = x.right := by
  simpa using DFunLike.congr_fun hf x

/-- A map of semidirect products is surjective if it is surjective on both factors. -/
theorem map_surjective {N N' Q Q' : Type*} [Group N] [Group N'] [Group Q] [Group Q']
    {φ : Q →* MulAut N} {φ' : Q' →* MulAut N'} {fn : N →* N'} {f : Q →* Q'}
    (h : ∀ q, fn.comp (φ q).toMonoidHom = (φ' (f q)).toMonoidHom.comp fn)
    (hfn : Function.Surjective fn) (hf : Function.Surjective f) :
    Function.Surjective (map fn f h) := fun y ↦ by
  obtain ⟨n, hn⟩ := hfn y.left
  obtain ⟨q, hq⟩ := hf y.right
  exact ⟨⟨n, q⟩, SemidirectProduct.ext (by simpa using hn) (by simpa using hq)⟩

/-- If the homomorphism of normal factors is injective, then the kernel of a semidirect product map
is the image of the kernel on the acting group under the canonical section. -/
theorem ker_map_of_injective_left {N N' Q Q' : Type*} [Group N] [Group N'] [Group Q] [Group Q']
    {φ : Q →* MulAut N} {φ' : Q' →* MulAut N'} {fn : N →* N'} (f : Q →* Q')
    (h : ∀ q, fn.comp (φ q).toMonoidHom = (φ' (f q)).toMonoidHom.comp fn)
    (hfn : Function.Injective fn) : (map fn f h).ker = f.ker.map inr := by
  ext x
  simp only [MonoidHom.mem_ker, SemidirectProduct.ext_iff, map_left, map_right, one_left, one_right,
    map_eq_one_iff fn hfn, Subgroup.mem_map, left_inr, right_inr]
  exact ⟨fun hx ↦ ⟨x.right, hx.2, hx.1.symm, rfl⟩, by rintro ⟨q, hq, hx, rfl⟩; exact ⟨hx.symm, hq⟩⟩

/-- A semidirect product map fixing the normal factor has kernel equal to the image
of the acting homomorphism's kernel under the canonical section. -/
theorem ker_map_id_left {N Q Q' : Type*} [Group N] [Group Q] [Group Q']
    {φ : Q →* MulAut N} {φ' : Q' →* MulAut N} (f : Q →* Q')
    (h : ∀ q, (MonoidHom.id N).comp (φ q).toMonoidHom =
      (φ' (f q)).toMonoidHom.comp (MonoidHom.id N)) :
    (map (MonoidHom.id N) f h).ker = f.ker.map inr :=
  ker_map_of_injective_left f h Function.injective_id

/-- If the homomorphism of acting groups is injective, then the kernel of a semidirect product map
is the image of the kernel on the normal factor. -/
theorem ker_map_of_injective_right {N N' Q Q' : Type*} [Group N] [Group N'] [Group Q] [Group Q']
    {φ : Q →* MulAut N} {φ' : Q' →* MulAut N'} (fn : N →* N') {f : Q →* Q'}
    (h : ∀ q, fn.comp (φ q).toMonoidHom = (φ' (f q)).toMonoidHom.comp fn)
    (hf : Function.Injective f) : (map fn f h).ker = fn.ker.map inl := by
  ext x
  simp only [MonoidHom.mem_ker, SemidirectProduct.ext_iff, map_left, map_right, one_left, one_right,
    map_eq_one_iff f hf, Subgroup.mem_map, left_inl, right_inl]
  exact ⟨fun hx ↦ ⟨x.left, hx.1, rfl, hx.2.symm⟩, by rintro ⟨n, hn, rfl, hx⟩; exact ⟨hn, hx.symm⟩⟩

/-- Injective homomorphisms of the two factors induce an injective homomorphism of semidirect
products. -/
theorem map_injective {N N' Q Q' : Type*} [Group N] [Group N'] [Group Q] [Group Q']
    {φ : Q →* MulAut N} {φ' : Q' →* MulAut N'} {fn : N →* N'} {f : Q →* Q'}
    (h : ∀ q, fn.comp (φ q).toMonoidHom = (φ' (f q)).toMonoidHom.comp fn)
    (hfn : Function.Injective fn) (hf : Function.Injective f) :
    Function.Injective (map fn f h) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_map_of_injective_right fn h hf,
    (MonoidHom.ker_eq_bot_iff fn).mpr hfn, Subgroup.map_bot]

/-- An element is in the image of a homomorphism of semidirect products exactly when each of its
two coordinates is in the image of the homomorphism of the corresponding factors. -/
theorem mem_range_map_iff {N N' Q Q' : Type*} [Group N] [Group N'] [Group Q] [Group Q']
    {φ : Q →* MulAut N} {φ' : Q' →* MulAut N'} {fn : N →* N'} {f : Q →* Q'}
    (h : ∀ q, fn.comp (φ q).toMonoidHom = (φ' (f q)).toMonoidHom.comp fn) {y : N' ⋊[φ'] Q'} :
    y ∈ (map fn f h).range ↔ y.left ∈ fn.range ∧ y.right ∈ f.range := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.left, (map_left ..).symm⟩, ⟨x.right, (map_right ..).symm⟩⟩
  · rintro ⟨⟨n, hn⟩, ⟨q, hq⟩⟩
    exact ⟨⟨n, q⟩, SemidirectProduct.ext hn hq⟩

/-- **Pullback of semidirect products.** If the homomorphism of normal factors is bijective, then
`N ⋊[φ] Q` is the pullback of `N' ⋊[φ'] Q'` along the homomorphism `f : Q →* Q'` of acting
groups. -/
theorem existsUnique_map_eq {N N' Q Q' : Type*} [Group N] [Group N'] [Group Q] [Group Q']
    {φ : Q →* MulAut N} {φ' : Q' →* MulAut N'} {fn : N →* N'} {f : Q →* Q'}
    (h : ∀ q, fn.comp (φ q).toMonoidHom = (φ' (f q)).toMonoidHom.comp fn)
    (hfn : Function.Bijective fn) {x : N' ⋊[φ'] Q'} {q : Q} (hx : x.right = f q) :
    ∃! y : N ⋊[φ] Q, map fn f h y = x ∧ y.right = q := by
  obtain ⟨n, hn⟩ := hfn.surjective x.left
  refine ⟨⟨n, q⟩, ⟨SemidirectProduct.ext (by simp [hn]) (by simp [hx]), rfl⟩, ?_⟩
  rintro y ⟨rfl, rfl⟩
  exact SemidirectProduct.ext (hfn.injective (by simp [hn])) rfl

/-- The kernel of the projection of a semidirect product to the acting group, together with the
image of the acting group, generates the semidirect product. -/
@[simp]
theorem ker_rightHom_sup_range_inr {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} :
    (rightHom : N ⋊[φ] Q →* Q).ker ⊔ (inr : Q →* N ⋊[φ] Q).range = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  rw [← inl_left_mul_inr_right x]
  exact Subgroup.mul_mem_sup (by rw [← range_inl_eq_ker_rightHom]; exact ⟨_, rfl⟩) ⟨_, rfl⟩

/-- The kernel of the projection of a semidirect product to the acting group, which is the image of
the normal factor, has index the order of the acting group. -/
@[simp]
theorem index_ker_rightHom {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} :
    (rightHom : N ⋊[φ] Q →* Q).ker.index = Nat.card Q := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr rightHom_surjective, Subgroup.card_top]

/-- The kernel of the projection to the acting group, which is the image of the normal factor, and
the image of the acting group are complements in the semidirect product. -/
theorem isComplement'_ker_rightHom_range_inr {N Q : Type*} [Group N] [Group Q]
    {φ : Q →* MulAut N} :
    (rightHom : N ⋊[φ] Q →* Q).ker.IsComplement' (inr : Q →* N ⋊[φ] Q).range := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ (Set.eq_univ_of_forall fun x => ?_)
  · rw [Subgroup.disjoint_def]
    rintro _ hx ⟨q, rfl⟩
    rw [MonoidHom.mem_ker, rightHom_inr] at hx
    rw [hx, map_one]
  · rw [← inl_left_mul_inr_right x]
    exact Set.mul_mem_mul (by simp) ⟨x.right, rfl⟩

open scoped Pointwise in
/-- An element `inl n` of the normal factor normalizes the image of the acting group exactly when
`n` is fixed by the action. -/
theorem conj_smul_range_inr_eq_iff {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    {n : N} :
    MulAut.conj (inl n : N ⋊[φ] Q) • (inr : Q →* N ⋊[φ] Q).range = (inr : Q →* N ⋊[φ] Q).range ↔
      ∀ g : Q, φ g n = n := by
  -- Conjugating `inr g` by `inl n` gives `inl (n * (φ g n)⁻¹) * inr g`.
  have hconj (g : Q) : MulAut.conj (inl n : N ⋊[φ] Q) (inr g) = inl (n * (φ g n)⁻¹) * inr g := by
    ext <;> simp
  constructor
  · intro h g
    obtain ⟨g', hg'⟩ : MulAut.conj (inl n : N ⋊[φ] Q) (inr g) ∈ (inr : Q →* N ⋊[φ] Q).range :=
      h ▸ Subgroup.smul_mem_pointwise_smul _ _ _ ⟨g, rfl⟩
    have hleft := congrArg SemidirectProduct.left (hg'.trans (hconj g))
    rw [eq_comm]
    simpa [mul_inv_eq_one] using hleft.symm
  · intro h
    have hfix (g : Q) : MulAut.conj (inl n : N ⋊[φ] Q) • (inr g : N ⋊[φ] Q) = inr g := by
      rw [MulAut.smul_def, hconj, h, mul_inv_cancel, map_one, one_mul]
    ext x
    rw [Subgroup.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (hfix g).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨inr g, ⟨g, rfl⟩, hfix g⟩

/-- **The normal factor is the kernel of the projection.** `SemidirectProduct.inl` is an
isomorphism from `N` onto the kernel of `SemidirectProduct.rightHom : N ⋊[φ] Q →* Q`. -/
noncomputable def mulEquivKerRightHom {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} :
    N ≃* (rightHom : N ⋊[φ] Q →* Q).ker :=
  (MonoidHom.ofInjective inl_injective).trans (MulEquiv.subgroupCongr range_inl_eq_ker_rightHom)

/-- `SemidirectProduct.mulEquivKerRightHom` sends `n` to `inl n`. -/
@[simp]
theorem coe_mulEquivKerRightHom_apply {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    (n : N) : (mulEquivKerRightHom (φ := φ) n : N ⋊[φ] Q) = inl n := by
  simp [mulEquivKerRightHom, MonoidHom.ofInjective_apply]

/-- The inverse of `SemidirectProduct.mulEquivKerRightHom` sends an element of the kernel of
`SemidirectProduct.rightHom` to its normal component. -/
@[simp]
theorem mulEquivKerRightHom_symm_apply {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    (x : (rightHom : N ⋊[φ] Q →* Q).ker) :
    (mulEquivKerRightHom (φ := φ)).symm x = (x : N ⋊[φ] Q).left := by
  rw [MulEquiv.symm_apply_eq]
  ext
  · simp
  · simpa using MonoidHom.mem_ker.mp x.property

/-- The kernel of the projection to the acting group has the cardinality of the normal factor. -/
theorem card_ker_rightHom {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} :
    Nat.card (rightHom : N ⋊[φ] Q →* Q).ker = Nat.card N :=
  (Nat.card_congr (mulEquivKerRightHom (φ := φ)).toEquiv).symm

/-- In a semidirect product of finite groups of coprime orders, every subgroup of the order of the
acting group is a complement of the kernel of the projection to the acting group. -/
theorem isComplement'_ker_rightHom_of_card_eq {N Q : Type*} [Group N] [Group Q]
    {φ : Q →* MulAut N} [Finite N] [Finite Q] {L : Subgroup (N ⋊[φ] Q)}
    (hL : Nat.card L = Nat.card Q) (hcop : Nat.Coprime (Nat.card N) (Nat.card Q)) :
    (rightHom : N ⋊[φ] Q →* Q).ker.IsComplement' L := by
  apply Subgroup.isComplement'_of_coprime
  · rw [card_ker_rightHom, hL, card]
  · rwa [card_ker_rightHom, hL]

/-- If the orders of the acting group and the normal factor are coprime, the kernel of
`SemidirectProduct.rightHom`, the image of the normal factor, has order coprime to its index. -/
theorem coprime_card_index_ker_rightHom {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    (hcop : Nat.Coprime (Nat.card Q) (Nat.card N)) :
    Nat.Coprime (Nat.card (rightHom : N ⋊[φ] Q →* Q).ker)
      (rightHom : N ⋊[φ] Q →* Q).ker.index := by
  rw [index_ker_rightHom, ← Nat.card_congr mulEquivKerRightHom.toEquiv]
  exact hcop.symm

/-- The kernel of `SemidirectProduct.rightHom` is solvable if the normal factor is. -/
instance isSolvable_ker_rightHom {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    [Group.IsSolvable N] : Group.IsSolvable (rightHom : N ⋊[φ] Q →* Q).ker :=
  Group.isSolvable_of_surjective (f := mulEquivKerRightHom.toMonoidHom) (MulEquiv.surjective _)

/-- The quotient by the kernel of `SemidirectProduct.rightHom` is solvable if the acting group
is. -/
instance isSolvable_quotient_ker_rightHom {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    [Group.IsSolvable Q] : Group.IsSolvable ((N ⋊[φ] Q) ⧸ (rightHom : N ⋊[φ] Q →* Q).ker) :=
  Group.isSolvable_of_surjective
    (f := (QuotientGroup.quotientKerEquivOfSurjective _ rightHom_surjective).symm.toMonoidHom)
    (MulEquiv.surjective _)

/-- A semidirect product of solvable groups is solvable, being an extension of the acting group by
the normal factor. -/
instance isSolvable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    [Group.IsSolvable N] [Group.IsSolvable Q] : Group.IsSolvable (N ⋊[φ] Q) :=
  Group.isSolvable_of_subgroup_quotient (rightHom : N ⋊[φ] Q →* Q).ker

section mulEquivSubgroup

variable {N : Subgroup G} [N.Normal] {D : Subgroup G} (h : N.IsComplement' D)

/-- The inverse of `mulEquivSubgroup h` sends `g` to its complement decomposition `g = n * d`,
read as a pair in the semidirect product. -/
theorem mulEquivSubgroup_symm_apply_eq (g : G) :
    (mulEquivSubgroup h).symm g = equivProd.symm (h.equiv g) := by
  apply (mulEquivSubgroup h).injective
  rw [MulEquiv.apply_symm_apply, mulEquivSubgroup_apply]
  exact (h.equiv_fst_mul_equiv_snd g).symm

/-- The normal component of `(mulEquivSubgroup h).symm g` is the `N`-factor of `g = n * d`. -/
theorem mulEquivSubgroup_symm_apply_left (g : G) :
    ((mulEquivSubgroup h).symm g).left = (h.equiv g).1 := by
  rw [mulEquivSubgroup_symm_apply_eq, equivProd_symm_apply_left]

/-- The acting component of `(mulEquivSubgroup h).symm g` is the `D`-factor of `g = n * d`. -/
theorem mulEquivSubgroup_symm_apply_right (g : G) :
    ((mulEquivSubgroup h).symm g).right = (h.equiv g).2 := by
  rw [mulEquivSubgroup_symm_apply_eq, equivProd_symm_apply_right]

/-- The isomorphism `N ⋊ D ≃* G` of complementary subgroups is inverse to the complement
decomposition: its inverse, followed by the identification of `N ⋊ D` with `N × D` as types, is
`Subgroup.IsComplement.equiv`. -/
theorem mulEquivSubgroup_symm_trans_equivProd :
    (mulEquivSubgroup h).symm.toEquiv.trans equivProd = h.equiv :=
  Equiv.ext fun g =>
    (congrArg equivProd (mulEquivSubgroup_symm_apply_eq h g)).trans (equivProd.apply_symm_apply _)

/-- The underlying homomorphism of `SemidirectProduct.mulEquivSubgroup` is subgroup
multiplication. -/
@[simp]
theorem coe_mulEquivSubgroup :
    MonoidHom.ofClass (mulEquivSubgroup h) =
      monoidHomSubgroup (N.normalizer_eq_top ▸ le_top) := by
  ext x
  exact mulEquivSubgroup_apply h x

/-- As an equivalence of types, `SemidirectProduct.mulEquivSubgroup` factors through `N × D` via
the inverse of the complement decomposition `Subgroup.IsComplement.equiv`. -/
theorem toEquiv_mulEquivSubgroup :
    (mulEquivSubgroup h).toEquiv = equivProd.trans h.equiv.symm := by
  ext x
  exact mulEquivSubgroup_apply h x

/-- The inverse of `SemidirectProduct.mulEquivSubgroup` is the complement decomposition
`Subgroup.IsComplement.equiv` read in the semidirect product. -/
theorem toEquiv_mulEquivSubgroup_symm :
    (mulEquivSubgroup h).symm.toEquiv = h.equiv.trans equivProd.symm :=
  congrArg Equiv.symm (toEquiv_mulEquivSubgroup h)

/-- `(SemidirectProduct.mulEquivSubgroup h).symm` decomposes an element into the product of its
left and right subgroup components inside the semidirect product. -/
theorem mulEquivSubgroup_symm_eq_inl_mul_inr (g : G) :
    (mulEquivSubgroup h).symm g = inl (h.equiv g).1 * inr (h.equiv g).2 := by
  rw [← inl_left_mul_inr_right ((mulEquivSubgroup h).symm g), mulEquivSubgroup_symm_apply_left,
    mulEquivSubgroup_symm_apply_right]

/-- On the normal factor, `(SemidirectProduct.mulEquivSubgroup h).symm` agrees with
`SemidirectProduct.inl`. -/
theorem mulEquivSubgroup_symm_coe_left (x : N) :
    (mulEquivSubgroup h).symm (x : G) = inl x :=
  (MulEquiv.symm_apply_eq _).mpr (by simp)

/-- On the complementary factor, `(SemidirectProduct.mulEquivSubgroup h).symm` agrees with
`SemidirectProduct.inr`. -/
theorem mulEquivSubgroup_symm_coe_right (x : D) :
    (mulEquivSubgroup h).symm (x : G) = inr x :=
  (MulEquiv.symm_apply_eq _).mpr (by simp)

/-- Restricting `(SemidirectProduct.mulEquivSubgroup h).symm` to the normal factor gives
`SemidirectProduct.inl`. -/
@[simp]
theorem mulEquivSubgroup_symm_comp_subtype_left :
    (MonoidHom.ofClass (mulEquivSubgroup h).symm).comp N.subtype = inl :=
  MonoidHom.ext (mulEquivSubgroup_symm_coe_left h)

/-- Restricting `(SemidirectProduct.mulEquivSubgroup h).symm` to the complementary factor gives
`SemidirectProduct.inr`. -/
@[simp]
theorem mulEquivSubgroup_symm_comp_subtype_right :
    (MonoidHom.ofClass (mulEquivSubgroup h).symm).comp D.subtype = inr :=
  MonoidHom.ext (mulEquivSubgroup_symm_coe_right h)

/-- Projecting `(SemidirectProduct.mulEquivSubgroup h).symm` to the complementary factor agrees
with `Subgroup.IsComplement'.QuotientMulEquiv` after the quotient map. -/
@[simp]
theorem rightHom_comp_mulEquivSubgroup_symm :
    rightHom.comp (MonoidHom.ofClass (mulEquivSubgroup h).symm) =
      (MonoidHom.ofClass h.symm.QuotientMulEquiv).comp (QuotientGroup.mk' N) := by
  apply MonoidHom.ext
  intro g
  obtain ⟨z, rfl⟩ := (mulEquivSubgroup h).surjective g
  have hz : (QuotientGroup.mk' N) (z.left : G) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr z.left.property
  have hy : h.symm.QuotientMulEquiv.symm z.right = QuotientGroup.mk' N (z.right : G) :=
    h.symm.QuotientMulEquiv_symm_apply z.right
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply, rightHom_eq_right,
    MonoidHom.comp_apply, MonoidHom.coe_ofClass, mulEquivSubgroup_apply, map_mul, hz, one_mul,
    ← hy, MulEquiv.apply_symm_apply]

end mulEquivSubgroup

/-- If `N` is infinite, then the image of `SemidirectProduct.inl` in `N ⋊[φ] Q` is infinite. -/
theorem infinite_range_inl {N Q : Type*} [Group N] [Infinite N] [Group Q] {φ : Q →* MulAut N} :
    Infinite (inl : N →* N ⋊[φ] Q).range :=
  (Equiv.ofBijective (inl : N →* N ⋊[φ] Q).rangeRestrict
    ⟨fun _ _ h ↦ inl_injective (congrArg Subtype.val h),
      MonoidHom.rangeRestrict_surjective _⟩).infinite_iff.mp ‹_›

section MonoidHomSubgroup

variable (hLE : K ≤ Subgroup.normalizer (H : Set G))

/-- The kernel of multiplication consists of the antidiagonal pairs in the intersection. -/
theorem mem_ker_monoidHomSubgroup_iff
    (x : H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion hLE)] K) :
    x ∈ (monoidHomSubgroup hLE).ker ↔ (x.left : G) = (x.right : G)⁻¹ := by
  rw [MonoidHom.mem_ker, monoidHomSubgroup_apply, mul_eq_one_iff_eq_inv]

/-- Multiplication from `H ⋊ K` has trivial kernel precisely when `H` and `K` are disjoint. -/
@[simp]
theorem ker_monoidHomSubgroup_eq_bot_iff :
    (monoidHomSubgroup hLE).ker = ⊥ ↔ Disjoint H K := by
  rw [eq_bot_iff, disjoint_iff_inf_le]
  constructor
  · intro hker g ⟨hgH, hgK⟩
    let x : H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion hLE)] K :=
      ⟨⟨g, hgH⟩, ⟨g⁻¹, K.inv_mem hgK⟩⟩
    have hx : x ∈ (monoidHomSubgroup hLE).ker := by
      rw [mem_ker_monoidHomSubgroup_iff]
      exact (inv_inv g).symm
    exact congrArg (fun y => (y.left : G)) (Subgroup.mem_bot.mp (hker hx))
  · intro hdisj x hx
    have hpair := (mem_ker_monoidHomSubgroup_iff hLE x).mp hx
    have hmem : (x.left : G) ∈ H ⊓ K :=
      ⟨x.left.property, hpair ▸ K.inv_mem x.right.property⟩
    have hl : (x.left : G) = 1 := Subgroup.mem_bot.mp (hdisj hmem)
    have hr : (x.right : G) = 1 := inv_eq_one.mp (hpair.symm.trans hl)
    exact SemidirectProduct.ext (Subtype.ext hl) (Subtype.ext hr)

/-- Multiplication from `H ⋊ K` is injective precisely when `H` and `K` are disjoint. -/
theorem injective_monoidHomSubgroup_iff :
    Function.Injective (monoidHomSubgroup hLE) ↔ Disjoint H K :=
  (MonoidHom.ker_eq_bot_iff _).symm.trans (ker_monoidHomSubgroup_eq_bot_iff hLE)

/-- Multiplication from `H ⋊ K` is surjective precisely when `H` and `K` generate `G`. -/
theorem surjective_monoidHomSubgroup_iff :
    Function.Surjective (monoidHomSubgroup hLE) ↔ H ⊔ K = ⊤ :=
  MonoidHom.range_eq_top.symm.trans (by rw [range_monoidHomSubgroup])

/-- Multiplication from `H ⋊ K` is bijective precisely when `H` and `K` are complements. -/
theorem bijective_monoidHomSubgroup_iff :
    Function.Bijective (monoidHomSubgroup hLE) ↔ H.IsComplement' K :=
  equivProd.bijective_comp fun x : H × K => (x.1 : G) * x.2

/-- **A semidirect product of two subgroups meeting trivially is their join.** If `K` normalizes
`H` and `H ⊓ K = ⊥`, multiplication is an isomorphism `H ⋊ K ≃* H ⊔ K`. -/
noncomputable def mulEquivSup (h : H ⊓ K = ⊥) :
    H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion hLE)] K ≃* ↥(H ⊔ K) :=
  (MonoidHom.ofInjective ((injective_monoidHomSubgroup_iff hLE).mpr (disjoint_iff.mpr h))).trans
    (MulEquiv.subgroupCongr (range_monoidHomSubgroup hLE))

@[simp]
theorem coe_mulEquivSup_apply (h : H ⊓ K = ⊥)
    (x : H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion hLE)] K) :
    (mulEquivSup hLE h x : G) = x.left * x.right :=
  monoidHomSubgroup_apply hLE x

/-- The two components of the inverse of `mulEquivSup` multiply back to the given element. -/
theorem left_mul_right_mulEquivSup_symm_apply (h : H ⊓ K = ⊥) (g : ↥(H ⊔ K)) :
    (((mulEquivSup hLE h).symm g).left : G) * ((mulEquivSup hLE h).symm g).right = g := by
  rw [← coe_mulEquivSup_apply hLE h, MulEquiv.apply_symm_apply]

variable {D : Type*} [Group D]
variable (f : H →* D) (g : K →* D)
variable (hconj : ∀ b : K,
  f.comp (((H.normalizerMonoidHom).comp (Subgroup.inclusion hLE)) b).toMonoidHom =
    (MulAut.conj (g b)).toMonoidHom.comp f)

/-- The semidirect-product map kills the kernel of multiplication exactly when its two
restrictions agree on the intersection of the subgroups. -/
theorem ker_monoidHomSubgroup_le_ker_lift_iff :
    (monoidHomSubgroup hLE).ker ≤ (lift f g hconj).ker ↔
      ∀ a : ↥(H ⊓ K), f ⟨a, a.property.1⟩ = g ⟨a, a.property.2⟩ := by
  constructor
  · intro h a
    let x : H ⋊[(H.normalizerMonoidHom).comp (Subgroup.inclusion hLE)] K :=
      ⟨⟨a, a.property.1⟩, ⟨(a : G)⁻¹, K.inv_mem a.property.2⟩⟩
    have hx : x ∈ (monoidHomSubgroup hLE).ker := by
      rw [mem_ker_monoidHomSubgroup_iff]
      exact (inv_inv (a : G)).symm
    have heq := MonoidHom.mem_ker.mp (h hx)
    -- Identify the explicitly constructed second component with inversion in K.
    have hr : x.right = (⟨a, a.property.2⟩ : K)⁻¹ :=
      Subtype.ext (Subgroup.coe_inv _ _).symm
    have hval : lift f g hconj x = f ⟨a, a.property.1⟩ * (g ⟨a, a.property.2⟩)⁻¹ := by
      rw [lift_apply, hr, map_inv]
    rw [hval, mul_inv_eq_one] at heq
    exact heq
  · intro hagree x hx
    have hpair := (mem_ker_monoidHomSubgroup_iff hLE x).mp hx
    have hright : (x.right : G) ∈ H := by
      rw [← inv_inv (x.right : G), ← hpair]
      exact H.inv_mem x.left.property
    have heq := hagree ⟨x.right, hright, x.right.property⟩
    have hleft : x.left = (⟨x.right, hright⟩ : H)⁻¹ :=
      Subtype.ext (hpair.trans (Subgroup.coe_inv _ _).symm)
    rw [MonoidHom.mem_ker, lift_apply, hleft, map_inv, heq, inv_mul_cancel]

end MonoidHomSubgroup

section CongrHom

variable {Γ N Q : Type*} [Monoid Γ] [Group N] [Group Q] (φ : Q →* MulAut N)
  (αN : Γ →* MulAut N) (αQ : Γ →* MulAut Q)
  (hφ : ∀ (γ : Γ) (q : Q) (n : N), αN γ (φ q n) = φ (αQ γ q) (αN γ n))

include hφ in
/-- The action of a monoid `Γ` on `N ⋊[φ] Q` by `γ • ⟨n, q⟩ = ⟨αN γ n, αQ γ q⟩`, for actions `αN`
and `αQ` of `Γ` that are compatible with `φ`. -/
def congrHom : Γ →* MulAut (N ⋊[φ] Q) where
  toFun γ := SemidirectProduct.congr (αN γ) (αQ γ) fun q ↦ by
    ext n
    exact hφ γ q n
  map_one' := by ext x <;> simp
  map_mul' γ δ := by ext x <;> simp

@[simp]
theorem congrHom_apply (γ : Γ) (x : N ⋊[φ] Q) :
    congrHom φ αN αQ hφ γ x = ⟨αN γ x.left, αQ γ x.right⟩ :=
  (rfl)

end CongrHom

end SemidirectProduct

namespace MonoidHom

section ProductAction

variable {Γ P E : Type*} [Group Γ] [Group P]

section Monoid

variable [Monoid E] (φ : P × E →* MulAut Γ)

/-- For a product action of `P × E` on `Γ`, the second factor acts on `Γ ⋊ P` through its action
on `Γ`, fixing the `P`-coordinate. The two factors commute, so this is an action by
automorphisms. -/
def secondFactorAction : E →* MulAut (Γ ⋊[φ.comp (inl P E)] P) where
  toFun e := SemidirectProduct.congr (φ.comp (inr P E) e) (MulEquiv.refl P) fun p ↦
    (φ.commute_apply_mk_one_apply_one_mk p e).symm.eq
  map_one' := by
    ext x
    · simp [← Prod.one_eq_mk]
    · simp
  map_mul' e f := by
    ext x
    · simp [← Prod.one_mk_mul_one_mk, -Prod.mk_mul_mk]
    · simp

/-- `MonoidHom.secondFactorAction` acts on the `Γ`-coordinate through the product action. -/
@[simp]
theorem secondFactorAction_apply_left (e : E) (x : Γ ⋊[φ.comp (inl P E)] P) :
    (φ.secondFactorAction e x).left = φ (1, e) x.left := by
  simp [secondFactorAction]

/-- `MonoidHom.secondFactorAction` fixes the `P`-coordinate. -/
@[simp]
theorem secondFactorAction_apply_right (e : E) (x : Γ ⋊[φ.comp (inl P E)] P) :
    (φ.secondFactorAction e x).right = x.right := by
  simp [secondFactorAction]

/-- The inverse of `MonoidHom.secondFactorAction e` acts on the `Γ`-coordinate through the
inverse of `φ (1, e)`. -/
@[simp]
theorem secondFactorAction_symm_apply_left (e : E) (x : Γ ⋊[φ.comp (inl P E)] P) :
    ((φ.secondFactorAction e).symm x).left = (φ (1, e)).symm x.left := by
  simp [secondFactorAction]

/-- The inverse of `MonoidHom.secondFactorAction e` fixes the `P`-coordinate. -/
@[simp]
theorem secondFactorAction_symm_apply_right (e : E) (x : Γ ⋊[φ.comp (inl P E)] P) :
    ((φ.secondFactorAction e).symm x).right = x.right := by
  simp [secondFactorAction]

end Monoid

variable [Group E] (φ : P × E →* MulAut Γ)

/-- Iterating the commuting semidirect actions of the two factors of a product action gives the
semidirect product for the product action. -/
def prodActionMulEquiv :
    (Γ ⋊[φ.comp (inl P E)] P) ⋊[φ.secondFactorAction] E ≃* Γ ⋊[φ] (P × E) :=
  { SemidirectProduct.equivProd.trans <|
      (Equiv.prodCongr SemidirectProduct.equivProd (Equiv.refl E)).trans <|
        (Equiv.prodAssoc Γ P E).trans SemidirectProduct.equivProd.symm with
    map_mul' x y := by ext <;> simp }

/-- `MonoidHom.prodActionMulEquiv` keeps the `Γ`-coordinate. -/
@[simp]
theorem prodActionMulEquiv_apply_left
    (x : (Γ ⋊[φ.comp (inl P E)] P) ⋊[φ.secondFactorAction] E) :
    (φ.prodActionMulEquiv x).left = x.left.left := by
  simp [prodActionMulEquiv]

/-- `MonoidHom.prodActionMulEquiv` pairs the `P`- and `E`-coordinates. -/
@[simp]
theorem prodActionMulEquiv_apply_right
    (x : (Γ ⋊[φ.comp (inl P E)] P) ⋊[φ.secondFactorAction] E) :
    (φ.prodActionMulEquiv x).right = (x.left.right, x.right) := by
  simp [prodActionMulEquiv]

/-- The inverse of `MonoidHom.prodActionMulEquiv` keeps the `Γ`-coordinate and the
`P`-component of the acting coordinate in its first factor. -/
@[simp]
theorem prodActionMulEquiv_symm_apply_left (x : Γ ⋊[φ] (P × E)) :
    (φ.prodActionMulEquiv.symm x).left = ⟨x.left, x.right.1⟩ := by
  ext <;> simp [prodActionMulEquiv]

/-- The inverse of `MonoidHom.prodActionMulEquiv` keeps the `E`-component of the acting
coordinate. -/
@[simp]
theorem prodActionMulEquiv_symm_apply_right (x : Γ ⋊[φ] (P × E)) :
    (φ.prodActionMulEquiv.symm x).right = x.right.2 := by
  simp [prodActionMulEquiv]

/-- `MonoidHom.prodActionMulEquiv` keeps the `Γ`- and `P`-coordinates of the first semidirect
product and inserts the identity as the `E`-coordinate. -/
@[simp]
theorem prodActionMulEquiv_inl (x : Γ ⋊[φ.comp (inl P E)] P) :
    φ.prodActionMulEquiv (SemidirectProduct.inl x) = ⟨x.left, (x.right, 1)⟩ := by
  ext <;> simp

/-- `MonoidHom.prodActionMulEquiv` sends the second acting factor `E` to its copy in `P × E`. -/
@[simp]
theorem prodActionMulEquiv_inr (e : E) :
    φ.prodActionMulEquiv (SemidirectProduct.inr e) = SemidirectProduct.inr (1, e) := by
  ext <;> simp

end ProductAction

/-- The second coordinate of a power is the power of the second coordinate. -/
@[simp]
theorem _root_.SemidirectProduct.pow_right {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    (x : N ⋊[φ] Q) (n : ℕ) : (x ^ n).right = x.right ^ n :=
  map_pow SemidirectProduct.rightHom x n

/-- The second coordinate of an integer power is the same power of the second coordinate. -/
@[simp]
theorem _root_.SemidirectProduct.zpow_right {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    (x : N ⋊[φ] Q) (n : ℤ) : (x ^ n).right = x.right ^ n :=
  map_zpow SemidirectProduct.rightHom x n

/-- For any `s : N ⋊[φ] Q` and `k : ℕ`, applying a homomorphism `ν : N →* A` into a commutative
monoid to `(s ^ k).left` gives the product of `ν ((φ s.right ^ i) s.left)` for `0 ≤ i < k`. -/
theorem map_left_pow {N Q A : Type*} [Group N] [Group Q] [CommMonoid A] {φ : Q →* MulAut N}
    (ν : N →* A) (s : N ⋊[φ] Q) (k : ℕ) :
    ν (s ^ k).left = ∏ i ∈ Finset.range k, ν ((φ s.right ^ i) s.left) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, SemidirectProduct.mul_left, map_mul, ih, Finset.prod_range_succ,
      SemidirectProduct.pow_right, map_pow]

end MonoidHom

namespace TauCeti

open SemidirectProduct

/-- The powers of `inl n * inr g` are given by the twisted norms of `n` under `φ g`:
`(inl n * inr g) ^ k = inl (n * φ g n * ⋯ * (φ g)^(k - 1) n) * inr (g ^ k)`. -/
theorem inl_mul_inr_pow {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} (n : N) (g : Q)
    (k : ℕ) :
    (inl n * inr g : N ⋊[φ] Q) ^ k = inl ((φ g).toMonoidHom.twistedNorm k n) * inr (g ^ k) := by
  rw [map_pow]
  exact MonoidHom.map_mul_pow_eq_map_twistedNorm_mul_pow (fun x ↦ by
    rw [inr_mul_inl, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]) n k

/-- Conjugating `inl a * inr g` by `inl x` twists `a` by `x`:
`inl x * (inl a * inr g) * (inl x)⁻¹ = inl (x * a * (φ g x)⁻¹) * inr g`. -/
theorem inl_mul_inl_mul_inr_mul_inv {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}
    (x a : N) (g : Q) :
    (inl x * (inl a * inr g) * (inl x)⁻¹ : N ⋊[φ] Q) = inl (x * a * (φ g x)⁻¹) * inr g := by
  ext <;> simp [mul_assoc]

/-- An element `g` over `q` whose component in `N` is `x * a * (φ q x)⁻¹` is the conjugate of
`inl a * inr q` by `inl x`. -/
theorem inl_mul_inl_mul_inr_mul_inv_eq_of_eq {N Q : Type*} [Group N] [Group Q]
    {φ : Q →* MulAut N} {x a : N} {q : Q} {g : N ⋊[φ] Q} (hg : g.right = q)
    (h : x * a * (φ q x)⁻¹ = g.left) : inl x * (inl a * inr q) * (inl x)⁻¹ = g := by
  rw [inl_mul_inl_mul_inr_mul_inv, h, ← hg, inl_left_mul_inr_right]

end TauCeti

namespace SemidirectProduct

/-- Conjugation by an element of `N` does not change the coordinate in `Q`. This is
`TauCeti.inl_mul_inl_mul_inr_mul_inv` in coordinates, for `MulAut.conj`. -/
theorem conj_inl_mk {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} (g n : N) (s : Q) :
    MulAut.conj (inl g) (⟨n, s⟩ : N ⋊[φ] Q) = ⟨g * n * φ s g⁻¹, s⟩ := by
  ext <;> simp

/-- Conjugation by an element of `N` does not change the coordinate in `Q`. -/
theorem conj_inl_right {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} (g : N)
    (y : N ⋊[φ] Q) : (MulAut.conj (inl g) y).right = y.right := by
  simp

/-- The coordinate in `N` of the conjugate of `y` by an element `g` of `N`. -/
theorem conj_inl_left {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} (g : N)
    (y : N ⋊[φ] Q) : (MulAut.conj (inl g) y).left = g * y.left * φ y.right g⁻¹ := by
  simp

/-- When the action is trivial, conjugation by an element of `N` conjugates the coordinate in
`N`. -/
theorem conj_inl_left_of_one {N Q : Type*} [Group N] [Group Q] (g : N)
    (y : N ⋊[(1 : Q →* MulAut N)] Q) :
    (MulAut.conj (inl g) y).left = g * y.left * g⁻¹ := by
  simp

/-- The first coordinate of `x ^ n` is the twisted norm `a * φ g a * ⋯ * (φ g)^(n - 1) a` for
`x = (a, g)`. -/
@[simp]
theorem pow_left {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} (x : N ⋊[φ] Q) (n : ℕ) :
    (x ^ n).left = (φ x.right).toMonoidHom.twistedNorm n x.left := by
  conv_lhs => rw [← inl_left_mul_inr_right x, TauCeti.inl_mul_inr_pow]
  simp [-map_pow]

/-- If the second coordinates of `x` and `y` satisfy `g * h = h ^ q * g`, then
`x * y = y ^ q * x` is equivalent to the equation of the first coordinates. For the tame relation
between a Frobenius lift and a generator of tame inertia, this is the equation that the values of a
crossed cocycle on these two elements satisfy. -/
theorem mul_eq_pow_mul_iff {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {x y : N ⋊[φ] Q}
    {q : ℕ} (h : x.right * y.right = y.right ^ q * x.right) :
    x * y = y ^ q * x ↔
      x.left * φ x.right y.left =
        (φ y.right).toMonoidHom.twistedNorm q y.left * φ (y.right ^ q) x.left := by
  rw [SemidirectProduct.ext_iff]
  simp only [mul_left, mul_right, pow_left, pow_right, h, and_true]

/-- A sum over a finite semidirect product `N ⋊[φ] Q` is the iterated sum over the acting factor
`Q` and, inside, over the normal factor `N`. -/
theorem sum_univ_eq_sum_sum {N Q M : Type*} [Group N] [Group Q] [Fintype N] [Fintype Q]
    [AddCommMonoid M] {φ : Q →* MulAut N} [Fintype (N ⋊[φ] Q)] (f : N ⋊[φ] Q → M) :
    ∑ x, f x = ∑ q, ∑ n, f ⟨n, q⟩ := by
  rw [← Fintype.sum_prod_type_right']
  exact Fintype.sum_equiv equivProd _ _ fun x ↦ by simp only [equivProd_apply]

/-- Splitting the normalized Hermitian pairing on a finite semidirect product `N ⋊[φ] Q` over the
cosets of `N` separates the identity coset from the non-identity cosets `σ ≠ 1`. -/
theorem card_mul_inv_card_mul_sum_star_mul {N Q K : Type*} [Group N] [Group Q] [Fintype N]
    [Fintype Q] [DecidableEq Q] [DivisionSemiring K] [Star K] {φ : Q →* MulAut N}
    [Fintype (N ⋊[φ] Q)] (hQ : (Fintype.card Q : K) ≠ 0) (Ψ Ψ' : N ⋊[φ] Q → K) :
    (Fintype.card Q : K) * ((Fintype.card (N ⋊[φ] Q) : K)⁻¹ * ∑ g, star (Ψ g) * Ψ' g) =
      (Fintype.card N : K)⁻¹ * ∑ a : N, star (Ψ (inl a)) * Ψ' (inl a) +
        ∑ σ ∈ Finset.univ.erase (1 : Q),
          (Fintype.card N : K)⁻¹ * ∑ a : N, star (Ψ (inl a * inr σ)) * Ψ' (inl a * inr σ) := by
  have hcard : (Fintype.card (N ⋊[φ] Q) : K) = (Fintype.card N : K) * (Fintype.card Q : K) := by
    simp [← Nat.card_eq_fintype_card, SemidirectProduct.card]
  have hsum : ∑ g : N ⋊[φ] Q, star (Ψ g) * Ψ' g =
      ∑ σ : Q, ∑ a : N, star (Ψ (inl a * inr σ)) * Ψ' (inl a * inr σ) := by
    simp only [sum_univ_eq_sum_sum, mk_eq_inl_mul_inr]
  rw [hcard, hsum, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_left₀ hQ, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Q))]
  simp

/-- The subgroup `{s : N ⋊[φ] Q | s.left ∈ T}` of a semidirect product, for a `φ`-stable
subgroup `T ≤ N`. -/
def leftSubgroup {N Q : Type*} [Group N] [Group Q] (φ : Q →* MulAut N) (T : Subgroup N)
    (hT : ∀ q : Q, ∀ x ∈ T, φ q x ∈ T) : Subgroup (N ⋊[φ] Q) where
  carrier := {s | s.left ∈ T}
  one_mem' := T.one_mem
  mul_mem' ha hb := T.mul_mem ha (hT _ _ hb)
  inv_mem' ha := hT _ _ (T.inv_mem ha)

/-- Membership in `SemidirectProduct.leftSubgroup`. -/
@[simp]
theorem mem_leftSubgroup {N Q : Type*} [Group N] [Group Q] (φ : Q →* MulAut N) (T : Subgroup N)
    (hT : ∀ q : Q, ∀ x ∈ T, φ q x ∈ T) (s : N ⋊[φ] Q) :
    s ∈ leftSubgroup φ T hT ↔ s.left ∈ T := Iff.rfl

/-- The subgroup `{s | s.left ∈ T}` meets the normal factor in `T`. -/
@[simp]
theorem comap_inl_leftSubgroup {N Q : Type*} [Group N] [Group Q] (φ : Q →* MulAut N)
    (T : Subgroup N) (hT : ∀ q : Q, ∀ x ∈ T, φ q x ∈ T) :
    (leftSubgroup φ T hT).comap inl = T := by
  ext
  simp

/-- The subgroup `{s | s.left ∈ T}` surjects onto the acting group. -/
@[simp]
theorem map_rightHom_leftSubgroup {N Q : Type*} [Group N] [Group Q] (φ : Q →* MulAut N)
    (T : Subgroup N) (hT : ∀ q : Q, ∀ x ∈ T, φ q x ∈ T) :
    (leftSubgroup φ T hT).map rightHom = ⊤ :=
  eq_top_iff.mpr fun q _ ↦ ⟨inr q, by simp, by simp⟩

/-- The subgroup `{s | s.left ∈ T}` is generated by `T` and the acting group. -/
theorem leftSubgroup_eq_sup {N Q : Type*} [Group N] [Group Q] (φ : Q →* MulAut N)
    (T : Subgroup N) (hT : ∀ q : Q, ∀ x ∈ T, φ q x ∈ T) :
    leftSubgroup φ T hT = T.map inl ⊔ (inr : Q →* N ⋊[φ] Q).range := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le ?_ ?_)
  · rw [← inl_left_mul_inr_right x]
    exact Subgroup.mul_mem_sup (Subgroup.mem_map_of_mem _ ((mem_leftSubgroup ..).mp hx)) ⟨_, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    simpa using hg
  · rintro _ ⟨q, rfl⟩
    simp [one_mem]

/-- The subgroup generated by a subgroup `T` of the normal factor and the acting group meets the
normal factor in `T` exactly when `T` is stable under the action. -/
theorem comap_inl_map_inl_sup_range_inr_eq_iff {N Q : Type*} [Group N] [Group Q]
    (φ : Q →* MulAut N) (T : Subgroup N) :
    (T.map inl ⊔ (inr : Q →* N ⋊[φ] Q).range).comap inl = T ↔ ∀ q, ∀ x ∈ T, φ q x ∈ T := by
  refine ⟨fun h q x hx ↦ ?_, fun hT ↦ ?_⟩
  · rw [← h, Subgroup.mem_comap, inl_aut]
    exact mul_mem (mul_mem (Subgroup.mem_sup_right ⟨q, rfl⟩)
      (Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ hx))) (Subgroup.mem_sup_right ⟨q⁻¹, rfl⟩)
  · rw [← leftSubgroup_eq_sup φ T hT, comap_inl_leftSubgroup]

section FullSubgroup

variable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {P : Subgroup (N ⋊[φ] Q)}

open scoped Pointwise in
/-- The intersection of a conjugate of a subgroup `P` of `N ⋊ Q` with the normal factor: conjugating
`P` by `x` applies the action of `x.right` and then conjugation by `x.left` to `P ∩ N`. -/
theorem comap_inl_conj_smul (x : N ⋊[φ] Q) (P : Subgroup (N ⋊[φ] Q)) :
    (MulAut.conj x • P).comap inl = MulAut.conj x.left • φ x.right • P.comap inl := by
  -- The inclusion of `N` intertwines the action of `x` on `N` with conjugation by `x`.
  have h (n : N) : (MulAut.conj x)⁻¹ • (inl n : N ⋊[φ] Q) =
      inl ((MulAut.conj x.left * φ x.right)⁻¹ • n) := by
    rw [inv_smul_eq_iff, MulAut.smul_def, MulAut.conj_apply, mul_inl_mul_inv]
    simp [mul_assoc]
  ext n
  simp [← mul_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, h, -mul_inv_rev]

open scoped Pointwise in
/-- Conjugation by an element of the normal factor commutes with intersecting a subgroup with the
normal factor. -/
@[simp]
theorem comap_inl_conj_inl_smul (g : N) (P : Subgroup (N ⋊[φ] Q)) :
    (MulAut.conj (inl g : N ⋊[φ] Q) • P).comap inl = MulAut.conj g • P.comap inl := by
  rw [comap_inl_conj_smul, left_inl, right_inl, map_one, one_smul]

open scoped Pointwise in
/-- Conjugation by an element of the normal factor does not change the image of a subgroup in the
acting group. -/
theorem map_rightHom_conj_inl_smul (g : N) (P : Subgroup (N ⋊[φ] Q)) :
    (MulAut.conj (inl g : N ⋊[φ] Q) • P).map rightHom = P.map rightHom := by
  have h := P.map_map_conj rightHom (inl g : N ⋊[φ] Q)
  simp only [MulEquiv.toMonoidHom_eq_coe, TauCeti.map_conj_eq_conj_smul] at h
  rw [h, rightHom_inl, map_one, one_smul]

/-- A subgroup of a semidirect product normalizes its intersection with the normal factor. -/
theorem le_normalizer_map_inl_comap_inl (P : Subgroup (N ⋊[φ] Q)) :
    P ≤ Subgroup.normalizer (((P.comap inl).map inl : Subgroup (N ⋊[φ] Q)) : Set (N ⋊[φ] Q)) := by
  rw [Subgroup.map_comap_eq, range_inl_eq_ker_rightHom, inf_comm]
  exact (le_inf Subgroup.le_normalizer Subgroup.le_normalizer_of_normal).trans
    Subgroup.inf_normalizer_le_normalizer_inf

/-- If a subgroup `P` of `N ⋊[φ] Q` surjects onto `Q`, then `N ⋊[φ] Q = N P`: every element is the
product of an element of `N` and an element of `P`. -/
theorem exists_inl_mul_eq_of_map_rightHom_eq_top (hP : P.map rightHom = ⊤) (x : N ⋊[φ] Q) :
    ∃ g : N, ∃ p ∈ P, inl g * p = x := by
  obtain ⟨p, hp, hpx⟩ : x.right ∈ P.map (rightHom : N ⋊[φ] Q →* Q) := hP ▸ Subgroup.mem_top _
  refine ⟨(x * p⁻¹).left, p, hp, ?_⟩
  rw [inl_left_of_right_eq_one (by simpa [mul_inv_eq_one] using hpx.symm), inv_mul_cancel_right]

/-- Let a subgroup `P` of `N ⋊[φ] Q` surject onto `Q`. If `P ∩ N` is its own normalizer in `N`, then
`P` is the normalizer of `P ∩ N` in `N ⋊[φ] Q`. -/
theorem normalizer_map_inl_comap_inl_eq_self (hP : P.map rightHom = ⊤)
    (h : Subgroup.normalizer (P.comap (inl : N →* N ⋊[φ] Q) : Set N) = P.comap inl) :
    Subgroup.normalizer (((P.comap inl).map inl : Subgroup (N ⋊[φ] Q)) : Set (N ⋊[φ] Q)) = P := by
  have hle := le_normalizer_map_inl_comap_inl P
  refine le_antisymm (fun x hx ↦ ?_) hle
  -- Modulo `P`, an element of the normalizer lies in `N`, where it normalizes `P ∩ N`.
  obtain ⟨g, p, hp, rfl⟩ := exists_inl_mul_eq_of_map_rightHom_eq_top hP x
  refine mul_mem (Subgroup.mem_comap.mp ?_) hp
  rw [← h, ← Subgroup.comap_map_eq_self_of_injective (inl_injective (φ := φ)) (P.comap inl),
    ← Subgroup.comap_normalizer_eq_of_le_range (Subgroup.map_le_range _ _), Subgroup.mem_comap]
  exact (mul_mem_cancel_right (hle hp)).mp hx

/-- Let a subgroup `P` of `N ⋊[φ] Q` surject onto `Q`. If the normal coordinates of the elements of
`P` lie in `P`, then `P` consists of all elements whose normal coordinate lies in `P`. -/
theorem mem_iff_left_mem_comap_inl (hP : P.map rightHom = ⊤)
    (h : ∀ x ∈ P, x.left ∈ P.comap inl) (x : N ⋊[φ] Q) : x ∈ P ↔ x.left ∈ P.comap inl := by
  obtain ⟨g, p, hp, rfl⟩ := exists_inl_mul_eq_of_map_rightHom_eq_top hP x
  rw [mul_mem_cancel_right hp, mul_left, left_inl, right_inl, map_one, MulAut.one_apply,
    mul_mem_cancel_right (h p hp), Subgroup.mem_comap]

end FullSubgroup

/-- The range of an equivariant homomorphism `f : N' →* N` is closed under the action `φ`. -/
theorem _root_.MonoidHom.apply_mem_range_of_equivariant {N N' Q : Type*} [Group N] [Group N']
    [Group Q] (f : N' →* N) {φ : Q →* MulAut N} {φ' : Q →* MulAut N'}
    (hact : ∀ (q : Q) (x : N'), f (φ' q x) = φ q (f x)) (q : Q) (x : N) (hx : x ∈ f.range) :
    φ q x ∈ f.range := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨φ' q y, hact q y⟩

/-- Transporting `leftSubgroup φ f.range (f.apply_mem_range_of_equivariant hact)` along an injective
equivariant homomorphism `f : N' →* N` yields an isomorphism with `N' ⋊[φ'] Q`. -/
noncomputable def leftSubgroupEquiv {N N' Q : Type*} [Group N] [Group N'] [Group Q]
    {φ : Q →* MulAut N} {φ' : Q →* MulAut N'} (f : N' →* N) (hf : Function.Injective f)
    (hact : ∀ (q : Q) (x : N'), f (φ' q x) = φ q (f x)) :
    leftSubgroup φ f.range (f.apply_mem_range_of_equivariant hact) ≃* N' ⋊[φ'] Q :=
  let m : N' ⋊[φ'] Q →* N ⋊[φ] Q :=
    SemidirectProduct.map f (MonoidHom.id Q) (fun q ↦ MonoidHom.ext (hact q))
  have hm : Function.Injective m := map_injective _ hf Function.injective_id
  have hrange : m.range = leftSubgroup φ f.range (f.apply_mem_range_of_equivariant hact) := by
    ext s
    rw [mem_range_map_iff, mem_leftSubgroup]
    simp
  ((MonoidHom.ofInjective hm).trans (MulEquiv.subgroupCongr hrange)).symm

/-- Evaluation of `(leftSubgroupEquiv f hf hact).symm`. -/
@[simp]
theorem leftSubgroupEquiv_symm_apply_val {N N' Q : Type*} [Group N] [Group N'] [Group Q]
    {φ : Q →* MulAut N} {φ' : Q →* MulAut N'} (f : N' →* N) (hf : Function.Injective f)
    (hact : ∀ (q : Q) (x : N'), f (φ' q x) = φ q (f x)) (p : N' ⋊[φ'] Q) :
    ((leftSubgroupEquiv f hf hact).symm p : N ⋊[φ] Q) = ⟨f p.left, p.right⟩ := by
  rw [leftSubgroupEquiv, MulEquiv.symm_symm, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]
  refine (MonoidHom.ofInjective_apply (hf := _) (x := p)).trans ?_
  exact SemidirectProduct.ext (by simp) (by simp)

/-- The left coordinate of `leftSubgroupEquiv`. -/
@[simp]
theorem leftSubgroupEquiv_apply_left {N N' Q : Type*} [Group N] [Group N'] [Group Q]
    {φ : Q →* MulAut N} {φ' : Q →* MulAut N'} (f : N' →* N) (hf : Function.Injective f)
    (hact : ∀ (q : Q) (x : N'), f (φ' q x) = φ q (f x))
    (s : leftSubgroup φ f.range (f.apply_mem_range_of_equivariant hact)) :
    f (leftSubgroupEquiv f hf hact s).left = s.val.left := by
  have h := congrArg (fun t : leftSubgroup φ f.range (f.apply_mem_range_of_equivariant hact) ↦
    t.val.left) ((leftSubgroupEquiv f hf hact).symm_apply_apply s)
  rw [leftSubgroupEquiv_symm_apply_val] at h
  exact h

/-- The right coordinate of `leftSubgroupEquiv`. -/
@[simp]
theorem leftSubgroupEquiv_apply_right {N N' Q : Type*} [Group N] [Group N'] [Group Q]
    {φ : Q →* MulAut N} {φ' : Q →* MulAut N'} (f : N' →* N) (hf : Function.Injective f)
    (hact : ∀ (q : Q) (x : N'), f (φ' q x) = φ q (f x))
    (s : leftSubgroup φ f.range (f.apply_mem_range_of_equivariant hact)) :
    (leftSubgroupEquiv f hf hact s).right = s.val.right := by
  have h := congrArg (fun t : leftSubgroup φ f.range (f.apply_mem_range_of_equivariant hact) ↦
    t.val.right) ((leftSubgroupEquiv f hf hact).symm_apply_apply s)
  rw [leftSubgroupEquiv_symm_apply_val] at h
  exact h

/-- Evaluation of `leftSubgroupEquiv` on an element of the form `inl (f x)`. -/
@[simp]
theorem leftSubgroupEquiv_apply_inl {N N' Q : Type*} [Group N] [Group N'] [Group Q]
    {φ : Q →* MulAut N} {φ' : Q →* MulAut N'} (f : N' →* N) (hf : Function.Injective f)
    (hact : ∀ (q : Q) (x : N'), f (φ' q x) = φ q (f x)) (x : N')
    (hx : inl (f x) ∈ leftSubgroup φ f.range (f.apply_mem_range_of_equivariant hact)) :
    leftSubgroupEquiv f hf hact ⟨inl (f x), hx⟩ = inl x :=
  SemidirectProduct.ext (hf (by simp)) (by simp)

end SemidirectProduct
