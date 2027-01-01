/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.ZMod.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# A basis of a finite abelian group

By the structure theorem a finite abelian group is a product of cyclic groups. Read through the
generators of the factors, this says that a finite abelian group `G` has a finite family of
elements `σ i` that generates it and whose orders multiply to `|G|`
(`CommGroup.exists_closure_range_eq_top_and_prod_orderOf_eq_card`). The product formula is what
distinguishes such a basis from an arbitrary finite generating family, whose orders multiply to a
multiple of `|G|`; it is the input to determinant arguments over the group ring of `G`, where the
order of each basis element appears as a diagonal entry.

For a specified product decomposition of a group quotient, `MulEquiv.exists_generator_lifts`
chooses lifts whose powers have the prescribed cyclic coordinates.

Applied to the quotient by a subgroup `H` of finite index of a commutative group `A`, and with the
trivial generators dropped, it gives elements `a i` of `A` and integers `n i ≥ 2` with
`∏ n i = [A : H]` and `a i ^ n i ∈ H`, such that a homomorphism trivial on `H` and at the `a i` is
trivial (`CommGroup.exists_generators_quotient`).
-/

public section

/-- Given a product decomposition of a group quotient into cyclic groups, the coordinate
generators lift to elements whose powers represent the corresponding cyclic coordinates.
The `n i`-th power of each lift belongs to the subgroup. -/
theorem MulEquiv.exists_generator_lifts {G ι : Type*} [Group G] {H : Subgroup G} [H.Normal]
    [DecidableEq ι] {n : ι → ℕ} (e : G ⧸ H ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :
    ∃ t : ι → G,
      (∀ (i : ι) (k : ℕ), e (QuotientGroup.mk (t i ^ k)) =
        Pi.mulSingle i (Multiplicative.ofAdd (k : ZMod (n i)))) ∧
      ∀ i, t i ^ n i ∈ H := by
  have hg : Function.Surjective (fun t : G ↦ e (QuotientGroup.mk t)) :=
    e.surjective.comp QuotientGroup.mk_surjective
  choose t ht using fun i ↦ hg (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
  dsimp only at ht
  have htp (i : ι) (k : ℕ) :
      e (QuotientGroup.mk (t i ^ k)) = Pi.mulSingle i (Multiplicative.ofAdd (k : ZMod (n i))) := by
    rw [QuotientGroup.mk_pow, map_pow, ht, ← Pi.mulSingle_pow, Multiplicative.ofAdd_natCast]
  refine ⟨t, htp, fun i ↦ (QuotientGroup.eq_one_iff _).mp (e.map_eq_one_iff.mp ?_)⟩
  simpa [ZMod.natCast_self] using htp i (n i)

namespace CommGroup

/-- **A finite abelian group has a basis**: a finite generating family whose orders multiply to
the order of the group. -/
theorem exists_closure_range_eq_top_and_prod_orderOf_eq_card (G : Type*) [CommGroup G]
    [Finite G] : ∃ (ι : Type) (_ : Fintype ι) (σ : ι → G),
      Subgroup.closure (Set.range σ) = ⊤ ∧ ∏ i, orderOf (σ i) = Nat.card G := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := equiv_prod_multiplicative_zmod_of_finite G
  have : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn i; omega⟩
  let σ : ι → G := fun i ↦ e.symm (Pi.mulSingle i (.ofAdd 1))
  have hσ (i : ι) : orderOf (σ i) = n i := by
    simp [σ, orderOf_piMulSingle, ZMod.addOrderOf_one]
  refine ⟨ι, inferInstance, σ, eq_top_iff.2 fun x _ ↦ ?_, ?_⟩
  · -- Every element is a product of powers of the generators of the cyclic factors.
    rw [← e.symm_apply_apply x, ← Finset.univ_prod_mulSingle (e x), map_prod]
    refine Subgroup.prod_mem _ fun i _ ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k : ℕ, .ofAdd 1 ^ k = e x i := ⟨(e x i).toAdd.val, by simp [← ofAdd_nsmul]⟩
    rw [← hk, Pi.mulSingle_pow, map_pow]
    exact pow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _
  · simp [hσ, Nat.card_congr e.toEquiv]

/-- **Generators of a finite quotient of a commutative group.** For a subgroup `H` of finite index
of a commutative group `A`, there are `a_i ∈ A` and `n_i ≥ 2` with `∏ n_i = [A : H]` such that
`a_i ^ n_i ∈ H` and every homomorphism trivial on `H` and at the `a_i` is trivial: the `a_i` lift
the nontrivial members of a basis of `A ⧸ H`
(`CommGroup.exists_closure_range_eq_top_and_prod_orderOf_eq_card`), and `n_i` are their orders. -/
theorem exists_generators_quotient {A : Type*} [CommGroup A] (H : Subgroup A) [H.FiniteIndex] :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (n : ι → ℕ), (∀ i, 2 ≤ n i) ∧
      ∏ i, n i = H.index ∧ (∀ i, a i ^ n i ∈ H) ∧
      ∀ {G : Type*} [CommMonoid G] (θ : A →* G), H ≤ θ.ker → (∀ i, θ (a i) = 1) → θ = 1 := by
  classical
  have : Finite (A ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨ι, _, σ, hσ, hcard⟩ := exists_closure_range_eq_top_and_prod_orderOf_eq_card (A ⧸ H)
  choose a ha using fun i : {i // σ i ≠ 1} ↦ QuotientGroup.mk_surjective (σ i)
  refine ⟨{i // σ i ≠ 1}, inferInstance, a, fun i ↦ orderOf (σ i), fun i ↦ ?_, ?_, fun i ↦ ?_,
    fun {G} _ θ hθH h1 ↦ ?_⟩
  · dsimp only
    have := orderOf_pos (σ i)
    have : orderOf (σ i) ≠ 1 := fun h ↦ i.property (orderOf_eq_one_iff.mp h)
    omega
  · -- the trivial generators have order `1`
    rw [Subgroup.index, ← hcard, ← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ σ i ≠ 1)]
    refine (mul_one _).symm.trans (congrArg _ (Finset.prod_eq_one fun i _ ↦ ?_).symm)
    exact orderOf_eq_one_iff.mpr (not_not.mp i.property)
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ha, pow_orderOf_eq_one]
  -- `θ` factors through `A ⧸ H`, where it is trivial on a generating family
  have hθ' : QuotientGroup.lift H θ hθH = 1 := by
    refine MonoidHom.eq_of_eqOn_dense hσ ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : σ i = 1
    · rw [hi, map_one, map_one]
    · rw [← ha ⟨i, hi⟩, QuotientGroup.lift_mk, h1, _root_.one_apply]
  ext b
  rw [← QuotientGroup.lift_mk (N := H) hθH b, hθ', _root_.one_apply, _root_.one_apply]

end CommGroup
