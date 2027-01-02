/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.ZMod.Basic
import TauCeti.Data.Finsupp.Interval
import TauCeti.Data.ZMod.FinEquiv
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
chooses lifts whose powers have the prescribed cyclic coordinates. In a commutative group,
products of these powers with exponents below the cyclic orders enumerate the quotient
(`MulEquiv.bijective_quotient_mk_prod_bounded_pow`).

Applied to the quotient by a subgroup `H` of finite index of a commutative group `A`, and with the
trivial generators dropped, it gives elements `a i` of `A` and integers `n i ≥ 2` with
`∏ n i = [A : H]` and `a i ^ n i ∈ H`, such that a homomorphism trivial on `H` and at the `a i` is
trivial (`CommGroup.exists_generators_quotient`).

A basis of a finite quotient `G ⧸ H` of a commutative group `G` lifts to elements of `G` that
generate `G` together with `H`, and whose products of powers lie in `H` only when each exponent is
a multiple of the order of the corresponding basis element
(`Subgroup.exists_lifts_basis_quotient`). This presents `G` by `H` and finitely many generators.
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

/-- In a commutative group quotient decomposed into cyclic factors, products of powers of the
lifted coordinate generators with exponents below the cyclic orders enumerate the quotient
exactly once. -/
theorem MulEquiv.bijective_quotient_mk_prod_bounded_pow {G ι : Type*} [CommGroup G] [Fintype ι]
    [DecidableEq ι] {H : Subgroup G} {n : ι → ℕ} [∀ i, NeZero (n i)]
    (e : G ⧸ H ≃* ((i : ι) → Multiplicative (ZMod (n i)))) {t : ι → G}
    (ht : ∀ (i : ι) (k : ℕ), e (QuotientGroup.mk (t i ^ k)) =
      Pi.mulSingle i (Multiplicative.ofAdd (k : ZMod (n i)))) :
    Function.Bijective fun a : {a : ι →₀ ℕ // ∀ i, a i < n i} ↦
      (QuotientGroup.mk (∏ i, t i ^ a.val i) : G ⧸ H) := by
  let aEquiv := (Finsupp.boundedEquivPiFin n).trans
    (Equiv.piCongrRight fun i ↦ (ZMod.finEquiv (n i)).toEquiv.trans Multiplicative.ofAdd)
  have heq : e ∘ (fun a : {a : ι →₀ ℕ // ∀ i, a i < n i} ↦
      QuotientGroup.mk (∏ i, t i ^ a.val i)) = aEquiv := by
    funext a i
    simp only [Function.comp_apply, QuotientGroup.mk_prod, map_prod, ht, Finset.univ_prod_mulSingle,
      aEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
      Finsupp.boundedEquivPiFin_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      ZMod.finEquiv_apply]
  exact (e.bijective.of_comp_iff' _).mp (heq ▸ aEquiv.bijective)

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

namespace Subgroup

/-- **A basis of a finite quotient `G ⧸ H` of a commutative group lifts to `G`**: there are
elements `b i` of `G` that generate `G` together with `H`, with `b i ^ n i ∈ H`, such that a
product of powers of the `b i` lies in `H` only if the `i`-th exponent is a multiple of `n i`, for
all `i`. -/
theorem exists_lifts_basis_quotient {G : Type*} [CommGroup G] (H : Subgroup G) [Finite (G ⧸ H)] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (b : ι → G), (∀ i, b i ^ n i ∈ H) ∧
      (∀ g : G, ∃ (x : H) (k : ι → ℤ), x * ∏ i, b i ^ k i = g) ∧
      ∀ k : ι → ℤ, ∏ i, b i ^ k i ∈ H → ∀ i, (n i : ℤ) ∣ k i := by
  classical
  obtain ⟨ι, _, n, -, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (G ⧸ H)
  choose b hb using fun i ↦
    QuotientGroup.mk_surjective (e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1)))
  -- The `i`-th coordinate of the class of a product of powers of the `b i` is the `i`-th exponent.
  have he (k : ι → ℤ) (i : ι) : e (QuotientGroup.mk (∏ i, b i ^ k i)) i =
      .ofAdd (k i : ZMod (n i)) := by
    simp_rw [QuotientGroup.mk_prod, map_prod, QuotientGroup.mk_zpow, map_zpow, hb,
      e.apply_symm_apply, ← Pi.mulSingle_zpow, Finset.univ_prod_mulSingle, ← ofAdd_zsmul, zsmul_one]
  refine ⟨ι, inferInstance, n, b, fun i ↦ ?_, fun g ↦ ?_, fun k hk i ↦ ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hb, ← map_pow, ← Pi.mulSingle_pow,
      ← ofAdd_nsmul]
    simp
  · choose k hk using fun i ↦ ZMod.intCast_surjective (e (QuotientGroup.mk g) i).toAdd
    have hg : (QuotientGroup.mk (∏ i, b i ^ k i) : G ⧸ H) = QuotientGroup.mk g :=
      e.injective <| funext fun i ↦ by rw [he, hk, ofAdd_toAdd]
    exact ⟨⟨_, QuotientGroup.eq.mp hg⟩, k, inv_mul_cancel_comm _ _⟩
  · have := he k i
    rw [(QuotientGroup.eq_one_iff _).mpr hk, map_one, Pi.one_apply, eq_comm, ofAdd_eq_one] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this

end Subgroup
