/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.Algebra.Module.Lattice.LengthIndex

/-!
# Recovering relative elementary divisors from the two lattice quotients

For full lattices `L` and `M` over a discrete valuation ring, the cyclic summands of
`L / (L ∩ M)` record the positive elementary divisors of the pair. Swapping the
lattices recovers the negatives. Both quotients are needed when neither lattice
contains the other.
-/

public section

open Module IsLocalRing TauCeti.IsDiscreteValuationRing

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} {ι : Type*}

private theorem mem_pow_iff {t : R} (ht : Irreducible t) (a : ℤ) (x : R) :
    x ∈ maximalIdeal R ^ a.toNat ↔
      (algebraMap R K t ^ a)⁻¹ * algebraMap R K x ∈ Set.range (algebraMap R K) := by
  have ht₀ := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht.ne_zero
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  rcases le_total 0 a with ha | ha
  · lift a to ℕ using ha
    simp only [Int.toNat_natCast, zpow_natCast, Set.mem_range]
    apply exists_congr
    intro y
    rw [← (IsFractionRing.injective R K).eq_iff, map_mul, map_pow]
    field_simp
    grind
  · rw [Int.toNat_eq_zero.mpr ha, pow_zero]
    refine iff_of_true (one_dvd _) ⟨t ^ (-a).toNat * x, ?_⟩
    rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr ha), zpow_neg]

private theorem mem_iff_repr_mem_pow [L.IsFullLattice K] {t : R} (ht : Irreducible t)
    (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V)) (x : L) :
    (x : V) ∈ M ↔ ∀ i, b.repr x i ∈ maximalIdeal R ^ (a i).toNat := by
  have ht₀ := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht.ne_zero
  let B := (b.extendOfIsFullLattice K).unitsSMul fun i ↦ Units.mk0 _ ht₀ ^ a i
  have hb : span R (Set.range B) = M := by
    have hr : Set.range B = Set.range (M.subtype ∘ c) :=
      congrArg Set.range <| funext fun i ↦ by
        simp [B, Basis.unitsSMul_apply, Units.smul_def, h]
    rw [hr, Set.range_comp, ← map_span, c.span_eq, map_top, range_subtype]
  rw [← hb, Basis.mem_span_iff_repr_mem]
  apply forall_congr'
  intro i
  rw [mem_pow_iff (K := K) ht]
  simp [B, Basis.repr_unitsSMul, Units.smul_def]

section Adapted

variable [L.IsFullLattice K] [Finite ι] {t : R} (ht : Irreducible t)
    (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V))

private noncomputable def residueCoordinates :
    L →ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ (a i).toNat :=
  LinearMap.pi fun i ↦ (maximalIdeal R ^ (a i).toNat).mkQ.comp (b.coord i)

include ht h in
omit [Finite ι] in
private theorem ker_residueCoordinates :
    LinearMap.ker (residueCoordinates b a) = M.comap L.subtype := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap, subtype_apply,
    mem_iff_repr_mem_pow ht b c a h]
  simp [funext_iff, residueCoordinates, Ideal.Quotient.eq_zero_iff_mem]

private theorem surjective_residueCoordinates :
    Function.Surjective (residueCoordinates b a) := by
  intro y
  choose x hx using fun i ↦ (maximalIdeal R ^ (a i).toNat).mkQ_surjective (y i)
  refine ⟨b.equivFun.symm x, ?_⟩
  funext i
  change (maximalIdeal R ^ (a i).toNat).mkQ (b.equivFun (b.equivFun.symm x) i) = _
  rw [LinearEquiv.apply_symm_apply, hx]

/-- In adapted bases for two lattices, the quotient of the first by the intersection
is the product of the cyclic modules with the positive parts of the signed exponents.
A nonpositive exponent gives a zero module. -/
noncomputable def latticeQuotientEquiv (ht' : Irreducible t)
    (h' : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V)) :
    (L ⧸ M.comap L.subtype) ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ (a i).toNat :=
  (quotEquivOfEq _ _ (ker_residueCoordinates ht' b c a h').symm).trans
    ((residueCoordinates b a).quotKerEquivOfSurjective (surjective_residueCoordinates b a))

@[simp]
theorem latticeQuotientEquiv_mk (x : L) (i : ι) :
    latticeQuotientEquiv b c a ht h (Submodule.Quotient.mk x) i =
      Ideal.Quotient.mk _ (b.repr x i) := by
  rw [latticeQuotientEquiv, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end Adapted

variable (K) (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K]

/-- Passing to the quotient of the first lattice by the intersection discards
exactly the nonpositive elementary divisors. -/
theorem elementaryDivisors_latticeQuotient :
    elementaryDivisors R (L ⧸ M.comap L.subtype) =
      ((L.latticeElementaryDivisors K M).map Int.toNat).filter (0 < ·) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, -, he, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  rw [elementaryDivisors_eq_of_linearEquiv (latticeQuotientEquiv b c a ht h),
    he, Multiset.map_map]
  rfl

/-- The length of the quotient by the intersection is the sum of the positive
parts of the signed exponents, counted with multiplicity. -/
theorem length_latticeQuotient :
    Module.length R (L ⧸ M.comap L.subtype) =
      ((L.latticeElementaryDivisors K M).map Int.toNat).sum := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, -, he, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  rw [(latticeQuotientEquiv b c a ht h).length_eq, length_pi_quotient_pow_maximalIdeal, he,
    Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

private theorem sum_parts (s : Multiset ℤ) :
    ((s.map Int.toNat).sum : ℤ) - ((s.map Neg.neg).map Int.toNat).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
    rw [← ih, add_sub_add_comm, show (a.toNat : ℤ) - (-a).toNat = a by omega]

/-- The relative length index equals the sum of the signed elementary divisors. -/
theorem lengthIndex_eq_sum_latticeElementaryDivisors :
    L.lengthIndex M = (L.latticeElementaryDivisors K M).sum := by
  rw [lengthIndex_def, length_latticeQuotient K L M, length_latticeQuotient K M L,
    latticeElementaryDivisors_swap (K := K) L M, ENat.toNat_natCast, ENat.toNat_natCast, sum_parts]

private theorem split_sign (s : Multiset ℤ) :
    s = (((s.map Int.toNat).filter (0 < ·)).map Nat.cast) +
      ((((s.map Neg.neg).map Int.toNat).filter (0 < ·)).map fun n : ℕ ↦ -(n : ℤ)) +
      Multiset.replicate (s.count 0) 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases lt_trichotomy a 0 with ha | ha | ha
    · simpa [ha, ha.ne.symm, ha.le] using ih
    · subst a
      simpa using ih
    · simpa [ha, ha.ne, ha.le] using ih

/-- Recover all signed elementary divisors from the two finite-length quotients.
The common rank determines how many zero exponents must be added. -/
theorem latticeElementaryDivisors_eq_of_quotients :
    let p := elementaryDivisors R (L ⧸ M.comap L.subtype)
    let q := elementaryDivisors R (M ⧸ L.comap M.subtype)
    L.latticeElementaryDivisors K M =
      p.map Nat.cast + q.map (fun n : ℕ ↦ -(n : ℤ)) +
        Multiset.replicate (finrank K V - p.card - q.card) 0 := by
  intro p q
  have he : L.latticeElementaryDivisors K M =
      p.map Nat.cast + q.map (fun n : ℕ ↦ -(n : ℤ)) +
        Multiset.replicate ((L.latticeElementaryDivisors K M).count 0) 0 := by
    unfold p q
    rw [elementaryDivisors_latticeQuotient K L M, elementaryDivisors_latticeQuotient K M L,
      latticeElementaryDivisors_swap (K := K) L M]
    exact split_sign _
  have hc := congrArg Multiset.card he
  rw [card_latticeElementaryDivisors, Multiset.card_add, Multiset.card_add,
    Multiset.card_map, Multiset.card_map, Multiset.card_replicate] at hc
  rwa [show finrank K V - p.card - q.card = (L.latticeElementaryDivisors K M).count 0 by omega]

private theorem elementaryDivisors_residuePower {W : Type*} [AddCommGroup W] [Module R W]
    {n : ℕ} (f : W ≃ₗ[R] (Fin n → R ⧸ maximalIdeal R)) :
    elementaryDivisors R W = Multiset.replicate n 1 := by
  let g : W ≃ₗ[R] (∀ _ : Fin n, R ⧸ maximalIdeal R ^ (1 : ℕ)) :=
    f.trans (LinearEquiv.piCongrRight fun _ ↦
      quotEquivOfEq _ _ (congrArg (fun I : Ideal R ↦ (I : Submodule R R)) (pow_one _).symm))
  rw [elementaryDivisors_eq_of_linearEquiv (e := fun _ ↦ 1) g]
  simp [Multiset.mem_replicate]

/-- If the two quotients are residue vector spaces of dimensions `p` and `q`,
the pair has `p` simple zeros, `q` simple poles and all other exponents zero. -/
theorem latticeElementaryDivisors_eq_of_residueQuotients {p q : ℕ}
    (f : (L ⧸ M.comap L.subtype) ≃ₗ[R] (Fin p → R ⧸ maximalIdeal R))
    (g : (M ⧸ L.comap M.subtype) ≃ₗ[R] (Fin q → R ⧸ maximalIdeal R)) :
    L.latticeElementaryDivisors K M =
      Multiset.replicate p 1 + Multiset.replicate q (-1) +
        Multiset.replicate (finrank K V - p - q) 0 := by
  simpa only [elementaryDivisors_residuePower f, elementaryDivisors_residuePower g,
    Multiset.map_replicate, Multiset.card_replicate, Nat.cast_one] using
    latticeElementaryDivisors_eq_of_quotients K L M

end Submodule
