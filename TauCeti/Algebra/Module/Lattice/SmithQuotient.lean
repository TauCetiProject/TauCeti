/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Algebra.Order.Group.Multiset

/-!
# Recovering relative elementary divisors from the two lattice quotients

For full lattices `L` and `M` over a discrete valuation ring, the cyclic summands of
`L / (L ∩ M)` record the positive elementary divisors of the pair. Swapping the
lattices recovers the negatives. Both quotients are needed when neither lattice
contains the other.
-/

public section

open Module IsLocalRing TauCeti.IsDiscreteValuationRing

namespace Module.Basis

open Submodule

variable {R : Type*} [CommRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} {ι : Type*}

variable {t : R} (ht : t ≠ 0)
    (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V))

include ht h in
/-- For bases related by signed powers of a nonzero scalar `t`, the intersection in the
first module is spanned by its basis vectors `b i` scaled by `t ^ (a i).toNat`, the powers of
`t` given by the positive parts of the exponents. -/
private theorem comap_subtype_eq_span_pow_toNat_smul_aux :
    M.comap L.subtype = span R (Set.range fun i ↦ t ^ (a i).toNat • b i) := by
  classical
  have ht₀ := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht
  have hi : LinearIndependent K (fun i ↦ (b i : V)) :=
    (LinearIndependent.iff_fractionRing R K).mp
      (b.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective))
  ext x
  rw [mem_comap, subtype_apply, b.mem_span_range_smul_iff]
  have hπ : algebraMap R K t = (↑(Units.mk0 _ ht₀) : K) := rfl
  simp_rw [← Algebra.inv_zpow_mul_algebraMap_mem_range_iff (IsFractionRing.injective R K) hπ,
    Units.val_mk0, RingHom.mem_range]
  have hx (s : Finset ι) (hs : (b.repr x).support ⊆ s) :
      ∑ i ∈ s, algebraMap R K (b.repr x i) • (b i : V) = (x : V) := by
    have eq := b.linearCombination_repr x
    rw [Finsupp.linearCombination_apply_of_mem_supported R (l := b.repr x) (s := s) hs] at eq
    simpa only [map_sum, map_smul, subtype_apply, IsScalarTower.algebraMap_smul] using
      congrArg L.subtype eq
  have hy (s : Finset ι) (u : ι → R) :
      ∑ i ∈ s, (algebraMap R K t ^ a i * algebraMap R K (u i)) • (b i : V) =
        ∑ i ∈ s, u i • (c i : V) := by
    simp only [h, mul_smul, IsScalarTower.algebraMap_smul]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  constructor
  · intro hm i
    let y : M := ⟨x, hm⟩
    let s := insert i ((b.repr x).support ∪ (c.repr y).support)
    have hs : (c.repr y).support ⊆ s :=
      Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _)
    have eq := c.linearCombination_repr y
    rw [Finsupp.linearCombination_apply_of_mem_supported R (l := c.repr y) (s := s) hs] at eq
    have he := linearIndependent_iff'ₛ.mp hi s _ _ ((hx s
      (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))).trans
      ((hy s (c.repr y)).trans (by
        simpa only [map_sum, map_smul, subtype_apply] using congrArg M.subtype eq)).symm)
      i (Finset.mem_insert_self _ _)
    exact ⟨c.repr y i, by rw [he, inv_mul_cancel_left₀ (zpow_ne_zero _ ht₀)]⟩
  · intro hm
    choose u hu using hm
    have he : ∀ i, algebraMap R K t ^ a i * algebraMap R K (u i) =
        algebraMap R K (b.repr x i) := fun i ↦ by
      rw [hu, mul_inv_cancel_left₀ (zpow_ne_zero _ ht₀)]
    have eq := hy (b.repr x).support u
    simp_rw [he] at eq
    rw [← hx _ (Finset.Subset.refl _), eq]
    exact M.sum_mem fun i _ ↦ M.smul_mem _ (c i).property

include h in
omit [IsFractionRing R K] in
/-- The positive parts of the signed exponents describe the intersection in the first
basis. The scalar field may be any extension carrying the two submodules. -/
theorem comap_subtype_eq_span_pow_toNat_smul :
    M.comap L.subtype = span R (Set.range fun i ↦ t ^ (a i).toNat • b i) := by
  classical
  by_cases ha : ∀ i, a i = 0
  · simp only [ha, Int.toNat_zero, pow_zero, one_smul, b.span_eq]
    apply top_unique
    rw [← b.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_comap, subtype_apply]
    simpa only [h, ha, zpow_zero, one_smul] using (c i).property
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr (by
    intro x y he
    have eq : x • b i = y • b i := Subtype.ext (by
      simp only [Submodule.coe_smul]
      rw [← IsScalarTower.algebraMap_smul K x, he, IsScalarTower.algebraMap_smul])
    simpa using congrArg (fun z ↦ b.repr z i) eq)
  have ht : t ≠ 0 := by
    intro he
    exact c.ne_zero i (Subtype.ext (by simp [h, he, zero_zpow _ hi]))
  let := IsDomain.of_faithfulSMul R K
  let := FractionRing.liftAlgebra R K
  let := Module.compHom V (algebraMap (FractionRing R) K)
  have : IsScalarTower R (FractionRing R) V := by
    apply IsScalarTower.of_algebraMap_smul
    intro r v
    rw [MulAction.compHom_smul_def, RingHom.coe_toMonoidHom]
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_smul]
  apply comap_subtype_eq_span_pow_toNat_smul_aux (K := FractionRing R) ht b c a
  intro j
  rw [MulAction.compHom_smul_def, RingHom.coe_toMonoidHom]
  rw [map_zpow₀, ← IsScalarTower.algebraMap_apply, h]

end Module.Basis

namespace Module.Basis

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} {ι : Type*}

variable [Finite ι] {t : R} (ht : Irreducible t)
    (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V))

/-- In adapted bases for two lattices, the quotient of the first by the intersection
is the product of the cyclic modules with the positive parts of the signed exponents.
A nonpositive exponent gives a zero module. -/
noncomputable def quotientComapSubtypeEquiv (ht' : Irreducible t)
    (h' : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V)) :
    (L ⧸ M.comap L.subtype) ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ (a i).toNat :=
  (Submodule.quotEquivOfEq _ _
      (b.comap_subtype_eq_span_pow_toNat_smul (t := t) c a h')).trans
    ((b.quotientSpanSMulEquiv fun i ↦ t ^ (a i).toNat).trans
      (LinearEquiv.piCongrRight fun i ↦
        Submodule.quotEquivOfEq _ _ (ht'.span_pow_eq_maximalIdeal_pow (a i).toNat)))

@[simp]
theorem quotientComapSubtypeEquiv_mk_apply (x : L) (i : ι) :
    b.quotientComapSubtypeEquiv c a ht h (Submodule.Quotient.mk x) i =
      Ideal.Quotient.mk _ (b.repr x i) := by
  simp only [quotientComapSubtypeEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    quotientSpanSMulEquiv_mk_apply, LinearEquiv.piCongrRight_apply]
  simp only [← Ideal.Quotient.mk_eq_mk, Submodule.quotEquivOfEq_mk]

end Module.Basis

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} {ι : Type*}

variable (K) (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K]

/-- Passing to the quotient of the first lattice by the intersection discards
exactly the nonpositive elementary divisors. -/
theorem elementaryDivisors_quotient_comap_subtype :
    elementaryDivisors R (L ⧸ M.comap L.subtype) =
      ((L.latticeElementaryDivisors K M).map Int.toNat).filter (0 < ·) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, -, he, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  rw [elementaryDivisors_eq_of_linearEquiv (b.quotientComapSubtypeEquiv c a ht h),
    he, Multiset.map_map]
  rfl

/-- The length of the quotient by the intersection is the sum of the positive
parts of the signed exponents, counted with multiplicity. -/
theorem length_quotient_comap_subtype :
    Module.length R (L ⧸ M.comap L.subtype) =
      ((L.latticeElementaryDivisors K M).map Int.toNat).sum := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, -, he, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  rw [(b.quotientComapSubtypeEquiv c a ht h).length_eq, length_pi_quotient_pow_maximalIdeal, he,
    Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-- The relative length index equals the sum of the signed elementary divisors. -/
theorem lengthIndex_eq_sum_latticeElementaryDivisors :
    L.lengthIndex M = (L.latticeElementaryDivisors K M).sum := by
  rw [lengthIndex_def, length_quotient_comap_subtype K L M, length_quotient_comap_subtype K M L,
    latticeElementaryDivisors_swap (K := K) L M, ENat.toNat_natCast, ENat.toNat_natCast,
    Multiset.sum_map_toNat_sub_sum_map_toNat_neg]

/-- Recover all signed elementary divisors from the two finite-length quotients.
The common rank determines how many zero exponents must be added. -/
theorem latticeElementaryDivisors_eq_map_add_map_add_replicate :
    L.latticeElementaryDivisors K M =
      (elementaryDivisors R (L ⧸ M.comap L.subtype)).map Nat.cast +
      (elementaryDivisors R (M ⧸ L.comap M.subtype)).map (fun n : ℕ ↦ -(n : ℤ)) +
      Multiset.replicate (finrank K V - (elementaryDivisors R (L ⧸ M.comap L.subtype)).card -
        (elementaryDivisors R (M ⧸ L.comap M.subtype)).card) 0 := by
  set p := elementaryDivisors R (L ⧸ M.comap L.subtype)
  set q := elementaryDivisors R (M ⧸ L.comap M.subtype)
  have he : L.latticeElementaryDivisors K M =
      p.map Nat.cast + q.map (fun n : ℕ ↦ -(n : ℤ)) +
        Multiset.replicate ((L.latticeElementaryDivisors K M).count 0) 0 := by
    unfold p q
    rw [elementaryDivisors_quotient_comap_subtype K L M,
      elementaryDivisors_quotient_comap_subtype K M L,
      latticeElementaryDivisors_swap (K := K) L M]
    exact Multiset.eq_map_toNat_add_map_neg_toNat_add_replicate _
  have hc := congrArg Multiset.card he
  rw [card_latticeElementaryDivisors, Multiset.card_add, Multiset.card_add,
    Multiset.card_map, Multiset.card_map, Multiset.card_replicate] at hc
  rwa [show finrank K V - p.card - q.card = (L.latticeElementaryDivisors K M).count 0 by omega]

/-- If the two quotients are residue vector spaces of dimensions `p` and `q`,
the pair has `p` simple zeros, `q` simple poles and all other exponents zero. -/
theorem latticeElementaryDivisors_eq_replicate_add_of_linearEquiv {p q : ℕ}
    (f : (L ⧸ M.comap L.subtype) ≃ₗ[R] (Fin p → R ⧸ maximalIdeal R))
    (g : (M ⧸ L.comap M.subtype) ≃ₗ[R] (Fin q → R ⧸ maximalIdeal R)) :
    L.latticeElementaryDivisors K M =
      Multiset.replicate p 1 + Multiset.replicate q (-1) +
        Multiset.replicate (finrank K V - p - q) 0 := by
  simpa only [elementaryDivisors_eq_replicate_one_of_linearEquiv f,
    elementaryDivisors_eq_replicate_one_of_linearEquiv g,
    Fintype.card_fin, Multiset.map_replicate, Multiset.card_replicate, Nat.cast_one] using
    latticeElementaryDivisors_eq_map_add_map_add_replicate K L M

end Submodule
