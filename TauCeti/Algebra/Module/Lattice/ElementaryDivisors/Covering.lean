/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors.Chain
public import TauCeti.Algebra.Module.Lattice.LengthIndex
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.RingTheory.LocalRing.Socle

/-!
# Steps of length one between lattices

Let `R` be a discrete valuation ring with maximal ideal `𝔪` and fraction field `K`, and let `L` and
`M` be full lattices in a `K`-vector space `V`. This file reads the relation `M ⋖ L`, that is,
`M ≤ L` with `L / M` of length one, off the elementary divisors of `(L, M)`, and determines the
chains `M ⋖ N ⋖ L` of two such steps.

The elementary divisors are nonnegative exactly when `M ≤ L`, they are at most `1` exactly when
`𝔪 L ≤ M`, and their sum is the index `Submodule.lengthIndex L M`. Hence `M ⋖ L` holds exactly
when `(L, M)` is bounded by the vector `(1, 0, …, 0)`, and the pairs bounded by `(2, 0, …, 0)` are
those with `M ≤ L` of index `2`. For these bounds the chains of
`Submodule.IsTypeLE.exists_between` are the lattices `N` with `M ⋖ N ⋖ L`. They depend on more
than `M` and `L`:

* if `𝔪 L` is not contained in `M`, so that `L / M` is cyclic, then `N = M + 𝔪 L` is the only
  possibility;
* if `V` is a plane and `M = 𝔪 L`, then the possible `N` are the lines of the residue plane
  `L / 𝔪 L`, so they form a projective line over the residue field.

For a plane these are the two cases: the elementary divisors are `0, 2` in the first and `1, 1` in
the second. So the map sending a chain of two steps of length one to its end points is onto the
pairs of index `2`, but it is not injective. The statements that do not involve elementary divisors
are proved for submodules of an arbitrary module over a local ring.

## Main definitions

* `Submodule.covByEquivProjectivization`: the submodules of `L` covering `𝔪 L` correspond to the
  lines of `L / 𝔪 L`.
* `Submodule.covByCovByEquivProjectivization`: if `L / 𝔪 L` is a plane, the submodules `N` with
  `𝔪 L ⋖ N ⋖ L` correspond to its lines.

## Main results

* `Submodule.forall_latticeElementaryDivisors_nonneg_iff`,
  `Submodule.forall_latticeElementaryDivisors_le_one_iff`: the inclusions `M ≤ L` and `𝔪 L ≤ M` in
  terms of elementary divisors.
* `Submodule.latticeElementaryDivisors_eq_replicate_one_iff`: all elementary divisors are `1`
  exactly when `M = 𝔪 L`.
* `Submodule.lengthIndex_eq_sum_latticeElementaryDivisors`: the index is the sum of the elementary
  divisors.
* `Submodule.isTypeLE_single_iff`, `Submodule.isTypeLE_single_one_iff_covBy`: the bounds
  `(n, 0, …, 0)` and `(1, 0, …, 0)`.
* `Submodule.existsUnique_covBy_covBy`,
  `Submodule.existsUnique_covBy_covBy_of_latticeElementaryDivisors_eq`: uniqueness of the
  intermediate submodule in the cyclic case.

## References

* P. Scholze, J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics Studies
  207 (2020), Lecture 20, Definition 20.4.2 and Proposition 20.4.5, for convolution of Schubert
  varieties at a common leg, whose fibres for `GL₂` are described by these chains.
-/

public section

open IsLocalRing Module TauCeti
open scoped LinearAlgebra.Projectivization Pointwise

namespace Submodule

section DiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} [L.IsFullLattice K] [M.IsFullLattice K]

/-! ### Inclusions and elementary divisors -/

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- For a member `b i` of a basis of a full lattice `L` and a uniformizer `t`, the vector
`t ^ k • b i` lies in `L` exactly when `0 ≤ k`. -/
private theorem zpow_smul_basis_mem_iff {ι : Type*} {t : R} (ht : Irreducible t)
    (b : Basis ι R L) (i : ι) {k : ℤ} :
    algebraMap R K t ^ k • (b i : V) ∈ L ↔ 0 ≤ k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ ?_⟩
  · have hr := b.extendOfIsFullLattice_repr_coe K ⟨_, h⟩ i
    have hb : (b.extendOfIsFullLattice K).repr (b i) i = 1 := by
      rw [b.extendOfIsFullLattice_repr_coe K]
      simp
    rw [map_smul, smul_apply, hb, smul_eq_mul, mul_one] at hr
    by_contra! hk
    -- Then `t ^ (-k)` is a unit of `R`.
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    have ht₀ : algebraMap R K t ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
    refine ht.not_isUnit ((isUnit_pow_iff (n := m) (by omega)).1 (.of_mul_eq_one
      (b.repr ⟨_, h⟩ i) (IsFractionRing.injective R K ?_)))
    rw [map_mul, map_pow, map_one, ← hr, _root_.zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero m ht₀)]
  · lift k to ℕ using hk
    rw [zpow_natCast, ← map_pow, algebraMap_smul]
    exact L.smul_mem _ (b i).property

/-- All elementary divisors of `(L, M)` are at least `n` exactly when `M` is contained in
`t ^ n L`, for a uniformizer `t` viewed as a unit `π` of `K`. -/
theorem forall_le_latticeElementaryDivisors_iff {t : R} (ht : Irreducible t) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K t) {n : ℤ} :
    (∀ a ∈ L.latticeElementaryDivisors K M, n ≤ a) ↔ M ≤ π ^ n • L := by
  obtain ⟨a, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  have hc (i) : (c i : V) ∈ π ^ n • L ↔ n ≤ a i := by
    refine mem_pointwise_smul_iff_inv_smul_mem.trans ?_
    rw [hbc, Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, hπ,
      ← _root_.zpow_neg, ← zpow_add₀ (hπ ▸ π.ne_zero),
      zpow_smul_basis_mem_iff ht, neg_add_eq_sub, sub_nonneg]
  rw [hD]
  simp only [Multiset.mem_map, Finset.mem_univ_val, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, ← hc]
  refine ⟨fun h ↦ ?_, fun h i ↦ h (c i).property⟩
  rw [← c.span_range_extendOfIsFullLattice (K := K), span_le]
  rintro _ ⟨i, rfl⟩
  simpa using h i

/-- All elementary divisors of `(L, M)` are at most `n` exactly when `M` contains `t ^ n L`, for a
uniformizer `t` viewed as a unit `π` of `K`. -/
theorem forall_latticeElementaryDivisors_le_iff {t : R} (ht : Irreducible t) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K t) {n : ℤ} :
    (∀ a ∈ L.latticeElementaryDivisors K M, a ≤ n) ↔ π ^ n • L ≤ M := by
  have h := forall_le_latticeElementaryDivisors_iff (L := M) (M := L) ht hπ (n := -n)
  rw [latticeElementaryDivisors_swap] at h
  refine Iff.trans ?_ (h.trans ?_)
  · simp
  · rw [_root_.zpow_neg]
    exact pointwise_smul_le_iff.symm

variable (K) in
/-- All elementary divisors of `(L, M)` are nonnegative exactly when `M ≤ L`. -/
theorem forall_latticeElementaryDivisors_nonneg_iff :
    (∀ a ∈ L.latticeElementaryDivisors K M, 0 ≤ a) ↔ M ≤ L := by
  obtain ⟨t, π, ht, hπ, -⟩ := exists_units_maximalIdeal_smul_eq R K V
  simpa using forall_le_latticeElementaryDivisors_iff (L := L) (M := M) ht hπ (n := 0)

variable (K) in
/-- All elementary divisors of `(L, M)` are at most `1` exactly when `M` contains `𝔪 L`. -/
theorem forall_latticeElementaryDivisors_le_one_iff :
    (∀ a ∈ L.latticeElementaryDivisors K M, a ≤ 1) ↔ maximalIdeal R • L ≤ M := by
  obtain ⟨t, π, ht, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  simpa [h𝔪] using forall_latticeElementaryDivisors_le_iff (L := L) (M := M) ht hπ (n := 1)

/-- All elementary divisors of `(L, M)` are `1` exactly when `M = 𝔪 L`. -/
theorem latticeElementaryDivisors_eq_replicate_one_iff :
    L.latticeElementaryDivisors K M = Multiset.replicate (finrank K V) 1 ↔
      M = maximalIdeal R • L := by
  obtain ⟨t, π, ht, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  have h₁ := forall_le_latticeElementaryDivisors_iff (L := L) (M := M) ht hπ (n := 1)
  have h₂ := forall_latticeElementaryDivisors_le_iff (L := L) (M := M) ht hπ (n := 1)
  rw [zpow_one] at h₁ h₂
  rw [Multiset.eq_replicate, h𝔪, le_antisymm_iff (a := M), ← h₁, ← h₂, ← forall₂_and]
  simp [le_antisymm_iff, and_comm]

variable (K L M) in
/-- The index `idx(L, M)` of two full lattices is the sum of their elementary divisors. -/
theorem lengthIndex_eq_sum_latticeElementaryDivisors :
    lengthIndex L M = (L.latticeElementaryDivisors K M).sum := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have ht₀ : algebraMap R K t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
  obtain ⟨a, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  -- `M` is the image of `L` under the diagonal map with entries `t ^ a i` in the basis `b`.
  let B := b.extendOfIsFullLattice K
  let g := Matrix.toLin B B (Matrix.diagonal fun i ↦ algebraMap R K t ^ a i)
  have hdet : LinearMap.det g = algebraMap R K t ^ ∑ i, a i := by
    rw [LinearMap.det_toLin, Matrix.det_diagonal,
      Finset.prod_zpow_eq_zpow_sum_of_isUnit _ ht₀.isUnit]
  have hM : L.map (g.restrictScalars R) = M := by
    conv_lhs => rw [← b.span_range_extendOfIsFullLattice (K := K)]
    rw [map_span, ← c.span_range_extendOfIsFullLattice (K := K), ← Set.range_comp]
    refine congrArg (fun w ↦ span R (Set.range w)) (funext fun i ↦ ?_)
    have h := Matrix.toLin_self B B (Matrix.diagonal fun i ↦ algebraMap R K t ^ a i) i
    simpa [B, hbc, Matrix.diagonal_apply] using h
  have := lengthIndex_map_right_self_eq_log_ordFrac_det K L (g := g)
    (hdet ▸ zpow_ne_zero _ ht₀)
  rw [hM, hdet, map_zpow₀, Ring.ordFrac_irreducible ht, WithZero.log_zpow, WithZero.log_exp] at this
  rw [this, hD, smul_eq_mul, mul_one, Finset.sum_map_val]

/-- For `n : ℕ`, the pair `(L, M)` is bounded by the vector with the single nonzero entry `n`
exactly when `M` is a sublattice of `L` of index `n`. -/
theorem isTypeLE_single_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank K V) (i : ι) (n : ℕ) :
    L.IsTypeLE K M (Pi.single i (n : ℤ)) ↔ M ≤ L ∧ lengthIndex L M = n := by
  obtain ⟨a, ha⟩ := Multiset.exists_map_univ_eq (X := ι) (L.latticeElementaryDivisors K M)
    (by simp [hι])
  rw [isTypeLE_iff_majorizes ha.symm, majorizes_single_iff n.cast_nonneg,
    ← forall_latticeElementaryDivisors_nonneg_iff K, lengthIndex_eq_sum_latticeElementaryDivisors K,
    ← ha, Finset.sum_map_val]
  simp [Pi.le_def]

/-- The pair `(L, M)` is bounded by the vector `(1, 0, …, 0)` exactly when `M` is a maximal
proper submodule of `L`, that is, when `M ≤ L` and `L / M` has length one. -/
theorem isTypeLE_single_one_iff_covBy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank K V) (i : ι) :
    L.IsTypeLE K M (Pi.single i 1) ↔ M ⋖ L := by
  rw [covBy_iff_le_and_lengthIndex_eq_one]
  exact_mod_cast isTypeLE_single_iff hι i 1

end DiscreteValuationRing

section LocalRing

/-! ### Two steps of length one over a local ring -/

variable {R V : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]

/-- **The cyclic fibre.** Let `M` be a submodule of `L` of index `2` that does not contain `𝔪 L`,
so that `L / M` is cyclic. Then there is exactly one submodule `N` between `M` and `L` with both
steps of length one, namely `M + 𝔪 L`. -/
theorem existsUnique_covBy_covBy {L M : Submodule R V} (hML : M ≤ L) (h : lengthIndex L M = 2)
    (h𝔪 : ¬ maximalIdeal R • L ≤ M) : ∃! N : Submodule R V, M ⋖ N ∧ N ⋖ L := by
  refine existsUnique_of_exists_of_unique (exists_covBy_covBy_iff.2 ⟨hML, h⟩) ?_
  suffices H : ∀ N : Submodule R V, M ⋖ N ∧ N ⋖ L → M ⊔ maximalIdeal R • L = N from
    fun N₁ N₂ h₁ h₂ ↦ (H N₁ h₁).symm.trans (H N₂ h₂)
  rintro N ⟨hMN, hNL⟩
  refine (hMN.eq_or_eq le_sup_left (sup_le hMN.le ?_)).resolve_left fun h₀ ↦ h𝔪 (h₀ ▸ le_sup_right)
  exact IsLocalRing.maximalIdeal_smul_le_of_covBy hNL

attribute [local instance] Ideal.Quotient.field

/-- The submodules between `𝔪 L` and `L` are the subspaces of the residue space `L / 𝔪 L`. -/
private noncomputable def iccOrderIsoResidueSubmodule (L : Submodule R V) :
    Set.Icc (maximalIdeal R • L) L ≃o
      Submodule (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) :=
  (iccOrderIsoQuotientOfMapEq (maximalIdeal R • (⊤ : Submodule R L)) (by simp)).trans
    (orderIsoOfAlgebraMapSurjective (S := R ⧸ maximalIdeal R) Ideal.Quotient.mk_surjective).symm

private theorem mk_mem_iccOrderIsoResidueSubmodule_iff {L : Submodule R V}
    (N : Set.Icc (maximalIdeal R • L) L) (x : L) :
    Submodule.Quotient.mk x ∈ iccOrderIsoResidueSubmodule L N ↔ (x : V) ∈ N.val :=
  mk_mem_iccOrderIsoQuotientOfMapEq_iff _ (by simp) N x

private theorem covBy_iff_finrank_iccOrderIsoResidueSubmodule {L : Submodule R V}
    (N : Set.Icc (maximalIdeal R • L) L) :
    maximalIdeal R • L ⋖ N.val ↔
      finrank (R ⧸ maximalIdeal R) (iccOrderIsoResidueSubmodule L N) = 1 := by
  let N₀ : Set.Icc (maximalIdeal R • L) L :=
    ⟨maximalIdeal R • L, le_rfl, N.property.1.trans N.property.2⟩
  have hbot : iccOrderIsoResidueSubmodule L N₀ = ⊥ := by
    rw [eq_bot_iff, ← OrderIso.le_symm_apply]
    exact ((iccOrderIsoResidueSubmodule L).symm ⊥).property.1
  rw [← isAtom_iff_finrank_eq_one, ← bot_covBy_iff, ← hbot, apply_covBy_apply_iff]
  exact Set.ordConnected_Icc.coe_covBy_coe_iff (a := N₀)

/-- For a submodule `L` of a module over a local ring with maximal ideal `𝔪`, the submodules of
`L` covering `𝔪 L` correspond to the lines of the residue space `L / 𝔪 L`. -/
noncomputable def covByEquivProjectivization (L : Submodule R V) :
    {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ≤ L} ≃
      ℙ (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) :=
  let e := iccOrderIsoResidueSubmodule L
  let e' : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ≤ L} ≃
      {H : Submodule (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) //
        finrank (R ⧸ maximalIdeal R) H = 1} :=
    { toFun N := ⟨e ⟨N.val, N.property.1.le, N.property.2⟩,
        (covBy_iff_finrank_iccOrderIsoResidueSubmodule
          ⟨N.val, N.property.1.le, N.property.2⟩).1 N.property.1⟩
      invFun H := ⟨e.symm H.val, (covBy_iff_finrank_iccOrderIsoResidueSubmodule _).2
        ((e.apply_symm_apply H.val).symm ▸ H.property), (e.symm H.val).property.2⟩
      left_inv N := by simp
      right_inv H := by simp }
  e'.trans (Projectivization.equivSubmodule _ _).symm

/-- A vector of `L` lies in `N` exactly when its class lies in the line corresponding to `N`. -/
@[simp]
theorem mk_mem_submodule_covByEquivProjectivization_iff {L : Submodule R V}
    (N : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ≤ L}) (x : L) :
    Submodule.Quotient.mk x ∈ (covByEquivProjectivization L N).submodule ↔ (x : V) ∈ N.val := by
  simp only [covByEquivProjectivization, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [← Projectivization.mk''.eq_def, Projectivization.submodule_mk'',
    mk_mem_iccOrderIsoResidueSubmodule_iff]

/-- If the residue space `L / 𝔪 L` is a plane, then a submodule `N` of `L` covering `𝔪 L` is
covered by `L`. -/
theorem covBy_of_maximalIdeal_smul_covBy {L N : Submodule R V}
    (hL : finrank (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) = 2)
    (h : maximalIdeal R • L ⋖ N) (hNL : N ≤ L) : N ⋖ L := by
  let e := iccOrderIsoResidueSubmodule L
  let N' : Set.Icc (maximalIdeal R • L) L := ⟨N, h.le, hNL⟩
  let L' : Set.Icc (maximalIdeal R • L) L := ⟨L, h.le.trans hNL, le_rfl⟩
  have htop : e L' = ⊤ := by
    rw [eq_top_iff, ← OrderIso.symm_apply_le]
    exact (e.symm ⊤).property.2
  have h₁ : finrank (R ⧸ maximalIdeal R) (e N') = 1 :=
    (covBy_iff_finrank_iccOrderIsoResidueSubmodule N').1 h
  have : FiniteDimensional (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) :=
    .of_finrank_pos (by omega)
  refine (Set.ordConnected_Icc.coe_covBy_coe_iff (a := N') (b := L')).2
    ((apply_covBy_apply_iff e).1 ?_)
  rw [htop, covBy_top_iff, ← isSimpleModule_iff_isCoatom, isSimpleModule_iff_finrank_eq_one]
  have := (e N').finrank_quotient_add_finrank
  omega

/-- **The fibre over `𝔪 L`.** If the residue space `L / 𝔪 L` is a plane, then the submodules `N`
with `𝔪 L ⋖ N ⋖ L` correspond to the points of its projective line. -/
noncomputable def covByCovByEquivProjectivization (L : Submodule R V)
    (hL : finrank (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) = 2) :
    {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ⋖ L} ≃
      ℙ (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) :=
  (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun h ↦
    ⟨CovBy.le, covBy_of_maximalIdeal_smul_covBy hL h⟩).trans (covByEquivProjectivization L)

/-- A vector of `L` lies in `N` exactly when its class lies in the line corresponding to `N`. -/
@[simp]
theorem mk_mem_submodule_covByCovByEquivProjectivization_iff {L : Submodule R V}
    (hL : finrank (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) = 2)
    (N : {N : Submodule R V // maximalIdeal R • L ⋖ N ∧ N ⋖ L}) (x : L) :
    Submodule.Quotient.mk x ∈ (covByCovByEquivProjectivization L hL N).submodule ↔
      (x : V) ∈ N.val :=
  mk_mem_submodule_covByEquivProjectivization_iff ⟨N.val, N.property.1, N.property.2.le⟩ x

end LocalRing

section Plane

/-! ### Two steps of length one between full lattices -/

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- If the elementary divisors of `(L, M)` are `0` and `2`, so that `V` is a plane, then there is
exactly one submodule `N` with `M ⋖ N ⋖ L`. -/
theorem existsUnique_covBy_covBy_of_latticeElementaryDivisors_eq {L M : Submodule R V}
    [L.IsFullLattice K] [M.IsFullLattice K] (h : L.latticeElementaryDivisors K M = {0, 2}) :
    ∃! N : Submodule R V, M ⋖ N ∧ N ⋖ L := by
  refine existsUnique_covBy_covBy ((forall_latticeElementaryDivisors_nonneg_iff K).1 ?_) ?_ ?_
  · simp [h]
  · simp [lengthIndex_eq_sum_latticeElementaryDivisors K, h]
  · simp [← forall_latticeElementaryDivisors_le_one_iff K, h]

end Plane

/-- The residue space `L / 𝔪 L` of a full lattice in `V` over a valuation ring has the dimension
of `V`. In particular `Submodule.covByCovByEquivProjectivization` applies to the full lattices of
a plane. -/
theorem finrank_quotient_maximalIdeal_smul_top {R : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] {V : Type*}
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V] (L : Submodule R V)
    [L.IsFullLattice K] :
    finrank (R ⧸ maximalIdeal R) (L ⧸ maximalIdeal R • (⊤ : Submodule R L)) = finrank K V := by
  have := IsLattice.free_of_valuationRing K L
  have := IsLattice.finite K L
  let b := Module.finBasis R L
  rw [finrank_eq_card_basis (Basis.mk (b.linearIndependent_mk_smul_top (maximalIdeal R))
    (b.span_mk_smul_top (maximalIdeal R)).ge), Fintype.card_fin, IsFullLattice.finrank_eq K L]

end Submodule
