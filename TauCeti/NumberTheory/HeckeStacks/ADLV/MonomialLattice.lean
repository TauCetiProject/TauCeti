/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.FrobeniusDivisibility
public import TauCeti.NumberTheory.HeckeStacks.ADLV.HodgeType
public import TauCeti.NumberTheory.NumericalSemigroup.SemiModule
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Data.Int.DivMod
import TauCeti.Data.Int.LinearCongruence
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Monomial lattices of semi-modules

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, valuation ring `O` and an
element `ϖ` of valuation `1`, let `σ` be a ring endomorphism of `K`, and let `h ≥ 1`. The results
below on stability, Hodge types and the function `φ` assume that `σ` preserves `v`.

Extend the standard basis `e_0, …, e_{h-1}` of `K^h` to vectors `e_c = ϖ ^ ⌊c / h⌋ e_{c mod h}` for
all integers `c` (`TauCeti.ADLV.indexVector`), so that `e_{c + h} = ϖ e_c` and `e_c` has leading
index `c`. For a set `A ⊆ ℤ`, the *monomial lattice* `M_A` (`TauCeti.ADLV.monomialLattice`) is the
`O`-span of the `e_a` with `a ∈ A`.

When `A` is stable under adding `h`, a vector lies in `M_A` exactly when each of its nonzero
coordinates `x_j` has `h v(x_j) + j ∈ A`, and the set of leading indices of `M_A` is `A` itself.
For the superbasic element `b e_i = e_{i+m}` of slope `m / h`, one has
`b σ (e_c) = (σ(ϖ) / ϖ) ^ ⌊c / h⌋ e_{c + m}`, and the monomial lattices of semi-modules realize
the cyclic extended semi-modules ([Vie06, §4]). For a semi-module `A` with `m` coprime to `h`, with
cycle `b_0, …, b_{h-1}` and type `μ` (`TauCeti.semiModuleType m h A`), one has
`b σ (e_{b_i}) = ϖ ^ μ_i e_{b_{i+1}}` up to a unit when `σ` preserves `v`, so `M_A` has Hodge type
`μ` (`TauCeti.ADLV.hasHodgeType_monomialLattice`). Its function `φ_{M_A}` is the jump
`TauCeti.semiModuleJump m h A` on `A` (`TauCeti.ADLV.frobeniusDivisibility_monomialLattice`), so
`(A(M_A), φ_{M_A})` is the cyclic extended semi-module of `A`.

## Main definitions

* `TauCeti.ADLV.indexVector h ϖ c`: the vector `e_c = ϖ ^ ⌊c / h⌋ e_{c mod h}`.
* `TauCeti.ADLV.monomialLattice v h ϖ A`: the `O`-span of the `e_a` with `a ∈ A`.

## Main results

* `TauCeti.ADLV.indexVector_eq_single`: `e_c` is `ϖ ^ ⌊c / h⌋` times the standard basis vector at
  the remainder of `c` modulo `h`.
* `TauCeti.ADLV.leadingIndex_indexVector`: `e_c` has leading index `c`.
* `TauCeti.ADLV.superbasicFrobenius_indexVector`: `b σ (e_c) = (σ(ϖ) / ϖ) ^ ⌊c / h⌋ e_{c + m}`.
* `TauCeti.ADLV.monomialLattice_le_iff`: `M_A ⊆ N` exactly when `N` contains the `e_a`, `a ∈ A`.
* `TauCeti.ADLV.mem_monomialLattice_iff`: the coordinate criterion for membership in `M_A`, for `A`
  stable under adding `h`.
* `TauCeti.ADLV.leadingIndices_monomialLattice`: `A(M_A) = A` for `A` stable under adding `h`.
* `TauCeti.ADLV.superbasicFrobenius_mem_monomialLattice`: `M_A` is stable under `b σ` when `σ`
  preserves `v` and `A` is stable under adding `m`.
* `TauCeti.ADLV.hasHodgeType_monomialLattice`: `M_A` has Hodge type the type of `A` when `σ`
  preserves `v`, `m` is coprime to `h` and `A` is a semi-module, or just nonempty, bounded below and
  stable under adding `m`.
* `TauCeti.ADLV.frobeniusDivisibility_monomialLattice`: `φ_{M_A}` is the jump of `A` on `A` when
  `σ` preserves `v`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §2 and §4.
-/

public section

namespace TauCeti.ADLV

open Module Submodule

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {h : ℕ} [NeZero h]

/-! ### The vectors `e_c` -/

variable (h) in
/-- The vector `e_c = ϖ ^ ⌊c / h⌋ e_{c mod h}` of `K^h` ([Vie06, §2]). It extends the standard
basis `e_0, …, e_{h-1}` to all integers `c` so that `e_{c + h} = ϖ e_c`. -/
noncomputable def indexVector (ϖ : K) (c : ℤ) : Fin h → K :=
  Pi.single (Int.divModEquiv h c).2 (ϖ ^ (Int.divModEquiv h c).1)

/-- For `c ≥ 0` the vector `e_c` only involves a natural power of `ϖ`. -/
theorem indexVector_of_nonneg (ϖ : K) {c : ℤ} (hc : 0 ≤ c) : indexVector h ϖ c =
    Pi.single (Int.divModEquiv h c).2 (ϖ ^ (Int.divModEquiv h c).1.toNat) := by
  rw [indexVector, ← zpow_natCast, Int.toNat_of_nonneg]
  simpa using Int.ediv_nonneg hc (Int.natCast_nonneg h)

/-- `e_{h q + j} = ϖ ^ q e_j` for `j < h`. -/
theorem indexVector_mul_add (ϖ : K) (q : ℤ) (j : Fin h) :
    indexVector h ϖ (h * q + j) = Pi.single j (ϖ ^ q) := by
  rw [mul_comm, ← Int.divModEquiv_symm_apply h (q, j), indexVector, Equiv.apply_symm_apply]

/-- For every integer `c`, the vector `e_c` is `ϖ ^ ⌊c / h⌋` times the standard basis vector at the
remainder of `c` modulo `h`. -/
theorem indexVector_eq_single (ϖ : K) (c : ℤ) :
    indexVector h ϖ c = Pi.single ⟨(c % h).toNat, (Int.toNat_lt_of_ne_zero (NeZero.ne h)).mpr
      (Int.emod_lt_of_pos c (Int.natCast_pos.mpr (NeZero.pos h)))⟩ (ϖ ^ (c / (h : ℤ))) := by
  rw [← indexVector_mul_add, Int.toNat_of_nonneg (Int.emod_nonneg c (NeZero.ne (h : ℤ))),
    Int.mul_ediv_add_emod]

/-- For `j < h`, the vector `e_j` is the standard basis vector. -/
@[simp]
theorem indexVector_coe (ϖ : K) (j : Fin h) :
    indexVector h ϖ ((j : ℕ) : ℤ) = Pi.single j 1 := by
  simpa using indexVector_mul_add ϖ 0 j

/-- `e_{c + h n} = ϖ ^ n e_c`. -/
theorem indexVector_add_mul {ϖ : K} (hϖ : ϖ ≠ 0) (c n : ℤ) :
    indexVector h ϖ (c + h * n) = ϖ ^ n • indexVector h ϖ c := by
  obtain ⟨⟨q, j⟩, rfl⟩ := (Int.divModEquiv h).symm.surjective c
  rw [Int.divModEquiv_symm_apply, mul_comm q,
    show (h : ℤ) * q + j + h * n = h * (q + n) + j by ring, indexVector_mul_add,
    indexVector_mul_add, zpow_add₀ hϖ, ← Pi.single_smul, smul_eq_mul, mul_comm]

/-- `e_{c + h} = ϖ e_c`. -/
theorem indexVector_add_self {ϖ : K} (hϖ : ϖ ≠ 0) (c : ℤ) :
    indexVector h ϖ (c + h) = ϖ • indexVector h ϖ c := by
  simpa using indexVector_add_mul hϖ c 1

/-- The vector `e_c` has leading index `c`. -/
@[simp]
theorem leadingIndex_indexVector {ϖ : K} (hϖ : v ϖ = 1) (c : ℤ) :
    leadingIndex v (indexVector h ϖ c) = c := by
  obtain ⟨⟨q, j⟩, rfl⟩ := (Int.divModEquiv h).symm.surjective c
  rw [Int.divModEquiv_symm_apply, mul_comm q, indexVector_mul_add, leadingIndex_single,
    AddValuation.map_zpow_of_map_eq_one hϖ, WithTop.map_coe]

/-- `b σ (e_c) = (σ(ϖ) / ϖ) ^ ⌊c / h⌋ e_{c + m}`. -/
theorem superbasicFrobenius_indexVector (ϖ : K) (m : ℕ) (σ : K →+* K) (c : ℤ) :
    superbasicFrobenius m σ ϖ (indexVector h ϖ c) =
      (σ ϖ / ϖ) ^ (c / (h : ℤ)) • indexVector h ϖ (c + m) := by
  obtain ⟨⟨q, j⟩, rfl⟩ := (Int.divModEquiv h).symm.surjective c
  rw [Int.divModEquiv_symm_apply, mul_comm q]
  have hjm : (h : ℤ) * q + j + m =
      h * (q + (((j : ℕ) + m) / h : ℕ)) + ((j + Fin.ofNat h m : Fin h) : ℕ) := by
    have h3 : ((j + Fin.ofNat h m : Fin h) : ℕ) = ((j : ℕ) + m) % h := by
      simp [Fin.val_add]
    have := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod ((j : ℕ) + m) h)
    rw [h3]
    push_cast at this ⊢
    linear_combination -this
  rw [(Int.ediv_emod_of_mul_add_fin_eq (n := h) rfl).1, indexVector_mul_add,
    superbasicFrobenius_single, hjm, indexVector_mul_add, ← Pi.single_smul]
  congr 1
  rw [smul_eq_mul, map_zpow₀]
  rcases eq_or_ne ϖ 0 with rfl | hϖ
  · -- With the convention `0 ^ 0 = 1`, both sides are `1` if `q` and `r` vanish, else `0`.
    generalize ((j : ℕ) + m) / h = r
    simp only [map_zero, zero_div, zero_zpow_eq, zero_pow_eq, ite_mul, one_mul, zero_mul]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [zpow_add₀ hϖ, zpow_natCast, div_zpow]
    field_simp

/-! ### The monomial lattice of a set of integers -/

variable (v h) in
/-- The *monomial lattice* `M_A` of a set `A ⊆ ℤ`: the `O`-span of the vectors `e_a` with `a ∈ A`
([Vie06, §4]). -/
noncomputable def monomialLattice (ϖ : K) (A : Set ℤ) :
    Submodule (AddValuation.toValuation v).integer (Fin h → K) :=
  span _ (indexVector h ϖ '' A)

variable {ϖ : K} {A : Set ℤ}

/-- The monomial lattice `M_A` is the `O`-span of the vectors `e_a` with `a ∈ A`. -/
theorem monomialLattice_eq_span :
    monomialLattice v h ϖ A =
      span (AddValuation.toValuation v).integer (indexVector h ϖ '' A) :=
  (rfl)

/-- An `O`-submodule contains `M_A` exactly when it contains every `e_a` with `a ∈ A`. -/
theorem monomialLattice_le_iff {N : Submodule (AddValuation.toValuation v).integer (Fin h → K)} :
    monomialLattice v h ϖ A ≤ N ↔ ∀ a ∈ A, indexVector h ϖ a ∈ N := by
  simp only [monomialLattice_eq_span, span_le, Set.subset_def, Set.forall_mem_image,
    SetLike.mem_coe]

/-- The vector `e_a` lies in `M_A` for `a ∈ A`. -/
theorem indexVector_mem_monomialLattice {a : ℤ} (ha : a ∈ A) :
    indexVector h ϖ a ∈ monomialLattice v h ϖ A :=
  monomialLattice_le_iff.mp le_rfl a ha

omit [NeZero h] in
/-- For `A` stable under adding `h`: if `h n' + j ∈ A` for `n' = v(y)`, then `h n + j ∈ A` for every
`n ≥ v(y)`. -/
private theorem mul_add_mem_of_valuation_le (hA : ∀ a ∈ A, a + (h : ℤ) ∈ A) {j : ℤ} {y : K}
    (hy : ∀ n' : ℤ, v y = n' → (h : ℤ) * n' + j ∈ A) {n : ℤ} (hle : v y ≤ n) :
    (h : ℤ) * n + j ∈ A := by
  obtain ⟨n', hn'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  have hle' : n' ≤ n := WithTop.coe_le_coe.mp (hn' ▸ hle)
  exact mem_of_le_of_modEq hA (hy n' hn'.symm) (by gcongr)
    (Int.modEq_iff_dvd.mpr ⟨n - n', by ring⟩)

/-- **Membership in a monomial lattice.** For `A` stable under adding `h`, a vector `x` lies in
`M_A` exactly when `h v(x_j) + j ∈ A` for every coordinate `x_j ≠ 0`. -/
theorem mem_monomialLattice_iff (hϖ : v ϖ = 1) (hA : ∀ a ∈ A, a + (h : ℤ) ∈ A)
    {x : Fin h → K} :
    x ∈ monomialLattice v h ϖ A ↔ ∀ (j : Fin h) (n : ℤ), v (x j) = n → (h : ℤ) * n + j ∈ A := by
  have hϖ0 := AddValuation.ne_zero_of_map_eq_one hϖ
  constructor
  · intro hx
    rw [monomialLattice_eq_span] at hx
    induction hx using span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      intro j n hn
      obtain ⟨⟨q, i⟩, rfl⟩ := (Int.divModEquiv h).symm.surjective a
      rw [Int.divModEquiv_symm_apply, mul_comm q] at ha hn
      rw [indexVector_mul_add] at hn
      rcases eq_or_ne j i with rfl | hji
      · rw [Pi.single_eq_same, AddValuation.map_zpow_of_map_eq_one hϖ, WithTop.coe_inj] at hn
        exact hn ▸ ha
      · rw [Pi.single_eq_of_ne hji, v.map_zero] at hn
        exact absurd hn WithTop.top_ne_coe
    | zero =>
      intro j n hn
      rw [Pi.zero_apply, v.map_zero] at hn
      exact absurd hn WithTop.top_ne_coe
    | add y z _ _ hy hz =>
      intro j n hn
      have hle : min (v (y j)) (v (z j)) ≤ n := hn ▸ v.map_add (y j) (z j)
      exact (min_le_iff.mp hle).elim (mul_add_mem_of_valuation_le hA (hy j))
        (mul_add_mem_of_valuation_le hA (hz j))
    | smul c y _ hy =>
      intro j n hn
      rw [Pi.smul_apply, Subring.smul_def, smul_eq_mul, v.map_mul] at hn
      have hc := (AddValuation.mem_integer_toValuation_iff v).mp c.property
      exact mul_add_mem_of_valuation_le hA (hy j) (hn ▸ le_add_of_nonneg_left hc)
  · intro hx
    rw [← Finset.univ_sum_single x]
    refine sum_mem fun j _ => ?_
    rcases eq_or_ne (x j) 0 with hxj | hxj
    · rw [hxj, Pi.single_zero]
      exact zero_mem _
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hxj)
    -- `x_j e_j` is a unit multiple of `e_{h n + j}`.
    have hsingle : Pi.single j (x j) = (x j * ϖ ^ (-n)) • indexVector h ϖ (h * n + j) := by
      rw [indexVector_mul_add, ← Pi.single_smul, smul_eq_mul, mul_assoc, ← zpow_add₀ hϖ0,
        neg_add_cancel, zpow_zero, mul_one]
    rw [hsingle]
    refine AddValuation.smul_mem_of_nonneg (Eq.ge ?_)
      (indexVector_mem_monomialLattice (hx j n hn.symm))
    rw [v.map_mul, AddValuation.map_zpow_of_map_eq_one hϖ, ← hn, ← WithTop.coe_add, add_neg_cancel,
      WithTop.coe_zero]

/-- **Leading indices of a monomial lattice.** For `A` stable under adding `h`, the set of leading
indices of `M_A` is `A`. -/
@[simp]
theorem leadingIndices_monomialLattice (hϖ : v ϖ = 1) (hA : ∀ a ∈ A, a + (h : ℤ) ∈ A) :
    leadingIndices v (monomialLattice v h ϖ A : Set (Fin h → K)) = A := by
  ext a
  rw [mem_leadingIndices]
  refine ⟨fun ⟨x, hx, hxa⟩ => ?_, fun ha => ⟨_, indexVector_mem_monomialLattice ha,
    leadingIndex_indexVector hϖ a⟩⟩
  obtain ⟨j, hj⟩ := exists_leadingIndex_eq (v := v) x
  rw [hxa] at hj
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : WithTop ℤ) = v (x j) :=
    WithTop.ne_top_iff_exists.mp fun ht => by simp [ht] at hj
  rw [← hn, WithTop.map_coe, WithTop.coe_inj] at hj
  exact hj ▸ (mem_monomialLattice_iff hϖ hA).mp hx j n hn.symm

/-! ### Hodge type and the function `φ` of the monomial lattice of a semi-module -/

/-- The vectors `e_{d_i}`, for indices `d_i` pairwise incongruent modulo `h`, form a basis of
`K^h`. -/
private theorem exists_basis_indexVector (hϖ : ϖ ≠ 0) {d : Fin h → ℤ}
    (hd : Function.Injective fun i => d i % (h : ℤ)) :
    ∃ u : Basis (Fin h) K (Fin h → K), ∀ i, u i = indexVector h ϖ (d i) := by
  have hsingle (i : Fin h) : ∃ j : Fin h, d i % h = j ∧
      indexVector h ϖ (d i) = Pi.single j (ϖ ^ (d i / (h : ℤ))) :=
    ⟨_, (Int.toNat_of_nonneg (Int.emod_nonneg _ (NeZero.ne (h : ℤ)))).symm,
      indexVector_eq_single ϖ (d i)⟩
  choose r hmod hr using hsingle
  have hinj : Function.Injective r := fun i j hij => hd (by simp only [hmod, hij])
  let er := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hinj)
  refine ⟨((Pi.basisFun K (Fin h)).reindex er.symm).unitsSMul
    fun i => Units.mk0 (ϖ ^ (d i / (h : ℤ))) (zpow_ne_zero _ hϖ), fun i => ?_⟩
  rw [Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply,
    Pi.basisFun_apply, Units.smul_def, Units.val_mk0, hr, ← Pi.single_smul, smul_eq_mul, mul_one]

variable {m : ℕ} {σ : K →+* K}

/-- **Stability under the superbasic Frobenius.** Let `σ` preserve `v`. If `A` is stable under
adding `m`, then `M_A` is stable under `b σ`. -/
theorem superbasicFrobenius_mem_monomialLattice (hσ : ∀ c, v (σ c) = v c)
    (hA : ∀ a ∈ A, a + (m : ℤ) ∈ A) {x : Fin h → K} (hx : x ∈ monomialLattice v h ϖ A) :
    superbasicFrobenius m σ ϖ x ∈ monomialLattice v h ϖ A := by
  have hnonneg (k : ℤ) : 0 ≤ v ((σ ϖ / ϖ) ^ k) := by
    rcases eq_or_ne ϖ 0 with rfl | hϖ0
    · -- The power is `0 ^ k`, which is `1` for `k = 0` and `0` otherwise.
      rw [div_zero, zero_zpow_eq]
      split_ifs <;> simp [v.map_one]
    · exact (AddValuation.map_div_zpow_of_map_eq (hσ ϖ) hϖ0 k).ge
  rw [monomialLattice_eq_span] at hx
  induction hx using span_induction with
  | mem y hy =>
    -- `b σ (e_a)` is a multiple of `e_{a + m}` by a scalar of nonnegative valuation.
    obtain ⟨a, ha, rfl⟩ := hy
    rw [superbasicFrobenius_indexVector]
    exact AddValuation.smul_mem_of_nonneg (hnonneg _) (indexVector_mem_monomialLattice (hA a ha))
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul c y _ hy =>
    rw [Subring.smul_def, LinearMap.map_smulₛₗ]
    refine AddValuation.smul_mem_of_nonneg ?_ hy
    rw [hσ]
    exact (AddValuation.mem_integer_toValuation_iff v).mp c.property

/-- **The Hodge type of a monomial lattice** ([Vie06, §4]). Let `σ` preserve `v`, let `ϖ ≠ 0` have
nonnegative valuation and let `m` be coprime to `h`. For a nonempty set `A` bounded below and stable
under adding `m`, for instance a semi-module, the monomial lattice `M_A` has Hodge type the type of
`A` for the superbasic Frobenius `b σ`. -/
theorem hasHodgeType_monomialLattice (hσ : ∀ c, v (σ c) = v c) (hϖ0 : ϖ ≠ 0) (hϖ : 0 ≤ v ϖ)
    (hne : A.Nonempty) (hbdd : BddBelow A) (hA : ∀ a ∈ A, a + (m : ℤ) ∈ A) (hmh : m.Coprime h) :
    HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ (semiModuleType m h A)
      (monomialLattice v h ϖ A) := by
  obtain ⟨u, hu⟩ := exists_basis_indexVector hϖ0 (d := fun i : Fin h => semiModuleCycle m h A i)
    fun i j hij => Fin.ext (eq_of_semiModuleCycle_modEq hmh i.isLt j.isLt hij)
  -- The vectors `u_i = e_{b_i}` span `M_A`, as every element of `A` is some `b_i + n h`.
  have hspan : span _ (Set.range u) = monomialLattice v h ϖ A := by
    refine le_antisymm (span_le.mpr ?_) (monomialLattice_le_iff.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      rw [hu]
      exact indexVector_mem_monomialLattice (semiModuleCycle_mem hne hbdd hA i)
    · intro a ha
      obtain ⟨i, hi, hmod⟩ := Int.exists_lt_add_mul_modEq m (NeZero.pos h)
        (by rwa [Int.gcd_natCast_natCast]) (sInf A) a
      replace hmod := (semiModuleCycle_modEq i).trans hmod
      have hle := (isLeast_semiModuleCycle hne hbdd hA i).2 ⟨ha, hmod.symm⟩
      obtain ⟨n, hn⟩ := hmod.dvd
      lift n to ℕ using nonneg_of_mul_nonneg_right (hn ▸ sub_nonneg.mpr hle)
        (Int.natCast_pos.mpr (NeZero.pos h))
      rw [eq_add_of_sub_eq' hn, indexVector_add_mul hϖ0, ← hu ⟨i, hi⟩]
      refine AddValuation.smul_mem_of_nonneg ?_ (subset_span ⟨_, rfl⟩)
      rw [zpow_natCast, v.map_pow]
      exact nsmul_nonneg hϖ n
  -- The second basis consists of the unit multiples `w_i u_{i+1}`, as
  -- `b σ (u_i) = ϖ ^ μ_i w_i u_{i+1}`.
  have hw (i : Fin h) := AddValuation.map_div_zpow_of_map_eq (hσ ϖ) hϖ0
    (semiModuleCycle m h A i / (h : ℤ))
  let w : Fin h → Kˣ := fun i =>
    Units.mk0 _ (v.ne_top_iff.mp ((hw i).trans_ne WithTop.zero_ne_top))
  have hwval (i : Fin h) : (w i : K) = (σ ϖ / ϖ) ^ (semiModuleCycle m h A i / (h : ℤ)) :=
    Units.val_mk0 _
  refine hasHodgeType_iff.mpr ⟨u, (u.reindex (finRotate h).symm).unitsSMul w, hspan, ?_,
    fun i => ?_⟩
  · rw [← hspan, ← Basis.range_reindex u (finRotate h).symm, ←
      AddValuation.span_range_smul_of_map_eq_zero hw (u.reindex (finRotate h).symm)]
    congr 2
    ext1 i
    rw [Basis.unitsSMul_apply, Units.smul_def, hwval]
  · have hnext : semiModuleCycle m h A (finRotate h i : ℕ) =
        semiModuleCycle m h A ((i : ℕ) + 1) := by
      rw [← (semiModuleCycle_periodic hne hbdd hA).map_mod_nat (i + 1), finRotate_apply,
        Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    have hcyc : semiModuleCycle m h A i + m =
        semiModuleCycle m h A ((i : ℕ) + 1) + h * (semiModuleType m h A i : ℤ) := by
      rw [semiModuleCycle_succ, semiModuleType_apply]
      ring
    rw [Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_symm, hu, hu,
      superbasicFrobenius_indexVector, hcyc, indexVector_add_mul hϖ0, zpow_natCast, hnext,
      smul_comm, Units.smul_def, hwval]

/-- **The function `φ` of a monomial lattice** ([Vie06, §4]). Let `σ` preserve `v` and let
`v(ϖ) = 1`. For any set `A`, for instance a semi-module, Viehmann's function `φ_{M_A}` at an element
`a ∈ A` is the jump of `A` at `a`. -/
theorem frobeniusDivisibility_monomialLattice (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1) {a : ℤ}
    (ha : a ∈ A) :
    frobeniusDivisibility v m σ ϖ (monomialLattice v h ϖ A) a = semiModuleJump m h A a := by
  have hϖ0 := AddValuation.ne_zero_of_map_eq_one hϖ
  -- `M_A` lies in `M_B`, for `B` the closure of `A` under adding `h`, so `A(M_A) ⊆ B`.
  have hL {c : ℤ} (hc : c ∈ leadingIndices v (monomialLattice v h ϖ A : Set (Fin h → K))) :
      ∃ k : ℕ, c - k * h ∈ A := by
    let B : Set ℤ := {c | ∃ k : ℕ, c - k * h ∈ A}
    have hB : ∀ b ∈ B, b + (h : ℤ) ∈ B := fun b ⟨k, hk⟩ => ⟨k + 1, by
      rwa [Nat.cast_succ, add_one_mul, add_sub_add_right_eq_sub]⟩
    have hle : monomialLattice v h ϖ A ≤ monomialLattice v h ϖ B :=
      monomialLattice_le_iff.mpr fun b hb => indexVector_mem_monomialLattice ⟨0, by simpa using hb⟩
    obtain ⟨x, hx, hxc⟩ := mem_leadingIndices.mp hc
    have hcB := mem_leadingIndices.mpr ⟨x, hle hx, hxc⟩
    rwa [leadingIndices_monomialLattice hϖ hB] at hcB
  rw [frobeniusDivisibility_of_mem (mem_leadingIndices.mpr
    ⟨_, indexVector_mem_monomialLattice ha, leadingIndex_indexVector hϖ a⟩), semiModuleJump_def]
  refine congrArg _ (csSup_eq_csSup_of_forall_exists_le ?_ fun n hn =>
    ⟨n, ⟨_, indexVector_mem_monomialLattice ha, leadingIndex_indexVector hϖ a, ?_⟩, le_rfl⟩)
  · -- `ϖ⁻ⁿ b σ(x)` has leading index `a + m - n h`, which is `k h` above an element of `A`.
    rintro n ⟨x, -, hxa, hx⟩
    obtain ⟨k, hk⟩ := hL (mem_leadingIndices.mpr ⟨_, hx, by
      rw [leadingIndex_inv_pow_smul_superbasicFrobenius hσ hϖ, hxa, ← WithTop.coe_add]⟩)
    refine ⟨n + k, ?_, Nat.le_add_right n k⟩
    rw [Set.mem_ofPred_eq]
    convert hk using 1
    push_cast
    ring
  · -- `ϖ⁻ⁿ b σ (e_a)` is a unit multiple of `e_{a + m - n h} ∈ M_A`.
    rw [superbasicFrobenius_indexVector, smul_comm,
      show a + m = a + m - n * h + h * (n : ℤ) by ring, indexVector_add_mul hϖ0,
      zpow_natCast, inv_smul_smul₀ (pow_ne_zero _ hϖ0)]
    exact AddValuation.smul_mem_of_nonneg (AddValuation.map_div_zpow_of_map_eq (hσ ϖ) hϖ0 _).ge
      (indexVector_mem_monomialLattice hn)

end TauCeti.ADLV
