/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.FrobeniusDivisibility
public import TauCeti.NumberTheory.HeckeStacks.ADLV.HodgeType
public import TauCeti.NumberTheory.NumericalSemigroup.ExtendedSemiModule
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Monomial lattices of semi-modules

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, valuation ring `O` and an
element `ϖ` of valuation `1`, and let `h ≥ 1`. Extend the standard basis `e_0, …, e_{h-1}` of
`K^h` to vectors `e_c = ϖ ^ ⌊c / h⌋ e_{c mod h}` for all integers `c`
(`TauCeti.ADLV.indexVector`), so that `e_{c + h} = ϖ e_c` and `e_c` has leading index `c`. For a
set `A ⊆ ℤ`, the *monomial lattice* `M_A` (`TauCeti.ADLV.monomialLattice`) is the `O`-span of the
`e_a` with `a ∈ A`.

When `A` is stable under adding `h`, a vector lies in `M_A` exactly when each of its nonzero
coordinates `x_j` has `h v(x_j) + j ∈ A`, and the set of leading indices of `M_A` is `A` itself.
For the superbasic element `b e_i = e_{i+m}` of slope `m / h`, one has
`b σ (e_c) = (σ(ϖ) / ϖ) ^ ⌊c / h⌋ e_{c + m}`, and the monomial lattices of semi-modules realize
the cyclic extended semi-modules ([Vie06, §4]). For a semi-module `A` with `m` coprime to `h`, with
cycle `b_0, …, b_{h-1}` and type `μ` (`TauCeti.semiModuleType m h A`), one has
`b σ (e_{b_i}) = ϖ ^ μ_i e_{b_{i+1}}` up to a unit, so `M_A` has Hodge type `μ`
(`TauCeti.ADLV.hasHodgeType_monomialLattice`). Its function `φ_{M_A}` is the jump
`TauCeti.semiModuleJump m h A` on `A` (`TauCeti.ADLV.frobeniusDivisibility_monomialLattice`), so
`(A(M_A), φ_{M_A})` is the cyclic extended semi-module of `A`.

## Main definitions

* `TauCeti.ADLV.indexVector h ϖ c`: the vector `e_c = ϖ ^ ⌊c / h⌋ e_{c mod h}`.
* `TauCeti.ADLV.monomialLattice v h ϖ A`: the `O`-span of the `e_a` with `a ∈ A`.

## Main results

* `TauCeti.ADLV.leadingIndex_indexVector`: `e_c` has leading index `c`.
* `TauCeti.ADLV.superbasicFrobenius_indexVector`: `b σ (e_c) = (σ(ϖ) / ϖ) ^ ⌊c / h⌋ e_{c + m}`.
* `TauCeti.ADLV.mem_monomialLattice_iff`: the coordinate criterion for membership in `M_A`.
* `TauCeti.ADLV.leadingIndices_monomialLattice`: `A(M_A) = A`.
* `TauCeti.ADLV.superbasicFrobenius_mem_monomialLattice`: `M_A` is stable under `b σ` when `A` is
  stable under adding `m`.
* `TauCeti.ADLV.hasHodgeType_monomialLattice`: `M_A` has Hodge type the type of `A`.
* `TauCeti.ADLV.frobeniusDivisibility_monomialLattice`: `φ_{M_A}` is the jump of `A` on `A`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §2 and §4.
-/

public section

namespace TauCeti.ADLV

open Module Submodule

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {h : ℕ} [NeZero h]

/-! ### The vectors `e_c` -/

/-- The residue of `c` modulo `h`, as an element of `Fin h`, has value `c % h`. -/
private theorem coe_ofNat_toNat_emod (c : ℤ) :
    (((Fin.ofNat h (c % h).toNat : Fin h) : ℕ) : ℤ) = c % h := by
  have hh : (0 : ℤ) < h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h)
  have h0 := Int.emod_nonneg c hh.ne'
  have h1 := Int.emod_lt_of_pos c hh
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg h0]

/-- Every integer is `h q + j` for some `q` and some `j < h`. -/
private theorem exists_mul_add_eq (c : ℤ) : ∃ (j : Fin h) (q : ℤ), h * q + j = c :=
  ⟨Fin.ofNat h (c % h).toNat, c / h, by rw [coe_ofNat_toNat_emod]; exact Int.mul_ediv_add_emod c h⟩

variable (h) in
/-- The vector `e_c = ϖ ^ ⌊c / h⌋ e_{c mod h}` of `K^h` ([Vie06, §2]). It extends the standard
basis `e_0, …, e_{h-1}` to all integers `c` so that `e_{c + h} = ϖ e_c`. -/
noncomputable def indexVector (ϖ : K) (c : ℤ) : Fin h → K :=
  Pi.single (Fin.ofNat h (c % h).toNat) (ϖ ^ (c / (h : ℤ)))

/-- `e_{h q + j} = ϖ ^ q e_j` for `j < h`. -/
theorem indexVector_mul_add (ϖ : K) (q : ℤ) (j : Fin h) :
    indexVector h ϖ (h * q + j) = Pi.single j (ϖ ^ q) := by
  have hh : (h : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne h
  have hj : ((j : ℕ) : ℤ) < h := by exact_mod_cast j.isLt
  have h1 : ((h : ℤ) * q + j) % h = j := by
    rw [add_comm, mul_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hj]
  have h2 : ((h : ℤ) * q + j) / h = q := by
    rw [add_comm, mul_comm, Int.add_mul_ediv_right _ _ hh,
      Int.ediv_eq_zero_of_lt (by positivity) hj, zero_add]
  have hfin : (Fin.ofNat h (((h : ℤ) * q + j) % h).toNat : Fin h) = j :=
    Fin.ext (by exact_mod_cast (coe_ofNat_toNat_emod _).trans h1)
  rw [indexVector, hfin, h2]

/-- `e_{c + h n} = ϖ ^ n e_c`. -/
theorem indexVector_add_mul {ϖ : K} (hϖ : ϖ ≠ 0) (c n : ℤ) :
    indexVector h ϖ (c + h * n) = ϖ ^ n • indexVector h ϖ c := by
  obtain ⟨j, q, rfl⟩ := exists_mul_add_eq (h := h) c
  rw [show (h : ℤ) * q + j + h * n = h * (q + n) + j by ring, indexVector_mul_add,
    indexVector_mul_add, zpow_add₀ hϖ, ← Pi.single_smul, smul_eq_mul, mul_comm]

/-- The vector `e_c` has leading index `c`. -/
@[simp]
theorem leadingIndex_indexVector {ϖ : K} (hϖ : v ϖ = 1) (c : ℤ) :
    leadingIndex v (indexVector h ϖ c) = c := by
  rw [indexVector, leadingIndex_single, AddValuation.map_zpow_of_map_eq_one hϖ, WithTop.map_coe,
    WithTop.coe_inj, coe_ofNat_toNat_emod, Int.mul_ediv_add_emod]

/-- `b σ (e_c) = (σ(ϖ) / ϖ) ^ ⌊c / h⌋ e_{c + m}`. -/
theorem superbasicFrobenius_indexVector (ϖ : K) (m : ℕ) (σ : K →+* K) (c : ℤ) :
    superbasicFrobenius m σ ϖ (indexVector h ϖ c) =
      (σ ϖ / ϖ) ^ (c / (h : ℤ)) • indexVector h ϖ (c + m) := by
  have hh : (h : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne h
  obtain ⟨j, q, rfl⟩ := exists_mul_add_eq (h := h) c
  have hjm : (h : ℤ) * q + j + m =
      h * (q + (((j : ℕ) + m) / h : ℕ)) + ((j + Fin.ofNat h m : Fin h) : ℕ) := by
    have h3 : ((j + Fin.ofNat h m : Fin h) : ℕ) = ((j : ℕ) + m) % h := by
      simp [Fin.val_add]
    have := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod ((j : ℕ) + m) h)
    rw [h3]
    push_cast at this ⊢
    linear_combination -this
  have hq : ((h : ℤ) * q + j) / h = q := by
    have hj : ((j : ℕ) : ℤ) < h := by exact_mod_cast j.isLt
    rw [add_comm, mul_comm, Int.add_mul_ediv_right _ _ hh, Int.ediv_eq_zero_of_lt
      (by positivity) hj, zero_add]
  rw [hq, indexVector_mul_add, superbasicFrobenius_single, hjm, indexVector_mul_add,
    ← Pi.single_smul]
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

/-- The vector `e_a` lies in `M_A` for `a ∈ A`. -/
theorem indexVector_mem_monomialLattice {a : ℤ} (ha : a ∈ A) :
    indexVector h ϖ a ∈ monomialLattice v h ϖ A :=
  subset_span ⟨a, ha, rfl⟩

omit [NeZero h] in
/-- For `A` stable under adding `h`, an integer congruent to an element of `A` and larger lies in
`A`. -/
private theorem mul_add_mem_of_le (hA : ∀ a ∈ A, a + (h : ℤ) ∈ A) {j n n' : ℤ}
    (hn : (h : ℤ) * n + j ∈ A) (hnn' : n ≤ n') : (h : ℤ) * n' + j ∈ A := by
  obtain ⟨t, rfl⟩ := Int.exists_add_of_le hnn'
  induction t with
  | zero => simpa using hn
  | succ t ih =>
    convert hA _ (ih (by omega)) using 1
    push_cast
    ring

omit [NeZero h] in
/-- For `A` stable under adding `h`: if `h n' + j ∈ A` for `n' = v(y)`, then `h n + j ∈ A` for every
`n ≥ v(y)`. -/
private theorem mul_add_mem_of_valuation_le (hA : ∀ a ∈ A, a + (h : ℤ) ∈ A) {j : ℤ} {y : K}
    (hy : ∀ n' : ℤ, v y = n' → (h : ℤ) * n' + j ∈ A) {n : ℤ} (hle : v y ≤ n) :
    (h : ℤ) * n + j ∈ A := by
  obtain ⟨n', hn'⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  exact mul_add_mem_of_le hA (hy n' hn'.symm) (WithTop.coe_le_coe.mp (hn' ▸ hle))

/-- **Membership in a monomial lattice.** For `A` stable under adding `h`, a vector `x` lies in
`M_A` exactly when `h v(x_j) + j ∈ A` for every coordinate `x_j ≠ 0`. -/
theorem mem_monomialLattice_iff (hϖ : v ϖ = 1) (hA : ∀ a ∈ A, a + (h : ℤ) ∈ A)
    {x : Fin h → K} :
    x ∈ monomialLattice v h ϖ A ↔ ∀ (j : Fin h) (n : ℤ), v (x j) = n → (h : ℤ) * n + j ∈ A := by
  have hϖ0 := AddValuation.ne_zero_of_map_eq_one hϖ
  constructor
  · intro hx
    induction hx using span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      intro j n hn
      obtain ⟨i, q, rfl⟩ := exists_mul_add_eq (h := h) a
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
  let r : Fin h → Fin h := fun i => Fin.ofNat h (d i % h).toNat
  have hr : Function.Injective r := fun i j hij => hd <| by
    change d i % h = d j % h
    rw [← coe_ofNat_toNat_emod (d i), ← coe_ofNat_toNat_emod (d j)]
    exact congrArg (fun k : Fin h => ((k : ℕ) : ℤ)) hij
  let er := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
  refine ⟨((Pi.basisFun K (Fin h)).reindex er.symm).unitsSMul
    fun i => Units.mk0 (ϖ ^ (d i / (h : ℤ))) (zpow_ne_zero _ hϖ), fun i => ?_⟩
  rw [Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply,
    Pi.basisFun_apply, Units.smul_def, Units.val_mk0, indexVector, ← Pi.single_smul, smul_eq_mul,
    mul_one]

omit [NeZero h] in
/-- Rescaling the generators by elements of valuation zero does not change the span. -/
private theorem span_range_smul_of_map_eq_zero {ι : Type*} {w : ι → K} (hw : ∀ i, v (w i) = 0)
    (f : ι → Fin h → K) :
    span (AddValuation.toValuation v).integer (Set.range fun i => w i • f i) =
      span (AddValuation.toValuation v).integer (Set.range f) :=
  le_antisymm
    (span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      exact (AddValuation.smul_mem_iff_of_map_eq_zero (hw i)).mpr (subset_span ⟨i, rfl⟩))
    (span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      exact (AddValuation.smul_mem_iff_of_map_eq_zero (hw i)).mp (subset_span ⟨i, rfl⟩))

variable {m : ℕ} {σ : K →+* K}

omit [NeZero h] in
/-- For `σ` preserving `v` and `ϖ ≠ 0`, the powers of `σ(ϖ) / ϖ` have valuation zero. -/
private theorem valuation_div_zpow (hσ : ∀ c, v (σ c) = v c) (hϖ : ϖ ≠ 0) (k : ℤ) :
    v ((σ ϖ / ϖ) ^ k) = 0 := by
  rw [AddValuation.map_zpow, AddValuation.map_div, hσ, sub_eq_add_neg,
    LinearOrderedAddCommGroupWithTop.add_neg_cancel_of_ne_top (v.ne_top_iff.mpr hϖ), smul_zero]

/-- **Stability under the superbasic Frobenius.** Let `σ` preserve `v` and let `ϖ ≠ 0`. If `A` is
stable under adding `m`, then `M_A` is stable under `b σ`, as `b σ (e_a)` is a unit multiple of
`e_{a + m}`. -/
theorem superbasicFrobenius_mem_monomialLattice (hσ : ∀ c, v (σ c) = v c) (hϖ0 : ϖ ≠ 0)
    (hA : ∀ a ∈ A, a + (m : ℤ) ∈ A) {x : Fin h → K} (hx : x ∈ monomialLattice v h ϖ A) :
    superbasicFrobenius m σ ϖ x ∈ monomialLattice v h ϖ A := by
  induction hx using span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    rw [superbasicFrobenius_indexVector]
    exact AddValuation.smul_mem_of_nonneg (valuation_div_zpow hσ hϖ0 _).ge
      (indexVector_mem_monomialLattice (hA a ha))
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul c y _ hy =>
    rw [Subring.smul_def, LinearMap.map_smulₛₗ]
    refine AddValuation.smul_mem_of_nonneg ?_ hy
    rw [hσ]
    exact (AddValuation.mem_integer_toValuation_iff v).mp c.property

/-- **The Hodge type of a monomial lattice** ([Vie06, §4]). Let `σ` preserve `v`, let `ϖ ≠ 0` have
nonnegative valuation and let `m` be coprime to `h`. For a semi-module `A` with cycle
`b_0, …, b_{h-1}` and type `μ`, the vectors `u_i = e_{b_i}` span `M_A` and `b σ (u_i) = ϖ ^ μ_i e_i`
with `e_i` a unit multiple of `u_{i+1}`, so `M_A` has Hodge type `μ` for the superbasic
Frobenius. -/
theorem hasHodgeType_monomialLattice (hσ : ∀ c, v (σ c) = v c) (hϖ0 : ϖ ≠ 0) (hϖ : 0 ≤ v ϖ)
    (hA : IsSemiModule m h A) (hmh : m.Coprime h) :
    HasHodgeType v (superbasicFrobenius m σ ϖ) ϖ (semiModuleType m h A)
      (monomialLattice v h ϖ A) := by
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hper := semiModuleCycle_periodic hA.nonempty hA.bddBelow hA.add_m_mem (h := h)
  obtain ⟨u, hu⟩ := exists_basis_indexVector hϖ0 (d := fun i : Fin h => semiModuleCycle m h A i)
    fun i j hij => Fin.ext (eq_of_semiModuleCycle_modEq hmh i.isLt j.isLt hij)
  -- The vectors `u_i = e_{b_i}` span `M_A`, as every element of `A` is some `b_i + n h`.
  have hspan : span _ (Set.range u) = monomialLattice v h ϖ A := by
    refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      rw [hu]
      exact indexVector_mem_monomialLattice
        (semiModuleCycle_mem hA.nonempty hA.bddBelow hA.add_m_mem i)
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨⟨i, n⟩, -, rfl⟩ := (hA.bijOn_semiModuleCycle_add_mul hh hmh).surjOn ha
      dsimp only
      rw [mul_comm, indexVector_add_mul hϖ0, ← hu]
      refine AddValuation.smul_mem_of_nonneg ?_ (subset_span ⟨i, rfl⟩)
      rw [zpow_natCast, v.map_pow]
      exact nsmul_nonneg hϖ n
  have hw (i : Fin h) := valuation_div_zpow hσ hϖ0 (semiModuleCycle m h A i / (h : ℤ))
  let w : Fin h → Kˣ := fun i =>
    Units.mk0 _ (v.ne_top_iff.mp ((hw i).trans_ne WithTop.zero_ne_top))
  refine hasHodgeType_iff.mpr ⟨u, (u.reindex (finRotate h).symm).unitsSMul w, hspan, ?_,
    fun i => ?_⟩
  · rw [← hspan, ← Basis.range_reindex u (finRotate h).symm, ←
      span_range_smul_of_map_eq_zero hw (u.reindex (finRotate h).symm)]
    congr 2
    ext1 i
    rw [Basis.unitsSMul_apply]
    rfl
  · have hnext : semiModuleCycle m h A (finRotate h i : ℕ) =
        semiModuleCycle m h A ((i : ℕ) + 1) := by
      rw [← hper.map_mod_nat (i + 1), finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    have hcyc : semiModuleCycle m h A i + m =
        semiModuleCycle m h A ((i : ℕ) + 1) + h * (semiModuleType m h A i : ℤ) := by
      rw [semiModuleCycle_succ, semiModuleType_apply]
      ring
    rw [Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_symm, hu, hu,
      superbasicFrobenius_indexVector, hcyc, indexVector_add_mul hϖ0, zpow_natCast, hnext,
      smul_comm]
    rfl

/-- **The function `φ` of a monomial lattice** ([Vie06, §4]). Let `σ` preserve `v`. On a
semi-module `A`, Viehmann's function `φ_{M_A}` is the jump of `A`: for
`n = semiModuleJump m h A a`, the element `ϖ⁻ⁿ b σ (e_a)` is a unit multiple of
`e_{a + m - n h} ∈ M_A`. -/
theorem frobeniusDivisibility_monomialLattice (hσ : ∀ c, v (σ c) = v c) (hϖ : v ϖ = 1)
    (hA : IsSemiModule m h A) {a : ℤ} (ha : a ∈ A) :
    frobeniusDivisibility v m σ ϖ (monomialLattice v h ϖ A) a = semiModuleJump m h A a := by
  have hϖ0 := AddValuation.ne_zero_of_map_eq_one hϖ
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hL := leadingIndices_monomialLattice (v := v) hϖ hA.add_h_mem
  have hbdd : BddBelow (leadingIndices v (monomialLattice v h ϖ A : Set (Fin h → K))) :=
    hL.symm ▸ hA.bddBelow
  refine le_antisymm ((frobeniusDivisibility_le_semiModuleJump hσ hϖ hbdd a).trans_eq
    (by rw [hL])) <|
    (coe_le_frobeniusDivisibility_iff hσ hϖ hbdd fun _ =>
      superbasicFrobenius_mem_monomialLattice hσ hϖ0 hA.add_m_mem).mpr
      ⟨indexVector h ϖ a, indexVector_mem_monomialLattice ha, leadingIndex_indexVector hϖ a, ?_⟩
  set n := semiModuleJump m h A a
  have hmem : a + m - n * h ∈ A := (add_sub_mul_mem_iff_le_semiModuleJump hh hA.bddBelow
    hA.add_h_mem (hA.add_m_mem a ha) n).mpr le_rfl
  rw [superbasicFrobenius_indexVector, smul_comm,
    show a + m = a + m - n * h + h * (n : ℤ) by ring, indexVector_add_mul hϖ0,
    zpow_natCast, inv_smul_smul₀ (pow_ne_zero _ hϖ0)]
  exact AddValuation.smul_mem_of_nonneg (valuation_div_zpow hσ hϖ0 _).ge
    (indexVector_mem_monomialLattice hmem)

end TauCeti.ADLV
