/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Module.Equiv.Basic
public import TauCeti.NumberTheory.NumericalSemigroup.SemiModule
public import TauCeti.RingTheory.Isocrystal.StandardBlock
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Order.Monoid.Unbundled.WithTop
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Leading indices of lattices for the superbasic shift

In the periodic basis `e_(i+h) = π • e_i`, the leading index of a vector `x` is the
least `i + h * v(x i)`, with `v π = 1`. We use indices starting at zero. The shift by one
is the linear standard block of exponent one. The superbasic operator applies the field
Frobenius **once** and then shifts by `m` places.

For a nonzero submodule stable under this operator, `Submodule.isSemiModule_leadingIndices`
gives Viehmann's semi-module of leading indices provided they are bounded below.
`Submodule.FG.bddBelow_leadingIndices` supplies this bound for finitely generated submodules
over integral scalars.
The stability hypothesis is the lattice inclusion for nonnegative Hodge entries. Neither
coprimality nor a choice of determinant component is needed for this construction.

For a Frobenius-stable submodule with leading indices bounded below, `Submodule.superbasicPhi`
gives the greatest Frobenius divisibility attained at each leading index and is `⊥` elsewhere.
Without the lower bound, unbounded divisibility also gives `⊥`. We prove growth under
translation by `h` when `σ` fixes `π`, and an upper bound by `semiModuleJump`: a vector of
a given leading index need not realize the combinatorially largest possible divisibility.

## References

* E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*, §§2–4,
  especially the construction of the extended semi-module of a lattice in §4.
-/

public section

open TauCeti

variable {L : Type*} {h m : ℕ}

namespace AddValuation

section

variable [Ring L] (v : AddValuation L (WithTop ℤ))

/-- The least weighted coordinate index of `x`, or `⊤` if every coordinate has valuation `⊤`. -/
def leadingIndex (x : Fin h → L) : WithTop ℤ :=
  Finset.univ.inf fun i : Fin h => h • v (x i) + (i.val : WithTop ℤ)

theorem leadingIndex_def (x : Fin h → L) :
    v.leadingIndex x = Finset.univ.inf fun i : Fin h => h • v (x i) + (i.val : WithTop ℤ) :=
  (rfl)

/-- A lower bound for the leading index is a bound on every coordinate. -/
theorem le_leadingIndex_iff {a : WithTop ℤ} {x : Fin h → L} :
    a ≤ v.leadingIndex x ↔ ∀ i, a ≤ h • v (x i) + (i.val : WithTop ℤ) := by
  simp [leadingIndex_def]

/-- Each coordinate gives an upper bound for the leading index. -/
theorem leadingIndex_le (x : Fin h → L) (i : Fin h) :
    v.leadingIndex x ≤ h • v (x i) + (i.val : WithTop ℤ) :=
  v.le_leadingIndex_iff.mp le_rfl i

/-- A finite leading index `a` is attained at the coordinate of residue `a % h`. -/
theorem exists_leadingIndex_eq {x : Fin h → L} {a : ℤ} (hx : v.leadingIndex x = a) :
    ∃ i : Fin h, (i.val : ℤ) = a % h ∧ (a : WithTop ℤ) = h • v (x i) + i.val := by
  have hle := hx.le
  rw [leadingIndex_def, Finset.inf_le_iff (WithTop.coe_lt_top a)] at hle
  obtain ⟨i, _, hi⟩ := hle
  have he := (hx.ge.trans (v.leadingIndex_le x i)).antisymm hi
  refine ⟨i, ?_, he⟩
  cases hv : v (x i) with
  | top => simp [hv, WithTop.nsmul_top_of_ne_zero i.pos.ne'] at he
  | coe b =>
    rw [hv, ← WithTop.coe_nsmul, ← WithTop.coe_natCast, ← WithTop.coe_add,
      WithTop.coe_eq_coe, nsmul_eq_mul, add_comm] at he
    rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- A vector supported at a single coordinate has that coordinate's weighted index. -/
@[simp] theorem leadingIndex_single (i : Fin h) (c : L) :
    v.leadingIndex (Pi.single i c) = h • v c + (i.val : WithTop ℤ) := by
  refine le_antisymm ?_ (v.le_leadingIndex_iff.mpr fun j => ?_)
  · simpa using v.leadingIndex_le (Pi.single i c) i
  · by_cases hj : j = i
    · simp [hj]
    · simp [Pi.single_eq_of_ne hj, WithTop.nsmul_top_of_ne_zero i.pos.ne']

@[simp] theorem leadingIndex_zero : v.leadingIndex (0 : Fin h → L) = ⊤ := by
  refine top_unique (v.le_leadingIndex_iff.mpr fun i => ?_)
  simp [WithTop.nsmul_top_of_ne_zero i.pos.ne']

/-- The leading index satisfies the ultrametric inequality. -/
theorem min_le_leadingIndex_add (x y : Fin h → L) :
    min (v.leadingIndex x) (v.leadingIndex y) ≤ v.leadingIndex (x + y) := by
  refine v.le_leadingIndex_iff.mpr fun i => ?_
  rw [Pi.add_apply]
  rcases v.map_add' (x i) (y i) with hx | hy
  · exact (min_le_left ..).trans ((v.leadingIndex_le x i).trans
      (add_le_add_left (nsmul_le_nsmul_right hx h) _))
  · exact (min_le_right ..).trans ((v.leadingIndex_le y i).trans
      (add_le_add_left (nsmul_le_nsmul_right hy h) _))

/-- Scalar multiplication translates the leading index by `h` times the valuation. -/
@[simp] theorem leadingIndex_smul (c : L) (x : Fin h → L) :
    v.leadingIndex (c • x) = v.leadingIndex x + h • v c := by
  rw [leadingIndex_def, leadingIndex_def,
    Finset.apply_inf_eq_inf_comp (· + h • v c) (fun _ _ => (min_add_add_right ..).symm)
      (WithTop.top_add _)]
  apply Finset.inf_congr rfl
  intro i _
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, v.map_mul, smul_add]
  ac_rfl

end

@[simp] theorem leadingIndex_eq_top_iff [DivisionRing L] (v : AddValuation L (WithTop ℤ))
    {x : Fin h → L} : v.leadingIndex x = ⊤ ↔ x = 0 := by
  rw [leadingIndex_def, Finset.inf_eq_top_iff, funext_iff]
  simp only [Finset.mem_univ, forall_const, Pi.zero_apply]
  refine forall_congr' fun i => ?_
  rw [WithTop.add_eq_top, or_iff_left (WithTop.natCast_ne_top _),
    WithTop.nsmul_eq_map_of_ne_zero i.pos.ne']
  simp

variable [Field L] {v : AddValuation L (WithTop ℤ)} {π : L} {σ : L ≃+* L}

/-- The wraparound factor in the standard block of exponent one makes its action a
one-step shift of leading indices. -/
theorem leadingIndex_standardBlockFrobenius (hπ : v π = 1) (hσ : ∀ c, v (σ c) = v c)
    (x : Fin h → L) :
    v.leadingIndex (standardBlockFrobenius σ π 1 h x) = v.leadingIndex x + 1 := by
  rw [leadingIndex_def, leadingIndex_def,
    Finset.apply_inf_eq_inf_comp (· + 1) (fun _ _ => (min_add_add_right ..).symm)
      (WithTop.top_add _)]
  conv_lhs => rw [← Finset.map_univ_equiv (finRotate h), Finset.inf_map]
  apply Finset.inf_congr rfl
  intro i _
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, standardBlockFrobenius_apply_finRotate,
    Fin.coe_finRotate_eq_ite, v.map_mul, hσ]
  split_ifs with hi
  · have hlast : (h : WithTop ℤ) = i.val + 1 := by exact_mod_cast hi.symm
    simp [hπ, smul_add, hlast, add_comm, add_assoc, add_left_comm]
  · simp [add_assoc]

end AddValuation

section

variable [Field L]

namespace TauCeti

/-- Viehmann's `bσ` on `L^h`: apply `σ` to the coefficients, then shift the periodic
basis by `m` places. It is superbasic for `m` coprime to `h` in the local-field setting. -/
def superbasicFrobenius (σ : L ≃+* L) (π : L) (m h : ℕ) :
    (Fin h → L) →ₛₗ[(σ : L →+* L)] (Fin h → L) :=
  letI := RingHomInvPair.of_ringEquiv σ
  letI := RingHomInvPair.of_ringEquiv_symm σ
  let shift : Module.End L (Fin h → L) := standardBlockFrobenius (RingEquiv.refl L) π 1 h
  (shift ^ m).comp (LinearEquiv.piCongrRightₛₗ fun _ : Fin h => σ.toSemilinearEquiv).toLinearMap

theorem superbasicFrobenius_apply (σ : L ≃+* L) (π : L) (m : ℕ) (x : Fin h → L) :
    superbasicFrobenius σ π m h x =
      (standardBlockFrobenius (RingEquiv.refl L) π 1 h)^[m] (σ ∘ x) := by
  let shift : Module.End L (Fin h → L) := standardBlockFrobenius (RingEquiv.refl L) π 1 h
  rw [superbasicFrobenius, LinearMap.comp_apply]
  refine Eq.trans ?_ (pow_apply_eq_iterate shift m (σ ∘ x))
  apply congrArg (shift ^ m)
  ext i
  simp

end TauCeti

variable {v : AddValuation L (WithTop ℤ)} {σ : L ≃+* L}

/-- The operator of slope `m / h` moves every finite leading index forward by `m`. -/
theorem AddValuation.leadingIndex_superbasicFrobenius {π : L} (hπ : v π = 1)
    (hσ : ∀ c, v (σ c) = v c) (m : ℕ) (x : Fin h → L) :
    v.leadingIndex (superbasicFrobenius σ π m h x) = v.leadingIndex x + m := by
  rw [superbasicFrobenius_apply]
  induction m with
  | zero => simp [leadingIndex_def, hσ]
  | succ m ih =>
    rw [Function.iterate_succ_apply', leadingIndex_standardBlockFrobenius hπ (fun _ => rfl),
      ih, Nat.cast_succ, add_assoc]

end

namespace Submodule

variable {R : Type*} [CommSemiring R] {a : ℤ}

section

variable [Ring L] [Algebra R L] {v : AddValuation L (WithTop ℤ)} {M : Submodule R (Fin h → L)}

/-- The set `A(M)` of finite leading indices of vectors of `M`. -/
def leadingIndices (M : Submodule R (Fin h → L)) (v : AddValuation L (WithTop ℤ)) : Set ℤ :=
  {a | ∃ x ∈ M, v.leadingIndex x = a}

@[simp] theorem mem_leadingIndices_iff :
    a ∈ M.leadingIndices v ↔ ∃ x ∈ M, v.leadingIndex x = a :=
  Iff.rfl

/-- A finite generating set bounds all leading indices from below when the scalars are
integral. In particular this applies to lattices over the valuation ring. -/
theorem FG.bddBelow_leadingIndices (hM : M.FG) (hR : ∀ c : R, 0 ≤ v (algebraMap R L c)) :
    BddBelow (M.leadingIndices v) := by
  obtain ⟨s, rfl⟩ := hM
  obtain ⟨b, hb⟩ := (s.finite_toSet.image fun x => (v.leadingIndex x).untopD 0).bddBelow
  refine ⟨b, ?_⟩
  rintro a ⟨x, hx, he⟩
  rw [← WithTop.coe_le_coe, ← he]
  clear he
  induction hx using span_induction with
  | mem x hx =>
    exact (WithTop.coe_le_coe.mpr (hb (Set.mem_image_of_mem _ hx))).trans (WithTop.coe_untopD_le ..)
  | zero => simp
  | add x y _ _ hx hy => exact (le_min hx hy).trans (v.min_le_leadingIndex_add x y)
  | smul c x _ hx =>
    rw [← IsScalarTower.algebraMap_smul L c x, v.leadingIndex_smul]
    exact hx.trans (le_add_of_nonneg_right (nsmul_nonneg (hR c) _))

end

/-- When `L` is a division ring, `M` has a finite leading index exactly when it is nonzero. -/
@[simp] theorem leadingIndices_nonempty_iff [DivisionRing L] [Algebra R L]
    {v : AddValuation L (WithTop ℤ)} {M : Submodule R (Fin h → L)} :
    (M.leadingIndices v).Nonempty ↔ M ≠ ⊥ := by
  constructor
  · rintro ⟨a, x, hx, he⟩ rfl
    simp [(mem_bot R).mp hx] at he
  · intro hM
    obtain ⟨x, hx, hx0⟩ := exists_mem_ne_zero_of_ne_bot hM
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (v.leadingIndex_eq_top_iff.not.mpr hx0)
    exact ⟨a, x, hx, ha.symm⟩

variable [Field L] [Algebra R L] {v : AddValuation L (WithTop ℤ)} {σ : L ≃+* L}
  {M : Submodule R (Fin h → L)}

/-- If a nonzero submodule is stable under the superbasic Frobenius and its leading
indices are bounded below, they form a semi-module for `m` and `h`. -/
theorem isSemiModule_leadingIndices {π : R} (hπ : v (algebraMap R L π) = 1)
    (hσ : ∀ c, v (σ c) = v c) (hbdd : BddBelow (M.leadingIndices v)) (hne : M ≠ ⊥)
    (hF : Set.MapsTo (superbasicFrobenius σ (algebraMap R L π) m h) M M) :
    IsSemiModule m h (M.leadingIndices v) where
  nonempty := leadingIndices_nonempty_iff.mpr hne
  bddBelow := hbdd
  add_m_mem := by
    rintro a ⟨x, hx, he⟩
    exact ⟨_, hF hx, by simp [v.leadingIndex_superbasicFrobenius hπ hσ, he]⟩
  add_h_mem := by
    rintro a ⟨x, hx, he⟩
    refine ⟨_, M.smul_mem π hx, ?_⟩
    rw [← IsScalarTower.algebraMap_smul L π x, v.leadingIndex_smul]
    simp [he, hπ]

open scoped Pointwise

/-- Viehmann's function `φ_M`. At leading index `a`, take the supremum of those `n ≥ 0`
for which some `x` of that index in `M` has `bσ(x) ∈ π^n M`. An empty or unbounded set
of such `n` gives `⊥`. If `M` is Frobenius-stable and `A(M)` is bounded below, this
supremum is attained on `A(M)`; see `coe_le_superbasicPhi_iff`. -/
noncomputable def superbasicPhi (M : Submodule R (Fin h → L)) (v : AddValuation L (WithTop ℤ))
    (σ : L ≃+* L) (π : R) (m : ℕ) (a : ℤ) : WithBot ℕ :=
  sSup ((↑) '' {n : ℕ | ∃ x ∈ M, v.leadingIndex x = a ∧
    superbasicFrobenius σ (algebraMap R L π) m h x ∈ π ^ n • M})

variable {π : R} {n : ℕ}

theorem superbasicPhi_def : M.superbasicPhi v σ π m a =
    sSup ((↑) '' {n : ℕ | ∃ x ∈ M, v.leadingIndex x = a ∧
      superbasicFrobenius σ (algebraMap R L π) m h x ∈ π ^ n • M}) := (rfl)

variable (hπ : v (algebraMap R L π) = 1) (hσ : ∀ c, v (σ c) = v c)
  (hbdd : BddBelow (M.leadingIndices v))

include hπ hσ hbdd

private theorem le_semiModuleJump_of_superbasicFrobenius_mem {x : Fin h → L}
    (hx : v.leadingIndex x = a)
    (hdiv : superbasicFrobenius σ (algebraMap R L π) m h x ∈ π ^ n • M) :
    n ≤ semiModuleJump m h (M.leadingIndices v) a := by
  obtain ⟨i, -, -⟩ := v.exists_leadingIndex_eq hx
  obtain ⟨y, hy, he⟩ := (mem_smul_pointwise_iff_exists ..).mp hdiv
  -- Compare the indices of `π^n y` and `bσ(x)` to recover the index of the quotient `y`.
  have hind := congrArg v.leadingIndex he
  rw [← IsScalarTower.algebraMap_smul L (π ^ n) y, v.leadingIndex_smul,
    v.leadingIndex_superbasicFrobenius hπ hσ, hx] at hind
  have hval : h • n • (1 : WithTop ℤ) = ↑((n : ℤ) * h) := by
    rw [← WithTop.coe_one, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul]
    simp [mul_comm]
  rw [map_pow, v.map_pow, hπ, hval] at hind
  have hmem : a + m - n * h ∈ M.leadingIndices v := by
    refine ⟨y, hy, (WithTop.add_right_inj (WithTop.coe_ne_top (a := (n : ℤ) * h))).mp ?_⟩
    rw [hind, ← WithTop.coe_add, sub_add_cancel, WithTop.coe_add, WithTop.coe_natCast]
  exact (isGreatest_semiModuleJump i.pos hbdd ⟨n, hmem⟩).2 hmem

/-- Frobenius divisibility cannot exceed the jump of the leading-index set. -/
theorem superbasicPhi_le_semiModuleJump (a : ℤ) (m : ℕ) :
    M.superbasicPhi v σ π m a ≤ (semiModuleJump m h (M.leadingIndices v) a : WithBot ℕ) := by
  rw [superbasicPhi_def]
  apply csSup_le'
  rintro _ ⟨n, ⟨x, _, hx, hd⟩, rfl⟩
  exact WithBot.coe_le_coe.mpr (le_semiModuleJump_of_superbasicFrobenius_mem hπ hσ hbdd hx hd)

/-- If `A(M)` is bounded below, the divisibilities attained at `a` form the entire initial
segment up to `φ_M(a)`. A finite value is a maximum even without a stability assumption. -/
theorem coe_le_superbasicPhi_iff : (n : WithBot ℕ) ≤ M.superbasicPhi v σ π m a ↔
    ∃ x ∈ M, v.leadingIndex x = a ∧
      superbasicFrobenius σ (algebraMap R L π) m h x ∈ π ^ n • M := by
  let S := {k : ℕ | ∃ x ∈ M, v.leadingIndex x = a ∧
    superbasicFrobenius σ (algebraMap R L π) m h x ∈ π ^ k • M}
  have hs : S.Finite := by
    apply (Set.finite_Iic (semiModuleJump m h (M.leadingIndices v) a)).subset
    rintro k ⟨x, _, hx, hd⟩
    exact le_semiModuleJump_of_superbasicFrobenius_mem hπ hσ hbdd hx hd
  have hf := hs.image ((↑) : ℕ → WithBot ℕ)
  rw [superbasicPhi_def]
  constructor
  · intro hn
    obtain hne | he := S.eq_empty_or_nonempty.symm
    · obtain ⟨k, ⟨x, hx, hi, hd⟩, hk⟩ := (hne.image _).csSup_mem hf
      rw [← hk] at hn
      exact ⟨x, hx, hi, M.pow_smul_antitone (WithBot.coe_le_coe.mp hn) hd⟩
    · have hbot : sSup (((↑) : ℕ → WithBot ℕ) '' S) = ⊥ := by simp [he]
      exact (WithBot.not_coe_le_bot n (hn.trans hbot.le)).elim
  · exact fun hn => le_csSup hf.bddAbove (Set.mem_image_of_mem _ hn)

/-- If `M` is Frobenius-stable and `A(M)` is bounded below, `φ_M` is finite exactly at
the leading indices. -/
@[simp] theorem superbasicPhi_eq_bot_iff
    (hF : Set.MapsTo (superbasicFrobenius σ (algebraMap R L π) m h) M M) :
    M.superbasicPhi v σ π m a = ⊥ ↔ a ∉ M.leadingIndices v := by
  constructor
  · rintro he ⟨x, hx, hi⟩
    have hn := (coe_le_superbasicPhi_iff (n := 0) hπ hσ hbdd).mpr
      ⟨x, hx, hi, by simpa using hF hx⟩
    simp [he] at hn
  · intro ha
    by_contra hne
    obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hne
    obtain ⟨x, hx, hi, _⟩ := (coe_le_superbasicPhi_iff hπ hσ hbdd).mp hk.le
    exact ha ⟨x, hx, hi⟩

/-- If `σ` fixes the uniformizer, then `φ_M(a) + 1 ≤ φ_M(a + h)`: Frobenius divisibility
grows by at least one under translation by `h`. -/
theorem superbasicPhi_add_one_le (hfix : σ (algebraMap R L π) = algebraMap R L π)
    (a : ℤ) (m : ℕ) :
    M.superbasicPhi v σ π m a + 1 ≤ M.superbasicPhi v σ π m (a + h) := by
  cases he : M.superbasicPhi v σ π m a with
  | bot => simp
  | coe k =>
    obtain ⟨x, hx, hi, hd⟩ := (coe_le_superbasicPhi_iff hπ hσ hbdd).mp he.ge
    apply (coe_le_superbasicPhi_iff (n := k + 1) hπ hσ hbdd).mpr
    refine ⟨π • x, M.smul_mem π hx, ?_, ?_⟩
    · rw [← IsScalarTower.algebraMap_smul L π x, v.leadingIndex_smul]
      simp [hi, hπ]
    · rw [← IsScalarTower.algebraMap_smul L π x, map_smulₛₗ, RingHom.coe_coe, hfix,
        IsScalarTower.algebraMap_smul, pow_succ', mul_smul]
      exact smul_mem_pointwise_smul _ _ _ hd

end Submodule
