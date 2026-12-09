/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Second
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Data.Int.Log
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar

/-!
# Reduction theory for `GL_n` over the adeles

Let `K` be a number field of degree `d = [K : ℚ]`, `ι` a finite type and, for `x ∈ ℤ^ι`, let
`D(x) = diag(2_∞ ^ x i)` (`TauCeti.diagGL` of the powers of `TauCeti.GlobalNumberFields.twoInf`),
the diagonal matrix with entries `2 ^ x i` at the infinite places and `1` at the finite places.
There are a compact set `M ⊆ GL_ι(𝔸_K)` and an integer `c` such that every `y ∈ GL_ι(𝔸_K)` has a
*profile* `x ∈ ℤ^ι` and a rational basis `Y ∈ GL_ι(K)` with `y⁻¹ Y D(x)⁻¹ ∈ M`, and
`∑ i, x i ≤ c` whenever `|det y|_𝔸 ≥ 1`
(`Matrix.GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem`).

The basis is the dyadic form of Minkowski's second theorem over the adeles
(`Matrix.GeneralLinearGroup.exists_frameLength_le_two_zpow`): the columns of `Y` lie in
`Kⁿ ∩ y_f Ôⁿ` and the `j`-th has length at most `2 ^ x j`, so every entry of `y⁻¹ Y D(x)⁻¹` has
absolute value at most `1` at the infinite places and is integral at the finite places, while
`|det y|_𝔸 · (2 ^ d) ^ ∑ j, x j` is bounded. By the product formula the idele norm of
`det (y⁻¹ Y D(x)⁻¹)` is then bounded below. The set `M` of invertible matrices with entries in a
compact set of adeles and determinant of idele norm at least a positive constant is compact
(`Matrix.GeneralLinearGroup.isCompact_setOf_mem_and_le_ideleNorm_det`): the inverse is the
adjugate divided by the determinant, and the determinants range over a compact set of ideles
(`TauCeti.GlobalNumberFields.isCompact_setOf_mem_and_le_ideleNorm`). The last fact is Minkowski's
first theorem in rank one: for `a` in a compact set `C` of adeles with `|a|_𝔸 ≥ c > 0`, some fixed
power `2_∞ ^ N` makes `a 2_∞ ^ N b` a nonzero element `ξ ∈ K` for some `b` in the unit box, and
`ξ` ranges over the finite set of elements of `K` in the compact set `C · 2_∞ ^ N · box`, so
`a⁻¹ = 2_∞ ^ N b ξ⁻¹` ranges over a compact set.

## Main results

* `TauCeti.GlobalNumberFields.coe_ideleNorm_twoInf_zpow`: `|2_∞ ^ k|_𝔸 = (2 ^ d) ^ k`.
* `TauCeti.GlobalNumberFields.isCompact_closedAdeleBox`: the adeles with absolute value at most
  `r` at the infinite places and integral at the finite places form a compact set.
* `TauCeti.GlobalNumberFields.isCompact_setOf_mem_and_le_ideleNorm`: the ideles in a compact set
  of adeles with idele norm at least `c > 0` form a compact set.
* `Matrix.GeneralLinearGroup.isCompact_setOf_mem_and_le_ideleNorm_det`: the same for invertible
  adelic matrices and the idele norm of the determinant.
* `Matrix.GeneralLinearGroup.exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem`:
  reduction theory by dyadic profiles.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5 (reduction theory of adele groups).
* Ported from `New.Core.exists_mul_twoAtInfinity_pow_mul_eq_toAdele`,
  `New.Core.isCompact_setOf_le_ideleAbs`, `New.Core.isCompact_setOf_le_ideleAbs_det` and
  `New.Core.exists_isCompact_profileBases` in `src/Lib/Adelic/Reduction/FiniteVolume.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean), stated there for CM fields over the ring
  `ℂ ^ f × 𝔸_f`. Here they hold for every number field, over `𝔸_K`, with the reduced basis of
  `Matrix.GeneralLinearGroup.exists_frameLength_le_two_zpow`.
-/

public section

noncomputable section

open IsDedekindDomain Module NumberField Matrix Set
open scoped NumberField.AdeleRing NNReal Pointwise

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The integral powers of `2_∞` have idele norm `|2_∞ ^ k|_𝔸 = (2 ^ [K : ℚ]) ^ k`. -/
theorem coe_ideleNorm_twoInf_zpow (k : ℤ) :
    ((ideleNorm (twoInf K ^ k) : ℝ≥0) : ℝ) = ((2 : ℝ) ^ finrank ℚ K) ^ k := by
  have h1 : ((ideleNorm (twoInf K) : ℝ≥0) : ℝ) = (2 : ℝ) ^ finrank ℚ K := by
    have h2 : Algebra.norm ℚ (2 : K) = 2 ^ finrank ℚ K := by
      simpa using Algebra.norm_natCast (S := K) ℚ 2
    rw [← mixedEmbedding_norm_eq_ideleNorm (by rw [toFiniteIdele_twoInf]; exact one_mem _),
      coe_twoInf, ← map_ofNat (algebraMap K (InfiniteAdeleRing K)) 2,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, mixedEmbedding.norm_eq_norm, h2]
    norm_num
  rw [map_zpow, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, h1]

variable (K) in
/-- The *closed box of radius `r`* of adeles: absolute value at most `r` at every infinite place,
and integral at every finite place. It contains the open box `adeleBox K r`. -/
def closedAdeleBox (r : ℝ≥0) : Set 𝔸[K] :=
  {a | (∀ w, ‖a.1 w‖ ≤ r) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}

/-- An adele lies in the closed box of radius `r` exactly when its components at the infinite
places have absolute value at most `r` and its finite part is integral. -/
theorem mem_closedAdeleBox {r : ℝ≥0} {a : 𝔸[K]} :
    a ∈ closedAdeleBox K r ↔
      (∀ w, ‖a.1 w‖ ≤ r) ∧ a.2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K :=
  Iff.rfl

/-- The open box of radius `r` lies in the closed box of radius `r`. -/
theorem adeleBox_subset_closedAdeleBox (r : ℝ≥0) : adeleBox K r ⊆ closedAdeleBox K r :=
  fun _ ha ↦ ⟨fun w ↦ ((mem_adeleBox.1 ha).1 w).le, (mem_adeleBox.1 ha).2⟩

variable (K) in
/-- The closed box of radius `r` of adeles is compact. -/
theorem isCompact_closedAdeleBox (r : ℝ≥0) : IsCompact (closedAdeleBox K r) := by
  have hball (w : InfinitePlace K) : IsCompact (Metric.closedBall (0 : w.Completion) r) :=
    haveI := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace w.Completion
    isCompact_closedBall 0 r
  have hset : closedAdeleBox K r =
      ((univ.pi fun w : InfinitePlace K ↦ Metric.closedBall (0 : w.Completion) r :
        Set (InfiniteAdeleRing K)) ×ˢ (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])) := by
    -- membership in the product is membership of the two components
    ext a
    refine and_congr ?_ Iff.rfl
    simp
  rw [hset]
  exact (isCompact_univ_pi hball).prod FiniteAdeleRing.isCompact_integralAdeles

/-- **Ideles in a compact set of adeles with norm bounded below form a compact set.** For a
compact set `C` of adeles of a number field and `c > 0`, the ideles `a ∈ C` with `|a|_𝔸 ≥ c` form
a compact subset of the idele group. -/
theorem isCompact_setOf_mem_and_le_ideleNorm {C : Set 𝔸[K]} (hC : IsCompact C) {c : ℝ}
    (hc : 0 < c) :
    IsCompact {a : 𝔸[K]ˣ | (a : 𝔸[K]) ∈ C ∧ c ≤ ((ideleNorm a : ℝ≥0) : ℝ)} := by
  set B := closedAdeleBox K 1
  set d := finrank ℚ K
  -- a power `t = 2_∞ ^ N` scales the norm of every such `a` above the bound of Minkowski's
  -- first theorem in rank one
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 ^ Fintype.card (InfinitePlace K) * √|(discr K : ℝ)|) / c <
      ((2 : ℝ) ^ d) ^ N :=
    pow_unbounded_of_one_lt _ (one_lt_pow₀ one_lt_two finrank_pos.ne')
  set t : 𝔸[K]ˣ := twoInf K ^ (N : ℤ)
  have hB : IsCompact B := isCompact_closedAdeleBox K 1
  -- the elements `ξ = a t b` of `K` with `a ∈ C`, `b ∈ B` form a finite set `F`
  have hF := finite_preimage_algebraMap_of_isCompact
    ((hC.image (f := fun a ↦ a * (t : 𝔸[K])) (by fun_prop)).mul hB)
  -- so the inverses `a⁻¹ = t b ξ⁻¹` lie in a compact set
  have hinv : IsCompact ((fun b ↦ MulOpposite.op ((t : 𝔸[K]) * b)) ''
      (B * (fun ξ ↦ algebraMap K 𝔸[K] ξ⁻¹) '' (algebraMap K 𝔸[K] ⁻¹'
        ((fun a ↦ a * (t : 𝔸[K])) '' C * B)))) :=
    (hB.mul (hF.image _).isCompact).image (by fun_prop)
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage (hC.prod hinv)).of_isClosed_subset
    ((hC.isClosed.preimage Units.continuous_val).inter (isClosed_le continuous_const
      (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleNorm)))) ?_
  rintro a ⟨ha, hca⟩
  -- Minkowski's first theorem for the `1 × 1` matrix `a t` gives `b ∈ B` and `0 ≠ ξ ∈ K`
  -- with `a t b = ξ`
  have hnorm : ((ideleNorm (GeneralLinearGroup.det (diagGL fun _ : Unit ↦ a * t)) : ℝ≥0) : ℝ) =
      ((ideleNorm a : ℝ≥0) : ℝ) * ((2 : ℝ) ^ d) ^ N := by
    rw [det_diagGL, Fintype.prod_unique, map_mul, Units.val_mul, NNReal.coe_mul,
      coe_ideleNorm_twoInf_zpow, zpow_natCast]
  obtain ⟨ξ, hξ0, hξ⟩ := Matrix.GeneralLinearGroup.exists_ne_zero_inv_mulVec_mem
    (diagGL fun _ : Unit ↦ a * t) (by
      rw [← NNReal.coe_lt_coe, hnorm, Fintype.card_unit, pow_one, NNReal.coe_mul,
        NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
      calc _ = c * ((2 ^ Fintype.card (InfinitePlace K) * √|(discr K : ℝ)|) / c) := by
            field_simp
        _ < c * ((2 : ℝ) ^ d) ^ N := by gcongr
        _ ≤ _ := by gcongr)
  set b : 𝔸[K] := (((a * t)⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) * algebraMap K 𝔸[K] (ξ ())
  have hb : b ∈ B := by
    have h : _ ∈ adeleBox K 1 := hξ () (mem_univ _)
    rw [← map_inv, diagGL_coe, mulVec_diagonal, Function.comp_apply] at h
    exact adeleBox_subset_closedAdeleBox 1 h
  have hξ0' : ξ () ≠ 0 := fun h ↦ hξ0 (funext fun u ↦ by rwa [Subsingleton.elim u ()])
  have hab : (a : 𝔸[K]) * t * b = algebraMap K 𝔸[K] (ξ ()) := by
    rw [← Units.val_mul, Units.mul_inv_cancel_left]
  have hinv : ((a⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) = t * (b * algebraMap K 𝔸[K] (ξ ())⁻¹) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [← mul_assoc, ← mul_assoc, hab, ← map_mul, mul_inv_cancel₀ hξ0', map_one])
  refine ⟨ha, b * algebraMap K 𝔸[K] (ξ ())⁻¹,
    mul_mem_mul hb (mem_image_of_mem _ ?_), congrArg MulOpposite.op hinv.symm⟩
  exact ⟨_, mem_image_of_mem _ ha, b, hb, hab⟩

end TauCeti.GlobalNumberFields

namespace Matrix.GeneralLinearGroup

open TauCeti TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Invertible adelic matrices in a compact set with determinant bounded below form a compact
set.** For a compact set `M` of `ι × ι` matrices over the adeles of a number field and `c > 0`,
the invertible matrices `A ∈ M` with `|det A|_𝔸 ≥ c` form a compact subset of `GL_ι(𝔸_K)`. -/
theorem isCompact_setOf_mem_and_le_ideleNorm_det {M : Set (Matrix ι ι 𝔸[K])} (hM : IsCompact M)
    {c : ℝ} (hc : 0 < c) :
    IsCompact {A : GL ι 𝔸[K] | (A : Matrix ι ι 𝔸[K]) ∈ M ∧
      c ≤ ((ideleNorm (det A) : ℝ≥0) : ℝ)} := by
  -- the determinants form a compact set of ideles, and `A⁻¹` is `(det A)⁻¹ • adjugate A`
  have hdet := isCompact_setOf_mem_and_le_ideleNorm (hM.image (f := Matrix.det) (by fun_prop)) hc
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((hM.prod hdet).image (f := fun p : Matrix ι ι 𝔸[K] × 𝔸[K]ˣ ↦
      (p.1, MulOpposite.op (((p.2⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) • p.1.adjugate)))
        (by fun_prop))).of_isClosed_subset
    ((hM.isClosed.preimage Units.continuous_val).inter (isClosed_le continuous_const
      (NNReal.continuous_coe.comp (Units.continuous_val.comp
        (continuous_ideleNorm.comp GeneralLinearGroup.continuous_det))))) ?_
  rintro A ⟨hA, hcA⟩
  have hinv : ((A⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) =
      (((det A)⁻¹ : 𝔸[K]ˣ) : 𝔸[K]) • (A : Matrix ι ι 𝔸[K]).adjugate := by
    rw [coe_units_inv, inv_def, ← val_det_apply, Ring.inverse_unit]
  exact ⟨(A, det A), ⟨hA, ⟨_, hA, (val_det_apply A).symm⟩, hcA⟩,
    Prod.ext rfl (congrArg MulOpposite.op hinv.symm)⟩

/-- **Reduction theory for `GL_n` over the adeles, by dyadic profiles.** For a number field `K`
and a finite type `ι`, there are a compact set `M ⊆ GL_ι(𝔸_K)` and an integer `c` such that every
`y ∈ GL_ι(𝔸_K)` has a profile `x ∈ ℤ^ι` and a rational basis `Y ∈ GL_ι(K)` with
`y⁻¹ Y D(x)⁻¹ ∈ M`, where `D(x)` is the diagonal matrix with entries `2_∞ ^ x i`; moreover
`∑ i, x i ≤ c` whenever `|det y|_𝔸 ≥ 1`. -/
theorem exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem :
    ∃ (M : Set (GL ι 𝔸[K])) (c : ℤ), IsCompact M ∧
      ∀ y : GL ι 𝔸[K], ∃ (x : ι → ℤ) (Y : GL ι K),
        y⁻¹ * map (algebraMap K 𝔸[K]) Y * (diagGL fun i ↦ twoInf K ^ x i)⁻¹ ∈ M ∧
          (1 ≤ ((ideleNorm (det y) : ℝ≥0) : ℝ) → ∑ i, x i ≤ c) := by
  set d := finrank ℚ K
  set C : ℝ := max ((2 * √(Fintype.card (InfinitePlace K) * Fintype.card ι)) ^
    (d * Fintype.card ι) * √|(NumberField.discr K : ℝ)| ^ Fintype.card ι) 1
  have hC : 0 < C := lt_max_of_lt_right one_pos
  refine ⟨{A | (A : Matrix ι ι 𝔸[K]) ∈ (closedAdeleBox K 1).matrix ∧
      C⁻¹ ≤ ((ideleNorm (det A) : ℝ≥0) : ℝ)}, Int.log (2 ^ d) C,
    isCompact_setOf_mem_and_le_ideleNorm_det (isCompact_closedAdeleBox K 1).matrix (inv_pos.2 hC),
    fun y ↦ ?_⟩
  obtain ⟨Y, x, hcol, hlen, hvol⟩ := exists_frameLength_le_two_zpow y
  replace hvol := hvol.trans (le_max_left _ 1)
  have hy : 0 < ((ideleNorm (det y) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))
  refine ⟨x, Y, ⟨fun i j ↦ ?_, ?_⟩, fun h1 ↦ ?_⟩
  · -- the `(i, j)` entry is the `i`-th coordinate of `y⁻¹ Y_j`, scaled by `2_∞ ^ (-x j)`
    have hentry : ((y⁻¹ * map (algebraMap K 𝔸[K]) Y * (diagGL fun i ↦ twoInf K ^ x i)⁻¹ :
        GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) i j =
        ((twoInf K ^ (-x j) : 𝔸[K]ˣ) : 𝔸[K]) *
          ((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ (Y : Matrix ι ι K).col j)) i := by
      rw [Units.val_mul, Units.val_mul, ← map_inv, diagGL_coe, mul_diagonal, Pi.inv_apply,
        ← _root_.zpow_neg, mul_comm]
      simp [Matrix.mul_apply, mulVec, dotProduct, map_apply]
    rw [hentry]
    refine ⟨fun w ↦ ?_, ?_⟩
    · rw [norm_fst_twoInf_zpow_mul_apply, _root_.zpow_neg, inv_mul_le_iff₀ (by positivity),
        NNReal.coe_one, mul_one]
      exact (norm_apply_le_frameLength y _ i w).trans (hlen j)
    · rw [snd_twoInf_zpow_mul]
      exact (mem_frameLattice_map_snd_iff y).1 (hcol j) i
  · -- by the product formula, `|det (y⁻¹ Y D(x)⁻¹)|_𝔸 = (|det y|_𝔸 · (2 ^ d) ^ ∑ j, x j)⁻¹`
    have hY : ideleNorm (det (map (algebraMap K 𝔸[K]) Y)) = 1 := by
      rw [GeneralLinearGroup.map_det]
      exact ideleNorm_unitEmbedding (det Y)
    have hdet : ((ideleNorm (det (y⁻¹ * map (algebraMap K 𝔸[K]) Y *
        (diagGL fun i ↦ twoInf K ^ x i)⁻¹)) : ℝ≥0) : ℝ) =
        (((ideleNorm (det y) : ℝ≥0) : ℝ) * ((2 : ℝ) ^ d) ^ ∑ j, x j)⁻¹ := by
      rw [map_mul, map_mul, map_inv, map_inv, det_diagGL, Finset.prod_zpow_eq_zpow_sum, map_mul,
        map_mul, hY, mul_one, map_inv, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_inv_eq_inv_val, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_inv,
        coe_ideleNorm_twoInf_zpow, mul_inv]
    rw [hdet]
    exact inv_anti₀ (by positivity) hvol
  · have h2 : ((2 ^ d : ℕ) : ℝ) ^ ∑ j, x j ≤ C := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact hvol.trans' (le_mul_of_one_le_left (by positivity) h1)
    exact (Int.zpow_le_iff_le_log (Nat.one_lt_two_pow finrank_pos.ne') hC).1 h2

end Matrix.GeneralLinearGroup
