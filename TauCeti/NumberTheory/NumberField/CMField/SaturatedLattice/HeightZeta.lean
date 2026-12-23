/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.SaturatedLattice.SiegelLemma
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Normed.Module.SeparatedSum
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A height zeta function of subspaces over a CM field

Let `E` be a CM field with `f` infinite places and root discriminant `rd_E`, `𝔸_f` its finite
adeles and `Ô` the integral ones, `κ` a finite set with `k = #κ` elements, and `H` a `κ × κ` matrix
over `𝔸_f` with `Hᴴ H = 1`. For `x ∈ E^κ` let `‖x‖² = ∑_i ∑_w w(x_i)²` be the squared Euclidean
length over all infinite places together, and for a subspace `T ⊂ E^κ` let `d(T)` be the
discriminant of its saturated lattice `T ⊗ 𝔸_f ∩ H⁻¹ Ô^κ`
(`NumberField.FiniteAdeleRing.saturatedLattice`, `NumberField.IsCMField.latticeDiscriminant`).

The height zeta function of the subspaces of codimension `s` converges at `k + 1`, with a bound
that depends only on `f`, `k`, `s` and `rd_E`:

`∑_T d(T)^(-(k+1)) ≤ (25 f k rd_E)^(f (k+1) s)`.

By Siegel's lemma each `T` is the orthogonal of `s` nonzero vectors `X_i` of the lattice
`Λ = {x ∈ E^κ : H x ∈ Ô^κ}` with `(∏_i ‖X_i‖)^(2f) ≤ (f s rd_E)^(f s) · d(T)`; so `T` is charged to
the tuple `(X_i)`, and the sum over tuples is the `s`-th power of a sum over `Λ`. The nonzero
vectors of `Λ` have length at least one
(`NumberField.FiniteAdeleRing.one_le_sum_sum_infinitePlace_sq`): `star x ⬝ᵥ x` is a nonzero
algebraic integer, since `Hᴴ H = 1`. As `Λ` is a group, its points are then `1`-separated in
`ℂ^(κ × places)`, of real dimension `2 f k < 2 f (k + 1)`, and the packing bound
`TauCeti.summable_and_tsum_inv_dist_pow_le_of_separated` gives
`∑_{x ∈ Λ, x ≠ 0} ‖x‖^(-2f(k+1)) ≤ 25^(f(k+1))`.

## Main results

* `NumberField.FiniteAdeleRing.one_le_sum_sum_infinitePlace_sq`: nonzero lattice vectors have
  squared length at least `1`.
* `NumberField.FiniteAdeleRing.summable_and_tsum_inv_sum_sum_infinitePlace_sq_pow_le`: the sum of
  `(‖x‖²)^(-n)` over the nonzero lattice vectors is at most `25 ^ n` for `n > f k`.
* `NumberField.FiniteAdeleRing.exists_inv_latticeDiscriminant_pow_le_prod`: Siegel's lemma raised
  to the power `k + 1`, as a bound for one term of the height zeta function.
* `NumberField.FiniteAdeleRing.tsum_ofReal_inv_latticeDiscriminant_saturatedLattice_pow_le`: the
  bound for the height zeta function.

## Attribution

Adapted from `New.Filling.one_le_norm_archCoords`,
`New.Filling.exists_inv_sublatticeDiscriminant_pow_le_prod`,
`New.Filling.summable_and_tsum_inv_norm_archCoords_le` and
`New.Filling.tsum_sublatticeDiscriminant_inv_le` in
`src/New/Spanning/RemainingTerms/SiegelLemma.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There the
lattice is `E^κ ∩ u Ô^κ` for a finite adelic unitary `u`, here `H` with `Hᴴ H = 1` (for `H = u⁻¹`),
and the source's constant `200` is `25` here, because
`exists_mem_iff_forall_star_dotProduct_eq_zero_prod_le_mul_latticeDiscriminant` has the constant
`(f s rd_E)^(f s)` where the source's Siegel lemma has `(8 f s rd_E)^(f s)`.

## References

* E. Bombieri and J. Vaaler, *On Siegel's lemma*, Invent. Math. 73 (1983), 11–32.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open TauCeti
open scoped NumberField.AdeleRing ENNReal

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Lattice vectors are long.** Let `H` be a `κ × κ` matrix over the finite adeles of a CM
field `E` with `Hᴴ H = 1`. A nonzero `x ∈ E^κ` with `H x` integral has squared Euclidean length
`∑_j ∑_w w(x_j)²` over all infinite places at least `1`. -/
theorem one_le_sum_sum_infinitePlace_sq {H : Matrix κ κ 𝔸ᶠ[E]} (hH : Hᴴ * H = 1) {x : κ → E}
    (hx : x ≠ 0)
    (hint : ∀ k, (H *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (x j)) k ∈ integralAdeles (𝓞 E) E) :
    1 ≤ ∑ k, ∑ w : InfinitePlace E, w (x k) ^ 2 := by
  let y : Matrix κ Unit E := of fun k _ ↦ x k
  have hy : y.col () ≠ 0 := by
    rw [col_of]
    exact hx
  -- The image of `(yᴴ y) () () = star x ⬝ᵥ x` in `𝔸_f` is `star (H x) ⬝ᵥ H x`, which is integral.
  have h_int : IsIntegral ℤ ((yᴴ * y) () ()) := by
    set x' : κ → 𝔸ᶠ[E] := fun j ↦ algebraMap E 𝔸ᶠ[E] (x j)
    have h_eq : algebraMap E 𝔸ᶠ[E] ((yᴴ * y) () ()) = star (H *ᵥ x') ⬝ᵥ (H *ᵥ x') := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hH, one_mulVec]
      simp [y, x', Matrix.mul_apply, dotProduct]
    have h_mem : algebraMap E 𝔸ᶠ[E] ((yᴴ * y) () ()) ∈ integralAdeles (𝓞 E) E := by
      rw [h_eq]
      exact sum_mem fun k _ ↦ mul_mem (star_mem_integralAdeles_iff.2 (hint k)) (hint k)
    obtain ⟨a, ha⟩ := (algebraMap_mem_integralAdeles_iff _).1 h_mem
    rw [← ha]
    exact a.isIntegral_coe
  by_contra! h
  refine hy (col_eq_zero_of_isIntegral_of_forall_lt_one h_int fun w ↦ (Finset.sum_le_sum
    fun k _ ↦ ?_).trans_lt h)
  exact Finset.single_le_sum (f := fun v : InfinitePlace E ↦ v (x k) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)

/-- The coordinates `w.embedding (x k)` of `x ∈ E^κ` at all infinite places `w`, as a point of a
Euclidean space; its squared norm is `∑_j ∑_w w(x_j)²`. -/
private noncomputable def archPoint (x : κ → E) : EuclideanSpace ℂ (κ × InfinitePlace E) :=
  WithLp.toLp 2 fun p ↦ p.2.embedding (x p.1)

omit [IsCMField E] [Fintype κ] [DecidableEq κ] in
private theorem archPoint_sub (x y : κ → E) : archPoint (x - y) = archPoint x - archPoint y := by
  ext p
  simp [archPoint]

omit [IsCMField E] [DecidableEq κ] in
private theorem norm_archPoint_sq (x : κ → E) :
    ‖archPoint x‖ ^ 2 = ∑ k, ∑ w : InfinitePlace E, w (x k) ^ 2 := by
  simp [archPoint, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    InfinitePlace.norm_embedding_eq]

/-- **One term of the height zeta function.** Let `H` be a `κ × κ` matrix over the finite adeles
of a CM field `E` with `Hᴴ H = 1`, `f` the number of infinite places of `E`, `rd_E` its root
discriminant and `k = #κ`. A subspace `T ⊂ E^κ` of codimension `s` is the orthogonal of `s`
nonzero vectors `X_i` with `H X_i` integral and
`d(T)^(-(k+1)) ≤ ∏_i ((‖X_i‖²)^(-f(k+1)) · (f k rd_E)^(f(k+1)))`, so that the constant appears
once for each `i`; here `‖x‖² = ∑_j ∑_w w(x_j)²` and `d(T)` is the discriminant of the saturated
lattice of `T`. -/
theorem exists_inv_latticeDiscriminant_pow_le_prod {H : Matrix κ κ 𝔸ᶠ[E]} (hH : Hᴴ * H = 1)
    {T : Submodule E (κ → E)} {s : ℕ} (hs : Module.finrank E T + s = Fintype.card κ) :
    ∃ X : Fin s → κ → E,
      (∀ i, X i ≠ 0 ∧ ∀ k, (H *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (X i j)) k ∈
        integralAdeles (𝓞 E) E) ∧
      (∀ z, z ∈ T ↔ ∀ i, star (X i) ⬝ᵥ z = 0) ∧
      (latticeDiscriminant (Module.finrank E T) (saturatedLattice T H) ^
          (Fintype.card κ + 1))⁻¹ ≤
        ∏ i, ((∑ k, ∑ w : InfinitePlace E, w (X i k) ^ 2) ^
            (Fintype.card (InfinitePlace E) * (Fintype.card κ + 1)))⁻¹ *
          (Fintype.card (InfinitePlace E) * Fintype.card κ * rootDiscr E) ^
            (Fintype.card (InfinitePlace E) * (Fintype.card κ + 1)) := by
  obtain ⟨X, hX, hT, h_siegel⟩ :=
    exists_mem_iff_forall_star_dotProduct_eq_zero_prod_le_mul_latticeDiscriminant hH hs
  refine ⟨X, hX, hT, ?_⟩
  set f := Fintype.card (InfinitePlace E)
  set k := Fintype.card κ
  set d := latticeDiscriminant (Module.finrank E T) (saturatedLattice T H)
  set P : Fin s → ℝ := fun i ↦ ∑ k, ∑ w : InfinitePlace E, w (X i k) ^ 2
  set c : ℝ := (f * k * rootDiscr E) ^ (f * (k + 1))
  have hrd : 0 ≤ rootDiscr E := by
    rw [rootDiscr_def]
    positivity
  have hP (i : Fin s) : 1 ≤ P i := one_le_sum_sum_infinitePlace_sq hH (hX i).1 (hX i).2
  have hPpos : 0 < ∏ i, P i ^ (f * (k + 1)) :=
    Finset.prod_pos fun i _ ↦ pow_pos (zero_lt_one.trans_le (hP i)) _
  -- Siegel's bound to the power `k + 1`, with `s ≤ k` in the constant.
  have h_pow : ∏ i, P i ^ (f * (k + 1)) ≤ c ^ s * d ^ (k + 1) :=
    calc ∏ i, P i ^ (f * (k + 1)) = (∏ i, P i ^ f) ^ (k + 1) := by
          rw [← Finset.prod_pow]
          simp_rw [← pow_mul]
      _ ≤ ((f * s * rootDiscr E) ^ (f * s) * d) ^ (k + 1) :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans (hP i)) _)
            h_siegel _
      _ ≤ ((f * k * rootDiscr E) ^ (f * s) * d) ^ (k + 1) := by
          have hsk : (s : ℝ) ≤ k := by exact_mod_cast (show s ≤ k by omega)
          have hd0 : 0 ≤ d := latticeDiscriminant_nonneg _
          gcongr
      _ = c ^ s * d ^ (k + 1) := by
          simp only [c]
          ring
  have hd : 0 < d ^ (k + 1) := by
    by_contra! h0
    have := h_pow.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)
    linarith
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib]
  rw [inv_mul_eq_div, le_div_iff₀ hPpos, inv_mul_le_iff₀ hd]
  linarith [h_pow]

/-- **Inverse powers of lengths over a lattice.** Let `H` be a `κ × κ` matrix over the finite
adeles of a CM field `E` with `Hᴴ H = 1`, and `f` the number of infinite places of `E`. For
`n > f · #κ`, the sum of `(‖x‖²)^(-n)` over the nonzero `x ∈ E^κ` with `H x` integral converges and
is at most `25 ^ n`, where `‖x‖² = ∑_j ∑_w w(x_j)²`. -/
theorem summable_and_tsum_inv_sum_sum_infinitePlace_sq_pow_le {H : Matrix κ κ 𝔸ᶠ[E]}
    (hH : Hᴴ * H = 1) {n : ℕ} (hn : Fintype.card κ * Fintype.card (InfinitePlace E) < n) :
    let L := {x : κ → E // x ≠ 0 ∧
      ∀ k, (H *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (x j)) k ∈ integralAdeles (𝓞 E) E}
    Summable (fun x : L ↦ ((∑ k, ∑ w : InfinitePlace E, w (x.val k) ^ 2) ^ n)⁻¹) ∧
      ∑' x : L, ((∑ k, ∑ w : InfinitePlace E, w (x.val k) ^ 2) ^ n)⁻¹ ≤ 25 ^ n := by
  intro L
  -- The points `archPoint x` have norms and mutual distances at least `1`.
  have h_long (x : L) : 1 ≤ ‖archPoint x.val‖ := by
    have h := one_le_sum_sum_infinitePlace_sq hH x.property.1 x.property.2
    rw [← norm_archPoint_sq] at h
    exact (one_le_sq_iff₀ (norm_nonneg _)).1 h
  have h_sep : Pairwise fun x y : L ↦ 1 ≤ dist (archPoint x.val) (archPoint y.val) := by
    intro x y hxy
    rw [dist_eq_norm, ← archPoint_sub]
    refine h_long ⟨x.val - y.val, sub_ne_zero.2 (Subtype.coe_injective.ne hxy), fun i ↦ ?_⟩
    have h_eq : (H *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] ((x.val - y.val) j)) =
        (H *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (x.val j)) -
          H *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (y.val j) := by
      rw [← mulVec_sub]
      congr 1
      ext j
      simp
    rw [h_eq]
    exact sub_mem (x.property.2 i) (y.property.2 i)
  -- The real dimension of `ℂ^(κ × places)` is `2 f #κ < 2 n`.
  have h_dim : Module.finrank ℝ (EuclideanSpace ℂ (κ × InfinitePlace E)) < 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_prod]
    omega
  obtain ⟨h_summable, h_packing⟩ := summable_and_tsum_inv_dist_pow_le_of_separated one_pos h_sep
    (x := 0) (fun x ↦ by simpa using h_long x) h_dim
  have h_eq (x : L) : ((∑ k, ∑ w : InfinitePlace E, w (x.val k) ^ 2) ^ n)⁻¹ =
      (dist (archPoint x.val) 0)⁻¹ ^ (2 * n) := by
    rw [dist_zero_right, ← norm_archPoint_sq, pow_mul, inv_pow, inv_pow]
  simp_rw [h_eq]
  refine ⟨h_summable, h_packing.trans_eq ?_⟩
  rw [div_one, pow_mul]
  norm_num

/-- **The height zeta function of subspaces.** Let `H` be a `κ × κ` matrix over the finite adeles
of a CM field `E` with `Hᴴ H = 1`, `f` the number of infinite places of `E`, `rd_E` its root
discriminant and `k = #κ`. Then `∑_T d(T)^(-(k+1)) ≤ (25 f k rd_E)^(f(k+1)s)`, the sum over all
subspaces `T ⊂ E^κ` of codimension `s`, where `d(T)` is the discriminant of the saturated lattice of
`T`. -/
theorem tsum_ofReal_inv_latticeDiscriminant_saturatedLattice_pow_le {H : Matrix κ κ 𝔸ᶠ[E]}
    (hH : Hᴴ * H = 1) (s : ℕ) :
    ∑' T : {T : Submodule E (κ → E) // Module.finrank E T + s = Fintype.card κ},
        ENNReal.ofReal (latticeDiscriminant (Module.finrank E T.val) (saturatedLattice T.val H) ^
          (Fintype.card κ + 1))⁻¹ ≤
      ENNReal.ofReal ((25 * Fintype.card (InfinitePlace E) * Fintype.card κ * rootDiscr E) ^
        (Fintype.card (InfinitePlace E) * (Fintype.card κ + 1) * s)) := by
  set f := Fintype.card (InfinitePlace E)
  set k := Fintype.card κ
  set n := f * (k + 1)
  set c : ℝ := (f * k * rootDiscr E) ^ n
  have hrd : 0 ≤ rootDiscr E := by
    rw [rootDiscr_def]
    positivity
  have hc : 0 ≤ c := by positivity
  obtain ⟨h_summable, h_packing⟩ := summable_and_tsum_inv_sum_sum_infinitePlace_sq_pow_le hH
    (n := n) (by have : 0 < f := Fintype.card_pos; simp only [n]; nlinarith)
  set L := {x : κ → E // x ≠ 0 ∧
    ∀ k, (H *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (x j)) k ∈ integralAdeles (𝓞 E) E}
  -- The weight `(‖x‖²)^(-n) c` of a lattice vector; the weights sum to at most `25 ^ n c`.
  let wt (x : L) : ℝ := ((∑ k, ∑ w : InfinitePlace E, w (x.val k) ^ 2) ^ n)⁻¹ * c
  have h_sum : ∑' x : L, ENNReal.ofReal (wt x) ≤
      ENNReal.ofReal ((25 * f * k * rootDiscr E) ^ n) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ by positivity) (h_summable.mul_right c),
      tsum_mul_right]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h_packing hc).trans_eq ?_)
    simp only [c]
    rw [← mul_pow]
    ring
  -- Each subspace is the orthogonal of a tuple of lattice vectors whose weights bound its term.
  have h_term (T : {T : Submodule E (κ → E) // Module.finrank E T + s = k}) :
      ∃ X : Fin s → L, (∀ z, z ∈ T.val ↔ ∀ i, star (X i).val ⬝ᵥ z = 0) ∧
        (latticeDiscriminant (Module.finrank E T.val) (saturatedLattice T.val H) ^ (k + 1))⁻¹ ≤
          ∏ i, wt (X i) := by
    obtain ⟨X, hX, hT, h_le⟩ := exists_inv_latticeDiscriminant_pow_le_prod hH T.property
    exact ⟨fun i ↦ ⟨X i, hX i⟩, hT, h_le⟩
  choose tuple h_orth h_le using h_term
  have h_inj : Function.Injective tuple := fun T T' h ↦
    Subtype.ext (Submodule.ext fun z ↦ by rw [h_orth, h_orth, h])
  calc
    _ ≤ ∑' T, ∏ i, ENNReal.ofReal (wt (tuple T i)) := by
      refine tsum_le_tsum fun T ↦ ?_
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
      exact ENNReal.ofReal_le_ofReal (h_le T)
    _ ≤ ∑' X : Fin s → L, ∏ i, ENNReal.ofReal (wt (X i)) :=
      tsum_comp_le_tsum_of_injective h_inj fun X : Fin s → L ↦
        ∏ i, ENNReal.ofReal (wt (X i))
    _ = ∏ _i : Fin s, ∑' x : L, ENNReal.ofReal (wt x) :=
      (ENNReal.prod_tsum fun (_ : Fin s) (x : L) ↦ ENNReal.ofReal (wt x)).symm
    _ ≤ ∏ _i : Fin s, ENNReal.ofReal ((25 * f * k * rootDiscr E) ^ n) :=
      Finset.prod_le_prod fun _ _ ↦ h_sum
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity), ← pow_mul]

end NumberField.FiniteAdeleRing
