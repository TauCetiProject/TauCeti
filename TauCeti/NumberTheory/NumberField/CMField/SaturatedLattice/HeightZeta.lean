/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
public import TauCeti.NumberTheory.NumberField.Global.Adeles.SaturatedLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Normed.Module.SeparatedSum
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.SaturatedLattice.SiegelLemma
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The height zeta function of subspaces over a CM field

Let `E` be a CM field with `f` infinite places and root discriminant `rd_E`, `𝔸_f` its finite
adeles and `Ô` the integral ones. Let `H` be a `κ × κ` matrix over `𝔸_f` with `Hᴴ H = 1`, so that
`Λ = {x ∈ E^κ : H x ∈ Ô^κ}` is a lattice of the genus of `𝒪_E^κ`, and for `x ∈ E^κ` let
`‖x‖² = ∑_k ∑_w w(x_k)²` be the squared Euclidean length over all infinite places together. For a
subspace `T ⊂ E^κ` let `d(T)` be the discriminant of its saturated lattice
`T ⊗ 𝔸_f ∩ H⁻¹ Ô^κ`.

The *height zeta function* `∑_T d(T)^(-a)` over the subspaces `T` of codimension `s` converges for
every natural `a > k = #κ`, with
`∑_T d(T)^(-a) ≤ (25 f s rd_E)^(f a s)`.
For `a = k + 1` and `s ≤ k` this is the bound `(200 f k rd_E)^(f (k + 1) s)`.

The proof charges each subspace to the vectors of Siegel's lemma
(`exists_mem_iff_forall_star_dotProduct_eq_zero_prod_le_mul_latticeDiscriminant`):
each such `T` is the common orthogonal of `s` nonzero vectors `X_1, …, X_s` of `Λ` with
`(∏_i ‖X_i‖)^(2f) ≤ (f s rd_E)^(f s) · d(T)`. As `T` is determined by `X`, the sum is at most
`(f s rd_E)^(f s a)` times the `s`-th power of the lattice sum `∑_{x ∈ Λ, x ≠ 0} ‖x‖^(-2 f a)`.
Nonzero vectors of `Λ` have `‖x‖ ≥ 1`, since `h(x, x)` is an algebraic integer, and the
embedding of `E^κ` in `ℂ^(κ × places)` makes `Λ` a `1`-separated set in a real space of
dimension `2 f k`. A packing bound (`TauCeti.summable_and_tsum_inv_dist_pow_le_of_separated`)
then bounds the lattice sum by `5^(2 f a)`.

## Main results

* `NumberField.FiniteAdeleRing.one_le_sum_sum_sq_of_mulVec_mem_integralAdeles`: nonzero vectors
  of `Λ` have length at least `1`.
* `NumberField.FiniteAdeleRing.summable_and_tsum_inv_sum_sum_sq_pow_le`: the lattice sum
  `∑_{x ∈ Λ, x ≠ 0} ‖x‖^(-2 f a)` is at most `25^(f a)` for `a > k`, over any injective family
  of nonzero vectors of `Λ`.
* `NumberField.FiniteAdeleRing.summable_and_tsum_inv_latticeDiscriminant_saturatedLattice_pow_le`:
  the bound on the height zeta function of subspaces of codimension `s`.

## References

* A formalization of this statement, with constant `200 f k rd_E` and exponent `k + 1`: the folder
  `grh` of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (`New.Filling.tsum_sublatticeDiscriminant_inv_le` in
  `New/Spanning/RemainingTerms/SiegelLemma.lean`).
* E. Bombieri and J. Vaaler, *On Siegel's lemma*, Invent. Math. 73 (1983), 11–32.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open scoped NumberField.AdeleRing ComplexConjugate ENNReal

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {κ : Type*} [Fintype κ]

/-- Nonzero vectors of `Λ = {x ∈ E^κ : H x ∈ Ô^ι}`, for `Hᴴ H = 1`, have squared length
`∑_k ∑_w w(x_k)²` at least `1`: the hermitian square `h(x, x) = h(H x, H x)` is integral at every
finite place, hence an algebraic integer. -/
theorem one_le_sum_sum_sq_of_mulVec_mem_integralAdeles [DecidableEq κ] {ι : Type*} [Fintype ι]
    {H : Matrix ι κ 𝔸ᶠ[E]} (hH : Hᴴ * H = 1) {x : κ → E} (hx : x ≠ 0)
    (hxH : ∀ i, (H *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (x j)) i ∈ integralAdeles (𝓞 E) E) :
    1 ≤ ∑ k, ∑ w : InfinitePlace E, w (x k) ^ 2 := by
  classical
  set v : κ → 𝔸ᶠ[E] := fun j ↦ algebraMap E 𝔸ᶠ[E] (x j)
  -- `h(x, x)` is integral at every finite place.
  have hdot : star (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = algebraMap E 𝔸ᶠ[E] (star x ⬝ᵥ x) := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hH, vecMul_one]
    simp [v, dotProduct, map_sum]
  have hmem : star (H *ᵥ v) ⬝ᵥ (H *ᵥ v) ∈ integralAdeles (𝓞 E) E :=
    Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _
      (star_mem_integralAdeles_iff.2 (hxH i)) (hxH i)
  rw [hdot, algebraMap_mem_integralAdeles_iff] at hmem
  obtain ⟨a, ha⟩ := hmem
  -- Apply the short-column criterion to `x` as a one-column matrix.
  set y := replicateCol Unit x
  have hy : (yᴴ * y) () () = star x ⬝ᵥ x := by simp [y, Matrix.mul_apply, dotProduct]
  by_contra hlt
  refine hx (funext fun k ↦ congrFun (col_eq_zero_of_isIntegral_of_forall_lt_one (y := y)
    (i := ()) (by rw [hy, ← ha]; exact RingOfIntegers.isIntegral_coe a) fun w ↦ ?_) k)
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ ↦ ?_) (not_le.1 hlt)
  exact Finset.single_le_sum (f := fun w : InfinitePlace E ↦ w (x k) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)

/-- The embedding of `E^κ` in `ℂ^(κ × places)`, whose squared norm is `∑_k ∑_w w(x_k)²`. -/
private noncomputable def toEuclidean (x : κ → E) : EuclideanSpace ℂ (κ × InfinitePlace E) :=
  WithLp.toLp 2 fun p ↦ p.2.embedding (x p.1)

omit [IsCMField E] in
private theorem norm_toEuclidean_sq (x : κ → E) :
    ‖toEuclidean x‖ ^ 2 = ∑ k, ∑ w : InfinitePlace E, w (x k) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
  simp [toEuclidean, InfinitePlace.norm_embedding_eq]

omit [IsCMField E] [Fintype κ] in
private theorem toEuclidean_sub (x y : κ → E) :
    toEuclidean (x - y) = toEuclidean x - toEuclidean y := by
  ext p
  simp [toEuclidean]

/-- **The lattice sum.** For `Hᴴ H = 1` and a natural `a > #κ`, the sum of `‖X i‖^(-2 f a)` over an
injective family `X` of nonzero vectors of `Λ = {x ∈ E^κ : H x ∈ Ô^ι}` converges and is at most
`25^(f a)`, where `‖x‖² = ∑_k ∑_w w(x_k)²` and `f` is the number of infinite places of `E`. -/
theorem summable_and_tsum_inv_sum_sum_sq_pow_le [DecidableEq κ] {ι : Type*} [Fintype ι]
    {H : Matrix ι κ 𝔸ᶠ[E]} (hH : Hᴴ * H = 1) {I : Type*} {X : I → κ → E}
    (hX : Function.Injective X) (hX0 : ∀ i, X i ≠ 0)
    (hXH : ∀ i j, (H *ᵥ fun k ↦ algebraMap E 𝔸ᶠ[E] (X i k)) j ∈ integralAdeles (𝓞 E) E)
    {a : ℕ} (ha : Fintype.card κ < a) :
    Summable (fun i ↦ (∑ k, ∑ w : InfinitePlace E, w (X i k) ^ 2)⁻¹ ^
        (Fintype.card (InfinitePlace E) * a)) ∧
      ∑' i, (∑ k, ∑ w : InfinitePlace E, w (X i k) ^ 2)⁻¹ ^ (Fintype.card (InfinitePlace E) * a) ≤
        25 ^ (Fintype.card (InfinitePlace E) * a) := by
  set f := Fintype.card (InfinitePlace E)
  have hnorm {x : κ → E} (h : 1 ≤ ∑ k, ∑ w : InfinitePlace E, w (x k) ^ 2) :
      1 ≤ ‖toEuclidean x‖ := by
    nlinarith [norm_toEuclidean_sq x, norm_nonneg (toEuclidean x)]
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (κ × InfinitePlace E)) < 2 * f * a := by
    rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_prod, mul_comm _ f,
      ← mul_assoc, mul_comm 2 f]
    exact Nat.mul_lt_mul_of_pos_left ha (by positivity)
  obtain ⟨hs, hle⟩ := TauCeti.summable_and_tsum_inv_dist_pow_le_of_separated
    (v := fun i ↦ toEuclidean (X i)) (x := 0) one_pos
    (fun i j hij ↦ by
      change 1 ≤ dist _ _
      rw [dist_eq_norm, ← toEuclidean_sub]
      refine hnorm (one_le_sum_sum_sq_of_mulVec_mem_integralAdeles hH
        (sub_ne_zero.2 (hX.ne hij)) fun l ↦ ?_)
      have h : (H *ᵥ fun k ↦ algebraMap E 𝔸ᶠ[E] ((X i - X j) k)) =
          (H *ᵥ fun k ↦ algebraMap E 𝔸ᶠ[E] (X i k)) - H *ᵥ fun k ↦ algebraMap E 𝔸ᶠ[E] (X j k) := by
        rw [← mulVec_sub]
        congr 1
        ext k
        simp
      rw [h]
      exact sub_mem (hXH i l) (hXH j l))
    (fun i ↦ by
      simpa using hnorm (one_le_sum_sum_sq_of_mulVec_mem_integralAdeles hH (hX0 i) (hXH i)))
    hdim
  have heq (i : I) : (dist (toEuclidean (X i)) 0)⁻¹ ^ (2 * f * a) =
      (∑ k, ∑ w : InfinitePlace E, w (X i k) ^ 2)⁻¹ ^ (f * a) := by
    rw [dist_zero_right, ← norm_toEuclidean_sq, inv_pow, inv_pow, ← pow_mul, mul_assoc]
  simp only [heq] at hs hle
  refine ⟨hs, hle.trans_eq ?_⟩
  rw [div_one, mul_assoc, pow_mul]
  norm_num

omit [IsCMField E] [Fintype κ] in
/-- If `∏ i, q i ^ f ≤ C · d` with every `q i ≥ 1` and `C ≥ 0`, then
`d⁻¹ ^ a ≤ C ^ a · ∏ i, (q i)⁻¹ ^ (f a)`. -/
private theorem inv_pow_le_mul_prod_inv_pow {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : ∀ i, 1 ≤ q i)
    {f : ℕ} {C d : ℝ} (hC : 0 ≤ C) (h : ∏ i, q i ^ f ≤ C * d) (a : ℕ) :
    d⁻¹ ^ a ≤ C ^ a * ∏ i, (q i)⁻¹ ^ (f * a) := by
  set P := ∏ i, q i ^ f
  have hP : 1 ≤ P := Finset.one_le_prod₀ fun i _ ↦ one_le_pow₀ (hq i)
  have hd : 0 < d := pos_of_mul_pos_right (one_pos.trans_le (hP.trans h)) hC
  have hprod : ∏ i, (q i)⁻¹ ^ (f * a) = P⁻¹ ^ a := by
    simp only [P, pow_mul, inv_pow, Finset.prod_pow, Finset.prod_inv_distrib]
  rw [hprod, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ a
  rw [← div_eq_mul_inv, le_div_iff₀ (one_pos.trans_le hP), inv_mul_le_iff₀ hd, mul_comm]
  exact h

omit [IsCMField E] [Fintype κ] in
/-- A family of nonnegative reals whose `ENNReal` sum is at most `B` is summable with sum at
most `B`. -/
private theorem summable_and_tsum_le_of_tsum_ofReal_le {α : Type*} {g : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) {B : ℝ} (hB : 0 ≤ B) (h : ∑' x, ENNReal.ofReal (g x) ≤ ENNReal.ofReal B) :
    Summable g ∧ ∑' x, g x ≤ B := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine ⟨(ENNReal.summable_toReal hfin).congr fun x ↦ ENNReal.toReal_ofReal (hg x), ?_⟩
  have h' := ENNReal.toReal_le_of_le_ofReal hB h
  rwa [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top,
    tsum_congr fun x ↦ ENNReal.toReal_ofReal (hg x)] at h'

/-- **The height zeta function of subspaces.** Let `E` be a CM field with `f` infinite places and
root discriminant `rd_E`, and let `H` be a `κ × κ` matrix over `𝔸_f` with `Hᴴ H = 1`. For a natural
`a > #κ`, the sum of `d(T)^(-a)` over the subspaces `T ⊂ E^κ` of codimension `s` converges, with
`∑_T d(T)^(-a) ≤ (25 f s rd_E)^(f a s)`, where `d(T)` is the discriminant of the saturated lattice
`T ⊗ 𝔸_f ∩ H⁻¹ Ô^κ`. -/
theorem summable_and_tsum_inv_latticeDiscriminant_saturatedLattice_pow_le [DecidableEq κ]
    {H : Matrix κ κ 𝔸ᶠ[E]} (hH : Hᴴ * H = 1) (s : ℕ) {a : ℕ} (ha : Fintype.card κ < a) :
    Summable (fun T : {T : Submodule E (κ → E) // Module.finrank E T + s = Fintype.card κ} ↦
        (latticeDiscriminant (Module.finrank E T) (saturatedLattice T.val H))⁻¹ ^ a) ∧
      ∑' T : {T : Submodule E (κ → E) // Module.finrank E T + s = Fintype.card κ},
          (latticeDiscriminant (Module.finrank E T) (saturatedLattice T.val H))⁻¹ ^ a ≤
        (25 * Fintype.card (InfinitePlace E) * s * rootDiscr E) ^
          (Fintype.card (InfinitePlace E) * a * s) := by
  classical
  set f := Fintype.card (InfinitePlace E)
  have hrd := TauCeti.NumberField.one_le_rootDiscr E
  set C : ℝ := (f * s * rootDiscr E) ^ (f * s)
  have hC : 0 ≤ C := by positivity
  set q : (κ → E) → ℝ := fun x ↦ ∑ k, ∑ w : InfinitePlace E, w (x k) ^ 2
  have hq0 (x : κ → E) : 0 ≤ (q x)⁻¹ ^ (f * a) := by positivity
  set d := fun T : {T : Submodule E (κ → E) // Module.finrank E T + s = Fintype.card κ} ↦
    latticeDiscriminant (Module.finrank E T) (saturatedLattice T.val H)
  -- Siegel's lemma: `T` is cut out by short vectors `X T i` of `Λ`, and `T ↦ X T` is injective.
  choose X hX hXT hXd using fun T : {T : Submodule E (κ → E) //
      Module.finrank E T + s = Fintype.card κ} ↦
    exists_mem_iff_forall_star_dotProduct_eq_zero_prod_le_mul_latticeDiscriminant hH T.property
  have hinj : Function.Injective X := fun T T' h ↦
    Subtype.ext (Submodule.ext fun z ↦ by rw [hXT T z, hXT T' z, h])
  -- The lattice sum over the nonzero vectors `S` of `Λ`.
  set S := {x : κ → E | x ≠ 0 ∧
    ∀ j, (H *ᵥ fun k ↦ algebraMap E 𝔸ᶠ[E] (x k)) j ∈ integralAdeles (𝓞 E) E}
  set G : (κ → E) → ℝ≥0∞ := S.indicator fun x ↦ ENNReal.ofReal ((q x)⁻¹ ^ (f * a))
  have hG : ∑' x, G x ≤ ENNReal.ofReal (25 ^ (f * a)) := by
    obtain ⟨hsum, hle⟩ := summable_and_tsum_inv_sum_sum_sq_pow_le hH
      (X := ((↑) : S → κ → E)) Subtype.val_injective (fun x ↦ x.property.1)
      (fun x ↦ x.property.2) ha
    rw [← tsum_subtype, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    exact ENNReal.ofReal_le_ofReal hle
  -- Each term is bounded by `C ^ a` times the product of the lattice-sum terms of the `X T i`.
  have hterm (T) : ENNReal.ofReal ((d T)⁻¹ ^ a) ≤ ENNReal.ofReal (C ^ a) * ∏ i, G (X T i) := by
    simp only [G, Set.indicator_of_mem (show X T _ ∈ S from hX T _)]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ hq0 _, ← ENNReal.ofReal_mul (pow_nonneg hC a)]
    exact ENNReal.ofReal_le_ofReal (inv_pow_le_mul_prod_inv_pow
      (fun i ↦ one_le_sum_sum_sq_of_mulVec_mem_integralAdeles hH (hX T i).1 (hX T i).2) hC
      (hXd T) a)
  refine summable_and_tsum_le_of_tsum_ofReal_le (fun T ↦ ?_) (by positivity) ?_
  · have := latticeDiscriminant_nonneg (r := Module.finrank E T.val) (saturatedLattice T.val H)
    positivity
  calc _ ≤ ∑' T, ENNReal.ofReal (C ^ a) * ∏ i, G (X T i) := tsum_le_tsum hterm
    _ ≤ ∑' Y : Fin s → κ → E, ENNReal.ofReal (C ^ a) * ∏ i, G (Y i) :=
      tsum_comp_le_tsum_of_injective hinj fun Y ↦ ENNReal.ofReal (C ^ a) * ∏ i, G (Y i)
    _ = ENNReal.ofReal (C ^ a) * (∑' x, G x) ^ s := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.prod_tsum fun _ : Fin s ↦ G, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    _ ≤ ENNReal.ofReal (C ^ a) * ENNReal.ofReal (25 ^ (f * a)) ^ s := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (pow_nonneg hC a)]
      congr 1
      simp only [C, ← pow_mul]
      ring

end NumberField.FiniteAdeleRing
