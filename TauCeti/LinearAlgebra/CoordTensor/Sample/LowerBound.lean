/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.ForcedValue
public import TauCeti.LinearAlgebra.CoordTensor.Sample.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Arch
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.NumberTheory.NumberField.Global.Places.Height

/-!
# A lower bound for every choice of samples

Let `K` be a number field, `A` a field with a ring homomorphism `ι : K →+* A`, `X` a set of sites
and `H` a local price for the trivial absolute value of `A` at a width function `W`
(`TauCeti.IsLocalPrice`). Let `s` be a finite set of finite places of `K` and, for each `v ∈ s`,
`P_v` a sample of `H` at `v` and an exponent `e_v > 0` (`TauCeti.IsSample`): a local price for an
absolute value `u_v` on `A` with `u_v (ι x) = |x|_v ^ e_v`, lying below `H` on `u_v`-integral
tensors. Here `|·|_v` is the degree-normalised absolute value
`TauCeti.GlobalNumberFields.normAbs`, and `arch` is the archimedean size `TauCeti.arch`.

Whatever the samples, the sum `∑_(v ∈ s) (P_v(ι T) - H(ι T)) / e_v + arch T` is bounded below at
three kinds of nonzero tensors `T` with entries in the ring of integers of `K`:

* at a matrix `M` of rank `r`, as a tensor at two sites `a ≠ b`
  (`TauCeti.CoordTensor.ofMatrix`), by `(1/2) log₂ r`
  (`TauCeti.sum_div_add_arch_ge_of_isSample`);
* at a diagonal tensor `D_S(c)` on a nonempty finite set `S` of sites
  (`TauCeti.CoordTensor.diagonal`) with `r` nonzero diagonal entries, by `(1/2) log₂ r`
  (`TauCeti.sum_div_add_arch_ge_of_isSample_diagonal`); for `S = {a}` this is any vector at `a`;
* at a tensor with all legs at one site, by `0`
  (`TauCeti.sum_div_add_arch_nonneg_of_isSample_of_subsingleton`).

The identity matrix `I_r` and the label `D_S(1, …, 1)` attain the bound `(1/2) log₂ r` with `s`
empty.

At a matrix and at a diagonal tensor the proof compares a nonzero algebraic integer `μ` at all
places: a nonzero `r × r` minor of `M`, or the product of the nonzero diagonal entries.

* *The sampled places.* With `g = W {a, b}`, `H(ι M) = g log₂ r`
  (`TauCeti.IsLocalPrice.apply_ofMatrix_of_trivial`), while `P_v(ι M)` is the soft maximum
  `soft_g(log₂ u_v(d_i))` over the elementary divisors `d_i` of `ι M` over the valuation ring of
  `u_v` (`TauCeti.IsLocalPrice.apply_ofMatrix_eq_divisorPrice`). By the mean bound for the soft
  maximum and the minors of `ι M`, it is at least `g log₂ r + log₂ u_v(ι μ) / r`
  (`Matrix.mul_logb_add_logb_abv_det_submatrix_div_le_divisorPrice`), so
  `(P_v(ι M) - H(ι M)) / e_v ≥ log₂ |μ|_v / r`. At a diagonal tensor, `H(ι D_S(c)) = W S · log₂ r`
  and `P_v(ι D_S(c))` is the soft maximum at the width `W S` of the `log₂ u_v(ι c_j)` over the
  nonzero `c_j` (`TauCeti.IsLocalPrice.apply_diagonal`), and the mean bound for the soft maximum
  (`TauCeti.mul_logb_card_add_sum_div_card_le_softMax`) gives the same inequality.
* *The infinite places.* Hadamard's inequality bounds `∑_w log₂ |μ|_w` by
  `r arch M - r (1/2) log₂ r` (`TauCeti.sum_logb_normAbs_inr_det_le`), and the inequality of
  arithmetic and geometric means for the nonzero diagonal entries bounds it by
  `r arch D_S(c) - r (1/2) log₂ r` (`TauCeti.sum_logb_normAbs_inr_prod_le`).
* *The product formula.* Since `μ` is a nonzero algebraic integer,
  `-∑_w log₂ |μ|_w ≤ ∑_(v ∈ s) log₂ |μ|_v`
  (`TauCeti.GlobalNumberFields.neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl`).

At a tensor `T` with all legs at one site, `H(T) = 0` and `P_v(T)` is the entry size
`log₂ max_x u_v(T_x)` (`TauCeti.IsFlexiblePrice.apply_eq_entrySize_of_subsingleton`), so the sum is
at least the logarithmic Euclidean height of the entries of `T`, which is nonnegative
(`TauCeti.logb_height2_le_arch_add_sum`).

## Main results

* `TauCeti.sum_div_add_arch_ge_of_isSample`: the lower bound at a nonzero integral matrix at two
  sites, for every choice of samples.
* `TauCeti.sum_div_add_arch_ge_of_isSample_diagonal`: the lower bound at a nonzero integral
  diagonal tensor, for every choice of samples.
* `TauCeti.sum_div_add_arch_nonneg_of_isSample_of_subsingleton`: the lower bound at a nonzero
  integral tensor with all legs at one site, for every choice of samples.

## References

No published source is cited for these bounds.

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, in the
  repository [openai/math](https://github.com/openai/math); not peer reviewed. Theorem A.1 (3),
  p. 6, states an averaged analogue for the functionals constructed there, which is not used here.
-/

public section

namespace TauCeti

open CoordTensor Matrix NumberField Real
open IsDedekindDomain (HeightOneSpectrum)
open GlobalNumberFields (normAbs normAbs_pos normAbs_inl_le_one_of_isIntegral
  neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl)

variable {K : Type*} [Field K] [NumberField K] {X : Type*} [DecidableEq X]
  {A : Type*} [Field A] [DecidableEq A]

/-- The step shared by the lower bounds at a matrix and at a diagonal tensor: a nonzero algebraic
integer `μ` with `log₂ |μ|_v / r ≤ (p_v - h) / e_v` at the places `v ∈ s` and
`∑_w log₂ |μ|_w ≤ r a - r (1/2) log₂ r` at the infinite places gives
`(1/2) log₂ r ≤ ∑_(v ∈ s) (p_v - h) / e_v + a`, by the product formula. -/
private theorem half_mul_logb_le_sum_div_add {s : Finset (HeightOneSpectrum (𝓞 K))}
    {e p : HeightOneSpectrum (𝓞 K) → ℝ} {h a : ℝ} {μ : K} (hμi : IsIntegral ℤ μ) {r : ℕ}
    (hr : 0 < r) (hfin : ∀ v ∈ s, logb 2 (normAbs (.inl v) μ) / r ≤ (p v - h) / e v)
    (hinf : ∑ w : InfinitePlace K, logb 2 (normAbs (.inr w) μ) ≤
      r * a - r * (1 / 2 * logb 2 r)) :
    1 / 2 * logb 2 r ≤ ∑ v ∈ s, (p v - h) / e v + a := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  -- The product formula: `-∑_w log₂ |μ|_w ≤ ∑_(v ∈ s) log₂ |μ|_v`.
  have hpf := neg_sum_logb_normAbs_inr_le_sum_logb_normAbs_inl one_le_two (S := s)
    fun v _ => normAbs_inl_le_one_of_isIntegral v hμi
  have hsum := Finset.sum_le_sum hfin
  rw [← Finset.sum_div, div_le_iff₀ hr0] at hsum
  nlinarith

/-- **The lower bound for every choice of samples at a matrix.** Let `H` be a local price for the
trivial absolute value of a field `A` containing `K` through `ι`, `s` a finite set of finite places
of `K`, and `P_v`, for `v ∈ s`, a sample of `H` at `v` and an exponent `e_v > 0`. For a nonzero
matrix `M` of rank `r` with entries in the ring of integers of `K`, as a tensor at two sites
`a ≠ b`, `∑_(v ∈ s) (P_v(ι M) - H(ι M)) / e_v + arch M ≥ (1/2) log₂ r`. The values of `P_v` and
`H` at `ι M` lie in `WithBot ℝ`; they are read as the reals `p v` and `h` through the hypotheses
`hp` and `hh`. Both are finite exactly at nonzero tensors, so `hh` asks in particular that `M` be
nonzero. -/
theorem sum_div_add_arch_ge_of_isSample (ι : K →+* A) {W : Finset X → ℝ}
    {H : (S : Finset X) → CoordTensor A S → WithBot ℝ}
    (hH : IsLocalPrice AbsoluteValue.trivial W H) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → ℝ) (he : ∀ v ∈ s, 0 < e v)
    (u : HeightOneSpectrum (𝓞 K) → AbsoluteValue A ℝ)
    (P : HeightOneSpectrum (𝓞 K) → (S : Finset X) → CoordTensor A S → WithBot ℝ)
    (hP : ∀ v ∈ s, IsSample ι H W v (e v) (u v) (P v)) {a b : X} (hab : a ≠ b) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) (hMi : ∀ i j, IsIntegral ℤ (M i j))
    (p : HeightOneSpectrum (𝓞 K) → ℝ) (h : ℝ)
    (hp : ∀ v ∈ s, P v {a, b} (ofMatrix hab (M.map ι)) = p v)
    (hh : H {a, b} (ofMatrix hab (M.map ι)) = h) :
    1 / 2 * logb 2 M.rank ≤ ∑ v ∈ s, (p v - h) / e v + arch (ofMatrix hab M).coeff := by
  -- `H(ι M)` is finite, so `M ≠ 0`.
  have hM : M ≠ 0 := by
    rintro rfl
    have h0 : (ofMatrix hab ((0 : Matrix (Fin m) (Fin n) K).map ι)).coeff = 0 := by simp
    rw [(hH.eq_bot_iff _ _).2 h0] at hh
    exact WithBot.bot_ne_coe hh
  set r := M.rank
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => hM (rank_eq_zero_iff.1 h0)
  -- A nonzero `r × r` minor `μ` of `M`, an algebraic integer.
  obtain ⟨f, f', hdet⟩ := le_rank_iff_exists_det_submatrix_ne_zero.1 (le_refl r)
  have hμi : IsIntegral ℤ (M.submatrix f f').det := IsIntegral.det fun i j => hMi _ _
  have hMι : M.map ι ≠ 0 := by
    simpa using (Matrix.map_injective ι.injective).ne hM
  -- `H(ι M) = g log₂ r` with `g = W {a, b}`.
  have hh' : h = W {a, b} * logb 2 r := by
    rw [hH.apply_ofMatrix_of_trivial hab hMι, rank_map] at hh
    exact (WithBot.coe_inj.1 hh).symm
  refine half_mul_logb_le_sum_div_add hμi hr (fun v hv => ?_) ?_
  · -- The sampled places: `(P_v(ι M) - H(ι M)) / e_v ≥ log₂ |μ|_v / r`.
    have hPv := (hP v hv).isLocalPrice
    have hdetι := (RingHom.map_det_submatrix ι M f f').symm
    have h1 := mul_logb_add_logb_abv_det_submatrix_div_le_divisorPrice hPv.nonarchimedean (W {a, b})
      hr.ne' f f' (hdetι ▸ (map_ne_zero ι).2 hdet)
    rw [← hPv.apply_ofMatrix_eq_divisorPrice hab, hp v hv, WithBot.coe_le_coe, hdetι,
      (hP v hv).map_apply, logb_rpow_eq_mul_logb_of_pos (normAbs_pos _ hdet)] at h1
    rw [le_div_iff₀ (he v hv), hh', div_mul_eq_mul_div, mul_comm _ (e v)]
    linarith
  · -- The infinite places: `∑_w log₂ |μ|_w ≤ r arch M - r (1/2) log₂ r`, by Hadamard.
    have hinf := sum_logb_normAbs_inr_det_le hdet (ofMatrix hab M).coeff fun w => by
      rw [← InfinitePlace.archNorm_comp_equiv w (ofMatrixIndexEquiv hab M).symm]
      refine InfinitePlace.archNorm_comp_le w (f.injective.prodMap f'.injective) _ |>.trans_eq' ?_
      congr 1
      funext q
      simp
    rwa [Fintype.card_fin] at hinf

/-- **The lower bound for every choice of samples at a diagonal tensor.** Let `H` be a local price
for the trivial absolute value of a field `A` containing `K` through `ι`, `s` a finite set of finite
places of `K`, and `P_v`, for `v ∈ s`, a sample of `H` at `v` and an exponent `e_v > 0`. Let `S` be
a nonempty finite set of sites and `c = (c₁, …, c_q)` a diagonal with entries in the ring of
integers of `K`, of which `r` are nonzero. Then for the diagonal tensor `D_S(c)`,
`∑_(v ∈ s) (P_v(ι D_S(c)) - H(ι D_S(c))) / e_v + arch D_S(c) ≥ (1/2) log₂ r`. The values of `P_v`
and `H` at `ι D_S(c) = D_S(ι ∘ c)` are read as the reals `p v` and `h` through the hypotheses `hp`
and `hh`; as `H` is finite exactly at nonzero tensors, `hh` asks in particular that `c` be nonzero.

For `S = {a}` a single site, `D_S(c)` is the vector `c` at `a`, an arbitrary tensor with all legs at
`a`. -/
theorem sum_div_add_arch_ge_of_isSample_diagonal [DecidableEq K] (ι : K →+* A) {W : Finset X → ℝ}
    {H : (S : Finset X) → CoordTensor A S → WithBot ℝ}
    (hH : IsLocalPrice AbsoluteValue.trivial W H) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → ℝ) (he : ∀ v ∈ s, 0 < e v)
    (u : HeightOneSpectrum (𝓞 K) → AbsoluteValue A ℝ)
    (P : HeightOneSpectrum (𝓞 K) → (S : Finset X) → CoordTensor A S → WithBot ℝ)
    (hP : ∀ v ∈ s, IsSample ι H W v (e v) (u v) (P v)) {S : Finset X} (hS : S.Nonempty) {q : ℕ}
    (c : Fin q → K) (hci : ∀ j, IsIntegral ℤ (c j)) (p : HeightOneSpectrum (𝓞 K) → ℝ) (h : ℝ)
    (hp : ∀ v ∈ s, P v S (diagonal (fun _ => q) (ι ∘ c)) = p v)
    (hh : H S (diagonal (fun _ => q) (ι ∘ c)) = h) :
    1 / 2 * logb 2 (Finset.univ.filter fun j => c j ≠ 0).card ≤
      ∑ v ∈ s, (p v - h) / e v + arch (diagonal (fun _ : S => q) c).coeff := by
  have : Nonempty S := hS.to_subtype
  -- The nonzero diagonal entries, indexed by `J`; there are `r` of them.
  set J := {j // (ι ∘ c) j ≠ 0}
  have hJ : (Finset.univ.filter fun j => c j ≠ 0).card = Fintype.card J := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun j _ => by simp)
  rw [hJ]
  have hcJ (j : J) : c j ≠ 0 := fun h0 => j.property (by simp [h0])
  -- `H(ι D_S(c))` is finite, so `c ≠ 0`.
  have hc : ι ∘ c ≠ 0 := by
    rintro hc0
    have h0 : (diagonal (fun _ : S => q) (ι ∘ c)).coeff = 0 := by
      have hc0' (j : Fin q) : ι (c j) = 0 := congrFun hc0 j
      funext x
      simp [hc0']
    rw [(hH.eq_bot_iff _ _).2 h0] at hh
    exact WithBot.bot_ne_coe hh
  have : Nonempty J := let ⟨j, hj⟩ := Function.ne_iff.1 hc; ⟨⟨j, hj⟩⟩
  have hr : 0 < Fintype.card J := Fintype.card_pos
  -- The product `μ` of the nonzero entries, a nonzero algebraic integer.
  have hμ : ∏ j : J, c j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hcJ j
  have hμi : IsIntegral ℤ (∏ j : J, c j) := IsIntegral.prod _ fun j _ => hci j
  -- `H(ι D_S(c)) = W S · log₂ r`.
  have hh' : h = W S * logb 2 (Fintype.card J) := by
    rw [hH.apply_diagonal_of_trivial hS _ hc fun j _ _ => j.isLt, ← Fintype.card_subtype] at hh
    exact (WithBot.coe_inj.1 hh).symm
  refine half_mul_logb_le_sum_div_add hμi hr (fun v hv => ?_) ?_
  · -- The sampled places: by the mean bound for the soft maximum,
    -- `(P_v(ι D_S(c)) - H(ι D_S(c))) / e_v ≥ log₂ |μ|_v / r`.
    have h1 := mul_logb_card_add_sum_div_card_le_softMax (W S)
      fun j : J => logb 2 (u v ((ι ∘ c) j))
    rw [← (hP v hv).isLocalPrice.apply_diagonal hS _ (ι ∘ c) fun j _ _ => j.isLt, hp v hv,
      WithBot.coe_le_coe] at h1
    simp_rw [Function.comp_apply, (hP v hv).map_apply,
      logb_rpow_eq_mul_logb_of_pos (normAbs_pos _ (hcJ _)), ← Finset.mul_sum] at h1
    rw [map_prod, logb_prod _ _ fun j _ => (normAbs_pos _ (hcJ j)).ne', le_div_iff₀ (he v hv), hh',
      div_mul_eq_mul_div, mul_comm _ (e v)]
    linarith
  · -- The infinite places: the inequality of arithmetic and geometric means for the nonzero
    -- entries, which are the coordinates of `D_S(c)` at some constant index tuples.
    set ε : J → ∀ t : S, Fin ((diagonal (fun _ : S => q) c).dim t) :=
      fun j t => Fin.cast (congrFun (dim_diagonal c) t).symm j
    have hinj : Function.Injective ε := fun j j' hjj' =>
      Subtype.ext (Fin.cast_injective _ (congrFun hjj' (Classical.arbitrary S)))
    have hcomp : (fun j : J => c j) = (diagonal (fun _ : S => q) c).coeff ∘ ε :=
      funext fun j => (coeff_diagonal_of_forall_eq c fun _ => Fin.val_cast _ _).symm
    exact sum_logb_normAbs_inr_prod_le hμ _ fun w => hcomp ▸ InfinitePlace.archNorm_comp_le w hinj _

/-- **The lower bound for every choice of samples at a tensor with all legs at one site.** Let `H`
be a local price for the trivial absolute value of a field `A` containing `K` through `ι`, `s` a
finite set of finite places of `K`, and `P_v`, for `v ∈ s`, a sample of `H` at `v` and an exponent
`e_v > 0`. Let `T` be a tensor on a set `S` of at most one site whose entries are the images
`ι (f x)` of elements `f x` of the ring of integers of `K`. Then
`∑_(v ∈ s) (P_v(T) - H(T)) / e_v + arch f ≥ 0`. The values of `P_v` and `H` at `T` are read as the
reals `p v` and `h` through the hypotheses `hp` and `hh`; as `H` is finite exactly at nonzero
tensors, `hh` asks in particular that `T` be nonzero. -/
theorem sum_div_add_arch_nonneg_of_isSample_of_subsingleton (ι : K →+* A) {W : Finset X → ℝ}
    {H : (S : Finset X) → CoordTensor A S → WithBot ℝ}
    (hH : IsLocalPrice AbsoluteValue.trivial W H) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (e : HeightOneSpectrum (𝓞 K) → ℝ) (he : ∀ v ∈ s, 0 < e v)
    (u : HeightOneSpectrum (𝓞 K) → AbsoluteValue A ℝ)
    (P : HeightOneSpectrum (𝓞 K) → (S : Finset X) → CoordTensor A S → WithBot ℝ)
    (hP : ∀ v ∈ s, IsSample ι H W v (e v) (u v) (P v)) {S : Finset X} [Subsingleton S]
    (T : CoordTensor A S) (f : (∀ x, Fin (T.dim x)) → K) (hf : ∀ x, T.coeff x = ι (f x))
    (hfi : ∀ x, IsIntegral ℤ (f x)) (p : HeightOneSpectrum (𝓞 K) → ℝ) (h : ℝ)
    (hp : ∀ v ∈ s, P v S T = p v) (hh : H S T = h) :
    0 ≤ ∑ v ∈ s, (p v - h) / e v + arch f := by
  -- `H(T)` is finite, so `T ≠ 0`, and then `H(T) = 0`.
  have hT : T.coeff ≠ 0 := fun h0 => by
    rw [(hH.eq_bot_iff _ _).2 h0] at hh
    exact WithBot.bot_ne_coe hh
  have hf0 : f ≠ 0 := fun h0 => hT (funext fun x => by simp [hf, h0])
  have hh' : h = 0 := by
    rw [hH.toIsFlexiblePrice.apply_eq_zero_of_trivial_of_subsingleton hT] at hh
    exact (WithBot.coe_inj.1 hh).symm
  -- The sampled places: `P_v(T) / e_v ≥ log₂ max_x |f x|_v`, read at an entry of largest `|·|_v`.
  have hfin (v) (hv : v ∈ s) :
      logb 2 (⨆ x, normAbs (.inl v) (f x)) ≤ (p v - h) / e v := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hf0
    have : Nonempty (∀ x, Fin (T.dim x)) := ⟨y⟩
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x => normAbs (.inl v) (f x)
    have hfx₀ : f x₀ ≠ 0 := fun h0 =>
      (normAbs_pos (.inl v) hy).not_ge ((hx₀ y).trans_eq (by rw [h0, map_zero]))
    have hTx₀ : T.coeff x₀ ≠ 0 := by rwa [hf, map_ne_zero]
    have h1 := logb_abv_coeff_le_entrySize (v := u v) hTx₀
    rw [← (hP v hv).isLocalPrice.toIsFlexiblePrice.apply_eq_entrySize_of_subsingleton, hp v hv,
      WithBot.coe_le_coe, hf, (hP v hv).map_apply,
      logb_rpow_eq_mul_logb_of_pos (normAbs_pos _ hfx₀)] at h1
    rw [le_antisymm (ciSup_le hx₀) (Finite.le_ciSup (fun x => normAbs (.inl v) (f x)) x₀),
      hh', sub_zero, le_div_iff₀ (he v hv), mul_comm]
    exact h1
  -- The logarithmic Euclidean height of `f`, which is nonnegative, bounds the sum from below.
  have h0 := logb_nonneg one_lt_two (one_le_height2_of_ne_zero hf0)
  have h1 := logb_height2_le_arch_add_sum (S := s) fun v _ x =>
    normAbs_inl_le_one_of_isIntegral v (hfi x)
  linarith [Finset.sum_le_sum hfin]

end TauCeti
