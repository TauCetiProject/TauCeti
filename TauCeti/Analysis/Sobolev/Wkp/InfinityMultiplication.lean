/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Sobolev.Wkp.BilinOfAeMul
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Convex

/-!
# Multiplication in `W^{k,∞}(Ω)`

For every open set `Ω` of a finite-dimensional real inner product space and every order `k`, the
Sobolev space `W^{k,∞}(Ω)` is closed under pointwise multiplication, and multiplication is a
bounded bilinear map `W^{k,∞}(Ω) × W^{k,∞}(Ω) → W^{k,∞}(Ω)`
(`TauCeti.Wkp.mulTopL`). This is the endpoint `p = ∞` of the algebra property of `W^{k,p}` for
`k > n / p`: at `p = ∞` the condition holds at every order, including `k = 0`, where the space is
`L^∞(Ω)`. Neither boundedness nor boundary regularity of `Ω` is assumed.

More generally, multiplication by an element of `W^{k,∞}(Ω)` preserves `W^{k,p}(Ω)` for every
`1 ≤ p ≤ ∞` (`TauCeti.Wkp.exists_value_ae_eq_mul_top`). This is how coefficients with `k` bounded
weak derivatives act on Sobolev functions of order `k`, as the lower-order coefficients of an
elliptic equation do in the interior regularity bootstrap.

A positive-order element of `W^{k,∞}(Ω)` has a representative that is locally Lipschitz on `Ω`,
the precise representative of its first-order part
(`TauCeti.W1p.locallyLipschitzOn_preciseRepresentative`), whose classical directional derivatives
are almost everywhere its weak ones (`TauCeti.W1p.lineDeriv_preciseRepresentative_ae_eq`). The
Leibniz rule with a locally Lipschitz factor (`TauCeti.HasWeakLineDerivOn.locallyLipschitzOn_smul`)
then gives the weak Leibniz rule `∂ᵥ(u w) = (∂ᵥu) w + u (∂ᵥw)`
(`TauCeti.Wkp.hasWeakLineDerivOn_value_mul_top`), where the other factor `u` may lie in any
`W^{k+1,p}(Ω)`. Higher orders follow by induction, describing `W^{k+1,p}` by first derivatives
(`TauCeti.Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn`): both terms of the Leibniz rule
are products of an element of `W^{k,p}` and an element of `W^{k,∞}`. The factor in `W^{k,∞}` is
bounded, so Hölder's inequality with the exponents `p` and `∞` keeps every product in `Lᵖ`, and no
interpolation inequality is needed. Boundedness of the bilinear map comes from the
closed graph theorem, through the shared construction `TauCeti.Wkp.bilinOfAeMul`.

The closed graph theorem gives no control of the constant. The same induction does: in dimension
`n`, the Sobolev seminorms of the product satisfy the **Leibniz estimate**

`|u w|_{j,p} ≤ n ^ j ∑_{i ≤ j} (j choose i) |w|_{i,∞} |u|_{j-i,p}`

(`TauCeti.Wkp.seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul`), with a constant independent
of `Ω` and every term of total order `j`. This is the form in which a coefficient with bounded
derivatives multiplies a Sobolev function in estimates that must be invariant under dilations, such
as interior regularity estimates on balls whose constants depend only on dimensionless combinations
of the coefficient bounds and the radius.

## Main declarations

* `TauCeti.Wkp.hasWeakLineDerivOn_value_mul_top`: the weak Leibniz rule for the product of a
  positive-order element of `W^{k,p}(Ω)` and one of `W^{k,∞}(Ω)`, possibly of different orders.
* `TauCeti.Wkp.exists_value_ae_eq_mul_top`: the product of an element of `W^{k,p}(Ω)` and one of
  `W^{k,∞}(Ω)` lies in `W^{k,p}(Ω)`; for `p = ∞`, `W^{k,∞}(Ω)` is closed under multiplication.
* `TauCeti.Wkp.seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul`: the Leibniz estimate for
  the seminorms of such a product.
* `TauCeti.Wkp.mulTopL`: multiplication on `W^{k,∞}(Ω)` as a bounded bilinear map, characterized
  by `TauCeti.Wkp.value_mulTopL_ae` and `TauCeti.Wkp.eq_mulTopL_iff`.
* `TauCeti.Wkp.mulTopL_comm`, `TauCeti.Wkp.mulTopL_assoc`: the product is commutative and
  associative.
* `TauCeti.Wkp.lowerOrder_mulTopL`: it commutes with forgetting the highest derivative.
* `TauCeti.Wkp.lineDerivL_mulTopL`: the Leibniz rule for the bundled product.

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 4.39.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  §4.2.3 (Lipschitz functions and `W^{1,∞}`).

The induction on the order is adapted from Tau Ceti contribution
[#1135](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1135),
*multiplication in `W^{k,p}(ℝⁿ)` for `p > n` at every order*.
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti

namespace Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The weak Leibniz rule -/

/-- **The weak Leibniz rule with a factor in `W^{k,∞}(Ω)`.** The product of `u ∈ W^{i+1,p}(Ω)`
and `w ∈ W^{m+1,∞}(Ω)` has, in every direction `v`, the weak derivative `(∂ᵥu) w + u (∂ᵥw)`. -/
theorem hasWeakLineDerivOn_value_mul_top {i m : ℕ} (u : Wkp mu Omega p (i + 1))
    (w : Wkp mu Omega ∞ (m + 1)) (v : E) :
    HasWeakLineDerivOn mu Omega (fun x => value (i + 1) u x * value (m + 1) w x)
      (fun x => value i (lineDerivL v i u) x * value (m + 1) w x +
        value (i + 1) u x * value m (lineDerivL v m w) x) v := by
  -- The precise representative `ψ` of `w` is locally Lipschitz, equal to `w` almost everywhere,
  -- and its classical directional derivative is almost everywhere `∂ᵥw`.
  have hll := W1p.locallyLipschitzOn_preciseRepresentative (firstOrder m w)
  have hψ := W1p.ae_eq_preciseRepresentative (firstOrder m w)
  have hdψ := W1p.lineDeriv_preciseRepresentative_ae_eq (firstOrder m w) v
  have hgrad := ((W1p.hasWeakFDerivOn (firstOrder m w)).hasWeakLineDerivOn v).ae_eq
    (by simpa only [value_firstOrder] using hasWeakLineDerivOn_lineDerivL v m w)
  rw [value_firstOrder] at hll hψ hdψ
  refine (((hasWeakLineDerivOn_lineDerivL v i u).locallyLipschitzOn_smul hll).congr_ae
    ?_).congr_ae_deriv ?_
  · filter_upwards [hψ] with x hx
    rw [smul_eq_mul, ← hx, mul_comm]
  · filter_upwards [hψ, hdψ, hgrad] with x hx hdx hgx
    rw [smul_eq_mul, smul_eq_mul, ← hx, hdx, ← innerSL_apply_apply ℝ, hgx]
    ring

/-- The weak Leibniz rule with the two products on the right represented by elements `z₁` and
`z₂` of `W^{k,p}(Ω)`. -/
private theorem hasWeakLineDerivOn_value_mul_top_of_value_ae_eq {k : ℕ}
    (u : Wkp mu Omega p (k + 1)) (w : Wkp mu Omega ∞ (k + 1)) (v : E) {z₁ z₂ : Wkp mu Omega p k}
    (hz₁ : (value k z₁ : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k (lineDerivL v k u) x * value k (lowerOrder k w) x)
    (hz₂ : (value k z₂ : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k (lowerOrder k u) x * value k (lineDerivL v k w) x) :
    HasWeakLineDerivOn mu Omega (fun x => value (k + 1) u x * value (k + 1) w x)
      (value k (z₁ + z₂)) v := by
  refine (hasWeakLineDerivOn_value_mul_top u w v).congr_ae_deriv ?_
  filter_upwards [hz₁, hz₂, value_add_ae k z₁ z₂] with x h₁ h₂ h₃
  rw [h₃, Pi.add_apply, h₁, h₂, ← value_succ, ← value_succ]

/-! ### Products of every order -/

/-- The pointwise product of an `Lᵖ` value and an `L^∞` value is in `Lᵖ`. -/
private theorem memLp_value_mul_top {i m : ℕ} (u : Wkp mu Omega p i) (w : Wkp mu Omega ∞ m) :
    MemLp (fun x => value i u x * value m w x) p (mu.restrict Omega) :=
  (Lp.memLp (value i u)).mul (Lp.memLp (value m w))

/-- **Multiplication by `W^{k,∞}(Ω)` preserves `W^{k,p}(Ω)`.** For `u ∈ W^{k,p}(Ω)` and
`w ∈ W^{k,∞}(Ω)` some element of `W^{k,p}(Ω)` has value `u w` almost everywhere on `Ω`. For
`p = ∞` this says that `W^{k,∞}(Ω)` is closed under multiplication. -/
theorem exists_value_ae_eq_mul_top : ∀ (k : ℕ) (u : Wkp mu Omega p k) (w : Wkp mu Omega ∞ k),
    ∃ z : Wkp mu Omega p k,
      (value k z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value k u x * value k w x
  | 0, u, w => ⟨(memLp_value_mul_top u w).toLp _, by
      rw [value_zero]
      exact (memLp_value_mul_top u w).coeFn_toLp⟩
  | k + 1, u, w => by
    -- By the Leibniz rule each directional derivative of `u w` is a sum of two products of
    -- an element of `W^{k,p}(Ω)` and one of `W^{k,∞}(Ω)`, which lie in `W^{k,p}(Ω)` by induction.
    have hd : ∀ v : E, ∃ d : Wkp mu Omega p k, HasWeakLineDerivOn mu Omega
        (fun x => value (k + 1) u x * value (k + 1) w x) (value k d) v := by
      intro v
      obtain ⟨z₁, hz₁⟩ := exists_value_ae_eq_mul_top k (lineDerivL v k u) (lowerOrder k w)
      obtain ⟨z₂, hz₂⟩ := exists_value_ae_eq_mul_top k (lowerOrder k u) (lineDerivL v k w)
      exact ⟨z₁ + z₂, hasWeakLineDerivOn_value_mul_top_of_value_ae_eq u w v hz₁ hz₂⟩
    choose d hd using hd
    exact exists_value_ae_eq_of_forall_hasWeakLineDerivOn k (memLp_value_mul_top u w) d hd

/-! ### The Leibniz estimate -/

/-- Hölder's inequality with the exponents `∞` and `p` for the values of a product. -/
private theorem norm_value_le_of_value_ae_eq_mul {i m l : ℕ} {u : Wkp mu Omega p i}
    {w : Wkp mu Omega ∞ m} {z : Wkp mu Omega p l}
    (hz : (value l z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value i u x * value m w x) :
    ‖value l z‖ ≤ ‖value m w‖ * ‖value i u‖ := by
  have h := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (μ := mu.restrict Omega) p
    (Lp.aestronglyMeasurable (value m w)) (f := value i u)
  have he : eLpNorm (value l z) p (mu.restrict Omega) =
      eLpNorm ((value m w : E → ℝ) • (value i u : E → ℝ)) p (mu.restrict Omega) :=
    eLpNorm_congr_ae (hz.trans (.of_forall fun x => by simp [mul_comm]))
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, he, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)) h

/-- The directional derivative of a product splits into two products, by the weak Leibniz rule. -/
private theorem lineDerivL_eq_add_of_value_ae_eq_mul {k : ℕ} {u : Wkp mu Omega p (k + 1)}
    {w : Wkp mu Omega ∞ (k + 1)} {z : Wkp mu Omega p (k + 1)}
    (hz : (value (k + 1) z : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value (k + 1) u x * value (k + 1) w x) (v : E) {z₁ z₂ : Wkp mu Omega p k}
    (hz₁ : (value k z₁ : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k (lineDerivL v k u) x * value k (lowerOrder k w) x)
    (hz₂ : (value k z₂ : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k (lowerOrder k u) x * value k (lineDerivL v k w) x) :
    lineDerivL v k z = z₁ + z₂ :=
  lineDerivL_eq_of_hasWeakLineDerivOn
    ((hasWeakLineDerivOn_value_mul_top_of_value_ae_eq u w v hz₁ hz₂).congr_ae hz.symm)

/-- The Leibniz estimate for the top seminorm, by induction on the order. -/
private theorem seminorm_self_le_of_value_ae_eq_mul : ∀ (k : ℕ) {u : Wkp mu Omega p k}
    {w : Wkp mu Omega ∞ k} {z : Wkp mu Omega p k} {A B : ℕ → ℝ},
    (value k z : E → ℝ) =ᵐ[mu.restrict Omega] (fun x => value k u x * value k w x) →
    (∀ i (hi : i ≤ k), seminorm k i hi w ≤ A i) → (∀ j (hj : j ≤ k), seminorm k j hj u ≤ B j) →
    seminorm k k le_rfl z ≤ (Module.finrank ℝ E : ℝ) ^ k *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * B (k - i)
  | 0, u, w, z, A, B, hz, hA, hB => by
      have hA0 : ‖value 0 w‖ ≤ A 0 := (seminorm_zero_apply 0 le_rfl w).symm.trans_le (hA 0 le_rfl)
      have hB0 : ‖value 0 u‖ ≤ B 0 := (seminorm_zero_apply 0 le_rfl u).symm.trans_le (hB 0 le_rfl)
      rw [seminorm_zero_apply]
      refine ((norm_value_le_of_value_ae_eq_mul hz).trans
        (mul_le_mul hA0 hB0 (norm_nonneg _) ((norm_nonneg _).trans hA0))).trans_eq ?_
      simp
  | k + 1, u, w, z, A, B, hz, hA, hB => by
      set b := stdOrthonormalBasis ℝ E
      set n : ℝ := (Module.finrank ℝ E : ℝ)
      -- Each `∂_{bₗ}(u w)` is `(∂_{bₗ}u) w + u (∂_{bₗ}w)`, and the induction hypothesis bounds the
      -- two products with the bounds shifted by one order on one factor.
      have hl : ∀ l, seminorm k k le_rfl (lineDerivL (b l) k z) ≤
          n ^ k * ((∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * B (k - i + 1)) +
            ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A (i + 1) * B (k - i)) := by
        intro l
        obtain ⟨z₁, hz₁⟩ := exists_value_ae_eq_mul_top k (lineDerivL (b l) k u) (lowerOrder k w)
        obtain ⟨z₂, hz₂⟩ := exists_value_ae_eq_mul_top k (lowerOrder k u) (lineDerivL (b l) k w)
        rw [lineDerivL_eq_add_of_value_ae_eq_mul hz (b l) hz₁ hz₂, mul_add]
        refine (map_add_le_add _ _ _).trans (add_le_add ?_ ?_)
        · exact seminorm_self_le_of_value_ae_eq_mul k (A := A) (B := fun j => B (j + 1)) hz₁
            (fun i hi => (seminorm_lowerOrder hi w).trans_le (hA i _)) fun j hj =>
              ((seminorm_lineDerivL_le (b l) hj u).trans_eq (by rw [b.norm_eq_one, one_mul])).trans
                (hB _ _)
        · exact seminorm_self_le_of_value_ae_eq_mul k (A := fun i => A (i + 1)) (B := B) hz₂
            (fun i hi =>
              ((seminorm_lineDerivL_le (b l) hi w).trans_eq (by rw [b.norm_eq_one, one_mul])).trans
                (hA _ _))
            fun j hj => (seminorm_lowerOrder hj u).trans_le (hB j _)
      -- Sum over the basis, then recombine the two sums by Pascal's rule.
      have hpascal := Finset.sum_choose_succ_mul (fun i j => A i * B j) k
      have hshift : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * B (k - i + 1) =
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A i * B (k + 1 - i)) :=
        Finset.sum_congr rfl fun i hi => by
          rw [Finset.mem_range] at hi
          rw [mul_assoc, Nat.sub_add_comm (Nat.lt_succ_iff.mp hi)]
      refine (seminorm_succ_self_le_sum_seminorm_lineDerivL b k z).trans
        ((Finset.sum_le_sum fun l _ => hl l).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hshift]
      simp only [mul_assoc] at hpascal ⊢
      rw [hpascal, pow_succ]
      ring

/-- **The Leibniz estimate with a factor in `W^{k,∞}(Ω)`.** Let `u ∈ W^{k,p}(Ω)`,
`w ∈ W^{k,∞}(Ω)`, and let `z ∈ W^{k,p}(Ω)` be their product, that is, have value `u w` almost
everywhere on `Ω` (`TauCeti.Wkp.exists_value_ae_eq_mul_top`). If the Sobolev seminorms of `w` and
`u` of every order `i ≤ k` are bounded by `A i` and `B i`, then for every `j ≤ k` and in dimension
`n`,

`|u w|_{j,p} ≤ n ^ j ∑_{i ≤ j} (j choose i) A i B (j - i)`.

Taking for `A i` and `B i` the seminorms themselves gives
`|u w|_{j,p} ≤ n ^ j ∑_{i ≤ j} (j choose i) |w|_{i,∞} |u|_{j-i,p}`. The constant depends only on `n`
and `j`, not on `Ω`, and each term of the sum has total order `j`, so the estimate is invariant
under dilations of `Ω`. The factor `n ^ j` comes from assembling a derivative from its directional
derivatives along an orthonormal basis, one order at a time. -/
theorem seminorm_le_pow_mul_sum_choose_mul_of_value_ae_eq_mul {k j : ℕ} (hj : j ≤ k)
    {u : Wkp mu Omega p k} {w : Wkp mu Omega ∞ k} {z : Wkp mu Omega p k} {A B : ℕ → ℝ}
    (hz : (value k z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value k u x * value k w x)
    (hA : ∀ i (hi : i ≤ k), seminorm k i hi w ≤ A i)
    (hB : ∀ i (hi : i ≤ k), seminorm k i hi u ≤ B i) :
    seminorm k j hj z ≤ (Module.finrank ℝ E : ℝ) ^ j *
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i * B (j - i) := by
  rw [← seminorm_toOrderL le_rfl hj]
  refine seminorm_self_le_of_value_ae_eq_mul j (u := toOrderL hj u) (w := toOrderL hj w) ?_
    (fun i hi => ?_) fun i hi => ?_
  · simpa only [value_toOrderL] using hz
  · rw [seminorm_toOrderL]
    exact hA i _
  · rw [seminorm_toOrderL]
    exact hB i _

/-! ### Multiplication as a bounded bilinear map -/

/-- **Multiplication in `W^{k,∞}(Ω)`**, as a bounded bilinear map: there is a constant `C`, the
norm of `mulTopL k`, with `‖u w‖ ≤ C ‖u‖ ‖w‖` (`ContinuousLinearMap.le_opNorm₂`). The value of
`mulTopL k u w` is the pointwise product of the values of `u` and `w`
(`TauCeti.Wkp.value_mulTopL_ae`), and this determines it (`TauCeti.Wkp.eq_mulTopL_iff`). -/
def mulTopL (k : ℕ) : Wkp mu Omega ∞ k →L[ℝ] Wkp mu Omega ∞ k →L[ℝ] Wkp mu Omega ∞ k :=
  bilinOfAeMul k (exists_value_ae_eq_mul_top (p := ∞) k)

/-- The value of the product `mulTopL k u w` is the pointwise product of the values. -/
theorem value_mulTopL_ae (k : ℕ) (u w : Wkp mu Omega ∞ k) :
    (value k (mulTopL k u w) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k u x * value k w x :=
  value_bilinOfAeMul_ae u w

/-- The product `mulTopL k u w` is the unique element of `W^{k,∞}(Ω)` whose value is the pointwise
product of the values of `u` and `w`. -/
theorem eq_mulTopL_iff {k : ℕ} {u w z : Wkp mu Omega ∞ k} :
    z = mulTopL k u w ↔
      (value k z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value k u x * value k w x :=
  eq_bilinOfAeMul_iff

/-- Multiplication in `W^{k,∞}(Ω)` is commutative. -/
theorem mulTopL_comm (k : ℕ) (u w : Wkp mu Omega ∞ k) : mulTopL k u w = mulTopL k w u :=
  bilinOfAeMul_comm u w

/-- Multiplication in `W^{k,∞}(Ω)` is associative. -/
theorem mulTopL_assoc (k : ℕ) (u w z : Wkp mu Omega ∞ k) :
    mulTopL k (mulTopL k u w) z = mulTopL k u (mulTopL k w z) :=
  bilinOfAeMul_assoc u w z

/-- Forgetting the highest derivative commutes with multiplication. -/
theorem lowerOrder_mulTopL (k : ℕ) (u w : Wkp mu Omega ∞ (k + 1)) :
    lowerOrder k (mulTopL (k + 1) u w) = mulTopL k (lowerOrder k u) (lowerOrder k w) := by
  refine eq_mulTopL_iff.2 ?_
  simpa only [← value_succ] using value_mulTopL_ae (k + 1) u w

/-- **The Leibniz rule for `mulTopL`.** The directional derivative of a product in
`W^{k+1,∞}(Ω)` is `∂ᵥ(u w) = (∂ᵥu) w + u (∂ᵥw)`, computed in `W^{k,∞}(Ω)`. -/
theorem lineDerivL_mulTopL (v : E) (k : ℕ) (u w : Wkp mu Omega ∞ (k + 1)) :
    lineDerivL v k (mulTopL (k + 1) u w) =
      mulTopL k (lineDerivL v k u) (lowerOrder k w) +
        mulTopL k (lowerOrder k u) (lineDerivL v k w) := by
  refine lineDerivL_eq_of_hasWeakLineDerivOn (((hasWeakLineDerivOn_value_mul_top u w v).congr_ae
    (value_mulTopL_ae (k + 1) u w).symm).congr_ae_deriv ?_)
  filter_upwards [value_add_ae k (mulTopL k (lineDerivL v k u) (lowerOrder k w))
      (mulTopL k (lowerOrder k u) (lineDerivL v k w)),
    value_mulTopL_ae k (lineDerivL v k u) (lowerOrder k w),
    value_mulTopL_ae k (lowerOrder k u) (lineDerivL v k w)] with x h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, ← value_succ, ← value_succ]

end Wkp

end TauCeti
