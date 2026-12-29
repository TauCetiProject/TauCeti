/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Countable
public import TauCeti.Probability.FiniteGroup.UpperBoundLemma

/-!
# The upper bound lemma for measures constant on conjugacy classes

Let `μ` be a measure on a finite group `G` whose masses `μ(g) = μ.real {g}` are constant on
conjugacy classes. For an irreducible complex character `χ` write
`μ̂(χ) = ∑_g μ(g) χ(g)` and `r_χ = μ̂(χ) / χ(1)`. The element `∑_g μ(g) g` of the group algebra is
central, so it acts on an irreducible representation affording `χ` by the scalar `r_χ`
(`Representation.sum_mul_character_mul_mul_character_one`). Two consequences are proved
here.

* Convolution multiplies these scalars: `∑_g (ν ∗ₘ μ)(g) χ(g) · χ(1) = ν̂(χ) μ̂(χ)`
  (`MeasureTheory.Measure.sum_measureReal_mconv_mul_irreducibleCharacter`), so the convolution
  power `μ^{*t}` has `∑_g μ^{*t}(g) χ(g) = χ(1) r_χ^t`
  (`MeasureTheory.Measure.sum_measureReal_mconvolutionPower_mul_irreducibleCharacter`).
* The term of `χ` in the Plancherel sum is `|μ̂(χ)|²`
  (`MeasureTheory.Measure.plancherelSum_eq_sum_sq_norm`).

Together with Plancherel's identity and the upper bound lemma of Diaconis and Shahshahani
(`MeasureTheory.Measure.card_mul_sum_sq_sub_inv_card_eq_plancherelSum`,
`MeasureTheory.Measure.four_mul_sq_tvDist_div_two_le_re_plancherelSum`), they give, for a
probability measure `μ` constant on conjugacy classes and every `t`,

`|G| ∑_g (μ^{*t}(g) − 1/|G|)² = ∑_{χ ≠ 1} χ(1)² |r_χ|^(2t)`

(`MeasureTheory.Measure.card_mul_sum_sq_mconvolutionPower_sub_inv_card_eq`) and the bound
`4 ‖μ^{*t} − U‖² ≤ ∑_{χ ≠ 1} χ(1)² |r_χ|^(2t)` on the total variation distance to the uniform law
(`MeasureTheory.Measure.four_mul_sq_tvDist_mconvolutionPower_div_two_le`). Here
`‖μ^{*t} − U‖ = tvDist μ^{*t} U / 2` is the total variation distance normalized to lie in `[0, 1]`,
and `μ^{*t}` is the law after `t` steps of the random walk on `G` driven by `μ`. On a commutative
group every measure is constant on conjugacy classes and every `χ(1)` is `1`, so the identity reads
`|G| ∑_g (μ^{*t}(g) − 1/|G|)² = ∑_{χ ≠ 1} |μ̂(χ)|^(2t)`
(`MeasureTheory.Measure.card_mul_sum_sq_mconvolutionPower_sub_inv_card_eq_of_isMulCommutative`).
The modulus
`|r_χ|` is needed: `r_χ` need not be real, and on the cyclic group of order `3` with `μ` the point
mass at a generator the squares `r_χ²` of the two nontrivial characters sum to `-1`. Constancy on
conjugacy classes is needed too: for the point mass at `g` and `t = 1` the two sides of the identity
are `|G| − 1` and `|G| / |C| − 1`, where `C` is the conjugacy class of `g`
(`MeasureTheory.Measure.sum_characterDegree_sq_mul_dirac`).

## References

* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346: Theorem 9.1 on p. 326,
  with the scalar form of the Fourier transform of a central measure on p. 325, and (8.3) on p. 317
  for commutative groups.
* P. Diaconis, *Group representations in probability and statistics*, IMS Lecture Notes 11
  (1988), Chapter 3.
-/

public section

open Finset

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G]

/-- The scalar action of a central element, read on the masses of a measure constant on conjugacy
classes: `(∑_g ν(g) χ(x g)) χ(1) = ν̂(χ) χ(x)`. -/
private theorem sum_measureReal_mul_irreducibleCharacter_mul {ν : Measure G}
    (hν : ∀ g h, ν {h * g * h⁻¹} = ν {g}) (i : Fin (Nat.card (ConjClasses G))) (x : G) :
    (∑ g, (ν.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i (x * g)) *
        TauCeti.irreducibleCharacter ℂ i 1 =
      (∑ g, (ν.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g) *
        TauCeti.irreducibleCharacter ℂ i x := by
  have hf : (fun g => (ν.real {g} : ℂ)) ∈ TauCeti.ClassFunction ℂ G :=
    TauCeti.ClassFunction.mem_iff.2 fun g h => by simp only [measureReal_def, hν]
  simpa using (TauCeti.irreducibleRepresentation ℂ i).sum_mul_character_mul_mul_character_one
    ⟨_, hf⟩ x

/-- **The Plancherel sum of a measure constant on conjugacy classes**: the term of each nontrivial
irreducible character `χ` is `|ν̂(χ)|²`, where `ν̂(χ) = ∑_g ν(g) χ(g)`. -/
theorem plancherelSum_eq_sum_sq_norm (ν : Measure G) (hν : ∀ g h, ν {h * g * h⁻¹} = ν {g}) :
    open scoped Classical in
    plancherelSum ν = ∑ i with TauCeti.irreducibleCharacter ℂ i ≠ 1,
      ((‖∑ g, (ν.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [plancherelSum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- The sum over `h` is the action of the central element `∑_h ν(h) h` at `k⁻¹`, and
  -- `χ(k⁻¹)` is the conjugate of `χ(k)`.
  have hk (k : G) : TauCeti.irreducibleCharacter ℂ i 1 *
      ∑ h, ((ν.real {h} * ν.real {k} : ℝ) : ℂ) * TauCeti.irreducibleCharacter ℂ i (h * k⁻¹) =
        (ν.real {k} : ℂ) * (starRingEnd ℂ) (TauCeti.irreducibleCharacter ℂ i k) *
          ∑ g, (ν.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g := by
    have h := sum_measureReal_mul_irreducibleCharacter_mul hν i k⁻¹
    simp_rw [← TauCeti.character_irreducibleRepresentation ℂ i,
      Representation.char_mul_comm _ _ k⁻¹] at h ⊢
    simp_rw [TauCeti.character_irreducibleRepresentation ℂ i] at h ⊢
    rw [TauCeti.conj_irreducibleCharacter]
    simp_rw [Complex.ofReal_mul, mul_right_comm _ (ν.real {k} : ℂ), ← Finset.sum_mul]
    linear_combination (ν.real {k} : ℂ) * h
  have hconj : ∑ k, (ν.real {k} : ℂ) * (starRingEnd ℂ) (TauCeti.irreducibleCharacter ℂ i k) =
      (starRingEnd ℂ) (∑ g, (ν.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g) := by
    simp only [_root_.map_sum, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [hk]
  rw [← Finset.sum_mul, hconj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

variable [MeasurableSingletonClass G]

/-- **Convolution multiplies the Fourier coefficients of a measure constant on conjugacy classes.**
For finite measures `ν` and `μ` on a finite group, with `μ` constant on conjugacy classes, and an
irreducible character `χ`, `∑_g (ν ∗ₘ μ)(g) χ(g) · χ(1) = ν̂(χ) μ̂(χ)`, where
`ν̂(χ) = ∑_g ν(g) χ(g)`. -/
theorem sum_measureReal_mconv_mul_irreducibleCharacter (ν μ : Measure G) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hμ : ∀ g h, μ {h * g * h⁻¹} = μ {g})
    (i : Fin (Nat.card (ConjClasses G))) :
    (∑ g, ((ν ∗ₘ μ).real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g) *
        TauCeti.irreducibleCharacter ℂ i 1 =
      (∑ g, (ν.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g) *
        ∑ g, (μ.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g := by
  -- Expand the convolution and substitute `g = x y`, so that the inner sum over `y` is the
  -- action of the central element `∑_y μ(y) y`.
  have hx (x : G) : ∑ g, (μ.real {x⁻¹ * g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g =
      ∑ y, (μ.real {y} : ℂ) * TauCeti.irreducibleCharacter ℂ i (x * y) :=
    Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun g => by simp
  simp_rw [measureReal_mconv_singleton, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := sum_measureReal_mul_irreducibleCharacter_mul hμ i y
  rw [← hx] at h
  calc _ = (ν.real {y} : ℂ) * ((∑ x, (μ.real {y⁻¹ * x} : ℂ) * TauCeti.irreducibleCharacter ℂ i x) *
          TauCeti.irreducibleCharacter ℂ i 1) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [h]; ring

/-- **The Fourier coefficients of the convolution powers of a measure constant on conjugacy
classes.** For a finite measure `μ` on a finite group, constant on conjugacy classes, and an
irreducible character `χ`, `∑_g μ^{*t}(g) χ(g) = χ(1) r_χ^t` with `r_χ = ∑_g μ(g) χ(g) / χ(1)`. -/
theorem sum_measureReal_mconvolutionPower_mul_irreducibleCharacter (μ : Measure G)
    [IsFiniteMeasure μ] (hμ : ∀ g h, μ {h * g * h⁻¹} = μ {g})
    (i : Fin (Nat.card (ConjClasses G))) (t : ℕ) :
    ∑ g, ((μ.mconvolutionPower t).real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g =
      TauCeti.irreducibleCharacter ℂ i 1 *
        ((∑ g, (μ.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g) /
          TauCeti.irreducibleCharacter ℂ i 1) ^ t := by
  have hχ : TauCeti.irreducibleCharacter ℂ i 1 ≠ 0 := by
    simpa using (TauCeti.characterDegree_pos ℂ i).ne'
  induction t with
  | zero =>
    rw [mconvolutionPower_zero,
      Finset.sum_eq_single 1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  | succ t ih =>
    have h := sum_measureReal_mconv_mul_irreducibleCharacter (μ.mconvolutionPower t) μ hμ i
    rw [← mconvolutionPower_succ, ih] at h
    rw [← mul_div_cancel_right₀ (∑ g, _) hχ, h, pow_succ]
    field_simp

open scoped Classical in
/-- **Plancherel's identity for the convolution powers of a measure constant on conjugacy
classes.** For a probability measure `μ` on a finite group, constant on conjugacy classes, and
every `t`, `|G| ∑_g (μ^{*t}(g) − 1/|G|)² = ∑_{χ ≠ 1} χ(1)² |r_χ|^(2t)`, the sum over the nontrivial
irreducible characters with `r_χ = ∑_g μ(g) χ(g) / χ(1)`. -/
theorem card_mul_sum_sq_mconvolutionPower_sub_inv_card_eq (μ : Measure G)
    [IsProbabilityMeasure μ] (hμ : ∀ g h, μ {h * g * h⁻¹} = μ {g}) (t : ℕ) :
    (Fintype.card G : ℝ) * ∑ g, ((μ.mconvolutionPower t).real {g} - (Fintype.card G : ℝ)⁻¹) ^ 2 =
      ∑ i with TauCeti.irreducibleCharacter ℂ i ≠ 1, (TauCeti.characterDegree ℂ i : ℝ) ^ 2 *
        ‖(∑ g, (μ.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g) /
          TauCeti.irreducibleCharacter ℂ i 1‖ ^ (2 * t) := by
  apply Complex.ofReal_injective
  rw [card_mul_sum_sq_sub_inv_card_eq_plancherelSum, Complex.ofReal_sum,
    plancherelSum_eq_sum_sq_norm _ (mconvolutionPower_apply_singleton_conj hμ t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_measureReal_mconvolutionPower_mul_irreducibleCharacter μ hμ i t, norm_mul, norm_pow,
    TauCeti.irreducibleCharacter_one, Complex.norm_natCast]
  push_cast
  ring

open scoped Classical in
/-- **The upper bound lemma for the convolution powers of a measure constant on conjugacy
classes.** For a probability measure `μ` on a finite group, constant on conjugacy classes, and
every `t`, `4 ‖μ^{*t} − U‖² ≤ ∑_{χ ≠ 1} χ(1)² |r_χ|^(2t)`, the sum over the nontrivial irreducible
characters with `r_χ = ∑_g μ(g) χ(g) / χ(1)`, where `U` is the uniform law and
`‖μ^{*t} − U‖ = tvDist μ^{*t} U / 2` is the total variation distance normalized to lie in
`[0, 1]`. -/
theorem four_mul_sq_tvDist_mconvolutionPower_div_two_le (μ : Measure G) [IsProbabilityMeasure μ]
    (hμ : ∀ g h, μ {h * g * h⁻¹} = μ {g}) (t : ℕ) :
    4 * (tvDist (μ.mconvolutionPower t) (uniformOfFinset univ) / 2) ^ 2 ≤
      ∑ i with TauCeti.irreducibleCharacter ℂ i ≠ 1, (TauCeti.characterDegree ℂ i : ℝ) ^ 2 *
        ‖(∑ g, (μ.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g) /
          TauCeti.irreducibleCharacter ℂ i 1‖ ^ (2 * t) := by
  have h := four_mul_sq_tvDist_div_two_le_re_plancherelSum (μ.mconvolutionPower t)
  rwa [← card_mul_sum_sq_sub_inv_card_eq_plancherelSum, Complex.ofReal_re,
    card_mul_sum_sq_mconvolutionPower_sub_inv_card_eq μ hμ t] at h

open scoped Classical in
/-- **Plancherel's identity for convolution powers on a commutative group.** On a commutative
finite group every measure is constant on conjugacy classes and every irreducible character has
degree `1`, so for every probability measure `μ` and every `t`,
`|G| ∑_g (μ^{*t}(g) − 1/|G|)² = ∑_{χ ≠ 1} |μ̂(χ)|^(2t)` with `μ̂(χ) = ∑_g μ(g) χ(g)`. -/
theorem card_mul_sum_sq_mconvolutionPower_sub_inv_card_eq_of_isMulCommutative
    [IsMulCommutative G] (μ : Measure G) [IsProbabilityMeasure μ] (t : ℕ) :
    (Fintype.card G : ℝ) * ∑ g, ((μ.mconvolutionPower t).real {g} - (Fintype.card G : ℝ)⁻¹) ^ 2 =
      ∑ i with TauCeti.irreducibleCharacter ℂ i ≠ 1,
        ‖∑ g, (μ.real {g} : ℂ) * TauCeti.irreducibleCharacter ℂ i g‖ ^ (2 * t) := by
  rw [card_mul_sum_sq_mconvolutionPower_sub_inv_card_eq μ
    (fun g h ↦ by rw [mul_comm' h g, mul_inv_cancel_right]) t]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : TauCeti.irreducibleCharacter ℂ i 1 = 1 :=
    TauCeti.apply_one_eq_one_of_mem_irreducibleCharacters_of_isMulCommutative
      (TauCeti.irreducibleCharacter_mem ℂ i)
  have hd : TauCeti.characterDegree ℂ i = 1 := by
    exact_mod_cast (TauCeti.irreducibleCharacter_one ℂ i).symm.trans h1
  rw [h1, hd, div_one, Nat.cast_one, one_pow, one_mul]

open scoped Classical in
/-- **Plancherel's identity for a point mass, compared with the class function form.** At time `1`
the left side of Plancherel's identity for the convolution powers of the point mass at `g` is
`|G| - 1`, while the sum over the characters is `|G| / |C| - 1` for the conjugacy class `C` of `g`.
So the class function form fails when `C` has more than one element. -/
theorem sum_characterDegree_sq_mul_dirac (g : G) :
    (Fintype.card G : ℝ) * ∑ x, (((dirac g).mconvolutionPower 1).real {x} -
        (Fintype.card G : ℝ)⁻¹) ^ 2 = Fintype.card G - 1 ∧
      ∑ i with TauCeti.irreducibleCharacter (G := G) ℂ i ≠ 1,
        (TauCeti.characterDegree ℂ i : ℝ) ^ 2 *
          ‖(∑ x, ((dirac g).real {x} : ℂ) * TauCeti.irreducibleCharacter ℂ i x) /
            TauCeti.irreducibleCharacter ℂ i 1‖ ^ (2 * 1) =
        Nat.card G / Nat.card (ConjClasses.mk g).carrier - 1 := by
  constructor
  · rw [mconvolutionPower_one]
    apply Complex.ofReal_injective
    rw [card_mul_sum_sq_sub_inv_card_eq_plancherelSum, plancherelSum_dirac]
    push_cast
    rfl
  · have hnorm := (ConjClasses.mk g).sum_norm_characterTable_sq
    simp only [TauCeti.characterTable_apply] at hnorm
    have h := TauCeti.sum_irreducibleCharacter_ne_one (G := G) ℂ fun χ ↦ ‖χ g‖ ^ 2
    rw [hnorm, Pi.one_apply, norm_one, one_pow] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : (TauCeti.characterDegree (G := G) ℂ i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (TauCeti.characterDegree_pos ℂ i).ne'
    simp_rw [← Complex.real_smul, ← integral_fintype .of_finite, integral_dirac]
    rw [TauCeti.irreducibleCharacter_one, norm_div, Complex.norm_natCast, mul_one, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero 2 hd)]

end MeasureTheory.Measure
