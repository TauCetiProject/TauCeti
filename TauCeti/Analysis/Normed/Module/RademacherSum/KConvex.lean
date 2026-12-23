/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.Projection
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.Normed.Module.RademacherSum.Duality
import TauCeti.Analysis.Normed.Module.RademacherSum.FiniteTest
import TauCeti.Analysis.Normed.Module.RademacherSum.L1
import TauCeti.Analysis.Normed.Module.RademacherSum.SimpleRandomWalk
import TauCeti.Data.ENNReal.Holder

/-!
# Bounded Rademacher projections exclude `ℓ¹` blocks

On the sign cube `ι → ZMod 2` with `n` coordinates, consider the diagonal function sending a
point `x` to the unit vector `δₓ` of `ℓ¹` over the cube. It has norm one at every point. Its
first-order Rademacher projection sends `x` to the function `y ↦ 2⁻ⁿ ∑ i, rᵢ(x) rᵢ(y)`, whose
`ℓ¹` norm is the mean absolute value `𝔼 |ε₁ + ⋯ + εₙ|` of a sum of `n` independent signs, at
every point. By Szarek's form of Khintchine's inequality this is at least `√(n / 2)`. Hence at
every exponent the Rademacher projection on `ℓ¹` of a cube with `n` coordinates has norm at
least `√(n / 2)`.

The estimate transfers along embeddings: if `ℓ¹` of the cube embeds into a space `E` with lower
and upper bounds `b` and `B`, a bound `C` for the Rademacher projection on `E` gives
`b √(n / 2) ≤ C B`. Consequently a real or complex normed space whose Rademacher projections
are uniformly bounded at one exponent does not contain almost isometric copies of every finite
real `ℓ¹`. Through the finite type test this gives Rademacher type strictly above one. The
Rademacher projection bound passes to the real dual at the conjugate exponent, so the dual also
has nontrivial type, and the space has finite cotype. Uniform boundedness of the Rademacher
projections is K-convexity with respect to real signs, so K-convex spaces have nontrivial type
and finite cotype.

## Main results

* `TauCeti.norm_rademacherProjection_toLp_single`: the projection of the diagonal function has
  norm `𝔼 |ε₁ + ⋯ + εₙ|` at every point.
* `TauCeti.ofReal_sqrt_card_div_two_le_of_rademacherProjection_le`: every bound for the
  Rademacher projection on `ℓ¹` of a cube with `n` coordinates is at least `√(n / 2)`.
* `TauCeti.ofReal_mul_sqrt_card_div_two_le_of_rademacherProjection_le`: a projection bound on a
  space into which `ℓ¹` of the cube embeds is at least `√(n / 2)` up to the distortion.
* `TauCeti.exists_not_finitelyRepresentable_piLp_one_of_rademacherProjection_le`: uniformly
  bounded Rademacher projections exclude almost isometric copies of some finite real `ℓ¹`.
* `TauCeti.exists_nontrivialType_of_rademacherProjection_le` and
  `TauCeti.exists_hasCotype_of_rademacherProjection_le`: such a space has Rademacher type `s` for
  some `1 < s ≤ 2` and finite Rademacher cotype.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, 7.4.10–7.4.12, pp. 114–115.
* S. J. Szarek, *On the best constants in the Khinchin inequality*, Studia Math. 58 (1976),
  197–208.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace TauCeti

section Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first-order Rademacher projection of the diagonal function `x ↦ δₓ`, with values in
`ℓ¹` over the cube, has norm equal to the mean absolute value of a sum of independent signs at
every point. -/
theorem norm_rademacherProjection_toLp_single (x : ι → ZMod 2) :
    ‖rademacherProjection (fun y : ι → ZMod 2 ↦ WithLp.toLp 1 (Pi.single y (1 : ℝ))) x‖ =
      𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| := by
  have hP : rademacherProjection (fun y : ι → ZMod 2 ↦ WithLp.toLp 1 (Pi.single y (1 : ℝ))) x =
      (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ • WithLp.toLp 1 (fun z ↦ ∑ i, walsh {i} (x + z)) := by
    ext z
    simp [rademacherProjection_apply, walshCoeff_eq_inv_card_smul_sum, Pi.single_apply,
      walsh_add, Finset.mul_sum, Finset.smul_sum, mul_left_comm]
  have hcube : (𝔼 z : ι → ZMod 2, |∑ i, walsh {i} z|) = 𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| :=
    (Fintype.expect_equiv (signCubeEquiv ι) _ _ fun ε ↦ by simp).symm
  have hshift : ∑ z, |∑ i, walsh {i} (x + z)| = ∑ z, |∑ i, walsh {i} z| :=
    Equiv.sum_comp (Equiv.addLeft x) fun z ↦ |∑ i, walsh {i} z|
  rw [hP, norm_smul, PiLp.norm_eq_of_L1, ← hcube, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  simp [hshift]

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If real `ℓ¹` over a cube with `n` coordinates embeds linearly into `E` with lower bound `b`
and upper bound `B`, then every bound `C` for the Rademacher projection on `E`-valued functions
on that cube satisfies `b √(n / 2) ≤ C B`. The exponent may be any nonzero extended real. -/
theorem ofReal_mul_sqrt_card_div_two_le_of_rademacherProjection_le {p C : ℝ≥0∞} (hp : p ≠ 0)
    (hC : ∀ f : (ι → ZMod 2) → E,
      eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ))
    (T : PiLp 1 (fun _ : ι → ZMod 2 ↦ ℝ) →ₗ[ℝ] E) {b B : ℝ}
    (hb : ∀ a, b * ‖a‖ ≤ ‖T a‖) (hB : ∀ a, ‖T a‖ ≤ B * ‖a‖) :
    ENNReal.ofReal (b * √(Fintype.card ι / 2 : ℝ)) ≤ C * ENNReal.ofReal B := by
  let μ : Measure (ι → ZMod 2) := uniformOn Set.univ
  let f : (ι → ZMod 2) → PiLp 1 (fun _ : ι → ZMod 2 ↦ ℝ) := fun y ↦ WithLp.toLp 1 (Pi.single y 1)
  let A : ℝ := 𝔼 ε : ι → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)|
  have hf (y : ι → ZMod 2) : ‖f y‖ = 1 := by simp [f]
  have hμ : μ ≠ 0 := IsProbabilityMeasure.ne_zero _
  rcases lt_or_ge b 0 with hb0 | hb0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hb0.le (Real.sqrt_nonneg _))]
    exact zero_le
  have hB0 : 0 ≤ B := by simpa [hf] using (norm_nonneg _).trans (hB (f 0))
  -- The projection of `T ∘ f` has norm at least `b * A` at every point.
  have hlow : ENNReal.ofReal (b * A) ≤ eLpNorm (rademacherProjection fun y ↦ T (f y)) p μ := by
    rcases le_or_gt (b * A) 0 with hbA | hbA
    · simp [ENNReal.ofReal_of_nonpos hbA]
    calc ENNReal.ofReal (b * A) = eLpNorm (fun _ : ι → ZMod 2 ↦ b * A) p μ := by
          rw [eLpNorm_const _ hp hμ]
          simp [μ, Real.eNorm_of_nonneg hbA.le]
      _ ≤ eLpNorm (rademacherProjection fun y ↦ T (f y)) p μ := by
          refine eLpNorm_mono_eNorm .of_discrete fun x ↦ eNorm_le_iff_norm_le.2 ?_
          rw [← T.map_rademacherProjection, Real.norm_of_nonneg hbA.le]
          simpa only [f, A, norm_rademacherProjection_toLp_single] using
            hb (rademacherProjection f x)
  -- The function `T ∘ f` has norm at most `B` at every point.
  have hup : eLpNorm (fun y ↦ T (f y)) p μ ≤ ENNReal.ofReal B := by
    calc eLpNorm (fun y ↦ T (f y)) p μ ≤ eLpNorm (fun _ : ι → ZMod 2 ↦ B) p μ :=
          eLpNorm_mono_eNorm .of_discrete fun y ↦ eNorm_le_iff_norm_le.2 <| by
            simpa [hf, Real.norm_of_nonneg hB0] using hB (f y)
      _ = ENNReal.ofReal B := by
          rw [eLpNorm_const _ hp hμ]
          simp [μ, Real.eNorm_of_nonneg hB0]
  calc ENNReal.ofReal (b * √(Fintype.card ι / 2 : ℝ)) ≤ ENNReal.ofReal (b * A) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left sqrt_card_div_two_le_expect_abs_sum_units hb0)
    _ ≤ eLpNorm (rademacherProjection fun y ↦ T (f y)) p μ := hlow
    _ ≤ C * eLpNorm (fun y ↦ T (f y)) p μ := hC _
    _ ≤ C * ENNReal.ofReal B := mul_le_mul' le_rfl hup

/-- Every bound `C` for the Rademacher projection on functions on a cube with `n` coordinates
with values in real `ℓ¹` over that cube satisfies `√(n / 2) ≤ C`, at every nonzero exponent. -/
theorem ofReal_sqrt_card_div_two_le_of_rademacherProjection_le {p C : ℝ≥0∞} (hp : p ≠ 0)
    (hC : ∀ f : (ι → ZMod 2) → PiLp 1 (fun _ : ι → ZMod 2 ↦ ℝ),
      eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ)) :
    ENNReal.ofReal √(Fintype.card ι / 2 : ℝ) ≤ C := by
  simpa using ofReal_mul_sqrt_card_div_two_le_of_rademacherProjection_le hp hC LinearMap.id
    (b := 1) (B := 1) (fun a ↦ by simp) (fun a ↦ by simp)

end Diagonal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the Rademacher projections on `E`-valued functions on the finite sign cubes are uniformly
bounded at one nonzero exponent, then some finite real `ℓ¹` of dimension at least two is not
finitely representable in `E`. -/
theorem exists_not_finitelyRepresentable_piLp_one_of_rademacherProjection_le {p : ℝ≥0∞}
    (hp : p ≠ 0)
    (h : ∃ C : ℝ≥0, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → E),
      eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ)) :
    ∃ n : ℕ, 1 < n ∧ ¬ FinitelyRepresentable ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) E := by
  obtain ⟨C, hC⟩ := h
  -- On a cube with `k` coordinates the projection on `ℓ¹` of the cube has norm at least
  -- `√(k / 2)`, which exceeds `3 C` for this `k`.
  let k : ℕ := ⌈18 * (C : ℝ) ^ 2⌉₊ + 1
  have hk : 3 * (C : ℝ) < √(k / 2 : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]
    have := Nat.le_ceil (18 * (C : ℝ) ^ 2)
    push_cast [k]
    nlinarith
  refine ⟨2 ^ k, Nat.one_lt_two_pow (Nat.succ_ne_zero _), fun hF ↦ ?_⟩
  have hcard : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by simp
  let e : PiLp 1 (fun _ : Fin k → ZMod 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin (2 ^ k) ↦ ℝ) :=
    LinearIsometryEquiv.piLpCongrLeft 1 ℝ ℝ (Fintype.equivFinOfCardEq hcard)
  obtain ⟨T, hT⟩ := (e.toLinearIsometry.finitelyRepresentable.trans hF).exists_continuousLinearMap
    ⊤ (ε := 1 / 2) (by norm_num)
  have hbound := ofReal_mul_sqrt_card_div_two_le_of_rademacherProjection_le hp (hC k)
    ((T : (⊤ : Submodule ℝ (PiLp 1 (fun _ : Fin k → ZMod 2 ↦ ℝ))) →ₗ[ℝ] E) ∘ₗ
      Submodule.topEquiv.symm.toLinearMap)
    (fun a ↦ by simpa using (hT (Submodule.topEquiv.symm a)).1)
    (fun a ↦ by simpa using (hT (Submodule.topEquiv.symm a)).2)
  rw [Fintype.card_fin, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hbound
  nlinarith [Real.sqrt_nonneg (k / 2 : ℝ)]

/-- A space whose Rademacher projections on the finite sign cubes are uniformly bounded at one
nonzero exponent has Rademacher type `s` for some `1 < s ≤ 2`. Completeness is not needed. -/
theorem exists_nontrivialType_of_rademacherProjection_le {p : ℝ≥0∞} (hp : p ≠ 0)
    (h : ∃ C : ℝ≥0, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → E),
      eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ)) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∃ T : ℝ≥0, HasType E (.ofReal s) T := by
  obtain ⟨n, hn, hF⟩ := exists_not_finitelyRepresentable_piLp_one_of_rademacherProjection_le hp h
  exact exists_nontrivialType_of_typeConstant_lt_sqrt hn
    (rademacherTypeConstant_lt_sqrt_of_not_finitelyRepresentable hF)

/-- A space whose Rademacher projections on the finite sign cubes are uniformly bounded at one
nonzero exponent has Rademacher cotype `q` for some finite `q ≥ 2`. Completeness is not
needed. -/
theorem exists_hasCotype_of_rademacherProjection_le {p : ℝ≥0∞} (hp : p ≠ 0)
    (h : ∃ C : ℝ≥0, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → E),
      eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
        C * eLpNorm f p (uniformOn Set.univ)) :
    ∃ q : ℝ, 2 ≤ q ∧ ∃ K : ℝ≥0, HasCotype E (.ofReal q) K := by
  obtain ⟨C, hC⟩ := h
  wlog hp1 : 1 ≤ p generalizing p C
  · -- Below one, Kahane's inequality moves the bound to the exponent two.
    exact this two_ne_zero (kahaneConst p.toReal (2 : ℝ≥0∞).toReal * C)
      (fun n f ↦ by
        simpa only [ENNReal.coe_mul] using eLpNorm_rademacherProjection_le_of_exponent_le
          (pos_iff_ne_zero.2 hp) ((not_le.1 hp1).le.trans one_le_two) ENNReal.ofNat_ne_top
          (hC n) f)
      one_le_two
  let p' := p.conjExponent
  have : p.HolderConjugate p' := .conjExponent hp1
  -- The bound passes to the real dual at the conjugate exponent, so the dual has nontrivial type.
  obtain ⟨s, hs, hs2, T, hT⟩ := exists_nontrivialType_of_rademacherProjection_le
    (E := StrongDual ℝ E) (p := p') (ENNReal.HolderConjugate.pos p' p).ne'
    ⟨C, fun n ↦ (rademacherProjection_bound_dual_iff (p := p) (q := p')).mpr (hC n)⟩
  have hss : s.HolderConjugate s.conjExponent := .conjExponent hs
  have : (ENNReal.ofReal s).HolderConjugate (.ofReal s.conjExponent) := hss.ennrealOfReal
  have h2 := ENNReal.HolderConjugate.two_le (p := .ofReal s) (q := .ofReal s.conjExponent)
    (by simpa using ENNReal.ofReal_le_ofReal hs2)
  exact ⟨s.conjExponent, by simpa using h2, T, hT.hasCotype_of_dual⟩

end TauCeti
