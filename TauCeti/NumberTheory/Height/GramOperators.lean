/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Gram.ChainRatio
public import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic

/-!
# Heights of Gram determinant ratios

When the Gram operators of a reference map and a family of comparison maps factor into
ordered products, the height of the Gram determinant ratio is bounded by the sum of the
heights of the individual determinant ratios and the dimension-weighted height of the scalar
ratio. The comparison maps may have different codomains. In the theta-lift application the
factors are Rallis operators, and the individual Gram determinants are computed on other
spaces with the same determinant factors up to a common scale.

The height budget is that of `New.Data.heightLe_chainDeterminant_one_div` in
`grh/src/New/Determinant/Twist/LongForms.lean` of lsernau/grh-lean (revision `72fead1`).
The determinant comparison uses `LinearMap.normDet_sq_div_eq_pow_mul_prod`.

For lifts `Θ_ϑ : Y → V_ϑ`, gluing maps `G_ϑ : F → V_ϑ` and an injective `Θ° : Y → F` with
`c_ϑ G_ϑ* Θ_ϑ = Θ°`, the comparison operators `N G_ϑ G_ϑ*`, `N ≠ 0`, compressed to the ranges of
`Θ_ϑ` have determinants `Δ(ϑ)` with
`normDet (Θ_1) ^ 2 / normDet (Θ_ϑ) ^ 2 = Δ(ϑ) / Δ(1) · (|c_ϑ|² / |c_1|²)^d`, `d = dim Y`.
Bounds on the conjugates of `Δ(1)`, on `Δ(ξ_ι)` at the pairs `ι` and on the height of
the scalar ratios then bound the height of the Gram determinant ratios
(`TauCeti.PrimePadicIso.HeightLe.normDet_sq_div_of_smul_adjoint_comp_eq`). This is adapted from
`New.Data.liftDeterminant_one_div_eq`, `New.Data.heightLe_det_liftCompression_ratio` and
`New.Data.heightLe_liftDeterminant_ratio` in `src/New/OneLift/LiftVolumeHeight.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the maps are theta lifts of good forms
and the determinant bounds come from integrality and size conditions; here the maps are arbitrary
and the two determinant bounds are hypotheses.
-/

public section

namespace TauCeti.PrimePadicIso

/-- Bound the height of the ratio of squared norm determinants, with the reference map `f₀`
in the numerator. The Gram operators are scalar multiples of the ordered products of
`A₀` and `A`. The single-factor determinants `Z₀ j` and `Z j ι` include the same nonzero
normalization `a j`, which cancels from their quotient. The normalizations and the scalar
norms are real numbers; the ratios in the height bounds are embedded in `ℂ`. No
injectivity assumptions are needed for the inequality with totalized division. -/
theorem HeightLe.normDet_sq_div_of_inner_map_map_eq
    {B : ℝ} {c₀ : ℂ} {c : PrimePadicIso → ℂ}
    (hscalar : HeightLe (fun ι ↦ (‖c₀ / c ι‖ : ℂ)) B)
    {U V₀ : Type*} {V : PrimePadicIso → Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀]
    [∀ ι, NormedAddCommGroup (V ι)] [∀ ι, InnerProductSpace ℂ (V ι)]
    (f₀ : U →ₗ[ℂ] V₀) (f : ∀ ι, U →ₗ[ℂ] V ι) {m : ℕ}
    {A₀ : Fin m → Module.End ℂ U} {A : PrimePadicIso → Fin m → Module.End ℂ U}
    {a Z₀ : Fin m → ℝ} {Z : Fin m → PrimePadicIso → ℝ}
    (hf₀ : ∀ x y, inner ℂ (f₀ x) (f₀ y) = c₀ * inner ℂ x ((List.ofFn A₀).prod y))
    (hf : ∀ ι x y, inner ℂ (f ι x) (f ι y) = c ι * inner ℂ x ((List.ofFn (A ι)).prod y))
    (ha : ∀ j, a j ≠ 0)
    (hZ₀ : ∀ j, Z₀ j = a j * ‖(A₀ j).det‖)
    (hZ : ∀ j ι, Z j ι = a j * ‖(A ι j).det‖)
    {C : Fin m → ℝ}
    (hfactor : ∀ j, HeightLe (fun ι ↦ ((Z₀ j / Z j ι : ℝ) : ℂ)) (C j)) :
    HeightLe (fun ι ↦ ((f₀.normDet ^ 2 / (f ι).normDet ^ 2 : ℝ) : ℂ))
      ((Module.finrank ℂ U : ℝ) * B + ∑ j, C j) := by
  have hratio (ι : PrimePadicIso) :
      f₀.normDet ^ 2 / (f ι).normDet ^ 2 =
        ‖c₀ / c ι‖ ^ Module.finrank ℂ U * ∏ j, Z₀ j / Z j ι := by
    rw [Fin.prod_univ_def]
    refine f₀.normDet_sq_div_eq_pow_mul_prod (f ι) (List.finRange m) ?_ ?_
      (fun j _ ↦ ha j) (fun j _ ↦ hZ₀ j) (fun j _ ↦ hZ j ι)
    · simpa only [List.ofFn_eq_map] using hf₀
    · simpa only [List.ofFn_eq_map] using hf ι
  have hprod := HeightLe.prod (s := Finset.univ) (fun j _ ↦ hfactor j)
  convert (hscalar.pow (Module.finrank ℂ U)).mul hprod using 1
  funext ι
  rw [hratio]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod, Pi.mul_apply,
    Pi.pow_apply, Finset.prod_apply]

open Module LinearMap in
/-- Bound the height of the Gram determinant ratios `normDet (Θ_1) ^ 2 / normDet (Θ_{ξ_ι}) ^ 2`
of lifts `Θ_ϑ : Y → W_ϑ` compared through gluing maps `G_ϑ : F → W_ϑ` with `c_ϑ G_ϑ* Θ_ϑ = Θ°`
for an injective `Θ° : Y → F`. Let `Δ(ϑ)` be the determinant of `N G_ϑ G_ϑ*` compressed to the
range of `Θ_ϑ`, `N ≠ 0`. If every conjugate of `Δ(1)` is at most `e^A`, `|ι(Δ(ξ_ι))| ≤ e^{e_ℓ}`
for the twists `ξ_ι = θ ι` with `ℓ = ℓ(ι)` the prime of `ι`, `A + ∑_{ℓ ∈ S} e_ℓ ≤ B` for every
finite set `S` of primes, and the ratios `|c_{ξ_ι}|² / |c_1|²` have height at most `B'`, then the
Gram determinant ratios have height at most `B + d B'`, `d = dim Y`. -/
theorem HeightLe.normDet_sq_div_of_smul_adjoint_comp_eq {Y F : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] {Tw : Type*} [One Tw] {W : Tw → Type*}
    [∀ ϑ, NormedAddCommGroup (W ϑ)] [∀ ϑ, InnerProductSpace ℂ (W ϑ)]
    [∀ ϑ, FiniteDimensional ℂ (W ϑ)]
    (Θ : ∀ ϑ, Y →ₗ[ℂ] W ϑ) (G : ∀ ϑ, F →ₗ[ℂ] W ϑ)
    (Θ₀ : Y →ₗ[ℂ] F) (hΘ₀ : Function.Injective Θ₀) (c : Tw → ℂ)
    (h : ∀ ϑ, c ϑ • (G ϑ).adjoint ∘ₗ Θ ϑ = Θ₀) {N : ℂ} (hN : N ≠ 0)
    (θ : PrimePadicIso → Tw) {A B B' : ℝ} (e : ℕ → ℝ)
    (harch : ∀ σ : ℂ ≃+* ℂ,
      ‖σ ((range (Θ 1)).orthogonalCompression (N • G 1 ∘ₗ (G 1).adjoint)).det‖ ≤ Real.exp A)
    (hpadic : ∀ ι : PrimePadicIso, ‖ι.iso ((range (Θ (θ ι))).orthogonalCompression
      (N • G (θ ι) ∘ₗ (G (θ ι)).adjoint)).det‖ ≤ Real.exp (e ι.prime))
    (hS : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) → A + ∑ ℓ ∈ S, e ℓ ≤ B)
    (hratio : HeightLe (fun ι ↦ ((‖c (θ ι)‖ ^ 2 / ‖c 1‖ ^ 2 : ℝ) : ℂ)) B') :
    HeightLe (fun ι ↦ (((Θ 1).normDet ^ 2 / (Θ (θ ι)).normDet ^ 2 : ℝ) : ℂ))
      (B + finrank ℂ Y * B') := by
  set Δ : Tw → ℂ := fun ϑ ↦
    ((range (Θ ϑ)).orthogonalCompression (N • G ϑ ∘ₗ (G ϑ).adjoint)).det
  set K : ℂ := (Θ₀.adjoint ∘ₗ Θ₀).det
  set d := finrank ℂ Y
  have hΔh : HeightLe (fun ι ↦ Δ (θ ι) / Δ 1) B := HeightLe.div_const_of_le harch e hpadic hS
  rcases subsingleton_or_nontrivial Y with hY | hY
  · -- For `Y = 0` all the determinants are `1`.
    have hΔ (ϑ : Tw) : Δ ϑ = 1 := by
      have : Subsingleton (range (Θ ϑ)) :=
        ⟨fun ⟨_, y, hy⟩ ⟨_, z, hz⟩ ↦ by simp [← hy, ← hz, Subsingleton.elim y z]⟩
      exact LinearMap.det_eq_one_of_subsingleton _
    have hd : d = 0 := finrank_zero_of_subsingleton
    simpa [hΔ, hd, normDet_of_subsingleton] using hΔh
  have hc (ϑ : Tw) : c ϑ ≠ 0 := fun h0 ↦ by
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    exact hy (hΘ₀ (by rw [← h ϑ, h0, zero_smul, LinearMap.zero_apply, map_zero]))
  have hK : K ≠ 0 := by
    rw [show K = ((Θ₀.normDet ^ 2 : ℝ) : ℂ) from (normDet_sq Θ₀).symm]
    exact_mod_cast pow_ne_zero 2 (fun h ↦ normDet_eq_zero_iff_ker_ne_bot.1 h (ker_eq_bot.2 hΘ₀))
  have hkey (ϑ : Tw) : ((Θ ϑ).normDet ^ 2 : ℝ) * Δ ϑ = (N / (‖c ϑ‖ ^ 2 : ℝ)) ^ d * K :=
    LinearMap.normDet_sq_mul_det_orthogonalCompression_of_smul_adjoint_comp_eq (Θ ϑ) (G ϑ) Θ₀
      (hc ϑ) (h ϑ) N
  have hcn (ϑ : Tw) : ((‖c ϑ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 (hc ϑ))
  have hΔ0 (ϑ : Tw) : Δ ϑ ≠ 0 := right_ne_zero_of_mul
    ((hkey ϑ).trans_ne (mul_ne_zero (pow_ne_zero _ (div_ne_zero hN (hcn ϑ))) hK))
  -- The scalar factor: `(N / a) ^ d / (N / b) ^ d = (b / a) ^ d`.
  have hscalar (ϑ : Tw) : (N / (‖c 1‖ ^ 2 : ℝ)) ^ d / (N / (‖c ϑ‖ ^ 2 : ℝ)) ^ d =
      (((‖c ϑ‖ ^ 2 / ‖c 1‖ ^ 2 : ℝ) : ℂ)) ^ d := by
    rw [← div_pow, Complex.ofReal_div]
    congr 1
    field_simp
  -- `Z(1) / Z(ϑ) = Δ(ϑ) / Δ(1) · (|c_ϑ|² / |c_1|²)^d`
  have hid (ϑ : Tw) : ((((Θ 1).normDet ^ 2 / (Θ ϑ).normDet ^ 2 : ℝ)) : ℂ) =
      Δ ϑ / Δ 1 * (((‖c ϑ‖ ^ 2 / ‖c 1‖ ^ 2 : ℝ) : ℂ)) ^ d := by
    rw [Complex.ofReal_div, eq_div_of_mul_eq (hΔ0 1) (hkey 1), eq_div_of_mul_eq (hΔ0 ϑ) (hkey ϑ),
      ← hscalar]
    field_simp
  refine (hΔh.mul (hratio.pow d)).mono le_rfl fun ι ↦ le_of_eq ?_
  rw [hid, Pi.mul_apply, Pi.pow_apply]

end TauCeti.PrimePadicIso
