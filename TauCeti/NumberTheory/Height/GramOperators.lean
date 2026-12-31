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

For a reference lift `Θ_1 : Y → V_1` and lifts `Θ_ι : Y → V_ι` indexed by the pairs `ι`, gluing
maps `G_1 : F → V_1`, `G_ι : F → V_ι` and an injective `Θ° : Y → F` with `c_1 G_1* Θ_1 = Θ°` and
`c_ι G_ι* Θ_ι = Θ°`, the comparison operators `N G G*`, `N ≠ 0`, compressed to the ranges of the
lifts have determinants `Δ(1)`, `Δ(ι)` with
`normDet (Θ_1) ^ 2 / normDet (Θ_ι) ^ 2 = Δ(ι) / Δ(1) · (|c_ι|² / |c_1|²)^d`, `d = dim Y`.
Bounds on the conjugates of `Δ(1)`, on `ι(Δ(ι))` at the pairs `ι` and on the height of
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

section SmulAdjointComp

open Module LinearMap

variable {Y F W : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ W] in
/-- On a zero space the compressed comparison operator has determinant `1`. -/
private lemma det_orthogonalCompression_eq_one_of_subsingleton [Subsingleton Y]
    (Θ : Y →ₗ[ℂ] W) (T : W →ₗ[ℂ] W) : ((range Θ).orthogonalCompression T).det = 1 := by
  have : Subsingleton (range Θ) :=
    ⟨fun ⟨_, y, hy⟩ ⟨_, z, hz⟩ ↦ by simp [← hy, ← hz, Subsingleton.elim y z]⟩
  exact LinearMap.det_eq_one_of_subsingleton _

/-- If `c G* Θ = Θ°` with `Θ°` injective on a nonzero space and `N ≠ 0`, then `|c|² ≠ 0`,
`det (Θ°* Θ°) ≠ 0`, the compressed comparison operator has nonzero determinant, and the identity of
`LinearMap.normDet_sq_mul_det_orthogonalCompression_of_smul_adjoint_comp_eq` holds. -/
private lemma normDet_sq_mul_det_orthogonalCompression_aux [Nontrivial Y] (Θ : Y →ₗ[ℂ] W)
    (G : F →ₗ[ℂ] W) (Θ₀ : Y →ₗ[ℂ] F) (hΘ₀ : Function.Injective Θ₀) {c : ℂ}
    (h : c • G.adjoint ∘ₗ Θ = Θ₀) {N : ℂ} (hN : N ≠ 0) :
    ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 ∧ (Θ₀.adjoint ∘ₗ Θ₀).det ≠ 0 ∧
      ((range Θ).orthogonalCompression (N • G ∘ₗ G.adjoint)).det ≠ 0 ∧
      ((Θ.normDet ^ 2 : ℝ) : ℂ) * ((range Θ).orthogonalCompression (N • G ∘ₗ G.adjoint)).det =
        (N / (‖c‖ ^ 2 : ℝ)) ^ finrank ℂ Y * (Θ₀.adjoint ∘ₗ Θ₀).det := by
  have hc : c ≠ 0 := fun h0 ↦ by
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    exact hy (hΘ₀ (by rw [← h, h0, zero_smul, LinearMap.zero_apply, map_zero]))
  have hK : (Θ₀.adjoint ∘ₗ Θ₀).det ≠ 0 := by
    rw [show (Θ₀.adjoint ∘ₗ Θ₀).det = ((Θ₀.normDet ^ 2 : ℝ) : ℂ) from (normDet_sq Θ₀).symm]
    exact_mod_cast pow_ne_zero 2 (fun h ↦ normDet_eq_zero_iff_ker_ne_bot.1 h (ker_eq_bot.2 hΘ₀))
  have hkey := normDet_sq_mul_det_orthogonalCompression_of_smul_adjoint_comp_eq Θ G Θ₀ hc h N
  have hcn : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  exact ⟨hcn, hK, right_ne_zero_of_mul
    (hkey.trans_ne (mul_ne_zero (pow_ne_zero _ (div_ne_zero hN hcn)) hK)), hkey⟩

end SmulAdjointComp

open Module LinearMap in
/-- Bound the height of the Gram determinant ratios `normDet (Θ_1) ^ 2 / normDet (Θ_ι) ^ 2`
of a reference lift `Θ_1 : Y → W_1` and lifts `Θ_ι : Y → W_ι`, compared through gluing maps
`G_1 : F → W_1` and `G_ι : F → W_ι` with `c_1 G_1* Θ_1 = Θ°` and `c_ι G_ι* Θ_ι = Θ°` for an
injective `Θ° : Y → F`. Let `Δ(1)` and `Δ(ι)` be the determinants of `N G_1 G_1*` and
`N G_ι G_ι*` compressed to the ranges of `Θ_1` and `Θ_ι`, `N ≠ 0`. If every conjugate of `Δ(1)`
is at most `e^A`, `|ι(Δ(ι))| ≤ e^{e_ℓ}` with `ℓ = ℓ(ι)` the prime of `ι`,
`A + ∑_{ℓ ∈ S} e_ℓ ≤ B` for every finite set `S` of primes, and the ratios `|c_ι|² / |c_1|²`
have height at most `B'`, then the Gram determinant ratios have height at most `B + d B'`,
`d = dim Y`. -/
theorem HeightLe.normDet_sq_div_of_smul_adjoint_comp_eq {Y F W₁ : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
    [FiniteDimensional ℂ W₁] {W : PrimePadicIso → Type*}
    [∀ ι, NormedAddCommGroup (W ι)] [∀ ι, InnerProductSpace ℂ (W ι)]
    [∀ ι, FiniteDimensional ℂ (W ι)]
    (Θ₀ : Y →ₗ[ℂ] F) (hΘ₀ : Function.Injective Θ₀)
    (Θ₁ : Y →ₗ[ℂ] W₁) (G₁ : F →ₗ[ℂ] W₁) (c₁ : ℂ) (h₁ : c₁ • G₁.adjoint ∘ₗ Θ₁ = Θ₀)
    (Θ : ∀ ι, Y →ₗ[ℂ] W ι) (G : ∀ ι, F →ₗ[ℂ] W ι) (c : PrimePadicIso → ℂ)
    (h : ∀ ι, c ι • (G ι).adjoint ∘ₗ Θ ι = Θ₀) {N : ℂ} (hN : N ≠ 0) {A B B' : ℝ} (e : ℕ → ℝ)
    (harch : ∀ σ : ℂ ≃+* ℂ,
      ‖σ ((range Θ₁).orthogonalCompression (N • G₁ ∘ₗ G₁.adjoint)).det‖ ≤ Real.exp A)
    (hpadic : ∀ ι : PrimePadicIso, ‖ι.iso ((range (Θ ι)).orthogonalCompression
      (N • G ι ∘ₗ (G ι).adjoint)).det‖ ≤ Real.exp (e ι.prime))
    (hS : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) → A + ∑ ℓ ∈ S, e ℓ ≤ B)
    (hratio : HeightLe (fun ι ↦ ((‖c ι‖ ^ 2 / ‖c₁‖ ^ 2 : ℝ) : ℂ)) B') :
    HeightLe (fun ι ↦ ((Θ₁.normDet ^ 2 / (Θ ι).normDet ^ 2 : ℝ) : ℂ))
      (B + finrank ℂ Y * B') := by
  set Δ₁ : ℂ := ((range Θ₁).orthogonalCompression (N • G₁ ∘ₗ G₁.adjoint)).det
  set Δ : PrimePadicIso → ℂ := fun ι ↦
    ((range (Θ ι)).orthogonalCompression (N • G ι ∘ₗ (G ι).adjoint)).det
  set d := finrank ℂ Y
  have hΔh : HeightLe (fun ι ↦ Δ ι / Δ₁) B := HeightLe.div_const_of_le harch e hpadic hS
  rcases subsingleton_or_nontrivial Y with hY | hY
  · -- For `Y = 0` all the determinants are `1`.
    have hd : d = 0 := finrank_zero_of_subsingleton
    simp only [Δ, Δ₁, det_orthogonalCompression_eq_one_of_subsingleton] at hΔh
    simpa [hd, normDet_of_subsingleton] using hΔh
  obtain ⟨hc₁, hK, hΔ₁, hkey₁⟩ :=
    normDet_sq_mul_det_orthogonalCompression_aux Θ₁ G₁ Θ₀ hΘ₀ h₁ hN
  -- `Z(1) / Z(ι) = Δ(ι) / Δ(1) · (|c_ι|² / |c_1|²)^d`
  have hid (ι : PrimePadicIso) : (((Θ₁.normDet ^ 2 / (Θ ι).normDet ^ 2 : ℝ)) : ℂ) =
      Δ ι / Δ₁ * (((‖c ι‖ ^ 2 / ‖c₁‖ ^ 2 : ℝ) : ℂ)) ^ d := by
    obtain ⟨hc, -, hΔ, hkey⟩ :=
      normDet_sq_mul_det_orthogonalCompression_aux (Θ ι) (G ι) Θ₀ hΘ₀ (h ι) hN
    -- the scalar factor: `(N / a) ^ d / (N / b) ^ d = (b / a) ^ d`
    have hscalar : (N / (‖c₁‖ ^ 2 : ℝ)) ^ d / (N / (‖c ι‖ ^ 2 : ℝ)) ^ d =
        (((‖c ι‖ ^ 2 / ‖c₁‖ ^ 2 : ℝ) : ℂ)) ^ d := by
      rw [← div_pow, Complex.ofReal_div]
      congr 1
      field_simp
    rw [Complex.ofReal_div, eq_div_of_mul_eq hΔ₁ hkey₁, eq_div_of_mul_eq hΔ hkey, ← hscalar]
    simp only [Δ, Δ₁, d]
    field_simp
  refine (hΔh.mul (hratio.pow d)).mono le_rfl fun ι ↦ le_of_eq ?_
  rw [hid, Pi.mul_apply, Pi.pow_apply]

end TauCeti.PrimePadicIso
