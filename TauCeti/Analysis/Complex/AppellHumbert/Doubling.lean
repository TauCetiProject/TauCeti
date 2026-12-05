/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Analytic.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Field
import TauCeti.Analysis.Analytic.DilationEquation.Linear
import TauCeti.Analysis.Analytic.DilationEquation.Multiplicative
import TauCeti.Analysis.Complex.AppellHumbert.Nonvanishing

/-!
# Appell–Humbert data of a line bundle with the parallelogram law

Let `L` be a full lattice in a finite-dimensional complex normed space `V`, let `e : V →+ G` be an
additive map to a group `G` which vanishes on `L` (for a uniformisation `e : V → A(ℂ)` of a
commutative group variety `A`, `G = A(ℂ)`), and let `N` be a line bundle on `G`. This file proves
the analytic step of the existence part of the Appell–Humbert theorem: if the class of `N` obeys
the parallelogram law, the pull-back of `N` to `V` has a trivialisation without zeros whose factor
of automorphy is that of Appell–Humbert data for `L`.

The line bundle enters only through functions read in local trivialisations, so `G` carries no
topology here:

* for each point `x` of `G` a trivialisation of `N` near `x` is fixed, and `Φ x y` is the change
  from the trivialisation at `y` to the trivialisation at `x`, evaluated at `y`. Read on `V`, the
  function `w ↦ Φ (e z) (e w)` is a chart of the pull-back of `N` at `z`;
* the parallelogram law for the class of `N` says that
  `X = (p^* N ⊗ s^* N) ^ 2 ⊗ ((p + s)^* N ⊗ (p - s)^* N)⁻¹` on `G × G`, with `p` and `s` the two
  projections, has a section without zeros; `C x y` is its value at `(x, y)` in the
  trivialisations at `x`, `y`, `x + y` and `x - y`.

The trivialisation is a function `σ : V → ℂ` without zeros, holomorphic in the charts (`σ * Φ (e z)`
is analytic at `z`), with `σ (z + l) = e_l (z) σ (z)` for the factor of automorphy `e_l` of
Appell–Humbert data. Multiplied by `σ`, the coordinates of a projective embedding by `N`, read in
the charts, become theta functions of these data.

## Main results

* `TauCeti.exists_appellHumbertData_of_analyticAt`: for `Φ` and `C` analytic in the charts and
  without zeros, there are a trivialisation `σ` and Appell–Humbert data `D` for `L` with
  `σ (z + l) = D.factor l z * σ z`.

## Implementation notes

The restriction of `X` to the diagonal compares `[2]^* N` with `N ^ 4`, so `σ` is first found as a
solution of the doubling equation `σ (2 z) = σ z ^ 4 * (c z * exp (q (z, z)))` in the charts, with
`c` read off from `C` on the diagonal and `q` a bilinear form
(`TauCeti.exists_forall_analyticAt_mul_comp_smul_eq_pow_mul`). The function
`W (x, y) = (σ x σ y) ^ 2 C (e x) (e y) / (σ (x - y) σ (x + y))` is then entire and without zeros,
and `y ↦ W (2 x, 2 y) / W (x, y) ^ 4` is a theta function without zeros for the trivial data, so
it is constant (`TauCeti.AppellHumbertData.eq_exp_of_ne_zero`). Differentiating shows that the
logarithmic derivative of `W` in its second variable commutes with doubling, so it is linear
(`DifferentiableAt.eq_fderiv_of_comp_smul_eq_smul`), and then the factor of automorphy
`σ (l + ·) / σ` has constant logarithmic derivative. This puts it in the form
`σ (z + l) = σ z exp (B (l, z)) σ (l) / σ (0)` (`TauCeti.exists_factor_of_automorphy`), and the
doubling equation on `L` shows that `l ↦ σ (l) / σ (0) / exp (B (l, l) / 2)` takes values of
absolute value one and is a semicharacter for `B`.

## References

* D. Mumford, *Abelian Varieties*, §§1–2, for the Appell–Humbert theorem.
* L. Breen, *Fonctions thêta et théorème du cube*, Lecture Notes in Math. 980, Springer (1983).
* The statements and proofs follow `New.exists_isAppellHumbert_of_analyticAt` and the private
  lemmas `New.exists_linear_logDeriv_of_periodic`, `New.exists_const_logDeriv` and
  `New.isAppellHumbert_of_double_eq` in `Lib/Shimura/Uniformisation/AppellHumbert`, in the folder
  `grh` of https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (Apache 2.0, Copyright 2026 Anthropic, PBC). They are adapted to the bundled
  `TauCeti.AppellHumbertData`, whose factor of automorphy is `TauCeti.AppellHumbertData.factor`;
  the conditions `Φ x x = 1` and `C 0 0 = 1` of the source are not needed here.
-/

public section

open Complex Filter Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}

section FullLattice

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]

/-- Let `W` be entire on `V × V` and without zeros, and let `y ↦ W (2 x, 2 y) / W (x, y) ^ 4` be
`L`-periodic. Then the logarithmic derivative of `W` in its second variable is linear in `(x, y)`.
-/
private theorem exists_hasFDerivAt_snd_eq_smul_of_periodic {W : V × V → ℂ}
    (hW0 : ∀ u, W u ≠ 0) (hW : ∀ u, AnalyticAt ℂ W u)
    (h_per : ∀ (x y : V) (l : L),
      W (x + x, y + l + (y + l)) / W (x, y + l) ^ 4 = W (x + x, y + y) / W (x, y) ^ 4) :
    ∃ T : V × V →L[ℂ] V →L[ℂ] ℂ,
      ∀ x y, HasFDerivAt (fun z ↦ W (x, z)) (W (x, y) • T (x, y)) y := by
  -- `P u` is the logarithmic derivative of `W` at `u` in the second variable
  let P (u : V × V) : V →L[ℂ] ℂ := (W u)⁻¹ • (fderiv ℂ W u).comp (.inr ℂ V V)
  have hP (x y : V) : HasFDerivAt (fun z ↦ W (x, z)) (W (x, y) • P (x, y)) y := by
    rw [smul_inv_smul₀ (hW0 _)]
    exact (hW _).differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  have P_double (u : V × V) : P (u + u) = P u + P u := by
    obtain ⟨x, y⟩ := u
    -- `R` is a theta function without zeros for the trivial data, hence constant
    let R (z : V) : ℂ := W (x + x, z + z) / W (x, z) ^ 4
    have R_mem : R ∈ (0 : AppellHumbertData L).thetaSpace := by
      refine (AppellHumbertData.mem_thetaSpace_iff _).2 ⟨fun z ↦ ?_, fun l z ↦ ?_⟩
      swap
      · rw [AppellHumbertData.factor_zero, one_mul]
        exact h_per x z l
      have W_diff : Differentiable ℂ W := fun u ↦ (hW u).differentiableAt
      simp only [R, div_eq_mul_inv]
      fun_prop (disch := simp [hW0])
    obtain ⟨-, -, hR⟩ := AppellHumbertData.eq_exp_of_ne_zero R_mem fun z ↦
      div_ne_zero (hW0 _) (pow_ne_zero 4 (hW0 _))
    have h_const (z : V) : W (x + x, z + z) = R 0 * W (x, z) ^ 4 := by
      have hRz : R z = R 0 := by simpa using hR z
      rw [← hRz, div_mul_cancel₀ _ (pow_ne_zero 4 (hW0 _))]
    -- differentiate both sides of `h_const` at `y`
    have h_left : HasFDerivAt (fun z ↦ W (x + x, z + z))
        ((2 * W (x + x, y + y)) • P (x + x, y + y)) y := by
      have h_add : HasFDerivAt (fun z : V ↦ z + z) (.id ℂ V + .id ℂ V : V →L[ℂ] V) y :=
        (hasFDerivAt_id y).add (hasFDerivAt_id y)
      refine ((hP (x + x) (y + y)).comp y (f := fun z : V ↦ z + z) h_add).congr_fderiv ?_
      ext v
      simp [two_mul, add_mul]
    have h_right : HasFDerivAt (fun z ↦ W (x + x, z + z))
        ((2 * W (x + x, y + y)) • (P (x, y) + P (x, y))) y := by
      simp only [h_const]
      refine (((hP x y).pow 4).const_mul (R 0)).congr_fderiv ?_
      ext v
      simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
      ring
    exact smul_right_injective _ (mul_ne_zero two_ne_zero (hW0 _)) (h_left.unique h_right)
  -- a map that is differentiable at `0` and commutes with doubling is linear
  have hP_diff : DifferentiableAt ℂ P 0 :=
    ((hW 0).differentiableAt.inv (hW0 0)).smul
      ((hW 0).fderiv.differentiableAt.clm_comp (differentiableAt_const _))
  have P_lin := hP_diff.eq_fderiv_of_comp_smul_eq_smul (a := (2 : ℂ)) (by norm_num)
    fun u ↦ by rw [two_smul, two_smul, P_double]
  exact ⟨fderiv ℂ P 0, fun x y ↦ by simpa only [← P_lin] using hP x y⟩

end FullLattice

/-- Let `W` have no zeros and the linear logarithmic derivative `T` in its second variable. A
function `g` without zeros, differentiable at `0`, with
`g (x + y) g (x - y) W (l + x, y) = g x ^ 2 W (x, y)` has a constant logarithmic derivative. -/
private theorem exists_hasFDerivAt_eq_smul {W : V × V → ℂ} {T : V × V →L[ℂ] V →L[ℂ] ℂ}
    {g : V → ℂ} {l : V} (hW0 : ∀ u, W u ≠ 0)
    (hT : ∀ x y, HasFDerivAt (fun z ↦ W (x, z)) (W (x, y) • T (x, y)) y)
    (hg0 : ∀ z, g z ≠ 0) (hg : DifferentiableAt ℂ g 0)
    (h_eq : ∀ x y, g (x + y) * g (x - y) * W (l + x, y) = g x ^ 2 * W (x, y)) :
    ∃ a : V →L[ℂ] ℂ, ∀ z, HasFDerivAt g (g z • a) z := by
  refine ⟨(g 0)⁻¹ • fderiv ℂ g 0 - T (l, 0), fun z ↦ ?_⟩
  -- write `z = x + x` and differentiate `y ↦ g (x + y)` at `y = x`: the logarithmic derivative
  -- is `T (x, x) - T (l + x, x) + g' 0 / g 0`
  obtain ⟨x, rfl⟩ : ∃ x : V, z = x + x := ⟨(2⁻¹ : ℂ) • z, by simp [← two_smul ℂ, smul_smul]⟩
  refine (hasFDerivAt_comp_add_left x).1 ?_
  have g_add (y : V) : g (x + y) = g x ^ 2 * (W (x, y) * (W (l + x, y) * g (x - y))⁻¹) := by
    field_simp [hW0, hg0]
    linear_combination h_eq x y
  have g_sub : HasFDerivAt (fun y ↦ g (x - y)) (-fderiv ℂ g 0) x := by
    have g_zero : HasFDerivAt g (fderiv ℂ g 0) (x - x) := by
      simpa only [sub_self] using hg.hasFDerivAt
    simpa [Function.comp_def] using g_zero.comp x ((hasFDerivAt_id x).const_sub x)
  have T_add : T (l + x, x) = T (l, 0) + T (x, x) := by simp [← map_add]
  have h_inv := (hasDerivAt_inv (mul_ne_zero (hW0 _) (hg0 _))).comp_hasFDerivAt x
    ((hT (l + x) x).mul g_sub)
  simp only [g_add]
  refine (((hT x x).mul h_inv).const_mul (g x ^ 2)).congr_fderiv ?_
  ext v
  simp [T_add]
  field [hW0, hg0]

/-- Let `σ` have no zeros, satisfy `σ (2 l) = σ l ^ 4 * (K * exp (q (l, l)))` on `L` for a
constant `K` and a bilinear form `q`, and have the factor of automorphy
`σ (z + l) = σ z exp (B (l, z)) σ l / σ 0` on `L`, with `Re B` symmetric. Then this is the factor
of automorphy of Appell–Humbert data with form `B` and semicharacter
`l ↦ σ l / σ 0 / exp (B (l, l) / 2)`. -/
private theorem exists_appellHumbertData_of_add_eq {σ : V → ℂ} (hσ0 : ∀ z, σ z ≠ 0) {K : ℂ}
    {q : V →L[ℂ] V →L[ℂ] ℂ} (hσ2 : ∀ l ∈ L, σ (l + l) = σ l ^ 4 * (K * exp (q l l)))
    {B : V →L[ℝ] V →L[ℂ] ℂ} (hσ : ∀ l ∈ L, ∀ z, σ (z + l) = σ z * exp (B l z) * σ l / σ 0)
    (hB : ∀ u v, (B u v).re = (B v u).re) :
    ∃ D : AppellHumbertData L, ∀ (l : L) (z : V), σ (z + l) = D.factor l z * σ z := by
  have exp_half (z : ℂ) : exp z = exp (z / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  -- comparing the doubling equation with the factor of automorphy at `z = l` gives `h_sq`
  have h_sq (m : V) (hm : m ∈ L) : σ m ^ 2 * σ 0 * (K * exp (q m m)) = exp (B m m) := by
    have h_two := (hσ2 m hm).symm.trans (hσ m hm m)
    field_simp [hσ0] at h_two
    linear_combination h_two
  have h_zero : σ 0 ^ 3 * K = 1 := by simpa [pow_succ, mul_assoc] using h_sq 0 L.zero_mem
  -- at `m = 2 l` it gives `h_double`, and eliminating `exp (q l l)` gives `h_four`
  have h_four (l : V) (hl : l ∈ L) : σ l ^ 4 = exp (B l l) ^ 2 * σ 0 ^ 4 := by
    have h_double : σ l ^ 8 * σ 0 * K ^ 3 * exp (q l l) ^ 6 = exp (B l l) ^ 4 := by
      have h := h_sq (l + l) (L.add_mem hl hl)
      simp only [hσ2 l hl, map_add, _root_.add_apply, exp_add] at h
      linear_combination h
    refine mul_right_cancel₀ (pow_ne_zero 4 (exp_ne_zero (B l l))) ?_
    calc σ l ^ 4 * exp (B l l) ^ 4
        = σ l ^ 4 * (σ l ^ 8 * σ 0 * K ^ 3 * exp (q l l) ^ 6) * (σ 0 ^ 3 * K) ^ 3 := by
          rw [h_double, h_zero, one_pow, mul_one]
      _ = (σ l ^ 2 * σ 0 * (K * exp (q l l))) ^ 6 * σ 0 ^ 4 := by ring
      _ = exp (B l l) ^ 2 * σ 0 ^ 4 * exp (B l l) ^ 4 := by rw [h_sq l hl]; ring
  -- the semicharacter `χ`, with values of absolute value one
  let χ (l : L) : Circle := ⟨σ l / σ 0 / exp (B l l / 2), mem_sphere_zero_iff_norm.2 <| by
    refine norm_eq_one_of_pow_eq_one ?_ four_ne_zero
    rw [div_pow, div_pow, h_four l l.property, exp_half (B l l)]
    field_simp [hσ0]⟩
  -- the coercion to `ℂ` of `⟨x, h⟩ : Circle` is `x`
  have hχ (l : L) : (χ l : ℂ) = σ l / σ 0 / exp (B l l / 2) := rfl
  -- the factor of automorphy is symmetric on `L`, so `exp (B (l, m) - B (m, l)) = 1`
  have h_comm (l m : L) : exp (B l m) = exp (B m l) := by
    have h := (hσ m m.property l).symm.trans
      ((congrArg σ (add_comm (l : V) m)).trans (hσ l l.property m))
    field_simp [hσ0] at h
    linear_combination -h
  refine ⟨⟨B, hB, χ, fun l m ↦ Circle.ext ?_⟩, fun l z ↦ ?_⟩
  · -- `B (m, l) - B (l, m)` is `2 θ i` for the real number `θ` of the semicharacter law
    set θ : ℝ := (B m l - B l m).im / 2 with hθ_def
    have hθ : B m l - B l m = 2 * θ * I :=
      Complex.ext (by simp [hB m l]) (by simp [hθ_def]; ring)
    have h_exp : exp ((B l m - B m l) / 2) = exp (θ * I) := by
      have h2 : exp (2 * θ * I) = 1 := by rw [← hθ, exp_sub, h_comm, div_self (exp_ne_zero _)]
      rw [show (B l m - B m l) / 2 = θ * I - 2 * θ * I by linear_combination (-1 / 2 : ℂ) * hθ,
        exp_sub, h2, div_one]
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_exp, hχ, hχ, hχ, ← h_exp, Submodule.coe_add,
      add_comm (l : V) m, hσ l l.property m]
    simp only [map_add, _root_.add_apply, add_div, sub_div, exp_add, exp_sub]
    field_simp [hσ0]
    exact exp_half _
  · rw [AppellHumbertData.factor_def, hσ l l.property z]
    dsimp only
    rw [hχ, exp_add]
    field_simp [hσ0]

/-- The trivialisation `σ` of the pull-back of the line bundle, a solution of the doubling equation
`σ (2 z) = σ z ^ 4 * (C (e z) (e z) κ exp (q (z, z)))` in the charts, has the factor of automorphy
of Appell–Humbert data. -/
private theorem exists_appellHumbertData_of_add_self_eq [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] {G : Type*} [AddGroup G] {e : V →+ G}
    (he : ∀ l ∈ L, e l = 0) {Φ C : G → G → ℂ} (hΦ0 : ∀ z, ∀ᶠ w in 𝓝 z, Φ (e z) (e w) ≠ 0)
    (hC0 : ∀ x y, C x y ≠ 0)
    (hC : ∀ a b, AnalyticAt ℂ (fun p : V × V ↦ C (e p.1) (e p.2) * Φ (e (a - b)) (e (p.1 - p.2)) *
      Φ (e (a + b)) (e (p.1 + p.2)) / (Φ (e a) (e p.1) * Φ (e b) (e p.2)) ^ 2) (a, b))
    {σ : V → ℂ} (σ_an : ∀ z, AnalyticAt ℂ (fun w ↦ σ w * Φ (e z) (e w)) z) (σ_ne : ∀ z, σ z ≠ 0)
    {κ : ℂ} {q : V →L[ℂ] V →L[ℂ] ℂ}
    (σ_double : ∀ z, σ (z + z) = σ z ^ 4 * (C (e z) (e z) * κ * exp (q z z))) :
    ∃ D : AppellHumbertData L, ∀ (l : L) (z : V), σ (z + l) = D.factor l z * σ z := by
  have hΦd (z : V) : Φ (e z) (e z) ≠ 0 := (hΦ0 z).self_of_nhds
  -- `W` compares `C` with the trivialisation `σ`; it is entire and has no zeros
  let W (u : V × V) : ℂ :=
    (σ u.1 * σ u.2) ^ 2 * C (e u.1) (e u.2) / σ (u.1 - u.2) / σ (u.1 + u.2)
  have W_ne (u : V × V) : W u ≠ 0 := by simp [W, σ_ne, hC0]
  have W_an (u : V × V) : AnalyticAt ℂ W u := by
    obtain ⟨a, b⟩ := u
    -- `W` is the function of `hC` times `(σ * Φ) ^ 2` at `x` and `y`, divided by `σ * Φ` at
    -- `x - y` and `x + y`: the factors `Φ`, which have no zeros near `(a, b)`, cancel
    have h_num : AnalyticAt ℂ
        (fun p : V × V ↦ (σ p.1 * Φ (e a) (e p.1) * (σ p.2 * Φ (e b) (e p.2))) ^ 2) (a, b) :=
      (((σ_an a).comp_of_eq analyticAt_fst rfl).mul ((σ_an b).comp_of_eq analyticAt_snd rfl)).pow 2
    have h_den : AnalyticAt ℂ (fun p : V × V ↦ σ (p.1 - p.2) * Φ (e (a - b)) (e (p.1 - p.2)) *
        (σ (p.1 + p.2) * Φ (e (a + b)) (e (p.1 + p.2)))) (a, b) :=
      ((σ_an (a - b)).comp_of_eq (analyticAt_fst.sub analyticAt_snd) rfl).mul
        ((σ_an (a + b)).comp_of_eq (analyticAt_fst.add analyticAt_snd) rfl)
    refine (((hC a b).mul h_num).div h_den (mul_ne_zero (mul_ne_zero (σ_ne _) (hΦd _))
      (mul_ne_zero (σ_ne _) (hΦd _)))).congr ?_
    filter_upwards [(hC a b).continuousAt.eventually_ne (y := 0) (div_ne_zero
      (mul_ne_zero (mul_ne_zero (hC0 _ _) (hΦd _)) (hΦd _))
      (pow_ne_zero 2 (mul_ne_zero (hΦd a) (hΦd b))))]
    simp +contextual [W, fieldEq]
  -- by the doubling equation, `W (2 x, 2 y) / W (x, y) ^ 4` depends only on `e x` and `e y`,
  -- so it is `L`-periodic, and the logarithmic derivative of `W` in `y` is linear
  obtain ⟨T, hT⟩ := exists_hasFDerivAt_snd_eq_smul_of_periodic (L := L) W_ne W_an fun x y l ↦ by
    simp only [W, add_add_add_comm x x, add_sub_add_comm, σ_double, map_add, map_sub,
      he l l.property, add_zero, _root_.add_apply, _root_.sub_apply, exp_add, exp_sub]
    field [σ_ne, hC0]
  -- so the factor of automorphy `σ (l + ·) / σ` has a constant logarithmic derivative
  have h_log (l : L) : ∃ a : V →L[ℂ] ℂ, ∀ z,
      HasFDerivAt (fun w ↦ σ (l + w) / σ w) ((σ (l + z) / σ z) • a) z := by
    obtain ⟨l, hl⟩ := l
    -- the factors `Φ` cancel in the quotient, so it is analytic
    have h_an : AnalyticAt ℂ (fun w ↦ σ (l + w) / σ w) 0 :=
      (((σ_an (l + 0)).comp (by fun_prop)).div (σ_an 0) (mul_ne_zero (σ_ne 0) (hΦd 0))).congr
        ((hΦ0 0).mono (by simp +contextual [he l hl, mul_div_mul_right]))
    refine exists_hasFDerivAt_eq_smul (l := l) W_ne hT (by simp [σ_ne]) h_an.differentiableAt
      fun x y ↦ ?_
    simp [W, add_assoc, add_sub_assoc, he l hl]
    field [σ_ne]
  obtain ⟨B, σ_add, hB⟩ := exists_factor_of_automorphy (L := L) σ_ne h_log
  exact exists_appellHumbertData_of_add_eq σ_ne (K := C 0 0 * κ) (q := q)
    (fun l hl ↦ by simp only [σ_double, he l hl]) σ_add hB

/-- **Appell–Humbert data of a line bundle with the parallelogram law.** Let `L` be a full lattice
in `V`, `e : V →+ G` an additive map that vanishes on `L`, and let `Φ` and `C` be the changes of
trivialisation of a line bundle `N` on `G` and the values of a section without zeros of
`(p^* N ⊗ s^* N) ^ 2 ⊗ ((p + s)^* N ⊗ (p - s)^* N)⁻¹` on `G × G` (see the module docstring).
Suppose:

* the chart `w ↦ Φ (e z) (e w)` has no zeros near `z`, and the change of chart
  `w ↦ Φ (e 0) (e w) / Φ (e z) (e w)` is analytic at `z`;
* `C` has no zeros, and `C (e x) (e y)` read in the charts at `a`, `b`, `a + b` and `a - b`,
  `C (e x) (e y) Φ (e (a - b)) (e (x - y)) Φ (e (a + b)) (e (x + y)) /
  (Φ (e a) (e x) Φ (e b) (e y)) ^ 2`, is analytic at `(a, b)`.

Then there are Appell–Humbert data `D` for `L` and a function `σ` without zeros, analytic in the
charts (`σ * Φ (e z)` is analytic at `z`), with `σ (z + l) = D.factor l z * σ z` for `l ∈ L`. -/
theorem exists_appellHumbertData_of_analyticAt [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {G : Type*} [AddGroup G] {e : V →+ G} (he : ∀ l ∈ L, e l = 0)
    {Φ C : G → G → ℂ} (hΦ0 : ∀ z, ∀ᶠ w in 𝓝 z, Φ (e z) (e w) ≠ 0)
    (hΦ : ∀ z, AnalyticAt ℂ (fun w ↦ Φ (e 0) (e w) / Φ (e z) (e w)) z) (hC0 : ∀ x y, C x y ≠ 0)
    (hC : ∀ a b, AnalyticAt ℂ (fun p : V × V ↦ C (e p.1) (e p.2) * Φ (e (a - b)) (e (p.1 - p.2)) *
      Φ (e (a + b)) (e (p.1 + p.2)) / (Φ (e a) (e p.1) * Φ (e b) (e p.2)) ^ 2) (a, b)) :
    ∃ (σ : V → ℂ) (D : AppellHumbertData L), (∀ z, AnalyticAt ℂ (fun w ↦ σ w * Φ (e z) (e w)) z) ∧
      (∀ z, σ z ≠ 0) ∧ ∀ (l : L) (z : V), σ (z + l) = D.factor l z * σ z := by
  have hΦd (z : V) : Φ (e z) (e z) ≠ 0 := (hΦ0 z).self_of_nhds
  -- on the diagonal, `C` gives the coefficient of a doubling equation for `σ`
  obtain ⟨σ, q, σ_an, σ_ne, σ_double⟩ := exists_forall_analyticAt_mul_comp_smul_eq_pow_mul
    (Φ := fun z w ↦ Φ (e z) (e w)) (c := fun z ↦ C (e z) (e z) * Φ (e 0) (e 0))
    (a := 2) (k := 2) (d := 4) hΦ0 hΦ (fun z ↦ mul_ne_zero (hC0 _ _) (hΦd 0)) (fun a ↦ by
      refine ((hC a a).comp_of_eq (analyticAt_id.prod analyticAt_id) rfl).congr
        (.of_forall fun x ↦ ?_)
      simp only [Function.comp_apply, id, sub_self, map_zero, two_smul]
      ring) (by norm_num) (by norm_num)
  -- the quadratic form `z ↦ q (z, z)` is the diagonal of the bilinear form `b`
  let b : V →L[ℂ] V →L[ℂ] ℂ := continuousMultilinearCurryFin1 ℂ V (V →L[ℂ] ℂ) q.curryRight
  have hb (z : V) : b z z = q fun _ ↦ z := by
    simp only [b, continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryRight_apply]
    congr 1
    funext i
    fin_cases i <;> simp [Fin.snoc]
  obtain ⟨D, hD⟩ := exists_appellHumbertData_of_add_self_eq (q := b) he hΦ0 hC0 hC σ_an σ_ne
    fun z ↦ by simpa only [two_smul, hb, mul_assoc] using σ_double z
  exact ⟨σ, D, σ_an, σ_ne, hD⟩

end TauCeti
