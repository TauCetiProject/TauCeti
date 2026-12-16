/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
public import TauCeti.RepresentationTheory.DiscreteSeries.TransvectionBound
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.UnitaryTransvection

/-!
# Peaks of bounded holomorphic forms lie away from the cusps

Let `E` be a CM field with a CM type `Φ`, and let `V` be a hermitian space with an adelic frame of
signs `s ∈ {±1}^ι` (`TauCeti.FramedHermitianSpace`), with adelic unitary group
`G(s) = G_∞(s) × G_f` (`TauCeti.adelicUnitaryGroup`). At each point `g ∈ G(s)`, the moved space
`V · g` has first minimum `λ(V · g) ∈ (0, 1]` (`TauCeti.FramedHermitianSpace.firstMinimum`), which
measures the distance from the cusps.

This file proves that peaks of bounded holomorphic automorphic forms of principal level stay
bounded away from the cusps:

* If `F : G(s) → ℂ` is left invariant under the rational points `Γ_V`, right invariant under the
  principal congruence subgroup `K(p)` for a purely imaginary algebraic integer `p ∈ 𝓞_E` with
  `0 < Im Φ_w(p) ≤ A'` at every infinite place `w`, bounded by `C`, and at `g` its archimedean
  translate `h ↦ F(g · (h, 1))` is holomorphic of weight `u`
  (`TauCeti.DiscreteSeries.IsHolOfWeight`) for a positive-first order `o`, with holomorphic gap `1`
  and `|u_{w,i}| ≤ A` (`2 ≤ A`, `1 ≤ A A'`), then whenever `λ(V · g) < (A A')⁻¹/²`, a shortest
  nonzero vector of the moved lattice is isotropic and produces an adelic unitary transvection
  fixing `h ↦ F(g · (h, 1))`, so the transvection Schwarz bound
  (`TauCeti.DiscreteSeries.norm_one_le_of_transvection_invariant`) forces
  `‖F g‖ ≤ C · exp(2 - 2π)` (`TauCeti.FramedHermitianSpace.norm_le_mul_exp_of_firstMinimum_lt`).
* Since `exp(2 - 2π) < 1 / 2`, at any **peak** `g` of `F` (`‖F g‖ > (⨆ x, ‖F x‖) / 2`,
  `TauCeti.IsPeak`), the first minimum satisfies `(A A')⁻¹/² ≤ λ(V · g)`
  (`TauCeti.FramedHermitianSpace.le_firstMinimum_of_isPeak`).

## Main results

* `FramedHermitianSpace.norm_le_mul_exp_of_firstMinimum_lt`: bound
  `‖F g‖ ≤ C · exp(2 - 2π)` when the first minimum at `g` is below `(A A')⁻¹/²`.
* `FramedHermitianSpace.le_firstMinimum_of_isPeak`: at every peak `g` of `F`,
  `(A A')⁻¹/² ≤ λ(V · g)`.

The underlying rational unitary transvection transport and principal-level membership lemmas live
in `TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.UnitaryTransvection`.

## Attribution

Ported and refactored from `New.Rows.IsPeak.le_firstMinimum` in
`src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `6286ac860`, Apache
2.0; it descends from https://github.com/lsernau/grh-lean), reusing `TauCeti.IsPeak` from
`TauCeti.Analysis.Normed.Group.Basic`. Here the rational transvection is constructed directly via
`Matrix.unitaryGroupOf.unitaryTransvection` on `V.gram` and transported through
`V.rationalEmbedding`, and holomorphy is only assumed at the single point `g`.

## References

* C. Poor and D. S. Yuen, *Linear dependence among Siegel modular forms*, Math. Ann. 318 (2000),
  205–234, Theorem 1.3.
-/

public section
noncomputable section

open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

private theorem sum_im_mul_norm_cmArchCoordsAt_sq_le (Φ : CMType E) {y : ι → E} {A A' : ℝ}
    {p : E} (hA : 0 < A) (hAA' : 1 ≤ A * A')
    (hp_im : ∀ w : InfinitePlace E, (Φ.embedding w p).im ∈ Set.Ioc 0 A')
    (hlen : V.vectorLength y < (√(A * A'))⁻¹) :
    ∑ w : InfinitePlace E, (Φ.embedding w p).im * ∑ i : ι, ‖V.cmArchCoordsAt Φ w y i‖ ^ 2 ≤
      A⁻¹ := by
  have hA'pos : 0 < A' := by nlinarith
  have hlen_sq : V.vectorLength y ^ 2 < (A * A')⁻¹ := by
    rw [← Real.sq_sqrt (show 0 ≤ (A * A')⁻¹ by positivity), Real.sqrt_inv]
    exact sq_lt_sq' (by linarith [V.vectorLength_nonneg y]) hlen
  calc ∑ w : InfinitePlace E,
        (Φ.embedding w p).im * ∑ i : ι, ‖V.cmArchCoordsAt Φ w y i‖ ^ 2
      ≤ ∑ w : InfinitePlace E, A' * ∑ i : ι, ‖V.cmArchCoordsAt Φ w y i‖ ^ 2 :=
        Finset.sum_le_sum fun w _ ↦
          mul_le_mul_of_nonneg_right (hp_im w).2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = A' * V.vectorLength y ^ 2 := by
        rw [← Finset.mul_sum, V.sum_norm_cmArchCoordsAt_sq Φ y]
    _ ≤ A' * (A * A')⁻¹ := mul_le_mul_of_nonneg_left hlen_sq.le hA'pos.le
    _ = A⁻¹ := by field_simp

private theorem transvection_fixes_archTranslate (Φ : CMType E)
    {F : adelicUnitaryGroup E s → ℂ} {g : adelicUnitaryGroup E s} {p : 𝓞 E}
    {y : ι → E} (hp : star (p : E) = -(p : E))
    (hy_lat : y ∈ (MulOpposite.op g • V).lattice)
    (hy_iso : star y ⬝ᵥ (MulOpposite.op g • V).gram *ᵥ y = 0)
    (h_rat : ∀ γ ∈ V.rationalPoints, ∀ x, F (γ * x) = F x)
    (h_level : ∀ k ∈ principalUnitaryLevel E ι (Ideal.span {p}), ∀ x,
      F (x * adelicUnitaryGroup.ofFinite E s k) = F x) :
    let W := MulOpposite.op g • V
    let γ : unitaryGroupOf W.gram := unitaryGroupOf.unitaryTransvection W.isHermitian_gram y
      (-(p : E)) (unitaryGroupOf.neg_add_star_neg_add_mul_eq_zero_of_star_eq_neg hp hy_iso)
    let t_inf : InfinitePlace E → Fock.unitaryGroup s :=
      fun w ↦ fockUnitaryAt Φ w s (W.infiniteRationalEmbedding γ)
    ∀ h : InfinitePlace E → Fock.unitaryGroup s,
      F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm (t_inf * h))) =
        F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h)) := by
  intro W γ t_inf h
  let t : adelicUnitaryGroup E s := W.rationalEmbedding γ
  have ht_inf : t_inf = fockUnitaryEquiv Φ s (adelicUnitaryGroup.infinitePart E s t) :=
    funext fun w ↦ by rw [fockUnitaryEquiv_apply, W.infinitePart_rationalEmbedding]
  have ht_rat : g * t * g⁻¹ ∈ V.rationalPoints := by
    have ht_mem : t ∈ W.rationalPoints := W.rationalPoints_def ▸ ⟨γ, rfl⟩
    rw [V.rationalPoints_smul] at ht_mem
    obtain ⟨γ', hγ', hγ'_eq⟩ := ht_mem
    have hconj : g * t * g⁻¹ = γ' := by
      rw [← hγ'_eq, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MulOpposite.unop_op, inv_inv]
      group
    exact hconj ▸ hγ'
  have ht_fin : adelicUnitaryGroup.finitePart E s t ∈ principalUnitaryLevel E ι (Ideal.span {p}) :=
    (W.finitePart_rationalEmbedding γ).symm ▸
      W.finiteRationalEmbedding_unitaryTransvection_mem_principalUnitaryLevel hp hy_lat hy_iso
  rw [ht_inf, map_mul, (fockUnitaryEquiv Φ s).symm_apply_apply,
    adelicUnitaryGroup.ofInfinite_infinitePart_mul]
  calc F (g * (t * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h) *
          adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t)⁻¹))
      = F ((g * t * g⁻¹) *
          (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h) *
            adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t)⁻¹)) := by
          congr 1; group
    _ = F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h) *
          adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t)⁻¹) :=
          h_rat _ ht_rat _
    _ = F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h)) :=
          h_level _ (inv_mem ht_fin) _

/-- **Holomorphic forms are uniformly small near the cusps**: if `F : G(s) → ℂ` is bounded by `C`,
left `Γ_V`-invariant, right `K(p)`-invariant for a purely imaginary `p ∈ 𝓞_E` with
`0 < Im Φ_w(p) ≤ A'` at every infinite place `w`, and at `g` its archimedean translate is
holomorphic of weight `u` (gap `1`, `|u_{w,i}| ≤ A`, `2 ≤ A`, `1 ≤ A A'`), then
`λ(V · g) < (A A')⁻¹/²` implies `‖F g‖ ≤ C · exp(2 - 2π)`. -/
theorem norm_le_mul_exp_of_firstMinimum_lt (Φ : CMType E) {o : ι → ℤ}
    {u : InfinitePlace E → ι → ℤ} {F : adelicUnitaryGroup E s → ℂ} {g : adelicUnitaryGroup E s}
    {A A' C : ℝ} {p : 𝓞 E}
    (ho : DiscreteSeries.IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, DiscreteSeries.HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : ι), |(u w i : ℝ)| ≤ A)
    (hA : 2 ≤ A) (hAA' : 1 ≤ A * A')
    (hp : star (p : E) = -(p : E))
    (hp_im : ∀ w : InfinitePlace E, (Φ.embedding w (p : E)).im ∈ Set.Ioc 0 A')
    (hC : ∀ x, ‖F x‖ ≤ C)
    (h_rat : ∀ γ ∈ V.rationalPoints, ∀ x, F (γ * x) = F x)
    (h_level : ∀ k ∈ principalUnitaryLevel E ι (Ideal.span {p}), ∀ x,
      F (x * adelicUnitaryGroup.ofFinite E s k) = F x)
    (h_hol : DiscreteSeries.IsHolOfWeight s o u
      (fun h ↦ F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h))))
    (hmin : (MulOpposite.op g • V).firstMinimum < (√(A * A'))⁻¹) :
    ‖F g‖ ≤ C * Real.exp (2 - 2 * Real.pi) := by
  let W := MulOpposite.op g • V
  obtain ⟨y, hy_lat, hy_ne, hy_iso, hy_len⟩ :=
    W.exists_isotropic_vectorLength_eq_firstMinimum
      (hmin.trans_le (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hAA')))
  have hY_iso (w : InfinitePlace E) :
      star (W.cmArchCoordsAt Φ w y) ⬝ᵥ Fock.signMatrix s *ᵥ W.cmArchCoordsAt Φ w y = 0 := by
    rw [W.star_dotProduct_signMatrix_mulVec_cmArchCoordsAt Φ w y, hy_iso, map_zero]
  set η : InfinitePlace E → ℝ :=
    fun w ↦ (Φ.embedding w (p : E)).im * ∑ i : ι, ‖W.cmArchCoordsAt Φ w y i‖ ^ 2
  have hη_nonneg (w : InfinitePlace E) : 0 ≤ η w :=
    mul_nonneg (hp_im w).1.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hη_sum : ∑ w : InfinitePlace E, η w ≤ A⁻¹ :=
    W.sum_im_mul_norm_cmArchCoordsAt_sq_le Φ (by linarith) hAA' hp_im (hy_len ▸ hmin)
  have hη_le (w : InfinitePlace E) : η w ≤ 2⁻¹ :=
    (Finset.single_le_sum (fun v _ ↦ hη_nonneg v) (Finset.mem_univ w)).trans <|
      hη_sum.trans (inv_anti₀ (by positivity) hA)
  have hη_pos : ∃ w : InfinitePlace E, 0 < η w := by
    by_contra! hall
    have hzero : ∀ w, ∑ i : ι, ‖W.cmArchCoordsAt Φ w y i‖ ^ 2 ≤ 0 := fun w ↦
      nonpos_of_mul_nonpos_right (hall w) (hp_im w).1
    have hpos : 0 < ∑ w : InfinitePlace E, ∑ i : ι, ‖W.cmArchCoordsAt Φ w y i‖ ^ 2 := by
      rw [W.sum_norm_cmArchCoordsAt_sq Φ y]
      exact sq_pos_of_pos (W.vectorLength_pos hy_ne)
    linarith [Finset.sum_nonpos fun w (_ : w ∈ Finset.univ) ↦ hzero w]
  have hbound := DiscreteSeries.norm_one_le_of_transvection_invariant ho h_gap h_wt h_hol
    (fun h ↦ hC _) hY_iso hη_nonneg hη_le hη_pos
    (fun w ↦ W.coe_fockUnitaryAt_infiniteRationalEmbedding_unitaryTransvection Φ w hp hy_iso)
    (V.transvection_fixes_archTranslate Φ hp hy_lat hy_iso h_rat h_level)
  simp only [map_one, mul_one] at hbound
  have hexp : 2 * A * ∑ w : InfinitePlace E, η w - 2 * Real.pi ≤ 2 - 2 * Real.pi := by
    have hmul : 2 * A * ∑ w : InfinitePlace E, η w ≤ 2 :=
      calc 2 * A * ∑ w : InfinitePlace E, η w
          ≤ 2 * A * A⁻¹ := mul_le_mul_of_nonneg_left hη_sum (by linarith)
        _ = 2 := by field_simp
    linarith
  exact hbound.trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) ((norm_nonneg (F g)).trans (hC g))

/-- **Peaks of a holomorphic form lie away from the cusps** (adapted from Siegel's argument,
cf. Poor–Yuen, Theorem 1.3): at every peak `g` of a bounded, `Γ_V`-left-invariant,
`K(p)`-right-invariant function `F : G(s) → ℂ` whose archimedean translate at `g` is holomorphic
of weight `u` (gap `1`, `|u_{w,i}| ≤ A`, `2 ≤ A`, `1 ≤ A A'`) for a purely imaginary `p ∈ 𝓞_E`
with `0 < Im Φ_w(p) ≤ A'`, the first minimum of `V · g` is at least `(A A')⁻¹/²`. -/
theorem le_firstMinimum_of_isPeak (Φ : CMType E) {o : ι → ℤ}
    {u : InfinitePlace E → ι → ℤ} {F : adelicUnitaryGroup E s → ℂ} {g : adelicUnitaryGroup E s}
    (hg : IsPeak F g) {A A' : ℝ} {p : 𝓞 E}
    (ho : DiscreteSeries.IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, DiscreteSeries.HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : ι), |(u w i : ℝ)| ≤ A)
    (hA : 2 ≤ A) (hAA' : 1 ≤ A * A')
    (hp : star (p : E) = -(p : E))
    (hp_im : ∀ w : InfinitePlace E, (Φ.embedding w (p : E)).im ∈ Set.Ioc 0 A')
    (h_rat : ∀ γ ∈ V.rationalPoints, ∀ x, F (γ * x) = F x)
    (h_level : ∀ k ∈ principalUnitaryLevel E ι (Ideal.span {p}), ∀ x,
      F (x * adelicUnitaryGroup.ofFinite E s k) = F x)
    (h_hol : DiscreteSeries.IsHolOfWeight s o u
      (fun h ↦ F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h)))) :
    (√(A * A'))⁻¹ ≤ (MulOpposite.op g • V).firstMinimum := by
  by_contra! hmin
  let C : ℝ := ⨆ x, ‖F x‖
  have hC : ∀ x, ‖F x‖ ≤ C := le_ciSup hg.bddAbove
  have hC_pos : 0 < C := (norm_pos_iff.mpr hg.ne_zero).trans_le (hC g)
  have hbound := V.norm_le_mul_exp_of_firstMinimum_lt Φ ho h_gap h_wt hA hAA' hp hp_im hC
    h_rat h_level h_hol hmin
  have hexp_lt : Real.exp (2 - 2 * Real.pi) < 2⁻¹ := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h4 : (2 : ℝ) < Real.exp (2 * Real.pi - 2) := by
      have := Real.add_one_le_exp (2 * Real.pi - 2)
      linarith
    rw [show 2 - 2 * Real.pi = -(2 * Real.pi - 2) by ring, Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h4
  have hlt : C * Real.exp (2 - 2 * Real.pi) < C / 2 := by
    rw [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left hexp_lt hC_pos
  linarith [hg.half_lt]

end TauCeti.FramedHermitianSpace
