/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
public import TauCeti.Analysis.Complex.AppellHumbert.PoincareSeries
import TauCeti.Algebra.Module.ZLattice.ComapIndex
import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic

/-!
# The Poincaré kernel of a Hermitian action and its unfolding

Let `h : TauCeti.IsHermitianAction L F B β` be a Hermitian action of a `StarRing R` on a complex
normed space `V` with subgroup `L`. The **Poincaré kernel** of `h` is
`K (x, y) = exp (-B (x, x)) · P_{B (x, ·)} (y)` (`TauCeti.IsHermitianAction.poincareKernel`).
It satisfies the left translation law
`K (x + l, y) = χ (l)⁻¹ exp (-(B (l, x) + B (l, l) / 2)) K (x, y)` for `l ∈ L`
(`TauCeti.IsHermitianAction.poincareKernel_add_left`), and when `V` is finite-dimensional and `L`
is discrete its defining series converges to `K (x, y)`
(`TauCeti.IsHermitianAction.hasSum_poincareKernel`), `K (x, ·)` is a theta function
(`TauCeti.IsHermitianAction.poincareKernel_mem_thetaSpace`), and `K` is jointly continuous
(`TauCeti.IsHermitianAction.continuous_poincareKernel`). On the diagonal it is the Fourier series
`K (x, x) = ∑ l, χ (l)⁻¹ exp (-B (l, l) / 2) exp (2πi E (l, x))`
(`TauCeti.IsHermitianAction.poincareKernel_self_eq_tsum`). Since `B` is Hermitian, the kernel is
Hermitian symmetric (`TauCeti.AppellHumbertData.poincareSeries_hermitianPart_swap`):
`K (y, x) = exp (B (x, x) - B (y, y)) · conj K (x, y)`
(`TauCeti.IsHermitianAction.poincareKernel_swap`).
For `m ∈ L` the normalised translation `N_m` fixes `K (x, ·)`
(`TauCeti.IsHermitianAction.normalizedTranslate_poincareKernel_of_mem`). When `R` is commutative
and `F (star c) z ∈ L`, the normalised translation by `F c z` acts on `K (F (star c) x, ·)` at
`F c x` as the shift `x ↦ x + z`
(`TauCeti.IsHermitianAction.normalizedTranslate_poincareKernel_apply_map`). For `z = l ∈ L` this
says that `x ↦ K (F (star a) x, F a x)` is `L`-periodic
(`TauCeti.IsHermitianAction.poincareKernel_map_add`), so it descends to the torus `V ⧸ L`
(`TauCeti.IsHermitianAction.poincareKernelMapDescent`).

When `R` is commutative and `c ∈ R` with `κ = c - star c`, the quadratic Gauss factor
`exp (B (x, F (κ (star β · κ - c)) x))` descends to `κ⁻¹ L ⧸ L`
(`TauCeti.IsHermitianAction.exp_apply_map_eq_of_sub_mem`). When moreover `V` is
finite-dimensional, `L` is discrete, and `F κ` is injective, reindexing the series by
`l = F κ (m + z)` with `m ∈ L` and `z ∈ κ⁻¹ L ⧸ L` (`ZLattice.comapProdEquiv`) unfolds
`K (F (star c) x, F c x)` into a sum over `L` of finite sums over `κ⁻¹ L ⧸ L`
(`TauCeti.IsHermitianAction.hasSum_poincareKernel_map`).

## Provenance

Adapted from `grh/src/Lib/Shimura/GoodReduction/GaussSums.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
stated here in terms of `TauCeti.IsHermitianAction` and `TauCeti.AppellHumbertData.poincareSeries`.
`TauCeti.IsHermitianAction.normalizedTranslate_poincareKernel_apply_map` is adapted from the step
`term` of `New.ThetaTori.IsHermitianAction.exists_sum_normShift_eq_smul`
(`grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean`, same repository and commit).
`TauCeti.IsHermitianAction.poincareKernel_swap` generalises
`New.ThetaTori.IsHermitianAction.poincareSeries_eq_conj_poincareSeries_star` (same file) from the
pairs `(F (star c) x, F c x)` to arbitrary pairs of points.
-/

public section

open Complex Module
open scoped Real ComplexConjugate

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [Ring R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

/-- The **Poincaré kernel** `K (x, y) = exp (-B (x, x)) * P_{B (x, ·)} (y)` of a Hermitian
action. -/
noncomputable def poincareKernel (x y : V) : ℂ :=
  exp (-B x x) * h.appellHumbertData.poincareSeries (B x) y

/-- Unfolding lemma for `TauCeti.IsHermitianAction.poincareKernel`. -/
theorem poincareKernel_def (x y : V) :
    h.poincareKernel x y = exp (-B x x) * h.appellHumbertData.poincareSeries (B x) y :=
  (rfl)

private theorem poincareKernel_term_eq (x y : V) (l : L) :
    exp (-B x x) * ((h.appellHumbertData.factor l y)⁻¹ *
        exp (h.appellHumbertData.complexBilinearPart (y + l) (y + l) / 2 + B x (y + l))) =
      (h.appellHumbertData.semichar l : ℂ)⁻¹ * exp (B x (y - x + l) - B l y - B l l / 2) := by
  rw [AppellHumbertData.factor_inv_mul_exp_eq]
  simp only [complexBilinearPart_appellHumbertData, hermitianPart_appellHumbertData,
    zero_apply, zero_div, zero_add]
  rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
  congr 2; simp only [map_add, map_sub]; ring

/-- Series expansion of the Poincaré kernel:
`K (x, y) = ∑' l : L, χ (l)⁻¹ * exp (B x (y - x + l) - B l y - B l l / 2)`. -/
theorem poincareKernel_eq_tsum (x y : V) :
    h.poincareKernel x y =
      ∑' l : L, (h.appellHumbertData.semichar l : ℂ)⁻¹ *
        exp (B x (y - x + l) - B l y - B l l / 2) := by
  rw [poincareKernel_def, AppellHumbertData.poincareSeries_def, ← tsum_mul_left]
  exact tsum_congr (h.poincareKernel_term_eq x y)

/-- Left translation law for the Poincaré kernel:
`K (x + l, y) = χ (l)⁻¹ * exp (-(B l x + B l l / 2)) * K (x, y)` for `l ∈ L`. -/
theorem poincareKernel_add_left (x y : V) {l : V} (hl : l ∈ L) :
    h.poincareKernel (x + l) y =
      (h.appellHumbertData.semichar ⟨l, hl⟩ : ℂ)⁻¹ * exp (-(B l x + B l l / 2)) *
        h.poincareKernel x y := by
  rw [poincareKernel_eq_tsum, poincareKernel_eq_tsum, ← tsum_mul_left]
  rw [← (Equiv.addRight (⟨l, hl⟩ : L)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.coe_addRight]
  have hsemi : (h.appellHumbertData.semichar (m + ⟨l, hl⟩) : ℂ) =
      exp (π * I * (h.appellHumbertData.riemannForm m l : ℂ)) *
        (h.appellHumbertData.semichar m : ℂ) * (h.appellHumbertData.semichar ⟨l, hl⟩ : ℂ) := by
    rw [h.appellHumbertData.semichar_add_eq_circleExp_mul, Circle.coe_mul, Circle.coe_mul,
      Circle.coe_exp]
    congr 3; push_cast; ring
  rw [hsemi, mul_inv, mul_inv, ← exp_neg, Submodule.coe_add]
  have hexp : exp (-(π * I * (h.appellHumbertData.riemannForm m l : ℂ))) *
      exp (B (x + l) (y - (x + l) + (m + l)) - B (m + l) y - B (m + l) (m + l) / 2) =
      exp (-(B l x + B l l / 2)) * exp (B x (y - x + m) - B m y - B m m / 2) := by
    rw [← exp_add, ← exp_add]; congr 1
    simp only [map_add, map_sub, add_apply]
    linear_combination (1 / 2 : ℂ) * h.apply_sub_apply_eq (m : V) l
  linear_combination (h.appellHumbertData.semichar m : ℂ)⁻¹ *
    (h.appellHumbertData.semichar ⟨l, hl⟩ : ℂ)⁻¹ * hexp

/-- Convergence of the defining series of the Poincaré kernel for a finite-dimensional space `V`
and discrete subgroup `L`. -/
theorem hasSum_poincareKernel [FiniteDimensional ℂ V] [DiscreteTopology L] (x y : V) :
    HasSum (fun l : L ↦ (h.appellHumbertData.semichar l : ℂ)⁻¹ *
        exp (B x (y - x + l) - B l y - B l l / 2))
      (h.poincareKernel x y) := by
  rw [poincareKernel_eq_tsum]
  have h1 := (h.isPositive.summable_factor_inv_mul_exp (B x) y).mul_left (exp (-B x x))
  exact (h1.congr (h.poincareKernel_term_eq x y)).hasSum

/-- For a finite-dimensional space `V` and discrete subgroup `L`, `K (x, ·)` is a theta function. -/
theorem poincareKernel_mem_thetaSpace [FiniteDimensional ℂ V] [DiscreteTopology L] (x : V) :
    h.poincareKernel x ∈ h.appellHumbertData.thetaSpace := by
  have hK : h.poincareKernel x = exp (-B x x) • h.appellHumbertData.poincareSeries (B x) :=
    funext fun y ↦ by rw [Pi.smul_apply, smul_eq_mul, poincareKernel_def]
  rw [hK]
  exact Submodule.smul_mem _ _ (h.isPositive.poincareSeries_mem_thetaSpace (B x))

/-- For `m ∈ L`, the normalised translation `N_m` fixes `K (x, ·)`. This needs no finiteness
assumption. -/
theorem normalizedTranslate_poincareKernel_of_mem (x : V) {m : V} (hm : m ∈ L) :
    h.appellHumbertData.normalizedTranslate (F β) m (h.poincareKernel x) = h.poincareKernel x := by
  funext y
  have hP := h.appellHumbertData.poincareSeries_add (B x) y ⟨m, hm⟩
  have hc : (Circle.exp (π * h.appellHumbertData.riemannForm m (F β m)) : ℂ) ≠ 0 :=
    Circle.coe_ne_zero _
  simp only [AppellHumbertData.normalizedTranslate_apply, Pi.smul_apply, smul_eq_mul,
    AppellHumbertData.twistedTranslate_apply, poincareKernel_def] at hP ⊢
  rw [hP, AppellHumbertData.factor_def, h.semichar_appellHumbertData_apply]
  -- the multiplier `χ (m) exp (form m y + form m m / 2)` cancels against `N_m`
  field_simp
  simp [← exp_add]

/-- The Poincaré kernel is jointly continuous for a finite-dimensional space `V` and discrete
subgroup `L`. -/
theorem continuous_poincareKernel [FiniteDimensional ℂ V] [DiscreteTopology L] :
    Continuous fun p : V × V ↦ h.poincareKernel p.1 p.2 := by
  simp only [poincareKernel_def]
  exact (by fun_prop : Continuous fun p : V × V ↦ exp (-B p.1 p.1)).mul
    (h.isPositive.continuous_poincareSeries.comp
      ((B.continuous.comp continuous_fst).prodMk continuous_snd))

/-- On the diagonal the Poincaré kernel is a Fourier series on `V ⧸ L`:
`K (x, x) = ∑' l, χ (l)⁻¹ exp (-B (l, l) / 2) exp (2πi E (l, x))`. -/
theorem poincareKernel_self_eq_tsum (x : V) :
    h.poincareKernel x x = ∑' l : L, (h.appellHumbertData.semichar l : ℂ)⁻¹ *
      exp (-(B l l / 2)) * Circle.exp (2 * π * h.appellHumbertData.riemannForm l x) := by
  -- the case `ξ = (B - B₁) (x, ·)` of `poincareSeries_hermitianPart`, with `B₁ = 0`
  have hdiag := h.appellHumbertData.poincareSeries_hermitianPart x
  simp only [complexBilinearPart_appellHumbertData, hermitianPart_appellHumbertData,
    zero_apply, zero_div, zero_add] at hdiag
  rw [poincareKernel_def, hdiag, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  refine tsum_congr fun l ↦ ?_
  rw [Circle.coe_exp]
  congr 2
  push_cast
  ring

/-- Hermitian symmetry of the Poincaré kernel:
`K (y, x) = exp (B (x, x) - B (y, y)) * conj K (x, y)`. Equivalently,
`conj P_{B (x, ·)} (y) = P_{B (y, ·)} (x)`. -/
theorem poincareKernel_swap (x y : V) :
    h.poincareKernel y x = exp (B x x - B y y) * conj (h.poincareKernel x y) := by
  have hP := h.appellHumbertData.poincareSeries_hermitianPart_swap x y
  simp only [complexBilinearPart_appellHumbertData, hermitianPart_appellHumbertData,
    zero_apply, zero_div, neg_zero, exp_zero, one_mul] at hP
  rw [poincareKernel_def, poincareKernel_def, hP, map_mul, ← exp_conj, map_neg, h.conj_apply,
    ← mul_assoc, ← exp_add]
  congr 2
  ring

end TauCeti.IsHermitianAction

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

/-- For a commutative Hermitian action and `F (star c) z ∈ L`, the normalised translate by `F c z`
of `K (F (star c) x, ·)`, evaluated at `F c x`, is `K (F (star c) (x + z), F c (x + z))`. -/
theorem normalizedTranslate_poincareKernel_apply_map {c : R} {z : V} (hz : F (star c) z ∈ L)
    (x : V) :
    h.appellHumbertData.normalizedTranslate (F β) (F c z) (h.poincareKernel (F (star c) x))
        (F c x) =
      h.poincareKernel (F (star c) (x + z)) (F c (x + z)) := by
  -- the multipliers of `F (star c) z` and `F c z` agree, and so do the forms `B` on their images
  have hsemi : (h.appellHumbertData.semichar ⟨F (star c) z, hz⟩ : ℂ) =
      Circle.exp (π * h.appellHumbertData.riemannForm (F c z) (F β (F c z))) := by
    rw [h.semichar_appellHumbertData_apply, h.riemannForm_apply_map_star_apply_map_star]
  simp only [AppellHumbertData.normalizedTranslate_apply, Pi.smul_apply, smul_eq_mul,
    AppellHumbertData.twistedTranslate_apply, map_add]
  rw [h.poincareKernel_add_left _ _ hz, hsemi, h.form_appellHumbertData]
  simp only [h.apply_map_star_apply_map_star (Commute.all c (star c))]
  ring

/-- For a commutative Hermitian action, the function `x ↦ K (F (star a) x, F a x)` is
`L`-periodic: the case `z = l ∈ L` of `normalizedTranslate_poincareKernel_apply_map`, where
`N_{F a l}` fixes `K (F (star a) x, ·)`. -/
theorem poincareKernel_map_add (a : R) (x : V) {l : V} (hl : l ∈ L) :
    h.poincareKernel (F (star a) (x + l)) (F a (x + l)) =
      h.poincareKernel (F (star a) x) (F a x) := by
  rw [← h.normalizedTranslate_poincareKernel_apply_map (h.map_mem (star a) hl),
    h.normalizedTranslate_poincareKernel_of_mem _ (h.map_mem a hl)]

/-- For a commutative Hermitian action, the descent to the torus `V ⧸ L` of the `L`-periodic
function `x ↦ K (F (star a) x, F a x)` (`TauCeti.IsHermitianAction.poincareKernel_map_add`). -/
noncomputable def poincareKernelMapDescent (a : R) : V ⧸ L.toAddSubgroup → ℂ :=
  QuotientAddGroup.liftPeriodic L.toAddSubgroup
    (fun x ↦ h.poincareKernel (F (star a) x) (F a x)) fun x _ hl ↦ h.poincareKernel_map_add a x hl

/-- The descent of `x ↦ K (F (star a) x, F a x)` takes the value `K (F (star a) x, F a x)` on the
class of `x`. -/
@[simp]
theorem poincareKernelMapDescent_mk (a : R) (x : V) :
    h.poincareKernelMapDescent a x = h.poincareKernel (F (star a) x) (F a x) :=
  QuotientAddGroup.liftPeriodic_mk _ _ _ x

/-- The quadratic Gauss factor `exp (B (x, F ((c - star c) * (star β * (c - star c) - c)) x))` on
`(c - star c)⁻¹ L` is invariant under translation by `L`. -/
theorem exp_apply_map_eq_of_sub_mem (c : R) {x y : V}
    (hx : F (c - star c) x ∈ L) (hxy : x - y ∈ L) :
    exp (B x (F ((c - star c) * (star β * (c - star c) - c)) x)) =
      exp (B y (F ((c - star c) * (star β * (c - star c) - c)) y)) := by
  have hmem : F (star β * (c - star c) - c)
      (F (c - star c) x - F (β * (c - star c)) (x - y)) ∈ L :=
    h.map_mem _ (sub_mem hx (h.map_mem (β * (c - star c)) hxy))
  refine h.exp_eq_of_mem_lattice hxy hmem ?_
  set z : V := x - y
  have hxy' : x = y + z := by simp [z]
  set κ := c - star c
  set α := star β * κ - c
  have hstarκ : star κ = -κ := by simp [κ]
  have hstarα : star α = β * (-κ) - star c := by simp [α, hstarκ]
  have h1 : B y (F (κ * α) z) = -B y (F (star (α * κ)) z) := by
    rw [← map_neg, ← neg_apply, ← map_neg]; congr 3
    rw [star_mul, hstarκ, hstarα]; simp only [κ, α, h.star_eq]; ring
  have h2 : B z (F (κ * α) y) = B z (F (α * κ) y) := by rw [mul_comm κ α]
  have h3 : B z (F (κ * α) z) =
      B z (F (α * κ - α * (β * κ)) z) - B z (F (star (α * κ - α * (β * κ))) z) := by
    rw [← map_sub, ← sub_apply, ← map_sub]; congr 3
    rw [star_sub, star_mul, star_mul, star_mul, hstarκ, hstarα, h.star_eq]
    simp only [κ, α, h.star_eq]; ring
  have hRHS : F α (F κ (y + z) - F (β * κ) z) = F (α * κ) y + F (α * κ - α * (β * κ)) z := by
    rw [(F κ).map_add, add_sub_assoc, (F α).map_add, (F α).map_sub]
    simp only [← mul_apply_eq_comp, ← map_mul, ← sub_apply, ← map_sub]
  rw [hxy', hRHS]
  simp only [map_add, add_apply, h.apply_map]
  linear_combination h1 + h2 + h3

/-- Unfolding the Poincaré kernel `K (F (star c) x, F c x)` by `l = F (c - star c) (m + z)` with
`m ∈ L` and `z ∈ (c - star c)⁻¹ L ⧸ L`. -/
theorem hasSum_poincareKernel_map [FiniteDimensional ℂ V] [DiscreteTopology L]
    (c : R) (hκ : Function.Injective (F (c - star c))) (x : V) :
    HasSum (fun m : L ↦
        ∑ᶠ z : ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V) ⧸
            L.submoduleOf (ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V)),
          exp (B z.out (F ((c - star c) * (star β * (c - star c) - c)) z.out)) *
            exp (B ((m : V) + x + z.out) (F ((c - star c) * c) ((m : V) + x + z.out))))
      (h.poincareKernel (F (star c) x) (F c x)) := by
  set κ := c - star c
  set M := ZLattice.comap ℂ L (F κ : V →ₗ[ℂ] V)
  set Q := M ⧸ L.submoduleOf M
  have hfin : Finite Q := h.finite_quotient hκ
  let _ : Fintype Q := Fintype.ofFinite Q
  let e : L × Q ≃ L := ZLattice.comapProdEquiv ℂ L (F κ : V →ₗ[ℂ] V) (fun _ ↦ h.map_mem κ) hκ
  have hre := e.hasSum_iff.mpr (h.hasSum_poincareKernel (F (star c) x) (F c x))
  refine hre.prod_fiberwise fun m ↦ ?_
  rw [finsum_eq_sum_of_fintype]
  refine (hasSum_fintype _).congr_fun fun z ↦ ?_
  have hsub : (z.out : V) - ((z.out : V) + m) ∈ L := by simp
  dsimp only [Function.comp_apply]
  rw [h.exp_apply_map_eq_of_sub_mem c z.out.property hsub, h.semichar_inv_eq_exp, ← exp_add,
    ← exp_add]
  congr 1
  have hval : (e (m, z) : V) = F κ ((z.out : V) + m) :=
    ZLattice.comapProdEquiv_apply ℂ L (F κ : V →ₗ[ℂ] V) (fun _ ↦ h.map_mem κ) hκ m z
  have hsubF : F c x - F (star c) x = F κ x := by simp [κ, map_sub, sub_apply]
  rw [hval, hsubF]
  set w : V := (z.out : V) + m
  have hw : (m : V) + x + z.out = w + x := by simp [w]; abel
  rw [hw]
  have hstarκ : star κ = -κ := by simp [κ]
  simp only [map_add, add_apply, h.apply_map, hstarκ, star_star, ← mul_apply_eq_comp, ← map_mul,
    neg_mul, neg_apply, map_neg, h.star_eq]
  have h1 : B w (F ((c - star c) * ((1 - β) * (c - star c) - c)) w) =
      -B w (F (κ * β * κ) w) + B w (F (κ * κ) w) - B w (F (κ * c) w) := by
    rw [← map_neg, ← neg_apply, ← map_neg, ← map_add, ← add_apply, ← map_add, ← map_sub,
      ← sub_apply, ← map_sub]
    congr 3; simp only [κ]; ring
  rw [h1, mul_comm c κ, mul_assoc κ β κ]
  ring

end TauCeti.IsHermitianAction
