/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
public import TauCeti.Analysis.Complex.AppellHumbert.PoincareSeries
import TauCeti.Algebra.Module.ZLattice.ComapIndex

/-!
# The Poincaré kernel of a Hermitian action and its unfolding

Let `h : TauCeti.IsHermitianAction L F B β` be a Hermitian action of a `StarRing R` on a complex
normed space `V` with subgroup `L`. The **Poincaré kernel** of `h` is
`K (x, y) = exp (-B (x, x)) · P_{B (x, ·)} (y)` (`TauCeti.IsHermitianAction.poincareKernel`).
It satisfies the left translation law
`K (x + l, y) = χ (l)⁻¹ exp (-(B (l, x) + B (l, l) / 2)) K (x, y)` for `l ∈ L`
(`TauCeti.IsHermitianAction.poincareKernel_add_left`), and when `V` is finite-dimensional and `L`
is discrete its defining series converges to `K (x, y)`
(`TauCeti.IsHermitianAction.hasSum_poincareKernel`). When `R` is commutative, the left translation
law and `TauCeti.AppellHumbertData.poincareSeries_add` cancel on the two sides, so
`x ↦ K (F (star a) x, F a x)` is `L`-periodic (`TauCeti.IsHermitianAction.poincareKernel_map_add`).

When `V` is finite-dimensional, `L` is discrete, and `c ∈ R` has `κ = c - star c` acting
injectively on `V`, the quadratic Gauss factor `exp (B (x, F (κ (star β · κ - c)) x))` descends to
`κ⁻¹ L ⧸ L` (`TauCeti.IsHermitianAction.exp_apply_map_eq_of_sub_mem`), and reindexing the series
by `l = F κ (m + z)` with `m ∈ L` and `z ∈ κ⁻¹ L ⧸ L` unfolds `K (F (star c) x, F c x)` into a
sum over `L` of finite sums over `κ⁻¹ L ⧸ L`
(`TauCeti.IsHermitianAction.hasSum_poincareKernel_map`).

## Provenance

Adapted from `grh/src/Lib/Shimura/GoodReduction/GaussSums.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
stated here in terms of `TauCeti.IsHermitianAction` and `TauCeti.AppellHumbertData.poincareSeries`.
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

/-- Series expansion of the Poincaré kernel:
`K (x, y) = ∑' l : L, χ (l)⁻¹ * exp (B x (y - x + l) - B l y - B l l / 2)`. -/
theorem poincareKernel_eq_tsum (x y : V) :
    h.poincareKernel x y =
      ∑' l : L, (h.appellHumbertData.semichar l : ℂ)⁻¹ *
        exp (B x (y - x + l) - B l y - B l l / 2) := by
  rw [poincareKernel_def, AppellHumbertData.poincareSeries_def, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  rw [AppellHumbertData.factor_inv_mul_exp_eq]
  simp only [complexBilinearPart_appellHumbertData, hermitianPart_appellHumbertData,
    zero_apply, zero_div, zero_add]
  rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
  congr 2; simp only [map_add, map_sub]; ring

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
  have hform : B l m - B m l = 2 * π * I * (h.appellHumbertData.riemannForm m l : ℂ) := by
    simpa only [h.form_appellHumbertData] using h.appellHumbertData.form_sub_form (m : V) l
  rw [hsemi, mul_inv, mul_inv, ← exp_neg, Submodule.coe_add]
  have hexp : exp (-(π * I * (h.appellHumbertData.riemannForm m l : ℂ))) *
      exp (B (x + l) (y - (x + l) + (m + l)) - B (m + l) y - B (m + l) (m + l) / 2) =
      exp (-(B l x + B l l / 2)) * exp (B x (y - x + m) - B m y - B m m / 2) := by
    rw [← exp_add, ← exp_add]; congr 1
    simp only [map_add, map_sub, add_apply]
    linear_combination (1 / 2 : ℂ) * hform
  calc (exp (-(π * I * (h.appellHumbertData.riemannForm m l : ℂ))) *
        (h.appellHumbertData.semichar m : ℂ)⁻¹ * (h.appellHumbertData.semichar ⟨l, hl⟩ : ℂ)⁻¹) *
        exp (B (x + l) (y - (x + l) + (m + l)) - B (m + l) y - B (m + l) (m + l) / 2)
      = (h.appellHumbertData.semichar ⟨l, hl⟩ : ℂ)⁻¹ * (h.appellHumbertData.semichar m : ℂ)⁻¹ *
        (exp (-(π * I * (h.appellHumbertData.riemannForm m l : ℂ))) *
          exp (B (x + l) (y - (x + l) + (m + l)) - B (m + l) y - B (m + l) (m + l) / 2)) := by
        ring
    _ = _ := by rw [hexp]; ring

/-- Convergence of the defining series of the Poincaré kernel for a finite-dimensional space `V`
and discrete subgroup `L`. -/
theorem hasSum_poincareKernel [FiniteDimensional ℂ V] [DiscreteTopology L] (x y : V) :
    HasSum (fun l : L ↦ (h.appellHumbertData.semichar l : ℂ)⁻¹ *
        exp (B x (y - x + l) - B l y - B l l / 2))
      (h.poincareKernel x y) := by
  rw [poincareKernel_eq_tsum]
  have h1 := (h.isPositive.summable_factor_inv_mul_exp (B x) y).mul_left (exp (-B x x))
  refine (h1.congr fun l ↦ ?_).hasSum
  rw [AppellHumbertData.factor_inv_mul_exp_eq]
  simp only [complexBilinearPart_appellHumbertData, hermitianPart_appellHumbertData,
    zero_apply, zero_div, zero_add]
  rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
  congr 2; simp only [map_add, map_sub]; ring

end TauCeti.IsHermitianAction

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

/-- For a commutative Hermitian action, the function `x ↦ K (F (star a) x, F a x)` is
`L`-periodic. -/
theorem poincareKernel_map_add (a : R) (x : V) {l : V} (hl : l ∈ L) :
    h.poincareKernel (F (star a) (x + l)) (F a (x + l)) =
      h.poincareKernel (F (star a) x) (F a x) := by
  set D := h.appellHumbertData
  have hR : h.poincareKernel (F (star a) x) (F a x + F a l) =
      D.factor ⟨F a l, h.map_mem a hl⟩ (F a x) *
        h.poincareKernel (F (star a) x) (F a x) := by
    rw [poincareKernel_def, poincareKernel_def,
      D.poincareSeries_add (B (F (star a) x)) (F a x) ⟨F a l, h.map_mem a hl⟩, mul_left_comm]
  rw [map_add, map_add, h.poincareKernel_add_left _ _ (h.map_mem (star a) hl), hR,
    AppellHumbertData.factor_def, h.form_appellHumbertData]
  have hsemi : D.semichar ⟨F (star a) l, h.map_mem (star a) hl⟩ =
      D.semichar ⟨F a l, h.map_mem a hl⟩ := by
    rw [h.semichar_appellHumbertData_apply, h.semichar_appellHumbertData_apply]
    congr 2; rw [h.riemannForm_apply_map, h.riemannForm_apply_map, star_star]
    have hcomm : F (star a) (F β (F a l)) = F a (F β (F (star a) l)) := by
      simp only [← mul_apply_eq_comp, ← map_mul]; congr 2; ring
    rw [hcomm]
  have hB (u : V) : B (F (star a) l) (F (star a) u) = B (F a l) (F a u) := by
    rw [h.apply_map, star_star, h.apply_map]
    simp only [← mul_apply_eq_comp, ← map_mul, mul_comm (star a) a]
  rw [hsemi, hB x, hB l]; dsimp only
  have hsc : (D.semichar ⟨F a l, h.map_mem a hl⟩ : ℂ) ≠ 0 := Circle.coe_ne_zero _
  calc ((D.semichar ⟨F a l, h.map_mem a hl⟩ : ℂ)⁻¹ *
          exp (-(B (F a l) (F a x) + B (F a l) (F a l) / 2))) *
        ((D.semichar ⟨F a l, h.map_mem a hl⟩ : ℂ) *
          exp (B (F a l) (F a x) + B (F a l) (F a l) / 2) *
          h.poincareKernel (F (star a) x) (F a x))
      = ((D.semichar ⟨F a l, h.map_mem a hl⟩ : ℂ)⁻¹ *
          (D.semichar ⟨F a l, h.map_mem a hl⟩ : ℂ)) *
        (exp (-(B (F a l) (F a x) + B (F a l) (F a l) / 2)) *
          exp (B (F a l) (F a x) + B (F a l) (F a l) / 2)) *
        h.poincareKernel (F (star a) x) (F a x) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hsc, ← exp_add, neg_add_cancel, exp_zero, one_mul, one_mul]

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
  have hF (r₁ r₂ : R) (u : V) : F r₁ (F r₂ u) = F (r₁ * r₂) u := by
    rw [← mul_apply_eq_comp, ← map_mul]
  have hstarκ : star κ = -κ := by simp [κ]
  have hstarα : star α = β * (-κ) - star c := by simp [α, hstarκ]
  have h1 : B y (F (κ * α) z) = -B y (F (star (α * κ)) z) := by
    rw [← map_neg, ← neg_apply, ← map_neg]; congr 3
    rw [star_mul, hstarκ, hstarα]; simp only [κ, α, h.star_eq]; ring
  have h2 : B z (F (κ * α) y) = B z (F (α * κ) y) := by rw [mul_comm]
  have h3 : B z (F (κ * α) z) = B z (F (α * κ - α * (β * κ)) z) -
      B z (F (star (α * κ - α * (β * κ))) z) := by
    rw [← map_sub, ← sub_apply, ← map_sub]; congr 3
    rw [star_sub, star_mul, star_mul, star_mul, hstarκ, hstarα, h.star_eq]
    simp only [κ, α, h.star_eq]; ring
  have hRHS : F α (F κ (y + z) - F (β * κ) z) = F (α * κ) y + F (α * κ - α * (β * κ)) z := by
    rw [(F κ).map_add, add_sub_assoc, (F α).map_add, (F α).map_sub, hF, hF, hF, ← sub_apply,
      ← map_sub]
  rw [hxy', hRHS]
  simp only [map_add, add_apply, h.apply_map]
  linear_combination h1 + h2 + h3

private noncomputable def comapProdEquiv [FiniteDimensional ℂ V] (c : R)
    (hκ : Function.Injective (F (c - star c))) :
    L × (ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V))) ≃ L :=
  let κ := c - star c
  let M := ZLattice.comap ℂ L (F κ : V →ₗ[ℂ] V)
  let Q := M ⧸ L.submoduleOf M
  let hbij : Function.Bijective (F κ : V →ₗ[ℂ] V) :=
    ⟨hκ, LinearMap.injective_iff_surjective.mp hκ⟩
  let eLin : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective (F κ : V →ₗ[ℂ] V) hbij
  let eMul : M ≃ L :=
    { toFun u := ⟨F κ u, u.property⟩
      invFun l := ⟨eLin.symm l, by simp [M, ZLattice.comap, eLin]⟩
      left_inv u := Subtype.ext (eLin.symm_apply_apply u)
      right_inv l := Subtype.ext (eLin.apply_symm_apply l) }
  let hadd (p : L × Q) : (p.2.out : V) + p.1 ∈ M := by
    simp only [M, ZLattice.comap, Submodule.mem_comap, LinearMap.coe_restrictScalars, map_add]
    exact add_mem p.2.out.property (h.map_mem κ p.1.property)
  let mkQ : M → Q := Submodule.Quotient.mk
  let eRep : L × Q ≃ M :=
    { toFun p := ⟨(p.2.out : V) + p.1, hadd p⟩
      invFun u :=
        (⟨(u : V) - ((mkQ u).out : V),
          (Submodule.Quotient.eq (L.submoduleOf M)).mp (Quotient.out_eq' _).symm⟩, mkQ u)
      left_inv p := by
        have hmk : mkQ ⟨(p.2.out : V) + p.1, hadd p⟩ = p.2 := by
          trans mkQ p.2.out
          · rw [Submodule.Quotient.eq]
            simp [Submodule.submoduleOf]
          · exact Quotient.out_eq p.2
        refine Prod.ext (Subtype.ext ?_) hmk
        dsimp only
        rw [hmk]
        exact add_sub_cancel_left _ _
      right_inv u := Subtype.ext (add_sub_cancel _ _) }
  eRep.trans eMul

private theorem comapProdEquiv_apply [FiniteDimensional ℂ V] (c : R)
    (hκ : Function.Injective (F (c - star c))) (m : L)
    (z : ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (c - star c) : V →ₗ[ℂ] V))) :
    (comapProdEquiv h c hκ (m, z) : V) = F (c - star c) ((z.out : V) + m) := rfl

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
  have hbij : Function.Bijective (F κ : V →ₗ[ℂ] V) :=
    ⟨hκ, LinearMap.injective_iff_surjective.mp hκ⟩
  have hdet : LinearMap.det (F κ : V →ₗ[ℂ] V) ≠ 0 := by
    have h0 := (LinearEquiv.ofBijective (F κ : V →ₗ[ℂ] V) hbij).det.ne_zero
    rwa [LinearEquiv.coe_det] at h0
  have hfin : Finite Q := ZLattice.finite_quotient_comap_complex_of_det_ne_zero L
    (fun l hl ↦ h.map_mem κ hl) hdet
  let _ : Fintype Q := Fintype.ofFinite Q
  have hre := (comapProdEquiv h c hκ).hasSum_iff.mpr
    (h.hasSum_poincareKernel (F (star c) x) (F c x))
  refine hre.prod_fiberwise fun m ↦ ?_
  rw [finsum_eq_sum_of_fintype]
  refine (hasSum_fintype _).congr_fun fun z ↦ ?_
  have hsub : (z.out : V) - ((z.out : V) + m) ∈ L := by simp
  dsimp only [Function.comp_apply]
  rw [h.exp_apply_map_eq_of_sub_mem c z.out.property hsub, h.semichar_inv_eq_exp, ← exp_add,
    ← exp_add]
  congr 1
  have hval : (comapProdEquiv h c hκ (m, z) : V) = F κ ((z.out : V) + m) :=
    comapProdEquiv_apply h c hκ m z
  have hsubF : F c x - F (star c) x = F κ x := by simp [κ, map_sub, sub_apply]
  rw [hval, hsubF]
  set w : V := (z.out : V) + m
  have hw : (m : V) + x + z.out = w + x := by simp [w]; abel
  rw [hw]
  have hF (r₁ r₂ : R) (u : V) : F r₁ (F r₂ u) = F (r₁ * r₂) u := by
    rw [← mul_apply_eq_comp, ← map_mul]
  have hstarκ : star κ = -κ := by simp [κ]
  simp only [map_add, add_apply, h.apply_map, hF, hstarκ, star_star, map_neg, neg_apply, h.star_eq]
  have h1 : B w (F ((c - star c) * ((1 - β) * (c - star c) - c)) w) =
      -B w (F (κ * β * κ) w) + B w (F (κ * κ) w) - B w (F (κ * c) w) := by
    rw [← map_neg, ← neg_apply, ← map_neg, ← map_add, ← add_apply, ← map_add,
      ← map_sub, ← sub_apply, ← map_sub]
    congr 3; simp only [κ]; ring
  have h2 : B x (F (c * κ) w) = B x (F (κ * c) w) := by rw [mul_comm c κ]
  have h3 : B x (F (c * κ) x) = B x (F (κ * c) x) := by rw [mul_comm c κ]
  rw [h1, h2, h3, mul_assoc κ β κ]; ring

end TauCeti.IsHermitianAction
