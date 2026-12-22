/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.Poincare.Mean
import TauCeti.Algebra.Module.ZLattice.ComapIndex
import TauCeti.Algebra.Module.ZLattice.Quotient.Haar

/-!
# The theta identity for a Hermitian action

Let `h : TauCeti.IsHermitianAction L F B β` be a Hermitian action of a commutative ring `R` with
involution on a finite-dimensional complex torus `V ⧸ L`, and write `N_x` for its normalised
translations and `Θ` for the theta functions of its Appell–Humbert datum. Let `c ∈ R` be coprime to
`star c`, with `F (c - star c)` injective, and let `F c` and `F (star c)` act trivially on
`L^⊥ ⧸ L`. With `e` representing `F (star c)`, the averaged pull-back along `c`
(`TauCeti.IsHermitianAction.averagedPullback`),
`t ↦ ∑_{z ∈ (star c)⁻¹ L ⧸ L} N_{F (star c) z} (t ∘ F c ∘ e⁻¹)`, acts on `Θ` as a scalar `μ` with
`μ ^ 8 = det (F (star c)) ^ 8`.

The scalar `μ` of `c` and the scalar `ν` of `star c` are means of the Poincaré kernel `K`
(`TauCeti.IsHermitianAction.natCard_mul_integral_poincareKernel_map_eq`): with
`m = ∫ K (F (star c) x, F c x)` over the torus, `μ = #((star c)⁻¹ L ⧸ L) · m`, and, since swapping
`F c` and `F (star c)` conjugates `K` (`TauCeti.IsHermitianAction.poincareKernel_map_eq_conj`),
`ν = #(c⁻¹ L ⧸ L) · conj m`. Composing the two averaged pull-backs, only the diagonal terms
survive (`TauCeti.IsHermitianAction.sum_normalizedTranslate_eq_zero`), so `ν μ = #(c⁻¹ L ⧸ L)`
and `conj m · μ = 1`. With `δ = det F (star c)` and `#((star c)⁻¹ L ⧸ L) = δ · conj δ`, the number
`a = m · conj δ` has `a · conj a = 1` and a real fourth power
(`TauCeti.IsHermitianAction.isSelfAdjoint_integral_poincareKernel_mul_conj_det_pow_four`), so
`a ^ 8 = 1` and `μ ^ 8 = (δ a) ^ 8 = δ ^ 8`.

## Main declarations

* `TauCeti.IsHermitianAction.mul_eq_natCard_of_averagedPullback_eq_smul`: the scalars `μ` of `c`
  and `ν` of `star c` have `ν μ = #(c⁻¹ L ⧸ L)`.
* `TauCeti.IsHermitianAction.pow_eight_eq_det_pow_eight_of_averagedPullback_eq_smul`: a scalar by
  which the averaged pull-back acts on `Θ` has `μ ^ 8 = det (F (star c)) ^ 8`.
* `TauCeti.IsHermitianAction.exists_pow_eight_eq_and_averagedPullback_eq_smul`: the theta
  identity, the averaged pull-back acts as such a scalar.

## Provenance

Adapted from `New.ThetaTori.IsHermitianAction.exists_theta_identity` in
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
`TauCeti.IsHermitianAction.mul_eq_natCard_of_averagedPullback_eq_smul` is adapted from its step
`conj_m_mul_μ`. Here `c ≠ star c` in a domain finite over `ℤ` is replaced by the injectivity of
`F (c - star c)`, the scalar is a hypothesis of the first statement, and the torus mean is taken
against a probability Haar measure on `V ⧸ L` instead of `quotMean`.
-/

public section

open Complex MeasureTheory
open scoped ComplexConjugate

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

local notation "N" => h.appellHumbertData.normalizedTranslate (F β)

/-- The quotient `a⁻¹ L ⧸ L`, the kernel of the multiplication by `a` on `V ⧸ L`. -/
local notation "Q[" a "]" => ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
  L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V))

/-- **The averaged pull-backs along `c` and `star c` compose to `#(c⁻¹ L ⧸ L)`.** Let `c` be
coprime to `star c`, with `F (star c)` trivial on `L^⊥ ⧸ L`, and let `e` and `e'` represent
`F (star c)` and `F c`. If the averaged pull-backs along `c` and `star c` act on the theta
functions of `h` as the scalars `μ` and `ν`, then `ν * μ = #(c⁻¹ L ⧸ L)`. -/
theorem mul_eq_natCard_of_averagedPullback_eq_smul [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {c : R} {e e' : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x)
    (he' : ∀ x, e' x = F c x)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    (hcop : IsCoprime c (star c)) {μ ν : ℂ}
    (hμ : ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback c e t = μ • t)
    (hν : ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback (star c) e' t = ν • t) :
    ν * μ = Nat.card Q[c] := by
  have he_symm (x : V) : e.symm (F (star c) x) = x := by rw [← he, e.symm_apply_apply]
  have he'_symm (x : V) : F c (e'.symm x) = x := by rw [← he', e'.apply_symm_apply]
  have : Finite Q[c] := h.finite_quotient fun x y hxy ↦ e'.injective (by rw [he', he', hxy])
  have : Finite Q[star c] := h.finite_quotient fun x y hxy ↦ e.injective (by rw [he, he, hxy])
  let _ : Fintype Q[c] := Fintype.ofFinite _
  let _ : Fintype Q[star c] := Fintype.ofFinite _
  -- `averagedPullback (star c) e'` sums over `(star (star c))⁻¹ L ⧸ L`, which is `c⁻¹ L ⧸ L`
  have hν_sum (s : V → ℂ) (hs : s ∈ h.appellHumbertData.thetaSpace) :
      ∑ k : Q[c], N (F c k.out) (s ∘ F (star c) ∘ e'.symm) = ν • s := by
    have key : ∀ d, star (star c) = d → ∀ [Fintype Q[d]],
        ∑ k : Q[d], N (F d k.out) (s ∘ F (star c) ∘ e'.symm) = ν • s := by
      rintro d rfl _
      rw [← hν s hs, averagedPullback_apply]
    exact key c (star_star c)
  obtain ⟨t, ht, ht0⟩ := h.isPositive.exists_mem_thetaSpace_ne_zero
  obtain ⟨x, hx⟩ := Function.ne_iff.mp ht0
  replace hx : t x ≠ 0 := by simpa using hx
  -- `(μ • t) ∘ F (star c) ∘ e'⁻¹` is the sum of the translates `N_{F c z} t`, `z ∈ (star c)⁻¹ L`
  have hcomp : (μ • t) ∘ F (star c) ∘ e'.symm = ∑ z : Q[star c], N (F c z.out) t := by
    rw [← hμ t ht, averagedPullback_apply]
    funext y
    simp only [h.normalizedTranslate_map_star_comp_symm he, Function.comp_apply,
      Finset.sum_apply, he_symm, he'_symm]
  have hfix (k : Q[c]) : N (F c k.out) t = t :=
    (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨_, k.out.property⟩
  have hzero : N (F c (0 : Q[star c]).out) t = t := by
    have h0 : ((0 : Q[star c]).out : V) ∈ L := by
      simpa [Submodule.submoduleOf] using
        (Submodule.Quotient.mk_eq_zero _).mp (Submodule.Quotient.mk_out (0 : Q[star c]))
    exact (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨_, h.map_mem c h0⟩
  -- in the double sum only the terms with `z = 0` survive
  have hsum := congrFun (hν_sum (μ • t) (Submodule.smul_mem _ μ ht)) x
  rw [hcomp, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Finset.sum_apply] at hsum
  simp only [map_sum, Finset.sum_apply] at hsum
  rw [Finset.sum_comm, Fintype.sum_eq_single 0 fun z hz ↦
    h.sum_normalizedTranslate_eq_zero (fun l _ ↦ ⟨e'.symm l, he'_symm l⟩) hstar_dual hcop ht hz
      x, hzero] at hsum
  simp only [hfix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [Nat.card_eq_fintype_card]
  exact mul_right_cancel₀ hx (by linear_combination -hsum)

/-- **The scalar of the theta identity.** Let `c` be coprime to `star c`, with `F (c - star c)`
injective, `F c` and `F (star c)` trivial on `L^⊥ ⧸ L`, and `e` representing `F (star c)`. If the
averaged pull-back along `c` acts on the theta functions of `h` as the scalar `μ`, then
`μ ^ 8 = det (F (star c)) ^ 8`. -/
theorem pow_eight_eq_det_pow_eight_of_averagedPullback_eq_smul [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] {c : R} {e : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x)
    (hc_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F c a - a ∈ L)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    (hκ : Function.Injective (F (c - star c))) (hcop : IsCoprime c (star c)) {μ : ℂ}
    (hμ : ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback c e t = μ • t) :
    μ ^ 8 = LinearMap.det (F (star c) : V →ₗ[ℂ] V) ^ 8 := by
  borelize V
  -- `e'` represents `F c`, which is bijective as its adjoint `F (star c)` is
  have hinj : Function.Injective (F c) :=
    h.injective_map_of_surjective_map_star fun y ↦ ⟨e.symm y, by rw [← he, e.apply_symm_apply]⟩
  let e' : V ≃L[ℂ] V := (LinearEquiv.ofBijective (F c : V →ₗ[ℂ] V)
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (F c : V →ₗ[ℂ] V))).mp hinj⟩)
    |>.toContinuousLinearEquiv
  have he' (x : V) : e' x = F c x := rfl
  -- the scalar `ν` of the averaged pull-back along `star c`
  obtain ⟨ν, hν⟩ := h.exists_averagedPullback_eq_smul (c := star c) (e := e')
    (fun x ↦ by rw [star_star]; rfl) hstar_dual (by simpa only [star_star] using hc_dual)
  -- a probability Haar measure `ρ` on the torus
  let ρ₁ : Measure (V ⧸ L.toAddSubgroup) := ZLattice.quotientHaar L Measure.addHaar
  have hρ_fin : ρ₁ Set.univ ≠ ⊤ := measure_ne_top ρ₁ Set.univ
  have hρ_pos : ρ₁ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne ρ₁)
  let ρ : Measure (V ⧸ L.toAddSubgroup) := (ρ₁ Set.univ)⁻¹ • ρ₁
  have : ρ.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul ρ₁
    (ENNReal.inv_ne_zero.mpr hρ_fin) (ENNReal.inv_ne_top.mpr hρ_pos)
  have : IsProbabilityMeasure ρ := isProbabilityMeasureSMul
  -- the descent `Φ` of `x ↦ K (F (star c) x, F c x)` and its mean `m`
  let Φ : V ⧸ L.toAddSubgroup → ℂ := QuotientAddGroup.liftPeriodic L.toAddSubgroup
    (fun x ↦ h.poincareKernel (F (star c) x) (F c x)) fun x l hl ↦ h.poincareKernel_map_add c x hl
  have hΦ (x : V) : Φ x = h.poincareKernel (F (star c) x) (F c x) :=
    QuotientAddGroup.liftPeriodic_mk _ _ _ x
  set m : ℂ := ∫ q, Φ q ∂ρ
  set δ : ℂ := LinearMap.det (F (star c) : V →ₗ[ℂ] V)
  -- `μ = #((star c)⁻¹ L ⧸ L) * m` and `ν = #(c⁻¹ L ⧸ L) * conj m`, with `ν * μ = #(c⁻¹ L ⧸ L)`
  have hμm : (Nat.card Q[star c] : ℂ) * m = μ :=
    h.natCard_mul_integral_poincareKernel_map_eq he ρ hΦ hμ
  have hνm : (Nat.card Q[c] : ℂ) * conj m = ν := by
    have hν_mean := h.natCard_mul_integral_poincareKernel_map_eq (c := star c) (e := e')
      (fun x ↦ by rw [star_star]; rfl) ρ (Φ := fun q ↦ conj (Φ q))
      (fun x ↦ by rw [hΦ, star_star, h.poincareKernel_map_eq_conj]) hν
    rwa [star_star, integral_conj] at hν_mean
  have hcard_star : (Nat.card Q[star c] : ℂ) = δ * conj δ := by
    rw [Complex.mul_conj]
    exact_mod_cast ZLattice.natCard_quotient_comap_eq_normSq_det L
      (f := (F (star c) : V →ₗ[ℂ] V)) fun l hl ↦ h.map_mem (star c) hl
  have hνμ := h.mul_eq_natCard_of_averagedPullback_eq_smul he he' hstar_dual hcop hμ hν
  have hconj_mμ : conj m * μ = 1 := by
    have : Finite Q[c] := h.finite_quotient hinj
    rw [← hνm, mul_assoc] at hνμ
    exact (mul_eq_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).mp hνμ
  -- `a = m * conj δ` has `a * conj a = 1` and a real fourth power, so `a ^ 8 = 1`
  have hreal : conj ((m * conj δ) ^ 4) = (m * conj δ) ^ 4 :=
    h.isSelfAdjoint_integral_poincareKernel_mul_conj_det_pow_four c hκ ρ hΦ
  have ha : m * conj δ * conj (m * conj δ) = 1 := by
    rw [← hconj_mμ, ← hμm, hcard_star, map_mul, Complex.conj_conj]
    ring
  have hμ_eq : μ = δ * (m * conj δ) := by rw [← hμm, hcard_star]; ring
  rw [map_pow] at hreal
  calc μ ^ 8
    _ = δ ^ 8 * ((m * conj δ) ^ 4 * conj (m * conj δ) ^ 4) := by rw [hreal, hμ_eq]; ring
    _ = δ ^ 8 * (m * conj δ * conj (m * conj δ)) ^ 4 := by ring
    _ = δ ^ 8 := by rw [ha, one_pow, mul_one]

/-- **The theta identity.** Let `c` be coprime to `star c`, with `F (c - star c)` injective, `F c`
and `F (star c)` trivial on `L^⊥ ⧸ L`, and `e` representing `F (star c)`. Then the averaged
pull-back along `c` acts on the theta functions of `h` as a scalar `μ` with
`μ ^ 8 = det (F (star c)) ^ 8`. -/
theorem exists_pow_eight_eq_and_averagedPullback_eq_smul [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] {c : R} {e : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x)
    (hc_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F c a - a ∈ L)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    (hκ : Function.Injective (F (c - star c))) (hcop : IsCoprime c (star c)) :
    ∃ μ : ℂ, μ ^ 8 = LinearMap.det (F (star c) : V →ₗ[ℂ] V) ^ 8 ∧
      ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback c e t = μ • t := by
  obtain ⟨μ, hμ⟩ := h.exists_averagedPullback_eq_smul he hc_dual hstar_dual
  exact ⟨μ, h.pow_eight_eq_det_pow_eight_of_averagedPullback_eq_smul he hc_dual hstar_dual hκ hcop
    hμ, hμ⟩

end TauCeti.IsHermitianAction
