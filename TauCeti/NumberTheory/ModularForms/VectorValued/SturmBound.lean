/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.WeakForm

/-!
# Sturm comparison of vector-valued forms with a congruence kernel

Let `Γ ≤ SL₂(ℤ)`, let `ρ : Γ → GL_ι(ℂ)` be a finite-dimensional representation and let
`F : ℍ → ℂ^ι` satisfy `F ∣[k] γ = ρ(γ) F` componentwise for `γ ∈ Γ`, with holomorphic components
of at most exponential growth at every cusp. If `ρ` is trivial on a subgroup `Γ' ≤ Γ`, each
component of `F` is a scalar weak form of weight `k` on `Γ'`
(`TauCeti.VectorValuedModularForm.isWeakForm_apply`). For `Γ' = Γ(N)` this reduces equality of
two such forms to finitely many scalar Laurent coefficients
(`TauCeti.VectorValuedModularForm.eq_of_sturm_bound`). The kernel containment is a hypothesis,
proved independently for the representation at hand.

The scalar statement is `TauCeti.IsWeakForm.eq_zero_of_sturm_bound`. Let `f` be a weak form of
weight `k` on `Γ(N)` such that `f Δᵐ` is bounded at every cusp, so that `f Δᵐ` is a modular form
of weight `K = k + 12 m` on `Γ(N)`, and let `B = ⌊K [SL₂(ℤ) : Γ(N)] / 12⌋` be its Sturm bound in
the parameter `q_N = exp (2 π i τ / N)`, the strict width of `Γ(N)` at `i∞`. In `q_N` the
discriminant has order `N` (`TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow`),
so `Δᵐ` has order `m N`. Since `f Δᵐ` has no pole at `i∞`, the Laurent expansion of `f` in `q_N`
has no coefficient below `-m N`. If its coefficients of index `ℓ` with `-m N ≤ ℓ ≤ B - m N` all
vanish, then `f Δᵐ` vanishes to order greater than `B`, so it is zero by the Sturm bound
`ModularForm.sturm_bound_finiteIndex_SL2Z`, and so is `f` because `Δ` has no zeros on `ℍ`.
Boundedness of `f Δᵐ` at every cusp is needed, not only at `i∞`: a pole of `f` at another cusp
that `Δᵐ` does not clear would make `f Δᵐ` fail to be a modular form.

## Main declarations

* `TauCeti.VectorValuedModularForm.isWeakForm_apply`: on a subgroup where the representation is
  trivial, the components are scalar weak forms.
* `TauCeti.IsWeakForm.eq_zero_of_sturm_bound`: a weak form on `Γ(N)` whose poles are cleared by
  `Δᵐ` at every cusp, and whose Laurent coefficients at `i∞` vanish from `-m N` up to `B - m N`,
  is zero.
* `TauCeti.VectorValuedModularForm.eq_of_sturm_bound`: two vector-valued forms for a
  representation trivial on `Γ(N)` agree once all components of their difference have their poles
  cleared by `Δᵐ` at every cusp and their Laurent coefficients at `i∞` agree from `-m N` up to
  `B - m N`.

## References

* J. Sturm, *On the congruence of modular forms*, Number theory (New York, 1984–1985), Lecture
  Notes in Math. 1240, Springer, 1987, 275–280.
* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, §2.
* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, Definition 7.3.1.
-/

public section

open UpperHalfPlane ModularForm CongruenceSubgroup Asymptotics Matrix
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Manifold

namespace TauCeti

variable {k : ℤ}

/-- **A Sturm test for weak forms on `Γ(N)`.** Let `f` be a weak form of weight `k` on `Γ(N)` such
that `f Δᵐ` is bounded at every cusp, and let `B = ⌊(k + 12 m) [SL₂(ℤ) : Γ(N)] / 12⌋` be the Sturm
bound in weight `k + 12 m`. If the Laurent coefficients of `f` at `i∞` in
`q_N = exp (2 π i τ / N)` vanish at every index `ℓ` with `-m N ≤ ℓ ≤ B - m N`, then `f = 0`. The
coefficients below `-m N` vanish automatically, since `f Δᵐ` has no pole at `i∞`. -/
theorem IsWeakForm.eq_zero_of_sturm_bound {N : ℕ} [NeZero N] {f : ℍ → ℂ} (m : ℕ)
    (hf : IsWeakForm (Gamma N) k f)
    (hpole : ∀ g : SL(2, ℤ),
      IsBoundedAtImInfty ((f * discriminant ^ m) ∣[k + 12 * (m : ℤ)] g))
    (hcoeff : ∀ ℓ : ℤ, -(m : ℤ) * N ≤ ℓ →
      ℓ ≤ ((((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12 : ℕ) : ℤ) - m * N →
      (laurentQExpansion N f).coeff ℓ = 0) :
    f = 0 := by
  set B := ((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12
  have hΔm : IsWeakForm (Gamma N) (12 * m) (discriminant ^ m) := by
    have := (isWeakForm_discriminant.pow m).mono (le_top : Gamma N ≤ ⊤)
    rwa [mul_comm] at this
  -- `f Δᵐ` is a modular form of weight `k + 12 m` on `Γ(N)`
  obtain ⟨P, hP⟩ := exists_modularForm_coe_eq_iff.mpr ⟨hf.mul hΔm, hpole⟩
  have hPan : AnalyticAt ℂ (cuspFunction N P) 0 := by
    simpa [strictLevel_Gamma] using
      ModularFormClass.analyticAt_cuspFunction_slash (Γ := Gamma N) P 1
  have hL : laurentQExpansion N P =
      laurentQExpansion N f * laurentQExpansion N (discriminant ^ m) := by
    rw [hP, laurentQExpansion_mul hf.meromorphicAt_cuspFunction_level
      hΔm.meromorphicAt_cuspFunction_level]
  have hord := TauCeti.ModularForm.orderTop_laurentQExpansion_discriminant_pow (N := N) m
  -- the Laurent expansion of `f` has order greater than `B - m N`
  have hlt : (((B : ℤ) - m * N : ℤ) : WithTop ℤ) < (laurentQExpansion N f).orderTop := by
    by_contra! hle
    obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have h0 := (analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
      hPan.meromorphicAt).mp hPan
    rw [hL, HahnSeries.orderTop_mul, ← ho, hord, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_le_coe] at h0
    rw [← ho, WithTop.coe_le_coe] at hle
    exact HahnSeries.coeff_orderTop_ne ho.symm (hcoeff o (by push_cast at h0; linarith) hle)
  -- so `f Δᵐ` vanishes to order greater than `B` at `i∞`
  have hPord : ((B : ℤ) : WithTop ℤ) < (laurentQExpansion N P).orderTop := by
    rw [hL, HahnSeries.orderTop_mul, hord]
    calc ((B : ℤ) : WithTop ℤ) = (((B : ℤ) - m * N : ℤ) : WithTop ℤ) + ((m * N : ℕ) : ℤ) := by
          rw [← WithTop.coe_add, WithTop.coe_inj]
          push_cast
          ring
      _ < _ := WithTop.add_lt_add_right WithTop.coe_ne_top hlt
  have hP0 : P = 0 := by
    refine ModularForm.sturm_bound_finiteIndex_SL2Z P (lt_of_lt_of_le
      (by exact_mod_cast Nat.lt_succ_self B) (PowerSeries.nat_le_order _ _ fun i hi ↦ ?_))
    have hi' : ((i : ℤ) : WithTop ℤ) < (laurentQExpansion N P).orderTop :=
      lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp hi) hPord
    have := HahnSeries.coeff_eq_zero_of_lt_orderTop hi'
    rwa [laurentQExpansion_of_analyticAt hPan, LaurentSeries.coeff_coe_powerSeries,
      ← strictWidthInfty_Gamma N] at this
  funext τ
  have hτ := congrFun hP τ
  rw [hP0] at hτ
  simpa [discriminant_ne_zero τ] using hτ.symm

namespace VectorValuedModularForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)}

/-- **Components on the kernel are scalar weak forms.** Let `F : ℍ → ℂ^ι` have holomorphic
components of at most exponential growth at every cusp and satisfy `F ∣[k] γ = ρ(γ) F`
componentwise for `γ ∈ Γ`. If `ρ` is trivial on `Γ' ≤ Γ`, every component of `F` is a weak form
of weight `k` on `Γ'`. -/
theorem isWeakForm_apply {Γ' : Subgroup SL(2, ℤ)} (ρ : Γ →* GL ι ℂ) (hΓ' : Γ' ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Γ' → ρ γ = 1) {F : ℍ → ι → ℂ}
    (hhol : ∀ j, MDiff (fun τ ↦ F τ j))
    (haut : ∀ (γ : Γ) (τ : ℍ) (j : ι),
      ((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ = ((ρ γ).val *ᵥ F τ) j)
    (hgrowth : ∀ (j : ι) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty] fun τ : ℍ ↦ Real.exp (C * τ.im))
    (j : ι) : IsWeakForm Γ' k fun τ ↦ F τ j where
  mdifferentiable := hhol j
  slash_eq γ hγ := by
    funext τ
    simpa [hker ⟨γ, hΓ' hγ⟩ hγ] using haut ⟨γ, hΓ' hγ⟩ τ j
  exists_isBigO_exp := hgrowth j

/-- **Sturm comparison of vector-valued forms with a congruence kernel.** Let `ρ : Γ → GL_ι(ℂ)` be
trivial on `Γ(N) ≤ Γ`, and let `F, G : ℍ → ℂ^ι` satisfy `F ∣[k] γ = ρ(γ) F` and
`G ∣[k] γ = ρ(γ) G` componentwise for `γ ∈ Γ`, with holomorphic components of at most
exponential growth at every cusp. Suppose that every component of `(F - G) Δᵐ` is bounded at every
cusp, and put `B = ⌊(k + 12 m) [SL₂(ℤ) : Γ(N)] / 12⌋`. If the Laurent coefficients of each
component of `F` and `G` at `i∞`, in `q_N = exp (2 π i τ / N)`, agree at every index `ℓ` with
`-m N ≤ ℓ ≤ B - m N`, then `F = G`. -/
theorem eq_of_sturm_bound {N : ℕ} [NeZero N] (m : ℕ) (ρ : Γ →* GL ι ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1) {F G : ℍ → ι → ℂ}
    (hFhol : ∀ j, MDiff (fun τ ↦ F τ j)) (hGhol : ∀ j, MDiff (fun τ ↦ G τ j))
    (hFaut : ∀ (γ : Γ) (τ : ℍ) (j : ι),
      ((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ = ((ρ γ).val *ᵥ F τ) j)
    (hGaut : ∀ (γ : Γ) (τ : ℍ) (j : ι),
      ((fun z ↦ G z j) ∣[k] (γ : SL(2, ℤ))) τ = ((ρ γ).val *ᵥ G τ) j)
    (hFgrowth : ∀ (j : ι) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty] fun τ : ℍ ↦ Real.exp (C * τ.im))
    (hGgrowth : ∀ (j : ι) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ G τ j) ∣[k] g) =O[atImInfty] fun τ : ℍ ↦ Real.exp (C * τ.im))
    (hpole : ∀ (j : ι) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ F τ j - G τ j) * discriminant ^ m) ∣[k + 12 * (m : ℤ)] g))
    (hcoeff : ∀ (j : ι) (ℓ : ℤ), -(m : ℤ) * N ≤ ℓ →
      ℓ ≤ ((((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12 : ℕ) : ℤ) - m * N →
      (laurentQExpansion N fun τ ↦ F τ j).coeff ℓ =
        (laurentQExpansion N fun τ ↦ G τ j).coeff ℓ) :
    F = G := by
  funext τ j
  have hF := isWeakForm_apply ρ hΓ hker hFhol hFaut hFgrowth j
  have hG := isWeakForm_apply ρ hΓ hker hGhol hGaut hGgrowth j
  have h0 := (hF.sub hG).eq_zero_of_sturm_bound m (hpole j) fun ℓ hℓ hℓ' ↦ by
    rw [laurentQExpansion_sub hF.meromorphicAt_cuspFunction_level
      hG.meromorphicAt_cuspFunction_level, HahnSeries.coeff_sub, hcoeff j ℓ hℓ hℓ', sub_self]
  exact sub_eq_zero.mp (congrFun h0 τ)

end VectorValuedModularForm

end TauCeti
