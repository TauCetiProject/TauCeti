/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Gluing rigid Floer cylinders of domain-dependent data

Let `u` and `v` be Floer cylinders for domain-dependent data that are the cylindrical data
`(J_t, 0, H_t)` for `s` large along `u` and for `-s` large along `v`, both converging
exponentially to the orbit `x` at the end where they are glued, and let `w_R` be their pre-glued map
(`TauCeti.Floer.preglue`), carrying the translated data of `u` and of `v`. Suppose that `u` and `v`
are *rigid*: their linearized operators on `W^{1,p}(ℝ × S¹, V)`, `2 < p < ∞`, are bijective. Then
there is a radius `r > 0`, independent of `R`, such that for large `R` the glued data have exactly
one weak solution `w_R + ξ` with `‖ξ‖ ≤ r`, and `‖ξ‖ = O(e^{-κ R})`
(`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_forall_ae_floer_preglue_add_iff_of_eventually_eq`).

Existence and the exponential bound are the gluing theorem of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Gluing`. There the solutions near `w_R`
are also parametrized by the kernel of the linearized operator `D_{w_R}`. For rigid cylinders this
kernel is zero, since `D_{w_R}` is surjective and the Fredholm index is additive under gluing.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on uniqueness in the gluing theorem.
-/

public section

open Filter Set Function ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V}
  {Ju Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksu Ktu Ksv Ktv : ℝ × ℝ → V → ℝ}
  {Jg : ℝ → ℝ × ℝ → V → V →L[ℝ] V} {Ksg Ktg : ℝ → ℝ × ℝ → V → ℝ} {C κ : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An estimate between maps of period one in `t` that holds for `t ∈ [0, 1]` holds for all `t`. -/
private theorem eventually_forall_of_forall_mem_Icc {W : Type*} [NormedAddCommGroup W]
    {l : Filter ℝ} {f : ℝ × ℝ → W} {g : ℝ → W} {c : ℝ → ℝ}
    (hf : ∀ s, Periodic (fun t ↦ f (s, t)) 1) (hg : Periodic g 1)
    (h : ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖f (s, t) - g t‖ ≤ c s) :
    ∀ᶠ s in l, ∀ t, ‖f (s, t) - g t‖ ≤ c s := h.mono fun s hs t ↦ by
  obtain ⟨t', ht', heq⟩ := ((hf s).sub hg).exists_mem_Ico₀ one_pos t
  exact (congrArg norm heq).trans_le (hs t' (Ico_subset_Icc_self ht'))

/-- **Rigid Floer cylinders glue to a unique cylinder.** Let `2 < p < ∞`. Under the hypotheses of
`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq`,
suppose that the linearized operators `D_u, D_v : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` have bounded
coefficients and are bijective. Then there are `C'` and `r > 0` such that for every large `R` there
is `ξ ∈ W^{1,p}` of norm at most `C' e^{-κ R}` which is the only element of the ball of radius `r`
for which `w_R + ξ` is a weak solution of the Floer equation of the data `(J_R, K_s^R, K_t^R)`. -/
theorem exists_pos_eventually_exists_forall_ae_floer_preglue_add_iff_of_eventually_eq
    (ω : SymplecticForm V) (hp : 2 < p) (hpt : p ≠ ∞) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hJu : ContDiff ℝ 1 (uncurry Ju)) (hKsu : ContDiff ℝ 2 (uncurry Ksu))
    (hKtu : ContDiff ℝ 2 (uncurry Ktu)) (hJv : ContDiff ℝ 1 (uncurry Jv))
    (hKsv : ContDiff ℝ 2 (uncurry Ksv)) (hKtv : ContDiff ℝ 2 (uncurry Ktv))
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Ju Ksu Ktu u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ω.floerOperator Jv Ksv Ktv v z = 0)
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    (hDu : Bijective (ω.floerSobolevOperator p Ju Ksu Ktu u))
    (hDv : Bijective (ω.floerSobolevOperator p Jv Ksv Ktv v))
    {B C₀ : ℝ} {K M L N : ℝ≥0}
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hJuC : ∀ z y, ‖Ju z y‖ ≤ C₀) (hJvC : ∀ z y, ‖Jv z y‖ ≤ C₀)
    (hJu'K : ∀ z y, ‖fderiv ℝ (Ju z) y‖ ≤ K) (hJv'K : ∀ z y, ‖fderiv ℝ (Jv z) y‖ ≤ K)
    (hJu'L : ∀ z, LipschitzWith M (fderiv ℝ (Ju z)))
    (hJv'L : ∀ z, LipschitzWith M (fderiv ℝ (Jv z)))
    (hGu'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z) y‖ ≤ L)
    (hGv'K : ∀ z y, ‖fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z) y‖ ≤ L)
    (hGu'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Ju Ksu Ktu z)))
    (hGv'L : ∀ z, LipschitzWith N (fderiv ℝ (ω.floerZerothOrder Jv Ksv Ktv z))) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ ξ : W1p V p, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧
      ∀ η : W1p V p, ‖η‖ ≤ r → ((∀ᵐ z ∂stripMeasure,
        fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) p stripMeasure) z).2.1 -
            ω.hamiltonianVectorField (Ksg R z) (preglue x u v R z + continuousValue p η z) +
          Jg R z (preglue x u v R z + continuousValue p η z)
            (fderiv ℝ (preglue x u v R) z (0, 1) + ((η : Lp (V × V × V) p stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (Ktg R z) (preglue x u v R z + continuousValue p η z)) =
          0) ↔ η = ξ) := by
  have hFu := IsFredholm.of_bijective hDu
  have hFv := IsFredholm.of_bijective hDv
  have := hFu.finite_ker
  have := hFv.finite_ker
  obtain ⟨Qu, hQu⟩ := HasRightInverse.of_surjective_of_finiteDimensional_ker hDu.2
  obtain ⟨Qv, hQv⟩ := HasRightInverse.of_surjective_of_finiteDimensional_ker hDv.2
  replace hQu : (ω.floerSobolevOperator p Ju Ksu Ktu u).comp Qu = .id ℝ _ :=
    ContinuousLinearMap.ext hQu
  replace hQv : (ω.floerSobolevOperator p Jv Ksv Ktv v).comp Qv = .id ℝ _ :=
    ContinuousLinearMap.ext hQv
  obtain ⟨hux', hdux', hvx', hdvx'⟩ :=
    ω.tendstoUniformly_atTop_and_atBot_of_exp_bounds hHp hxp hup hvp hκ hux hdux hvx hdvx
  -- By periodicity the exponential bounds hold for all `t`.
  have hgp : Periodic (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) 1 :=
    fun t ↦ by simp only [hHp t, hxp t]
  replace hux := eventually_forall_of_forall_mem_Icc hup hxp hux
  replace hvx := eventually_forall_of_forall_mem_Icc hvp hxp hvx
  replace hdux := eventually_forall_of_forall_mem_Icc (fderiv_add_snd_of_periodic_snd hup) hgp hdux
  replace hdvx := eventually_forall_of_forall_mem_Icc (fderiv_add_snd_of_periodic_snd hvp) hgp hdvx
  obtain ⟨C', hC'⟩ := ω.exists_eventually_exists_norm_le_ae_floer_preglue_add_of_eventually_eq
    hp hpt hJp hHp hx hxp hu hv hκ hux hdux hvx hdvx hJu hKsu hKtu hJv hKsv hKtv hdu hdv hgu hgv
    huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L
  obtain ⟨r, hr, hr'⟩ :=
    ω.exists_pos_eventually_exists_rightInverse_ae_floer_preglue_add_sub_apply_eq_of_eventually_eq
    hp hpt hJp hHp hx hxp hu hv hκ hux hdux hvx hdvx hJu hKsu hKtu hJv hKsv hKtv hdu hdv hgu hgv
    huF hvF hQu hQv huB hvB hJuC hJvC hJu'K hJv'K hJu'L hJv'L hGu'K hGv'K hGu'L hGv'L
  have hind := ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq hpt
    ((cylindrical_data_of_eventually_eq hdu).1 hJu)
    ((cylindrical_data_of_eventually_eq hdu).2.1 hKtu) hJp hHp hx hxp hu hv hux' hdux' hvx' hdvx'
    hdu hdv hgu hgv hMu hMv hFu hFv
  refine ⟨C', r, hr, ?_⟩
  filter_upwards [hC', hr', hind, (Real.tendsto_const_mul_exp_neg_mul_atTop C' hκ).eventually
    (ge_mem_nhds hr)] with R ⟨ξ, hξ, hξF⟩ ⟨Q, hQ, _, huniq, _⟩ ⟨hF, hi⟩ hR
  -- `D_{w_R}` is surjective of index zero, so it is injective, and the kernel components vanish.
  rw [index_eq_zero_of_bijective _ hDu, index_eq_zero_of_bijective _ hDv, add_zero] at hi
  have hinj := (bijective_of_surjective_of_index_eq_zero _ hF.finite_ker
    (fun y ↦ ⟨Q y, DFunLike.congr_fun hQ y⟩) hi).1
  have hker (η : W1p V p) :
      η - Q (ω.floerSobolevOperator p (Jg R) (Ksg R) (Ktg R) (preglue x u v R) η) = 0 :=
    hinj (by rw [map_sub, map_zero, sub_eq_zero]; exact (DFunLike.congr_fun hQ _).symm)
  refine ⟨ξ, hξ, fun η hη ↦ ⟨fun hηF ↦ ?_, fun h ↦ h ▸ hξF⟩⟩
  simpa [hker, sub_eq_zero] using huniq η ξ hη (hξ.trans hR) hηF hξF

end TauCeti.SymplecticForm
