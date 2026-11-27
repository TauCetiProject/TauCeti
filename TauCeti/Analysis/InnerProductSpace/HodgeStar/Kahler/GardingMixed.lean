/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Mixed
public import TauCeti.Analysis.MvPolynomial.NewtonMaclaurin
import TauCeti.Analysis.Convex.SpectralFunction
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.TopPower
import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone
import TauCeti.Analysis.PDE.FullyNonlinear.HessianCone.Concave

/-!
# Gårding's mixed inequality for (1,1)-forms

Let `E` be a complex inner product space of dimension `n`, with `ω` the Kähler form of
multiplication by `i`, and let `M_k` be the polarization of `α ↦ σ_k(λ[α])` on real (1,1)-forms
(`TauCeti.AlmostComplexStructure.mixedEsymm`). **Gårding's mixed inequality** says that for
`λ[α]` in the closure of `Γ_k` and `λ[β] ∈ Γ_k`

`M_k(α, β, …, β) ≥ σ_k(λ[α]) ^ (1 / k) · σ_k(λ[β]) ^ ((k - 1) / k)`,

so that, by the mixed form identity
`α ∧ β ^ (k - 1) ∧ ω ^ (n - k) = (k! (n - k)! / n!) · M_k(α, β, …, β) · ω ^ n`
(`TauCeti.AlmostComplexStructure.wedge_wedgeProd_wedgePow_ofComplexModule`),

`α ∧ β ^ (k - 1) ∧ ω ^ (n - k) ≥ (k! (n - k)! / n!) · σ_k(λ[α]) ^ (1 / k) ·
  σ_k(λ[β]) ^ ((k - 1) / k) · ω ^ n`

on every tuple on which `ω ^ n` is nonnegative.

The proof is the first-order form of a concavity. The function `F(γ) = σ_k(λ[γ]) ^ (1 / k)` is
concave along segments of forms with eigenvalues in `Γ_k`: `σ_k ^ (1 / k)` is concave on `Γ_k`
(`TauCeti.concaveOn_esymm_rpow`), and a concave symmetric function of the eigenvalues is concave
in the operator (`LinearMap.IsSymmetric.le_apply_eigenvalues_smul_add_smul`). So
`g(t) = F(β + t (α - β))` lies above its chord on `[0, 1]`, and its right derivative at `0` is at
least `F(α) - F(β)`. By `M_k` as a derivative
(`TauCeti.AlmostComplexStructure.hasDerivAt_esymm_relEigenvalues_add_smul_cons`) and
multilinearity, `g'(0) = σ_k(λ[β]) ^ (1 / k - 1) · (M_k(α, β, …, β) - σ_k(λ[β]))`, and the
inequality follows for `λ[α] ∈ Γ_k`. For `λ[α]` in the closure, apply it to `α + ε ω`, whose
eigenvalues `λ[α] + ε` lie in `Γ_k`, and let `ε → 0⁺`.

## Main results

All results are in the namespace `TauCeti.AlmostComplexStructure`.

* `rpow_mul_rpow_le_mixedEsymm_cons`: Gårding's mixed inequality for `M_k`, `λ[α], λ[β] ∈ Γ_k`.
* `rpow_mul_rpow_le_mixedEsymm_cons_of_mem_closure`: the same for `λ[α]` in the closure of
  `Γ_k`.
* `rpow_mul_rpow_mul_wedgePow_le_wedge_wedgeProd_cons`: its form version,
  `α ∧ β ^ (k - 1) ∧ ω ^ (n - k) ≥ (k! (n - k)! / n!) σ_k(λ[α]) ^ (1 / k)
  σ_k(λ[β]) ^ ((k - 1) / k) ω ^ n`.

## References

* S. Dinew and S. Kołodziej, *A priori estimates for complex Hessian equations*, Anal. PDE 7
  (2014), read as arXiv:1112.3063v1 (Gårding's inequality for the mixed forms, lines 165–172,
  and Proposition 1.7, lines 259–263).
-/

public section

noncomputable section

open Module ContinuousAlternatingMap Complex MvPolynomial Filter Topology

namespace TauCeti.AlmostComplexStructure

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The symmetric operator `A_γ` of the Hermitian form of a real (1,1)-form `γ`. -/
private theorem isSymmetric_operator (γ : realOneOneForms E) :
    ((LinearMap.toSesqForm ℂ E E).symm
      ((γ : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianSesqForm (realOneOneForms_apply_I_smul γ))).IsSymmetric :=
  (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul γ)).isSymmetric_toSesqForm_symm

/-- The eigenvalues of `A_{a β + b α}` are those of `a A_β + b A_α`. -/
private theorem relEigenvalues_smul_add_smul {n : ℕ} (hn : finrank ℂ E = n)
    (α β : realOneOneForms E) (a b : ℝ) :
    (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul (a • β + b • α))).relEigenvalues hn =
      (((isSymmetric_operator β).smul (RCLike.conj_ofReal a)).add
        ((isSymmetric_operator α).smul (RCLike.conj_ofReal b))).eigenvalues hn := by
  have key : ∀ (T T' : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (hT' : T'.IsSymmetric), T = T' →
      hT.eigenvalues hn = hT'.eigenvalues hn := by
    rintro _ _ _ _ rfl
    rfl
  rw [LinearMap.IsSymm.relEigenvalues_def]
  refine key _ _ _ _ (LinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_)
  rw [LinearMap.inner_toSesqForm_symm_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right,
    LinearMap.inner_toSesqForm_symm_apply, LinearMap.inner_toSesqForm_symm_apply]
  apply Complex.ext <;> simp [hermitianForm_def]

/-- The symmetric function `σ_k ^ (1 / k)` is invariant under permutations of the coordinates. -/
private theorem eval_comp_perm_esymm {n k : ℕ} (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℝ) :
    eval (μ ∘ σ) (esymm (Fin n) ℝ k) = eval μ (esymm (Fin n) ℝ k) := by
  rw [← eval_rename, esymm_isSymmetric (Fin n) ℝ k σ]

/-- The chord inequality for `γ ↦ σ_{m+1}(λ[γ]) ^ (1 / (m + 1))` on the segment from `β` to `α`,
from its concavity on the forms with eigenvalues in `Γ_{m+1}`. -/
private theorem chord_le_rpow_esymm {n m : ℕ} (hn : finrank ℂ E = n) {α β : realOneOneForms E}
    (hα : (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn ∈
      hessianCone n (m + 1))
    (hβ : (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).relEigenvalues hn ∈
      hessianCone n (m + 1)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).relEigenvalues hn)
          (esymm (Fin n) ℝ (m + 1)) ^ ((m + 1 : ℕ) : ℝ)⁻¹ +
        t * eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn)
          (esymm (Fin n) ℝ (m + 1)) ^ ((m + 1 : ℕ) : ℝ)⁻¹ ≤
      eval ((isSymm_hermitianSesqForm
          (realOneOneForms_apply_I_smul (β + t • (α - β)))).relEigenvalues hn)
          (esymm (Fin n) ℝ (m + 1)) ^ ((m + 1 : ℕ) : ℝ)⁻¹ := by
  rw [LinearMap.IsSymm.relEigenvalues_def] at hα hβ
  have hconc := LinearMap.IsSymmetric.le_apply_eigenvalues_smul_add_smul
    (isSymmetric_operator β) (isSymmetric_operator α) hn
    (fun σ μ hμ ↦ comp_perm_mem_hessianCone σ hμ)
    (fun σ μ _ ↦ by simp only [eval_comp_perm_esymm]) (concaveOn_esymm_rpow n (m + 1)) hβ hα
    (sub_nonneg.2 ht1) ht0 (by ring)
  have hline : β + t • (α - β) = (1 - t) • β + t • α := by module
  rw [hline, relEigenvalues_smul_add_smul hn α β (1 - t) t, LinearMap.IsSymm.relEigenvalues_def,
    LinearMap.IsSymm.relEigenvalues_def]
  exact hconc

/-- A function above its chord on `[0, 1]` has derivative at `0` at least the chord's slope. -/
private theorem sub_le_of_hasDerivAt_of_chord_le {g : ℝ → ℝ} {g' A : ℝ}
    (hd : HasDerivAt g g' 0) (hc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * g 0 + t * A ≤ g t) :
    A - g 0 ≤ g' := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono _ fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
      Set.mem_compl_singleton_iff.2 (ne_of_gt ht))
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
  linarith [hc t ht]

/-- Multilinearity of `M_{m+1}` in its first slot: `M(α - β, β, …, β) = M(α, β, …, β) -
σ_{m+1}(λ[β])`. -/
private theorem mixedEsymm_cons_sub {n m : ℕ} (hn : finrank ℂ E = n) (α β : realOneOneForms E) :
    mixedEsymm hn (Fin.cons (α - β) fun _ : Fin m ↦ β) =
      mixedEsymm hn (Fin.cons α fun _ : Fin m ↦ β) -
        eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).relEigenvalues hn)
          (esymm (Fin n) ℝ (m + 1)) := by
  have h := (mixedEsymmMultilinear hn (m + 1)).map_update_sub
    (Fin.cons α fun _ : Fin m ↦ β : Fin (m + 1) → realOneOneForms E) 0 α β
  simp only [mixedEsymmMultilinear_apply, Fin.update_cons_zero] at h
  rw [h, show (Fin.cons β fun _ : Fin m ↦ β : Fin (m + 1) → realOneOneForms E) = fun _ ↦ β from
    funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i, mixedEsymm_const]

/-- **Gårding's mixed inequality.** On a complex inner product space of dimension `n`, real
(1,1)-forms `α` and `β` with `λ[α], λ[β] ∈ Γ_{m+1}` satisfy
`σ_{m+1}(λ[α]) ^ (1 / (m + 1)) · σ_{m+1}(λ[β]) ^ (m / (m + 1)) ≤ M_{m+1}(α, β, …, β)`. -/
theorem rpow_mul_rpow_le_mixedEsymm_cons {n m : ℕ} (hn : finrank ℂ E = n)
    {α β : realOneOneForms E}
    (hα : (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn ∈
      hessianCone n (m + 1))
    (hβ : (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).relEigenvalues hn ∈
      hessianCone n (m + 1)) :
    eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn)
          (esymm (Fin n) ℝ (m + 1)) ^ ((m + 1 : ℕ) : ℝ)⁻¹ *
        eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).relEigenvalues hn)
          (esymm (Fin n) ℝ (m + 1)) ^ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) ≤
      mixedEsymm hn (Fin.cons α fun _ : Fin m ↦ β) := by
  set c : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹ with hc
  set P : realOneOneForms E → ℝ := fun γ ↦
    eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul γ)).relEigenvalues hn)
      (esymm (Fin n) ℝ (m + 1))
  have hPβ : 0 < P β := mem_hessianCone.1 hβ (m + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  set g : ℝ → ℝ := fun t ↦ P (β + t • (α - β)) ^ c with hg
  -- The derivative of `g` at `0`.
  have hderiv : HasDerivAt g
      ((m + 1) * mixedEsymm hn (Fin.cons (α - β) fun _ : Fin m ↦ β) * c * P β ^ (c - 1)) 0 := by
    have hβ0 : β + (0 : ℝ) • (α - β) = β := by simp
    have h := (hasDerivAt_esymm_relEigenvalues_add_smul_cons (m := m) hn (α - β) β).rpow_const
      (p := c) (Or.inl (by rw [hβ0]; exact hPβ.ne'))
    rw [hβ0] at h
    exact h
  -- The right derivative at `0` is at least the slope of the chord over `[0, 1]`.
  have hg0 : g 0 = P β ^ c := by simp [hg]
  have hslope := sub_le_of_hasDerivAt_of_chord_le (A := P α ^ c) hderiv fun t ht ↦ by
    rw [hg0]
    exact chord_le_rpow_esymm hn hα hβ ht.1.le ht.2.le
  have hsub : mixedEsymm hn (Fin.cons (α - β) fun _ : Fin m ↦ β) =
      mixedEsymm hn (Fin.cons α fun _ : Fin m ↦ β) - P β := mixedEsymm_cons_sub hn α β
  rw [hg0] at hslope
  rw [hsub] at hslope
  -- Clear the factor `P β ^ (c - 1)`.
  have hm : ((m : ℝ) + 1) * c = 1 := by rw [hc]; push_cast; field_simp
  have hpow : P β ^ (c - 1) * P β ^ (1 - c) = 1 := by
    rw [← Real.rpow_add hPβ]; simp
  have hpow' : P β ^ c * P β ^ (1 - c) = P β := by
    rw [← Real.rpow_add hPβ]; simp
  have hpos : 0 < P β ^ (1 - c) := Real.rpow_pos_of_pos hPβ _
  have := mul_le_mul_of_nonneg_right hslope hpos.le
  calc P α ^ c * P β ^ (1 - c)
      = (P α ^ c - P β ^ c) * P β ^ (1 - c) + P β := by rw [sub_mul, hpow']; ring
    _ ≤ (m + 1) * (mixedEsymm hn (Fin.cons α fun _ : Fin m ↦ β) - P β) * c * P β ^ (c - 1) *
          P β ^ (1 - c) + P β := by linarith
    _ = mixedEsymm hn (Fin.cons α fun _ : Fin m ↦ β) := by
      rw [mul_assoc _ (P β ^ (c - 1)), hpow, mul_one, mul_comm _ c, ← mul_assoc, mul_comm c,
        hm, one_mul]
      ring

omit [FiniteDimensional ℂ E] in
/-- The Hermitian form of `α + t γ` is `H_α + t H_γ`. -/
private theorem hermitianSesqForm_add_smul (α γ : realOneOneForms E) (t : ℝ) :
    ((α + t • γ : realOneOneForms E) : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianSesqForm
        (realOneOneForms_apply_I_smul (α + t • γ)) =
      (α : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianSesqForm (realOneOneForms_apply_I_smul α) +
        (t : ℂ) • (γ : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianSesqForm (realOneOneForms_apply_I_smul γ) := by
  ext u v
  apply Complex.ext <;> simp [hermitianForm_def]

/-- Adding `t ω` to a (1,1)-form shifts its eigenvalues by `t`. -/
private theorem relEigenvalues_add_smul_kahlerForm {n : ℕ} (hn : finrank ℂ E = n)
    (α : realOneOneForms E) (t : ℝ) :
    (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul (α + t •
        (⟨alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm,
          mem_realOneOneForms.2 alternatingFormEquiv_kahlerForm_apply_I_smul⟩ :
            realOneOneForms E)))).relEigenvalues hn =
      (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn +
        fun _ ↦ t := by
  have key : ∀ (a b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (ha : a.IsSymm) (hb : b.IsSymm), a = b →
      ha.relEigenvalues hn = hb.relEigenvalues hn := by
    rintro _ _ _ _ rfl
    rfl
  have hform := hermitianSesqForm_add_smul α
    (⟨alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm,
      mem_realOneOneForms.2 alternatingFormEquiv_kahlerForm_apply_I_smul⟩ : realOneOneForms E) t
  rw [show (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).hermitianSesqForm
      (realOneOneForms_apply_I_smul (⟨alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm,
        mem_realOneOneForms.2 alternatingFormEquiv_kahlerForm_apply_I_smul⟩ :
          realOneOneForms E)) = innerₛₗ ℂ from
      hermitianSesqForm_alternatingFormEquiv_kahlerForm] at hform
  have hsymm : ((α : E [⋀^Fin 2]→L[ℝ] ℝ).hermitianSesqForm (realOneOneForms_apply_I_smul α) +
      (t : ℂ) • innerₛₗ ℂ).IsSymm := hform ▸ isSymm_hermitianSesqForm _
  rw [key _ _ _ hsymm hform]
  exact LinearMap.IsSymm.relEigenvalues_add_smul_innerₛₗ _ t hsymm hn

/-- **Gårding's mixed inequality on the closed cone.** On a complex inner product space of
dimension `n`, real (1,1)-forms `α` and `β` with `λ[α]` in the closure of `Γ_{m+1}` and
`λ[β] ∈ Γ_{m+1}` satisfy
`σ_{m+1}(λ[α]) ^ (1 / (m + 1)) · σ_{m+1}(λ[β]) ^ (m / (m + 1)) ≤ M_{m+1}(α, β, …, β)`. -/
theorem rpow_mul_rpow_le_mixedEsymm_cons_of_mem_closure {n m : ℕ} (hn : finrank ℂ E = n)
    {α β : realOneOneForms E}
    (hα : (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn ∈
      closure (hessianCone n (m + 1)))
    (hβ : (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).relEigenvalues hn ∈
      hessianCone n (m + 1)) :
    eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn)
          (esymm (Fin n) ℝ (m + 1)) ^ ((m + 1 : ℕ) : ℝ)⁻¹ *
        eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).relEigenvalues hn)
          (esymm (Fin n) ℝ (m + 1)) ^ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) ≤
      mixedEsymm hn (Fin.cons α fun _ : Fin m ↦ β) := by
  set ω₀ : realOneOneForms E := ⟨alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm,
    mem_realOneOneForms.2 alternatingFormEquiv_kahlerForm_apply_I_smul⟩ with hω₀
  set μ := (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn
  set B := eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).relEigenvalues hn)
    (esymm (Fin n) ℝ (m + 1)) ^ (1 - ((m + 1 : ℕ) : ℝ)⁻¹)
  have hkn : m + 1 ≤ n := by
    by_contra h
    rw [hessianCone_eq_empty (by omega)] at hβ
    exact hβ
  -- For `ε > 0`, `α + ε ω` has eigenvalues `λ[α] + ε ∈ Γ_{m+1}`.
  have hε (ε : ℝ) (hε : 0 < ε) :
      eval (μ + fun _ ↦ ε) (esymm (Fin n) ℝ (m + 1)) ^ ((m + 1 : ℕ) : ℝ)⁻¹ * B ≤
        mixedEsymm hn (Fin.cons α fun _ : Fin m ↦ β) +
          ε * mixedEsymm hn (Fin.cons ω₀ fun _ : Fin m ↦ β) := by
    have hmem : μ + (fun _ ↦ ε) ∈ hessianCone n (m + 1) := by
      have hx : (fun _ ↦ ε : Fin n → ℝ) ∈ hessianCone n (m + 1) :=
        mem_hessianCone_of_pos (fun _ ↦ hε) hkn
      rw [← gardingCone_esymm_eq_hessianCone] at hx ⊢
      rw [← gardingCone_esymm_eq_hessianCone] at hα
      rw [add_comm μ]
      have hhyp : IsHyperbolic (esymm (Fin n) ℝ (m + 1)) (m + 1) 1 :=
        isHyperbolic_esymm (by simpa using hkn)
      exact hhyp.add_mem_gardingCone_of_mem_closure hx hα
    have h := rpow_mul_rpow_le_mixedEsymm_cons hn (α := α + ε • ω₀) (β := β)
      (by rw [relEigenvalues_add_smul_kahlerForm]; exact hmem) hβ
    rw [relEigenvalues_add_smul_kahlerForm] at h
    have hlin := (mixedEsymmMultilinear hn (m + 1)).map_update_add
      (Fin.cons α fun _ : Fin m ↦ β : Fin (m + 1) → realOneOneForms E) 0 α (ε • ω₀)
    have hsmul := (mixedEsymmMultilinear hn (m + 1)).map_update_smul
      (Fin.cons α fun _ : Fin m ↦ β : Fin (m + 1) → realOneOneForms E) 0 ε ω₀
    simp only [mixedEsymmMultilinear_apply, Fin.update_cons_zero, smul_eq_mul] at hlin hsmul
    rw [hlin, hsmul] at h
    exact h
  -- Let `ε → 0⁺`.
  have hcont : Continuous fun ε : ℝ ↦
      eval (μ + fun _ ↦ ε) (esymm (Fin n) ℝ (m + 1)) ^ ((m + 1 : ℕ) : ℝ)⁻¹ * B :=
    (((continuous_eval _).comp
      (continuous_const.add (continuous_pi fun _ ↦ continuous_id))).rpow_const
        fun _ ↦ Or.inr (by positivity)).mul continuous_const
  have hcont' : Continuous fun ε : ℝ ↦ mixedEsymm hn (Fin.cons α fun _ : Fin m ↦ β) +
      ε * mixedEsymm hn (Fin.cons ω₀ fun _ : Fin m ↦ β) := by fun_prop
  have h := le_of_tendsto_of_tendsto ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s :=
    Set.Ioi 0))) ((hcont'.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun ε (hε' : 0 < ε) ↦ hε ε hε')
  have h0 : (μ + fun _ ↦ (0 : ℝ)) = μ := by ext; simp
  simpa [h0] using h

/-- **Gårding's mixed inequality for forms.** On a complex inner product space of dimension `n`,
with `ω` the Kähler form of multiplication by `i`, real (1,1)-forms `α` and `β` with
`λ[α]` in the closure of `Γ_{m+1}` and `λ[β] ∈ Γ_{m+1}` satisfy, for `(m + 1) + l = n` and on
every tuple `v` of `2 n` vectors with `ω ^ n (v) ≥ 0`,
`((m + 1)! l! / n!) σ_{m+1}(λ[α]) ^ (1 / (m + 1)) σ_{m+1}(λ[β]) ^ (m / (m + 1)) ω ^ n (v) ≤
(α ∧ β ^ m ∧ ω ^ l)(v)`, where `α ∧ β ^ m` is the wedge product of the family `(α, β, …, β)`. -/
theorem rpow_mul_rpow_mul_wedgePow_le_wedge_wedgeProd_cons {n m l : ℕ}
    (hn : finrank ℂ E = n) (hml : m + 1 + l = n) {α β : realOneOneForms E}
    (hα : (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn ∈
      closure (hessianCone n (m + 1)))
    (hβ : (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).relEigenvalues hn ∈
      hessianCone n (m + 1))
    (v : Fin (2 * n) → E)
    (hv : 0 ≤ (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v) :
    ((m + 1).factorial * l.factorial / n.factorial *
        (eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).relEigenvalues hn)
            (esymm (Fin n) ℝ (m + 1)) ^ ((m + 1 : ℕ) : ℝ)⁻¹ *
          eval ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).relEigenvalues hn)
            (esymm (Fin n) ℝ (m + 1)) ^ (1 - ((m + 1 : ℕ) : ℝ)⁻¹))) *
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v ≤
      wedge (wedgeProd fun i ↦ ((Fin.cons α fun _ : Fin m ↦ β : Fin (m + 1) → realOneOneForms E) i :
          E [⋀^Fin 2]→L[ℝ] ℝ))
        ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow l)
        (v ∘ Fin.cast (by omega)) := by
  rw [wedge_wedgeProd_wedgePow_ofComplexModule hn hml]
  gcongr
  exact rpow_mul_rpow_le_mixedEsymm_cons_of_mem_closure hn hα hβ

end TauCeti.AlmostComplexStructure
