/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Galois conjugates of newforms

Let `σ` be an automorphism of `ℂ`, continuous or not. Every cusp form `f` on `Γ₁(N)` has a
conjugate: a cusp form on `Γ₁(N)` whose diamond translates have the `q`-expansions of those of
`f` with `σ` applied to every coefficient (`CuspForm.exists_qExpansion_diamondOpCusp_eq_map`).
This file shows that the conjugate of a newform is again a newform, of the same level and weight,
with nebentypus `σ ∘ χ` (Diamond–Shurman, §6.5).

The conjugate of `f ∈ S_k(N, χ)` lies in `S_k(N, σ ∘ χ)`, since `σ` carries the identity
`⟨d⟩ f = χ(d) f` of `q`-expansions to `⟨d⟩ g = σ(χ(d)) g`. At every prime `p`, the relation
`Tₚ f = c f` is equivalent to a recurrence among the coefficients of `f` whose only constants are
`χ(p)` and `p^{k-1}`, so `Tₚ g = σ(c) g` follows from it by applying `σ`.

For a newform `f` the conjugate `g` is therefore a good Hecke eigenvector of `S_k(N, σ ∘ χ)` with
`a₁(g) = 1` and good eigenvalues `σ(λₚ(f))`. Some newform `h` of a level `M ∣ N`, with nebentypus
inducing `σ ∘ χ`, has these good eigenvalues
(`Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul`).
Conjugating `h` back by `σ⁻¹` and applying the same theorem at level `M` produces a newform of a
level `M' ∣ M` with the good eigenvalues of `f` and a nebentypus inducing `χ`, so `M' = N` by the
divisor-level rigidity `Newform.level_eq_of_dvd_of_forall_prime_eigenvalue_eq`, hence `M = N`.
Finally `g` is a good eigenvector of `S_k(N, χ_h)` with the eigenvalues of `h`, so
`g = a₁(g) • h = h` (`Newform.eq_qExpansion_coeff_one_smul_of_forall_prime_heckeTCuspNat_eq_smul`),
and every coefficient of `h`, at the primes dividing the level included, is the conjugate of that
of `f`.

## Main results

* `TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map`: the conjugate of a form of nebentypus
  `χ` has nebentypus `σ ∘ χ`.
* `HeckeRing.GL2.heckeTCuspNat_eq_smul_iff_of_qExpansion_eq_map`: `Tₚ f = c • f` if and only if
  `Tₚ g = σ(c) • g`, at every prime `p`.
* `HeckeRing.GL2.Newform.exists_χ_eq_and_qExpansion_eq_map`: the conjugate of a newform is a
  newform of the same level with nebentypus `σ ∘ χ`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §6.5.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

variable {N : ℕ} [NeZero N] {k : ℤ}

namespace TauCeti

/-- **The conjugate of a form of nebentypus `χ` has nebentypus `σ ∘ χ`.** For `f ∈ S_k(N, χ)` and
an automorphism `σ` of `ℂ`, some `g ∈ S_k(N, σ ∘ χ)` has the `q`-expansion of `f` with `σ`
applied to every coefficient. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_eq_map {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) (σ : ℂ ≃+* ℂ) :
    ∃ g ∈ cuspFormCharSpace k ((Units.map σ.toMonoidHom).comp χ),
      qExpansion 1 g = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f) := by
  obtain ⟨g, hg⟩ := CuspForm.exists_qExpansion_diamondOpCusp_eq_map f σ
  have hg₁ : qExpansion 1 g = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f) := by
    simpa only [diamondOpCusp_one, LinearMap.id_apply] using hg 1
  refine ⟨g, (mem_cuspFormCharSpace_iff k _ g).mpr fun d ↦ ?_, hg₁⟩
  have h1 := one_mem_strictPeriods_Gamma1_map N
  refine CuspForm.qExpansion_injective one_pos h1 ?_
  simp only [diamondOpCuspHom_apply, hg d, diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ d hf,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1, hg₁]
  ext n
  simp

end TauCeti

namespace HeckeRing.GL2

open TauCeti

/-- **Hecke eigenvectors are carried to Hecke eigenvectors by conjugation.** Let `f ∈ S_k(N, χ)`
and let `g` be a cusp form on `Γ₁(N)` whose `q`-expansion is that of `f` with an automorphism `σ`
of `ℂ` applied to every coefficient. At every prime `p`, dividing the level or not,
`Tₚ g = σ(c) • g` if and only if `Tₚ f = c • f`. -/
theorem heckeTCuspNat_eq_smul_iff_of_qExpansion_eq_map {χ : (ZMod N)ˣ →* ℂˣ}
    {f g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) {σ : ℂ ≃+* ℂ}
    (hfg : qExpansion 1 g = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f)) {p : ℕ}
    (hp : p.Prime) (c : ℂ) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) g = σ c • g ↔
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f = c • f := by
  -- `g` is the conjugate of `f`, so it has nebentypus `σ ∘ χ`
  have hg : g ∈ cuspFormCharSpace k ((Units.map σ.toMonoidHom).comp χ) := by
    obtain ⟨g', hg'χ, hg'⟩ := exists_mem_cuspFormCharSpace_qExpansion_eq_map hf σ
    rwa [CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map N)
      (hfg.trans hg'.symm)]
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp hg,
    heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp hf]
  refine forall_congr' fun m ↦ Iff.trans ?_ σ.injective.eq_iff
  simp only [hfg, PowerSeries.coeff_map, RingHom.coe_coe, map_sub, map_mul, apply_ite σ,
    map_zero, map_zpow₀, map_natCast, MulChar.ofUnitHom_units_map_comp χ σ.toRingHom,
    MulChar.ringHomComp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

namespace Newform

/-- The conjugate `G` of a newform `f` by `σ` lies in `S_k(N, σ ∘ χ)`, has the `q`-expansion of `f`
with `σ` applied to every coefficient, and is a good Hecke eigenvector with the conjugated good
eigenvalues of `f`. These good eigenvalues are those of a newform of a level `M ∣ N` whose
nebentypus induces `σ ∘ χ`. -/
private theorem exists_conj_and_newform_eigenvalue_eq (f : Newform N k) (σ : ℂ ≃+* ℂ) :
    ∃ G ∈ cuspFormCharSpace k ((Units.map σ.toMonoidHom).comp f.χ),
      qExpansion 1 G = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f.toCuspForm) ∧
      (∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
        heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) G = σ (f.eigenvalue ⟨p, hp.pos⟩ hpN) • G) ∧
      ∃ (M : ℕ) (_ : NeZero M) (hM : M ∣ N) (h : Newform M k),
        h.χ.comp (ZMod.unitsMap hM) = (Units.map σ.toMonoidHom).comp f.χ ∧
        ∀ (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N),
          h.eigenvalue ⟨p, hp.pos⟩ (hpN.coprime_dvd_right hM) =
            σ (f.eigenvalue ⟨p, hp.pos⟩ hpN) := by
  obtain ⟨G, hGχ, hG⟩ := exists_mem_cuspFormCharSpace_qExpansion_eq_map f.mem_charSpace σ
  have hG₁ : (qExpansion 1 G).coeff 1 = 1 := by simp [hG]
  have hG0 : G ≠ 0 := fun h ↦ by simp [h, qExpansion_zero] at hG₁
  have hGeig (p : ℕ) (hp : p.Prime) (hpN : Nat.Coprime p N) :
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) G = σ (f.eigenvalue ⟨p, hp.pos⟩ hpN) • G :=
    (heckeTCuspNat_eq_smul_iff_of_qExpansion_eq_map f.mem_charSpace hG hp _).mpr
      (f.heckeTCuspNat_eq_eigenvalue_smul hp hpN)
  exact ⟨G, hGχ, hG, hGeig,
    exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul hGχ hG0
      hGeig⟩

/-- **The Galois conjugate of a newform is a newform** (Diamond–Shurman, §6.5). For a
newform `f` of level `N`, weight `k` and nebentypus `χ`, and an automorphism `σ` of `ℂ`, there is a
newform `g` of the same level and weight with nebentypus `σ ∘ χ` whose `q`-expansion is that of
`f` with `σ` applied to every coefficient. -/
theorem exists_χ_eq_and_qExpansion_eq_map (f : Newform N k) (σ : ℂ ≃+* ℂ) :
    ∃ g : Newform N k, g.χ = (Units.map σ.toMonoidHom).comp f.χ ∧
      qExpansion 1 g.toCuspForm = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f.toCuspForm) := by
  -- the conjugate `G` of `f` shares its good eigensystem with a newform `h` of level `M ∣ N`
  obtain ⟨G, hGχ, hG, hGeig, M, _, hMN, h, hhχ, hh⟩ := exists_conj_and_newform_eigenvalue_eq f σ
  -- conjugating `h` back by `σ⁻¹` gives a newform `h'` of level `M' ∣ M` with the eigenvalues of
  -- `f`
  obtain ⟨-, -, -, -, M', _, hM'M, h', hh'χ, hh'⟩ := exists_conj_and_newform_eigenvalue_eq h σ.symm
  -- the newform `h'` of level `M' ∣ N` shares the nebentypus and good eigensystem of `f`
  have hM'N : M' ∣ N := hM'M.trans hMN
  have hχ' : h'.χ.comp (ZMod.unitsMap hM'N) = f.χ := by
    ext u
    have hu : (h.χ (ZMod.unitsMap hMN u) : ℂ) = σ (f.χ u) := by simpa using congr(($hhχ u : ℂ))
    simpa [← ZMod.unitsMap_comp hM'M hMN, hu] using congr(($hh'χ (ZMod.unitsMap hMN u) : ℂ))
  have hM' : M' = N := f.level_eq_of_dvd_of_forall_prime_eigenvalue_eq h'.toEigenformAwayFromLevel
    (ne_of_eq_of_ne h'.isNorm one_ne_zero) hM'N hχ' fun p hp hpN ↦ by
      rw [hh' p hp (hpN.coprime_dvd_right hMN), hh p hp hpN, RingEquiv.symm_apply_apply]
  obtain rfl : M = N := Nat.dvd_antisymm hMN (hM' ▸ hM'M)
  -- at level `N`, the conjugate `G` is the multiple `a₁(G) • h = h` of `h`
  rw [ZMod.unitsMap_self, MonoidHom.comp_id] at hhχ
  have hGh := h.eq_qExpansion_coeff_one_smul_of_forall_prime_heckeTCuspNat_eq_smul (hhχ ▸ hGχ)
    fun p hp hpN ↦ by rw [hh p hp hpN, hGeig p hp hpN]
  rw [show (qExpansion 1 G).coeff 1 = 1 by simp [hG], one_smul] at hGh
  exact ⟨h, hhχ, by rw [← hGh, hG]⟩

end Newform

end HeckeRing.GL2
