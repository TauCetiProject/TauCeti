/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Hecke eigenvectors under Galois conjugation

For a cusp form of nebentypus `χ`, applying an automorphism `σ` of `ℂ` to its
`q`-expansion carries the relation `Tₚ f = c • f` to `Tₚ g = σ(c) • g` at every prime,
including the primes dividing the level
(`HeckeRing.GL2.heckeTCuspNat_eq_smul_iff_of_qExpansion_eq_map`). This supplies the
Hecke compatibility needed to construct Galois conjugates of newforms.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §6.5.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
open scoped MatrixGroups

variable {N : ℕ} [NeZero N] {k : ℤ}

namespace HeckeRing.GL2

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
  have hχσ : MulChar.ofUnitHom ((Units.map σ.toMonoidHom).comp χ) =
      (MulChar.ofUnitHom χ).ringHomComp σ.toRingHom :=
    MulChar.ofUnitHom_comp_unitsMap χ σ.toRingHom
  refine forall_congr' fun m ↦ Iff.trans ?_ σ.injective.eq_iff
  simp only [hfg, PowerSeries.coeff_map, RingHom.coe_coe, map_sub, map_mul, apply_ite σ,
    map_zero, map_zpow₀, map_natCast, hχσ, MulChar.ringHomComp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

end HeckeRing.GL2
