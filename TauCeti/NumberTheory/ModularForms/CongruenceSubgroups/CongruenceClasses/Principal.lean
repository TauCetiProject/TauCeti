/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CongruenceClasses.Basic
import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.Modular.Abelianization
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Principal

/-!
# Congruence classes of `Γ(N)` with coefficients prime to `6 N`

Let `A` be an abelian group on which multiplication by `6 N` is injective, for instance a
finite field `A = 𝔽_q` whose characteristic does not divide `6 N`. Then every congruence class
of `Γ(N)` with values in `A` is zero: `H¹_cong(Γ(N), A) = 0`. So, for instance,
`H¹_cong(Γ(3), 𝔽₅) = 0`, while ordinary `H¹(Γ(3), 𝔽₅)` is not zero; the Ihara-type kernel
bounds at principal level, which say that a kernel consists of congruence classes, then become
injectivity statements.

The congruence quotients `Γ(N) ⧸ Γ(M)` have no characters with such coefficients. Write `M`
as a divisor of `N ^ k c` with `c` prime to `N`. Since `γ ≡ 1 mod a` and `d ∣ a` give
`γ ^ d ≡ 1 mod d a`, the group `Γ(N c) ⧸ Γ(N ^ (k + 1) c)` has exponent dividing `N ^ k`, so a
character with coefficients in `A` vanishes on `Γ(N c)`. By the Chinese remainder theorem
`Γ(N) ⧸ Γ(N c) ≅ SL₂(ℤ / c)`, a quotient of `SL₂(ℤ)`, whose abelianization `ℤ/12` has
exponent dividing `12`; so the character is killed by `12`, hence vanishes.

## Main results

* `CongruenceSubgroup.congruenceClasses_Gamma_eq_bot`: if multiplication by `6 N` is injective
  on `A`, the congruence classes of `Γ(N)` with values in `A` are zero.
* `CongruenceSubgroup.congruenceClassesH1_Gamma_eq_bot`: the same for the congruence classes in
  `H¹(Γ(N), A)` of a trivial representation `A`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, §4.5, where the
  vanishing of `H¹_cong(Γ(N), 𝔽_q)` is read off the abelianizations of the finite congruence
  quotients.
-/

public section

open Matrix

open scoped MatrixGroups

namespace CongruenceSubgroup

variable {A : Type*} [AddCommGroup A]

/-- A character of `Γ(N)` vanishing on `Γ(N) ∩ Γ(M)` vanishes on `Γ(N c)`, when `M ∣ N ^ k c`
and multiplication by `N` is injective on the coefficients: modulo `Γ(N ^ (k + 1) c)`, every
element of `Γ(N c)` has order dividing `N ^ k`. -/
private theorem apply_eq_zero_of_mem_Gamma_mul {N M k c : ℕ} (hN : IsSMulRegular A N)
    (hM : M ∣ N ^ k * c) {ψ : Additive (Gamma N) →+ A}
    (hψ : ∀ g : Gamma N, (g : SL(2, ℤ)) ∈ Gamma M → ψ (Additive.ofMul g) = 0)
    {g : Gamma N} (hg : (g : SL(2, ℤ)) ∈ Gamma (N * c)) : ψ (Additive.ofMul g) = 0 := by
  refine hN.pow k ?_
  dsimp only
  rw [smul_zero, ← map_nsmul, ← ofMul_pow]
  refine hψ _ (Gamma_le_Gamma_of_dvd (hM.trans ?_) (pow_pow_mem_Gamma_pow_mul hg k))
  exact mul_dvd_mul_right (pow_dvd_pow N k.le_succ) c

/-- **Congruence classes of `Γ(N)` vanish with coefficients prime to `6 N`.** If multiplication
by `6 N` is injective on `A`, for instance for a finite field `A = 𝔽_q` whose characteristic does
not divide `6 N`, then every character of `Γ(N)` with values in `A` vanishing on some
`Γ(N) ∩ Γ(m)`, `m > 0`, is zero. -/
theorem congruenceClasses_Gamma_eq_bot {R : Type*} [Semiring R] [Module R A] {N : ℕ}
    (hA : IsSMulRegular A (6 * N)) : congruenceClasses (Gamma N) R A = ⊥ := by
  refine eq_bot_iff.mpr fun ψ hψ ↦ (Submodule.mem_bot R).mpr ?_
  obtain ⟨m, hm, hψ⟩ := mem_congruenceClasses.mp hψ
  obtain ⟨h6, hN⟩ := IsSMulRegular.mul_iff.mp hA
  have h12 : IsSMulRegular A 12 := by
    have h := h6.mul h6
    rw [(by norm_num : (6 : ℕ) * 6 = 12 * 3)] at h
    exact (IsSMulRegular.mul_iff.mp h).1
  obtain ⟨a, c, rfl, ha, hc⟩ := Nat.exists_eq_mul_dvd_pow_coprime hm.ne' N
  -- reduction modulo `c` maps `Γ(N)` onto `SL₂(ℤ / c)`, with kernel `Γ(N c)` inside `ker ψ`
  let red : SL(2, ℤ) →* SL(2, ZMod c) := SpecialLinearGroup.map (Int.castRingHom (ZMod c))
  let f : Gamma N →* SL(2, ZMod c) := red.comp (Gamma N).subtype
  have hf : Function.Surjective f := fun x ↦
    let ⟨γ, hγ, hγx⟩ := exists_mem_Gamma_map_intCast_zmod_eq hc x
    ⟨⟨γ, hγ⟩, hγx⟩
  have hker : f.ker ≤ (AddMonoidHom.toMultiplicativeRight ψ).ker := fun g hg ↦ by
    have hgc : red g = 1 := by simpa [f, MonoidHom.comp_apply] using MonoidHom.mem_ker.mp hg
    simpa [MonoidHom.mem_ker] using
      apply_eq_zero_of_mem_Gamma_mul hN (mul_dvd_mul_right ha c)
        (mem_congruenceClassesOfLevel.mp hψ)
        ((Gamma_mul_eq_inf_of_coprime hc.symm).ge ⟨g.property, Gamma_mem'.mpr hgc⟩)
  -- so `ψ` is the restriction of a character `χ` of `SL₂(ℤ)`, which is killed by `12`
  let χ := (f.liftOfSurjective hf ⟨_, hker⟩).comp red
  have hχ (g : Gamma N) : ψ (Additive.ofMul g) = (χ g).toAdd := by
    -- `χ g` is the lift evaluated at `f g = red g`
    have hlift : χ g = AddMonoidHom.toMultiplicativeRight ψ g :=
      f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf) ⟨_, hker⟩ g
    simp [hlift]
  refine AddMonoidHom.ext fun g ↦ h12 ?_
  dsimp only
  rw [AddMonoidHom.zero_apply, smul_zero, ← ofMul_toMul g, hχ, ← toAdd_pow,
    TauCeti.ModularGroup.apply_pow_twelve_eq_one, toAdd_one]

open groupCohomology in
/-- **`H¹_cong(Γ(N), A) = 0` with coefficients prime to `6 N`.** For a trivial representation
`A` of `Γ(N)` on which multiplication by `6 N` is injective, the congruence classes in
`H¹(Γ(N), A)` are zero. -/
theorem congruenceClassesH1_Gamma_eq_bot {k : Type} [CommRing k] {N : ℕ} (A : Rep k (Gamma N))
    [A.IsTrivial] (hA : IsSMulRegular A (6 * N)) : congruenceClassesH1 (Gamma N) A = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot k).mpr ?_
  rw [mem_congruenceClassesH1, congruenceClasses_Gamma_eq_bot hA, Submodule.mem_bot] at hx
  exact (H1IsoOfIsTrivial A).toLinearEquiv.injective (hx.trans (map_zero _).symm)

end CongruenceSubgroup
