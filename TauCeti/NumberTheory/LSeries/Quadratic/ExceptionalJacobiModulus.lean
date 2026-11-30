/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Char
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.ClassOfOne
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.LandauPage

/-!
# The exceptional modulus in Jacobi-weighted prime sums

A Dirichlet character modulo `m * s` can contribute an exceptional term to the Jacobi-weighted
prime count in a reduced class modulo `m` only when its product with the lifted Jacobi
character modulo `s` factors through `m`. If the real zeros lie in a common Landau–Page
window, at most one odd squarefree `s` coprime to `m` can contribute: the primitive inducing
character is the same for all the surviving terms, and Jacobi characters are separated on
the class of `1` modulo `m`.

The use of Landau–Page uniqueness for this Jacobi average follows L. Alpöge's formalization
of Dirichlet GRH, <https://github.com/leanprover-community/riemann-hypothesis>.
-/

public section

open DirichletCharacter

namespace TauCeti

/-- At most one odd squarefree `s` coprime to `m` admits a Dirichlet character `χ` at level
`m * s` whose conductor is at most `Q`, whose product with the lifted Jacobi character factors
through `m`, and whose L-function has a real zero at or above `1 - c / log Q`. The constant
`c > 0` is absolute. The conclusion includes the empty case; it does not assert existence of a
zero. -/
theorem exists_exceptional_jacobi_moduli_subset_singleton :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m] (Q : ℝ),
      let S : Set ℕ := {s | ∃ hs : Odd s,
        let _ : NeZero s := ⟨hs.pos.ne'⟩
        Squarefree s ∧ s.Coprime m ∧ ∃ (χ : DirichletCharacter ℂ (m * s)) (β : ℝ),
          (χ.conductor : ℝ) ≤ Q ∧
          ((jacobiChar ℂ s).changeLevel (dvd_mul_left s m) * χ).FactorsThrough m ∧
          1 - c / Real.log Q ≤ β ∧ 0 < meromorphicOrderAt χ.LFunction (β : ℂ)}
      ∃ s₀, S ⊆ {s₀} := by
  obtain ⟨c, hc, hpage⟩ :=
    LFunctions.exists_primitiveDirichletCharacter_of_eq_of_near_one_real_zeros
  refine ⟨c, hc, fun m _ Q ↦ ?_⟩
  intro S
  have hS : S.Subsingleton := by
    intro s hs t ht
    obtain ⟨hs₀, hsq, hsm, χ, β, hsQ, hχ, hβ, hzχ⟩ := hs
    obtain ⟨ht₀, htq, htm, ψ, γ, htQ, hψ, hγ, hzψ⟩ := ht
    let _ : NeZero s := ⟨hs₀.pos.ne'⟩
    let _ : NeZero t := ⟨ht₀.pos.ne'⟩
    have hprim := hpage hsQ htQ hβ hγ hzχ hzψ
    by_contra hne
    obtain ⟨u, hu, huc, hj⟩ :=
      exists_modEq_one_jacobiSym_ne_of_squarefree hs₀ ht₀ hsq htq hsm htm hne
    have hus : u.Coprime (m * s) := huc.coprime_dvd_right (dvd_mul_right _ _)
    have hut : u.Coprime (m * t) := huc.coprime_dvd_right <| by
      rw [mul_right_comm m s t]
      exact dvd_mul_right _ _
    -- The bundled primitive character takes the value `J(u | r)` at `u ≡ 1 (mod m)`.
    have agree {r : ℕ} [NeZero r] (ξ : DirichletCharacter ℂ (m * r))
        (hξ : ((jacobiChar ℂ r).changeLevel (dvd_mul_left r m) * ξ).FactorsThrough m)
        (hur : u.Coprime (m * r)) :
        (PrimitiveDirichletCharacter.of ξ).character u = (jacobiSym u r : ℂ) := by
      have hval := apply_eq_changeLevel_jacobiChar_apply_of_mem_ker hξ
        ((ZMod.unitOfCoprime_mem_ker_unitsMap_iff _ hur).mpr hu)
      simp only [ZMod.coe_unitOfCoprime, changeLevel_natCast_of_coprime _ _ hur,
        jacobiChar_natCast] at hval
      simpa [hval] using ξ.primitiveCharacter_apply_of_isCoprime (a := u)
        (Nat.isCoprime_iff_coprime.mpr hur)
    apply hj
    have heq := agree χ hχ hus
    rw [hprim, agree ψ hψ hut] at heq
    exact_mod_cast heq.symm
  rcases hS.eq_empty_or_singleton with h | ⟨s₀, h⟩
  · exact ⟨1, by simp [h]⟩
  · exact ⟨s₀, h.le⟩

end TauCeti
