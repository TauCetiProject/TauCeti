/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Char
public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ExceptionalCharacter
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.ClassOfOne

/-!
# The exceptional modulus in Jacobi-weighted prime sums

A real character modulo `m * s` can contribute an exceptional term to the Jacobi-weighted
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

private theorem eq_jacobiChar_of_factorsThrough {m s : ℕ} [NeZero m] [NeZero s]
    (χ : DirichletCharacter ℝ (m * s))
    (hχ : ((jacobiChar ℝ s).changeLevel (dvd_mul_left s m) * χ).FactorsThrough m)
    {u : (ZMod (m * s))ˣ} (hu : u ∈ (ZMod.unitsMap (dvd_mul_right m s)).ker) :
    χ u = (jacobiChar ℝ s).changeLevel (dvd_mul_left s m) u := by
  let J := (jacobiChar ℝ s).changeLevel (dvd_mul_left s m)
  have hval := congrArg Units.val <| MonoidHom.mem_ker.mp <|
    (factorsThrough_iff_ker_unitsMap (dvd_mul_right m s)).mp hχ hu
  have hmul : J u * χ u = 1 := by
    simpa only [MulChar.coe_toUnitHom, MulChar.mul_apply, Units.val_one, J] using hval
  have hJ : J.IsQuadratic := jacobiChar_isQuadratic.changeLevel _
  have hsq : J u * J u = 1 := by
    rw [← pow_two, ← MulChar.pow_apply' _ (by decide : 2 ≠ 0), hJ.sq_eq_one, MulChar.one_apply_coe]
  calc
    χ u = (J u * J u) * χ u := by rw [hsq, one_mul]
    _ = J u := by rw [mul_assoc, hmul, mul_one]

/-- At most one odd squarefree `s` coprime to `m` admits a real character `χ` at level `m * s`
whose conductor is at most `Q`, whose product with the lifted Jacobi character factors through
`m`, and whose L-function has a real zero at or above `1 - c / log Q`. The constant `c > 0` is
absolute. The conclusion includes the empty case; it does not assert existence of a zero. -/
theorem exists_exceptional_jacobi_modulus_of_real_zeros :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m] (Q : ℝ),
      let S : Set ℕ := {s | ∃ hs : Odd s,
        let _ : NeZero s := ⟨hs.pos.ne'⟩
        Squarefree s ∧ s.Coprime m ∧ ∃ (χ : DirichletCharacter ℝ (m * s)) (β : ℝ),
          (χ.conductor : ℝ) ≤ Q ∧
          ((jacobiChar ℝ s).changeLevel (dvd_mul_left s m) * χ).FactorsThrough m ∧
          1 - c / Real.log Q ≤ β ∧
          0 < meromorphicOrderAt (LFunction (χ.ringHomComp Complex.ofRealHom)) (β : ℂ)}
      ∃ s₀, S ⊆ {s₀} := by
  obtain ⟨c, hc, hpage⟩ := LFunctions.exists_primitive_eq_of_near_one_real_zeros
  refine ⟨c, hc, fun m _ Q ↦ ?_⟩
  intro S
  have hS : S.Subsingleton := by
    intro s hs t ht
    obtain ⟨hs₀, hsq, hsm, χ, β, hsQ, hχ, hβ, hzχ⟩ := hs
    obtain ⟨ht₀, htq, htm, ψ, γ, htQ, hψ, hγ, hzψ⟩ := ht
    let _ : NeZero s := ⟨hs₀.pos.ne'⟩
    let _ : NeZero t := ⟨ht₀.pos.ne'⟩
    let χC : DirichletCharacter ℂ (m * s) := χ.ringHomComp Complex.ofRealHom
    let ψC : DirichletCharacter ℂ (m * t) := ψ.ringHomComp Complex.ofRealHom
    have hQχ : (χC.conductor : ℝ) ≤ Q := by
      simpa only [χC, conductor_ringHomComp χ Complex.ofRealHom Complex.ofReal_injective] using hsQ
    have hQψ : (ψC.conductor : ℝ) ≤ Q := by
      simpa only [ψC, conductor_ringHomComp ψ Complex.ofRealHom Complex.ofReal_injective] using htQ
    have hquad : ψC.IsQuadratic := ψC.isQuadratic_of_forall_im_eq_zero (by simp [ψC])
    have hprim := hpage hQχ hQψ hquad hβ hγ hzχ hzψ
    by_contra hne
    obtain ⟨u, hu, huc, hj⟩ :=
      exists_modEq_one_jacobiSym_ne_of_squarefree hs₀ ht₀ hsq htq hsm htm hne
    have hus : u.Coprime (m * s) := huc.coprime_dvd_right (dvd_mul_right _ _)
    have hut : u.Coprime (m * t) := huc.coprime_dvd_right <| by
      rw [mul_right_comm m s t]
      exact dvd_mul_right _ _
    have eval {n : ℕ} [NeZero n] (ξ : DirichletCharacter ℂ n) (hu : u.Coprime n) :
        (PrimitiveDirichletCharacter.of ξ).character u = ξ u := by
      rw [← changeLevel_natCast_of_coprime (PrimitiveDirichletCharacter.level_of_dvd ξ) _ hu,
        PrimitiveDirichletCharacter.changeLevel_character_of]
    have heq : χC u = ψC u := calc
      _ = (PrimitiveDirichletCharacter.of χC).character u := (eval χC hus).symm
      _ = (PrimitiveDirichletCharacter.of ψC).character u := by rw [hprim]
      _ = _ := eval ψC hut
    apply hj
    have agree {r : ℕ} [NeZero r] (ξ : DirichletCharacter ℝ (m * r))
        (hξ : ((jacobiChar ℝ r).changeLevel (dvd_mul_left r m) * ξ).FactorsThrough m)
        (hur : u.Coprime (m * r)) : ξ u = (jacobiSym u r : ℝ) := by
      simpa only [ZMod.coe_unitOfCoprime, changeLevel_natCast_of_coprime _ _ hur,
        jacobiChar_natCast] using eq_jacobiChar_of_factorsThrough ξ hξ
          ((ZMod.unitOfCoprime_mem_ker_unitsMap_iff _ hur).mpr hu)
    have hreal : χ u = ψ u := Complex.ofReal_injective heq
    rw [agree χ hχ hus, agree ψ hψ hut] at hreal
    exact_mod_cast hreal
  rcases hS.eq_empty_or_singleton with h | ⟨s₀, h⟩
  · exact ⟨1, by simp [h]⟩
  · exact ⟨s₀, h.le⟩

end TauCeti
