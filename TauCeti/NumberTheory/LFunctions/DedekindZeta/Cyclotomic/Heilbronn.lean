/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.ZeroFree
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.FundamentalDiscriminant
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Quadratic.Discriminant

/-!
# Heilbronn's theorem on simple real zeros in cyclotomic fields

In a cyclotomic field a simple zero of Dedekind zeta comes from exactly one primitive
Dirichlet factor. At a positive real zero the character indexing that factor is fixed by
inversion. Negativity of the Riemann zeta function on the open unit interval rules out
the principal character. The resulting quadratic character cuts out a quadratic subfield
whose Dedekind zeta function has a simple zero at the same point.

This proves the cyclotomic case of the real-zero descent in Analytic Number Theory I, §2.39.
The argument uses the cyclotomic factorization directly.
-/

public section

open DirichletCharacter Finset NumberField
open scoped ComplexOrder Topology

namespace TauCeti.LFunctions

open Multiquadratic

variable {K : Type*} [Field K] [NumberField K]

/-- A nonprincipal primitive quadratic character is realized by a quadratic subfield
of any number field with a primitive root of unity of the character's level. Its
L-function is the additional factor in the subfield's zeta function as a punctured
germ, including at the pole. -/
theorem exists_quadratic_subfield_dedekindZetaC_of_isPrimitive {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) (hne : χ ≠ 1)
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    ∃ E : IntermediateField ℚ K, Module.finrank ℚ E = 2 ∧ (discr E).natAbs = m ∧
      ∀ s : ℂ, dedekindZetaC E =ᶠ[𝓝[≠] s] riemannZeta * χ.LFunction := by
  obtain ⟨D, hD, rfl, hval⟩ := hp.exists_isFundamentalDiscr_apply_eq hq
  have h1 : D ≠ 1 := by
    rintro rfl
    exact hne (level_one' χ rfl)
  obtain ⟨E, hE, hdisc⟩ := exists_quadratic_subfield_of_isPrimitiveRoot hD h1 hζ
  refine ⟨E, hE, congrArg Int.natAbs hdisc, fun s ↦ ?_⟩
  have heq : χ = fundamentalDiscriminantCharCast ℂ D hD := by
    apply MulChar.ext
    intro u
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (u : ZMod D.natAbs)
    rw [← ha]
    exact hval a
  have h := dedekindZetaC_eventuallyEq_riemannZeta_mul_LFunction hE s
  rw [← fundamentalDiscriminantCharCast_int, fundamentalDiscriminantCharCast_ringHomComp] at h
  subst D
  rw [heq]
  exact h

variable (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]

/-- A simple zero of cyclotomic zeta is carried by a unique primitive factor, itself
with order one. The character indexing that factor is at the ambient level. -/
theorem exists_primitiveCharacter_of_meromorphicOrderAt_dedekindZetaC_eq_one {s : ℂ}
    (hs : meromorphicOrderAt (dedekindZetaC K) s = 1) :
    ∃ χ : DirichletCharacter ℂ n, meromorphicOrderAt χ.primitiveCharacter.LFunction s = 1 ∧
      ∀ ψ : DirichletCharacter ℂ n, 0 < meromorphicOrderAt ψ.primitiveCharacter.LFunction s →
        ψ = χ := by
  classical
  obtain ⟨χ, hχ⟩ :=
    (meromorphicOrderAt_dedekindZetaC_pos_iff_exists_primitiveCharacter n s).mp
      (show 0 < meromorphicOrderAt (dedekindZetaC K) s by rw [hs]; exact zero_lt_one)
  obtain ⟨hz, hreg⟩ := χ.primitiveCharacter.meromorphicOrderAt_LFunction_pos_iff.mp hχ
  have hlt := χ.primitiveCharacter.re_lt_one_of_LFunction_eq_zero hreg hz
  have hne : s ≠ 1 := by rintro rfl; simp at hlt
  let f := fun ψ : DirichletCharacter ℂ n ↦ meromorphicOrderAt ψ.primitiveCharacter.LFunction s
  have hnonneg (ψ : DirichletCharacter ℂ n) : 0 ≤ f ψ :=
    (ψ.primitiveCharacter.analyticAt_LFunction (.inl hne)).meromorphicOrderAt_nonneg
  have hsum : ∑ ψ, f ψ = 1 :=
    (meromorphicOrderAt_dedekindZetaC_eq_sum_primitiveCharacter (K := K) n s).symm.trans hs
  have heq : f χ = 1 := by
    refine le_antisymm ((single_le_sum (fun ψ _ ↦ hnonneg ψ) (mem_univ χ)).trans_eq hsum) ?_
    dsimp only [f]
    rw [χ.primitiveCharacter.meromorphicOrderAt_LFunction_eq_analyticOrderNatAt hreg]
    exact_mod_cast χ.primitiveCharacter.one_le_analyticOrderNatAt_LFunction_iff.mpr ⟨hz, hreg⟩
  refine ⟨χ, heq, fun ψ hψ ↦ ?_⟩
  by_contra h
  rw [← sum_erase_add _ _ (mem_univ χ), heq] at hsum
  have hpos : 0 < ∑ τ ∈ univ.erase χ, f τ :=
    hψ.trans_le (single_le_sum (fun τ _ ↦ hnonneg τ) (mem_erase.mpr ⟨h, mem_univ ψ⟩))
  have hlt' := WithTop.add_lt_add_right (z := (1 : WithTop ℤ)) (by simp) hpos
  rw [zero_add, hsum] at hlt'
  exact lt_irrefl _ hlt'

/-- At a positive real simple zero the unique vanishing factor is quadratic and
nonprincipal. The Euler factors lost when changing level have no zeros here. -/
theorem exists_isQuadratic_of_meromorphicOrderAt_dedekindZetaC_eq_one {β : ℝ} (hβ : 0 < β)
    (hs : meromorphicOrderAt (dedekindZetaC K) β = 1) :
    ∃ χ : DirichletCharacter ℂ n, χ ≠ 1 ∧ χ.IsQuadratic ∧
      meromorphicOrderAt χ.primitiveCharacter.LFunction β = 1 := by
  obtain ⟨χ, hχ, hu⟩ :=
    exists_primitiveCharacter_of_meromorphicOrderAt_dedekindZetaC_eq_one n hs
  have hz := χ.primitiveCharacter.meromorphicOrderAt_LFunction_pos_iff.mp
    (by rw [hχ]; exact zero_lt_one)
  have hlt : β < 1 := χ.primitiveCharacter.re_lt_one_of_LFunction_eq_zero hz.2 hz.1
  refine ⟨χ, ?_, ?_, hχ⟩
  · rintro rfl
    rw [LFunction_primitiveCharacter_one] at hz
    exact (riemannZeta_lt_zero hβ hlt).ne hz.1
  · rw [MulChar.isQuadratic_iff_sq_eq_one, sq, ← inv_eq_iff_mul_eq_one]
    apply hu
    have h0 : (β : ℂ).re ≠ 0 := hβ.ne'
    rw [← meromorphicOrderAt_LFunction_changeLevel _ (χ⁻¹).conductor_dvd_level h0,
      changeLevel_primitiveCharacter]
    have h := χ.meromorphicOrderAt_LFunction_inv_conj β
    rw [Complex.conj_ofReal] at h
    rw [h, ← χ.changeLevel_primitiveCharacter, meromorphicOrderAt_LFunction_changeLevel _ _ h0,
      hχ]
    exact zero_lt_one

/-- **Heilbronn's theorem for cyclotomic fields.** A simple zero of the Dedekind
zeta function at a positive real point is a simple zero of the zeta function of
a quadratic subfield. The absolute discriminant of that subfield divides the level. -/
theorem exists_quadratic_subfield_of_meromorphicOrderAt_dedekindZetaC_eq_one {β : ℝ}
    (hβ : 0 < β) (hs : meromorphicOrderAt (dedekindZetaC K) β = 1) :
    ∃ E : IntermediateField ℚ K, Module.finrank ℚ E = 2 ∧ (discr E).natAbs ∣ n ∧
      meromorphicOrderAt (dedekindZetaC E) β = 1 := by
  obtain ⟨χ, hχ, hq, hm⟩ := exists_isQuadratic_of_meromorphicOrderAt_dedekindZetaC_eq_one n hβ hs
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ K
  obtain ⟨E, hE, hd, heq⟩ := exists_quadratic_subfield_dedekindZetaC_of_isPrimitive
    χ.primitiveCharacter_isPrimitive hq.primitiveCharacter
    (mt χ.primitiveCharacter_eq_one_iff.mp hχ)
    (hζ.pow (NeZero.pos n) (Nat.div_mul_cancel χ.conductor_dvd_level).symm)
  refine ⟨E, hE, hd.dvd.trans χ.conductor_dvd_level, ?_⟩
  obtain ⟨hz, hreg⟩ := χ.primitiveCharacter.meromorphicOrderAt_LFunction_pos_iff.mp
    (by rw [hm]; exact zero_lt_one)
  have hlt : β < 1 := χ.primitiveCharacter.re_lt_one_of_LFunction_eq_zero hreg hz
  have hne : (β : ℂ) ≠ 1 := by exact_mod_cast hlt.ne
  rw [meromorphicOrderAt_congr (heq β), meromorphicOrderAt_mul_of_ne_zero
    (analyticOn_riemannZeta _ hne) (riemannZeta_lt_zero hβ hlt).ne, hm]

end TauCeti.LFunctions
