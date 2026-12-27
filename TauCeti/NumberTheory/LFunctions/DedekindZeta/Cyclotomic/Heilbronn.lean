/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.ZeroFree
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Principal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic.Realization
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Heilbronn's theorem on simple real zeros in cyclotomic fields

In a cyclotomic field a simple zero of Dedekind zeta comes from exactly one primitive
Dirichlet factor. At a positive real zero the character indexing that factor is fixed by
inversion. Negativity of the Riemann zeta function on the open unit interval rules out
the principal character. The resulting quadratic character cuts out a quadratic subfield
whose Dedekind zeta function has a simple zero at the same point.

## References

* H. Heilbronn, *On real zeros of Dedekind ζ-functions*, Canad. J. Math. 25 (1973),
  870–873, Theorem 1, for the general descent to the compositum of quadratic subfields.
-/

public section

open DirichletCharacter NumberField
open scoped ComplexOrder

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

variable (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]

/-- At a positive real simple zero the unique vanishing factor is quadratic and
nonprincipal. The Euler factors lost when changing level have no zeros here. -/
theorem exists_isQuadratic_of_meromorphicOrderAt_dedekindZetaC_eq_one {β : ℝ} (hβ : 0 < β)
    (hs : meromorphicOrderAt (dedekindZetaC K) β = 1) :
    ∃ χ : DirichletCharacter ℂ n, χ ≠ 1 ∧ χ.IsQuadratic ∧
      meromorphicOrderAt χ.primitiveCharacter.LFunction β = 1 := by
  obtain ⟨χ, hχ, hu⟩ :=
    exists_primitiveCharacter_of_meromorphicOrderAt_dedekindZetaC_eq_one n hs
  have hne := χ.primitiveCharacter.ne_one_of_meromorphicOrderAt_LFunction_pos_ofReal hβ
    (by rw [hχ]; exact zero_lt_one)
  refine ⟨χ, χ.primitiveCharacter_eq_one_iff.not.mp hne, ?_, hχ⟩
  rw [MulChar.isQuadratic_iff_sq_eq_one, sq, ← inv_eq_iff_mul_eq_one]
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
  obtain ⟨E, _, hE, hd, heq⟩ :=
    χ.primitiveCharacter_isPrimitive.exists_quadratic_subfield_dedekindZetaC
      hq.primitiveCharacter (mt χ.primitiveCharacter_eq_one_iff.mp hχ)
      (hζ.pow (NeZero.pos n) (Nat.div_mul_cancel χ.conductor_dvd_level).symm)
  refine ⟨E, hE, hd.dvd.trans χ.conductor_dvd_level, ?_⟩
  obtain ⟨hz, hreg⟩ := χ.primitiveCharacter.meromorphicOrderAt_LFunction_pos_iff.mp
    (by rw [hm]; exact zero_lt_one)
  have hlt : β < 1 := χ.primitiveCharacter.re_lt_one_of_LFunction_eq_zero hreg hz
  have hne : (β : ℂ) ≠ 1 := by exact_mod_cast hlt.ne
  rw [meromorphicOrderAt_congr (heq β), meromorphicOrderAt_mul_of_ne_zero
    (analyticOn_riemannZeta _ hne) (riemannZeta_lt_zero hβ hlt).ne, hm]

end TauCeti.LFunctions
