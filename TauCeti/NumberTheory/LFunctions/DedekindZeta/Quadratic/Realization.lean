/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.FundamentalDiscriminant
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.Quadratic.Discriminant

/-!
# Realizing a primitive quadratic character in a field containing roots of unity

A primitive nonprincipal quadratic character of conductor m comes from a fundamental
discriminant of absolute value m. In characteristic zero a primitive m-th root of unity
therefore gives a quadratic subfield whose zeta function has this character's L-function
as the factor accompanying the Riemann zeta function.
-/

public section

open NumberField TauCeti TauCeti.LFunctions TauCeti.Multiquadratic
open scoped Topology

namespace DirichletCharacter.IsPrimitive

variable {K : Type*} [Field K] [CharZero K]

/-- A nonprincipal primitive quadratic character is realized by a quadratic subfield
of any characteristic-zero field with a primitive root of unity of the character's level. Its
L-function is the additional factor in the subfield's zeta function as a punctured
germ, including at the pole. -/
theorem exists_quadratic_subfield_dedekindZetaC {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) (hne : χ ≠ 1)
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E),
      Module.finrank ℚ E = 2 ∧ (discr E).natAbs = m ∧
      ∀ s : ℂ, dedekindZetaC E =ᶠ[𝓝[≠] s] riemannZeta * χ.LFunction := by
  obtain ⟨D, hD, rfl, hval⟩ := hp.exists_isFundamentalDiscr_apply_eq hq
  have h1 : D ≠ 1 := by
    rintro rfl
    exact hne (level_one' χ rfl)
  obtain ⟨E, hK, hE, hdisc⟩ := hD.exists_quadratic_subfield_of_isPrimitiveRoot h1 hζ
  refine ⟨E, hK, hE, congrArg Int.natAbs hdisc, fun s ↦ ?_⟩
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

end DirichletCharacter.IsPrimitive
