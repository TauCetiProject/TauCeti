/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses
import TauCeti.Algebra.Squarefree
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.FundamentalDiscriminant
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic
import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis

/-!
# The extended Riemann hypothesis for quadratic fields

For a quadratic number field of discriminant D, the zeta function has two
factors. Its nontrivial zeros, with multiplicity, come from the Riemann zeta
function and the primitive quadratic character of conductor |D|. Conversely, every
nonprincipal primitive quadratic character occurs this way. Thus testing all
quadratic fields is equivalent to testing all quadratic Dirichlet characters,
including the principal ones.
-/

public section

open Module NumberField Complex Set
open NumberField.QuadraticField (isFundamentalDiscr_discr)

namespace TauCeti

open LFunctions Multiquadratic

variable {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)

/-- The orders of the Riemann zeta function and of the quadratic factor add
at every point, including the pole and any shared zero. -/
theorem LFunctions.meromorphicOrderAt_dedekindZetaC_of_finrank_eq_two (s : ℂ) :
    meromorphicOrderAt (dedekindZetaC K) s = meromorphicOrderAt riemannZeta s +
      meromorphicOrderAt (DirichletCharacter.LFunction
        (fundamentalDiscriminantCharCast ℂ (discr K)
          (@isFundamentalDiscr_discr K _ _ ⟨hK⟩))) s := by
  rw [meromorphicOrderAt_congr (dedekindZetaC_eventuallyEq_riemannZeta_mul_LFunction hK s),
    ← fundamentalDiscriminantCharCast_int, fundamentalDiscriminantCharCast_ringHomComp]
  exact meromorphicOrderAt_mul (meromorphic_riemannZeta s)
    ((DirichletCharacter.differentiable_LFunction (by
      rw [Ne, fundamentalDiscriminantCharCast_eq_one_iff]
      exact discr_ne_one (by omega))).analyticAt s).meromorphicAt

/-- ERH for a quadratic field is exactly RH together with GRH for its
quadratic discriminant character. The two factors may have common zeros. -/
theorem dedekindERH_iff_of_finrank_eq_two :
    DedekindERH K ↔ RiemannHypothesis ∧ DirichletGRH
      (fundamentalDiscriminantCharCast ℂ (discr K) (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)) := by
  rw [dedekindERH_def, riemannHypothesis_iff_mem_Ioo, DirichletCharacter.dirichletGRH_iff_mem_Ioo]
  simp only [mem_reProdIm, mem_univ, and_true]
  have hz (s : ℂ) (hs : s.re ∈ Ioo 0 1) :
      0 < MeromorphicOn.divisor (dedekindZetaC K) univ s ↔
        riemannZeta s = 0 ∨ DirichletCharacter.LFunction
          (fundamentalDiscriminantCharCast ℂ (discr K)
            (@isFundamentalDiscr_discr K _ _ ⟨hK⟩)) s = 0 := by
    have h1 : s ≠ 1 := fun e ↦ hs.2.ne (e ▸ one_re)
    rw [(meromorphic_dedekindZetaC K).meromorphicOn.zero_lt_divisor_iff_of_analyticAt
      (analyticAt_dedekindZetaC K h1) (mem_univ s) (meromorphicOrderAt_dedekindZetaC_ne_top K s),
      dedekindZetaC_eq_riemannZeta_mul_LFunction hK h1, mul_eq_zero,
      ← fundamentalDiscriminantCharCast_int, fundamentalDiscriminantCharCast_ringHomComp]
  constructor
  · exact fun h ↦ ⟨fun s hζ hs ↦ h s hs ((hz s hs).mpr (.inl hζ)),
      fun s hχ hs ↦ h s hs ((hz s hs).mpr (.inr hχ))⟩
  · rintro ⟨hζ, hχ⟩ s hs h
    exact ((hz s hs).mp h).elim (fun h0 ↦ hζ s h0 hs) fun h0 ↦ hχ s h0 hs

/-- Realize the character using the squarefree radicand of its discriminant. -/
private theorem dirichletGRH_of_forall_quadratic_of_isPrimitive
    (h : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → DedekindERH F)
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) : DirichletGRH χ := by
  obtain ⟨D, hD, rfl, he⟩ := hp.exists_isFundamentalDiscr_apply_eq hq
  -- Discriminant one represents the principal character. Any quadratic field supplies RH.
  by_cases h1 : D = 1
  · have hχ := hp.eq_one_iff.mpr (by simp [h1])
    rw [hχ, dirichletGRH_one_iff]
    have : Fact (¬ IsSquare (-1 : ℤ)) := ⟨fun ⟨x, hx⟩ ↦ by nlinarith [sq_nonneg x]⟩
    let F := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0
    have hF : finrank ℚ F = 2 := QuadraticAlgebra.finrank_eq_two _ _
    exact ((dedekindERH_iff_of_finrank_eq_two hF).mp (h F hF)).1
  -- Otherwise realize the discriminant by adjoining the square root of its radicand.
  obtain ⟨d, hd, heq⟩ := hD.existsUnique_squarefree_fundamentalDiscriminant_eq.exists
  have : Fact (¬ IsSquare d) := ⟨fun hsq ↦ h1 (by
    rw [← heq, hd.isSquare_int_iff_eq_one.mp hsq]
    exact fundamentalDiscriminant_of_mod_four_eq_one (by decide))⟩
  let F := QuadraticAlgebra ℚ (d : ℚ) 0
  have hF : finrank ℚ F = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : discr F = D := by
    rw [← heq]
    by_cases hd4 : d % 4 = 1
    · rw [fundamentalDiscriminant_of_mod_four_eq_one hd4]
      exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one hd hd4
    · rw [fundamentalDiscriminant_of_mod_four_ne_one hd4]
      exact QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hd hd4
  clear heq
  subst D
  have heqχ : χ = fundamentalDiscriminantCharCast ℂ (discr F) hD := by
    apply MulChar.ext'
    intro z
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact he n
  rw [heqχ]
  exact ((dedekindERH_iff_of_finrank_eq_two hF).mp (h F hF)).2

/-- ERH for all quadratic fields tests precisely the quadratic Dirichlet characters.
The principal ones account for the common Riemann zeta factor. -/
theorem forall_quadratic_dedekindERH_iff :
    (∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → DedekindERH F) ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsQuadratic → DirichletGRH χ := by
  constructor
  · intro h N _ χ hq
    rw [← χ.dirichletGRH_primitiveCharacter_iff]
    exact dirichletGRH_of_forall_quadratic_of_isPrimitive h
      χ.primitiveCharacter_isPrimitive hq.primitiveCharacter
  · intro h F _ _ hF
    rw [dedekindERH_iff_of_finrank_eq_two hF]
    refine ⟨dirichletGRH_one_iff.mp (h 1 1 MulChar.isQuadratic_one), h _ _ ?_⟩
    exact fundamentalDiscriminantCharCast_isQuadratic _

end TauCeti
