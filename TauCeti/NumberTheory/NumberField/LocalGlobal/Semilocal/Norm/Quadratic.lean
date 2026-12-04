/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Local quadratic norm equations at unramified places

Let `L = K(θ)` be a quadratic extension of number fields with `θ² = d`. At a finite place `v` of
`K` above which `L / K` is unramified at some place, every unit of `K_v` is a value of
`x² - d y²` over `K_v` (`TauCeti.exists_sq_sub_mul_sq_of_isUnramifiedAt`): the norm maps the units
of an unramified extension of local fields onto the units.

## References

* J.-P. Serre, *Local Fields*, Chapter V, §2 (norms of units in unramified extensions).
-/

public section
noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- **Local norms of units in an unramified quadratic extension.** Let `L = K(θ)` be a quadratic
extension of number fields with `θ² = d`, and `v` a finite place of `K` such that `L / K` is
unramified at some place of `L` above `v`. Then every unit `a` of the completion `K_v` is a value
`x² - d y²` with `x, y ∈ K_v`. -/
theorem exists_sq_sub_mul_sq_of_isUnramifiedAt {L : Type*} [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] {θ : L} {d : K}
    (hθ : θ ∉ Set.range (algebraMap K L)) (hθ2 : θ ^ 2 = algebraMap K L d)
    {v : HeightOneSpectrum (𝓞 K)}
    (hU : ∃ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
      Algebra.IsUnramifiedAt (𝓞 K) w.val.asIdeal)
    {a : v.adicCompletion K} (ha : Valued.v a = 1) :
    ∃ x y : v.adicCompletion K, a = x ^ 2 - algebraMap K (v.adicCompletion K) d * y ^ 2 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  -- `a` is a product of norms from the completions of `L` above `v`, hence a norm from
  -- `K_v ⊗[K] L`, whose norm form is `x² - d y²`
  obtain ⟨u, hu, -⟩ := exists_unit_preimages_of_isUnramifiedAt K L v (Units.mk0 a ha0) ha hU
  have hmem := (mem_range_normUnits_adicCompletion_iff K L v (Units.mk0 a ha0)).2 ⟨u, hu⟩
  exact (Algebra.mem_range_normUnits_baseChange_iff_exists_sq_sub_mul_sq _ hθ hθ2 _).1 hmem

end TauCeti
