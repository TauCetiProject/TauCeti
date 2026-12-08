/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
import TauCeti.NumberTheory.NumberField.Countable

/-!
# The finite vacuum for the normalized product Haar measure

The product of the Haar measures on the finite adeles normalized by the integral adeles gives
the lattice `Ôⁿ` mass one. Thus `TauCeti.WeilData.isVacuum_finiteVacuum` supplies the instance
`TauCeti.WeilData.isVacuum_finiteVectorMeasure`, making the reproducing model of the finite
datum and finite vacuum available for this measure. Since the finite vacuum is real, a map
`B : 𝔸_fⁿ → 𝔸_f^{n₁}` with `B(x)* B(x) = −x* x` carrying exactly `Ôⁿ` into `Ô^{n₁}` keeps it
(`TauCeti.WeilData.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg`).

## Attribution

`TauCeti.WeilData.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg` is ported from the finite
part of the proof of `New.CoordChange.vacuumFn_apply` in leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, revision bc0e48a9c6, Apache 2.0),
file `src/Lib/Weil/Construction/ProductsAndTransport.lean`, where the conditions
`B(Ôⁿ) = Ô^{n₁}` and `B(x)* B(x) = −x* x` are fields of `New.CoordChange`. That repository
descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The finite vacuum is a vacuum for the finite datum and the finite vector measure
`finiteVectorMeasure (𝓞 E) E n`, the product of the Haar measures of the finite adeles
normalized by `Ô`, which gives `Ôⁿ` mass one. -/
instance isVacuum_finiteVectorMeasure :
    (W.finiteDatum n).IsVacuum (finiteVectorMeasure (𝓞 E) E n) (W.finiteVacuum n) :=
  W.isVacuum_finiteVacuum (by
    rw [coe_piIntegralAdeles]
    exact finiteVectorMeasure_integral (𝓞 E) E n)

omit [DecidableEq n] in
/-- An additive map `B : 𝔸_f^n → 𝔸_f^{n₁}` with `B(x)* B(x) = −x* x` that carries exactly the
vectors of `Ô^n` into `Ô^{n₁}` keeps the finite vacuum: on `Ô^n` the semicharacter of `B(z)` is
the conjugate of that of `z`, and the finite vacuum is real. -/
theorem finiteVacuum_apply_eq_of_star_dotProduct_eq_neg {n₁ : Type*} [Fintype n₁]
    (B : (n → 𝔸ᶠ[E]) → n₁ → 𝔸ᶠ[E])
    (hB : ∀ x, star (B x) ⬝ᵥ B x = -(star x ⬝ᵥ x))
    (hmem : ∀ x, B x ∈ piIntegralAdeles (𝓞 E) E n₁ ↔ x ∈ piIntegralAdeles (𝓞 E) E n)
    (z : n → 𝔸ᶠ[E]) : W.finiteVacuum n₁ (B z) = W.finiteVacuum n z := by
  classical
  by_cases hz : z ∈ piIntegralAdeles (𝓞 E) E n
  · rw [W.finiteVacuum_of_mem ((hmem z).2 hz),
      ← (W.isVacuum_finiteVectorMeasure (n := n)).conj_apply z, W.finiteVacuum_of_mem hz]
    have h := hB z
    simp only [dotProduct, Pi.star_apply] at h
    rw [semichar_apply, semichar_apply, h, mul_neg, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
  · rw [W.finiteVacuum_of_notMem (fun h ↦ hz ((hmem z).1 h)), W.finiteVacuum_of_notMem hz]

end TauCeti.WeilData
