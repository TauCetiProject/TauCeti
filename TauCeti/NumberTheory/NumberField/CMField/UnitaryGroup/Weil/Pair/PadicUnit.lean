/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.PadicUnit
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic

/-!
# Characters of a pair at finite points integral above `p`

Let `E` be a CM field and `a`, `b` automorphic characters of `U(1)` of the forms
`u ↦ ∏_w w.embedding(u_w)^{ea(w)}` and `u ↦ ∏_w w.embedding(u_w)^{eb(w)}` at norm-one ideles with
trivial finite part, the coordinates read through the default embeddings `w.embedding` of the
infinite places (for weights relative to a CM type `Φ` the exponents are given by
`Φ.weightToDefault`). At finite points integral
at the places above `p`, the character of the pair `(g, h) ↦ a(det h) b(det g)⁻¹` is a `p`-adic
unit, because each of its two factors is
(`TauCeti.adelicUnitaryGroup.norm_map_apply_det_ofFinite_eq_one`). This is the integrality of the
scalar by which the Weil representation of the pair at such points differs from the Weil
representation of a single space, which is what keeps standard data at `p` standard.

## Main results

* `TauCeti.WeilData.norm_map_pairCharacter_ofFinite_eq_one`.

## Attribution

Adapted from the character step of `New.Parameters.pairWeil_mem_standardData` in
`src/New/UpperBound/Kernels/ThetaLiftGauge.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open HeckeCharacter adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']

/-- **The character of the pair at finite points integral above `p`.** If `a`, `b` are of the
forms `u ↦ ∏_w w.embedding(u_w)^{ea(w)}` and `u ↦ ∏_w w.embedding(u_w)^{eb(w)}` at norm-one ideles
with trivial finite part, and the finite points
`k`, `k′` are integral at the places above `p`, then the character of the pair at
`((1, k), (1, k′))` has norm `1` under every ring homomorphism `ι : ℂ →+* F` into a normed
`ℚ_[p]`-algebra division ring. -/
theorem norm_map_pairCharacter_ofFinite_eq_one (s : n → ℤˣ) (s' : n' → ℤˣ)
    {a b : normOneAutomorphicCharacters E} {ea eb : InfinitePlace E → ℤ}
    (ha : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (a.val x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ ea w)
    (hb : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
      (b.val x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ eb w)
    {F : Type*} [NormedDivisionRing F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) {k : finiteAdelicUnitaryGroup E n}
    (hk : k ∈ finiteAdelicUnitaryGroup.integralOn E n {w | (p : 𝓞 E) ∈ w.asIdeal})
    {k' : finiteAdelicUnitaryGroup E n'}
    (hk' : k' ∈ finiteAdelicUnitaryGroup.integralOn E n' {w | (p : 𝓞 E) ∈ w.asIdeal}) :
    ‖ι (pairCharacter s s' a b (ofFinite E s k, ofFinite E s' k'))‖ = 1 := by
  have h₁ := norm_map_apply_det_ofFinite_eq_one s' a ha p ι hk'
  have h₂ := norm_map_apply_det_ofFinite_eq_one s b hb p ι hk
  simp only [pairCharacter_apply, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
    norm_mul, norm_inv, h₁, h₂, inv_one, mul_one]

end TauCeti.WeilData
