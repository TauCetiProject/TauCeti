/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Purity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Norms of products of rank-one Frobenius values

For a pure rank-one character, the absolute value of a product of integer powers of Frobenius
values at good places is the corresponding product of residue sizes to half the weight.
Negative exponents cover the inverse products that arise when applying reciprocity to
principal ideles.

## Main results

* `Representation.IsIotaPureOutside.norm_prod_zpow_ofLinearCharacter` computes this norm
  for purity relative to a fixed complex embedding.
* `Representation.IsPureOutside.norm_prod_zpow_ofLinearCharacter` gives the formula at any
  complex embedding for a character pure of an integer weight.
-/

public section

namespace Representation

variable {E G κ : Type*} [Field E] [Group G] {ι : E →+* ℂ}
  {I : κ → Subgroup G} {F : κ → G} {q : κ → ℕ} {T : Set κ} {χ : G →* Eˣ}

/-- For a rank-one character pure relative to a complex embedding, signed powers of its good
Frobenius values have norm given by the corresponding product of residue sizes. -/
theorem IsIotaPureOutside.norm_prod_zpow_ofLinearCharacter {r : ℝ}
    (h : (ofLinearCharacter χ).IsIotaPureOutside ι I F q T r)
    (s : Finset κ) (hs : ∀ v ∈ s, v ∉ T) (e : κ → ℤ) :
    ‖ι (∏ v ∈ s, (χ (F v) : E) ^ e v)‖ =
      (∏ v ∈ s, (q v : ℝ) ^ e v) ^ (r / 2) := by
  rw [map_prod, Complex.norm_prod, ← Real.finsetProd_rpow s
    (fun v ↦ (q v : ℝ) ^ e v) (fun v _ ↦ zpow_nonneg (Nat.cast_nonneg _) _) (r / 2)]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [map_zpow₀, norm_zpow, ((isIotaPureOutside_ofLinearCharacter_iff χ).mp h).right v (hs v hv),
    Real.rpow_zpow_comm (Nat.cast_nonneg _)]

/-- For a rank-one character pure of an integer weight, the same signed-product norm formula holds
under every complex embedding of its coefficient field. -/
theorem IsPureOutside.norm_prod_zpow_ofLinearCharacter [Algebra ℚ E] {w : ℤ}
    (h : (ofLinearCharacter χ).IsPureOutside I F q T w) (ι : E →+* ℂ)
    (s : Finset κ) (hs : ∀ v ∈ s, v ∉ T) (e : κ → ℤ) :
    ‖ι (∏ v ∈ s, (χ (F v) : E) ^ e v)‖ =
      (∏ v ∈ s, (q v : ℝ) ^ e v) ^ ((w : ℝ) / 2) :=
  (h.isIotaPureOutside ι).norm_prod_zpow_ofLinearCharacter s hs e

end Representation
