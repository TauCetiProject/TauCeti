/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SerreWeight.BuzzardDiamondJarvis

/-!
# Examples of Buzzard–Diamond–Jarvis weights

Concrete weight sets `TauCeti.reducibleBDJWeights` and `TauCeti.irreducibleBDJWeights` for
`K = ℚ_p` and `K = ℚ_{p^2}`, computed by `decide`. A label `⟨T, ![s]⟩` is the weight
`det ^ T ⊗ Sym ^ s`.

* At `p = 29`, `ρ|I ≅ ω ^ 13 ⊕ 1` has the two weights `Sym ^ 12` and `det ^ 13 ⊗ Sym ^ 14`.
* At `p = 5`, `ρ|I ≅ ω ^ 3 ⊕ 1` is on the boundary `r = p - 3` (`e = r + 1 = 3`) excluded by
  genericity and has three weights `Sym ^ 2`, `det ^ 3` and `det ^ 3 ⊗ Sym ^ 4`: the set `J = ∅`
  contributes two weights, of exponents `s = 0` and `s = p - 1`.
* At `p = 5`, the irreducible `ρ|I ≅ ω₂ ^ 2 ⊕ ω₂ ^ 10` has the weights `Sym ^ 1` and
  `det ⊗ Sym ^ 3`, as `ω₂ ^ (s + 1) ⊕ ω₂ ^ (p (s + 1))` has the weights `Sym ^ s` and
  `det ^ s ⊗ Sym ^ (p - 1 - s)`.
* At `p = 5` and `f = 2`, `ρ|I ≅ ω_2 ^ 7 ⊕ 1`, with `7 = (1 + 1) + (0 + 1) * 5`, is generic and
  has `2 ^ 2 = 4` weights.
-/

public section

namespace TauCeti

local instance : Fact (1 < 5) := ⟨by decide⟩

local instance : Fact (1 < 29) := ⟨by decide⟩

example : reducibleBDJWeights 29 1 13 0 = {⟨0, ![12]⟩, ⟨13, ![14]⟩} := by decide

example : reducibleBDJWeights 5 1 3 0 = {⟨0, ![2]⟩, ⟨3, ![0]⟩, ⟨3, ![4]⟩} := by decide

-- Of these three weights, only `Sym ^ 2` and `det ^ 3` are regular.
example : {σ ∈ reducibleBDJWeights 5 1 3 0 | σ.IsRegular} = {⟨0, ![2]⟩, ⟨3, ![0]⟩} := by decide

example : irreducibleBDJWeights 5 1 2 = {⟨0, ![1]⟩, ⟨1, ![3]⟩} := by
  ext σ
  simp only [mem_irreducibleBDJWeights_iff, ZMod.mulCastHom_apply]
  revert σ
  decide

example : (reducibleBDJWeights 5 2 7 0).card = 4 := by decide

-- The same count from the general theorem.
example : (reducibleBDJWeights 5 2 7 0).card = 4 :=
  card_reducibleBDJWeights_of_egsReducibleBounds (r := ![1, 0])
    (by simp [Nat.egsReducibleBounds_iff, Fin.forall_fin_two, Fin.exists_fin_two])
    (by simp [Nat.inertialExponent_def, Fin.sum_univ_two])

end TauCeti
