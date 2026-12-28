/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.PosDef

/-!
# Frame matrices under isomorphisms of moduli points

For moduli points `a = (x, J, P)` and `b = (x', J', P')` (`TauCeti.ModuliPoint`) and an
isomorphism `z : a ≅_K b` at a level `K` (`TauCeti.ModuliPoint.IsLevelIso`), `φ₀(z)` carries the
reflection `J` of `a` to the reflection `J'` of `b`, and `k = x'⁻¹ z x` lies in `K`. Let `x` and
`x'` be frames for `β` and `β'` (`TauCeti.IsFrameFor`) with `φ₀(β) J` and `φ₀(β') J'` positive
definite. If `K` lies in the unitary similitudes with rational multipliers `GU`, then
`c·k*k = ε·1` with `c > 0` rational and `ε ∈ Ô_ℚ^×`, so `c zᴴ β' z = β`
(`TauCeti.IsFrameFor.smul_conjTranspose_mul_mul_eq`). If every element of `K` has
`k*k ∈ Ô_ℚ^×·1`, one can take `c = 1`, so `zᴴ β' z = β`.

## Main results

* `TauCeti.ModuliPoint.IsLevelIso.exists_smul_conjTranspose_mul_mul_eq`: for a level inside `GU`,
  `c zᴴ β' z = β` for some rational `c > 0`.
* `TauCeti.ModuliPoint.IsLevelIso.conjTranspose_mul_mul_eq`: for a level whose elements have
  `k*k ∈ Ô_ℚ^×·1`, `zᴴ β' z = β`.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (`New.Variety.IsFrameFor.unique`,
  `New.Variety.IsSignedFrameFor.conjTranspose_mul_mul_eq_smul`); Apache 2.0, descended from
  https://github.com/lsernau/grh-lean. The argument is that of
  `TauCeti.IsFrameFor.conjTranspose_mul_mul_eq_smul`, for two frames.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {z : GL n E} {β β' : Matrix n n E}

namespace ModuliPoint

variable {Φ : CMType E} {φ₀ : Φ} {ι : Type*} {K : Subgroup (GL n 𝔸ᶠ[E])}
  {a b : ModuliPoint Φ φ₀ n ι}

/-- **At a level inside `GU`, an isomorphism carries the matrix of a frame to a positive rational
multiple of the matrix of a frame.** Let `K` be contained in the unitary similitudes with rational
multipliers, `z : a ≅_K b`, and let the frames of `a` and `b` be frames for `β` and `β'`, with
`φ₀(β) J` and `φ₀(β') J'` positive definite. Then `c zᴴ β' z = β` for some rational `c > 0`. -/
theorem IsLevelIso.exists_smul_conjTranspose_mul_mul_eq (hK : K ≤ unitarySimilitudes E n)
    (h : IsLevelIso K z a b) (hβ : IsFrameFor E β a.frame)
    (hβJ : (β.map (φ₀ : E →+* ℂ) * a.reflection).PosDef) (hβ' : IsFrameFor E β' b.frame)
    (hβJ' : (β'.map (φ₀ : E →+* ℂ) * b.reflection).PosDef) :
    ∃ c : ℚ, 0 < c ∧ (c : E) • ((z : Matrix n n E)ᴴ * β' * z) = β :=
  let ⟨c, hc, _, hk⟩ := mem_unitarySimilitudes_iff.1 (hK h.mem_level)
  ⟨c, hc, hβ.smul_conjTranspose_mul_mul_eq hβJ hβ' hβJ' h.reflection_eq hc hk⟩

/-- **An isomorphism at a level of unit multiplier carries the matrix of a frame to the matrix of a
frame.** Let every `k ∈ K` have `k*k = ε·1` for some `ε ∈ Ô_ℚ^×`, let `z : a ≅_K b`, and let the
frames of `a` and `b` be frames for `β` and `β'`, with `φ₀(β) J` and `φ₀(β') J'` positive
definite. Then `zᴴ β' z = β`. -/
theorem IsLevelIso.conjTranspose_mul_mul_eq
    (hK : ∀ k ∈ K, ∃ ε : (integralAdeles ℤ ℚ)ˣ,
      star (k : Matrix n n 𝔸ᶠ[E]) * k = (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1)
    (h : IsLevelIso K z a b) (hβ : IsFrameFor E β a.frame)
    (hβJ : (β.map (φ₀ : E →+* ℂ) * a.reflection).PosDef) (hβ' : IsFrameFor E β' b.frame)
    (hβJ' : (β'.map (φ₀ : E →+* ℂ) * b.reflection).PosDef) :
    (z : Matrix n n E)ᴴ * β' * z = β := by
  obtain ⟨ε, hk⟩ := hK _ h.mem_level
  simpa using hβ.smul_conjTranspose_mul_mul_eq hβJ hβ' hβJ' h.reflection_eq one_pos (ε := ε)
    (by simpa using hk)

end ModuliPoint

end TauCeti
