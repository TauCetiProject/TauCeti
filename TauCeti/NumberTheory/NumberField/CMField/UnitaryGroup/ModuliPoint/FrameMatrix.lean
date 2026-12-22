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

Let `x` be a frame for `β` and `x'` a frame for `β'` (`TauCeti.IsFrameFor`), and let `z ∈ GL_n(E)`
carry `J` to `J'` at an embedding `φ`, `φ(z) J φ(z)⁻¹ = J'`, with `φ(β) J` and `φ(β') J'` positive
definite. If `k = x'⁻¹ z x` has `c·k*k = ε·1` with `c > 0` rational and `ε ∈ Ô_ℚ^×`, then
`x' k = z x` is a frame both for `c β'` and, by the change of rational basis
`TauCeti.isFrameFor_map_mul_iff`, read through `z`, so `x` is a frame for `c zᴴ β' z`. Since `φ(z)`
carries `J` to `J'`, `φ(c zᴴ β' z) J = c φ(z)ᴴ (φ(β') J') φ(z)` is positive definite, and a frame
determines its matrix among those positive against `J` at `φ` (`TauCeti.IsFrameFor.eq_of_posDef`).
Hence `c zᴴ β' z = β`.

For moduli points `a = (x, J, P)` and `b = (x', J', P')` (`TauCeti.ModuliPoint`) and an isomorphism
`z : a ≅_K b` at a level `K` (`TauCeti.ModuliPoint.IsLevelIso`), the reflections satisfy this at
`φ₀`. For a level inside the unitary similitudes with rational multipliers `GU` such a `c` exists,
and for a level whose elements have `k*k ∈ Ô_ℚ^×·1` one can take `c = 1`, so `zᴴ β' z = β`.

## Main results

* `TauCeti.IsFrameFor.smul_conjTranspose_mul_mul_eq`: `c zᴴ β' z = β` when `c·k*k = ε·1`.
* `TauCeti.ModuliPoint.IsLevelIso.exists_smul_conjTranspose_mul_mul_eq`: for a level inside `GU`,
  `c zᴴ β' z = β` for some rational `c > 0`.
* `TauCeti.ModuliPoint.IsLevelIso.conjTranspose_mul_mul_eq`: for a level whose elements have
  `k*k ∈ Ô_ℚ^×·1`, `zᴴ β' z = β`.

## References

* The uniqueness of the matrix of a frame, `TauCeti.IsFrameFor.eq_of_posDef`, is adapted from
  `New.Variety.IsFrameFor.unique` in `src/Lib/Shimura/HeckeTower/HeckeData.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {z : GL n E} {β β' : Matrix n n E}

/-- **A change of basis relating two frames carries the matrix of one to a multiple of the matrix
of the other.** Let `x` be a frame for `β` and `x'` one for `β'`, and let `z ∈ GL_n(E)` carry `J`
to `J'` at an embedding `φ`, with `φ(β) J` and `φ(β') J'` positive definite. If `k = x'⁻¹ z x`
has `c·k*k = ε·1` with `c > 0` rational and `ε ∈ Ô_ℚ^×`, then `c zᴴ β' z = β`. -/
theorem IsFrameFor.smul_conjTranspose_mul_mul_eq {x x' : GL n 𝔸ᶠ[E]} {φ : E →+* ℂ}
    {J J' : Matrix n n ℂ} (hβ : IsFrameFor E β x) (hβJ : (β.map φ * J).PosDef)
    (hβ' : IsFrameFor E β' x') (hβJ' : (β'.map φ * J').PosDef)
    (hzJ : ConjAct.toConjAct (GeneralLinearGroup.map φ z) • J = J')
    {c : ℚ} (hc : 0 < c) {ε : (integralAdeles ℤ ℚ)ˣ}
    (hk : algebraMap E 𝔸ᶠ[E] c •
      (star ((x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x : GL n 𝔸ᶠ[E]) :
        Matrix n n 𝔸ᶠ[E]) *
        (x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x : GL n 𝔸ᶠ[E])) =
      (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1) :
    (c : E) • ((z : Matrix n n E)ᴴ * β' * z) = β := by
  -- `x' k = z x` is a frame for `c β'`, so `x` is a frame for `c zᴴ β' z`
  have hxk : x' * (x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x) =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x := by
    group
  have h₁ := hβ'.mul_of_smul_star_mul_self_eq hk
  rw [hxk, isFrameFor_map_mul_iff, Matrix.mul_smul, Matrix.smul_mul] at h₁
  refine hβ.eq_of_posDef h₁ hβJ ?_
  -- `φ(c zᴴ β' z) J = c φ(z)ᴴ (φ(β') J') φ(z)`, as `φ(z) J = J' φ(z)`
  have hJ : (z : Matrix n n E).map φ * J = J' * (z : Matrix n n E).map φ := by
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul,
      GeneralLinearGroup.val_map_apply] at hzJ
    exact hzJ
  have hf (r : E) : φ (star r) = star (φ r) := complexEmbedding_complexConj E φ r
  have hmap := map_ratCast_smul φ.mapMatrix E ℂ c ((z : Matrix n n E)ᴴ * β' * z)
  simp only [RingHom.mapMatrix_apply] at hmap
  rw [hmap, Matrix.smul_mul, ← conjTranspose_map_mul_mul hf, Matrix.mul_assoc, hJ,
    ← Matrix.mul_assoc]
  have hc' : (0 : ℂ) < (c : ℂ) := by
    rw [← Complex.ofReal_ratCast]
    exact Complex.zero_lt_real.2 (by exact_mod_cast hc)
  refine PosDef.smul ?_ hc'
  convert (GeneralLinearGroup.map φ z).isUnit.posDef_star_left_conjugate_iff.2 hβJ' using 1
  simp [GeneralLinearGroup.val_map_apply, star_eq_conjTranspose, Matrix.mul_assoc]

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
