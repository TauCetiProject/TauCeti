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

Let `a = (x, J, P)` and `b = (x', J', P')` be moduli points (`TauCeti.ModuliPoint`), with `x` a
frame for `β_a` and `x'` a frame for `β_b` (`TauCeti.IsFrameFor`) such that `φ₀(β_a) J` and
`φ₀(β_b) J'` are positive definite, as in the definition of a signed frame. Let `z ∈ GL_n(E)` be an
isomorphism `a ≅_K b` at a level `K` (`TauCeti.ModuliPoint.IsLevelIso`), so that
`k = x'⁻¹ z x ∈ K` and `φ₀(z) J φ₀(z)⁻¹ = J'`.

If `c·k*k = ε·1` with `c > 0` rational and `ε ∈ Ô_ℚ^×`, then `x' k = z x` is a frame both for
`c β_b` and, by the change of rational basis `TauCeti.isFrameFor_map_mul_iff`, read through `z`,
so `x` is a frame for `c zᴴ β_b z`. Since `φ₀(z)` carries `J` to `J'`,
`φ₀(c zᴴ β_b z) J = c φ₀(z)ᴴ (φ₀(β_b) J') φ₀(z)` is positive definite, and a frame determines its
matrix among those positive against `J` at `φ₀` (`TauCeti.IsFrameFor.eq_of_posDef`). Hence
`c zᴴ β_b z = β_a`. For a level inside the unitary similitudes with rational multipliers `GU` such a
`c` exists; for a level whose elements have `k*k ∈ Ô_ℚ^×·1`, the condition that 10.2 of the roadmap
puts on `K`, one can take `c = 1`, and `zᴴ β_b z = β_a`.

In the other direction, if `x` is a frame for `β` and `z ∈ GL_n(E)` is unitary for `β`,
`zᴴ β z = β`, then `x⁻¹ z x` is unitary, `(x⁻¹ z x)*(x⁻¹ z x) = 1`: with `x* β x = ε·1` one has
`(x⁻¹)* x⁻¹ = ε⁻¹ β`. This is what makes the unitary group `U_β` of `β` act on `X_β × GU¹/K` in
10.2 (a).

## Main results

* `TauCeti.IsFrameFor.star_mul_self_conj_eq_one`: a unitary change of basis for `β` is unitary in
  the coordinates of a frame for `β`.
* `TauCeti.ModuliPoint.IsLevelIso.smul_conjTranspose_mul_mul_eq`: `c zᴴ β_b z = β_a` when
  `c·k*k = ε·1`.
* `TauCeti.ModuliPoint.IsLevelIso.exists_smul_conjTranspose_mul_mul_eq`: for a level inside `GU`,
  `c zᴴ β_b z = β_a` for some rational `c > 0`.
* `TauCeti.ModuliPoint.IsLevelIso.conjTranspose_mul_mul_eq`: for a level whose elements have
  `k*k ∈ Ô_ℚ^×·1`, `zᴴ β_b z = β_a`.

## References

* Roadmap `AbelianSchemesWithThetaStructuresAndTheirCohomology`, 10.2, the steps "if `z : a ≅_K b`
  and `a`, `b` have frames for `β_a`, `β_b`, then `zᴴ β_b z = β_a`" and "for `z ∈ U_β`,
  `(x_β⁻¹ z x_β)ᴴ (x_β⁻¹ z x_β) = 1`" of its proof route. The roadmap states 10.2 without a
  source in https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`; the
  argument reuses the frame uniqueness `TauCeti.IsFrameFor.eq_of_posDef`, adapted from
  `New.Variety.IsFrameFor.unique` in `src/Lib/Shimura/HeckeTower/HeckeData.lean` there.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

namespace ModuliPoint

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} {K : Subgroup (GL n 𝔸ᶠ[E])}
  {a b : ModuliPoint Φ φ₀ n ι} {z : GL n E} {β β' : Matrix n n E}

/-- **Unitary changes of basis are unitary in the coordinates of a frame.** If `x` is a frame for
`β` and `z ∈ GL_n(E)` has `zᴴ β z = β`, then `g = x⁻¹ z x` has `g* g = 1`. -/
theorem _root_.TauCeti.IsFrameFor.star_mul_self_conj_eq_one {x : GL n 𝔸ᶠ[E]} (hx : IsFrameFor E β x)
    (hz : (z : Matrix n n E)ᴴ * β * z = β) :
    star ((x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E]) * (x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x : GL n 𝔸ᶠ[E]) =
      1 := by
  obtain ⟨ε, hε⟩ := isFrameFor_iff.1 hx
  set u : 𝔸ᶠ[E] := (zhatUnitsMap E ε : 𝔸ᶠ[E])
  set B := β.map (algebraMap E 𝔸ᶠ[E])
  set X : Matrix n n 𝔸ᶠ[E] := ↑x
  set Y : Matrix n n 𝔸ᶠ[E] := ↑(x⁻¹ : GL n 𝔸ᶠ[E])
  set Z : Matrix n n 𝔸ᶠ[E] := ↑(GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z : GL n 𝔸ᶠ[E])
  have hu : IsUnit u := (zhatUnitsMap E ε).isUnit
  have hXY : X * Y = 1 := by simp [X, Y]
  -- `Zᴴ B Z = B` over `𝔸_f`
  have hZ : star Z * B * Z = B := by
    have hw : star Z = (star (z : Matrix n n E)).map (algebraMap E 𝔸ᶠ[E]) :=
      (conjTranspose_map _ fun _ ↦ algebraMap_star_comm _).symm
    rw [hw]
    simpa [Z, B, ← Matrix.map_mul, star_eq_conjTranspose] using
      congrArg (Matrix.map · (algebraMap E 𝔸ᶠ[E])) hz
  -- `Y* Y = u⁻¹ B`, conjugating `X* B X = u·1` by `Y`
  have hB : u • (star Y * Y) = B := by
    calc u • (star Y * Y) = star Y * (u • (1 : Matrix n n 𝔸ᶠ[E])) * Y := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = star (X * Y) * B * (X * Y) := by
          rw [← hε, star_mul]; simp only [Matrix.mul_assoc]
      _ = B := by rw [hXY, star_one, Matrix.one_mul, Matrix.mul_one]
  have key : u • (star (Y * Z * X) * (Y * Z * X)) = u • 1 := by
    calc u • (star (Y * Z * X) * (Y * Z * X))
        = star X * (star Z * (u • (star Y * Y)) * Z) * X := by
          simp only [star_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = u • 1 := by rw [hB, hZ, hε]
  simpa [X, Y, Z, Matrix.mul_assoc] using (hu.smul_left_cancel).1 key

/-- **An isomorphism at a level carries the matrix of a frame to the matrix of a frame, up to the
multiplier.** Let `z : a ≅_K b`, let the frame of `a` be a frame for `β` and that of `b` one for
`β'`, with `φ₀(β) J` and `φ₀(β') J'` positive definite, `J`, `J'` the reflections of `a`, `b`. If
`k = x'⁻¹ z x` has `c·k*k = ε·1` with `c > 0` rational and `ε ∈ Ô_ℚ^×`, then `c zᴴ β' z = β`. -/
theorem IsLevelIso.smul_conjTranspose_mul_mul_eq (h : IsLevelIso K z a b)
    (hβ : IsFrameFor E β a.frame) (hβJ : (β.map (φ₀ : E →+* ℂ) * a.reflection).PosDef)
    (hβ' : IsFrameFor E β' b.frame) (hβJ' : (β'.map (φ₀ : E →+* ℂ) * b.reflection).PosDef)
    {c : ℚ} (hc : 0 < c) {ε : (integralAdeles ℤ ℚ)ˣ}
    (hk : algebraMap E 𝔸ᶠ[E] c •
      (star ((b.frame⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame : GL n 𝔸ᶠ[E]) :
        Matrix n n 𝔸ᶠ[E]) *
        (b.frame⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame : GL n 𝔸ᶠ[E])) =
      (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1) :
    (c : E) • ((z : Matrix n n E)ᴴ * β' * z) = β := by
  -- `x' k = z x` is a frame for `c β'`, so `x` is a frame for `c zᴴ β' z`
  have hxk : b.frame * (b.frame⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame) =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame := by
    group
  have h₁ := hβ'.mul_of_smul_star_mul_self_eq hk
  rw [hxk, isFrameFor_map_mul_iff, Matrix.mul_smul, Matrix.smul_mul] at h₁
  refine hβ.eq_of_posDef h₁ hβJ ?_
  -- `φ₀(c zᴴ β' z) J = c φ₀(z)ᴴ (φ₀(β') J') φ₀(z)`, as `φ₀(z) J = J' φ₀(z)`
  set Z := (z : Matrix n n E).map (φ₀ : E →+* ℂ)
  have hJ : Z * a.reflection = b.reflection * Z := by
    have e := h.reflection_eq
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at e
    have e' : ((GeneralLinearGroup.map (φ₀ : E →+* ℂ) z : GL n ℂ) : Matrix n n ℂ) = Z := rfl
    rw [← e, ← e', Matrix.mul_assoc _ _ ((GeneralLinearGroup.map (φ₀ : E →+* ℂ) z : GL n ℂ) :
      Matrix n n ℂ), Units.inv_mul, Matrix.mul_one]
  have hf (r : E) : (φ₀ : E →+* ℂ) (star r) = star ((φ₀ : E →+* ℂ) r) := by
    exact complexEmbedding_complexConj E _ r
  have hmap := map_ratCast_smul (φ₀ : E →+* ℂ).mapMatrix E ℂ c
    ((z : Matrix n n E)ᴴ * β' * z)
  simp only [RingHom.mapMatrix_apply] at hmap
  rw [hmap, Matrix.smul_mul, ← conjTranspose_map_mul_mul hf, Matrix.mul_assoc, hJ,
    ← Matrix.mul_assoc]
  have hc' : (0 : ℂ) < (c : ℂ) := by
    rw [← Complex.ofReal_ratCast]
    exact Complex.zero_lt_real.2 (by exact_mod_cast hc)
  refine PosDef.smul ?_ hc'
  convert (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z).isUnit.posDef_star_left_conjugate_iff.2 hβJ'
    using 1
  simp [Z, star_eq_conjTranspose, Matrix.mul_assoc]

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
  ⟨c, hc, h.smul_conjTranspose_mul_mul_eq hβ hβJ hβ' hβJ' hc hk⟩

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
  simpa using h.smul_conjTranspose_mul_mul_eq hβ hβJ hβ' hβJ' one_pos (ε := ε) (by simpa using hk)

end ModuliPoint

end TauCeti
