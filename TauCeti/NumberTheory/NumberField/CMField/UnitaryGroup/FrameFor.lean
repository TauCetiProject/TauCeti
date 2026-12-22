/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Congruence
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix

/-!
# Frames for a matrix over a CM field, up to a scalar in `Ô_ℚ^×`

Let `E` be a CM field, `𝔸_f` its finite adeles, `Ô_ℚ` the integral finite adeles of `ℚ` and `n`
a finite type. Complex conjugation makes `𝔸_f` a star ring
(`NumberField.IsCMField.instStarRingFiniteAdeleRing`), and `x* = star x` is the conjugate
transpose of a matrix `x` over `𝔸_f`. The units `Ô_ℚ^×` map to `𝔸_f^×` along `ℚ ⊆ E`
(`NumberField.zhatUnitsMap`).

`x ∈ GL_n(𝔸_f)` is a *frame* for `β ∈ M_n(E)` if `x* β x = ε·1` for some `ε ∈ Ô_ℚ^×`. If
`c·g*g = ε'·1` with `c ∈ ℚ` and `ε' ∈ Ô_ℚ^×`, then `x g` is a frame for `c β`: this is the
composition of twisted similitudes (`Matrix.smul_transpose_map_mul_mul_mul_eq`) from the form of
`β` to the form `1` and then to `1`.

The relation with the hermitian spaces with an adelic frame of `TauCeti.FramedHermitianSpace` is
in `TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.FramedHermitianSpace`.

## Main definitions

* `TauCeti.IsFrameFor`: frames for a matrix over `E`.

## Main results

* `TauCeti.IsFrameFor.exists_algebraMap_star_dotProduct_mulVec`: in the coordinates `x⁻¹ a` of a
  frame `x` for `β`, the form `bᴴ β a` is `ε (x⁻¹ b)ᴴ (x⁻¹ a)`.
* `TauCeti.isFrameFor_map_mul_iff`: for `w ∈ GL_n(E)`, `w x` is a frame for `β` exactly when `x`
  is a frame for `w* β w`.
* `TauCeti.IsFrameFor.mul_of_smul_star_mul_self_eq`: if `x` is a frame for `β` and
  `c·g*g = ε'·1`, then `x g` is a frame for `c β`; `TauCeti.IsFrameFor.mul` is the case `c = 1`
  and `TauCeti.IsFrameFor.neg` the case `c = -1`, `g = 1`.
* `TauCeti.IsFrameFor.mul_iff`: if `x` is a frame for `β`, then `x g` is a frame for `c β` exactly
  when `g` is a frame for `c·1`.
* `TauCeti.IsFrameFor.inv_mul`, `TauCeti.IsFrameFor.inv_mul_map_mul`: two frames for `β` differ
  by a frame for `1`, and so do a frame `x` for `β` and `ι(w) x'` for a frame `x'` for `w* β w`.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`New.Variety.IsFrameFor`,
  `New.Variety.IsFrameFor.conj_iff`; `TauCeti.IsFrameFor.exists_algebraMap_star_dotProduct_mulVec`
  follows the computation in `New.Variety.fourierChar_polarisationForm`, file
  `Lib/Shimura/ThetaModuli/PELThetaTori.lean`).
* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/Uniformisation/AdelicFrames.lean` (`IsFrameFor.mul_iff`, stated here for
  `c ∈ E` in the same form).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

variable (E) in
/-- `x ∈ GL_n(𝔸_f)` is a **frame** for `β ∈ M_n(E)` if `x* β x = ε·1` for some `ε ∈ Ô_ℚ^×`. -/
def IsFrameFor (β : Matrix n n E) (x : GL n 𝔸ᶠ[E]) : Prop :=
  ∃ ε : (integralAdeles ℤ ℚ)ˣ, star (x : Matrix n n 𝔸ᶠ[E]) * β.map (algebraMap E 𝔸ᶠ[E]) * x =
    (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1

theorem isFrameFor_iff {β : Matrix n n E} {x : GL n 𝔸ᶠ[E]} :
    IsFrameFor E β x ↔ ∃ ε : (integralAdeles ℤ ℚ)ˣ, star (x : Matrix n n 𝔸ᶠ[E]) *
      β.map (algebraMap E 𝔸ᶠ[E]) * x = (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1 :=
  Iff.rfl

/-- The identity is a frame for the identity matrix. -/
theorem isFrameFor_one : IsFrameFor E (1 : Matrix n n E) 1 :=
  ⟨1, by simp⟩

/-- **Change of rational basis**: for `w ∈ GL_n(E)` with diagonal image `ι(w) ∈ GL_n(𝔸_f)`,
`ι(w) x` is a frame for `β` exactly when `x` is a frame for `w* β w`. -/
theorem isFrameFor_map_mul_iff {β : Matrix n n E} {w : GL n E} {x : GL n 𝔸ᶠ[E]} :
    IsFrameFor E β (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) w * x) ↔
      IsFrameFor E (star (w : Matrix n n E) * β * (w : Matrix n n E)) x := by
  -- the diagonal embedding commutes with conjugation, so `ι(w)* = ι(w*)`
  have hw : star ((w : Matrix n n E).map (algebraMap E 𝔸ᶠ[E])) =
      (star (w : Matrix n n E)).map (algebraMap E 𝔸ᶠ[E]) :=
    (conjTranspose_map _ fun _ ↦ algebraMap_star_comm _).symm
  simp only [isFrameFor_iff, Units.val_mul, GeneralLinearGroup.val_map_apply,
    star_mul, hw, Matrix.map_mul, Matrix.mul_assoc]

/-- **The form of `β` in the coordinates of a frame.** If `x` is a frame for `β`, with
`x* β x = ε·1`, then `bᴴ β a = ε (x⁻¹ b)ᴴ (x⁻¹ a)` in `𝔸_f` for all `a, b ∈ Eⁿ`. -/
theorem IsFrameFor.exists_algebraMap_star_dotProduct_mulVec {β : Matrix n n E} {x : GL n 𝔸ᶠ[E]}
    (hx : IsFrameFor E β x) :
    ∃ ε : (integralAdeles ℤ ℚ)ˣ, ∀ a b : n → E,
      algebraMap E 𝔸ᶠ[E] (star b ⬝ᵥ β *ᵥ a) = zhatUnitsMap E ε *
        (star ((↑x⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (b i)) ⬝ᵥ
          (↑x⁻¹ : Matrix n n 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (a i)) := by
  obtain ⟨ε, hε⟩ := hx
  refine ⟨ε, fun a b ↦ ?_⟩
  -- `β = ε (x⁻¹)* x⁻¹` over `𝔸_f`, conjugating `x* β x = ε·1` by `x⁻¹`
  have hβ : β.map (algebraMap E 𝔸ᶠ[E]) = (zhatUnitsMap E ε : 𝔸ᶠ[E]) •
      (star ((x⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * ((x⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])) := by
    calc β.map (algebraMap E 𝔸ᶠ[E])
        = star ((x⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
            (star (x : Matrix n n 𝔸ᶠ[E]) * β.map (algebraMap E 𝔸ᶠ[E]) * x) *
              ((x⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) := by
          simp [← Matrix.mul_assoc, ← star_mul]
      _ = _ := by rw [hε, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hstar : algebraMap E 𝔸ᶠ[E] ∘ star b = star fun i ↦ algebraMap E 𝔸ᶠ[E] (b i) :=
    funext fun i ↦ algebraMap_star_comm (b i)
  have hmul : algebraMap E 𝔸ᶠ[E] ∘ (β *ᵥ a) =
      β.map (algebraMap E 𝔸ᶠ[E]) *ᵥ fun i ↦ algebraMap E 𝔸ᶠ[E] (a i) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  rw [RingHom.map_dotProduct, hstar, hmul, hβ]
  simp [dotProduct_mulVec, star_mulVec, vecMul_smul, smul_dotProduct, star_eq_conjTranspose]

/-- **Frames under similitudes**: if `x` is a frame for `β` and `c·g*g = ε'·1` with `c ∈ ℚ` and
`ε' ∈ Ô_ℚ^×`, then `x g` is a frame for `c β`. -/
theorem IsFrameFor.mul_of_smul_star_mul_self_eq {β : Matrix n n E} {x g : GL n 𝔸ᶠ[E]} {c : ℚ}
    {ε' : (integralAdeles ℤ ℚ)ˣ} (hx : IsFrameFor E β x)
    (hg : algebraMap E 𝔸ᶠ[E] c • (star (g : Matrix n n 𝔸ᶠ[E]) * g) =
      (zhatUnitsMap E ε' : 𝔸ᶠ[E]) • 1) :
    IsFrameFor E ((c : E) • β) (x * g) := by
  obtain ⟨ε, hε⟩ := hx
  refine ⟨ε * ε', ?_⟩
  rw [star_eq_transpose_map_finiteAdeleConj, ← one_smul 𝔸ᶠ[E] (_ * _)] at hε
  rw [star_eq_transpose_map_finiteAdeleConj, ← Matrix.mul_one (Matrix.transpose _)] at hg
  have h := smul_transpose_map_mul_mul_mul_eq _ hε hg
  rw [one_mul] at h
  calc star (↑(x * g) : Matrix n n 𝔸ᶠ[E]) * ((c : E) • β).map (algebraMap E 𝔸ᶠ[E]) * ↑(x * g)
      = algebraMap E 𝔸ᶠ[E] c • ((((x : Matrix n n 𝔸ᶠ[E]) * g).map
          (finiteAdeleConj E : 𝔸ᶠ[E] →+* 𝔸ᶠ[E]))ᵀ * β.map (algebraMap E 𝔸ᶠ[E]) *
            ((x : Matrix n n 𝔸ᶠ[E]) * g)) := by
        rw [GeneralLinearGroup.coe_mul, star_eq_transpose_map_finiteAdeleConj,
          Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [h, map_mul, Units.val_mul]

/-- **Frames are stable under unitary similitudes with factor in `Ô_ℚ^×`**: if `x` is a frame for
`β` and `g* g = ε'·1` with `ε' ∈ Ô_ℚ^×`, then `x g` is a frame for `β`. -/
theorem IsFrameFor.mul {β : Matrix n n E} {x g : GL n 𝔸ᶠ[E]} {ε' : (integralAdeles ℤ ℚ)ˣ}
    (hx : IsFrameFor E β x)
    (hg : star (g : Matrix n n 𝔸ᶠ[E]) * g = (zhatUnitsMap E ε' : 𝔸ᶠ[E]) • 1) :
    IsFrameFor E β (x * g) := by
  simpa using hx.mul_of_smul_star_mul_self_eq (c := 1) (by simpa using hg)

/-- **Frames of a multiple**: if `x` is a frame for `β`, then `x g` is a frame for `c β` exactly
when `g` is a frame for `c·1`. -/
theorem IsFrameFor.mul_iff {β : Matrix n n E} {x g : GL n 𝔸ᶠ[E]} {c : E}
    (hx : IsFrameFor E β x) : IsFrameFor E (c • β) (x * g) ↔ IsFrameFor E (c • 1) g := by
  obtain ⟨ε, hε⟩ := isFrameFor_iff.1 hx
  -- `(x g)* (c β) (x g) = ε • g* (c·1) g`
  have key : star ((x * g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      (c • β).map (algebraMap E 𝔸ᶠ[E]) * (x * g : GL n 𝔸ᶠ[E]) =
      (zhatUnitsMap E ε : 𝔸ᶠ[E]) • (star (g : Matrix n n 𝔸ᶠ[E]) *
        (c • (1 : Matrix n n E)).map (algebraMap E 𝔸ᶠ[E]) * g) := by
    calc _ = star (g : Matrix n n 𝔸ᶠ[E]) * (algebraMap E 𝔸ᶠ[E] c •
          (star (x : Matrix n n 𝔸ᶠ[E]) * β.map (algebraMap E 𝔸ᶠ[E]) * x)) * g := by
          simp only [Matrix.map_smul' _ _ _ (map_mul _), Units.val_mul, star_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [hε, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _)]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          exact smul_comm _ _ _
  rw [isFrameFor_iff, isFrameFor_iff, key]
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨ε⁻¹ * δ, ?_⟩
    rw [map_mul, Units.val_mul, ← smul_smul, ← hδ, smul_smul, ← Units.val_mul, ← map_mul,
      inv_mul_cancel, map_one, Units.val_one, one_smul]
  · rintro ⟨δ, hδ⟩
    exact ⟨ε * δ, by rw [hδ, smul_smul, ← Units.val_mul, ← map_mul]⟩

/-- **Frames for one matrix differ by a frame for `1`**: if `x` and `x'` are frames for `β`, then
`x⁻¹ x'` is a frame for `1`. -/
theorem IsFrameFor.inv_mul {β : Matrix n n E} {x x' : GL n 𝔸ᶠ[E]} (hx : IsFrameFor E β x)
    (hx' : IsFrameFor E β x') : IsFrameFor E 1 (x⁻¹ * x') := by
  simpa using (hx.mul_iff (c := 1) (g := x⁻¹ * x')).1 (by simpa using hx')

/-- **Frames for congruent matrices**: if `x` is a frame for `β` and `x'` a frame for `w* β w`,
`w ∈ GL_n(E)`, then `x⁻¹ ι(w) x'` is a frame for `1`. For `x' = x` and `w* β w = β`, this says
that `x⁻¹ ι(w) x` is a frame for `1`. -/
theorem IsFrameFor.inv_mul_map_mul {β : Matrix n n E} {x x' : GL n 𝔸ᶠ[E]} {w : GL n E}
    (hx : IsFrameFor E β x)
    (hx' : IsFrameFor E (star (w : Matrix n n E) * β * (w : Matrix n n E)) x') :
    IsFrameFor E 1 (x⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) w * x')) :=
  hx.inv_mul (isFrameFor_map_mul_iff.2 hx')

/-- A frame for `β` is a frame for `-β`: if `x* β x = ε·1`, then `x* (-β) x = (-ε)·1`. -/
theorem IsFrameFor.neg {β : Matrix n n E} {x : GL n 𝔸ᶠ[E]} (hx : IsFrameFor E β x) :
    IsFrameFor E (-β) x := by
  simpa using hx.mul_of_smul_star_mul_self_eq (c := -1) (g := 1) (ε' := -1) (by simp)

end TauCeti
