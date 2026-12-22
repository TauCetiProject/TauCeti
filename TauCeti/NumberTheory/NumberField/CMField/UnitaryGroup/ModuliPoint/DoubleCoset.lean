/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.LeftAction
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.FrameMatrix

/-!
# Moduli points from frames of representative matrices

Let `E` be a CM field with finite adeles `𝔸_f`, `Φ` a CM type of `E` with base embedding `φ₀`,
and `n` a finite index set. Let `GU¹ ⊆ GL_n(𝔸_f)` be the subgroup of the `g` with
`g* g ∈ Ô_ℚ^×·1`, the frames for `1` (`TauCeti.unitarySimilitudesOne`). Let `x_β` be a frame for
`β ∈ Mₙ(E)` with `φ(β)` positive definite for `φ ∈ Φ` other than `φ₀`. For `g ∈ GU¹` and a
negative reflection `J` with `φ₀(β) J` positive definite, `(x_β g, J)` is a moduli point without
marked vectors (`TauCeti.ModuliPoint.ofFrame`; the marked vectors are `0`).

This is roadmap §10.2 (a) in the following form. Let `𝓑` be a set of representatives, for
`β ~ zᴴ β z` with `z ∈ GL_n(E)`, of the matrices that have a signed frame with a negative
reflection, and `K ⊆ GU¹` a level.

* Every moduli point without marked vectors is isomorphic at level `K` to some `(x_β g, J)`
  with `β ∈ 𝓑`: if its frame is a frame for `zᴴ β z`, then `z` moves it to `(x_β g, J)` with
  `g = x_β⁻¹ z x ∈ GU¹`.
* `(x_β g, J) ≅_K (x_β' g', J')` exactly when `β = β'` and some `u` in the unitary group
  `U_β = {u ∈ GL_n(E) : uᴴ β u = β}` has `φ₀(u) J φ₀(u)⁻¹ = J'` and `g'⁻¹ (x_β⁻¹ u x_β) g ∈ K`,
  that is `(J', g' K) = u · (J, g K)` for the action of `U_β` on `X_β × GU¹/K` of the roadmap;
  `x_β⁻¹ u x_β ∈ GU¹` for `u ∈ U_β`.

So `(J, g K) ↦ (x_β g, J)` induces a bijection from `⊔_{β ∈ 𝓑} U_β \ (X_β × GU¹/K)` onto the
moduli points without marked vectors modulo isomorphism at level `K`.

## Main definitions

* `TauCeti.ModuliPoint.ofFrame`: the moduli point `(x_β g, J)` with marked vectors `0`.

## Main results

* `TauCeti.IsFrameFor.inv_mul_map_mul_mem_unitarySimilitudesOne`: `x_β⁻¹ u x_β ∈ GU¹` for
  `u ∈ U_β`.
* `TauCeti.ModuliPoint.isLevelIso_ofFrame_iff`: `z : (x_β g, J) ≅_K (x_β' g', J')` exactly when
  `zᴴ β' z = β`, `φ₀(z) J φ₀(z)⁻¹ = J'` and `g'⁻¹ (x_β'⁻¹ z x_β) g ∈ K`.
* `TauCeti.ModuliPoint.exists_isLevelIso_ofFrame`: a moduli point whose frame is a frame for
  `zᴴ β z` is isomorphic through `z` to some `(x_β g, J)`.
* `TauCeti.ModuliPoint.exists_mem_isLevelIso_ofFrame`,
  `TauCeti.ModuliPoint.exists_isLevelIso_ofFrame_iff_of_mem`: §10.2 (a) for a set `𝓑` of
  representatives.

## References

* The statement and its argument are those of the Tau Ceti roadmap ShortGRH,
  AbelianSchemesWithThetaStructuresAndTheirCohomology, §10.2 (a) and its proof route; the
  repository https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  has no counterpart of this comparison.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **The unitary group of `β` lands in `GU¹`**: if `x` is a frame for `β` and `uᴴ β u = β`, then
`x⁻¹ u x ∈ GU¹`. -/
theorem IsFrameFor.inv_mul_map_mul_mem_unitarySimilitudesOne {β : Matrix n n E}
    {x : GL n 𝔸ᶠ[E]} (hx : IsFrameFor E β x) {u : GL n E} (hu : u ∈ unitaryGroupOf β) :
    x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) u * x ∈ unitarySimilitudesOne E n := by
  rw [mul_assoc]
  exact mem_unitarySimilitudesOne_iff.2 (hx.inv_mul_map_mul (by rwa [mem_unitaryGroupOf_iff.1 hu]))

namespace ModuliPoint

variable {Φ : CMType E} {φ₀ : Φ} {ι : Type*} {β β' : Matrix n n E} {x x' : GL n 𝔸ᶠ[E]}
  {J J' : Matrix n n ℂ}

/-- The moduli point `(x g, J)` with marked vectors `0`, for a frame `x` for `β` with `φ(β)`
positive definite at every `φ ∈ Φ` other than `φ₀`, `g ∈ GU¹` and a negative reflection `J`
with `φ₀(β) J` positive definite. -/
def ofFrame (hx : IsFrameFor E β x) (hβ : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
    (g : unitarySimilitudesOne E n) (hJ : J.IsNegReflection)
    (hβJ : (β.map (φ₀ : E →+* ℂ) * J).PosDef) : ModuliPoint Φ φ₀ n ι where
  frame := x * g
  reflection := J
  markedPoint _ := 0
  isSignedFrame := isSignedFrame_iff.2 ⟨β, hx.mul_of_mem_unitarySimilitudesOne g.property, hβJ, hβ⟩
  isNegReflection := hJ

section ofFrame

variable (hx : IsFrameFor E β x) (hβ : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
  (g : unitarySimilitudesOne E n) (hJ : J.IsNegReflection)
  (hβJ : (β.map (φ₀ : E →+* ℂ) * J).PosDef)

@[simp]
theorem ofFrame_frame : (ofFrame (ι := ι) hx hβ g hJ hβJ).frame = x * g :=
  (rfl)

@[simp]
theorem ofFrame_reflection : (ofFrame (ι := ι) hx hβ g hJ hβJ).reflection = J :=
  (rfl)

@[simp]
theorem ofFrame_markedPoint (i : ι) : (ofFrame (ι := ι) hx hβ g hJ hβJ).markedPoint i = 0 :=
  (rfl)

end ofFrame

/-- **A moduli point without marked vectors is `(x g, J)`** once its frame is `x g` and
`φ₀(β) J` is positive definite. -/
theorem eq_ofFrame [IsEmpty ι] (b : ModuliPoint Φ φ₀ n ι) (hx : IsFrameFor E β x)
    (hβ : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef) (g : unitarySimilitudesOne E n)
    (hb : b.frame = x * g) (hβJ : (β.map (φ₀ : E →+* ℂ) * b.reflection).PosDef) :
    b = ofFrame hx hβ g b.isNegReflection hβJ := by
  ext : 1
  · simpa using hb
  · simp
  · funext i
    exact isEmptyElim i

/-- **Isomorphisms between moduli points from frames.** Let `x` and `x'` be frames for `β` and
`β'`, and let every element of the level `K` lie in `GU¹`. Then `z ∈ GL_n(E)` is an isomorphism
`(x g, J) ≅_K (x' g', J')` exactly when `zᴴ β' z = β`, `φ₀(z) J φ₀(z)⁻¹ = J'` and
`g'⁻¹ (x'⁻¹ z x) g ∈ K`. -/
theorem isLevelIso_ofFrame_iff {K : Subgroup (GL n 𝔸ᶠ[E])} (hK : K ≤ unitarySimilitudesOne E n)
    (hx : IsFrameFor E β x) (hβ : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
    (hx' : IsFrameFor E β' x') (hβ' : ∀ φ : Φ, φ ≠ φ₀ → (β'.map (φ : E →+* ℂ)).PosDef)
    (g g' : unitarySimilitudesOne E n) (hJ : J.IsNegReflection) (hJ' : J'.IsNegReflection)
    (hβJ : (β.map (φ₀ : E →+* ℂ) * J).PosDef) (hβJ' : (β'.map (φ₀ : E →+* ℂ) * J').PosDef)
    {z : GL n E} :
    IsLevelIso K z (ofFrame (ι := ι) hx hβ g hJ hβJ) (ofFrame hx' hβ' g' hJ' hβJ') ↔
      (z : Matrix n n E)ᴴ * β' * z = β ∧
        ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • J = J' ∧
        (g' : GL n 𝔸ᶠ[E])⁻¹ * (x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x) * g ∈
          K := by
  have hmem : (x' * g')⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * (x * g) =
      (g' : GL n 𝔸ᶠ[E])⁻¹ * (x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x) * g := by
    simp only [_root_.mul_inv_rev, mul_assoc]
  -- the marked vectors are `0`, so only the level and the reflections are conditions
  have key : IsLevelIso K z (ofFrame (ι := ι) hx hβ g hJ hβJ) (ofFrame hx' hβ' g' hJ' hβJ') ↔
      ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • J = J' ∧
        (g' : GL n 𝔸ᶠ[E])⁻¹ * (x'⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x) * g ∈
          K := by
    rw [isLevelIso_iff]
    simp only [ofFrame_frame, ofFrame_reflection, ofFrame_markedPoint, map_zero, sub_zero,
      zero_mem, implies_true, and_true, hmem]
    exact and_comm
  rw [key]
  -- the frame matrices are carried to each other, as `K ⊆ GU¹`
  refine ⟨fun h ↦ ⟨(key.2 h).conjTranspose_mul_mul_eq
    (fun k hk ↦ exists_star_mul_self_eq_of_mem_unitarySimilitudesOne (hK hk))
    (by rw [ofFrame_frame]; exact hx.mul_of_mem_unitarySimilitudesOne g.property)
    (by rwa [ofFrame_reflection])
    (by rw [ofFrame_frame]; exact hx'.mul_of_mem_unitarySimilitudesOne g'.property)
    (by rwa [ofFrame_reflection]), h⟩, fun h ↦ h.2⟩

/-- **Every moduli point is isomorphic to one from a frame.** Let `x` be a frame for `β` with
`φ(β)` positive definite at every `φ ≠ φ₀`, and let the frame of a moduli point `a` without marked
vectors be a frame for `zᴴ β z` with `φ₀(zᴴ β z) J_a` positive definite. Then, at every level,
`z` is an isomorphism from `a` to `(x g, J)` with `g = x⁻¹ z x_a ∈ GU¹` and
`J = φ₀(z) J_a φ₀(z)⁻¹`. -/
theorem exists_isLevelIso_ofFrame [IsEmpty ι] (K : Subgroup (GL n 𝔸ᶠ[E]))
    (a : ModuliPoint Φ φ₀ n ι) (hx : IsFrameFor E β x)
    (hβ : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef) {z : GL n E}
    (ha : IsFrameFor E (star (z : Matrix n n E) * β * (z : Matrix n n E)) a.frame)
    (haJ : ((star (z : Matrix n n E) * β * (z : Matrix n n E)).map (φ₀ : E →+* ℂ) *
      a.reflection).PosDef) :
    ∃ (g : unitarySimilitudesOne E n) (J : Matrix n n ℂ) (hJ : J.IsNegReflection)
      (hβJ : (β.map (φ₀ : E →+* ℂ) * J).PosDef), IsLevelIso K z a (ofFrame hx hβ g hJ hβJ) := by
  let Z := GeneralLinearGroup.map (φ₀ : E →+* ℂ) z
  -- `φ₀` commutes with conjugation, so `φ₀(zᴴ β z) = φ₀(z)ᴴ φ₀(β) φ₀(z)`
  have hmap : (star (z : Matrix n n E) * β * (z : Matrix n n E)).map (φ₀ : E →+* ℂ) =
      star (Z : Matrix n n ℂ) * β.map (φ₀ : E →+* ℂ) * Z := by
    simp only [Z, Matrix.map_mul, GeneralLinearGroup.val_map_apply, star_eq_conjTranspose,
      conjTranspose_map (φ₀ : E →+* ℂ) fun e ↦ by
        simp [star_eq_complexConj, complexEmbedding_complexConj]]
  have hβJ : (β.map (φ₀ : E →+* ℂ) * (z • a).reflection).PosDef := by
    -- `φ₀(β) Z J_a Z⁻¹ = (Z⁻¹)ᴴ (Zᴴ φ₀(β) Z J_a) Z⁻¹`
    have e : β.map (φ₀ : E →+* ℂ) * (z • a).reflection = star ((Z⁻¹ : GL n ℂ) : Matrix n n ℂ) *
        (star (Z : Matrix n n ℂ) * β.map (φ₀ : E →+* ℂ) * Z * a.reflection) * (Z⁻¹ : GL n ℂ) := by
      rw [smul_reflection, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
      simp only [← Matrix.mul_assoc]
      rw [← star_mul, Units.mul_inv, star_one, Matrix.one_mul]
    rw [e, (Z⁻¹).isUnit.posDef_star_left_conjugate_iff, ← hmap]
    exact haJ
  let g : unitarySimilitudesOne E n :=
    ⟨x⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame),
      mem_unitarySimilitudesOne_iff.2 (hx.inv_mul_map_mul ha)⟩
  refine ⟨g, _, (z • a).isNegReflection, hβJ, ?_⟩
  rw [← eq_ofFrame (z • a) hx hβ g (by simp [g]) hβJ]
  exact isLevelIso_smul K z a

variable {𝓑 : Set (Matrix n n E)} {xf : Matrix n n E → GL n 𝔸ᶠ[E]}

/-- **Roadmap §10.2 (a), onto.** Let `𝓑` be a set of matrices such that every matrix `β'` with a
signed frame `(x', J')`, `J'` a negative reflection, is `zᴴ β z` for some `β ∈ 𝓑` and
`z ∈ GL_n(E)`, and let `x_β` be a frame for `β ∈ 𝓑`, with `φ(β)` positive definite at every
`φ ≠ φ₀`. Then every moduli point without marked vectors is isomorphic at level `K` to some
`(x_β g, J)` with `β ∈ 𝓑`. -/
theorem exists_mem_isLevelIso_ofFrame [IsEmpty ι] (K : Subgroup (GL n 𝔸ᶠ[E]))
    (hx : ∀ β ∈ 𝓑, IsFrameFor E β (xf β))
    (hβ : ∀ β ∈ 𝓑, ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
    (h𝓑 : ∀ (β' : Matrix n n E) (x' : GL n 𝔸ᶠ[E]) (J' : Matrix n n ℂ), IsFrameFor E β' x' →
      J'.IsNegReflection → (β'.map (φ₀ : E →+* ℂ) * J').PosDef →
      (∀ φ : Φ, φ ≠ φ₀ → (β'.map (φ : E →+* ℂ)).PosDef) →
      ∃ β ∈ 𝓑, ∃ z : GL n E, star (z : Matrix n n E) * β * (z : Matrix n n E) = β')
    (a : ModuliPoint Φ φ₀ n ι) :
    ∃ (β : Matrix n n E) (hβ𝓑 : β ∈ 𝓑) (g : unitarySimilitudesOne E n) (J : Matrix n n ℂ)
      (hJ : J.IsNegReflection) (hβJ : (β.map (φ₀ : E →+* ℂ) * J).PosDef) (z : GL n E),
      IsLevelIso K z a (ofFrame (hx β hβ𝓑) (hβ β hβ𝓑) g hJ hβJ) := by
  obtain ⟨βa, hβa, haJ, hφ⟩ := isSignedFrame_iff.1 a.isSignedFrame
  obtain ⟨β, hβ𝓑, z, rfl⟩ := h𝓑 βa a.frame a.reflection hβa a.isNegReflection haJ hφ
  obtain ⟨g, J, hJ, hβJ, h⟩ := exists_isLevelIso_ofFrame K a (hx β hβ𝓑) (hβ β hβ𝓑) hβa haJ
  exact ⟨β, hβ𝓑, g, J, hJ, hβJ, z, h⟩

/-- **Roadmap §10.2 (a), isomorphic points.** Let the matrices of `𝓑` be pairwise not congruent
(`zᴴ β' z = β` with `β, β' ∈ 𝓑` forces `β = β'`), let `x_β` be a frame for `β ∈ 𝓑`, with `φ(β)`
positive definite at every `φ ≠ φ₀`, and let every element of the level `K` lie in `GU¹`. Then
`(x_β g, J) ≅_K (x_β' g', J')` exactly when `β = β'` and some `u` with `uᴴ β u = β` has
`φ₀(u) J φ₀(u)⁻¹ = J'` and `g'⁻¹ (x_β⁻¹ u x_β) g ∈ K`. -/
theorem exists_isLevelIso_ofFrame_iff_of_mem {K : Subgroup (GL n 𝔸ᶠ[E])}
    (hK : K ≤ unitarySimilitudesOne E n) (hx : ∀ β ∈ 𝓑, IsFrameFor E β (xf β))
    (hβ : ∀ β ∈ 𝓑, ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
    (h𝓑 : ∀ β ∈ 𝓑, ∀ β' ∈ 𝓑, ∀ z : GL n E,
      star (z : Matrix n n E) * β' * (z : Matrix n n E) = β → β = β')
    (hβ𝓑 : β ∈ 𝓑) (hβ'𝓑 : β' ∈ 𝓑) (g g' : unitarySimilitudesOne E n)
    (hJ : J.IsNegReflection) (hJ' : J'.IsNegReflection)
    (hβJ : (β.map (φ₀ : E →+* ℂ) * J).PosDef) (hβJ' : (β'.map (φ₀ : E →+* ℂ) * J').PosDef) :
    (∃ z, IsLevelIso K z (ofFrame (ι := ι) (hx β hβ𝓑) (hβ β hβ𝓑) g hJ hβJ)
        (ofFrame (hx β' hβ'𝓑) (hβ β' hβ'𝓑) g' hJ' hβJ')) ↔
      β = β' ∧ ∃ u ∈ unitaryGroupOf β,
        ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) u) • J = J' ∧
        (g' : GL n 𝔸ᶠ[E])⁻¹ * ((xf β)⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) u * xf β) *
          g ∈ K := by
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨hz, hJJ', hk⟩ := (isLevelIso_ofFrame_iff hK _ _ _ _ g g' hJ hJ' hβJ hβJ').1 h
    obtain rfl := h𝓑 β hβ𝓑 β' hβ'𝓑 z (by rwa [star_eq_conjTranspose])
    exact ⟨rfl, z, mem_unitaryGroupOf_iff.2 (by rwa [star_eq_conjTranspose]), hJJ', hk⟩
  · rintro ⟨rfl, u, hu, hJJ', hk⟩
    exact ⟨u, (isLevelIso_ofFrame_iff hK _ _ _ _ g g' hJ hJ' hβJ hβJ').2
      ⟨by rw [← star_eq_conjTranspose]; exact mem_unitaryGroupOf_iff.1 hu, hJJ', hk⟩⟩

end ModuliPoint

end TauCeti

