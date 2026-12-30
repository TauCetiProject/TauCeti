/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.LeftAction
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.PosDef
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint.FrameMatrix

/-!
# Moduli points from frames of representative matrices

Let `E` be a CM field with finite adeles `𝔸_f`, `Φ` a CM type of `E` with base embedding `φ₀`,
and `n` a finite index set. Let `GU¹ ⊆ GL_n(𝔸_f)` be the subgroup of the `g` with
`g* g ∈ Ô_ℚ^×·1`, the frames for `1` (`TauCeti.unitarySimilitudesOne`). Let `x_β` be a frame for
`β ∈ Mₙ(E)` with `φ(β)` positive definite for `φ ∈ Φ` other than `φ₀`. For `g ∈ GU¹` and a
negative reflection `J` with `φ₀(β) J` positive definite, `(x_β g, J)` is a moduli point without
marked vectors (`TauCeti.ModuliPoint.ofFrame`; the marked vectors are `0`).

Let `𝓑` be a set of representatives, for `β ~ zᴴ β z` with `z ∈ GL_n(E)`, of the matrices that
have a signed frame with a negative reflection, and `K ⊆ GU¹` a level. For `β ∈ 𝓑` let `X_β` be
the set of negative reflections `J` with `φ₀(β) J` positive definite.

* Every moduli point without marked vectors is isomorphic at level `K` to some `(x_β g, J)`
  with `β ∈ 𝓑`: if its frame is a frame for `zᴴ β z`, then `z` moves it to `(x_β g, J)` with
  `g = x_β⁻¹ z x ∈ GU¹`.
* `(x_β g, J) ≅_K (x_β' g', J')` exactly when `β = β'` and some `u` in the unitary group
  `U_β = {u ∈ GL_n(E) : uᴴ β u = β}` has `φ₀(u) J φ₀(u)⁻¹ = J'` and `g'⁻¹ (x_β⁻¹ u x_β) g ∈ K`,
  that is `(J', g' K) = u · (J, g K)` for the action
  `u · (J, g K) = (φ₀(u) J φ₀(u)⁻¹, x_β⁻¹ u x_β g K)` of `U_β` on `X_β × GU¹/K`, where
  `x_β⁻¹ u x_β ∈ GU¹` for `u ∈ U_β` (`TauCeti.IsFrameFor.inv_mul_map_mul`).

So `(J, g K) ↦ (x_β g, J)` induces a bijection from `⊔_{β ∈ 𝓑} U_β \ (X_β × GU¹/K)` onto the
moduli points without marked vectors modulo isomorphism at level `K`.

## Main definitions

* `TauCeti.ModuliPoint.ofFrame`: the moduli point `(x_β g, J)` with marked vectors `0`.
* `TauCeti.ModuliPoint.FrameReflection`, `TauCeti.ModuliPoint.LevelCosets`: the factors of
  `X_β × GU¹/K`.
* `TauCeti.ModuliPoint.frameMulAction`, `TauCeti.ModuliPoint.FrameOrbitQuotient`: the action
  of `U_β` on these factors and its orbit quotient.

## Main results

* `TauCeti.ModuliPoint.isLevelIso_ofFrame_iff`: `z : (x_β g, J) ≅_K (x_β' g', J')` exactly when
  `zᴴ β' z = β`, `φ₀(z) J φ₀(z)⁻¹ = J'` and `g'⁻¹ (x_β'⁻¹ z x_β) g ∈ K`.
* `TauCeti.ModuliPoint.exists_isLevelIso_ofFrame`: a moduli point whose frame is a frame for
  `zᴴ β z` is isomorphic through `z` to some `(x_β g, J)`.
* `TauCeti.ModuliPoint.exists_mem_isLevelIso_ofFrame`,
  `TauCeti.ModuliPoint.exists_isLevelIso_ofFrame_iff_of_mem`: the comparison for a set `𝓑` of
  representatives.
* `TauCeti.ModuliPoint.frameOrbitRel_mk_iff`: the frame orbit criterion on representatives.
* `TauCeti.ModuliPoint.equivLevelIsoQuotOfFrame`: the induced bijection of quotient types.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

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
  isSignedFrame :=
    isSignedFrame_iff.2 ⟨β, hx.mul (mem_unitarySimilitudesOne_iff.1 g.property), hβJ, hβ⟩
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
    (by rw [ofFrame_frame]; exact hx.mul (mem_unitarySimilitudesOne_iff.1 g.property))
    (by rwa [ofFrame_reflection])
    (by rw [ofFrame_frame]; exact hx'.mul (mem_unitarySimilitudesOne_iff.1 g'.property))
    (by rwa [ofFrame_reflection]), h⟩, fun h ↦ h.2⟩

/-- **A moduli point whose frame is a frame for `zᴴ β z` is isomorphic through `z` to some
`(x g, J)`.** Let `x` be a frame for `β` with `φ(β)` positive definite at every `φ ≠ φ₀`, and let
the frame of a moduli point `a` without marked vectors be a frame for `zᴴ β z` with
`φ₀(zᴴ β z) J_a` positive definite. Then, at every level, `z` is an isomorphism from `a` to
`(x g, J)` with `g = x⁻¹ z x_a ∈ GU¹` and `J = φ₀(z) J_a φ₀(z)⁻¹`. -/
theorem exists_isLevelIso_ofFrame [IsEmpty ι] (K : Subgroup (GL n 𝔸ᶠ[E]))
    (a : ModuliPoint Φ φ₀ n ι) (hx : IsFrameFor E β x)
    (hβ : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef) {z : GL n E}
    (ha : IsFrameFor E (star (z : Matrix n n E) * β * (z : Matrix n n E)) a.frame)
    (haJ : ((star (z : Matrix n n E) * β * (z : Matrix n n E)).map (φ₀ : E →+* ℂ) *
      a.reflection).PosDef) :
    ∃ (g : unitarySimilitudesOne E n) (J : Matrix n n ℂ) (hJ : J.IsNegReflection)
      (hβJ : (β.map (φ₀ : E →+* ℂ) * J).PosDef), IsLevelIso K z a (ofFrame hx hβ g hJ hβJ) := by
  -- `φ₀(zᴴ β z) J_a = φ₀(z)ᴴ (φ₀(β) J) φ₀(z)` with `J = φ₀(z) J_a φ₀(z)⁻¹`
  have hβJ : (β.map (φ₀ : E →+* ℂ) * (z • a).reflection).PosDef := by
    rw [star_eq_conjTranspose, map_conjTranspose_mul_mul_mul_eq (smul_reflection z a).symm] at haJ
    exact (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z).isUnit.posDef_star_left_conjugate_iff.1
      (by simpa [star_eq_conjTranspose] using haJ)
  let g : unitarySimilitudesOne E n :=
    ⟨x⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame),
      mem_unitarySimilitudesOne_iff.2 (hx.inv_mul_map_mul ha)⟩
  refine ⟨g, _, (z • a).isNegReflection, hβJ, ?_⟩
  rw [← eq_ofFrame (z • a) hx hβ g (by simp [g]) hβJ]
  exact isLevelIso_smul K z a

variable {𝓑 : Set (Matrix n n E)} {xf : Matrix n n E → GL n 𝔸ᶠ[E]}

/-- **Every moduli point without marked vectors is isomorphic to some `(x_β g, J)`.** Let `𝓑` be a
set of matrices such that every matrix `β'` with a signed frame `(x', J')`, `J'` a negative
reflection, is `zᴴ β z` for some `β ∈ 𝓑` and `z ∈ GL_n(E)`, and let `x_β` be a frame for `β ∈ 𝓑`,
with `φ(β)` positive definite at every `φ ≠ φ₀`. Then every moduli point without marked vectors is
isomorphic at level `K` to some `(x_β g, J)` with `β ∈ 𝓑`. -/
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

/-- **Isomorphisms between points `(x_β g, J)` with `β ∈ 𝓑`.** Let the matrices of `𝓑` be pairwise
not congruent (`zᴴ β' z = β` with `β, β' ∈ 𝓑` forces `β = β'`), let `x_β` be a frame for `β ∈ 𝓑`,
with `φ(β)` positive definite at every `φ ≠ φ₀`, and let every element of the level `K` lie in
`GU¹`. Then `(x_β g, J) ≅_K (x_β' g', J')` exactly when `β = β'` and some `u` with `uᴴ β u = β` has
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

/-- The space `X_β` of negative reflections `J` for which `φ(β) J` is positive definite. -/
abbrev FrameReflection (φ : E →+* ℂ) (β : Matrix n n E) :=
  {J : Matrix n n ℂ // J.IsNegReflection ∧ (β.map φ * J).PosDef}

/-- The left cosets `gK` of the level restricted to `GU¹`. -/
abbrev LevelCosets (K : Subgroup (GL n 𝔸ᶠ[E])) :=
  unitarySimilitudesOne E n ⧸ K.subgroupOf (unitarySimilitudesOne E n)

private def frameReflectionConj (φ : E →+* ℂ) (u : unitaryGroupOf β)
    (J : FrameReflection φ β) : FrameReflection φ β :=
  ⟨ConjAct.toConjAct (GeneralLinearGroup.map φ u.val) • J.val, by
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
    exact J.property.1.conj _, by
    have h := map_conjTranspose_mul_mul_mul_eq (φ := φ) (y := u.val) (J := J.val) rfl β
    simp only [← star_eq_conjTranspose, mem_unitaryGroupOf_iff.1 u.property] at h
    apply (GeneralLinearGroup.map φ u.val).isUnit.posDef_star_left_conjugate_iff.1
    rw [GeneralLinearGroup.val_map_apply, ← h]
    exact J.property.2⟩

/-- The action of `U(β)` on `X_β × GU¹/K`. It conjugates the reflection at `φ` and multiplies
the coset on the left through the frame homomorphism associated to `hx`. -/
@[instance_reducible]
def frameMulAction (φ : E →+* ℂ) (K : Subgroup (GL n 𝔸ᶠ[E])) (hx : IsFrameFor E β x) :
    MulAction (unitaryGroupOf β) (FrameReflection φ β × LevelCosets K) where
  smul u p := (frameReflectionConj φ u p.1, hx.unitarySimilitudesOneHom u • p.2)
  one_smul p := by
    -- Reduce the in-progress action's projections to the two coordinate expressions.
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (frameReflectionConj φ 1 p.1).val = p.1.val
      simp [frameReflectionConj]
    · change hx.unitarySimilitudesOneHom 1 • p.2 = p.2
      simp
  mul_smul u v p := by
    -- Reduce the in-progress action's projections before using the two action laws.
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (frameReflectionConj φ (u * v) p.1).val =
        (frameReflectionConj φ u (frameReflectionConj φ v p.1)).val
      simp [frameReflectionConj, mul_smul]
    · change hx.unitarySimilitudesOneHom (u * v) • p.2 =
        hx.unitarySimilitudesOneHom u • (hx.unitarySimilitudesOneHom v • p.2)
      simp [mul_smul]

/-- The first coordinate of the frame action is conjugation on the reflection. -/
theorem frameMulAction_smul_fst (φ : E →+* ℂ) (K : Subgroup (GL n 𝔸ᶠ[E]))
    (hx : IsFrameFor E β x) (u : unitaryGroupOf β) (p : FrameReflection φ β × LevelCosets K) :
    (@SMul.smul _ _ (frameMulAction φ K hx).toSMul u p).1.val =
      ConjAct.toConjAct (GeneralLinearGroup.map φ u.val) • p.1.val :=
  (rfl)

/-- The frame action multiplies the second coordinate on the left by the frame conjugate. -/
theorem frameMulAction_smul_snd (φ : E →+* ℂ) (K : Subgroup (GL n 𝔸ᶠ[E]))
    (hx : IsFrameFor E β x) (u : unitaryGroupOf β) (p : FrameReflection φ β × LevelCosets K) :
    (@SMul.smul _ _ (frameMulAction φ K hx).toSMul u p).2 = hx.unitarySimilitudesOneHom u • p.2 :=
  (rfl)

/-- The orbit setoid of the frame action on `X_β × GU¹/K`. -/
abbrev frameOrbitRel (φ : E →+* ℂ) (K : Subgroup (GL n 𝔸ᶠ[E])) (hx : IsFrameFor E β x) :=
  @MulAction.orbitRel (unitaryGroupOf β) (FrameReflection φ β × LevelCosets K) _
    (frameMulAction φ K hx)

/-- The orbit quotient `U(β) ∖ (X_β × GU¹/K)` for the chosen frame of `β`. -/
abbrev FrameOrbitQuotient (φ : E →+* ℂ) (K : Subgroup (GL n 𝔸ᶠ[E])) (hx : IsFrameFor E β x) :=
  Quotient (frameOrbitRel φ K hx)

/-- Two reflection and coset representatives are in the same frame orbit exactly when a
rational unitary element conjugates their reflections and carries the first coset to the second. -/
theorem frameOrbitRel_mk_iff (φ : E →+* ℂ) (K : Subgroup (GL n 𝔸ᶠ[E]))
    (hx : IsFrameFor E β x) (J J' : FrameReflection φ β) (g g' : unitarySimilitudesOne E n) :
    frameOrbitRel φ K hx (J, QuotientGroup.mk g) (J', QuotientGroup.mk g') ↔
      ∃ u ∈ unitaryGroupOf β,
        ConjAct.toConjAct (GeneralLinearGroup.map φ u) • J.val = J'.val ∧
        g'.val⁻¹ * (x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) u * x) * g.val ∈ K := by
  let : MulAction (unitaryGroupOf β) (FrameReflection φ β × LevelCosets K) :=
    frameMulAction φ K hx
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]
  have coset_eq (v : unitarySimilitudesOne E n) :
      v • (QuotientGroup.mk g : LevelCosets K) = QuotientGroup.mk g' ↔
        g'.val⁻¹ * v.val * g.val ∈ K := by
    rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq]
    simp only [smul_eq_mul, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
  have smul_iff (u : unitaryGroupOf β) :
      u • (J, (QuotientGroup.mk g : LevelCosets K)) = (J', QuotientGroup.mk g') ↔
        ConjAct.toConjAct (GeneralLinearGroup.map φ u.val) • J.val = J'.val ∧
        g'.val⁻¹ * (x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) u.val * x) * g.val ∈ K := by
    have fst_eq : (u • (J, (QuotientGroup.mk g : LevelCosets K))).1.val =
        ConjAct.toConjAct (GeneralLinearGroup.map φ u.val) • J.val :=
      frameMulAction_smul_fst φ K hx u (J, QuotientGroup.mk g)
    have snd_eq : (u • (J, (QuotientGroup.mk g : LevelCosets K))).2 =
        hx.unitarySimilitudesOneHom u • (QuotientGroup.mk g : LevelCosets K) :=
      frameMulAction_smul_snd φ K hx u (J, QuotientGroup.mk g)
    rw [Prod.ext_iff, Subtype.ext_iff, fst_eq, snd_eq, coset_eq,
      IsFrameFor.coe_unitarySimilitudesOneHom]
  simp only [smul_iff]
  exact ⟨fun ⟨u, h⟩ ↦ ⟨u.val, u.property, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, h⟩⟩

section DoubleQuotient

variable [IsEmpty ι] {K : Subgroup (GL n 𝔸ᶠ[E])}
  (hK : K ≤ unitarySimilitudesOne E n) (hx : ∀ β ∈ 𝓑, IsFrameFor E β (xf β))
  (hβ : ∀ β ∈ 𝓑, ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
  (hcover : ∀ (β' : Matrix n n E) (x' : GL n 𝔸ᶠ[E]) (J' : Matrix n n ℂ),
    IsFrameFor E β' x' → J'.IsNegReflection → (β'.map (φ₀ : E →+* ℂ) * J').PosDef →
    (∀ φ : Φ, φ ≠ φ₀ → (β'.map (φ : E →+* ℂ)).PosDef) →
    ∃ β ∈ 𝓑, ∃ z : GL n E, star (z : Matrix n n E) * β * (z : Matrix n n E) = β')
  (hunique : ∀ β ∈ 𝓑, ∀ β' ∈ 𝓑, ∀ z : GL n E,
    star (z : Matrix n n E) * β' * (z : Matrix n n E) = β → β = β')

local notation "GU₁" => unitarySimilitudesOne E n
local notation "LevelClasses" => UnmarkedLevelIsoQuotient (Φ := Φ) (φ₀ := φ₀) (ι := ι) K

include hK in
private theorem mk_ofFrame_eq_of_coset_eq (β : 𝓑)
    (J : FrameReflection (φ₀ : E →+* ℂ) β.val) {g g' : GU₁}
    (hh : (QuotientGroup.mk g' : LevelCosets K) = QuotientGroup.mk g) :
    (Quotient.mk _ (ofFrame (hx β β.property) (hβ β β.property) g J.property.1 J.property.2) :
      LevelClasses) =
      Quotient.mk _ (ofFrame (hx β β.property) (hβ β β.property) g' J.property.1 J.property.2) := by
  have hmem : g'.val⁻¹ * g.val ∈ K := by
    simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using
      QuotientGroup.eq.1 hh
  apply Quotient.sound
  refine ⟨1, (isLevelIso_ofFrame_iff hK _ _ _ _ g g' J.property.1 J.property.1
    J.property.2 J.property.2).2 ?_⟩
  simp [hmem]

private def ofFrameCoset (β : 𝓑)
    (p : FrameReflection (φ₀ : E →+* ℂ) β.val × LevelCosets K) : ModuliPoint Φ φ₀ n ι :=
  ofFrame (hx β β.property) (hβ β β.property) p.2.out p.1.property.1 p.1.property.2

omit [IsEmpty ι] in
include hK hunique in
private theorem exists_isLevelIso_ofFrameCoset_iff (β β' : 𝓑)
    (p : FrameReflection (φ₀ : E →+* ℂ) β.val × LevelCosets K)
    (q : FrameReflection (φ₀ : E →+* ℂ) β'.val × LevelCosets K) :
    (∃ z, IsLevelIso K z (ofFrameCoset hx hβ β p) (ofFrameCoset (ι := ι) hx hβ β' q)) ↔
      β.val = β'.val ∧ ∃ u ∈ unitaryGroupOf β.val,
        ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) u) • p.1.val = q.1.val ∧
        q.2.out.val⁻¹ * ((xf β)⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) u * xf β) *
          p.2.out.val ∈ K := by
  simpa only [ofFrameCoset] using
    exists_isLevelIso_ofFrame_iff_of_mem (ι := ι) hK hx hβ hunique β.property β'.property
      p.2.out q.2.out p.1.property.1 q.1.property.1 p.1.property.2 q.1.property.2

omit [IsEmpty ι] in
include hK hunique in
private theorem frameOrbitRel_iff_exists_isLevelIso (β : 𝓑)
    (p q : FrameReflection (φ₀ : E →+* ℂ) β.val × LevelCosets K) :
    frameOrbitRel (φ₀ : E →+* ℂ) K (hx β β.property) p q ↔
      ∃ z, IsLevelIso K z (ofFrameCoset hx hβ β p) (ofFrameCoset (ι := ι) hx hβ β q) := by
  rw [exists_isLevelIso_ofFrameCoset_iff hK hx hβ hunique, eq_self_iff_true, true_and]
  simpa only [QuotientGroup.out_eq'] using
    frameOrbitRel_mk_iff (φ₀ : E →+* ℂ) K (hx β β.property) p.1 q.1 p.2.out q.2.out

private def frameOrbitToLevelClass
    (z : Σ β : 𝓑, FrameOrbitQuotient (φ₀ : E →+* ℂ) K (hx β β.property)) : LevelClasses :=
  Quotient.lift (fun p ↦ Quotient.mk _ (ofFrameCoset hx hβ z.1 p))
    (fun p q h ↦
      Quotient.sound ((frameOrbitRel_iff_exists_isLevelIso hK hx hβ hunique z.1 p q).1 h))
    z.2

private theorem frameOrbitToLevelClass_mk (β : 𝓑)
    (p : FrameReflection (φ₀ : E →+* ℂ) β.val × LevelCosets K) :
    frameOrbitToLevelClass (ι := ι) hK hx hβ hunique ⟨β, Quotient.mk _ p⟩ =
      Quotient.mk _ (ofFrameCoset hx hβ β p) :=
  (rfl)

include hcover in
private theorem frameOrbitToLevelClass_bijective :
    Function.Bijective (frameOrbitToLevelClass (ι := ι) hK hx hβ hunique) := by
  constructor
  · rintro ⟨β, a⟩ ⟨β', b⟩ hab
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Quotient.mk_surjective b
    simp only [frameOrbitToLevelClass_mk] at hab
    have heq : β = β' := Subtype.ext
      ((exists_isLevelIso_ofFrameCoset_iff hK hx hβ hunique β β' p q).1 (Quotient.exact hab)).1
    subst β'
    exact congrArg (Sigma.mk β)
      (Quotient.sound ((frameOrbitRel_iff_exists_isLevelIso hK hx hβ hunique β p q).2
        (Quotient.exact hab)))
  · intro a
    obtain ⟨A, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨β, hm, g, J, hJ, hβJ, z, hz⟩ := exists_mem_isLevelIso_ofFrame K hx hβ hcover A
    refine ⟨⟨⟨β, hm⟩, Quotient.mk _ (⟨J, hJ, hβJ⟩, QuotientGroup.mk g)⟩, ?_⟩
    rw [frameOrbitToLevelClass_mk, ofFrameCoset]
    refine (mk_ofFrame_eq_of_coset_eq hK hx hβ ⟨β, hm⟩ ⟨J, hJ, hβJ⟩
      (QuotientGroup.out_eq' (QuotientGroup.mk g)).symm).trans ?_
    symm
    exact Quotient.sound ⟨z, hz⟩

/-- For `K ⊆ GU¹` and a set `𝓑` of representatives of congruence classes of signed-frame forms,
with chosen frames and positivity at places other than `φ₀`, the disjoint union of the orbit
quotients of `X_β × GU¹/K` is equivalent to unmarked level-isomorphism classes. -/
def equivLevelIsoQuotOfFrame :
    (Σ β : 𝓑, FrameOrbitQuotient (φ₀ : E →+* ℂ) K (hx β β.property)) ≃
      UnmarkedLevelIsoQuotient (Φ := Φ) (φ₀ := φ₀) (ι := ι) K :=
  Equiv.ofBijective (frameOrbitToLevelClass hK hx hβ hunique)
    (frameOrbitToLevelClass_bijective hK hx hβ hcover hunique)

/-- The orbit of `(J, gK)` at `β` maps to the unmarked level class of `(x_β g, J)`. -/
@[simp]
theorem equivLevelIsoQuotOfFrame_apply_mk (β : 𝓑) (J : FrameReflection (φ₀ : E →+* ℂ) β.val)
    (g : unitarySimilitudesOne E n) :
    equivLevelIsoQuotOfFrame (ι := ι) hK hx hβ hcover hunique
      ⟨β, Quotient.mk (frameOrbitRel (φ₀ : E →+* ℂ) K (hx β β.property))
        (J, QuotientGroup.mk g)⟩ =
      Quotient.mk (unmarkedLevelIsoSetoid K)
        (ofFrame (hx β β.property) (hβ β β.property) g J.property.1 J.property.2) := by
  rw [equivLevelIsoQuotOfFrame, Equiv.ofBijective_apply, frameOrbitToLevelClass_mk, ofFrameCoset]
  exact mk_ofFrame_eq_of_coset_eq hK hx hβ β J (QuotientGroup.out_eq' (QuotientGroup.mk g)).symm

end DoubleQuotient

end ModuliPoint

end TauCeti
