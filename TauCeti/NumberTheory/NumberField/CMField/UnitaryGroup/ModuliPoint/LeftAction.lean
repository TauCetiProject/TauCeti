/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint

/-!
# The rational change of basis of moduli points

Let `E` be a CM field with finite adeles `𝔸_f`, `Φ` a CM type of `E` with base embedding `φ₀`,
and `n` a finite index set. `GL_n(E)` acts on the left on the moduli points
(`TauCeti.ModuliPoint`): `z • (x, J, P) = (z x, φ₀(z) J φ₀(z)⁻¹, (z P_i)_i)`. For every level `K`,
`z'` is an isomorphism `z • a ≅_K b` (`TauCeti.ModuliPoint.IsLevelIso`) exactly when `z' z` is an
isomorphism `a ≅_K b`; in particular `z` is an isomorphism `a ≅_K z • a`.

This is the first step of the comparison of moduli points up to isomorphism with double cosets of
unitary groups: fix a frame `x_β` for `β ∈ Mₙ(E)` (`TauCeti.IsFrameFor`). If the frame of `a` is
a frame for `zᴴ β z`, then `z • a` has the frame `x_β g` with `g` a frame for `1`
(`TauCeti.IsFrameFor.inv_mul_map_mul`). In particular, a `z` with `zᴴ β z = β` moves a moduli
point with frame `x_β g` to one with frame `x_β (x_β⁻¹ z x_β g)`, where `x_β⁻¹ z x_β` is a frame
for `1`.

## Main definitions

* `TauCeti.ModuliPoint.instMulAction`: the left action of `GL_n(E)`.

## Main results

* `TauCeti.ModuliPoint.smul_act`: the left action commutes with the right action
  `TauCeti.ModuliPoint.act`.
* `TauCeti.ModuliPoint.isLevelIso_smul_iff`: `z'` is an isomorphism `z • a ≅_K b` exactly when
  `z' z` is an isomorphism `a ≅_K b`.
* `TauCeti.ModuliPoint.isLevelIso_smul`: `z` is an isomorphism `a ≅_K z • a` at every level.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.ModuliPoint

universe u v

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type v} [Fintype n] [DecidableEq n] {ι : Type*}

/-- The left action of `z ∈ GL_n(E)` on moduli points:
`z • (x, J, P) = (z x, φ₀(z) J φ₀(z)⁻¹, (z P_i)_i)`. -/
instance instSMul : SMul (GL n E) (ModuliPoint Φ φ₀ n ι) where
  smul z a :=
    { frame := GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame
      reflection := ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • a.reflection
      markedPoint i := Φ.matrixAction z (a.markedPoint i)
      isSignedFrame := a.isSignedFrame.map_mul z
      isNegReflection := by
        rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
        exact a.isNegReflection.conj _ }

@[simp]
theorem smul_frame (z : GL n E) (a : ModuliPoint Φ φ₀ n ι) :
    (z • a).frame = GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * a.frame :=
  (rfl)

@[simp]
theorem smul_reflection (z : GL n E) (a : ModuliPoint Φ φ₀ n ι) :
    (z • a).reflection =
      ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • a.reflection :=
  (rfl)

@[simp]
theorem smul_markedPoint (z : GL n E) (a : ModuliPoint Φ φ₀ n ι) (i : ι) :
    (z • a).markedPoint i = Φ.matrixAction z (a.markedPoint i) :=
  (rfl)

/-- The left action of `GL_n(E)` on moduli points is a group action. -/
instance instMulAction : MulAction (GL n E) (ModuliPoint Φ φ₀ n ι) where
  one_smul a := by
    ext : 1
    · simp
    · simp
    · funext i
      simp [CMType.matrixAction_one]
  mul_smul z z' a := by
    ext : 1
    · simp [mul_assoc]
    · simp [mul_smul]
    · funext i
      simp [CMType.matrixAction_mul_apply]

/-- The left action of `GL_n(E)` commutes with the right action `ModuliPoint.act`:
`z • (a·(g, α)) = (z • a)·(g, α)`. -/
theorem smul_act (z : GL n E) (a : ModuliPoint Φ φ₀ n ι) (g : unitarySimilitudesPlus E n)
    (α : ι → 𝓞 E) : z • a.act g α = (z • a).act g α := by
  ext : 1
  · simp [mul_assoc]
  · simp
  · funext i
    simp only [smul_markedPoint, act_markedPoint, ← CMType.matrixAction_mul_apply]
    rw [(scalar_commute _ (Commute.all _) (z : Matrix n n E)).eq]

variable (K : Subgroup (GL n 𝔸ᶠ[E]))

/-- **Isomorphisms from a moved point**: `z'` is an isomorphism `z • a ≅_K b` exactly when
`z' z` is an isomorphism `a ≅_K b`. -/
theorem isLevelIso_smul_iff {z z' : GL n E} {a b : ModuliPoint Φ φ₀ n ι} :
    IsLevelIso K z' (z • a) b ↔ IsLevelIso K (z' * z) a b := by
  simp only [isLevelIso_iff, smul_frame, smul_reflection, smul_markedPoint, map_mul, mul_smul,
    Units.val_mul, CMType.matrixAction_mul_apply, mul_assoc]

/-- **A rational change of basis is an isomorphism**: at every level `K`, `z ∈ GL_n(E)` is an
isomorphism `a ≅_K z • a`. -/
theorem isLevelIso_smul (z : GL n E) (a : ModuliPoint Φ φ₀ n ι) : IsLevelIso K z a (z • a) := by
  simpa only [one_mul] using (isLevelIso_smul_iff K).1 (IsLevelIso.refl K (z • a))

end TauCeti.ModuliPoint
