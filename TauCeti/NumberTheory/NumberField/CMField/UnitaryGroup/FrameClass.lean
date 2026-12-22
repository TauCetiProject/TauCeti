/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Classes of adelic frames with a rational matrix

Let `E` be a CM field with finite adele ring `𝔸_f`, and `G_f = U(1_n)(𝔸_f)` the finite adelic
unitary group. Hermitian spaces `V = (J, x)` with an adelic frame have different rational unitary
groups `U(J)`, so conjugacy classes in these groups cannot be compared directly. This file gives
them a common index set. The group `GL_n(E)` acts on pairs `(x G_f, y)`, with `x ∈ GL_n(𝔸_f)` and
`y ∈ GL_n(E)`, by `z • (x G_f, y) = (z x G_f, z y z⁻¹)`, and `TauCeti.FrameClass E ι` is the set of
orbits.

A rational point `γ ∈ U(J)` of `V` has the class of `(x_f, γ)`, for `x_f` the finite component of
the frame. The classes of `γ ∈ U(J)` and `γ' ∈ U(J')` agree exactly when some rational isometry
from `J'` to `J` carries `γ'` to `γ`. In particular two rational points of one space have the same
class exactly when they are conjugate in `U(J)`, so the conjugacy classes of `U(J)` embed in
`FrameClass E ι`.

## Main definitions

* `TauCeti.FrameClass E ι`: the orbits of `GL_n(E)` on the pairs `(x G_f, y)`.
* `TauCeti.FrameClass.mk x y`: the class of `(x G_f, y)`.
* `TauCeti.FrameClass.charpoly`: the characteristic polynomial of `y`, which only depends on the
  class.
* `TauCeti.FramedHermitianSpace.frameClass V γ`: the class of a rational point `γ` of `V`.

## Main results

* `TauCeti.FramedHermitianSpace.inv_frame_mul_map_mul_frame_mem_iff`: `x_f⁻¹ z x'_f` lies in `G_f`
  exactly when `z* J z = J'`.
* `TauCeti.FramedHermitianSpace.frameClass_eq_frameClass_iff`: equality of classes for two spaces.
* `TauCeti.FramedHermitianSpace.frameClass_eq_iff_isConj`: equality of classes in one space is
  conjugacy.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0), file `src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean`, declarations
`New.FrameClass`, `New.frameClass`, `New.frameClass_eq_iff`, `New.Space.mem_U_one_iff_gram_eq` and
`New.Space.frameClass_eq_iff_mem_orbit`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ι : Type*) [Fintype ι]
  [DecidableEq ι]

/-- Two pairs `(x, y)` and `(x', y')` in `GL_n(𝔸_f) × GL_n(E)` are equivalent if some `z ∈ GL_n(E)`
carries the coset `x' G_f` to `x G_f` and conjugates `y'` to `y`. -/
def frameClassSetoid : Setoid (GL ι 𝔸ᶠ[E] × GL ι E) where
  r a b := ∃ z : GL ι E, a.1⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * b.1 ∈
    finiteAdelicUnitaryGroup E ι ∧ z * b.2 * z⁻¹ = a.2
  iseqv.refl a := ⟨1, by simp [one_mem], by simp⟩
  iseqv.symm := by
    rintro a b ⟨z, hz, h⟩
    exact ⟨z⁻¹, by simpa [mul_assoc] using inv_mem hz, by simp [← h, mul_assoc]⟩
  iseqv.trans := by
    rintro a b c ⟨z, hz, h⟩ ⟨z', hz', h'⟩
    exact ⟨z * z', by simpa [mul_assoc] using mul_mem hz hz', by simp [← h, ← h', mul_assoc]⟩

/-- **Classes of adelic frames with a rational matrix**: the orbits of `GL_n(E)` on the pairs
`(x G_f, y)`, with `x ∈ GL_n(𝔸_f)` and `y ∈ GL_n(E)`, for the action
`z • (x G_f, y) = (z x G_f, z y z⁻¹)`. -/
def FrameClass : Type _ :=
  Quotient (frameClassSetoid E ι)

variable {E ι}

namespace FrameClass

/-- The class of the pair `(x G_f, y)`. -/
def mk (x : GL ι 𝔸ᶠ[E]) (y : GL ι E) : FrameClass E ι :=
  Quotient.mk (frameClassSetoid E ι) (x, y)

/-- The classes of `(x, y)` and `(x', y')` agree exactly when some `z ∈ GL_n(E)` carries `x' G_f`
to `x G_f` and conjugates `y'` to `y`. -/
theorem mk_eq_mk_iff {x x' : GL ι 𝔸ᶠ[E]} {y y' : GL ι E} :
    mk x y = mk x' y' ↔ ∃ z : GL ι E, x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x' ∈
      finiteAdelicUnitaryGroup E ι ∧ z * y' * z⁻¹ = y :=
  Quotient.eq

/-- Every class is the class of a pair. -/
@[elab_as_elim]
theorem ind {p : FrameClass E ι → Prop} (h : ∀ x y, p (mk x y)) (c : FrameClass E ι) : p c :=
  Quotient.ind (fun a ↦ h a.1 a.2) c

/-- The class only depends on the coset `x G_f`. -/
theorem mk_mul_of_mem (x : GL ι 𝔸ᶠ[E]) (y : GL ι E) {u : GL ι 𝔸ᶠ[E]}
    (hu : u ∈ finiteAdelicUnitaryGroup E ι) : mk (x * u) y = mk x y :=
  mk_eq_mk_iff.2 ⟨1, by simpa using inv_mem hu, by simp⟩

/-- The class is invariant under the action of `GL_n(E)`. -/
@[simp]
theorem mk_map_mul_conj (z : GL ι E) (x : GL ι 𝔸ᶠ[E]) (y : GL ι E) :
    mk (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x) (z * y * z⁻¹) = mk x y :=
  mk_eq_mk_iff.2 ⟨z, by simp [one_mem], rfl⟩

/-- The characteristic polynomial of the rational matrix of a class. -/
def charpoly : FrameClass E ι → Polynomial E :=
  Quotient.lift (fun a ↦ (a.2 : Matrix ι ι E).charpoly) fun a b ⟨z, _, h⟩ ↦ by
    simp [← h]

/-- The characteristic polynomial of the class of `(x, y)` is that of `y`. -/
@[simp]
theorem charpoly_mk (x : GL ι 𝔸ᶠ[E]) (y : GL ι E) :
    (mk x y).charpoly = (y : Matrix ι ι E).charpoly :=
  (rfl)

end FrameClass

namespace FramedHermitianSpace

variable {s s' : ι → ℤˣ} (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')

/-- **Rational isometries in terms of frames.** Let `x_f` and `x'_f` be the finite frames of
`V = (J, x)` and `V' = (J', x')`. A rational matrix `z` satisfies `z* J z = J'` exactly when
`x_f⁻¹ z x'_f` lies in the finite adelic unitary group `G_f`. -/
theorem inv_frame_mul_map_mul_frame_mem_iff {z : GL ι E} :
    V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * V'.frame.2 ∈
        finiteAdelicUnitaryGroup E ι ↔
      star (z : Matrix ι ι E) * V.gram * z = V'.gram := by
  have h_inj := FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E)
  -- With `u = x_f⁻¹ z x'_f`, `u* u = x'_f* (z* J z) x'_f`, since `(x_f⁻¹)* x_f⁻¹ = J`.
  have h_gram : star (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) =
      V.gram.map (algebraMap E 𝔸ᶠ[E]) := by
    rw [V.star_inv_frame_snd, Units.mul_inv_cancel_right]
  have h_map : (star (z : Matrix ι ι E) * V.gram * z).map (algebraMap E 𝔸ᶠ[E]) =
      star ((z : Matrix ι ι E).map (algebraMap E 𝔸ᶠ[E])) * V.gram.map (algebraMap E 𝔸ᶠ[E]) *
        (z : Matrix ι ι E).map (algebraMap E 𝔸ᶠ[E]) :=
    (conjTranspose_map_mul_mul (f := algebraMap E 𝔸ᶠ[E]) (fun a ↦ algebraMap_star_comm a)
      _ _ _).symm
  have h_star : star ((V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * V'.frame.2 :
      GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *
        (V.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * V'.frame.2 : GL ι 𝔸ᶠ[E]) =
      star (V'.frame.2 : Matrix ι ι 𝔸ᶠ[E]) *
        (star (z : Matrix ι ι E) * V.gram * z).map (algebraMap E 𝔸ᶠ[E]) * V'.frame.2 := by
    rw [h_map, ← h_gram]
    simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, star_mul, mul_assoc]
  rw [finiteAdelicUnitaryGroup, ← unitaryGroupOf_one, mem_unitaryGroupOf_iff, Matrix.mul_one,
    h_star]
  refine ⟨fun h ↦ Matrix.map_injective h_inj ?_, fun h ↦ h ▸ V'.star_mul_gram_mul_snd⟩
  exact V'.frame.2.isUnit.star.mul_left_cancel
    (V'.frame.2.isUnit.mul_right_cancel (h.trans V'.star_mul_gram_mul_snd.symm))

/-- The class of a rational point `γ` of `V = (J, x)`: the class of `(x_f, γ)`, for `x_f` the finite
component of the frame. -/
def frameClass (γ : unitaryGroupOf V.gram) : FrameClass E ι :=
  .mk V.frame.2 γ

/-- Unfolding lemma for `TauCeti.FramedHermitianSpace.frameClass`. -/
theorem frameClass_def (γ : unitaryGroupOf V.gram) :
    V.frameClass γ = .mk V.frame.2 (γ : GL ι E) :=
  (rfl)

/-- The characteristic polynomial of the class of `γ` is that of `γ`. -/
@[simp]
theorem charpoly_frameClass (γ : unitaryGroupOf V.gram) :
    (V.frameClass γ).charpoly = ((γ : GL ι E) : Matrix ι ι E).charpoly := by
  rw [frameClass_def, FrameClass.charpoly_mk]

/-- **Classes of rational points of two spaces.** Rational points `γ` of `V = (J, x)` and `γ'` of
`V' = (J', x')` have the same class exactly when a rational isometry `z` from `J'` to `J`, that is
`z* J z = J'`, carries `γ'` to `γ`. -/
theorem frameClass_eq_frameClass_iff {γ : unitaryGroupOf V.gram} {γ' : unitaryGroupOf V'.gram} :
    V.frameClass γ = V'.frameClass γ' ↔ ∃ z : GL ι E,
      star (z : Matrix ι ι E) * V.gram * z = V'.gram ∧ z * γ' * z⁻¹ = (γ : GL ι E) := by
  simp only [frameClass_def, FrameClass.mk_eq_mk_iff, inv_frame_mul_map_mul_frame_mem_iff]

/-- **Classes in one space are conjugacy classes**: two rational points of `V = (J, x)` have the
same class exactly when they are conjugate in `U(J)`. -/
theorem frameClass_eq_iff_isConj {γ δ : unitaryGroupOf V.gram} :
    V.frameClass γ = V.frameClass δ ↔ IsConj γ δ := by
  rw [frameClass_eq_frameClass_iff, isConj_comm, isConj_iff]
  refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨⟨z, mem_unitaryGroupOf_iff.2 hz⟩, Subtype.ext h⟩,
    fun ⟨z, h⟩ ↦ ⟨z, mem_unitaryGroupOf_iff.1 z.property, congrArg Subtype.val h⟩⟩

end FramedHermitianSpace

end TauCeti
