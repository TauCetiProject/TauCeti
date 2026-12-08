/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.Prym.Basic
import TauCeti.RepresentationTheory.Quotient

/-!
# Deck transformations on algebraic Prym cohomology

The surface group acts on its kernel characters by inverse conjugation. Kernel elements act
trivially, so for a surjective quotient `φ` this descends to an action of its target, the deck
group in the finite-cover case. The compact subspace is invariant. A Prym stabilizer element
conjugates the deck action through the corresponding inner automorphism of the target; this is
the compatibility used to preserve deck-isotypic components.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Notation 7.1.1 and §7.2.
-/

public section

namespace TauCeti.SurfaceGroup.Orientable

variable {g n : ℕ} {H : Type*} [Group H] (φ : Orientable g n →* H)

/-- Inner automorphisms, bundled as elements of the Prym stabilizer. -/
def prymInner : Orientable g n →* prymStabilizer φ where
  toFun x := ⟨⟨MulAut.conj x, range_conj_le_pureMappingClassAut ⟨x, rfl⟩⟩,
    conj_mem_prymStabilizer φ x⟩
  map_one' := by apply Subtype.ext; apply Subtype.ext; exact map_one MulAut.conj
  map_mul' x y := by apply Subtype.ext; apply Subtype.ext; exact map_mul MulAut.conj x y

/-- The underlying surface-group automorphism of `prymInner φ x` is conjugation by `x`. -/
@[simp]
theorem coe_prymInner (x : Orientable g n) :
    ((prymInner φ x).val : MulAut (Orientable g n)) = MulAut.conj x := (rfl)

/-- The kernel action of an inner automorphism is conjugation on the normal subgroup. -/
@[simp]
theorem prymKernelAut_prymInner (x : Orientable g n) :
    prymKernelAut φ (prymInner φ x) = MulAut.conjNormal x := by
  ext y
  simp

/-- Conjugating an inner automorphism by a stabilizer element transports its conjugating element. -/
theorem mul_prymInner (γ : prymStabilizer φ) (x : Orientable g n) :
    γ * prymInner φ x = prymInner φ (γ.val.val x) * γ := by
  apply Subtype.ext
  apply Subtype.ext
  ext y
  simp [MulAut.conj_apply, map_mul, map_inv, mul_assoc]

variable (R : Type*) [Semiring R]

/-- The conjugation representation of the surface group on its kernel characters. -/
def prymConjugationRepresentation : Representation R (Orientable g n) (prymCohomology φ R) :=
  (prymCohomologyRepresentation φ R).comp (prymInner φ)

/-- The conjugation action on cohomology is inverse pullback: `x · f` evaluates at `x⁻¹ k x`. -/
@[simp]
theorem prymConjugationRepresentation_apply (x : Orientable g n) (f : prymCohomology φ R)
    (k : Additive φ.ker) :
    prymConjugationRepresentation φ R x f k =
      f (Additive.ofMul (MulAut.conjNormal x⁻¹ k.toMul)) := by
  simp only [prymConjugationRepresentation, MonoidHom.comp_apply,
    prymCohomologyRepresentation_apply, ← map_inv (prymInner φ), prymKernelAut_prymInner]

/-- Kernel elements act trivially on kernel characters, since characters have abelian target. -/
instance : Representation.IsTrivial ((prymConjugationRepresentation φ R).comp φ.ker.subtype) where
  out x := by
    apply LinearMap.ext
    intro f
    apply AddMonoidHom.ext
    intro k
    have hk : MulAut.conjNormal (x : Orientable g n)⁻¹ k.toMul = x⁻¹ * k.toMul * x := by
      apply Subtype.ext
      simp
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply,
      prymConjugationRepresentation_apply, hk]
    have hc : IsConj (x⁻¹ * k.toMul * x) k.toMul :=
      (isConj_iff.mpr ⟨x⁻¹, by simp⟩).symm
    exact congrArg Multiplicative.toAdd
      (isConj_iff_eq.mp (f.toMultiplicativeRight.map_isConj hc))

/-- The deck representation of a surjective surface-group quotient. No finiteness of the target
is needed for the algebraic action. -/
noncomputable def prymDeckRepresentation (hφ : Function.Surjective φ) :
    Representation R H (prymCohomology φ R) :=
  (prymConjugationRepresentation φ R).ofSurjective φ hφ

/-- Evaluation on the image of a surface-group element recovers its conjugation action. -/
@[simp]
theorem prymDeckRepresentation_apply_image (hφ : Function.Surjective φ) (x : Orientable g n) :
    prymDeckRepresentation φ R hφ (φ x) = prymConjugationRepresentation φ R x :=
  Representation.ofSurjective_apply _ φ hφ x

/-- The deck action preserves compact cohomology. -/
theorem prymDeckRepresentation_mem_compact (hφ : Function.Surjective φ)
    {f : prymCohomology φ R} (hf : f ∈ compactPrymCohomology φ R) (h : H) :
    prymDeckRepresentation φ R hφ h f ∈ compactPrymCohomology φ R := by
  obtain ⟨x, rfl⟩ := hφ h
  rw [prymDeckRepresentation_apply_image]
  exact prymCohomologyRepresentation_mem_compact φ R hf (prymInner φ x)

/-- The deck representation restricted to compact cohomology. -/
noncomputable def compactPrymDeckRepresentation (hφ : Function.Surjective φ) :
    Representation R H (compactPrymCohomology φ R) :=
  (prymDeckRepresentation φ R hφ).subrepresentation (compactPrymCohomology φ R)
    (fun h _ hf ↦ prymDeckRepresentation_mem_compact φ R hφ hf h)

/-- The compact deck representation is the restriction of the action on all kernel characters. -/
@[simp]
theorem coe_compactPrymDeckRepresentation (hφ : Function.Surjective φ) (h : H)
    (f : compactPrymCohomology φ R) :
    (compactPrymDeckRepresentation φ R hφ h f : prymCohomology φ R) =
      prymDeckRepresentation φ R hφ h f := (rfl)

/-- The stabilizer action transports conjugation by `x` to conjugation by `γ x`. -/
theorem prymCohomologyRepresentation_mul_conjugation (γ : prymStabilizer φ)
    (x : Orientable g n) :
    prymCohomologyRepresentation φ R γ * prymConjugationRepresentation φ R x =
      prymConjugationRepresentation φ R (γ.val.val x) * prymCohomologyRepresentation φ R γ := by
  simp only [prymConjugationRepresentation, MonoidHom.comp_apply, ← map_mul, mul_prymInner]

/-- If `φ ∘ γ = conj h ∘ φ`, the stabilizer action conjugates deck transformations by `h`.
This expresses normalization of the deck action, rather than commutation with it. -/
theorem prymCohomologyRepresentation_mul_deck (hφ : Function.Surjective φ)
    (γ : prymStabilizer φ) (h : H)
    (hh : φ.comp γ.val.val.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ) (a : H) :
    prymCohomologyRepresentation φ R γ * prymDeckRepresentation φ R hφ a =
      prymDeckRepresentation φ R hφ (h * a * h⁻¹) * prymCohomologyRepresentation φ R γ := by
  obtain ⟨x, rfl⟩ := hφ a
  have hx : φ (γ.val.val x) = h * φ x * h⁻¹ := DFunLike.congr_fun hh x
  rw [prymDeckRepresentation_apply_image, ← hx, prymDeckRepresentation_apply_image]
  exact prymCohomologyRepresentation_mul_conjugation φ R γ x

end TauCeti.SurfaceGroup.Orientable
