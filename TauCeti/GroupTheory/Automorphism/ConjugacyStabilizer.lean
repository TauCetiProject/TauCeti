/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.RepresentationTheory.InversePullback
import TauCeti.GroupTheory.GroupAction.Orbit.Basic
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Stabilizers of quotient homomorphisms and their character actions

For any group homomorphism `φ`, `φ.conjClassStabilizer` consists of automorphisms preserving `φ`
up to target conjugacy. It acts on the kernel and, by inverse pullback, on kernel characters.
Inner automorphisms give the conjugation action; its descent along a surjective `φ` is normalized
by the stabilizer. The surface-group specialization supplies the algebraic higher Prym actions
of Landesman–Litt, Notation 7.1.1 and §7.2.
-/

public section

namespace MonoidHom

open TauCeti

variable {G H : Type*} [Group G] [Group H]

/-- The automorphisms preserving `φ` up to conjugacy in its target. -/
def conjClassStabilizer (φ : G →* H) : Subgroup (MulAut G) :=
  MulAction.stabilizer (MulAut G) φ.conjugacyClass

/-- Stabilizer membership means that pullback is simultaneous target conjugation. -/
@[simp]
theorem mem_conjClassStabilizer_iff {φ : G →* H} {γ : MulAut G} :
    γ ∈ conjClassStabilizer φ ↔ ∃ h : H,
      φ.comp γ.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ := by
  -- The action pulls back along the inverse, so test the inverse stabilizer element.
  rw [conjClassStabilizer, ← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff]
  simp only [ConjugacyClass.smul_conjugacyClass, conjugacyClass_eq_iff,
    MonoidHom.mulAut_smul_def, MulAut.inv_def, MulEquiv.symm_symm]

/-- A finite-image homomorphism from a finitely generated group has finite-index stabilizer. -/
instance (φ : G →* H) [Group.FG G] [Finite (MonoidHom.mrange φ)] :
    (conjClassStabilizer φ).FiniteIndex := by
  have : Monoid.FG G := Group.fg_iff_monoid_fg.mp inferInstance
  apply (MulAction.finite_orbit_iff_finiteIndex_stabilizer φ.conjugacyClass).mp
  rw [← MulAction.orbit_eq_of_eq_top (H := ⊤) rfl]
  -- The finite-orbit predicate has a hidden body; use its public index characterization.
  exact (MulAction.finite_orbit_iff_finiteIndex_stabilizer φ.conjugacyClass).mpr
    (hasFiniteConjugacyOrbitUnder_iff_finiteIndex.mp
      (hasFiniteConjugacyOrbitUnder_of_finite_range (H := ⊤) (ρ := φ)))

/-- The trivial homomorphism is preserved by every automorphism. -/
@[simp]
theorem conjClassStabilizer_one : conjClassStabilizer (1 : G →* H) = ⊤ := by
  apply eq_top_iff.mpr
  intro γ _
  exact mem_conjClassStabilizer_iff.mpr ⟨1, MonoidHom.ext fun x ↦ by simp⟩

variable (φ : G →* H)

/-- A stabilizer element preserves the kernel as a subgroup. -/
theorem map_ker_conjClassStabilizer (γ : conjClassStabilizer φ) :
    φ.ker.map γ.val.toMonoidHom = φ.ker := by
  obtain ⟨h, hh⟩ := mem_conjClassStabilizer_iff.mp (γ⁻¹).property
  calc
    φ.ker.map γ.val.toMonoidHom = (φ.comp γ.val.symm.toMonoidHom).ker :=
      (MonoidHom.ker_comp_mulEquiv φ γ.val.symm).symm
    _ = ((MulAut.conj h).toMonoidHom.comp φ).ker := congrArg MonoidHom.ker hh
    _ = φ.ker := MonoidHom.ker_mulEquiv_comp φ (MulAut.conj h)

/-- A stabilizer element preserves membership in the kernel. -/
-- Remove the stabilizer action before the generic `MonoidHom.mem_ker` simp rule fires.
@[simp 1100]
theorem conjClassStabilizer_apply_mem_ker_iff (γ : conjClassStabilizer φ) (x : G) :
    γ.val x ∈ φ.ker ↔ x ∈ φ.ker := by
  simpa only [map_ker_conjClassStabilizer φ γ, MulEquiv.coe_toMonoidHom] using
    (Subgroup.mem_map_iff_mem (f := γ.val.toMonoidHom) (K := φ.ker) (x := x)
      γ.val.injective)

/-- The action of the stabilizer on the kernel of the quotient. -/
def conjClassStabilizerKerAut : conjClassStabilizer φ →* MulAut φ.ker :=
  (conjClassStabilizer φ).subtype.restrictMulAut φ.ker
    (fun γ _ hx ↦ (conjClassStabilizer_apply_mem_ker_iff φ γ _).mpr hx)

/-- The induced kernel automorphism agrees with the ambient automorphism on elements. -/
@[simp]
theorem coe_conjClassStabilizerKerAut_apply (γ : conjClassStabilizer φ) (x : φ.ker) :
    (conjClassStabilizerKerAut φ γ x : G) = γ.val x :=
  MonoidHom.restrictMulAut_apply_coe _ _ _ γ x

/-- Every inner automorphism belongs to the conjugacy stabilizer. -/
theorem conj_mem_conjClassStabilizer (x : G) : MulAut.conj x ∈ φ.conjClassStabilizer := by
  rw [conjClassStabilizer, MulAction.mem_stabilizer_iff]
  exact ConjugacyClass.conj_smul x φ.conjugacyClass

/-- Inner automorphisms, bundled as elements of the conjugacy stabilizer. -/
def conjClassStabilizerInner : G →* φ.conjClassStabilizer :=
  MulAut.conj.codRestrict φ.conjClassStabilizer (φ.conj_mem_conjClassStabilizer)

/-- The underlying automorphism of `φ.conjClassStabilizerInner x` is conjugation by `x`. -/
@[simp]
theorem coe_conjClassStabilizerInner_apply (x : G) :
    (φ.conjClassStabilizerInner x : MulAut G) = MulAut.conj x := (rfl)

/-- The kernel action of an inner automorphism is conjugation on the normal subgroup. -/
@[simp]
theorem conjClassStabilizerKerAut_conjClassStabilizerInner (x : G) :
    conjClassStabilizerKerAut φ (conjClassStabilizerInner φ x) = MulAut.conjNormal x := by
  ext y
  simp

/-- Stabilizer elements transport inner automorphisms by transporting the conjugating element. -/
theorem mul_conjClassStabilizerInner (γ : conjClassStabilizer φ) (x : G) :
    γ * conjClassStabilizerInner φ x = conjClassStabilizerInner φ (γ.val x) * γ := by
  apply Subtype.ext
  exact mul_inv_eq_iff_eq_mul.mp (MulAut.mul_conj_mul_inv γ.val x)

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The stabilizer representation on kernel characters, using inverse pullback. -/
def conjClassStabilizerRepresentation :
    Representation R (conjClassStabilizer φ) (φ.kerCharacters M) :=
  Representation.inversePullbackAdditive R M (conjClassStabilizerKerAut φ)

/-- Evaluation of inverse pullback on a kernel character. -/
@[simp]
theorem conjClassStabilizerRepresentation_apply (γ : conjClassStabilizer φ) (f : φ.kerCharacters M)
    (x : Additive φ.ker) :
    conjClassStabilizerRepresentation φ R M γ f x =
      f (Additive.ofMul (conjClassStabilizerKerAut φ γ⁻¹ x.toMul)) :=
  Representation.inversePullbackAdditive_apply R M _ γ f x

/-- Restricting the stabilizer action to inner automorphisms gives inverse conjugation. -/
theorem characterConjugationRepresentation_eq_comp_conjClassStabilizerInner :
    φ.ker.characterConjugationRepresentation R M =
      (conjClassStabilizerRepresentation φ R M).comp (conjClassStabilizerInner φ) := by
  apply MonoidHom.ext
  intro x
  apply LinearMap.ext
  intro f
  apply AddMonoidHom.ext
  intro k
  simp only [MonoidHom.comp_apply, Subgroup.characterConjugationRepresentation_apply,
    conjClassStabilizerRepresentation_apply, ← map_inv (conjClassStabilizerInner φ),
    conjClassStabilizerKerAut_conjClassStabilizerInner]

/-- The stabilizer transports conjugation by `x` to conjugation by `γ x`. -/
theorem conjClassStabilizerRepresentation_mul_characterConjugationRepresentation
    (γ : conjClassStabilizer φ) (x : G) :
    conjClassStabilizerRepresentation φ R M γ * φ.ker.characterConjugationRepresentation R M x =
      φ.ker.characterConjugationRepresentation R M (γ.val x) *
        conjClassStabilizerRepresentation φ R M γ := by
  apply LinearMap.ext
  intro f
  apply AddMonoidHom.ext
  intro k
  simp only [mul_apply_eq_comp, conjClassStabilizerRepresentation_apply,
    Subgroup.characterConjugationRepresentation_apply]
  apply congrArg f
  apply congrArg Additive.ofMul
  apply Subtype.ext
  simp only [toMul_ofMul, MulAut.conjNormal_apply, coe_conjClassStabilizerKerAut_apply]
  simp only [map_mul, map_inv, Subgroup.coe_inv, MulAut.inv_apply,
    MulEquiv.symm_apply_apply]

/-- If `φ ∘ γ = conj h ∘ φ`, the stabilizer normalizes deck transformations by `h`. -/
theorem conjClassStabilizerRepresentation_mul_kerCharacterConjugationRepresentation
    (hφ : Function.Surjective φ)
    (γ : conjClassStabilizer φ) (h : H)
    (hh : φ.comp γ.val.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ) (a : H) :
    conjClassStabilizerRepresentation φ R M γ * φ.kerCharacterConjugationRepresentation R M hφ a =
      φ.kerCharacterConjugationRepresentation R M hφ (h * a * h⁻¹) *
        conjClassStabilizerRepresentation φ R M γ := by
  obtain ⟨x, rfl⟩ := hφ a
  have hx : φ (γ.val x) = h * φ x * h⁻¹ := by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
      DFunLike.congr_fun hh x
  rw [kerCharacterConjugationRepresentation_apply_image, ← hx,
    kerCharacterConjugationRepresentation_apply_image]
  exact conjClassStabilizerRepresentation_mul_characterConjugationRepresentation φ R M γ x

end MonoidHom
