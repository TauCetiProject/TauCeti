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

For any group homomorphism `φ`, `φ.conjStabilizer` consists of automorphisms preserving `φ`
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
def conjStabilizer (φ : G →* H) : Subgroup (MulAut G) :=
  MulAction.stabilizer (MulAut G) φ.conjugacyClass

/-- Stabilizer membership means that pullback is simultaneous target conjugation. -/
theorem mem_conjStabilizer_iff {φ : G →* H} {γ : MulAut G} :
    γ ∈ conjStabilizer φ ↔ ∃ h : H,
      φ.comp γ.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ := by
  -- The action pulls back along the inverse, so test the inverse stabilizer element.
  rw [conjStabilizer, ← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff]
  simp only [ConjugacyClass.smul_conjugacyClass, conjugacyClass_eq_iff,
    MonoidHom.mulAut_smul_def, MulAut.inv_def, MulEquiv.symm_symm]

/-- A finite-image homomorphism from a finitely generated group has finite-index stabilizer. -/
instance (φ : G →* H) [Group.FG G] [Finite (MonoidHom.mrange φ)] :
    (conjStabilizer φ).FiniteIndex := by
  have : Monoid.FG G := Group.fg_iff_monoid_fg.mp inferInstance
  apply (MulAction.finite_orbit_iff_finiteIndex_stabilizer φ.conjugacyClass).mp
  rw [← MulAction.orbit_eq_of_eq_top (H := ⊤) rfl]
  -- The finite-orbit predicate has a hidden body; use its public index characterization.
  exact (MulAction.finite_orbit_iff_finiteIndex_stabilizer φ.conjugacyClass).mpr
    (hasFiniteConjugacyOrbitUnder_iff_finiteIndex.mp
      (hasFiniteConjugacyOrbitUnder_of_finite_range (H := ⊤) (ρ := φ)))

/-- The trivial homomorphism is preserved by every automorphism. -/
@[simp]
theorem conjStabilizer_one : conjStabilizer (1 : G →* H) = ⊤ := by
  apply eq_top_iff.mpr
  intro γ _
  exact mem_conjStabilizer_iff.mpr ⟨1, MonoidHom.ext fun x ↦ by simp⟩

variable (φ : G →* H)

/-- A stabilizer element preserves the kernel as a subgroup. -/
theorem map_ker_conjStabilizer (γ : conjStabilizer φ) :
    φ.ker.map γ.val.toMonoidHom = φ.ker := by
  obtain ⟨h, hh⟩ := mem_conjStabilizer_iff.mp (γ⁻¹).property
  calc
    φ.ker.map γ.val.toMonoidHom = (φ.comp γ.val.symm.toMonoidHom).ker :=
      (MonoidHom.ker_comp_mulEquiv φ γ.val.symm).symm
    _ = ((MulAut.conj h).toMonoidHom.comp φ).ker := congrArg MonoidHom.ker hh
    _ = φ.ker := MonoidHom.ker_mulEquiv_comp φ (MulAut.conj h)

/-- A stabilizer element preserves membership in the kernel. -/
-- Remove the stabilizer action before the generic `MonoidHom.mem_ker` simp rule fires.
@[simp 1100]
theorem conjStabilizer_apply_mem_ker_iff (γ : conjStabilizer φ) (x : G) :
    γ.val x ∈ φ.ker ↔ x ∈ φ.ker := by
  simpa only [map_ker_conjStabilizer φ γ, MulEquiv.coe_toMonoidHom] using
    (Subgroup.mem_map_iff_mem (f := γ.val.toMonoidHom) (K := φ.ker) (x := x)
      γ.val.injective)

/-- The action of the stabilizer on the kernel of the quotient. -/
def conjStabilizerKerAut : conjStabilizer φ →* MulAut φ.ker :=
  (conjStabilizer φ).subtype.restrictMulAut φ.ker
    (fun γ _ hx ↦ (conjStabilizer_apply_mem_ker_iff φ γ _).mpr hx)

/-- The induced kernel automorphism agrees with the ambient automorphism on elements. -/
@[simp]
theorem coe_conjStabilizerKerAut_apply (γ : conjStabilizer φ) (x : φ.ker) :
    (conjStabilizerKerAut φ γ x : G) = γ.val x :=
  MonoidHom.restrictMulAut_apply_coe _ _ _ γ x

/-- Every inner automorphism belongs to the conjugacy stabilizer. -/
theorem conj_mem_conjStabilizer (x : G) : MulAut.conj x ∈ φ.conjStabilizer := by
  rw [conjStabilizer, MulAction.mem_stabilizer_iff]
  exact ConjugacyClass.conj_smul x φ.conjugacyClass

/-- Inner automorphisms, bundled as elements of the conjugacy stabilizer. -/
def conjStabilizerInner : G →* φ.conjStabilizer :=
  MulAut.conj.codRestrict φ.conjStabilizer (φ.conj_mem_conjStabilizer)

/-- The underlying automorphism of `φ.conjStabilizerInner x` is conjugation by `x`. -/
@[simp]
theorem coe_conjStabilizerInner_apply (x : G) :
    (φ.conjStabilizerInner x : MulAut G) = MulAut.conj x := (rfl)

/-- The kernel action of an inner automorphism is conjugation on the normal subgroup. -/
@[simp]
theorem conjStabilizerKerAut_conjStabilizerInner (x : G) :
    conjStabilizerKerAut φ (conjStabilizerInner φ x) = MulAut.conjNormal x := by
  ext y
  simp

/-- Stabilizer elements transport inner automorphisms by transporting the conjugating element. -/
theorem mul_conjStabilizerInner (γ : conjStabilizer φ) (x : G) :
    γ * conjStabilizerInner φ x = conjStabilizerInner φ (γ.val x) * γ := by
  apply Subtype.ext
  exact mul_inv_eq_iff_eq_mul.mp (MulAut.mul_conj_mul_inv γ.val x)

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The stabilizer representation on kernel characters, using inverse pullback. -/
def conjStabilizerRepresentation :
    Representation R (conjStabilizer φ) (φ.kerCharacters M) :=
  Representation.inversePullbackAdditive R M (conjStabilizerKerAut φ)

/-- Evaluation of inverse pullback on a kernel character. -/
@[simp]
theorem conjStabilizerRepresentation_apply (γ : conjStabilizer φ) (f : φ.kerCharacters M)
    (x : Additive φ.ker) :
    conjStabilizerRepresentation φ R M γ f x =
      f (Additive.ofMul (conjStabilizerKerAut φ γ⁻¹ x.toMul)) :=
  Representation.inversePullbackAdditive_apply R M _ γ f x

/-- Restricting the stabilizer action to inner automorphisms gives inverse conjugation. -/
theorem characterConjugationRepresentation_eq_comp_conjStabilizerInner :
    φ.ker.characterConjugationRepresentation R M =
      (conjStabilizerRepresentation φ R M).comp (conjStabilizerInner φ) := by
  apply MonoidHom.ext
  intro x
  apply LinearMap.ext
  intro f
  apply AddMonoidHom.ext
  intro k
  simp only [MonoidHom.comp_apply, Subgroup.characterConjugationRepresentation_apply,
    conjStabilizerRepresentation_apply, ← map_inv (conjStabilizerInner φ),
    conjStabilizerKerAut_conjStabilizerInner]

/-- The stabilizer transports conjugation by `x` to conjugation by `γ x`. -/
theorem conjStabilizerRepresentation_mul_characterConjugationRepresentation
    (γ : conjStabilizer φ) (x : G) :
    conjStabilizerRepresentation φ R M γ * φ.ker.characterConjugationRepresentation R M x =
      φ.ker.characterConjugationRepresentation R M (γ.val x) *
        conjStabilizerRepresentation φ R M γ := by
  apply LinearMap.ext
  intro f
  apply AddMonoidHom.ext
  intro k
  simp only [mul_apply_eq_comp, conjStabilizerRepresentation_apply,
    Subgroup.characterConjugationRepresentation_apply]
  apply congrArg f
  apply congrArg Additive.ofMul
  apply Subtype.ext
  simp only [toMul_ofMul, MulAut.conjNormal_apply, coe_conjStabilizerKerAut_apply]
  simp only [map_mul, map_inv, Subgroup.coe_inv, MulAut.inv_apply,
    MulEquiv.symm_apply_apply]

/-- If `φ ∘ γ = conj h ∘ φ`, the stabilizer normalizes deck transformations by `h`. -/
theorem conjStabilizerRepresentation_mul_kerCharacterConjugationRepresentation
    (hφ : Function.Surjective φ)
    (γ : conjStabilizer φ) (h : H)
    (hh : φ.comp γ.val.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ) (a : H) :
    conjStabilizerRepresentation φ R M γ * φ.kerCharacterConjugationRepresentation R M hφ a =
      φ.kerCharacterConjugationRepresentation R M hφ (h * a * h⁻¹) *
        conjStabilizerRepresentation φ R M γ := by
  obtain ⟨x, rfl⟩ := hφ a
  have hx : φ (γ.val x) = h * φ x * h⁻¹ := by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
      DFunLike.congr_fun hh x
  rw [kerCharacterConjugationRepresentation_apply_image, ← hx,
    kerCharacterConjugationRepresentation_apply_image]
  exact conjStabilizerRepresentation_mul_characterConjugationRepresentation φ R M γ x

end MonoidHom
