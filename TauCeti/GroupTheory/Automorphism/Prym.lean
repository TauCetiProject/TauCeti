/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.RepresentationTheory.InversePullback
public import TauCeti.RepresentationTheory.Quotient

/-!
# Stabilizers of quotient homomorphisms and their character actions

For an automorphism subgroup `Γ` of any group, `prymStabilizer Γ φ` preserves a homomorphism `φ`
up to target conjugacy. It acts on the kernel and, by inverse pullback, on kernel characters.
Inner automorphisms give the conjugation action; its descent along a surjective `φ` is normalized
by the stabilizer. The surface-group specialization supplies the algebraic higher Prym actions
of Landesman–Litt, Notation 7.1.1 and §7.2.
-/

public section

namespace TauCeti

open MonoidHom

variable {G H : Type*} [Group G] [Group H] (Γ : Subgroup (MulAut G))

/-- The automorphisms in `Γ` preserving `φ` up to conjugacy in its target. -/
def prymStabilizer (φ : G →* H) : Subgroup Γ :=
  MulAction.stabilizer Γ φ.conjugacyClass

/-- Stabilizer membership means that pullback is simultaneous target conjugation. -/
theorem mem_prymStabilizer_iff {φ : G →* H} {γ : Γ} :
    γ ∈ prymStabilizer Γ φ ↔ ∃ h : H,
      φ.comp (γ : MulAut G).toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ := by
  rw [prymStabilizer, ← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff,
    Subgroup.smul_def, ConjugacyClass.smul_conjugacyClass, conjugacyClass_eq_iff,
    MonoidHom.mulAut_smul_def, Subgroup.coe_inv, MulAut.inv_def, MulEquiv.symm_symm]

/-- A finite-image homomorphism from a finitely generated group has finite-index stabilizer. -/
instance (φ : G →* H) [Group.FG G] [Finite (MonoidHom.mrange φ)] :
    (prymStabilizer Γ φ).FiniteIndex := by
  have : Monoid.FG G := Group.fg_iff_monoid_fg.mp inferInstance
  exact hasFiniteConjugacyOrbitUnder_iff_finiteIndex.mp
    (hasFiniteConjugacyOrbitUnder_of_finite_range (ρ := φ))

/-- The trivial homomorphism is preserved by every automorphism. -/
@[simp]
theorem prymStabilizer_one : prymStabilizer Γ (1 : G →* H) = ⊤ := by
  apply eq_top_iff.mpr
  intro γ _
  exact (mem_prymStabilizer_iff Γ).mpr ⟨1, MonoidHom.ext fun x ↦ by simp⟩

variable (φ : G →* H)

/-- A stabilizer element preserves the kernel as a subgroup. -/
theorem map_ker_prymStabilizer (γ : prymStabilizer Γ φ) :
    φ.ker.map γ.val.val.toMonoidHom = φ.ker := by
  obtain ⟨h, hh⟩ := (mem_prymStabilizer_iff Γ).mp (γ⁻¹).property
  calc
    φ.ker.map γ.val.val.toMonoidHom = (φ.comp γ.val.val.symm.toMonoidHom).ker :=
      (MonoidHom.ker_comp_mulEquiv φ γ.val.val.symm).symm
    _ = ((MulAut.conj h).toMonoidHom.comp φ).ker := congrArg MonoidHom.ker hh
    _ = φ.ker := MonoidHom.ker_mulEquiv_comp φ (MulAut.conj h)

/-- A stabilizer element preserves membership in the kernel. -/
-- Remove the stabilizer action before the generic `MonoidHom.mem_ker` simp rule fires.
@[simp 1100]
theorem prymStabilizer_apply_mem_ker_iff (γ : prymStabilizer Γ φ) (x : G) :
    γ.val.val x ∈ φ.ker ↔ x ∈ φ.ker := by
  simpa only [map_ker_prymStabilizer Γ φ γ, MulEquiv.coe_toMonoidHom] using
    (Subgroup.mem_map_iff_mem (f := γ.val.val.toMonoidHom) (K := φ.ker) (x := x)
      γ.val.val.injective)

/-- The action of the stabilizer on the kernel of the quotient. -/
def prymKernelAut : prymStabilizer Γ φ →* MulAut φ.ker :=
  (Γ.subtype.comp (prymStabilizer Γ φ).subtype).restrictMulAut φ.ker
    (fun γ _ hx ↦ (prymStabilizer_apply_mem_ker_iff Γ φ γ _).mpr hx)

/-- The induced kernel automorphism agrees with the ambient automorphism on elements. -/
@[simp]
theorem coe_prymKernelAut_apply (γ : prymStabilizer Γ φ) (x : φ.ker) :
    (prymKernelAut Γ φ γ x : G) = γ.val.val x :=
  MonoidHom.restrictMulAut_apply_coe _ _ _ γ x

variable (hΓ : (MulAut.conj : G →* MulAut G).range ≤ Γ)

/-- Every inner automorphism in `Γ` belongs to the stabilizer. -/
theorem conj_mem_prymStabilizer (x : G) :
    (⟨MulAut.conj x, hΓ ⟨x, rfl⟩⟩ : Γ) ∈ prymStabilizer Γ φ := by
  rw [prymStabilizer, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  exact ConjugacyClass.conj_smul x φ.conjugacyClass

/-- Inner automorphisms, bundled as elements of the stabilizer. -/
def prymInner : G →* prymStabilizer Γ φ :=
  (MulAut.conj.codRestrict Γ (fun x ↦ hΓ ⟨x, rfl⟩)).codRestrict (prymStabilizer Γ φ)
    (conj_mem_prymStabilizer Γ φ hΓ)

/-- The underlying automorphism of `prymInner Γ φ hΓ x` is conjugation by `x`. -/
@[simp]
theorem coe_prymInner_apply (x : G) :
    ((prymInner Γ φ hΓ x).val : MulAut G) = MulAut.conj x := (rfl)

/-- The kernel action of an inner automorphism is conjugation on the normal subgroup. -/
@[simp]
theorem prymKernelAut_prymInner (x : G) :
    prymKernelAut Γ φ (prymInner Γ φ hΓ x) = MulAut.conjNormal x := by
  ext y
  simp

/-- Stabilizer elements transport inner automorphisms by transporting the conjugating element. -/
theorem mul_prymInner (γ : prymStabilizer Γ φ) (x : G) :
    γ * prymInner Γ φ hΓ x = prymInner Γ φ hΓ (γ.val.val x) * γ := by
  apply Subtype.ext
  apply Subtype.ext
  exact mul_inv_eq_iff_eq_mul.mp (MulAut.mul_conj_mul_inv γ.val.val x)

omit hΓ in
/-- The additive characters of the kernel, with values in a commutative additive monoid. -/
abbrev prymCohomology (M : Type*) [AddCommMonoid M] := Additive φ.ker →+ M

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The stabilizer representation on kernel characters, using inverse pullback. -/
def prymCohomologyRepresentation :
    Representation R (prymStabilizer Γ φ) (prymCohomology φ M) :=
  Representation.inversePullbackAdditive R M (prymKernelAut Γ φ)

/-- Evaluation of inverse pullback on a kernel character. -/
@[simp]
theorem prymCohomologyRepresentation_apply (γ : prymStabilizer Γ φ) (f : prymCohomology φ M)
    (x : Additive φ.ker) :
    prymCohomologyRepresentation Γ φ R M γ f x =
      f (Additive.ofMul (prymKernelAut Γ φ γ⁻¹ x.toMul)) :=
  Representation.inversePullbackAdditive_apply R M _ γ f x

/-- Restricting the stabilizer action to inner automorphisms gives inverse conjugation. -/
theorem characterConjugationRepresentation_eq_comp_prymInner :
    φ.ker.characterConjugationRepresentation R M =
      (prymCohomologyRepresentation Γ φ R M).comp (prymInner Γ φ hΓ) := by
  apply MonoidHom.ext
  intro x
  apply LinearMap.ext
  intro f
  apply AddMonoidHom.ext
  intro k
  simp only [MonoidHom.comp_apply, Subgroup.characterConjugationRepresentation_apply,
    prymCohomologyRepresentation_apply, ← map_inv (prymInner Γ φ hΓ), prymKernelAut_prymInner]

omit hΓ in
/-- The descended character representation of a surjective quotient. -/
noncomputable def prymDeckRepresentation (hφ : Function.Surjective φ) :
    Representation R H (prymCohomology φ M) :=
  (φ.ker.characterConjugationRepresentation R M).ofSurjective φ hφ

/-- Evaluation on an image recovers the conjugation action. -/
@[simp]
theorem prymDeckRepresentation_apply_image (hφ : Function.Surjective φ) (x : G) :
    prymDeckRepresentation φ R M hφ (φ x) = φ.ker.characterConjugationRepresentation R M x :=
  Representation.ofSurjective_apply _ φ hφ x

/-- Pulling the descended representation back along the quotient recovers conjugation. -/
@[simp]
theorem prymDeckRepresentation_comp (hφ : Function.Surjective φ) :
    (prymDeckRepresentation φ R M hφ).comp φ = φ.ker.characterConjugationRepresentation R M :=
  Representation.ofSurjective_comp _ φ hφ

include hΓ in
/-- The stabilizer transports conjugation by `x` to conjugation by `γ x`. -/
theorem prymCohomologyRepresentation_mul_characterConjugationRepresentation
    (γ : prymStabilizer Γ φ) (x : G) :
    prymCohomologyRepresentation Γ φ R M γ * φ.ker.characterConjugationRepresentation R M x =
      φ.ker.characterConjugationRepresentation R M (γ.val.val x) *
        prymCohomologyRepresentation Γ φ R M γ := by
  simp only [characterConjugationRepresentation_eq_comp_prymInner Γ φ hΓ,
    MonoidHom.comp_apply, ← map_mul, mul_prymInner]

include hΓ in
/-- If `φ ∘ γ = conj h ∘ φ`, the stabilizer normalizes deck transformations by `h`. -/
theorem prymCohomologyRepresentation_mul_prymDeckRepresentation (hφ : Function.Surjective φ)
    (γ : prymStabilizer Γ φ) (h : H)
    (hh : φ.comp γ.val.val.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ) (a : H) :
    prymCohomologyRepresentation Γ φ R M γ * prymDeckRepresentation φ R M hφ a =
      prymDeckRepresentation φ R M hφ (h * a * h⁻¹) * prymCohomologyRepresentation Γ φ R M γ := by
  obtain ⟨x, rfl⟩ := hφ a
  have hx : φ (γ.val.val x) = h * φ x * h⁻¹ := by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
      DFunLike.congr_fun hh x
  rw [prymDeckRepresentation_apply_image, ← hx, prymDeckRepresentation_apply_image]
  exact prymCohomologyRepresentation_mul_characterConjugationRepresentation Γ φ hΓ R M γ x

end TauCeti
