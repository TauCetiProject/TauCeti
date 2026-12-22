/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass
public import TauCeti.GroupTheory.Automorphism.ConjugacyStabilizer
import TauCeti.GroupTheory.PresentedGroup

/-!
# Algebraic higher Prym cohomology

For a homomorphism `φ` from an orientable surface group,
`prymStabilizer φ` is the subgroup of pure automorphisms
preserving `φ` up to conjugacy in its target. It acts on the additive
characters of `ker φ` by inverse pullback. The subspace `compactPrymCohomology φ R` consists of
characters vanishing on all kernel elements conjugate in the surface group to integer powers of
peripheral loops. This subspace is invariant under the stabilizer.

With ring coefficients and a surjection onto a finite group, these model the first cohomology of
the open covering surface and the subspace coming from its compactification, respectively. The
constructions here are algebraic: they also apply to infinite targets, without asserting a
compactified-cover interpretation. Coefficients may be any semiring.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Notation 7.1.1 and §7.2.
-/

public section

namespace TauCeti.SurfaceGroup.Orientable

variable {g n : ℕ} {H : Type*} [Group H] (φ : Orientable g n →* H)
  (R : Type*) [Semiring R]

/-- Pure surface-group automorphisms preserving the quotient up to target conjugacy. -/
def prymStabilizer : Subgroup (MulAut (Orientable g n)) :=
  pureMappingClassAut g n ⊓ φ.conjClassStabilizer

/-- Prym stabilizer membership combines purity with simultaneous target conjugation. -/
@[simp]
theorem mem_prymStabilizer_iff {γ : MulAut (Orientable g n)} :
    γ ∈ prymStabilizer φ ↔ γ ∈ pureMappingClassAut g n ∧ ∃ h : H,
      φ.comp γ.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ := by
  simp only [prymStabilizer, Subgroup.mem_inf, MonoidHom.mem_conjClassStabilizer_iff]

/-- The Prym stabilizer consists of pure automorphisms. -/
theorem prymStabilizer_le_pureMappingClassAut :
    prymStabilizer φ ≤ pureMappingClassAut g n := inf_le_left

/-- The pure Prym stabilizer lies in the full conjugacy stabilizer. -/
theorem prymStabilizer_le_conjClassStabilizer :
    prymStabilizer φ ≤ φ.conjClassStabilizer := inf_le_right

/-- The trivial quotient is preserved by every pure automorphism. -/
@[simp]
theorem prymStabilizer_one :
    prymStabilizer (1 : Orientable g n →* H) = pureMappingClassAut g n := by
  simp only [prymStabilizer, MonoidHom.conjClassStabilizer_one, inf_top_eq]

/-- Every inner automorphism is in the pure Prym stabilizer. -/
theorem conj_mem_prymStabilizer (x : Orientable g n) :
    MulAut.conj x ∈ prymStabilizer φ :=
  ⟨range_conj_le_pureMappingClassAut ⟨x, rfl⟩, φ.conj_mem_conjClassStabilizer x⟩

/-- Finite-image quotients have a stabilizer of finite relative index in the pure group. -/
instance [Finite (MonoidHom.mrange φ)] :
    (prymStabilizer φ).IsFiniteRelIndex (pureMappingClassAut g n) where
  relIndex_ne_zero := by
    rw [prymStabilizer, Subgroup.inf_relIndex_left]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex
      (H := φ.conjClassStabilizer) (K := pureMappingClassAut g n)).relIndex_ne_zero

/-- The pure Prym representation is the restriction of the conjugacy-stabilizer action. -/
def prymCohomologyRepresentation :
    Representation R (prymStabilizer φ) (φ.kerCharacters R) :=
  (φ.conjClassStabilizerRepresentation R R).comp
    (Subgroup.inclusion (prymStabilizer_le_conjClassStabilizer φ))

/-- The pure Prym action agrees with inverse pullback under the full stabilizer. -/
@[simp]
theorem prymCohomologyRepresentation_apply (γ : prymStabilizer φ) (f : φ.kerCharacters R) :
    prymCohomologyRepresentation φ R γ f =
      φ.conjClassStabilizerRepresentation R R
        (Subgroup.inclusion (prymStabilizer_le_conjClassStabilizer φ) γ) f := (rfl)

/-- Kernel characters vanishing on kernel elements conjugate in the ambient surface group to
integer powers of peripheral loops. With ring coefficients and a surjection onto a finite group,
these are the classes coming from the compactified covering surface. -/
def compactPrymCohomology : Submodule R (φ.kerCharacters R) :=
  ⨅ (x : φ.ker) (j : Fin n) (m : ℤ)
    (_ : IsConj (x : Orientable g n) (peripheral g n j ^ m)),
    LinearMap.ker
      ({ toAddHom := (AddMonoidHom.eval (Additive.ofMul x)).toAddHom
         map_smul' := fun _ _ ↦ rfl } : φ.kerCharacters R →ₗ[R] R)

/-- Membership means vanishing on kernel elements conjugate to peripheral powers in the ambient
surface group; conjugacy is not restricted to the kernel. -/
@[simp]
theorem mem_compactPrymCohomology_iff {f : φ.kerCharacters R} :
    f ∈ compactPrymCohomology φ R ↔ ∀ (x : φ.ker) (j : Fin n) (m : ℤ),
      IsConj (x : Orientable g n) (peripheral g n j ^ m) → f (Additive.ofMul x) = 0 := by
  simp only [compactPrymCohomology, Submodule.mem_iInf, LinearMap.mem_ker]
  -- Projecting the linear-map record recovers its underlying additive evaluation map.
  rfl

/-- Without punctures the compact subspace is all of kernel cohomology. -/
@[simp]
theorem compactPrymCohomology_zero {φ : Orientable g 0 →* H} :
    compactPrymCohomology φ R = ⊤ := by
  ext f
  simp

/-- Inverse pullback preserves the vanishing conditions defining compact cohomology. -/
theorem prymCohomologyRepresentation_apply_mem_compactPrymCohomology {f : φ.kerCharacters R}
    (hf : f ∈ compactPrymCohomology φ R) (γ : prymStabilizer φ) :
    prymCohomologyRepresentation φ R γ f ∈
      compactPrymCohomology φ R := by
  rw [mem_compactPrymCohomology_iff] at hf ⊢
  intro x j m hx
  rw [prymCohomologyRepresentation_apply, MonoidHom.conjClassStabilizerRepresentation_apply]
  apply hf (φ.conjClassStabilizerKerAut
    ((Subgroup.inclusion (prymStabilizer_le_conjClassStabilizer φ) γ)⁻¹) x) j m
  have hγ := mem_pureMappingClassAut.mp
    (prymStabilizer_le_pureMappingClassAut φ (γ⁻¹).property) j
  rw [MonoidHom.coe_conjClassStabilizerKerAut_apply]
  exact ((γ⁻¹).val.toMonoidHom.map_isConj hx).trans
    (by simpa only [map_zpow, MulEquiv.coe_toMonoidHom] using hγ.zpow m)

/-- The Prym action restricted to compact cohomology. -/
def compactPrymCohomologyRepresentation :
    Representation R (prymStabilizer φ) (compactPrymCohomology φ R) :=
  (prymCohomologyRepresentation φ R).subrepresentation
    (compactPrymCohomology φ R)
    (fun γ _ hf ↦ prymCohomologyRepresentation_apply_mem_compactPrymCohomology φ R hf γ)

/-- The compact representation is the restriction of inverse pullback on all kernel characters. -/
@[simp]
theorem coe_compactPrymCohomologyRepresentation_apply
    (γ : prymStabilizer φ)
    (f : compactPrymCohomology φ R) :
    (compactPrymCohomologyRepresentation φ R γ f : φ.kerCharacters R) =
      prymCohomologyRepresentation φ R γ f := (rfl)

end TauCeti.SurfaceGroup.Orientable
