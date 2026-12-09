/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass
public import TauCeti.GroupTheory.Automorphism.Prym
import TauCeti.GroupTheory.PresentedGroup

/-!
# Algebraic higher Prym cohomology

For a homomorphism `φ` from an orientable surface group,
`prymStabilizer (pureMappingClassAut g n) φ` is the subgroup of pure automorphisms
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

/-- Kernel characters vanishing on kernel elements conjugate in the ambient surface group to
integer powers of peripheral loops. With ring coefficients and a surjection onto a finite group,
these are the classes coming from the compactified covering surface. -/
def compactPrymCohomology : Submodule R (prymCohomology φ R) :=
  ⨅ (x : φ.ker) (j : Fin n) (m : ℤ)
    (_ : IsConj (x : Orientable g n) (peripheral g n j ^ m)),
    LinearMap.ker
      ({ toAddHom := (AddMonoidHom.eval (Additive.ofMul x)).toAddHom
         map_smul' := fun _ _ ↦ rfl } : prymCohomology φ R →ₗ[R] R)

/-- Membership means vanishing on kernel elements conjugate to peripheral powers in the ambient
surface group; conjugacy is not restricted to the kernel. -/
theorem mem_compactPrymCohomology_iff {f : prymCohomology φ R} :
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
  simp [mem_compactPrymCohomology_iff]

/-- Inverse pullback preserves the vanishing conditions defining compact cohomology. -/
theorem prymCohomologyRepresentation_apply_mem_compactPrymCohomology {f : prymCohomology φ R}
    (hf : f ∈ compactPrymCohomology φ R) (γ : prymStabilizer (pureMappingClassAut g n) φ) :
    prymCohomologyRepresentation (pureMappingClassAut g n) φ R R γ f ∈
      compactPrymCohomology φ R := by
  rw [mem_compactPrymCohomology_iff] at hf ⊢
  intro x j m hx
  rw [prymCohomologyRepresentation_apply]
  apply hf (prymKernelAut (pureMappingClassAut g n) φ γ⁻¹ x) j m
  have hγ := mem_pureMappingClassAut.mp γ⁻¹.val.property j
  rw [coe_prymKernelAut_apply]
  exact (γ⁻¹.val.val.toMonoidHom.map_isConj hx).trans
    (by simpa only [map_zpow, MulEquiv.coe_toMonoidHom] using hγ.zpow m)

/-- The Prym action restricted to compact cohomology. -/
def compactPrymCohomologyRepresentation :
    Representation R (prymStabilizer (pureMappingClassAut g n) φ) (compactPrymCohomology φ R) :=
  (prymCohomologyRepresentation (pureMappingClassAut g n) φ R R).subrepresentation
    (compactPrymCohomology φ R)
    (fun γ _ hf ↦ prymCohomologyRepresentation_apply_mem_compactPrymCohomology φ R hf γ)

/-- The compact representation is the restriction of inverse pullback on all kernel characters. -/
@[simp]
theorem coe_compactPrymCohomologyRepresentation_apply
    (γ : prymStabilizer (pureMappingClassAut g n) φ)
    (f : compactPrymCohomology φ R) :
    (compactPrymCohomologyRepresentation φ R γ f : prymCohomology φ R) =
      prymCohomologyRepresentation (pureMappingClassAut g n) φ R R γ f := (rfl)

end TauCeti.SurfaceGroup.Orientable
