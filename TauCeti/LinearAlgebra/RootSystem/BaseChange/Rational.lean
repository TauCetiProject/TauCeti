/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Positive

/-!
# The rational root system of a root datum

A finite root datum `P`, a root pairing of finite free abelian groups `M` and `N`, need not have
roots spanning `M ⊗ ℚ`: for the root datum of a reductive group the cokernel is the rational
character group of the central torus. Its root system over `ℚ` lives on the rational spans of the
roots and of the coroots, with the same index set and the same pairings. It is obtained by
extending the scalars to `ℚ` (`RootPairing.baseChange`) and restricting to the spans
(`RootPairing.restrictScalars'`).

A cocharacter `x : N` gives a vector of the rational coroot space, the only one on which the roots
take the same values (`RootPairing.rationalCoweight`). For a semisimple datum this is the inclusion
`N ⊆ N ⊗ ℚ`; in general it forgets the central part of `x`.

## Main definitions

* `RootPairing.RationalRootSpace` and `RootPairing.RationalCorootSpace`: the rational spans of the
  roots and of the coroots of a root datum.
* `RootPairing.rationalRootSystem`: the root system of a root datum over `ℚ`.
* `RootPairing.Base.rationalBase`: the base of the rational root system given by a base of the
  root datum.
* `RootPairing.rationalCoweight`: the projection of a cocharacter to the rational coroot space.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXI, §§1, 6.
-/

public section

open Module Set Submodule TensorProduct

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  [Free ℤ N] [Module.Finite ℤ N]

/-- The **rational root space** of a root datum: the rational span of its roots. -/
def RationalRootSpace : Type _ := span ℚ (range (P.baseChange ℚ).root)

/-- The **rational coroot space** of a root datum: the rational span of its coroots. -/
def RationalCorootSpace : Type _ := span ℚ (range (P.baseChange ℚ).coroot)

noncomputable instance : AddCommGroup P.RationalRootSpace :=
  inferInstanceAs (AddCommGroup (span ℚ (range (P.baseChange ℚ).root)))

noncomputable instance : Module ℚ P.RationalRootSpace :=
  inferInstanceAs (Module ℚ (span ℚ (range (P.baseChange ℚ).root)))

noncomputable instance : AddCommGroup P.RationalCorootSpace :=
  inferInstanceAs (AddCommGroup (span ℚ (range (P.baseChange ℚ).coroot)))

noncomputable instance : Module ℚ P.RationalCorootSpace :=
  inferInstanceAs (Module ℚ (span ℚ (range (P.baseChange ℚ).coroot)))

variable [Finite ι]

/-- The **rational root system** of a finite root datum, on the rational root and coroot spaces. -/
noncomputable def rationalRootSystem :
    RootPairing ι ℚ P.RationalRootSpace P.RationalCorootSpace :=
  (P.baseChange ℚ).restrictScalars' ℚ

instance isRootSystem_rationalRootSystem : P.rationalRootSystem.IsRootSystem :=
  inferInstanceAs ((P.baseChange ℚ).restrictScalars' ℚ).IsRootSystem

instance isCrystallographic_rationalRootSystem : P.rationalRootSystem.IsCrystallographic :=
  inferInstanceAs ((P.baseChange ℚ).restrictScalars' ℚ).IsCrystallographic

instance isReduced_rationalRootSystem [P.IsReduced] : P.rationalRootSystem.IsReduced :=
  inferInstanceAs ((P.baseChange ℚ).restrictScalars' ℚ).IsReduced

/-- The rational root system has the Cartan integers of the root datum. -/
@[simp]
theorem rationalRootSystem_pairing (i j : ι) : P.rationalRootSystem.pairing i j = P.pairing i j :=
  (restrictScalars_pairing (P.baseChange ℚ) ℚ i j).trans (P.baseChange_pairing ℚ i j)

/-- The rational root system has the reflection permutations of the root datum. -/
@[simp]
theorem rationalRootSystem_reflectionPerm :
    P.rationalRootSystem.reflectionPerm = P.reflectionPerm :=
  ((P.baseChange ℚ).restrictScalars'_reflectionPerm ℚ).trans (P.baseChange_reflectionPerm ℚ)

variable {P} in
/-- The base of the rational root system given by a base of a root datum. -/
noncomputable def Base.rationalBase (b : P.Base) : P.rationalRootSystem.Base :=
  (b.baseChange ℚ).restrictScalars' ℚ

variable {P} in
/-- The rational base has the simple roots of the original base. -/
@[simp]
theorem Base.support_rationalBase (b : P.Base) : b.rationalBase.support = b.support :=
  ((b.baseChange ℚ).support_restrictScalars' ℚ).trans (b.support_baseChange ℚ)

variable {P} in
/-- A root is positive for the rational base exactly when it is positive for the original base. -/
@[simp]
theorem Base.isPos_rationalBase_iff (b : P.Base) (i : ι) :
    b.rationalBase.IsPos i ↔ b.IsPos i :=
  ((b.baseChange ℚ).isPos_restrictScalars'_iff ℚ i).trans (b.isPos_baseChange_iff ℚ i)

/-- The inclusion of the rational root space in `ℚ ⊗ M`. -/
private noncomputable def rationalRootSpaceInclusion : P.RationalRootSpace →ₗ[ℚ] ℚ ⊗[ℤ] M :=
  (span ℚ (range (P.baseChange ℚ).root)).subtype

private theorem rationalRootSpaceInclusion_root (i : ι) :
    P.rationalRootSpaceInclusion (P.rationalRootSystem.root i) = (P.baseChange ℚ).root i :=
  (P.baseChange ℚ).restrictScalars_coe_root ℚ i

/-- The **projection of a cocharacter to the rational coroot space**: the vector on which the
roots take the same values (`RootPairing.eq_rationalCoweight_iff`). -/
noncomputable def rationalCoweight : N →ₗ[ℤ] P.RationalCorootSpace :=
  ((P.rationalRootSystem.flip.toPerfPair.symm.toLinearMap ∘ₗ
    LinearMap.lcomp ℚ ℚ P.rationalRootSpaceInclusion ∘ₗ
      (P.baseChange ℚ).toLinearMap.flip).restrictScalars ℤ).comp (TensorProduct.mk ℤ ℚ N 1)

/-- The roots take the same values on a cocharacter and on its projection to the rational coroot
space. -/
@[simp]
theorem root'_rationalCoweight (i : ι) (x : N) :
    P.rationalRootSystem.root' i (P.rationalCoweight x) = P.root' i x := by
  -- The functional `⟨·, x⟩` on the rational root space, evaluated at the root `αᵢ`.
  refine (LinearMap.congr_fun (P.rationalRootSystem.flip.toLinearMap.apply_symm_toPerfPair_self
    (LinearMap.lcomp ℚ ℚ P.rationalRootSpaceInclusion
      ((P.baseChange ℚ).toLinearMap.flip (1 ⊗ₜ x)))) (P.rationalRootSystem.root i)).trans ?_
  rw [LinearMap.lcomp_apply, rationalRootSpaceInclusion_root]
  simp

/-- **The projection of a cocharacter to the rational coroot space is determined by the values of
the roots.** -/
theorem eq_rationalCoweight_iff {y : P.RationalCorootSpace} {x : N} :
    y = P.rationalCoweight x ↔ ∀ i, P.rationalRootSystem.root' i y = P.root' i x := by
  refine ⟨fun h i ↦ by rw [h, root'_rationalCoweight], fun h ↦ sub_eq_zero.mp ?_⟩
  refine P.rationalRootSystem.flip.eq_zero_iff_forall_coroot'_eq_zero.mpr fun i ↦ ?_
  simpa [sub_eq_zero] using (h i).trans (P.root'_rationalCoweight i x).symm

/-- The projection of a coroot is the coroot of the rational root system. -/
@[simp]
theorem rationalCoweight_coroot (i : ι) :
    P.rationalCoweight (P.coroot i) = P.rationalRootSystem.coroot i :=
  (P.eq_rationalCoweight_iff.mpr fun j ↦ by
    simp only [root'_coroot_eq_pairing, rationalRootSystem_pairing]).symm

end RootPairing
