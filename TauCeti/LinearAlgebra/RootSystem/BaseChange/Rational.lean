/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Free.Quotient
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
* `RootPairing.rationalCocharacterEquiv`: the rational cocharacters `ℚ ⊗ N` are the additive maps
  `M →+ ℚ`.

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
abbrev RationalRootSpace : Type _ := span ℚ (range (P.baseChange ℚ).root)

/-- The **rational coroot space** of a root datum: the rational span of its coroots. -/
abbrev RationalCorootSpace : Type _ := span ℚ (range (P.baseChange ℚ).coroot)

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

/-- The roots of the rational root system are the scalar extensions of the original roots. -/
@[simp]
theorem coe_rationalRootSystem_root (i : ι) :
    ((P.rationalRootSystem.root i : P.RationalRootSpace) : ℚ ⊗[ℤ] M) = 1 ⊗ₜ P.root i :=
  ((P.baseChange ℚ).restrictScalars_coe_root ℚ i).trans (P.baseChange_root ℚ i)

/-- The coroots of the rational root system are the scalar extensions of the original coroots. -/
@[simp]
theorem coe_rationalRootSystem_coroot (i : ι) :
    ((P.rationalRootSystem.coroot i : P.RationalCorootSpace) : ℚ ⊗[ℤ] N) = 1 ⊗ₜ P.coroot i :=
  ((P.baseChange ℚ).restrictScalars_coe_coroot ℚ i).trans (P.baseChange_coroot ℚ i)

/-- The **projection of a cocharacter to the rational coroot space**: the vector on which the
roots take the same values (`RootPairing.eq_rationalCoweight_iff`). -/
noncomputable def rationalCoweight : N →ₗ[ℤ] P.RationalCorootSpace :=
  ((P.baseChange ℚ).flip.rootSpanProj.restrictScalars ℤ).comp (TensorProduct.mk ℤ ℚ N 1)

/-- The roots of the rational root system take the same values on the rational coroot space as the
roots of the base change to `ℚ`. -/
theorem root'_rationalRootSystem_apply (i : ι) (y : P.RationalCorootSpace) :
    P.rationalRootSystem.root' i y = (P.baseChange ℚ).root' i (y : ℚ ⊗[ℤ] N) := by
  have h := (P.baseChange ℚ).restrictScalars_toLinearMap_apply_apply ℚ
    (P.rationalRootSystem.root i) y
  simp only [Algebra.algebraMap_self, RingHom.id_apply, coe_rationalRootSystem_root] at h
  rw [root', root', baseChange_root]
  exact h

/-- The roots take the same values on a cocharacter and on its projection to the rational coroot
space. -/
@[simp]
theorem root'_rationalCoweight (i : ι) (x : N) :
    P.rationalRootSystem.root' i (P.rationalCoweight x) = P.root' i x := by
  refine (P.root'_rationalRootSystem_apply i _).trans ?_
  -- Evaluate the composite without rewriting across the two integer-module structures on tensors.
  have hx : P.rationalCoweight x = (P.baseChange ℚ).flip.rootSpanProj (1 ⊗ₜ x) := rfl
  rw [hx, root', baseChange_root]
  simpa using (P.baseChange ℚ).flip.toLinearMap_coe_rootSpanProj_coroot i (1 ⊗ₜ x)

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

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  [Module.Finite ℤ M]

/-- **Rational cocharacters are the additive maps from the characters to `ℚ`.** The rational
cocharacter `x` corresponds to the map `m ↦ ⟨m, x⟩`. -/
noncomputable def rationalCocharacterEquiv : ℚ ⊗[ℤ] N ≃+ (M →+ ℚ) :=
  ((TensorProduct.comm ℤ ℚ N).trans
    (TensorProduct.congr P.flip.toLinearMap.toPerfPair (.refl ℤ ℚ))).toAddEquiv.trans
      (TauCeti.dualTensorAddMonoidHomEquivOfIsTorsionFree M ℚ)

/-- The rational cocharacter `a ⊗ y` corresponds to the additive map `m ↦ a ⟨m, y⟩`. -/
@[simp]
theorem rationalCocharacterEquiv_tmul_apply (a : ℚ) (y : N) (m : M) :
    P.rationalCocharacterEquiv (a ⊗ₜ y) m = a * P.toLinearMap m y := by
  simp [rationalCocharacterEquiv, mul_comm]

/-- The additive map corresponding to a rational cocharacter is the pairing with it in the extension
of scalars of the dual root datum. -/
theorem rationalCocharacterEquiv_apply [Free ℤ M] (x : ℚ ⊗[ℤ] N) (m : M) :
    P.rationalCocharacterEquiv x m = (P.flip.baseChange ℚ).toLinearMap x (1 ⊗ₜ m) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y => simp
  | add x y hx hy => rw [map_add, map_add, add_apply, LinearMap.add_apply, hx, hy]

end RootPairing
