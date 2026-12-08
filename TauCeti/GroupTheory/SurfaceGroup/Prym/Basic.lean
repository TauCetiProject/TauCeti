/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.PureMappingClass
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import Mathlib.Algebra.Module.Hom
public import Mathlib.RepresentationTheory.Basic
import TauCeti.GroupTheory.PresentedGroup

/-!
# Algebraic higher Prym cohomology

For a homomorphism `φ` from an orientable surface group, `prymStabilizer φ` is the subgroup of
pure automorphisms preserving `φ` up to conjugacy in its target. It acts on the additive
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

open MonoidHom

variable {g n : ℕ} {H : Type*} [Group H]

/-- The pure automorphisms preserving the conjugacy class of `φ`, rather than merely its kernel. -/
def prymStabilizer (φ : Orientable g n →* H) : Subgroup (pureMappingClassAut g n) :=
  MulAction.stabilizer (pureMappingClassAut g n) φ.conjugacyClass

/-- An automorphism belongs to the Prym stabilizer exactly when its pullback of `φ` is a
simultaneous conjugate of `φ`. -/
theorem mem_prymStabilizer_iff {φ : Orientable g n →* H} {γ : pureMappingClassAut g n} :
    γ ∈ prymStabilizer φ ↔ ∃ h : H,
      φ.comp (γ : MulAut (Orientable g n)).toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ := by
  rw [prymStabilizer, ← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff,
    Subgroup.smul_def, ConjugacyClass.smul_conjugacyClass, conjugacyClass_eq_iff]
  rfl

/-- For a finite target the Prym stabilizer has finite index in the pure automorphism group. -/
instance (φ : Orientable g n →* H) [Finite H] : (prymStabilizer φ).FiniteIndex := by
  have : Monoid.FG (Orientable g n) := Group.fg_iff_monoid_fg.mp inferInstance
  have : Finite (MonoidHom.mrange φ) := inferInstance
  exact hasFiniteConjugacyOrbitUnder_iff_finiteIndex.mp
    (hasFiniteConjugacyOrbitUnder_of_finite_range (ρ := φ))

/-- Every inner automorphism belongs to the Prym stabilizer. -/
theorem conj_mem_prymStabilizer (φ : Orientable g n →* H) (x : Orientable g n) :
    (⟨MulAut.conj x, range_conj_le_pureMappingClassAut ⟨x, rfl⟩⟩ : pureMappingClassAut g n) ∈
      prymStabilizer φ := by
  rw [mem_prymStabilizer_iff]
  exact ⟨φ x, MonoidHom.ext fun y ↦ by simp⟩

/-- The trivial quotient is preserved by every pure automorphism. -/
@[simp]
theorem prymStabilizer_one : prymStabilizer (1 : Orientable g n →* H) = ⊤ := by
  apply eq_top_iff.mpr
  intro γ _
  exact mem_prymStabilizer_iff.mpr ⟨1, MonoidHom.ext fun x ↦ by simp⟩

variable (φ : Orientable g n →* H)

/-- A Prym stabilizer element preserves membership in the kernel. -/
theorem mem_ker_prymStabilizer_iff (γ : prymStabilizer φ) (x : Orientable g n) :
    ((γ : pureMappingClassAut g n) : MulAut (Orientable g n)) x ∈ φ.ker ↔ x ∈ φ.ker := by
  obtain ⟨h, hh⟩ := mem_prymStabilizer_iff.mp γ.property
  have hx := DFunLike.congr_fun hh x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx
  simp [MonoidHom.mem_ker, hx]

/-- The action of the Prym stabilizer on the kernel of the quotient. -/
def prymKernelAut : prymStabilizer φ →* MulAut φ.ker where
  toFun γ :=
    { toFun := fun x ↦ ⟨((γ : pureMappingClassAut g n) : MulAut (Orientable g n)) x,
        (mem_ker_prymStabilizer_iff φ γ x).mpr x.property⟩
      invFun := fun x ↦ ⟨((γ⁻¹ : prymStabilizer φ).val : MulAut (Orientable g n)) x,
        (mem_ker_prymStabilizer_iff φ γ⁻¹ x).mpr x.property⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (map_mul γ.val.val x.val y.val) }
  map_one' := by ext x; rfl
  map_mul' γ δ := by ext x; rfl

/-- The induced kernel automorphism is the original surface-group automorphism on elements. -/
@[simp]
theorem coe_prymKernelAut (γ : prymStabilizer φ) (x : φ.ker) :
    (prymKernelAut φ γ x : Orientable g n) =
      ((γ : pureMappingClassAut g n) : MulAut (Orientable g n)) x := (rfl)

/-- The module of additive characters of the kernel. With ring coefficients this models first
cohomology with trivial coefficients. -/
abbrev prymCohomology (R : Type*) [Semiring R] := Additive φ.ker →+ R

variable (R : Type*) [Semiring R]

/-- The Prym representation on kernel characters, using inverse pullback. -/
def prymCohomologyRepresentation : Representation R (prymStabilizer φ) (prymCohomology φ R) where
  toFun γ :=
    { toFun := fun f ↦ f.comp (prymKernelAut φ γ⁻¹).toAdditive.toAddMonoidHom
      map_add' := fun f f' ↦ by ext x; rfl
      map_smul' := fun r f ↦ by ext x; rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply AddMonoidHom.ext
    intro x
    simp [prymKernelAut]
  map_mul' γ δ := by
    apply LinearMap.ext
    intro f
    apply AddMonoidHom.ext
    intro x
    simp [prymKernelAut]

/-- Evaluation of inverse pullback on a kernel character. -/
@[simp]
theorem prymCohomologyRepresentation_apply (γ : prymStabilizer φ) (f : prymCohomology φ R)
    (x : Additive φ.ker) :
    prymCohomologyRepresentation φ R γ f x =
      f (Additive.ofMul (prymKernelAut φ γ⁻¹ x.toMul)) := (rfl)

/-- Kernel characters that vanish on every peripheral lift. For a finite quotient these are the
classes coming from the compactified covering surface. -/
def compactPrymCohomology : Submodule R (prymCohomology φ R) where
  carrier := {f | ∀ (x : φ.ker) (j : Fin n) (m : ℤ),
    IsConj (x : Orientable g n) (peripheral g n j ^ m) → f (Additive.ofMul x) = 0}
  zero_mem' := by simp
  add_mem' := by intro f f' hf hf' x j m hx; simp [hf x j m hx, hf' x j m hx]
  smul_mem' := by intro r f hf x j m hx; simp [hf x j m hx]

/-- Membership means vanishing on kernel elements conjugate to peripheral powers in the ambient
surface group; conjugacy is not restricted to the kernel. -/
theorem mem_compactPrymCohomology_iff {f : prymCohomology φ R} :
    f ∈ compactPrymCohomology φ R ↔ ∀ (x : φ.ker) (j : Fin n) (m : ℤ),
      IsConj (x : Orientable g n) (peripheral g n j ^ m) → f (Additive.ofMul x) = 0 := Iff.rfl

/-- Without punctures the compact subspace is all of kernel cohomology. -/
@[simp]
theorem compactPrymCohomology_zero {φ : Orientable g 0 →* H} :
    compactPrymCohomology φ R = ⊤ := by
  ext f
  simp [mem_compactPrymCohomology_iff]

/-- Inverse pullback preserves the vanishing conditions defining compact cohomology. -/
theorem prymCohomologyRepresentation_mem_compact {f : prymCohomology φ R}
    (hf : f ∈ compactPrymCohomology φ R) (γ : prymStabilizer φ) :
    prymCohomologyRepresentation φ R γ f ∈ compactPrymCohomology φ R := by
  intro x j m hx
  apply hf (prymKernelAut φ γ⁻¹ x) j m
  have hγ := mem_pureMappingClassAut.mp (γ⁻¹ : prymStabilizer φ).val.property j
  exact (((γ⁻¹ : prymStabilizer φ).val.val.toMonoidHom.map_isConj hx).trans
    (by simpa only [map_zpow, MulEquiv.coe_toMonoidHom] using hγ.zpow m))

/-- The Prym action restricted to compact cohomology. -/
def compactPrymCohomologyRepresentation :
    Representation R (prymStabilizer φ) (compactPrymCohomology φ R) :=
  (prymCohomologyRepresentation φ R).subrepresentation (compactPrymCohomology φ R)
    (fun γ _ hf ↦ prymCohomologyRepresentation_mem_compact φ R hf γ)

/-- The compact representation is the restriction of inverse pullback on all kernel characters. -/
@[simp]
theorem coe_compactPrymCohomologyRepresentation (γ : prymStabilizer φ)
    (f : compactPrymCohomology φ R) :
    (compactPrymCohomologyRepresentation φ R γ f : prymCohomology φ R) =
      prymCohomologyRepresentation φ R γ f := (rfl)

end TauCeti.SurfaceGroup.Orientable
