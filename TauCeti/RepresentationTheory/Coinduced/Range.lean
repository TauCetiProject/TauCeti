/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Reciprocity
public import TauCeti.RepresentationTheory.Intertwining.Range
public import TauCeti.RepresentationTheory.MatrixCoefficients
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.RepresentationTheory.Smooth.Schur

/-!
# Models in coinduced representations

The range of the Frobenius lift `Representation.IntertwiningMap.coindLift` consists of the
functions `g ↦ f (ρ g v)`. For irreducible `ρ` and nonzero `f` this realizes `ρ` as a
subrepresentation of the coinduced representation. These results generalize the coefficient
construction in `TauCeti.RepresentationTheory.Whittaker.Model` to arbitrary inducing
representations and monoid homomorphisms. Under Schur's scalar endomorphism condition,
`Projectivization.coindLiftRange` parametrizes all copies of the source in the coinduction.
-/

public noncomputable section

namespace Representation.IntertwiningMap

variable {k G H V W : Type*} [Monoid H]

section Semiring

variable [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  {φ : H →* G} {ρ : Representation k G V} {σ : Representation k H W}
  (f : IntertwiningMap (ρ.comp φ) σ)

/-- A function lies in the range of the lift precisely when one vector gives all its values. -/
theorem mem_range_coindLift_iff {F : σ.coindV φ} :
    F ∈ f.coindLift.range ↔ ∃ v, ∀ g, F.val g = f (ρ g v) := by
  simp only [mem_range, Subtype.ext_iff, funext_iff, coindLift_apply_apply, eq_comm]

/-- The Frobenius lift of the zero intertwiner is zero. -/
@[simp]
theorem coindLift_zero : (0 : IntertwiningMap (ρ.comp φ) σ).coindLift = 0 := by
  ext v g
  simp

/-- The Frobenius lift is additive in the intertwiner. -/
@[simp]
theorem coindLift_add (f' : IntertwiningMap (ρ.comp φ) σ) :
    (f + f').coindLift = f.coindLift + f'.coindLift := by
  ext v g
  simp

/-- The lift vanishes exactly when the original intertwiner vanishes. -/
@[simp]
theorem coindLift_eq_zero_iff : f.coindLift = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext v
    simpa using congrArg (fun F : σ.coindV φ ↦ F.val 1) (DFunLike.congr_fun h v)
  · rintro rfl
    exact coindLift_zero

/-- The zero map is the only intertwiner whose lift has trivial range. -/
@[simp]
theorem range_coindLift_eq_bot_iff : f.coindLift.range = ⊥ ↔ f = 0 :=
  f.coindLift.eq_zero_iff_range_eq_bot.symm.trans f.coindLift_eq_zero_iff

end Semiring

section CommSemiring

variable [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  {φ : H →* G} {ρ : Representation k G V}

/-- For scalar-valued maps the functions in the realization are matrix coefficients. -/
theorem coe_coindLift_apply {σ : Representation k H k} (f : IntertwiningMap (ρ.comp φ) σ)
    (v : V) : (f.coindLift v).val = ρ.matrixCoefficient f.toLinearMap v := by
  funext g
  simp [matrixCoefficient_apply]

/-- Scaling an intertwiner scales its Frobenius lift by the same scalar. -/
@[simp]
theorem coindLift_smul [AddCommMonoid W] [Module k W] {σ : Representation k H W}
    (c : k) (f : IntertwiningMap (ρ.comp φ) σ) : (c • f).coindLift = c • f.coindLift := by
  simpa only [coindLiftEquiv_apply] using map_smul (coindLiftEquiv φ ρ σ) c f

end CommSemiring

/-- Functions in the image of a smooth representation are locally constant. -/
theorem isLocallyConstant_of_mem_range_coindLift [Semiring k] [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    {φ : H →* G} {ρ : Representation k G V} [ρ.IsSmooth] {σ : Representation k H W}
    (f : IntertwiningMap (ρ.comp φ) σ) {F : σ.coindV φ} (hF : F ∈ f.coindLift.range) :
    IsLocallyConstant F.val := by
  obtain ⟨v, hv⟩ := f.mem_range_coindLift_iff.mp hF
  rw [funext hv]
  exact (ρ.isLocallyConstant_orbit v).comp f

variable [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {φ : H →* G} {ρ : Representation k G V} [ρ.IsIrreducible] {σ : Representation k H W}
  (f : IntertwiningMap (ρ.comp φ) σ)

/-- Translates of a nonzero intertwiner separate vectors of an irreducible representation. -/
theorem coindLift_injective (hf : f ≠ 0) : Function.Injective f.coindLift :=
  (IsIrreducible.injective_or_eq_zero _).resolve_right (f.coindLift_eq_zero_iff.not.mpr hf)

/-- Realize an irreducible representation as the range of a nonzero Frobenius lift. -/
def coindLiftRangeEquiv (hf : f ≠ 0) : ρ.Equiv f.coindLift.range.toRepresentation :=
  f.coindLift.equivOfRange (f.coindLift_injective hf) f.coindLift.range_toSubmodule.symm

/-- The realization sends a vector to its coefficient function. -/
@[simp]
theorem coe_coindLiftRangeEquiv_apply (hf : f ≠ 0) (v : V) :
    (f.coindLiftRangeEquiv hf v).val = f.coindLift v := by
  simp [coindLiftRangeEquiv]

/-- The inverse realization recovers the vector from its coefficient function. -/
@[simp]
theorem coindLiftRangeEquiv_symm_apply (hf : f ≠ 0) (v : V) :
    (f.coindLiftRangeEquiv hf).symm ⟨f.coindLift v, ⟨v, rfl⟩⟩ = v := by
  simp [coindLiftRangeEquiv]

/-- With scalar endomorphisms, the range of a nonzero lift determines the original
intertwiner up to scaling. -/
theorem range_coindLift_eq_range_coindLift_iff
    (hscalar : Function.Surjective (algebraMap k (ρ.IntertwiningMap ρ)))
    {f' : IntertwiningMap (ρ.comp φ) σ} (hf : f ≠ 0) :
    f.coindLift.range = f'.coindLift.range ↔ ∃ c : k, c • f' = f := by
  rw [range_eq_range_iff _ hscalar (f.coindLift_eq_zero_iff.not.mpr hf)]
  simp only [← coindLiftEquiv_apply, ← map_smul, EmbeddingLike.apply_eq_iff_eq]

end Representation.IntertwiningMap

namespace Projectivization

open Representation

section Monoid

variable {k G H V W : Type*} [Monoid H] [Monoid G] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {φ : H →* G} {ρ : Representation k G V} {σ : Representation k H W} [ρ.IsIrreducible]

/-- A line of intertwiners on the restriction gives a copy of the source in the coinduction. -/
def coindLiftRange (L : Projectivization k (IntertwiningMap (ρ.comp φ) σ)) :
    {P : Subrepresentation (σ.coind φ) // Nonempty (ρ.Equiv P.toRepresentation)} :=
  ((coindLiftEquiv φ ρ σ).mapProjectivization L).intertwiningRange

/-- The model of the line generated by `ℓ` is the image of its coefficient map. -/
@[simp]
theorem coindLiftRange_mk (ℓ : IntertwiningMap (ρ.comp φ) σ) (hℓ : ℓ ≠ 0) :
    (mk k ℓ hℓ).coindLiftRange.val = ℓ.coindLift.range := by
  rw [coindLiftRange, LinearEquiv.mapProjectivization_mk, intertwiningRange_mk,
    coindLiftEquiv_apply]

/-- Every copy of `ρ` comes from a line of intertwiners on the restriction. -/
theorem coindLiftRange_surjective :
    Function.Surjective (coindLiftRange (ρ := ρ) (φ := φ) (σ := σ)) := by
  refine intertwiningRange_surjective.comp ?_
  exact _root_.Equiv.surjective _

/-- Under Schur's scalar endomorphism condition the copies of `ρ` are parametrized
without repetition by the projective space of intertwiners on the restriction. -/
theorem coindLiftRange_injective
    (hscalar : Function.Surjective (algebraMap k (ρ.IntertwiningMap ρ))) :
    Function.Injective (coindLiftRange (ρ := ρ) (φ := φ) (σ := σ)) := by
  refine (intertwiningRange_injective hscalar).comp ?_
  exact _root_.Equiv.injective _

end Monoid

/-- For smooth irreducible representations of a separable group over an uncountable
algebraically closed field, lines of intertwiners on the restriction correspond bijectively
to embedded models in the coinduction. No admissibility assumption is needed. -/
theorem coindLiftRange_bijective_of_isSmooth {k G H V W : Type*} [Monoid H] [Group G]
    [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {φ : H →* G} {ρ : Representation k G V} {σ : Representation k H W} [ρ.IsIrreducible]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [TopologicalSpace.SeparableSpace G]
    [IsAlgClosed k] [Uncountable k] [ρ.IsSmooth] :
    Function.Bijective (coindLiftRange (ρ := ρ) (φ := φ) (σ := σ)) :=
  ⟨coindLiftRange_injective
    IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth_of_separableSpace.2,
    coindLiftRange_surjective⟩

end Projectivization
