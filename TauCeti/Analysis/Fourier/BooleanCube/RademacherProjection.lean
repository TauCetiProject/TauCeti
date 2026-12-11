/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import TauCeti.Analysis.Normed.Module.RademacherSum.Signs
public import TauCeti.Data.ZMod.IntUnitsPower

/-!
# The vector-valued Rademacher projection

The first-order Rademacher projection retains exactly the singleton Walsh coefficients. It is
an idempotent linear map, with range the sums of coordinate signs times arbitrary vectors.
These identities allow estimates for randomized martingale differences to be applied to the
first-order projection.

The vector-valued Walsh expansion and coefficients come from
`TauCeti.Analysis.Fourier.BooleanCube.Walsh`. The projection composes the sign-cube extractor
`TauCeti.rademacherCoeff` with Walsh synthesis, using `TauCeti.signCubeEquiv` to change variables.
The mathematical reference for the vector-valued expansion and first-order projection is
Hytönen, van Neerven, Veraar and Weis, *Analysis in Banach Spaces I*, §4.3, pp. 309–311.
-/

public section

open Finset

namespace TauCeti

/-- The pointwise equivalence from coordinate signs to bits, sending `1` to `0`. -/
def signCubeEquiv (ι : Type*) : (ι → ℤˣ) ≃ (ι → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ Additive.ofMul.trans additiveIntUnitsAddEquiv.toEquiv

/-- The sign-to-bit equivalence acts coordinatewise by the additive sign-group equivalence. -/
@[simp] theorem signCubeEquiv_apply {ι : Type*} (ε : ι → ℤˣ) (i : ι) :
    signCubeEquiv ι ε i = additiveIntUnitsAddEquiv (Additive.ofMul (ε i)) := (rfl)

/-- A singleton Walsh character is the corresponding coordinate sign. -/
@[simp] theorem walsh_singleton_signCubeEquiv {ι : Type*} (ε : ι → ℤˣ) (i : ι) :
    walsh {i} (signCubeEquiv ι ε) = ((ε i : ℤ) : ℝ) := by
  rw [walsh_singleton, signCubeEquiv_apply]
  rcases Int.units_eq_one_or (ε i) with h | h <;>
    simp [h, additiveIntUnitsAddEquiv_apply, ZMod.val_one]

/-- Singleton Walsh coefficients agree with the sign-cube Rademacher coefficients. -/
theorem walshCoeff_singleton_eq_rademacherCoeff {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (f : (ι → ZMod 2) → E) (i : ι) :
    walshCoeff f {i} = rademacherCoeff ℝ (f ∘ signCubeEquiv ι) i := by
  rw [walshCoeff_def, rademacherCoeff_apply,
    ← Fintype.card_congr (signCubeEquiv ι), ← (signCubeEquiv ι).sum_comp]
  simp only [walsh_singleton_signCubeEquiv, Int.cast_smul_eq_zsmul, Units.smul_def,
    Function.comp_apply]

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The first-order Rademacher projection on vector-valued functions on the finite sign cube. -/
noncomputable def rademacherProjection :
    ((ι → ZMod 2) → E) →ₗ[ℝ] ((ι → ZMod 2) → E) := by
  letI : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  exact (LinearMap.pi fun x ↦ ∑ i, walsh {i} x • (LinearMap.proj i : (ι → E) →ₗ[ℝ] E)) ∘ₗ
    rademacherCoeff ℝ ∘ₗ LinearMap.funLeft ℝ E (signCubeEquiv ι)

/-- Each coordinate sign is weighted by the input function’s Walsh coefficient at its singleton. -/
@[simp] theorem rademacherProjection_apply (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    rademacherProjection f x = ∑ i, walsh {i} x • walshCoeff f {i} := by
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  simp [rademacherProjection, walshCoeff_singleton_eq_rademacherCoeff,
    LinearMap.funLeft, Function.comp_def]

/-- The Rademacher projection retains exactly the singleton Walsh coefficients. -/
@[simp] theorem walshCoeff_rademacherProjection (f : (ι → ZMod 2) → E) (S : Finset ι) :
    walshCoeff (rademacherProjection f) S = if S.card = 1 then walshCoeff f S else 0 := by
  rw [funext (rademacherProjection_apply f), walshCoeff_sum_walsh_smul_finset]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h
    simp
  · apply sum_eq_zero
    intro i _
    have hi : S ≠ {i} := by rintro rfl; simp at h
    simp [hi]

/-- Rademacher sums are fixed by the first-order projection. -/
@[simp] theorem rademacherProjection_sum_walsh_singleton_smul (v : ι → E) :
    rademacherProjection (fun x ↦ ∑ i, walsh {i} x • v i) =
      (fun x ↦ ∑ i, walsh {i} x • v i) := by
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  have h : (fun x ↦ ∑ i, walsh {i} x • v i) ∘ signCubeEquiv ι =
      (fun ε : ι → ℤˣ ↦ ∑ i, ε i • v i) := by
    ext ε
    simp [Int.cast_smul_eq_zsmul, Units.smul_def]
  ext x
  simp only [rademacherProjection_apply, walshCoeff_singleton_eq_rademacherCoeff,
    h, rademacherCoeff_sum_units_smul]

/-- The first-order Rademacher projection is idempotent. -/
@[simp] theorem rademacherProjection_idem (f : (ι → ZMod 2) → E) :
    rademacherProjection (rademacherProjection f) = rademacherProjection f := by
  simpa only [← rademacherProjection_apply] using
    rademacherProjection_sum_walsh_singleton_smul (fun i ↦ walshCoeff f {i})

/-- The range consists exactly of sums of coordinate signs times arbitrary vectors. -/
theorem mem_range_rademacherProjection_iff (f : (ι → ZMod 2) → E) :
    f ∈ LinearMap.range rademacherProjection ↔
      ∃ v : ι → E, f = fun x ↦ ∑ i, walsh {i} x • v i := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun i ↦ walshCoeff g {i}, funext (rademacherProjection_apply g)⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, rademacherProjection_sum_walsh_singleton_smul v⟩

/-- A function is fixed by the first-order projection exactly when all its nonsingleton
Walsh coefficients vanish. -/
theorem rademacherProjection_eq_self_iff (f : (ι → ZMod 2) → E) :
    rademacherProjection f = f ↔ ∀ S : Finset ι, S.card ≠ 1 → walshCoeff f S = 0 := by
  constructor
  · intro h S hS
    have hs := walshCoeff_rademacherProjection f S
    simpa [h, hS] using hs
  · intro h
    apply walshCoeff_injective
    funext S
    rw [walshCoeff_rademacherProjection]
    split_ifs with hS
    · rfl
    · exact (h S hS).symm

/-- The kernel of the first-order projection is characterized by the singleton coefficients. -/
theorem rademacherProjection_eq_zero_iff (f : (ι → ZMod 2) → E) :
    rademacherProjection f = 0 ↔ ∀ i, walshCoeff f {i} = 0 := by
  constructor
  · intro h i
    have hi := congrArg (fun g ↦ walshCoeff g {i}) h
    simpa using hi
  · intro h
    ext x
    simp [rademacherProjection_apply, h]

/-- The first-order projection commutes with every real linear map of its coefficient space. -/
theorem _root_.LinearMap.map_rademacherProjection (L : E →ₗ[ℝ] F) (f : (ι → ZMod 2) → E)
    (x : ι → ZMod 2) :
    L (rademacherProjection f x) = rademacherProjection (fun y ↦ L (f y)) x := by
  simp [rademacherProjection_apply, map_sum, LinearMap.map_walshCoeff]

end TauCeti
