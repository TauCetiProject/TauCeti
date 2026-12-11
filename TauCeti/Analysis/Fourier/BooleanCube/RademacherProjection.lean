/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh

/-!
# The vector-valued Rademacher projection

The first-order Rademacher projection retains exactly the singleton Walsh coefficients. It is
an idempotent linear map, with range the sums of coordinate signs times arbitrary vectors.
These identities allow estimates for randomized martingale differences to be applied to the
first-order projection.

The vector-valued Walsh expansion and coefficients come from
`TauCeti.Analysis.Fourier.BooleanCube.Walsh`.
The mathematical reference for the vector-valued expansion and first-order projection is
Hytönen, van Neerven, Veraar and Weis, *Analysis in Banach Spaces I*, §4.3, pp. 309–311.
-/

public section

open Finset

namespace TauCeti

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The first-order Rademacher projection on vector-valued functions on the finite sign cube. -/
noncomputable def rademacherProjection :
    ((ι → ZMod 2) → E) →ₗ[ℝ] ((ι → ZMod 2) → E) where
  toFun f x := ∑ i, walsh {i} x • walshCoeff f {i}
  map_add' f g := by
    ext x
    simp [smul_add, sum_add_distrib]
  map_smul' c f := by
    ext x
    simp only [walshCoeff_smul, Pi.smul_apply, smul_sum, smul_smul, RingHom.id_apply]
    apply sum_congr rfl
    intro i _
    congr 1
    ring

/-- The Rademacher projection is the sum of coordinate signs times their Walsh coefficients. -/
@[simp] theorem rademacherProjection_apply (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    rademacherProjection f x = ∑ i, walsh {i} x • walshCoeff f {i} := (rfl)

/-- The Rademacher projection retains exactly the singleton Walsh coefficients. -/
@[simp] theorem walshCoeff_rademacherProjection (f : (ι → ZMod 2) → E) (S : Finset ι) :
    walshCoeff (rademacherProjection f) S = if S.card = 1 then walshCoeff f S else 0 := by
  have h : rademacherProjection f = ∑ i, (fun x ↦ walsh {i} x • walshCoeff f {i}) := by
    ext x
    simp
  rw [h, walshCoeff_sum]
  simp only [walshCoeff_walsh_smul]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h
    simp
  · apply sum_eq_zero
    intro i _
    have hi : S ≠ {i} := by rintro rfl; simp at h
    simp [hi]

/-- Rademacher sums are fixed by the first-order projection. -/
@[simp] theorem rademacherProjection_sum_smul (v : ι → E) :
    rademacherProjection (fun x ↦ ∑ i, walsh {i} x • v i) =
      (fun x ↦ ∑ i, walsh {i} x • v i) := by
  ext x
  simp only [rademacherProjection_apply]
  congr 1
  ext i
  have h : (fun x ↦ ∑ j, walsh {j} x • v j) = ∑ j, (fun x ↦ walsh {j} x • v j) := by
    ext x
    simp only [Finset.sum_apply]
  rw [h, walshCoeff_sum]
  simp

/-- The first-order Rademacher projection is idempotent. -/
@[simp] theorem rademacherProjection_idem (f : (ι → ZMod 2) → E) :
    rademacherProjection (rademacherProjection f) = rademacherProjection f := by
  ext x
  simp [rademacherProjection_apply]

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
