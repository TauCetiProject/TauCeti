/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Units
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# Symplectic similitudes with positive multiplier

For a linearly ordered commutative ring `R`, the group `GSp⁺(l ⊕ l, R)` of **positive symplectic
similitudes** (`TauCeti.GSpPos l R`) is the subgroup of `GL (l ⊕ l) R` of the invertible matrices
`γ` scaling the standard alternating form `J = Matrix.J l R` by a positive unit:

```text
γ J γᵀ = c • J      for some unit c > 0.
```

It is the subgroup of the similitude group `TauCeti.GSp l R` on which the multiplier is positive
(`TauCeti.GSpPos.mem_iff_multiplier_pos`), and it contains the symplectic group. Over `ℝ` it is
the group acting on the Siegel upper half space by fractional linear transformations: a similitude
with negative multiplier exchanges the upper and the lower half spaces. The condition is on the
multiplier and not on the determinant: since `det γ = c(γ) ^ g`
(`TauCeti.GSp.det_eq_multiplier_pow`), the determinant of `diag(1, -1)` is positive in even genus
although its multiplier is `-1`. In genus one the multiplier is the determinant, and
`GSp⁺(2, R)` is Mathlib's `Matrix.GLPos` (`TauCeti.GSpPos.eq_GLPos`).

## Main definitions

* `TauCeti.GSpPos l R`: the positive similitudes, as a subgroup of `GL (l ⊕ l) R`.

## Main results

* `TauCeti.GSpPos.le_GSp` and `TauCeti.GSpPos.mem_iff_multiplier_pos`: a positive similitude is a
  similitude, and a similitude is positive exactly when its multiplier is.
* `TauCeti.GSpPos.mem_iff'`: membership in the transposed form `γᵀ J γ = c • J` with `c > 0`,
  from which the block relations `Aᵀ C = Cᵀ A`, `Bᵀ D = Dᵀ B`, `Aᵀ D - Cᵀ B = c` are read off.
* `TauCeti.GSpPos.GLSymplectic_le_GSpPos`: symplectic matrices are positive similitudes.
* `TauCeti.GSpPos.siegelCocharacter_mem_iff`: `diag(1, c)` is a positive similitude exactly when
  `c > 0`.
* `TauCeti.GSpPos.eq_GLPos`: in genus one, `GSp⁺(2, R) = GL⁺(2, R)`.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of modular
  forms*, Springer (2008), §1: the group `GSp⁺_{2g}(ℝ)` acting on the Siegel upper half space.
-/

public section

open Matrix

namespace TauCeti

variable (l : Type*) [DecidableEq l] [Fintype l] (R : Type*) [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- The group `GSp⁺(l ⊕ l, R)` of **positive symplectic similitudes**: the invertible matrices `γ`
with `γ J γᵀ = c • J` for some positive unit `c`, where `J = Matrix.J l R`. -/
def GSpPos : Subgroup (GL (l ⊕ l) R) where
  carrier := {M | ∃ c : Rˣ, 0 < (c : R) ∧
    (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = (c : R) • J l R}
  mul_mem' := by
    rintro M N ⟨a, ha, hMa⟩ ⟨b, hb, hNb⟩
    exact ⟨a * b, by simpa using mul_pos ha hb, by
      simpa only [Units.val_mul] using mul_mul_J_mul_transpose_eq_mul_smul hMa hNb⟩
  one_mem' := ⟨1, one_pos, by simp⟩
  inv_mem' := by
    rintro M ⟨c, hc, hMc⟩
    exact ⟨c⁻¹, Units.inv_pos.2 hc,
      mul_J_mul_transpose_eq_inv_smul_of_mul_eq_one (Units.inv_mul M) hMc⟩

namespace GSpPos

variable {l R}

/-- Membership in `GSp⁺`, in the form `γ J γᵀ = c • J` with `c > 0`. -/
theorem mem_iff {M : GL (l ⊕ l) R} :
    M ∈ GSpPos l R ↔ ∃ c : Rˣ, 0 < (c : R) ∧
      (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ =
        (c : R) • J l R :=
  Iff.rfl

/-- Membership in `GSp⁺`, in the transposed form `γᵀ J γ = c • J` with `c > 0`. -/
theorem mem_iff' {M : GL (l ⊕ l) R} :
    M ∈ GSpPos l R ↔ ∃ c : Rˣ, 0 < (c : R) ∧
      (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R) =
        (c : R) • J l R := by
  simp only [mem_iff, GeneralLinearGroup.mul_J_mul_transpose_eq_smul_iff]

variable (l R) in
/-- A positive similitude is a similitude. -/
theorem le_GSp : GSpPos l R ≤ GSp l R :=
  fun _ ⟨c, _, hc⟩ ↦ GSp.mem_iff.2 ⟨c, hc⟩

/-- **A similitude is positive exactly when its multiplier is positive.** -/
theorem mem_iff_multiplier_pos [Nonempty l] {M : GSp l R} :
    (M : GL (l ⊕ l) R) ∈ GSpPos l R ↔ 0 < (GSp.multiplier l R M : R) := by
  refine ⟨fun ⟨c, hc, hMc⟩ ↦ ?_, fun h ↦ ⟨_, h, GSp.mul_J_mul_transpose M⟩⟩
  rwa [GSp.multiplier_eq_iff.2 hMc]

/-- The diagonal similitude `diag(1, c)` is positive exactly when `c` is. -/
theorem siegelCocharacter_mem_iff [Nonempty l] {c : Rˣ} :
    ((GSp.siegelCocharacter l R c : GSp l R) : GL (l ⊕ l) R) ∈ GSpPos l R ↔ 0 < (c : R) := by
  rw [mem_iff_multiplier_pos, GSp.multiplier_siegelCocharacter]

/-- **In genus one, `GSp⁺(2, R)` is `GL⁺(2, R)`**: every invertible matrix is a similitude with
multiplier its determinant. -/
theorem eq_GLPos [Unique l] : GSpPos l R = GLPos (l ⊕ l) R := by
  ext M
  rw [mem_glpos, mem_iff']
  constructor
  · rintro ⟨c, hc, hMc⟩
    rwa [GeneralLinearGroup.val_det_apply, Matrix.transpose_mul_J_mul_eq_smul_iff.1 hMc]
  · intro h
    exact ⟨GeneralLinearGroup.det M, h, by
      rw [GeneralLinearGroup.val_det_apply, Matrix.transpose_mul_J_mul_eq_det_smul]⟩

variable (l R) in
/-- Symplectic matrices are positive similitudes, with multiplier `1`. -/
theorem GLSymplectic_le_GSpPos : GLSymplectic l R ≤ GSpPos l R :=
  fun _ hM ↦ ⟨1, one_pos, by rw [Units.val_one, one_smul]; exact GLSymplectic.mem_iff.1 hM⟩

end GSpPos

end TauCeti
