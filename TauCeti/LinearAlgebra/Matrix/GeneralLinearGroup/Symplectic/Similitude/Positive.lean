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
* `TauCeti.GSpPos.multiplier l R : GSpPos l R →* Rˣ`: the multiplier `μ`, with
  `γ J γᵀ = μ(γ) • J`.

## Main results

* `TauCeti.GSpPos.le_GSp` and `TauCeti.GSpPos.mem_iff_multiplier_pos`: a positive similitude is a
  similitude, and a similitude is positive exactly when its multiplier is.
* `TauCeti.GSpPos.mem_iff'`: membership in the transposed form `γᵀ J γ = c • J` with `c > 0`,
  from which the block relations `Aᵀ C = Cᵀ A`, `Bᵀ D = Dᵀ B`, `Aᵀ D - Cᵀ B = c` are read off.
* `TauCeti.GSpPos.GLSymplectic_le_GSpPos`: symplectic matrices are positive similitudes.
* `TauCeti.GSpPos.siegelCocharacter_mem_iff`: `diag(1, c)` is a positive similitude exactly when
  `c > 0`.
* `TauCeti.GSpPos.eq_GLPos`: in genus one, `GSp⁺(2, R) = GL⁺(2, R)`.
* `TauCeti.GSpPos.multiplier_pos` and `TauCeti.GSpPos.ker_multiplier`: the multiplier is
  positive, and its kernel is the symplectic group.
* `TauCeti.GSpPos.multiplier_eq_det_reindex` and `TauCeti.GSpPos.det_reindex_pos`: in genus one
  the multiplier of `γ ∈ GSp⁺(2, R)` is the determinant of `γ` read as a `2 × 2` matrix, which is
  therefore positive.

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

section Multiplier

variable [Nonempty l]

variable (l R) in
/-- The **multiplier** `μ : GSp⁺ →* Rˣ` of a positive similitude, characterized by
`γ J γᵀ = μ(γ) • J` (`TauCeti.GSpPos.mul_J_mul_transpose`); it is the similitude multiplier
`TauCeti.GSp.multiplier` restricted to `GSp⁺`, so it is positive
(`TauCeti.GSpPos.multiplier_pos`), and its kernel is the symplectic group
(`TauCeti.GSpPos.ker_multiplier`). -/
noncomputable def multiplier : GSpPos l R →* Rˣ :=
  (GSp.multiplier l R).comp (Subgroup.inclusion (le_GSp l R))

/-- The multiplier of a positive similitude is its multiplier as a similitude. -/
theorem multiplier_apply (γ : GSpPos l R) :
    multiplier l R γ = GSp.multiplier l R (Subgroup.inclusion (le_GSp l R) γ) :=
  (rfl)

/-- **The defining identity of the multiplier**: `γ J γᵀ = μ(γ) • J`. -/
theorem mul_J_mul_transpose (γ : GSpPos l R) :
    ((γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R *
        ((γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ =
      (multiplier l R γ : R) • J l R :=
  GSp.mul_J_mul_transpose (Subgroup.inclusion (le_GSp l R) γ)

/-- **The multiplier of a positive similitude is positive.** -/
theorem multiplier_pos (γ : GSpPos l R) : 0 < (multiplier l R γ : R) :=
  mem_iff_multiplier_pos.1 γ.property

/-- A positive similitude is symplectic exactly when its multiplier is `1`. -/
theorem mem_GLSymplectic_iff (γ : GSpPos l R) :
    (γ : GL (l ⊕ l) R) ∈ GLSymplectic l R ↔ multiplier l R γ = 1 :=
  GSp.mem_GLSymplectic_iff (Subgroup.inclusion (le_GSp l R) γ)

variable (l R) in
/-- **The kernel of the multiplier on `GSp⁺` is the symplectic group.** -/
theorem ker_multiplier :
    (multiplier l R).ker = (GLSymplectic l R).subgroupOf (GSpPos l R) := by
  ext γ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_GLSymplectic_iff]

/-- A symplectic matrix, read as a positive similitude, has multiplier `1`. -/
@[simp]
theorem multiplier_inclusion (γ : GLSymplectic l R) :
    multiplier l R (Subgroup.inclusion (GLSymplectic_le_GSpPos l R) γ) = 1 :=
  (mem_GLSymplectic_iff _).1 γ.property

end Multiplier

/-- **In genus one the multiplier is the determinant**: the multiplier `μ(γ)` of
`γ ∈ GSp⁺(2, R)` is the determinant of `γ` read as a `2 × 2` matrix. -/
theorem multiplier_eq_det_reindex (γ : GSpPos (Fin 1) R) :
    (multiplier (Fin 1) R γ : R) =
      (GeneralLinearGroup.reindex (n := Fin 2) R finSumFinEquiv (γ : GL (Fin 1 ⊕ Fin 1) R) :
        Matrix (Fin 2) (Fin 2) R).det := by
  rw [multiplier_apply, GSp.multiplier_eq_det, GeneralLinearGroup.val_det_apply]
  simp

/-- **In genus one a positive similitude has positive determinant**, read as a `2 × 2` matrix. -/
theorem det_reindex_pos (γ : GSpPos (Fin 1) R) :
    0 < (GeneralLinearGroup.reindex (n := Fin 2) R finSumFinEquiv (γ : GL (Fin 1 ⊕ Fin 1) R) :
      Matrix (Fin 2) (Fin 2) R).det :=
  multiplier_eq_det_reindex γ ▸ multiplier_pos γ

end GSpPos

end TauCeti
