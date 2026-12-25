/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Long

/-!
# Generating the diagonal symplectic torus

Over a commutative ring a subgroup containing the two opposite long-root families at
every coordinate contains the full diagonal symplectic torus.

For a coordinate `i` and a unit `a`, the rank-one identity

```text
diag(a, a⁻¹) = x₊(a) x₋(-a⁻¹) x₊(a) x₊(-1) x₋(1) x₊(-1)
```

expresses the corresponding diagonal Levi element as a product of long-root elements. Every
point of the diagonal torus is a product of these coordinate elements.

## Main results

* `TauCeti.GLSymplecticFin.leviHom_diagGL_mulSingle`: the rank-one diagonal identity inside the
  symplectic group.
* `TauCeti.GLSymplecticFin.leviHom_diagGL_mem_of_long`: any subgroup containing the opposite
  long-root subgroups contains the entire diagonal Levi subgroup.

## References

* R. W. Carter, *Simple Groups of Lie Type* (1972), §5.2.
* R. Steinberg, *Lectures on Chevalley Groups* (1968), §§3--4.
-/

public section

open Matrix

namespace TauCeti.GLSymplecticFin

universe u

variable {R : Type u} [CommRing R] {m : ℕ}

/-- **A coordinate diagonal Levi element is a product of six long-root elements.** This is the
usual rank-one `SL₂` identity, embedded in the two symplectic coordinates indexed by `i`. -/
theorem leviHom_diagGL_mulSingle (i : Fin m) (a : Rˣ) :
    leviHom (GeneralLinearGroup.diagonal (Pi.mulSingle i a)) =
      positiveLongRootTransvectionUnit i (a : R) *
        negativeLongRootTransvectionUnit i (-((a⁻¹ : Rˣ) : R)) *
        positiveLongRootTransvectionUnit i (a : R) *
        positiveLongRootTransvectionUnit i (-1) *
        negativeLongRootTransvectionUnit i 1 *
        positiveLongRootTransvectionUnit i (-1) := by
  apply (mulEquivGLSymplectic m R).injective
  apply Subtype.ext
  have hpq : (Sum.inl i : Fin m ⊕ Fin m) ≠ Sum.inr i := Sum.inl_ne_inr
  have hinv :
      (((GeneralLinearGroup.diagonal (Pi.mulSingle i a))⁻¹ : GL (Fin m) R) : Matrix (Fin m)
          (Fin m) R) =
        Matrix.diagonal fun j =>
          ((((Pi.mulSingle i a : Fin m → Rˣ) j)⁻¹ : Rˣ) : R) := by
    rw [← map_inv GeneralLinearGroup.diagonal, GeneralLinearGroup.coe_diagonal_apply]
    ext r s
    simp [Matrix.diagonal_apply, Pi.mulSingle_apply]
  have hdiag :
      ((GLSymplectic.leviHom (GeneralLinearGroup.diagonal (Pi.mulSingle i a)) : GLSymplectic
          (Fin m) R) :
          GL (Fin m ⊕ Fin m) R) =
        (Matrix.SpecialLinearGroup.diag2nUnit hpq a).toGL := by
    apply Matrix.GeneralLinearGroup.ext
    intro r s
    rw [GLSymplectic.coe_leviHom]
    rcases r with r | r <;> rcases s with s | s
    · by_cases hrs : r = s <;> by_cases hri : r = i <;>
        simp_all [Pi.mulSingle_apply]
    · simp
    · simp
    · rw [Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, hinv]
      by_cases hrs : r = s <;> by_cases hri : r = i <;> by_cases hsi : s = i <;>
        simp_all [Matrix.diagonal_apply, Pi.mulSingle_apply, eq_comm]
  have hpositive (c : R) :
      ((mulEquivGLSymplectic m R (positiveLongRootTransvectionUnit i c) :
          GLSymplectic (Fin m) R) : GL (Fin m ⊕ Fin m) R) =
        transvectionUnit hpq c := by
    rw [coe_mulEquivGLSymplectic, coe_positiveLongRootTransvectionUnit,
      reindexGL_transvectionUnit]
  have hnegative (c : R) :
      ((mulEquivGLSymplectic m R (negativeLongRootTransvectionUnit i c) :
          GLSymplectic (Fin m) R) : GL (Fin m ⊕ Fin m) R) =
        transvectionUnit hpq.symm c := by
    rw [coe_mulEquivGLSymplectic, coe_negativeLongRootTransvectionUnit,
      reindexGL_transvectionUnit]
  -- Expose the underlying general-linear equality so the transported Levi element and root
  -- elements rewrite through their coercion lemmas.
  change
    ((mulEquivGLSymplectic m R
        (leviHom (GeneralLinearGroup.diagonal (Pi.mulSingle i a))) : GLSymplectic (Fin m) R) :
      GL (Fin m ⊕ Fin m) R) = _
  rw [mulEquivGLSymplectic_leviHom]
  rw [hdiag]
  have hdecomp := congrArg Matrix.SpecialLinearGroup.toGL
    (Matrix.SpecialLinearGroup.diag2nUnit_decompose hpq a)
  simpa only [map_mul, Subgroup.coe_mul, hpositive, hnegative,
    TauCeti.toGL_transvection_eq_transvectionUnit]
    using hdecomp

/-- A subgroup containing both long-root subgroups at every coordinate contains the entire
diagonal general-linear Levi subgroup. -/
theorem leviHom_diagGL_mem_of_long
    (H : Subgroup (GLSymplecticFin m R))
    (hpositive : ∀ (i : Fin m) (c : R), positiveLongRootTransvectionUnit i c ∈ H)
    (hnegative : ∀ (i : Fin m) (c : R), negativeLongRootTransvectionUnit i c ∈ H)
    (s : Fin m → Rˣ) : leviHom (GeneralLinearGroup.diagonal s) ∈ H := by
  let P : Subgroup (Fin m → Rˣ) := H.comap (leviHom.comp GeneralLinearGroup.diagonal)
  have hsingle (i : Fin m) : Pi.mulSingle i (s i) ∈ P := by
    rw [Subgroup.mem_comap, MonoidHom.comp_apply, leviHom_diagGL_mulSingle]
    exact H.mul_mem
      (H.mul_mem
        (H.mul_mem
          (H.mul_mem
            (H.mul_mem (hpositive i (s i)) (hnegative i (-(((s i)⁻¹ : Rˣ) : R))))
            (hpositive i (s i)))
          (hpositive i (-1)))
        (hnegative i 1))
      (hpositive i (-1))
  exact Subgroup.mem_comap.mp (Subgroup.pi_mem_of_mulSingle_mem s hsingle)

end TauCeti.GLSymplecticFin
