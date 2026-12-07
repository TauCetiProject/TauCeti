/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

/-!
# The symmetric form on the root lattice of a Cartan datum

Pairing a linear combination of roots with a linear combination of the associated toral directions
gives the symmetric integral form with entries `dᵢ aᵢⱼ`. This form determines the braiding between
homogeneous degrees in Lusztig's half algebra.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.1.
-/

public section

namespace TauCeti.CartanDatum

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum I X Y)

/-- The symmetric form on the root lattice, with matrix `dᵢ aᵢⱼ` in the simple roots. -/
noncomputable def rootForm : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) →ₗ[ℤ] ℤ :=
  D.pairing.compl₁₂ (Finsupp.linearCombination ℤ D.root)
    (Finsupp.linearCombination ℤ D.simpleTorus)

/-- The form pairs the root combination of the first degree with the toral direction of the
second degree. -/
theorem rootForm_apply (μ ν : I →₀ ℤ) :
    D.rootForm μ ν = D.pairing (Finsupp.linearCombination ℤ D.root μ)
      (Finsupp.linearCombination ℤ D.simpleTorus ν) :=
  LinearMap.compl₁₂_apply ..

/-- The value of the form on two simple roots, with arbitrary integer coefficients. -/
@[simp]
theorem rootForm_single_single (i j : I) (m n : ℤ) :
    D.rootForm (Finsupp.single i m) (Finsupp.single j n) =
      m * n * ((D.symmetrizer i : ℤ) * D.cartan i j) := by
  simp [rootForm_apply, D.pairing_root_simpleTorus, mul_left_comm, mul_assoc]

/-- Symmetrizability of the Cartan matrix makes the root form symmetric. -/
theorem rootForm_comm (μ ν : I →₀ ℤ) : D.rootForm μ ν = D.rootForm ν μ := by
  have h : D.rootForm = D.rootForm.flip := by
    refine Finsupp.lhom_ext fun i m => Finsupp.lhom_ext fun j n => ?_
    simp only [LinearMap.flip_apply, rootForm_single_single]
    rw [D.symmetrizer_mul_cartan i j, mul_comm m n]
  exact DFunLike.congr_fun (DFunLike.congr_fun h μ) ν

/-- The square norm of every root-lattice element is even. -/
theorem two_dvd_rootForm_self (ν : I →₀ ℤ) : 2 ∣ D.rootForm ν ν := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν =>
    obtain ⟨m, hm⟩ := hμ
    obtain ⟨n, hn⟩ := hν
    refine ⟨m + n + D.rootForm μ ν, ?_⟩
    simp only [map_add, LinearMap.add_apply, ← D.rootForm_comm μ ν, hm, hn]
    omega
  | single i n =>
    refine ⟨n * n * D.symmetrizer i, ?_⟩
    simp only [rootForm_single_single, D.cartan_apply_self]
    ring

local notation "toRootLattice" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

/-- In positive degrees the root form is the weighted sum of the simple-coroot pairings,
with the symmetrizer weighting the second degree. -/
theorem rootForm_natCast (μ ν : I →₀ ℕ) :
    D.rootForm (toRootLattice μ) (toRootLattice ν) =
      Finsupp.weight (fun i => (D.symmetrizer i : ℤ) * Finsupp.weight (D.cartan i) μ) ν := by
  have h (i : I) (n : ℤ) :
      ((D.rootForm.flip (Finsupp.single i n)).toAddMonoidHom.comp toRootLattice) =
        Finsupp.weight (fun j => n * ((D.symmetrizer i : ℤ) * D.cartan i j)) := by
    apply Finsupp.addHom_ext
    intro j m
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, Nat.coe_castAddMonoidHom,
      rootForm_single_single, D.symmetrizer_mul_cartan j i, Finsupp.weight_single, nsmul_eq_mul]
    ring
  suffices he :
      (D.rootForm (toRootLattice μ)).toAddMonoidHom.comp toRootLattice =
        Finsupp.weight (fun i => (D.symmetrizer i : ℤ) * Finsupp.weight (D.cartan i) μ) from
    DFunLike.congr_fun he ν
  apply Finsupp.addHom_ext
  intro i n
  have hi := DFunLike.congr_fun (h i (n : ℤ)) μ
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply,
    Finsupp.mapRange.addMonoidHom_apply, Nat.coe_castAddMonoidHom] at hi
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, Nat.coe_castAddMonoidHom,
    Finsupp.weight_single, nsmul_eq_mul]
  rw [hi]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

end TauCeti.CartanDatum
