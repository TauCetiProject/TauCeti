/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.StrongApproximation
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
import TauCeti.Topology.Instances.Matrix.Prod

/-!
# Strong approximation omitting finite places, in archimedean and finite components

Let `K` be a number field and `S` a nonempty set of finite places. Strong approximation omitting
`S` for matrices (`NumberField.AdeleRing.dense_range_inv_mul_map_algebraMap_add_supported`) is
stated on matrices over the adele ring. Here it is read on pairs `(c_∞, c_f)` of a matrix over the
infinite adeles and a matrix over the finite adeles, with the translation by `x = (x_∞, x_f)`
taken in each component and the finite matrices supported on `S` written as the matrices `u` with
`e_S • u = u`, for the idempotent `e_S` of `S` (`IsDedekindDomain.FiniteAdeleRing.indicatorOne`).
This is the form in which adelic group elements are parametrized by archimedean and finite
components.

## Main results

* `NumberField.AdeleRing.dense_prod_inv_mul_map_algebraMap_add_supported`: the pairs
  `(x_∞⁻¹ ξ, x_f⁻¹ ξ + u)`, with `ξ` rational and `u` finite and supported on `S`, are dense.
-/

public section

noncomputable section

open IsDedekindDomain HeightOneSpectrum Matrix
open scoped NumberField NumberField.AdeleRing

namespace NumberField.AdeleRing

variable {K : Type*} [Field K] [NumberField K]

/-- **Strong approximation omitting finite places, in archimedean and finite components.** For a
nonempty set `S` of finite places and `x = (x_∞, x_f)`, the pairs `(x_∞⁻¹ ξ, x_f⁻¹ ξ + u)`, with
`ξ` a matrix over `K` and `u` a matrix over the finite adeles supported on `S`, are dense in the
pairs of matrices over the infinite and the finite adeles. -/
theorem dense_prod_inv_mul_map_algebraMap_add_supported {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Nonempty)
    (x : GL ι (InfiniteAdeleRing K) × GL ι 𝔸ᶠ[K]) :
    Dense {c : Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K] | ∃ (ξ : Matrix ι κ K)
      (u : Matrix ι κ 𝔸ᶠ[K]), FiniteAdeleRing.indicatorOne (K := K) S • u = u ∧
        c = ((x.1 : Matrix ι ι _)⁻¹ * ξ.map (algebraMap K _),
          (x.2 : Matrix ι ι _)⁻¹ * ξ.map (algebraMap K _) + u)} := by
  let h := Matrix.prodHomeomorph ι κ (InfiniteAdeleRing K) 𝔸ᶠ[K]
  let Φ (M : Matrix ι κ 𝔸[K]) : Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K] :=
    ((x.1 : Matrix ι ι _)⁻¹ * (h M).1, (x.2 : Matrix ι ι _)⁻¹ * (h M).2)
  have hΦ : Continuous Φ :=
    (continuous_const.matrix_mul (continuous_fst.comp h.continuous)).prodMk
      (continuous_const.matrix_mul (continuous_snd.comp h.continuous))
  have hsurj : Function.Surjective Φ := fun c ↦ by
    refine ⟨h.symm ((x.1 : Matrix ι ι _) * c.1, (x.2 : Matrix ι ι _) * c.2), ?_⟩
    simp only [Φ, Homeomorph.apply_symm_apply, ← Matrix.mul_assoc, ← coe_units_inv,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  -- Transport the dense set of `dense_range_inv_mul_map_algebraMap_add_supported` for `x = 1`
  -- by `Φ`; the finite component of an adele supported on `S` is supported on `S`.
  refine (hsurj.denseRange.dense_image hΦ
    (dense_range_inv_mul_map_algebraMap_add_supported (κ := κ) hS 1)).mono ?_
  rintro _ ⟨_, ⟨_, ⟨ξ, rfl⟩, u, hu, rfl⟩, rfl⟩
  refine ⟨ξ, (x.2 : Matrix ι ι _)⁻¹ * (h u).2, ?_, ?_⟩
  · rw [← Matrix.mul_smul]
    congr 1
    refine Matrix.ext fun i k ↦ FiniteAdeleRing.ext (R := 𝓞 K) K fun v ↦ ?_
    by_cases hv : v ∈ S
    · simp [h, FiniteAdeleRing.indicatorOne_apply_of_mem hv]
    · simp [h, FiniteAdeleRing.indicatorOne_apply_of_notMem hv,
        (mem_supported.mp (hu i k)).2 v hv]
  · simp only [Φ, inv_one, Units.val_one, Matrix.one_mul, ← Matrix.mul_add]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 1 <;> ext i k
    · simp [h, (mem_supported.mp (hu i k)).1]
    · simp [h]

end NumberField.AdeleRing
