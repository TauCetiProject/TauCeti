/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Algebra.Module.Lattice.Full
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.ZLattice.ComapIndex
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# The index of a frame lattice in its preimage under `1 - 2 β z`

Let `K` be a number field, `g ∈ GL_n(𝔸_f)` and `Λ = Kⁿ ∩ g Ôⁿ` its frame lattice
(`Matrix.GeneralLinearGroup.frameLattice`). It spans `Kⁿ` over `ℚ`, so it is a full `ℤ`-lattice
of the `ℚ`-vector space `Kⁿ`. For any `B ∈ M_n(K)` mapping `Λ` into itself, `Λ` has index
`|N_{K/ℚ}(det B)|` in `B⁻¹ Λ`: by `Submodule.relIndex_comap_eq_abs_det` the index is the absolute
value of the determinant of `B` over `ℚ`, which is the norm of its determinant over `K`
(`LinearMap.det_restrictScalars`).

If `z ∈ M_n(K)` is integral in the frame `g` and `β ∈ 𝓞_K`, then `B = 1 - 2 β z` maps `Λ` into
itself; on `Λ` it is `1 - 2 A` with `A` integral, so its determinant over `ℤ` is odd, hence
nonzero.

## Main results

* `Matrix.GeneralLinearGroup.span_rat_frameLattice_eq_top`: `Kⁿ ∩ g Ôⁿ` spans `Kⁿ` over `ℚ`.
* `Matrix.GeneralLinearGroup.relIndex_comap_mulVec_eq_abs_norm_det`: for `B` preserving `Λ`,
  `[B⁻¹ Λ : Λ] = |N_{K/ℚ}(det B)|`.
* `Matrix.GeneralLinearGroup.one_sub_two_mul_smul_mulVec_mem_frameLattice`: `1 - 2 β z` preserves
  `Λ`.
* `Matrix.GeneralLinearGroup.det_one_sub_two_mul_smul_ne_zero`: `det (1 - 2 β z) ≠ 0`.
* `Matrix.GeneralLinearGroup.relIndex_comap_one_sub_two_mul_smul_eq_abs_norm_det`: the index of `Λ`
  in its preimage under `1 - 2 β z` is `|N_{K/ℚ}(det (1 - 2 β z))|`.

## Provenance

Adapted from `New.Variety.relIndex_comap_one_sub_two_smul` and the private lemmas before it
(`det_realVecAction`, `det_ne_zero_of_eq_one_add_neg_two_smul`,
`realVecAction_one_sub_two_smul_mem_and_det_ne_zero`) in `src/Lib/Shimura/Transfer/Lefschetz.lean`
of leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
The source computes the index on the real points `(K ⊗ ℝ)ⁿ` through real determinants and the
product of the `σ (det B)` over the complex embeddings of a CM field; here the index is computed
in `Kⁿ` over `ℚ`, for any number field and any `B` preserving `Λ`, as the absolute value of the
norm.
-/

public section

noncomputable section

open Module

namespace Matrix.GeneralLinearGroup

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

variable {K : Type*} [Field K] [NumberField K] {n : Type*} [Fintype n] [DecidableEq n]

/-- `Kⁿ ∩ g Ôⁿ` spans `Kⁿ` over `ℚ`: every vector has a nonzero integer multiple in it, as it
spans `Kⁿ` over `K`. -/
theorem span_rat_frameLattice_eq_top (g : GL n (FiniteAdeleRing (𝓞 K) K)) :
    Submodule.span ℚ (g.frameLattice : Set (n → K)) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨m, hm0, hm⟩ := Submodule.exists_zsmul_mem_of_mem_span
    (g.span_frameLattice_eq_top ▸ Submodule.mem_top : y ∈ Submodule.span K _)
  rw [← inv_smul_smul₀ (Int.cast_ne_zero.mpr hm0 : (m : ℚ) ≠ 0) y, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hm)

/-- `Kⁿ ∩ g Ôⁿ` is a full `ℤ`-lattice of the `ℚ`-vector space `Kⁿ`. -/
instance isFullLattice_restrictScalars_frameLattice (g : GL n (FiniteAdeleRing (𝓞 K) K)) :
    (g.frameLattice.restrictScalars ℤ).IsFullLattice ℚ where
  toIsLattice := Submodule.IsLattice.of_fg ℚ g.fg_frameLattice.restrictScalars
  span_eq_top := g.span_rat_frameLattice_eq_top

/-- **The index of a frame lattice in its preimage.** If `B ∈ M_n(K)` maps `Λ = Kⁿ ∩ g Ôⁿ` into
itself, then `Λ` has index `|N_{K/ℚ}(det B)|` in `B⁻¹ Λ` (`0` when `det B = 0`). -/
theorem relIndex_comap_mulVec_eq_abs_norm_det {g : GL n (FiniteAdeleRing (𝓞 K) K)}
    (B : Matrix n n K) (hB : ∀ y ∈ g.frameLattice, B *ᵥ y ∈ g.frameLattice) :
    ((g.frameLattice.toAddSubgroup.relIndex
      (g.frameLattice.toAddSubgroup.comap B.mulVecLin.toAddMonoidHom) : ℕ) : ℚ) =
      |Algebra.norm ℚ B.det| := by
  set L := g.frameLattice.restrictScalars ℤ
  set f := B.mulVecLin.restrictScalars ℚ
  have hL : L.toAddSubgroup = g.frameLattice.toAddSubgroup := by
    ext y
    simp [L]
  have hfL : (L.comap (f.restrictScalars ℤ)).toAddSubgroup =
      g.frameLattice.toAddSubgroup.comap B.mulVecLin.toAddMonoidHom := by
    ext y
    simp [L, f]
  rw [← hfL, ← hL, Submodule.relIndex_comap_eq_abs_det L fun y hy ↦ hB y hy,
    LinearMap.det_restrictScalars, Matrix.det_mulVecLin]

omit [NumberField K] in
/-- `(1 - 2 β z) y = y - 2 (β z) y`, with the `-2` acting through `ℤ`. -/
private theorem one_sub_two_mul_smul_mulVec (β : 𝓞 K) (z : Matrix n n K) (y : n → K) :
    (1 - (2 * (β : K)) • z) *ᵥ y = y + (-2 : ℤ) • (((β : K) • z) *ᵥ y) := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
  module

/-- If `z ∈ M_n(K)` is integral in the frame `g` (`g⁻¹ z g` has integral entries) and `β` is an
integer of `K`, then `B = 1 - 2 β z` maps `Λ = Kⁿ ∩ g Ôⁿ` into itself. -/
theorem one_sub_two_mul_smul_mulVec_mem_frameLattice {g : GL n (FiniteAdeleRing (𝓞 K) K)}
    {z : Matrix n n K}
    (hz : ∀ i j, ((↑g⁻¹ : Matrix n n (FiniteAdeleRing (𝓞 K) K)) *
      z.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)) *
        (↑g : Matrix n n (FiniteAdeleRing (𝓞 K) K))) i j ∈ integralAdeles (𝓞 K) K)
    (β : 𝓞 K) {y : n → K} (hy : y ∈ g.frameLattice) :
    (1 - (2 * (β : K)) • z) *ᵥ y ∈ g.frameLattice := by
  have hzy : ((β : K) • z) *ᵥ y ∈ g.frameLattice := by
    rw [smul_mulVec, algebraMap_smul]
    exact g.frameLattice.smul_mem β (mulVec_mem_frameLattice hz hy)
  rw [one_sub_two_mul_smul_mulVec]
  exact g.frameLattice.add_mem hy (g.frameLattice.toAddSubgroup.zsmul_mem hzy _)

/-- If `z ∈ M_n(K)` is integral in the frame `g` and `β` is an integer of `K`, then
`det (1 - 2 β z) ≠ 0`: on `Λ = Kⁿ ∩ g Ôⁿ` the map is `1 - 2 A` with `A` integral, whose
determinant over `ℤ` is odd. -/
theorem det_one_sub_two_mul_smul_ne_zero {g : GL n (FiniteAdeleRing (𝓞 K) K)}
    {z : Matrix n n K}
    (hz : ∀ i j, ((↑g⁻¹ : Matrix n n (FiniteAdeleRing (𝓞 K) K)) *
      z.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)) *
        (↑g : Matrix n n (FiniteAdeleRing (𝓞 K) K))) i j ∈ integralAdeles (𝓞 K) K)
    (β : 𝓞 K) :
    (1 - (2 * (β : K)) • z).det ≠ 0 := by
  set L := g.frameLattice.restrictScalars ℤ
  have : Module.Free ℤ L := Submodule.IsLattice.free ℚ L
  have : Module.Finite ℤ L := Submodule.IsLattice.finite ℚ L
  set f := (1 - (2 * (β : K)) • z).mulVecLin.restrictScalars ℚ
  have hf : ∀ y ∈ L, f y ∈ L := fun y hy ↦ one_sub_two_mul_smul_mulVec_mem_frameLattice hz β hy
  have hzL : ∀ y ∈ L, (((β : K) • z).mulVecLin.restrictScalars ℚ) y ∈ L := fun y hy ↦ by
    rw [LinearMap.restrictScalars_apply, mulVecLin_apply, smul_mulVec, algebraMap_smul]
    exact g.frameLattice.smul_mem β (mulVec_mem_frameLattice hz hy)
  set A := ((((β : K) • z).mulVecLin.restrictScalars ℚ).restrictScalars ℤ).restrict hzL
  -- on `L`, `f = 1 - 2 A`, whose determinant over `ℤ` is odd
  have hG : (f.restrictScalars ℤ).restrict hf = 1 + (-2 : ℤ) • A := by
    refine LinearMap.ext fun y ↦ Subtype.ext ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, Submodule.coe_add,
      Submodule.coe_smul]
    -- `restrict`, both `restrictScalars` and `mulVecLin` are definitionally `*ᵥ` on the
    -- underlying vectors; `hf` is stated for `f`, so they cannot be rewritten away
    change (1 - (2 * (β : K)) • z) *ᵥ (y : n → K) =
      (y : n → K) + (-2 : ℤ) • (((β : K) • z) *ᵥ (y : n → K))
    exact one_sub_two_mul_smul_mulVec β z y
  have hdetZ : LinearMap.det ((f.restrictScalars ℤ).restrict hf) ≠ 0 := by
    let b := Module.Free.chooseBasis ℤ L
    rw [hG, ← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_one, map_smul,
      det_one_add_smul]
    omega
  -- the determinant over `ℤ` is that of `f` over `ℚ`, the norm of `det (1 - 2 β z)`
  have hcast : ((LinearMap.det ((f.restrictScalars ℤ).restrict hf) : ℤ) : ℚ) =
      Algebra.norm ℚ (1 - (2 * (β : K)) • z).det := by
    rw [← Matrix.det_mulVecLin, ← LinearMap.det_restrictScalars]
    exact (LinearMap.det_eq_algebraMap_det_of_isFullLattice f ((f.restrictScalars ℤ).restrict hf)
      fun _ ↦ rfl).symm
  intro h0
  rw [h0, Algebra.norm_zero] at hcast
  exact hdetZ (by exact_mod_cast hcast)

/-- **The index of a frame lattice in its preimage under `1 - 2 β z`.** If `z ∈ M_n(K)` is
integral in the frame `g` and `β` is an integer of `K`, then `Λ = Kⁿ ∩ g Ôⁿ` has index
`|N_{K/ℚ}(det (1 - 2 β z))|` in its preimage under `1 - 2 β z`, which is nonzero
(`Matrix.GeneralLinearGroup.det_one_sub_two_mul_smul_ne_zero`). -/
theorem relIndex_comap_one_sub_two_mul_smul_eq_abs_norm_det
    {g : GL n (FiniteAdeleRing (𝓞 K) K)} {z : Matrix n n K}
    (hz : ∀ i j, ((↑g⁻¹ : Matrix n n (FiniteAdeleRing (𝓞 K) K)) *
      z.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)) *
        (↑g : Matrix n n (FiniteAdeleRing (𝓞 K) K))) i j ∈ integralAdeles (𝓞 K) K)
    (β : 𝓞 K) :
    ((g.frameLattice.toAddSubgroup.relIndex (g.frameLattice.toAddSubgroup.comap
      (1 - (2 * (β : K)) • z).mulVecLin.toAddMonoidHom) : ℕ) : ℚ) =
      |Algebra.norm ℚ (1 - (2 * (β : K)) • z).det| :=
  relIndex_comap_mulVec_eq_abs_norm_det _ fun _ hy ↦
    one_sub_two_mul_smul_mulVec_mem_frameLattice hz β hy

end Matrix.GeneralLinearGroup
