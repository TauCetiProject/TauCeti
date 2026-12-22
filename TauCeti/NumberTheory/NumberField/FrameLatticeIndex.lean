/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# The index of a frame lattice in its preimage under `1 - 2 β z`

Let `K` be a number field, `g ∈ GL_n(𝔸_f)` and `Λ = Kⁿ ∩ g Ôⁿ` its frame lattice
(`Matrix.GeneralLinearGroup.frameLattice`). If `z ∈ M_n(K)` is integral in the frame `g` and
`β ∈ 𝓞_K`, then `B = 1 - 2 β z` maps `Λ` into itself; on `Λ` it is `1 - 2 A` with `A` integral, so
its determinant over `ℤ` is odd, hence nonzero, and `Λ` has index `|N_{K/ℚ}(det B)|` in `B⁻¹ Λ`.

The index is computed for any finitely generated subgroup `L` spanning a `ℚ`-vector space `V`
and any `f` preserving `L`: `[f⁻¹ L : L] = [L : f L]` is the absolute value of the determinant of
`f` on `L` over `ℤ` (`Submodule.natCard_quotient_comap_eq_index_range_restrict_of_bijective`,
`LinearMap.index_range_eq_natAbs_det_toMatrix`), which is its determinant over `ℚ`, as `L` is a
full lattice (`LinearMap.det_eq_algebraMap_det_of_isFullLattice`). Over `Kⁿ` the determinant
over `ℚ` of a `K`-linear map is the norm of its determinant over `K`
(`LinearMap.det_restrictScalars`).

## Main results

* `Submodule.relIndex_comap_eq_natAbs_det`: a spanning lattice has index `|det f|` in `f⁻¹ L`.
* `Matrix.GeneralLinearGroup.span_rat_frameLattice_eq_top`: `Kⁿ ∩ g Ôⁿ` spans `Kⁿ` over `ℚ`.
* `Matrix.GeneralLinearGroup.relIndex_comap_one_sub_two_smul`: `B = 1 - 2 β z` preserves
  `Kⁿ ∩ g Ôⁿ`, `det B ≠ 0`, and the index of the lattice in its preimage is `|N_{K/ℚ}(det B)|`.

## Provenance

Adapted from `New.Variety.relIndex_comap_one_sub_two_smul` and the private lemmas before it
(`det_realVecAction`, `det_ne_zero_of_eq_one_add_neg_two_smul`,
`realVecAction_one_sub_two_smul_mem_and_det_ne_zero`) in `src/Lib/Shimura/Transfer/Lefschetz.lean`
of leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
The source computes the index on the real points `(K ⊗ ℝ)ⁿ` through real determinants and the
product of the `σ (det B)` over the complex embeddings of a CM field; here the index is computed
in `Kⁿ` over `ℚ`, for any number field, as the absolute value of the norm.
-/

public section

noncomputable section

open Module

namespace Submodule

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **The index of a lattice in its preimage.** Let `L` be a finitely generated subgroup of a
`ℚ`-vector space `V` spanning `V`, and `f` a `ℚ`-linear endomorphism of `V` with nonzero
determinant preserving `L`. Then `L` has index `|det f|` in `f⁻¹ L`, with the determinant taken
on `L` over `ℤ`. -/
theorem relIndex_comap_eq_natAbs_det {L : Submodule ℤ V} [Module.Finite ℤ L]
    (hL : span ℚ (L : Set V) = ⊤) {f : V →ₗ[ℚ] V} (hf : ∀ y ∈ L, f y ∈ L)
    (hdet : LinearMap.det f ≠ 0) :
    L.toAddSubgroup.relIndex (L.comap (f.restrictScalars ℤ)).toAddSubgroup =
      (LinearMap.det ((f.restrictScalars ℤ).restrict hf)).natAbs := by
  have := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ V
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := L)).mp inferInstance
  have : FiniteDimensional ℚ V :=
    ⟨by rw [← hL, ← hs, span_span_of_tower]; exact ⟨s, rfl⟩⟩
  let b := Module.Free.chooseBasis ℤ L
  have h := L.natCard_quotient_comap_eq_index_range_restrict_of_bijective
    (g := f.restrictScalars ℤ) hf (LinearMap.equivOfDetNeZero f hdet).bijective
  rw [LinearMap.index_range_eq_natAbs_det_toMatrix b b, LinearMap.det_toMatrix] at h
  rw [← Submodule.natCard_quotient_submoduleOf]
  exact h

end Submodule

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

/-- **The index of a frame lattice in its preimage under `1 - 2 β z`.** If `z ∈ M_n(K)` is
integral in the frame `g` (`g⁻¹ z g` has integral entries) and `β` is an integer of `K`, then
`B = 1 - 2 β z` maps `Λ = Kⁿ ∩ g Ôⁿ` into itself, `det B ≠ 0`, and `Λ` has index
`|N_{K/ℚ}(det B)|` in `B⁻¹ Λ`. -/
theorem relIndex_comap_one_sub_two_smul {g : GL n (FiniteAdeleRing (𝓞 K) K)}
    {z : Matrix n n K}
    (hz : ∀ i j, ((↑g⁻¹ : Matrix n n (FiniteAdeleRing (𝓞 K) K)) *
      z.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)) *
        (↑g : Matrix n n (FiniteAdeleRing (𝓞 K) K))) i j ∈ integralAdeles (𝓞 K) K)
    (β : 𝓞 K) :
    (∀ y ∈ g.frameLattice, (1 - ((2 * β : 𝓞 K) : K) • z) *ᵥ y ∈ g.frameLattice) ∧
      (1 - ((2 * β : 𝓞 K) : K) • z).det ≠ 0 ∧
      ((g.frameLattice.toAddSubgroup.relIndex (g.frameLattice.toAddSubgroup.comap
        (1 - ((2 * β : 𝓞 K) : K) • z).mulVecLin.toAddMonoidHom) : ℕ) : ℚ) =
        |Algebra.norm ℚ (1 - ((2 * β : 𝓞 K) : K) • z).det| := by
  set B := 1 - ((2 * β : 𝓞 K) : K) • z
  set L := g.frameLattice.restrictScalars ℤ
  have : Module.Finite ℤ L := Module.Finite.iff_fg.mpr g.fg_frameLattice.restrictScalars
  have hzL {y : n → K} (hy : y ∈ g.frameLattice) : (((β : 𝓞 K) : K) • z) *ᵥ y ∈ g.frameLattice := by
    rw [smul_mulVec, algebraMap_smul]
    exact g.frameLattice.smul_mem β (mulVec_mem_frameLattice hz hy)
  have hBy (y : n → K) : B *ᵥ y = y + (-2 : ℤ) • ((((β : 𝓞 K) : K) • z) *ᵥ y) := by
    have h2 : ((2 * β : 𝓞 K) : K) = 2 * (β : K) := by simp [map_ofNat]
    rw [sub_mulVec, one_mulVec, smul_mulVec, smul_mulVec, h2]
    module
  have hBL (y : n → K) (hy : y ∈ g.frameLattice) : B *ᵥ y ∈ g.frameLattice := by
    rw [hBy]
    exact g.frameLattice.add_mem hy (g.frameLattice.toAddSubgroup.zsmul_mem (hzL hy) _)
  set f := B.mulVecLin.restrictScalars ℚ
  have hf : ∀ y ∈ L, f y ∈ L := fun y hy ↦ hBL y hy
  have hfA : ∀ y ∈ L, (((((β : 𝓞 K) : K) • z).mulVecLin).restrictScalars ℚ) y ∈ L :=
    fun y hy ↦ hzL hy
  set A := ((((((β : 𝓞 K) : K) • z).mulVecLin).restrictScalars ℚ).restrictScalars ℤ).restrict
    hfA
  have hdetZ : LinearMap.det ((f.restrictScalars ℤ).restrict hf) ≠ 0 := by
    have hG : (f.restrictScalars ℤ).restrict hf = 1 + (-2 : ℤ) • A := by
      exact LinearMap.ext fun y ↦ Subtype.ext (hBy y)
    have := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ (n → K)
    have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
    let b := Module.Free.chooseBasis ℤ L
    rw [hG, ← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_one, map_smul,
      det_one_add_smul]
    omega
  have : L.IsFullLattice ℚ :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ (Module.Finite.iff_fg.mp ‹_›)
      span_eq_top := g.span_rat_frameLattice_eq_top }
  have : Module.Free ℤ L := Submodule.IsLattice.free ℚ L
  have hcast : ((LinearMap.det ((f.restrictScalars ℤ).restrict hf) : ℤ) : ℚ) = LinearMap.det f :=
    (LinearMap.det_eq_algebraMap_det_of_isFullLattice f ((f.restrictScalars ℤ).restrict hf)
      fun _ ↦ rfl).symm
  have hdetQ : LinearMap.det f = Algebra.norm ℚ B.det := by
    rw [LinearMap.det_restrictScalars, Matrix.det_mulVecLin]
  have hfdet : LinearMap.det f ≠ 0 := by
    rw [← hcast]
    exact Int.cast_ne_zero.mpr hdetZ
  refine ⟨hBL, fun h0 ↦ hfdet (by rw [hdetQ, h0, Algebra.norm_zero]), ?_⟩
  have h := Submodule.relIndex_comap_eq_natAbs_det (g.span_rat_frameLattice_eq_top) hf hfdet
  change ((L.toAddSubgroup.relIndex (L.comap (f.restrictScalars ℤ)).toAddSubgroup : ℕ) : ℚ) = _
  rw [h, Nat.cast_natAbs, Int.cast_abs, hcast, hdetQ]

end Matrix.GeneralLinearGroup
