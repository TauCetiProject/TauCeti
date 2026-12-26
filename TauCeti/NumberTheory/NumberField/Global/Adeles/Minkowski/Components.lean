/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.ProfileBases
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Bases of a given profile by archimedean and finite components

Reduction theory for `GL_n` over the adeles of a number field `K` gives, for each `y ∈ GL_n(𝔸)`,
rational bases `Y` of a profile `x ∈ ℤ^n` (`Matrix.GeneralLinearGroup.profileBases`):
`y⁻¹ Y δ_x⁻¹` lies in a compact set `M`, where `δ_x` is the dyadic diagonal. This file writes
this in the components `𝔸 = K_∞ × 𝔸_f`: `Y = y_∞ A₁ δ_x` over `K_∞` and `Y = y_f A₂` over `𝔸_f`,
for a pair `(A₁, A₂)` in the image of `M`.

## Main results

* `Matrix.GeneralLinearGroup.exists_mem_image_map_eq_of_mem_profileBases`: a basis of profile `x`
  by components.
* `Matrix.GeneralLinearGroup.exists_isCompact_forall_exists_map_eq`: Minkowski bases by
  components, with compact sets `M₁ ⊆ GL_n(K_∞)` and `M₂ ⊆ GL_n(𝔸_f)` for all pairs `(a, x)`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.
* Adapted from `New.Core.profileBases` in `src/Lib/Adelic/Reduction/MinkowskiTheorems.lean` and
  from `New.Core.exists_isCompact_profileBases` and the component step of
  `New.exists_isBoundedDualBasis` in `src/Lib/Adelic/Reduction/FiniteVolume.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated there
  for CM fields; here `K` is any number field.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace Matrix.GeneralLinearGroup

open TauCeti TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A basis of profile `x` by components.** If `Y` is a rational basis of profile `x` at `y` for
`M`, then `Y = y_∞ A₁ δ_x` over `K_∞` and `Y = y_f A₂` over `𝔸_f`, for a pair `(A₁, A₂)` in the
image of `M` in `GL_n(K_∞) × GL_n(𝔸_f)`. -/
theorem exists_mem_image_map_eq_of_mem_profileBases {M : Set (GL ι 𝔸[K])} {x : ι → ℤ}
    {y : GL ι 𝔸[K]} {Y : GL ι K} (hY : Y ∈ profileBases M x y) :
    ∃ A ∈ prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K] '' M,
      map (algebraMap K (InfiniteAdeleRing K)) Y =
          (prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K] y).1 * A.1 * (dyadicDiagonal K x).1 ∧
        map (algebraMap K 𝔸ᶠ[K]) Y = (prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K] y).2 * A.2 := by
  let π := prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K]
  have h : (map (algebraMap K (InfiniteAdeleRing K)) Y, map (algebraMap K 𝔸ᶠ[K]) Y) =
      π y * π (y⁻¹ * map (algebraMap K 𝔸[K]) Y *
        (GeneralLinearGroup.diagonal fun i ↦ twoInf K ^ x i)⁻¹) * dyadicDiagonal K x := by
    have hYπ : π (map (algebraMap K 𝔸[K]) Y) =
        (map (algebraMap K (InfiniteAdeleRing K)) Y, map (algebraMap K 𝔸ᶠ[K]) Y) :=
      prodEquiv_apply ..
    rw [map_mul, map_mul, map_inv, map_inv, hYπ, dyadicDiagonal_def]
    simp only [π, mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]
  exact ⟨_, ⟨_, mem_profileBases.1 hY, rfl⟩, congrArg Prod.fst h,
    (congrArg Prod.snd h).trans (by rw [Prod.snd_mul, Prod.snd_mul, dyadicDiagonal_snd, mul_one])⟩

variable (K ι) in
/-- **Minkowski bases by components.** There are compact sets `M₁ ⊆ GL_n(K_∞)` and
`M₂ ⊆ GL_n(𝔸_f)` such that every pair `(a, x) ∈ GL_n(K_∞) × GL_n(𝔸_f)` has a rational basis `Y`
with `Y = a A₁ δ_e` over `K_∞` and `Y = x A₂` over `𝔸_f`, for some `A₁ ∈ M₁`, `A₂ ∈ M₂` and a
dyadic diagonal `δ_e`. -/
theorem exists_isCompact_forall_exists_map_eq :
    ∃ (M₁ : Set (GL ι (InfiniteAdeleRing K))) (M₂ : Set (GL ι 𝔸ᶠ[K])), IsCompact M₁ ∧
      IsCompact M₂ ∧ ∀ (a : GL ι (InfiniteAdeleRing K)) (x : GL ι 𝔸ᶠ[K]),
        ∃ (e : ι → ℤ) (Y : GL ι K), ∃ A₁ ∈ M₁, ∃ A₂ ∈ M₂,
          map (algebraMap K (InfiniteAdeleRing K)) Y = a * A₁ * (dyadicDiagonal K e).1 ∧
          map (algebraMap K 𝔸ᶠ[K]) Y = x * A₂ := by
  obtain ⟨M, _, hM, h_basis⟩ :=
    exists_isCompact_forall_exists_inv_mul_map_mul_inv_diagGL_mem (K := K) (ι := ι)
  let π := prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K]
  have hπM : IsCompact (π '' M) := hM.image continuous_prodEquiv
  refine ⟨Prod.fst '' (π '' M), Prod.snd '' (π '' M), hπM.image continuous_fst,
    hπM.image continuous_snd, fun a x ↦ ?_⟩
  -- a basis of some profile at the adele `(a, x)`, by components
  obtain ⟨e, Y, hY, -⟩ := h_basis (π.symm (a, x))
  obtain ⟨A, hA, h₁, h₂⟩ := exists_mem_image_map_eq_of_mem_profileBases (mem_profileBases.2 hY)
  have hπ : prodEquiv ι (InfiniteAdeleRing K) 𝔸ᶠ[K] (π.symm (a, x)) = (a, x) :=
    π.apply_symm_apply _
  rw [hπ] at h₁ h₂
  exact ⟨e, Y, A.1, ⟨A, hA, rfl⟩, A.2, ⟨A, hA, rfl⟩, h₁, h₂⟩

end Matrix.GeneralLinearGroup
