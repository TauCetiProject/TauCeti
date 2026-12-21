/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.Lie.InvariantForm
public import TauCeti.Algebra.Lie.Basic
import TauCeti.LinearAlgebra.Dual.PosDef


/-!
# Inner products on the centralizer of an element

Let `B` be an invariant inner product on a finite-dimensional real Lie algebra `L`, given through
its inverse `K : L* → L` (so `B (K ν) = ν`, and `ν ↦ ν (K ν)` is the squared norm on `L*`), as for
the Lie algebra of a compact Lie group. For `p ∈ L` the centralizer `L_p = {X | ⁅X, p⁆ = 0}` is the
`B`-orthogonal complement of the image `⁅p, L⁆` of `ad p`, so the covectors vanishing on `⁅p, L⁆`
are those of the form `B X` with `X ∈ L_p`.

This file shows that the restriction of `B` to `L_p` is the inner product matching this
identification: for every linear injection `ι : L' → L` onto `L_p`, the inverse `K'` of the
restricted form `B (ι ·) (ι ·)` satisfies `ι (K' (ν ∘ ι)) = K ν` for every covector `ν` vanishing on
`⁅p, L⁆` (`TauCeti.exists_comp_eq_of_range_eq_lieAnnihilator`). Consequently the norm square of such
a covector is the norm square of its restriction `ν ∘ ι` for `K'`.

This is the linear algebra behind the reduction of a Hamiltonian `G`-space to the symplectic
cross-section at `p`, a Hamiltonian space of the centralizer `G_p` whose moment map is the
restriction of that of `G` to the Lie algebra of `G_p`.

## Main results

* `TauCeti.exists_comp_eq_of_range_eq_lieAnnihilator`: the inverse of an invariant inner product
  restricts to an inner product on the centralizer of `p`, compatible with restriction of the
  covectors vanishing on `⁅p, L⁆`.
-/

public section

noncomputable section

open Module (Dual)
open Function

namespace TauCeti

variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [AddCommGroup L'] [Module ℝ L'] [FiniteDimensional ℝ L']
  {B : LinearMap.BilinForm ℝ L} {K : Dual ℝ L →ₗ[ℝ] L}

/-- **The inner product of the centralizer.** Let `B` be an invariant bilinear form on a
finite-dimensional real Lie algebra `L` with inverse `K : L* → L`, `B (K ν) = ν`, which is
symmetric and positive definite. Let `ι : L' → L` be a linear injection onto the centralizer `L_p`
of `p ∈ L`. Then there is a symmetric positive definite `K' : L'* → L'`, the inverse of the
restriction of `B` to `L'`, such that `ι (K' (ν ∘ ι)) = K ν` for every covector `ν` vanishing on the
image `⁅p, L⁆` of `ad p`. -/
theorem exists_comp_eq_of_range_eq_lieAnnihilator (hB : B.lieInvariant L)
    (hKB : ∀ ν, B (K ν) = ν) (hK : ∀ ν ν' : Dual ℝ L, ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ L, ν ≠ 0 → 0 < ν (K ν)) {p : L} {ι : L' →ₗ[ℝ] L} (hι : Injective ι)
    (hrange : LinearMap.range ι = (lieAnnihilator ℝ L p).toSubmodule) :
    ∃ K' : Dual ℝ L' →ₗ[ℝ] L', (∀ ν ν' : Dual ℝ L', ν (K' ν') = ν' (K' ν)) ∧
      (∀ ν : Dual ℝ L', ν ≠ 0 → 0 < ν (K' ν)) ∧
      ∀ ν ∈ (LinearMap.range (LieAlgebra.ad ℝ L p)).dualAnnihilator, ι (K' (ν ∘ₗ ι)) = K ν := by
  obtain ⟨K', hK', hK'pos, hK'K⟩ := K.exists_symm_posDef_apply_comp_eq hK hKpos hι
  refine ⟨K', hK', hK'pos, fun ν hν ↦ ?_⟩
  -- `K` is surjective, so it is also a left inverse of `B`.
  have hKsurj : Surjective K := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq).1 (K.injective_of_posDef hKpos)
  have hBK (X : L) : K (B X) = X := by
    obtain ⟨ν, rfl⟩ := hKsurj X
    rw [hKB]
  -- `K ν` commutes with `p`, since `B ⁅K ν, p⁆ = ν ∘ ad p = 0`; so it is some `ι w`.
  have hmem : K ν ∈ LinearMap.range ι := by
    rw [hrange, LieSubalgebra.mem_toSubmodule, mem_lieAnnihilator]
    rw [← hBK ⁅K ν, p⁆, show B ⁅K ν, p⁆ = 0 from ?_, map_zero]
    ext Y
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hB, hKB, neg_neg, LinearMap.zero_apply]
    exact (Submodule.mem_dualAnnihilator ν).1 hν _ ⟨Y, rfl⟩
  obtain ⟨w, hw⟩ := hmem
  rw [hK'K ν w hw.symm, hw]

end TauCeti
