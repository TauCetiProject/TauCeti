/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.SpectralPart
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Eigenspace.Trace

/-!
# Riesz idempotents and generalized eigenspaces

Let `T` be a bounded operator on a complex Banach space and `K` a clopen part of its spectrum,
with Riesz idempotent `P = rieszIdempotent T K`. A generalized eigenvector of `T` for a scalar `ν`
lies in the range of `P` when `ν` belongs to `K` or is not a spectral value
(`ContinuousLinearMap.maxGenEigenspace_le_range_rieszIdempotent`), and in its kernel when `ν` is
a spectral value outside `K` (`ContinuousLinearMap.maxGenEigenspace_le_ker_rieszIdempotent`).

When the range of `P` is finite dimensional, much more is true. The range is invariant under `T`,
and every point `ν` of `K` is an eigenvalue of the restriction of `T` to it: otherwise
`(ν - T) P + (1 - P)` would be bijective, so `ν` could not lie in `K`. Hence `K` is finite
(`ContinuousLinearMap.finite_of_finiteDimensional_range_rieszIdempotent`), the range of `P` is
the sum of the generalized eigenspaces of `T` for the points of `K`
(`ContinuousLinearMap.range_rieszIdempotent_eq_iSup_maxGenEigenspace`), and its dimension is the
sum of their dimensions, the algebraic multiplicities of these eigenvalues
(`ContinuousLinearMap.finrank_range_rieszIdempotent_eq_finsum_finrank_maxGenEigenspace`). The
trace of `T` on the range is the sum of the eigenvalues in `K`, counted with these multiplicities
(`ContinuousLinearMap.trace_restrict_range_rieszIdempotent_eq_finsum_finrank_mul`).
When `K` is the part of the spectrum in a set `U` of scalars whose frontier misses the spectrum,
the sums can be taken over `U`
(`ContinuousLinearMap.range_rieszIdempotent_spectrumClopensOf_eq_iSup_maxGenEigenspace`), and the
kernel of `P` is described in the same way by the scalars outside `U`.

No compactness of `T` is assumed. These facts turn statements about the rank of Riesz
idempotents into statements about eigenvalues counted with algebraic multiplicity: this is how
the conservation of the rank of the spectral projection under norm perturbation gives the
conservation of algebraic multiplicity in the spectral approximation of compact operators, and how
the continuity of the trace controls the mean of a cluster of eigenvalues.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, second edition, III §6.4–6.5.
* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorem 9.1.
-/

public section

open Module Module.End TauCeti TopologicalSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (K : Clopens (spectrum ℂ T))

/-- **Generalized eigenvectors lie in the range of a Riesz idempotent.** If the scalar `ν`
belongs to the part `K` of the spectrum of `T` whenever it is a spectral value, then every
generalized eigenvector of `T` for `ν` lies in the range of the Riesz idempotent of `K`. -/
theorem maxGenEigenspace_le_range_rieszIdempotent {ν : ℂ}
    (hν : ∀ x : spectrum ℂ T, (x : ℂ) = ν → x ∈ K) :
    maxGenEigenspace (T : E →ₗ[ℂ] E) ν ≤ (rieszIdempotent T K).range := by
  set P := rieszIdempotent T K
  have hP : IsIdempotentElem P := isIdempotentElem_rieszIdempotent T K
  set g : E →L[ℂ] E := T - ν • 1
  have hc : algebraMap ℂ (E →L[ℂ] E) ν - T = -g := by
    simp [g, Algebra.algebraMap_eq_smul_one]
  -- `U = -g (1 - P) + P` is a unit, and it agrees with `-g` on the kernel of `P`.
  have hU := isUnit_sub_mul_one_sub_rieszIdempotent_add T hν
  rw [hc] at hU
  set U := -g * (1 - P) + P
  have hgP : Commute (-g) (1 - P) := (Commute.one_right _).sub_right
    ((commute_rieszIdempotent T K).sub_left ((Commute.one_left P).smul_left ν)).neg_left
  have hU1 : U * (1 - P) = -g * (1 - P) := by
    rw [add_mul, mul_assoc, hP.one_sub.eq, hP.mul_one_sub_self, add_zero]
  have hpow (n : ℕ) : U ^ n * (1 - P) = (-g) ^ n * (1 - P) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, hU1, hgP.eq, ← mul_assoc, ih, mul_assoc, ← hgP.eq, ← mul_assoc,
        ← pow_succ]
  intro x hx
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hx
  have hgk : (g ^ k) x = 0 := by
    rw [← coe_coe, toLinearMap_pow]
    simpa [g] using hk
  -- `(1 - P) x` is killed by the unit `U ^ k`, hence vanishes.
  have h0 : (U ^ k) ((1 - P) x) = 0 := by
    rw [← mul_apply_eq_comp, hpow, (hgP.pow_left k).eq, neg_pow]
    simp [hgk]
  have h1 : (1 - P) x = 0 :=
    (isUnit_iff_bijective.mp (hU.pow k)).1 (h0.trans (map_zero _).symm)
  rw [_root_.sub_apply, one_apply_eq_self, sub_eq_zero] at h1
  exact ⟨x, h1.symm⟩

/-- A generalized eigenvector of `T` for a spectral value outside the part `K` of the spectrum
lies in the kernel of the Riesz idempotent of `K`. -/
theorem maxGenEigenspace_le_ker_rieszIdempotent {ν : ℂ}
    (hν : ν ∉ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ)) :
    maxGenEigenspace (T : E →ₗ[ℂ] E) ν ≤ (rieszIdempotent T K).ker := by
  rw [ker_rieszIdempotent]
  exact maxGenEigenspace_le_range_rieszIdempotent T Kᶜ fun x hx hxK ↦ hν ⟨x, hxK, hx⟩

section FiniteDimensional

variable [FiniteDimensional ℂ (rieszIdempotent T K).range]

/-- On a finite-dimensional range of the Riesz idempotent of `K`, every point of `K` is an
eigenvalue of the restriction of `T` to it. -/
theorem hasEigenvalue_restrict_range_rieszIdempotent {x : spectrum ℂ T} (hx : x ∈ K) :
    HasEigenvalue ((T : E →ₗ[ℂ] E).restrict (mapsTo_range_rieszIdempotent T K)) (x : ℂ) := by
  set P := rieszIdempotent T K
  set f := (T : E →ₗ[ℂ] E).restrict (mapsTo_range_rieszIdempotent T K)
  -- Otherwise `(x - T) P + (1 - P)` would be bijective, hence a unit, which happens only for `x`
  -- outside `K`.
  by_contra hne
  rw [hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff, not_not, Module.End.isUnit_iff] at hne
  refine (isUnit_sub_mul_rieszIdempotent_add_iff T K x).mp ?_ ⟨x, hx, rfl⟩
  have hPP (z : E) : P (P z) = P z := by
    rw [← mul_apply_eq_comp, (isIdempotentElem_rieszIdempotent T K).eq]
  have hPT (z : E) : P (T z) = T (P z) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (commute_rieszIdempotent T K).eq]
  have hf (w : (rieszIdempotent T K).range) :
      ((algebraMap ℂ (End ℂ (rieszIdempotent T K).range) (x : ℂ) - f) w : E) =
        (x : ℂ) • (w : E) - T w := by
    simp [f]
  have hU (z : E) : ((algebraMap ℂ (E →L[ℂ] E) x - T) * P + (1 - P)) z =
      ((x : ℂ) • P z - T (P z)) + (z - P z) := by
    simp [Algebra.algebraMap_eq_smul_one]
  refine isUnit_iff_bijective.mpr ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun y ↦ ?_⟩
  · rw [hU] at hz
    have h1 := congrArg P hz
    simp only [map_add, map_sub, map_smul, hPP, hPT, sub_self, add_zero, map_zero] at h1
    have hw : (algebraMap ℂ (End ℂ (rieszIdempotent T K).range) (x : ℂ) - f)
        ⟨P z, LinearMap.mem_range_self _ z⟩ = 0 :=
      Subtype.ext (by rw [hf]; exact h1)
    have hPz : P z = 0 := congrArg Subtype.val ((injective_iff_map_eq_zero _).1 hne.1 _ hw)
    simpa [hPz] using hz
  · obtain ⟨v, hv⟩ := hne.2 ⟨P y, LinearMap.mem_range_self _ y⟩
    obtain ⟨u, hu⟩ := v.property
    rw [coe_coe] at hu
    have hPv : P v = v := by rw [← hu, hPP]
    refine ⟨v + (y - P y), ?_⟩
    have hv' := congrArg Subtype.val hv
    rw [hf] at hv'
    rw [hU]
    simp only [map_add, map_sub, hPP, hPv, sub_self, add_zero, hv']
    abel

/-- **A part of the spectrum with a finite-rank Riesz idempotent is finite.** If the Riesz
idempotent of the part `K` of the spectrum of `T` has finite rank, then `K` is a finite set. -/
theorem finite_of_finiteDimensional_range_rieszIdempotent : (K : Set (spectrum ℂ T)).Finite :=
  ((finite_hasEigenvalue _).preimage Subtype.val_injective.injOn).subset fun _ hx ↦
    hasEigenvalue_restrict_range_rieszIdempotent T K hx

/-- **The range of a finite-rank Riesz idempotent is spanned by generalized eigenvectors.** If the
Riesz idempotent of the part `K` of the spectrum of `T` has finite rank, its range is the sum of
the generalized eigenspaces of `T` for the points of `K`. -/
theorem range_rieszIdempotent_eq_iSup_maxGenEigenspace :
    (rieszIdempotent T K).range = ⨆ ν ∈ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ),
      maxGenEigenspace (T : E →ₗ[ℂ] E) ν := by
  refine le_antisymm ?_ (iSup₂_le ?_)
  · -- Decompose the range into the generalized eigenspaces of the restriction of `T`.
    rw [← Submodule.map_subtype_top (rieszIdempotent T K).range,
      ← iSup_maxGenEigenspace_eq_top ((T : E →ₗ[ℂ] E).restrict (mapsTo_range_rieszIdempotent T K)),
      Submodule.map_iSup]
    refine iSup_le fun ν ↦ ?_
    rw [← Submodule.inf_genEigenspace _ _ (mapsTo_range_rieszIdempotent T K)]
    by_cases hν : ν ∈ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ)
    · exact inf_le_right.trans (le_biSup (maxGenEigenspace (T : E →ₗ[ℂ] E)) hν)
    · have h := (isTopCompl_range_rieszIdempotent_range_rieszIdempotent_compl T K).isCompl
      rw [← ker_rieszIdempotent] at h
      rw [(h.disjoint.mono_right (maxGenEigenspace_le_ker_rieszIdempotent T K hν)).eq_bot]
      exact bot_le
  · rintro _ ⟨x, hx, rfl⟩
    exact maxGenEigenspace_le_range_rieszIdempotent T K fun y hy ↦ Subtype.ext hy ▸ hx

/-- If the frontier of `U` misses the spectrum of `T` and the Riesz idempotent of the part of the
spectrum in `U` has finite rank, its range is the sum of the generalized eigenspaces of `T` for the
scalars in `U`. -/
theorem range_rieszIdempotent_spectrumClopensOf_eq_iSup_maxGenEigenspace {U : Set ℂ}
    (h : Disjoint (frontier U) (spectrum ℂ T))
    [FiniteDimensional ℂ (rieszIdempotent T (spectrumClopensOf T U)).range] :
    (rieszIdempotent T (spectrumClopensOf T U)).range =
      ⨆ ν ∈ U, maxGenEigenspace (T : E →ₗ[ℂ] E) ν := by
  refine le_antisymm ?_ (iSup₂_le fun ν hν ↦ maxGenEigenspace_le_range_rieszIdempotent T _
    fun x hx ↦ (mem_spectrumClopensOf h).2 (hx ▸ hν))
  rw [range_rieszIdempotent_eq_iSup_maxGenEigenspace, image_coe_spectrumClopensOf h]
  exact biSup_mono fun _ hν ↦ hν.2

/-- If the frontier of `U` misses the spectrum of `T` and the Riesz idempotent of the part of the
spectrum in `U` has finite-dimensional kernel, its kernel is the sum of the generalized eigenspaces
of `T` for the scalars outside `U`. -/
theorem ker_rieszIdempotent_spectrumClopensOf_eq_iSup_maxGenEigenspace {U : Set ℂ}
    (h : Disjoint (frontier U) (spectrum ℂ T))
    [FiniteDimensional ℂ (rieszIdempotent T (spectrumClopensOf T U)).ker] :
    (rieszIdempotent T (spectrumClopensOf T U)).ker =
      ⨆ ν ∈ Uᶜ, maxGenEigenspace (T : E →ₗ[ℂ] E) ν := by
  have hk := ker_rieszIdempotent T (spectrumClopensOf T U)
  rw [← spectrumClopensOf_compl h] at hk
  have : FiniteDimensional ℂ (rieszIdempotent T (spectrumClopensOf T Uᶜ)).range := hk ▸ ‹_›
  rw [hk, range_rieszIdempotent_spectrumClopensOf_eq_iSup_maxGenEigenspace T
    ((frontier_compl U).symm ▸ h)]

/-- If the Riesz idempotent of the part `{μ}` of the spectrum of `T` has finite rank, its range is
the generalized eigenspace of `T` for `μ`. -/
theorem range_rieszIdempotent_eq_maxGenEigenspace {μ : ℂ}
    (hK : ∀ x : spectrum ℂ T, x ∈ K ↔ (x : ℂ) = μ) :
    (rieszIdempotent T K).range = maxGenEigenspace (T : E →ₗ[ℂ] E) μ := by
  refine le_antisymm ?_ (maxGenEigenspace_le_range_rieszIdempotent T K fun x hx ↦ (hK x).2 hx)
  rw [range_rieszIdempotent_eq_iSup_maxGenEigenspace]
  refine iSup₂_le ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [(hK x).1 hx]

/-- **The rank of a finite-rank Riesz idempotent is a sum of algebraic multiplicities.** If the
Riesz idempotent of the part `K` of the spectrum of `T` has finite rank, this rank is the sum,
over the points `ν` of `K`, of the dimensions of the generalized eigenspaces of `T` for `ν`. -/
theorem finrank_range_rieszIdempotent_eq_finsum_finrank_maxGenEigenspace :
    finrank ℂ (rieszIdempotent T K).range = ∑ᶠ ν ∈ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ),
      finrank ℂ (maxGenEigenspace (T : E →ₗ[ℂ] E) ν) := by
  set s := ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ)
  have := ((finite_of_finiteDimensional_range_rieszIdempotent T K).image Subtype.val).fintype
  have (ν : s) : FiniteDimensional ℂ (maxGenEigenspace (T : E →ₗ[ℂ] E) ν) :=
    Submodule.finiteDimensional_of_le
      ((le_iSup₂_of_le (ν : ℂ) ν.property le_rfl).trans
        (range_rieszIdempotent_eq_iSup_maxGenEigenspace T K).ge)
  rw [range_rieszIdempotent_eq_iSup_maxGenEigenspace, iSup_subtype',
    finrank_iSup_eq_sum_finrank_of_iSupIndep (V := fun ν : s ↦ maxGenEigenspace (T : E →ₗ[ℂ] E) ν)
      ((independent_maxGenEigenspace _).comp Subtype.val_injective),
    ← finsum_eq_sum_of_fintype]
  exact finsum_set_coe_eq_finsum_mem (f := fun ν ↦ finrank ℂ (maxGenEigenspace (T : E →ₗ[ℂ] E) ν)) s

/-- If the frontier of `U` misses the spectrum of `T` and the Riesz idempotent of the part of the
spectrum in `U` has finite rank, this rank is the sum, over the scalars `ν` in `U`, of the
dimensions of the generalized eigenspaces of `T` for `ν`. -/
theorem finrank_range_rieszIdempotent_spectrumClopensOf_eq_finsum
    {U : Set ℂ} (h : Disjoint (frontier U) (spectrum ℂ T))
    [FiniteDimensional ℂ (rieszIdempotent T (spectrumClopensOf T U)).range] :
    finrank ℂ (rieszIdempotent T (spectrumClopensOf T U)).range =
      ∑ᶠ ν ∈ U, finrank ℂ (maxGenEigenspace (T : E →ₗ[ℂ] E) ν) := by
  rw [finrank_range_rieszIdempotent_eq_finsum_finrank_maxGenEigenspace,
    image_coe_spectrumClopensOf h]
  -- The generalized eigenspaces for scalars that are not spectral values vanish.
  refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun ν ↦ ⟨fun hν ↦ ⟨hν.1.2, hν.2⟩,
    fun hν ↦ ⟨⟨by_contra fun hσ ↦ hν.2 ?_, hν.1⟩, hν.2⟩⟩)
  have h0 := maxGenEigenspace_le_range_rieszIdempotent T ⊥ (ν := ν)
    fun x hx ↦ (hσ (hx ▸ x.property)).elim
  rw [(range_rieszIdempotent_eq_bot_iff T ⊥).2 rfl, le_bot_iff] at h0
  dsimp only
  rw [h0, finrank_bot]

/-- **The trace on the range of a finite-rank Riesz idempotent is a sum of eigenvalues.** If the
Riesz idempotent of the part `K` of the spectrum of `T` has finite rank, the trace of `T` on its
range is the sum of the points `ν` of `K`, each counted with its algebraic multiplicity, the
dimension of the generalized eigenspace of `T` for `ν`. -/
theorem trace_restrict_range_rieszIdempotent_eq_finsum_finrank_mul :
    LinearMap.trace ℂ (rieszIdempotent T K).range
        ((T : E →ₗ[ℂ] E).restrict (mapsTo_range_rieszIdempotent T K)) =
      ∑ᶠ ν ∈ ((↑) '' (K : Set (spectrum ℂ T)) : Set ℂ),
        (finrank ℂ (maxGenEigenspace (T : E →ₗ[ℂ] E) ν) : ℂ) * ν := by
  set f : End ℂ (rieszIdempotent T K).range :=
    (T : E →ₗ[ℂ] E).restrict (mapsTo_range_rieszIdempotent T K)
  have hfin := (finite_of_finiteDimensional_range_rieszIdempotent T K).image
    (Subtype.val : spectrum ℂ T → ℂ)
  have hmap (ν : ℂ) : (f.maxGenEigenspace ν).map (rieszIdempotent T K).range.subtype =
      (rieszIdempotent T K).range ⊓ maxGenEigenspace (T : E →ₗ[ℂ] E) ν :=
    (Submodule.inf_genEigenspace _ _ (mapsTo_range_rieszIdempotent T K)).symm
  -- The eigenvalues of the restriction lie in `K`.
  have hs (h : ∀ x ∈ (rieszIdempotent T K).range, (T : E →ₗ[ℂ] E) x ∈ (rieszIdempotent T K).range)
      (ν : ℂ) (hν : HasEigenvalue ((T : E →ₗ[ℂ] E).restrict h) ν) : ν ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    revert h
    rw [range_rieszIdempotent_eq_iSup_maxGenEigenspace]
    exact fun _ hν ↦ hν.of_restrict_biSup_maxGenEigenspace.2
  rw [← pow_one f, trace_pow_eq_sum_finrank f hfin.toFinset (hs _) 1,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.mp hν
  rw [pow_one, mul_comm, ← Submodule.finrank_map_subtype_eq, hmap, inf_eq_right.mpr
    (maxGenEigenspace_le_range_rieszIdempotent T K fun y hy ↦ Subtype.ext hy ▸ hx)]

end FiniteDimensional

end ContinuousLinearMap
