/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Lattice
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Uniformizer

/-!
# The index of dual lattices

Let `R` be a domain with fraction field `K`, `σ` a ring endomorphism of `K` mapping `R` into
itself, and `B` a nondegenerate `ε`-hermitian form on a finite-dimensional `K`-space `V`,
`σ`-semilinear in its first variable. The dual of an `R`-submodule `L` is
`L^∨ = {x | B x y ∈ R for all y ∈ L}` (`LinearMap.dualSubmodule`).

If `b` is a basis of `V` and `e` a dual basis for `B`, that is `B (e i) (b j) = δᵢⱼ`, the dual of
the `R`-span of `b` is the `R`-span of `e` (`LinearMap.dualSubmodule_span_eq_span_dualBasis`).
Over a discrete valuation ring this computes the duals of two full lattices in adapted bases: if
`N` has basis `bᵢ` and `M` has basis `t ^ aᵢ • bᵢ`, then `N^∨` has basis `eᵢ` and `M^∨` has
basis `σ(t) ^ (-aᵢ) • eᵢ`, where `σ(t)` is again a uniformizer. Hence duality reverses the index:

`idx(M^∨, N^∨) = idx(N, M)`

(`LinearMap.lengthIndex_dualSubmodule`), with no inclusion between `M` and `N` and no
integrality assumed. For an integral lattice `L` contained in an integral lattice `L'`, so that
`L ⊆ L' ⊆ L'^∨ ⊆ L^∨`, it gives `length(L^∨ / L) = length(L'^∨ / L') + 2 length(L' / L)`, the
relation between the valuations of a hermitian lattice and its integral overlattices.

## Main statements

* `LinearMap.lengthIndex_dualSubmodule`: `idx(M^∨, N^∨) = idx(N, M)` for full lattices over a
  discrete valuation ring.
-/

public section

open Module Submodule

namespace LinearMap

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K} {hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K)}

/-- **Duality reverses the index.** Let `R` be a discrete valuation ring with fraction field `K`,
`σ` a ring endomorphism of `K` with `σ(R) ⊆ R` and `B` an `ε`-hermitian form, separating in its
first variable. For full lattices `M` and `N`, `idx(M^∨, N^∨) = idx(N, M)`; in particular, for
`M ≤ N`, `length(M^∨ / N^∨) = length(N / M)`. -/
theorem lengthIndex_dualSubmodule {ε : ℤˣ} (hB : ∀ v w, B w v = ε • σ (B v w))
    (hnd : B.SeparatingLeft) (M N : Submodule R V) [M.IsFullLattice K] [N.IsFullLattice K] :
    lengthIndex (B.dualSubmodule hσ M) (B.dualSubmodule hσ N) = lengthIndex N M := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [Subsingleton.elim M N, lengthIndex_self, lengthIndex_self]
  let H : TauCeti.SignedHermitianSpace K V σ ε := ⟨B, hB, hnd⟩
  have hσ₂ : ∀ a, σ (σ a) = a := H.map_map_eq_of_nontrivial
  have : RingHomSurjective σ := ⟨Function.Involutive.surjective hσ₂⟩
  have := isFullLattice_dualSubmodule (hσ := hσ) hB hnd M
  have := isFullLattice_dualSubmodule (hσ := hσ) hB hnd N
  classical
  -- Adapted bases: `N` has basis `bᵢ` and `M` has basis `t ^ aᵢ • bᵢ`.
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨t', ht', hσt⟩ := ht.exists_algebraMap_eq_of_involutive (fun r ↦ mem_one.1 (hσ r)) hσ₂
  obtain ⟨a, b, c, -, hD, hbc⟩ := N.exists_basis_latticeElementaryDivisors M ht (K := K)
  set bK := b.extendOfIsFullLattice K
  set cK := c.extendOfIsFullLattice K
  have hcK (j) : cK j = algebraMap R K t ^ a j • bK j := by
    simp only [cK, bK, Basis.extendOfIsFullLattice_apply, hbc]
  -- The dual basis `eᵢ` of `bᵢ`, and the dual basis `σ(t) ^ (-aᵢ) • eᵢ` of `t ^ aᵢ • bᵢ`.
  choose e he using H.exists_form_apply_eq_ite bK.linearIndependent
  have he' (i j) : B (e i) (bK j) = if i = j then 1 else 0 :=
    (he i j).trans (by simp only [eq_comm])
  have hf (i j) : B (algebraMap R K t' ^ (-a i) • e i) (cK j) = if i = j then 1 else 0 := by
    have ht0 : algebraMap R K t ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
    simp only [hcK, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, he', hσt, map_zpow₀, hσ₂,
      smul_eq_mul]
    split_ifs with hij
    · rw [hij, mul_one, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ ht0)]
    · rw [mul_zero, mul_zero]
  have hN : span R (Set.range e) = B.dualSubmodule hσ N := by
    rw [← b.span_range_extendOfIsFullLattice (K := K)]
    exact (dualSubmodule_span_eq_span_dualBasis hσ₂ hnd bK he').symm
  have hM : span R (Set.range fun i ↦ algebraMap R K t' ^ (-a i) • e i) =
      B.dualSubmodule hσ M := by
    rw [← c.span_range_extendOfIsFullLattice (K := K)]
    exact (dualSubmodule_span_eq_span_dualBasis hσ₂ hnd cK hf).symm
  have hdiv := latticeElementaryDivisors_eq_of_linearIndependent
    (linearIndependent_of_apply_eq_ite he') hN ht' (fun i ↦ -a i) hM
  rw [← neg_lengthIndex, lengthIndex_eq_sum_latticeElementaryDivisors K, hdiv,
    lengthIndex_eq_sum_latticeElementaryDivisors K, hD, Multiset.sum_map_neg, neg_neg]

end LinearMap
