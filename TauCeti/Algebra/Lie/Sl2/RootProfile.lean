/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.RootSystem
public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.Basic
import TauCeti.Algebra.Lie.Presentation.Serre.Killing
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
import TauCeti.Algebra.Lie.Sl2.Principal
import TauCeti.Algebra.Lie.Weights.Eigenspace

/-!
# Adjoint multiplicities of nilpotent orbits as root profiles

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field `K` of
characteristic zero, with a splitting Cartan subalgebra `H`, and number the simple roots of a base
so that the Cartan matrix is the Bourbaki-numbered one of a Dynkin type `t`.

Suppose that an `sl₂` triple has as its neutral element an integral combination of simple coroots.
The values of the simple roots at it are read off the Cartan matrix, and the eigenvalue
multiplicities of its adjoint action are the adjoint root profile of these values
(`TauCeti.DynkinType.adjointRootProfile`). Neutral elements of triples with `Int(L)`-conjugate
nilpositive elements are conjugate, so the same profile gives the multiplicities for every triple
whose nilpositive element lies in the orbit. The values need not be dominant, so they are not in
general the weighted Dynkin diagram of the orbit.

This applies to the sum of nonzero root vectors for a set of simple roots, a regular nilpotent
element of the standard Levi subalgebra with these simple roots.

## Main results

* `TauCeti.root_apply_sum_smul_coroot`: the values of the simple roots at an integral combination
  of simple coroots.
* `TauCeti.finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit`: the adjoint multiplicities
  of an orbit containing the nilpositive element of a known triple.
* `TauCeti.finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit_sum`: the adjoint
  multiplicities of the regular nilpotent orbit of a standard Levi subalgebra.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §3.5 and §8.2.
-/

public section

open LieAlgebra LieModule LieAlgebra.IsKilling Module

namespace TauCeti

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L]
  [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {t : DynkinType} (ht : t.Valid) (σ : b.support ≃ Fin t.rank)
  (hσ : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (σ i) (σ j))
  {ι : Type*} [Fintype ι] {ν : ι → Fin t.rank} {c : ι → ℤ} {a : Fin t.rank → ℤ}
  (ha : ∀ i, ∑ k, c k * t.cartanMatrix i (ν k) = a i)

include hσ ha in
omit [LieAlgebra ℚ L] in
/-- The values of the simple roots at an integral combination of simple coroots are read off the
Cartan matrix. -/
theorem root_apply_sum_smul_coroot (i : b.support) :
    ((i : H.root) : Weight K H L) (∑ k, (c k : K) • (rootSystem H).coroot (σ.symm (ν k))) =
      (a (σ i) : K) := by
  have h (k : ι) : ((i : H.root) : Weight K H L) (coroot ((σ.symm (ν k) : H.root) :
      Weight K H L)) = (t.cartanMatrix (σ i) (ν k) : K) := by
    rw [← cartanMatrix_eq_apply_coroot b, hσ, Equiv.apply_symm_apply]
  rw [← ha, ← Weight.toLinear_apply]
  simp [h]

include ht hσ ha in
/-- **The adjoint multiplicities of an orbit with a known triple.** Suppose that `e₀` is the raising
element of a triple whose neutral element is the combination of simple coroots with coefficients
`c`, on which the simple roots take the values `a`. Then for every `sl₂` triple `(h, e, f)` with `e`
in the `Int(L)`-orbit of `e₀`, the multiplicities of `ad h` are the adjoint root profile of `a`. -/
theorem finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit {e₀ f₀ h e f : L}
    (T₀ : IsSl2TripleOrZero
      ((∑ k, (c k : K) • (rootSystem H).coroot (σ.symm (ν k)) : H) : L) e₀ f₀)
    (T : IsSl2Triple h e f) (he : e ∈ MulAction.orbit (intLieAlgebra K L) e₀) (m : ℤ) :
    finrank K ((ad K L h).eigenspace (m : K)) = t.adjointRootProfile ht a m := by
  -- `h₀ = 0` would give `e₀ = 0`, hence `e = 0`
  have h0 : ((∑ k, (c k : K) • (rootSystem H).coroot (σ.symm (ν k)) : H) : L) ≠ 0 := fun h0 ↦ by
    have := HasUniqueDiv.of_isTorsionFree K L
    obtain ⟨g, rfl⟩ := he
    exact T.e_ne_zero (by simp [T₀.e_eq_zero_iff.mpr h0])
  rw [(T₀.isSl2Triple h0).finrank_eigenspace_ad_eq_of_e_mem_orbit T he]
  exact b.finrank_ad_eigenspace_eq_adjointRootProfile ht σ hσ _ a
    (root_apply_sum_smul_coroot σ hσ ha) m

include ht hσ ha in
/-- **The adjoint multiplicities of the regular nilpotent orbit of a standard Levi subalgebra.** Let
`ν` list distinct simple roots, let `c` be the coefficients of a combination of their coroots at
which each of them takes the value `2`, and let `a` be the values of all simple roots at it. If the
nilpositive element of an `sl₂` triple `(h, e, f)` is conjugate to a sum of nonzero root vectors for
the simple roots listed by `ν`, then the multiplicities of `ad h` are the adjoint root profile of
`a`. -/
theorem finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit_sum
    (hν : Function.Injective ν) (h2 : ∀ k, a (ν k) = 2) {x : ι → L}
    (hx : ∀ k, x k ∈ rootSpace H ((σ.symm (ν k) : H.root) : Weight K H L)) (hx0 : ∀ k, x k ≠ 0)
    {h e f : L} (T : IsSl2Triple h e f)
    (he : e ∈ MulAction.orbit (intLieAlgebra K L) (∑ k, x k)) (m : ℤ) :
    finrank K ((ad K L h).eigenspace (m : K)) = t.adjointRootProfile ht a m := by
  -- the empty sum is not conjugate to a nilpositive element
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    obtain ⟨g, rfl⟩ := he
    exact T.e_ne_zero (by simp)
  have h2' (k : ι) : ((σ.symm (ν k) : H.root) : Weight K H L)
      (∑ k, (c k : K) • (rootSystem H).coroot (σ.symm (ν k))) = 2 := by
    rw [root_apply_sum_smul_coroot σ hσ ha, Equiv.apply_symm_apply, h2, Int.cast_ofNat]
  obtain ⟨f₀, -, T₀⟩ := exists_mem_negativeNilradical_isSl2Triple_sum
    (σ.symm.injective.comp hν) h2' rfl hx hx0
  exact finrank_eigenspace_ad_eq_adjointRootProfile_of_e_mem_orbit ht σ hσ ha T₀.isSl2TripleOrZero
    T he m

end TauCeti
