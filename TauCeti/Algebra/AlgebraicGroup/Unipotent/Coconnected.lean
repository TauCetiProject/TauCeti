/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Bialgebra.Coconnected
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular

/-!
# Unipotent groups have coconnected coordinate algebras

An affine group `G` over a field `k`, with coordinate Hopf algebra `H`, is unipotent in the
comodule sense `TauCeti.unipotentCommHopfAlgProperty` exactly when `H` is coconnected
(`TauCeti.Bialgebra.IsCoconnected`): when `H` has an exhaustive increasing filtration
`H₀ = k ∙ 1 ⊆ H₁ ⊆ ⋯` with `Δ(Hₙ) ⊆ ∑_{i + j = n} Hᵢ ⊗ Hⱼ` (Milne, Theorem 14.5).

* A coconnected Hopf algebra is unipotent, since over a coconnected bialgebra every nonzero
  comodule has a nonzero fixed vector (`TauCeti.Bialgebra.IsCoconnected.hasNonzeroFixedVector`).
* Conversely, every finite-dimensional representation of a unipotent group has a basis in which
  its coefficient matrix `X` is upper unitriangular, and `Δ(X i j) = ∑ₗ X i l ⊗ X l j`. Grading
  the entry `X i j` by `j - i`, the entries of degree at most `n` of all such matrices span `Hₙ`.
  The nonzero entries of degree `0` are the diagonal entries `1`, a product `X i l ⊗ X l j` has
  total degree `j - i`, and every element of `H` is a coefficient of a finite-dimensional
  subcomodule of the regular comodule.

Since the image of a coconnected bialgebra under a surjective coalgebra map is coconnected, a
**closed subgroup of a unipotent group is unipotent** (Milne, Corollary 14.7). Contravariantly, a
closed subgroup is a surjective morphism of coordinate Hopf algebras
(`TauCeti.unipotentCommHopfAlgProperty.of_surjective`). Unlike the fixed-vector definition,
coconnectedness transfers along such quotients directly, since representations of a subgroup need
not extend to the ambient group. No finiteness, smoothness or reducedness assumption is made.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.isCoconnected` and
  `TauCeti.unipotentCommHopfAlgProperty_of_isCoconnected`: the two directions of
  `TauCeti.unipotentCommHopfAlgProperty_iff_isCoconnected`.
* `TauCeti.unipotentCommHopfAlgProperty.of_coalgHom_surjective` and
  `TauCeti.unipotentCommHopfAlgProperty.of_surjective`: closed subgroups of unipotent groups are
  unipotent.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 14, Theorem 14.5 and Corollary 14.7.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Graduate Texts in Mathematics 66,
  Springer (1979), §8.3.
-/

public section

open scoped TensorProduct

namespace TauCeti

open Comodule

universe u v w

variable (k : Type u) {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The entries `X i j` with `j ≤ i + n` of the upper-unitriangular matrices `X` over `H` whose
comultiplication is `Δ(X i j) = ∑ₗ X i l ⊗ X l j`. They span the `n`-th step of the
coconnected filtration of a unipotent group. -/
private def unitriangularEntries (n : ℕ) : Set H :=
  {a | ∃ (d : ℕ) (X : Matrix (Fin d) (Fin d) H) (i j : Fin d), X.IsUpperUnitriangular ∧
    (∀ i j, Coalgebra.comul (R := k) (X i j) = ∑ l, X i l ⊗ₜ[k] X l j) ∧
    (j : ℕ) ≤ i + n ∧ a = X i j}

variable {k}

private theorem unitriangularEntries_mono {m n : ℕ} (h : m ≤ n) :
    unitriangularEntries k (H := H) m ⊆ unitriangularEntries k n := by
  rintro a ⟨d, X, i, j, hX, hcomul, hji, rfl⟩
  exact ⟨d, X, i, j, hX, hcomul, by omega, rfl⟩

/-- Only the diagonal entries `1` and the zero entries below the diagonal have degree `0`. -/
private theorem span_unitriangularEntries_zero :
    Submodule.span k (unitriangularEntries k (H := H) 0) = k ∙ (1 : H) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro a ⟨d, X, i, j, hX, -, hji, rfl⟩
    rcases (Fin.le_iff_val_le_val.mpr (by omega : (j : ℕ) ≤ i)).lt_or_eq with hji | rfl
    · rw [SetLike.mem_coe, ((Matrix.isUpperUnitriangular_iff X).mp hX).1 hji]
      exact zero_mem _
    · rw [SetLike.mem_coe, hX.apply_diag]
      exact Submodule.mem_span_singleton_self 1
  · refine Set.singleton_subset_iff.mpr (Submodule.subset_span
      ⟨1, 1, 0, 0, Matrix.isUpperUnitriangular_one, fun i j ↦ ?_, by simp, by simp⟩)
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Algebra.TensorProduct.one_def]

/-- The comultiplication of an entry of degree at most `n` is a sum of products of entries whose
degrees add up to at most `n`. -/
private theorem comul_mem_of_mem_unitriangularEntries {n : ℕ} {a : H}
    (ha : a ∈ unitriangularEntries k n) :
    Coalgebra.comul (R := k) a ∈ ⨆ p ∈ Finset.antidiagonal n,
      Submodule.map₂ (TensorProduct.mk k H H) (Submodule.span k (unitriangularEntries k p.1))
        (Submodule.span k (unitriangularEntries k p.2)) := by
  obtain ⟨d, X, i, j, hX, hcomul, hji, rfl⟩ := ha
  rw [hcomul i j]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  rcases lt_or_ge l i with hli | hil
  · rw [((Matrix.isUpperUnitriangular_iff X).mp hX).1 hli, TensorProduct.zero_tmul]
    exact zero_mem _
  rcases lt_or_ge j l with hjl | hlj
  · rw [((Matrix.isUpperUnitriangular_iff X).mp hX).1 hjl, TensorProduct.tmul_zero]
    exact zero_mem _
  rw [Fin.le_iff_val_le_val] at hil hlj
  have hp : ((l : ℕ) - i, n - ((l : ℕ) - i)) ∈ Finset.antidiagonal n :=
    Finset.mem_antidiagonal.mpr (by simp only; omega)
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hp
    (Submodule.apply_mem_map₂ _
      (Submodule.subset_span ⟨d, X, i, l, hX, hcomul, by omega, rfl⟩)
      (Submodule.subset_span ⟨d, X, l, j, hX, hcomul, by omega, rfl⟩)))

namespace unipotentCommHopfAlgProperty

variable (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- Over a unipotent group every element of `H` is a combination of entries of an
upper-unitriangular coefficient matrix: the one of a finite-dimensional subcomodule of the
regular comodule containing it. -/
private theorem exists_mem_span_unitriangularEntries (a : H) :
    ∃ n, a ∈ Submodule.span k (unitriangularEntries k n) := by
  obtain ⟨N, hN, haN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) a
  have : FiniteDimensional k N := hN
  obtain ⟨d, b, hb⟩ := hH.exists_basis_coefficientMatrix_isUpperUnitriangular (M := N)
  refine ⟨d, (Subcomodule.toSubmodule_le_matrixCoefficientSubmodule N).trans
    (b.matrixCoefficientSubmodule_le_of_coefficientMatrix_mem
      (P := Submodule.span k (unitriangularEntries k d)) fun i j ↦ Submodule.subset_span
      ⟨d, _, i, j, hb, comul_coefficientMatrix_eq_sum b, by omega, rfl⟩) haN⟩

/-- **Unipotent groups have coconnected coordinate algebras.** The entries `X i j` with
`j - i ≤ n` of the upper-unitriangular coefficient matrices of the finite-dimensional
representations span the steps `Hₙ` of a coconnected filtration (Milne, Theorem 14.5). -/
theorem isCoconnected : Bialgebra.IsCoconnected k H := by
  refine Bialgebra.isCoconnected_iff.mpr ⟨fun n ↦ Submodule.span k (unitriangularEntries k n),
    fun m n hmn ↦ Submodule.span_mono (unitriangularEntries_mono hmn),
    span_unitriangularEntries_zero, eq_top_iff.mpr fun a _ ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_mem_span_unitriangularEntries hH a
    exact Submodule.mem_iSup_of_mem n hn
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    exact fun a ha ↦ comul_mem_of_mem_unitriangularEntries ha

end unipotentCommHopfAlgProperty

/-- **Coconnected Hopf algebras are unipotent**: over a coconnected bialgebra every nonzero
comodule has a nonzero fixed vector. -/
theorem unipotentCommHopfAlgProperty_of_isCoconnected (hH : Bialgebra.IsCoconnected k H) :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) :=
  (unipotentCommHopfAlgProperty_iff k _).mpr fun _ _ _ _ _ _ ↦ hH.hasNonzeroFixedVector

/-- **Unipotence is coconnectedness** of the coordinate algebra (Milne, Theorem 14.5). -/
theorem unipotentCommHopfAlgProperty_iff_isCoconnected :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) ↔ Bialgebra.IsCoconnected k H :=
  ⟨unipotentCommHopfAlgProperty.isCoconnected, unipotentCommHopfAlgProperty_of_isCoconnected⟩

namespace unipotentCommHopfAlgProperty

variable (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- **Unipotence passes to images of surjective unital coalgebra maps.** If `f : H → K` is a
surjective morphism of coalgebras with `f 1 = 1` between commutative Hopf algebras, and `H` is
unipotent, then so is `K`. -/
theorem of_coalgHom_surjective {K : Type w} [CommRing K] [HopfAlgebra k K] (f : H →ₗc[k] K)
    (hf : Function.Surjective f) (h1 : f 1 = 1) :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k K) :=
  unipotentCommHopfAlgProperty_of_isCoconnected (hH.isCoconnected.of_surjective f hf h1)

/-- **A closed subgroup of a unipotent group is unipotent** (Milne, Corollary 14.7). If
`f : H → K` is a surjective morphism of Hopf algebras, representing a closed subgroup of the group
of `H`, and `H` is unipotent, then so is `K`. -/
theorem of_surjective {K : Type w} [CommRing K] [HopfAlgebra k K] (f : H →ₐc[k] K)
    (hf : Function.Surjective f) : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k K) :=
  hH.of_coalgHom_surjective f.toCoalgHom hf (map_one f)

end unipotentCommHopfAlgProperty

end TauCeti
