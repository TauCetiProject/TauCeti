/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Invertibility of the matrix of conjugates of a basis

Let `M` be a `K`-algebra with a finite basis `b` indexed by `ι`, and let `g j` for
`j : ι` be pairwise distinct `K`-algebra maps `M → L` into a field. Dedekind's lemma on the
independence of characters says that the maps `g j` are linearly independent over `L`.
This file turns it into the statement that the square matrix with entries `c j * g j (b i)` is
invertible, for every family `c` of units of `L`.

The second statement applies this to the powers `φ ^ j`, `j < k`, of an automorphism `φ` of `L`
that fixes `K`, after one map `M → L`, and then applies a ring homomorphism `ψ` to every entry.

If `M / K` is a finite separable extension of fields and `L` splits the minimal polynomials of its
elements, there are `[M : K]` such maps, so they form a basis of the `K`-linear maps `M → L`. In
particular every `K`-linear map `M → L` is a linear combination of the embeddings of `M`.

## Main results

* `Module.Basis.isUnit_det_units_mul_apply`: the matrix `(c j * g j (b i))` has a unit
  determinant when the algebra maps `g j` are pairwise distinct.
* `Module.Basis.isUnit_det_map_mul_pow_apply`: for a `K`-algebra map `f : M → L`, the matrix
  `(ψ (c j * (φ ^ j) (f (b i))))` has a unit determinant when the maps `φ ^ j ∘ f`, `j < k`, are
  pairwise distinct.
* `LinearMap.exists_forall_apply_eq_sum_mul_algHom`: for a finite separable extension `M / K` that
  splits in `L`, every `K`-linear map `M → L` is a linear combination of the embeddings `M → L`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Section 8.2.
-/

public section

namespace Module.Basis

variable {ι K M L : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring K] [Semiring M] [Field L]
  [Algebra K M] [Algebra K L]

/-- **The matrix of conjugates of a basis is invertible.** Let `b` be a basis of a `K`-algebra `M`
indexed by `ι`, let `g j` be pairwise distinct `K`-algebra maps `M → L`, and let `c j` be units
of `L`. Then the matrix with entries `c j * g j (b i)` has a unit determinant. -/
theorem isUnit_det_units_mul_apply (b : Basis ι K M) {g : ι → M →ₐ[K] L}
    (hg : Function.Injective g) (c : ι → Lˣ) :
    IsUnit (Matrix.of fun j i => (c j : L) * g j (b i)).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  -- Dedekind's lemma: the maps `g j` are linearly independent over `L`.
  have hli := (linearIndependent_algHom_toLinearMap K M L).comp g hg
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro v hv j
  -- A relation between the rows is a relation between the maps `g j`, rescaled by the units.
  have hv' : ∑ j, (v j * (c j : L)) • (g j).toLinearMap = 0 := by
    refine b.ext fun i => ?_
    simpa [Finset.sum_apply, mul_assoc] using congr_fun hv i
  have h : v j * (c j : L) = 0 := hli (fun j => v j * (c j : L)) hv' j
  exact (mul_eq_zero.mp h).resolve_right (c j).ne_zero

/-- Let `b` be a `K`-basis of a `K`-algebra `M` with `k` elements, let `f : M → L` be a
`K`-algebra map, and let `φ` be a `K`-automorphism of `L` such that the maps `φ ^ j ∘ f`, `j < k`,
are pairwise distinct. For units `c j` of `L` and a ring homomorphism `ψ` from `L` to a commutative
ring, the matrix with entries `ψ (c j * (φ ^ j) (f (b i)))` has a unit determinant. For an
intermediate field `M` of `L / K` take `f = M.val`. -/
theorem isUnit_det_map_mul_pow_apply {L' : Type*} [CommRing L'] {k : ℕ} (b : Basis (Fin k) K M)
    (f : M →ₐ[K] L) (φ : L ≃ₐ[K] L)
    (hφ : Function.Injective fun j : Fin k => (φ ^ (j : ℕ)).toAlgHom.comp f)
    (c : Fin k → Lˣ) (ψ : L →+* L') :
    IsUnit (Matrix.of fun (j i : Fin k) => ψ ((c j : L) * (φ ^ (j : ℕ)) (f (b i)))).det := by
  have h := (b.isUnit_det_units_mul_apply hφ c).map ψ
  rw [RingHom.map_det] at h
  -- Applying `ψ` entrywise to the matrix of `h` gives the matrix of the statement.
  have e : ψ.mapMatrix (Matrix.of fun (j i : Fin k) =>
      (c j : L) * ((φ ^ (j : ℕ)).toAlgHom.comp f) (b i)) =
      Matrix.of fun (j i : Fin k) => ψ ((c j : L) * (φ ^ (j : ℕ)) (f (b i))) := by
    ext j i
    simp
  rw [← e]
  exact h

end Module.Basis

/-- **Linear maps are combinations of embeddings.** Let `M / K` be a finite separable extension
of fields and let `L` be an extension of `K` in which the minimal polynomial of every element of `M`
splits. For every `K`-linear map `f : M → L` there are coefficients `c σ` in `L`, indexed by the
embeddings `σ : M → L`, with `f x = ∑ σ, c σ * σ x`. -/
theorem LinearMap.exists_forall_apply_eq_sum_mul_algHom {K M L : Type*} [Field K] [Field M]
    [Field L] [Algebra K M] [Algebra K L] [FiniteDimensional K M] [Algebra.IsSeparable K M]
    (hL : ∀ x : M, ((minpoly K x).map (algebraMap K L)).Splits) (f : M →ₗ[K] L) :
    ∃ c : (M →ₐ[K] L) → L, ∀ x, f x = ∑ σ, c σ * σ x := by
  have hf : f ∈ Submodule.span L (Set.range (AlgHom.toLinearMap : (M →ₐ[K] L) → M →ₗ[K] L)) := by
    rw [(linearIndependent_algHom_toLinearMap K M L).span_eq_top_of_card_eq_finrank'
      (by rw [AlgHom.card_of_splits K M L hL, Module.finrank_linearMap_self])]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hf
  exact ⟨c, fun x ↦ by simpa using (LinearMap.congr_fun hc x).symm⟩
