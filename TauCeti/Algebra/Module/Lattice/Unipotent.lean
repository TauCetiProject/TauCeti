/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.TraceFiltration

/-!
# The unipotent bilattice in `K²`

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `t`. For `c ∈ K`, the
lattice `TauCeti.unipotentLattice R c = R e₀ + R (c e₀ + e₁)` in `K²` is the image of the standard
lattice `R²` under the unipotent matrix with upper-right entry `c`. For `c = t⁻ⁿ` it is the
basic example of a bilattice `(K², R², R e₀ + R (e₁ + t⁻ⁿ e₀))` which is an extension of two
bilattices of type `{0}` but whose own type is `{-n, n}`:

* the elementary divisors of `R²` and `unipotentLattice R (t⁻ⁿ)` are `-n` and `n`;
* both lattices meet the line `K e₀` in `R e₀`, and both project onto `R` in the quotient
  `K² / K e₀ ≅ K`, so the induced bilattices on the line and on the quotient have type `{0}`;
* consequently the trace filtration is not additive along `0 → K → K² → K → 0`: for
  `-n < i ≤ n` the ambient `trFil^i` is a line, whereas the two outer trace filtrations have
  total dimension `2` for `i ≤ 0` and `0` for `i > 0`.

For `n = 1` this is the lattice with off-diagonal entry `t⁻¹` for the additive group embedded
unipotently in `GL₂`. The non-additivity of the trace filtration says that, although the
underlying sequence of vector spaces is exact, the trace-filtered sequence of residue spaces is
not.

## Main definitions

* `TauCeti.unipotentLattice`: the lattice `R e₀ + R (c e₀ + e₁)` in `K²`.

## Main statements

* `TauCeti.latticeElementaryDivisors_unipotentLattice`: the type of `(K², R², unipotentLattice R
  (t⁻ⁿ))` is `{-n, n}`.
* `TauCeti.latticeElementaryDivisors_comap_single_unipotentLattice`,
  `TauCeti.latticeElementaryDivisors_map_proj_unipotentLattice`: the induced bilattices on the line
  `K e₀` and on the quotient have type `{0}`.
* `TauCeti.finrank_traceFiltration_unipotentLattice_ne_add`: the trace filtration is not additive
  on the extension.

## References

* S. Howe and C. Klevdal, *Admissible pairs and p-adic Hodge structures I*, Examples 3.1.4 and
  3.1.11, <https://arxiv.org/abs/2308.11065>.
-/

public section

open IsLocalRing Module Submodule

namespace TauCeti

section Defs

variable (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- The lattice `R e₀ + R (c e₀ + e₁)` in `K²`, the image of the standard lattice `R²` under the
unipotent matrix with upper-right entry `c`. -/
def unipotentLattice (c : K) : Submodule R (Fin 2 → K) :=
  span R {![1, 0], ![c, 1]}

/-- The unipotent lattice with entry `0` is the standard lattice `R²`. -/
theorem unipotentLattice_zero :
    unipotentLattice R (0 : K) = span R (Set.range (Pi.basisFun K (Fin 2))) := by
  rw [unipotentLattice]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    Pi.basisFun_apply]
  constructor <;> rintro (rfl | rfl) <;> [left; right; left; right] <;>
    · ext i
      fin_cases i <;> simp

/-- The unipotent lattice meets the line `K e₀` in `R e₀`, whatever the entry `c`. -/
theorem comap_single_unipotentLattice (c : K) :
    (unipotentLattice R c).comap ((LinearMap.single K (fun _ : Fin 2 ↦ K) 0).restrictScalars R) =
      span R {1} := by
  ext x
  simp only [unipotentLattice, mem_comap, LinearMap.coe_restrictScalars, LinearMap.coe_single,
    mem_span_pair, mem_span_singleton]
  constructor
  · rintro ⟨a, b, h⟩
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), smul_zero,
      zero_add] at h₀ h₁
    refine ⟨a, ?_⟩
    rw [← h₀, ← one_mul c, ← smul_mul_assoc, h₁, zero_mul, add_zero]
  · rintro ⟨a, rfl⟩
    exact ⟨a, 0, by ext i; fin_cases i <;> simp⟩

/-- The unipotent lattice projects onto `R` in the quotient `K² / K e₀ ≅ K`, whatever the entry
`c`. -/
theorem map_proj_unipotentLattice (c : K) :
    (unipotentLattice R c).map ((LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K).restrictScalars R) =
      span R {1} := by
  rw [unipotentLattice, map_span, Set.image_pair]
  simp

variable [IsFractionRing R K]

instance (c : K) : (unipotentLattice R c).IsFullLattice K :=
  isFullLattice_span (Set.toFinite _) <| eq_top_iff.2 fun x _ ↦
    mem_span_pair.2 ⟨x 0 - c * x 1, x 1, by ext i; fin_cases i <;> simp; ring⟩

end Defs

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The type of the unipotent bilattice.** For a uniformizer `t`, the elementary divisors of
the standard lattice `R²` and the lattice `R e₀ + R (e₁ + t⁻ⁿ e₀)` are `-n` and `n`. -/
theorem latticeElementaryDivisors_unipotentLattice {t : R} (ht : Irreducible t) (n : ℕ) :
    (span R (Set.range (Pi.basisFun K (Fin 2)))).latticeElementaryDivisors K
      (unipotentLattice R (algebraMap R K t ^ (-n : ℤ))) = {-(n : ℤ), (n : ℤ)} := by
  have hπ : algebraMap R K t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
  -- The adapted basis of `R²` is `e₀ + tⁿ e₁, e₁`; rescaling it by `t⁻ⁿ, tⁿ` gives the basis
  -- `t⁻ⁿ e₀ + e₁, tⁿ e₁` of the unipotent lattice.
  have hv : LinearIndependent K ![![1, algebraMap R K t ^ n], ![0, 1]] := by
    refine LinearIndependent.pair_iff.2 fun s u h ↦ ?_
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, mul_zero, add_zero, Pi.zero_apply] at h₀ h₁
    subst h₀
    simpa using h₁
  have hw : (fun i ↦ algebraMap R K t ^ ![-(n : ℤ), (n : ℤ)] i •
      ![![1, algebraMap R K t ^ n], ![0, 1]] i) =
      ![![algebraMap R K t ^ (-n : ℤ), 1], ![0, algebraMap R K t ^ n]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hπ]
  rw [latticeElementaryDivisors_eq_of_linearIndependent hv _ ht ![-(n : ℤ), (n : ℤ)]]
  · simp [Multiset.insert_eq_cons, ← Multiset.cons_coe]
  · rw [hw, unipotentLattice, Matrix.range_cons_cons_empty]
    refine span_eq_span ?_ ?_ <;>
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_span_pair]
    · refine ⟨⟨0, 1, ?_⟩, ⟨-1, t ^ n, ?_⟩⟩ <;> ext i <;> fin_cases i <;>
        simp [Algebra.smul_def, hπ]
    · refine ⟨⟨t ^ n, -1, ?_⟩, ⟨1, 0, ?_⟩⟩ <;> ext i <;> fin_cases i <;>
        simp [Algebra.smul_def, hπ]
  · rw [← unipotentLattice_zero, unipotentLattice, Matrix.range_cons_cons_empty]
    refine span_eq_span ?_ ?_ <;>
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_span_pair]
    · refine ⟨⟨1, t ^ n, ?_⟩, ⟨0, 1, ?_⟩⟩ <;> ext i <;> fin_cases i <;> simp [Algebra.smul_def]
    · refine ⟨⟨1, -t ^ n, ?_⟩, ⟨0, 1, ?_⟩⟩ <;> ext i <;> fin_cases i <;> simp [Algebra.smul_def]

/-- **The induced bilattice on the line.** The standard lattice `R²` and the unipotent lattice
induce the same lattice `R e₀` on the line `K e₀`, so the induced bilattice has type `{0}`. -/
theorem latticeElementaryDivisors_comap_single_unipotentLattice (c : K) :
    letI := isFullLattice_comap (span R (Set.range (Pi.basisFun K (Fin 2))))
      (LinearMap.single K (fun _ : Fin 2 ↦ K) 0) (Pi.single_injective (M := fun _ : Fin 2 ↦ K) 0)
    letI := isFullLattice_comap (unipotentLattice R c)
      (LinearMap.single K (fun _ : Fin 2 ↦ K) 0) (Pi.single_injective (M := fun _ : Fin 2 ↦ K) 0)
    ((span R (Set.range (Pi.basisFun K (Fin 2)))).comap
        ((LinearMap.single K (fun _ : Fin 2 ↦ K) 0).restrictScalars R)).latticeElementaryDivisors K
      ((unipotentLattice R c).comap
        ((LinearMap.single K (fun _ : Fin 2 ↦ K) 0).restrictScalars R)) = {0} := by
  have := isFullLattice_comap (span R (Set.range (Pi.basisFun K (Fin 2))))
    (LinearMap.single K (fun _ : Fin 2 ↦ K) 0) (Pi.single_injective (M := fun _ : Fin 2 ↦ K) 0)
  have := isFullLattice_comap (unipotentLattice R c)
    (LinearMap.single K (fun _ : Fin 2 ↦ K) 0) (Pi.single_injective (M := fun _ : Fin 2 ↦ K) 0)
  rw [(latticeElementaryDivisors_eq_replicate_zero_iff _ _).2
    (by rw [← unipotentLattice_zero, comap_single_unipotentLattice, comap_single_unipotentLattice])]
  simp

/-- **The induced bilattice on the quotient.** The standard lattice `R²` and the unipotent lattice
both project onto `R` in the quotient `K² / K e₀ ≅ K`, so the induced bilattice has type `{0}`. -/
theorem latticeElementaryDivisors_map_proj_unipotentLattice (c : K) :
    letI := isFullLattice_map (span R (Set.range (Pi.basisFun K (Fin 2))))
      (LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K) (LinearMap.proj_surjective 1)
    letI := isFullLattice_map (unipotentLattice R c)
      (LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K) (LinearMap.proj_surjective 1)
    ((span R (Set.range (Pi.basisFun K (Fin 2)))).map
        ((LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K).restrictScalars R)).latticeElementaryDivisors K
      ((unipotentLattice R c).map
        ((LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K).restrictScalars R)) = {0} := by
  have := isFullLattice_map (span R (Set.range (Pi.basisFun K (Fin 2))))
    (LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K) (LinearMap.proj_surjective 1)
  have := isFullLattice_map (unipotentLattice R c)
    (LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K) (LinearMap.proj_surjective 1)
  rw [(latticeElementaryDivisors_eq_replicate_zero_iff _ _).2
    (by rw [← unipotentLattice_zero, map_proj_unipotentLattice, map_proj_unipotentLattice])]
  simp

/-- **The ambient trace filtration is a line.** For `-n < i ≤ n`, the trace filtration `trFil^i`
of the standard lattice `R²` against `R e₀ + R (e₁ + t⁻ⁿ e₀)` is one-dimensional. -/
theorem finrank_traceFiltration_unipotentLattice {t : R} (ht : Irreducible t) {n : ℕ} {i : ℤ}
    (h₁ : -(n : ℤ) < i) (h₂ : i ≤ n) :
    finrank (R ⧸ maximalIdeal R) ((span R (Set.range (Pi.basisFun K (Fin 2)))).traceFiltration K
      (unipotentLattice R (algebraMap R K t ^ (-n : ℤ))) i) = 1 := by
  rw [finrank_traceFiltration, latticeElementaryDivisors_unipotentLattice ht]
  simp [show -(n : ℤ) ≤ -i by omega, show -i < (n : ℤ) by omega]

/-- **The trace filtration is not exact on the unipotent extension.** For `-n < i ≤ n`, the
dimension of `trFil^i` of `(K², R², R e₀ + R (e₁ + t⁻ⁿ e₀))` is not the sum of the dimensions of
`trFil^i` of the induced bilattices on the line `K e₀` and on the quotient `K² / K e₀ ≅ K`: the
former is `1`, the latter `2` for `i ≤ 0` and `0` for `i > 0`. -/
theorem finrank_traceFiltration_unipotentLattice_ne_add {t : R} (ht : Irreducible t) {n : ℕ}
    {i : ℤ} (h₁ : -(n : ℤ) < i) (h₂ : i ≤ n) :
    finrank (R ⧸ maximalIdeal R) ((span R (Set.range (Pi.basisFun K (Fin 2)))).traceFiltration K
      (unipotentLattice R (algebraMap R K t ^ (-n : ℤ))) i) ≠
      finrank (R ⧸ maximalIdeal R) (((span R (Set.range (Pi.basisFun K (Fin 2)))).comap
          ((LinearMap.single K (fun _ : Fin 2 ↦ K) 0).restrictScalars R)).traceFiltration K
        ((unipotentLattice R (algebraMap R K t ^ (-n : ℤ))).comap
          ((LinearMap.single K (fun _ : Fin 2 ↦ K) 0).restrictScalars R)) i) +
      finrank (R ⧸ maximalIdeal R) (((span R (Set.range (Pi.basisFun K (Fin 2)))).map
          ((LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K).restrictScalars R)).traceFiltration K
        ((unipotentLattice R (algebraMap R K t ^ (-n : ℤ))).map
          ((LinearMap.proj 1 : (Fin 2 → K) →ₗ[K] K).restrictScalars R)) i) := by
  have := isFullLattice_span_singleton R (K := K) (v := (1 : K)) (by simp)
  rw [finrank_traceFiltration_unipotentLattice ht h₁ h₂, ← unipotentLattice_zero,
    comap_single_unipotentLattice, comap_single_unipotentLattice, map_proj_unipotentLattice,
    map_proj_unipotentLattice, finrank_traceFiltration, latticeElementaryDivisors_self]
  rcases le_or_gt i 0 with hi | hi
  · simp [Multiset.filter_singleton, hi]
  · simp [Multiset.filter_singleton, hi.not_ge]

end TauCeti
