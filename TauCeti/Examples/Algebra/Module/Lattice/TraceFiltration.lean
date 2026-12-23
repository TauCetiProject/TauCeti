/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import TauCeti.Algebra.Module.Lattice.TraceFiltration
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# Lattices with the same trace filtration

Let `R` be a discrete valuation ring with uniformizer `t` and fraction field `K`. For `a ∈ R`, let

```text
Λ_a = R t² e₀ + R (e₁ + a t e₀) ⊆ K².
```

All of these lattices have elementary divisors `{0, 2}` relative to `R²`, and they all induce the
same trace filtration on the residue space `R² / 𝔪 R²`. On the other hand `Λ_a = Λ_b` only if
`a ≡ b` modulo `𝔪`. Hence the trace filtration does not determine a lattice of given type.

For `R = L⟦t⟧` and `a ∈ L` these lattices are defined over `L`, so in equal characteristic a
rationality condition does not help. In mixed characteristic, a lattice over `B_dR⁺` stable under
the Galois group is determined by its filtration (`TauCeti.rationalFiltration_inj`), because the
Galois group acts nontrivially on `t`.

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  §3.6, <https://arxiv.org/abs/2208.07195>.
-/

public section

open IsLocalRing Module Submodule

namespace TauCeti

variable {R : Type*} (K : Type*) [CommRing R] [Field K] [Algebra R K]

/-- The lattice `R t² e₀ + R (e₁ + a t e₀)` in `K²`. -/
def shearedLattice (t a : R) : Submodule R (Fin 2 → K) :=
  span R {![algebraMap R K (t ^ 2), 0], ![algebraMap R K (a * t), 1]}

variable {K}

/-- Coordinates of the vectors of `R t² e₀ + R (e₁ + a t e₀)`. -/
theorem mem_shearedLattice_iff {t a : R} {x : Fin 2 → K} :
    x ∈ shearedLattice K t a ↔ ∃ r s : R,
      x 0 = algebraMap R K (r * t ^ 2 + s * (a * t)) ∧ x 1 = algebraMap R K s := by
  rw [shearedLattice, mem_span_pair]
  refine exists₂_congr fun r s ↦ ?_
  rw [eq_comm, funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_zero,
    zero_add]
  simp only [Algebra.smul_def, map_add, map_mul, mul_one]

variable [IsFractionRing R K]

/-- For `t ≠ 0`, the lattice `R t² e₀ + R (e₁ + a t e₀)` is a full lattice. -/
theorem isFullLattice_shearedLattice {t : R} (ht : t ≠ 0) (a : R) :
    (shearedLattice K t a).IsFullLattice K := by
  have h0 : algebraMap R K t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht
  refine isFullLattice_span (Set.toFinite _) <| eq_top_iff.2 fun x _ ↦ mem_span_pair.2
    ⟨(x 0 - x 1 * algebraMap R K (a * t)) / algebraMap R K t ^ 2, x 1, ?_⟩
  ext i
  fin_cases i <;> simp [h0]

/-- The lattices `R t² e₀ + R (e₁ + a t e₀)` are different for different residues of `a`. -/
theorem shearedLattice_eq_iff {t : R} (ht : Irreducible t) {a b : R} :
    shearedLattice K t a = shearedLattice K t b ↔ t ∣ a - b := by
  have hinj := IsFractionRing.injective R K
  have : IsDomain R := .of_faithfulSMul R K
  constructor
  · intro h
    have ha : ![algebraMap R K (a * t), 1] ∈ shearedLattice K t b :=
      h ▸ mem_shearedLattice_iff.mpr ⟨0, 1, by simp, by simp⟩
    obtain ⟨r, s, h₀, h₁⟩ := mem_shearedLattice_iff.mp ha
    obtain rfl : 1 = s := hinj (by simpa using h₁)
    have h₀ : a * t = r * t ^ 2 + 1 * (b * t) := hinj (by simpa using h₀)
    exact ⟨r, mul_right_cancel₀ ht.ne_zero (by linear_combination h₀)⟩
  · have key {a b : R} (h : t ∣ a - b) : shearedLattice K t a ≤ shearedLattice K t b := by
      obtain ⟨c, hc⟩ := h
      intro x hx
      obtain ⟨r, s, h₀, h₁⟩ := mem_shearedLattice_iff.mp hx
      refine mem_shearedLattice_iff.mpr ⟨r + s * c, s, h₀.trans (congrArg _ ?_), h₁⟩
      linear_combination s * t * hc
    exact fun h ↦ le_antisymm (key h) (key (by rwa [← neg_sub, dvd_neg]))

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- All the lattices `R t² e₀ + R (e₁ + a t e₀)` have elementary divisors `{0, 2}` relative to
`R²`. -/
theorem latticeElementaryDivisors_shearedLattice {t : R} (ht : Irreducible t) (a : R)
    [(shearedLattice K t a).IsFullLattice K] :
    (span R (Set.range (Pi.basisFun K (Fin 2)))).latticeElementaryDivisors K
      (shearedLattice K t a) = {2, 0} := by
  have hv : LinearIndependent K ![![1, 0], ![algebraMap R K (a * t), 1]] := by
    refine LinearIndependent.pair_iff.2 fun s u h ↦ ?_
    obtain rfl : u = 0 := by simpa using congrFun h 1
    simpa using congrFun h 0
  rw [latticeElementaryDivisors_eq_of_linearIndependent hv _ ht ![2, 0]]
  · simp [Multiset.insert_eq_cons, ← Multiset.cons_coe]
  · rw [shearedLattice]
    congr 1
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      eq_comm (a := x)]
    simp
  · ext x
    rw [Matrix.range_cons_cons_empty, mem_span_pair, Basis.mem_span_iff_repr_mem]
    simp only [Fin.forall_fin_two, Pi.basisFun_repr, Set.mem_range]
    constructor
    · rintro ⟨r, s, rfl⟩
      exact ⟨⟨r + s * (a * t), by simp [Algebra.smul_def]⟩, ⟨s, by simp [Algebra.smul_def]⟩⟩
    · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
      refine ⟨r - s * (a * t), s, ?_⟩
      ext i
      fin_cases i <;> simp [Algebra.smul_def, hr, hs]

/-- **The trace filtration does not determine the lattice.** All the lattices
`R t² e₀ + R (e₁ + a t e₀)` induce the same trace filtration on `R² / 𝔪 R²`. -/
theorem traceFiltration_shearedLattice_eq {t : R} (ht : Irreducible t) (a b : R) :
    (span R (Set.range (Pi.basisFun K (Fin 2)))).traceFiltration K (shearedLattice K t a) =
      (span R (Set.range (Pi.basisFun K (Fin 2)))).traceFiltration K (shearedLattice K t b) := by
  have h0 : algebraMap R K t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
  have hπ : (Units.mk0 _ h0 : K) = algebraMap R K t := Units.val_mk0 h0
  suffices key : ∀ (a b : R) (i : ℤ),
      (span R (Set.range (Pi.basisFun K (Fin 2)))).traceFiltration K (shearedLattice K t a) i ≤
        (span R (Set.range (Pi.basisFun K (Fin 2)))).traceFiltration K (shearedLattice K t b) i from
    funext fun i ↦ le_antisymm (key a b i) (key b a i)
  intro a b i x hx
  obtain ⟨v, hv, rfl⟩ := (mem_traceFiltration_iff ht hπ).mp hx
  -- Shear `v` by `e₁ ↦ e₁ + (b - a) t e₀`: this carries `Λ_a` to `Λ_b` and is the identity mod `t`.
  obtain ⟨s, hs⟩ := (Basis.mem_span_iff_repr_mem R _ _).mp v.property 1
  let e : span R (Set.range (Pi.basisFun K (Fin 2))) :=
    ⟨Pi.basisFun K (Fin 2) 0, subset_span ⟨0, rfl⟩⟩
  refine (mem_traceFiltration_iff ht hπ).mpr ⟨v + (t * (s * (b - a))) • e, ?_, ?_⟩
  · refine mem_pointwise_smul_iff_inv_smul_mem.mpr ?_
    obtain ⟨r, s', h₀, h₁⟩ := mem_shearedLattice_iff.mp (mem_pointwise_smul_iff_inv_smul_mem.mp hv)
    rw [Pi.basisFun_repr] at hs
    have he₀ : ((v + (t * (s * (b - a))) • e : span R _) : Fin 2 → K) 0 =
        (v : Fin 2 → K) 0 + algebraMap R K (t * (s * (b - a))) := by
      simp [e, Algebra.smul_def]
    have he₁ : ((v + (t * (s * (b - a))) • e : span R _) : Fin 2 → K) 1 = (v : Fin 2 → K) 1 := by
      simp [e]
    rw [Pi.smul_apply, Units.smul_def, smul_eq_mul] at h₀ h₁
    refine mem_shearedLattice_iff.mpr ⟨r, s', ?_, ?_⟩
    · rw [Pi.smul_apply, he₀, Units.smul_def, smul_eq_mul]
      simp only [map_add, map_sub, map_mul] at h₀ ⊢
      linear_combination h₀ + algebraMap R K t * (algebraMap R K b - algebraMap R K a) *
        (h₁ + ((Units.mk0 _ h0 ^ i)⁻¹ : Kˣ) * hs)
    · rw [Pi.smul_apply, he₁, Units.smul_def, smul_eq_mul, h₁]
  · rw [Submodule.Quotient.eq, add_sub_cancel_left, mul_smul]
    exact smul_mem_smul ((mem_maximalIdeal t).mpr ht.not_isUnit) mem_top

end TauCeti
