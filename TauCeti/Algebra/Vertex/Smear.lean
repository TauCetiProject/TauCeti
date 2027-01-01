/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.NthProduct
public import TauCeti.RingTheory.LaurentSeries.Lattice

/-!
# Smeared fields

A field `B(z) = ∑ₙ B₍ₙ₎ z⁻ⁿ⁻¹` on a module `V` can be integrated against a Laurent series `f(z)`.
The result is the endomorphism

`B{f} = Res f(z) B(z) dz = ∑ₙ fₙ B₍ₙ₎`

of `V`, which is a finite sum on every vector. The modes are the values `B₍ₙ₎ = B{zⁿ}` on the
monomials. Smeared fields are the coordinate-free form of the modes: the Laurent series `f` may be
multiplied, differentiated or composed with a change of coordinate, whereas a mode `B₍ₙ₎` refers to
the chosen coordinate `z`.

Fields form a module over the Laurent series, and `B{f}` is the zeroth mode of the field
`f(z) B(z)`. The products `A₍ₙ₎ B` of fields are linear over Laurent series in `B`.

## Main definitions

* `VertexOperator.smear`: the smeared field `B{f}`, bilinear in `f` and `B`.

## Main results

* `VertexOperator.smear_single`, `VertexOperator.smear_smul`, `VertexOperator.smear_idField`: the
  values on monomials, on the products `g(z) B(z)` and on the identity field.
* `VertexOperator.smear_derivative`: integration by parts, `(∂B){f} = -B{f'}`.
* `VertexOperator.smear_apply_eq_sum_Ico`: on a vector, `B{f}` is a finite sum of modes.
* `VertexOperator.eq_smear_apply`: smearing is determined by its values on the monomials.
* `VertexOperator.nthProduct_smul_right`: the product `A₍ₙ₎ B` is linear over Laurent series in `B`.
  Its forms for `n : ℕ` and `n = -1` are `VertexOperator.nonnegResidueProduct_smul_right` and
  `VertexOperator.normalOrder_laurentSeries_smul_right`.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §4.1, for the
  endomorphisms attached to a state and a function.
-/

public section

noncomputable section

open scoped LaurentSeries PowerSeries VertexOperator
open Finset HahnSeries TauCeti.LaurentSeries

attribute [local instance 1100] HahnSeries.instAlgebra

namespace VertexOperator

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- **The smeared field** `B{f} = Res f(z) B(z) dz = ∑ₖ fₖ B₍ₖ₎`, the zeroth mode of `f(z) B(z)`. On
a vector it is a finite sum (`VertexOperator.smear_apply_eq_sum_Ico`). -/
def smear : R⸨X⸩ →ₗ[R] VertexOperator R V →ₗ[R] Module.End R V :=
  LinearMap.mk₂ R (fun f B ↦ (f • B)[[0]]) (fun f g B ↦ by rw [add_smul, map_add, Pi.add_apply])
    (fun r f B ↦ by rw [smul_assoc, map_smul, Pi.smul_apply])
    (fun f A B ↦ by rw [smul_add, map_add, Pi.add_apply])
    fun r f B ↦ by rw [smul_comm, map_smul, Pi.smul_apply]

/-- The smeared field is the zeroth mode of the product with the Laurent series. -/
theorem smear_apply (f : R⸨X⸩) (B : VertexOperator R V) : smear f B = (f • B)[[0]] := (rfl)

/-- The modes are the smeared fields of the monomials. -/
@[simp]
theorem smear_single (k : ℤ) (r : R) (B : VertexOperator R V) :
    smear (single k r) B = r • B[[k]] := by
  rw [smear_apply, ncoeff_single_smul, zero_add]

/-- Smearing `g(z) B(z)` by `f` is smearing `B(z)` by `f g`. -/
@[simp]
theorem smear_smul (f g : R⸨X⸩) (B : VertexOperator R V) :
    smear f (g • B) = smear (f * g) B := by
  rw [smear_apply, smear_apply, mul_smul]

/-- The modes of `f(z) B(z)` as smeared fields. -/
@[simp]
theorem ncoeff_smul (f : R⸨X⸩) (B : VertexOperator R V) (n : ℤ) :
    (f • B)[[n]] = smear (single n 1 * f) B := by
  rw [← smear_smul, smear_single, one_smul]

/-- If `f` has order at least `N` and the modes of index at least `N` kill `v`, then
`B{f}` kills `v`. -/
theorem smear_apply_eq_zero {f : R⸨X⸩} {N : ℤ} (hf : f ∈ lattice R R N) {B : VertexOperator R V}
    {v : V} (hB : ∀ n, N ≤ n → (B[[n]]) v = 0) : smear f B v = 0 := by
  rw [smear_apply, ncoeff_apply, HVertexOperator.coeff_apply_apply, LinearMap.smul_apply,
    HahnModule.coeff_smul]
  refine sum_eq_zero fun p hp ↦ ?_
  simp only [mem_vaddAntidiagonal, mem_support, ne_eq, vadd_eq_add] at hp
  refine absurd ?_ hp.2.1
  have h := hB (-p.2 - 1) (by have := mt (coeff_eq_zero_of_mem_lattice hf) hp.1; omega)
  rwa [ncoeff_apply, HVertexOperator.coeff_apply_apply, show -(-p.2 - 1) - 1 = p.2 by ring] at h

/-- **Smeared fields are finite sums of modes on each vector.** -/
theorem smear_apply_eq_sum_Ico {f : R⸨X⸩} {M N : ℤ} (hf : f ∈ lattice R R M)
    {B : VertexOperator R V} {v : V} (hB : ∀ n, N ≤ n → (B[[n]]) v = 0) :
    smear f B v = ∑ k ∈ Ico M N, f.coeff k • (B[[k]]) v := by
  have h := smear_apply_eq_zero (sub_sum_single_mem_lattice hf N) hB
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero] at h
  simp [h, map_sum, LinearMap.sum_apply]

/-- **Uniqueness of smearing.** For a vector `v`, the map `f ↦ B{f} v` is the only linear map on
Laurent series which kills some lattice and has the values `B₍ₙ₎ v` on the monomials. -/
theorem eq_smear_apply {T : R⸨X⸩ →ₗ[R] V} {N : ℤ} (hT : ∀ f ∈ lattice R R N, T f = 0)
    {B : VertexOperator R V} {v : V} (h : ∀ n : ℤ, T (single n 1) = (B[[n]]) v) (f : R⸨X⸩) :
    T f = smear f B v := by
  obtain ⟨M, hM⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  refine LinearMap.congr_fun (linearMap_ext_single_one_of_lattice (a := max M N)
    (g := (smear.flip B).flip v) (fun f hf ↦ ?_) fun n ↦ by simp [h]) f
  exact (hT f (lattice_antitone (le_max_right _ _) hf)).trans
    (smear_apply_eq_zero (lattice_antitone (le_max_left _ _) hf) hM).symm

/-- **Integration by parts:** smearing the derivative of a field by `f` is smearing the field by
`-f'`. -/
@[simp]
theorem smear_derivative (f : R⸨X⸩) (B : VertexOperator R V) :
    smear f (derivative B) = -smear (_root_.LaurentSeries.derivative R f) B := by
  ext v
  obtain ⟨N, hN⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  refine (eq_smear_apply (N := N + 1)
    (T := -((smear.flip B).flip v).comp (_root_.LaurentSeries.derivative R)) (fun f hf ↦ ?_)
    (fun n ↦ ?_) f).symm
  · have hf' := derivative_mem_lattice hf
    rw [add_sub_cancel_right] at hf'
    simp [-_root_.LaurentSeries.derivative_apply, smear_apply_eq_zero hf' hN]
  · simp [Int.cast_smul_eq_zsmul]

/-- Smearing by a power series involves the modes of nonnegative index only. -/
theorem smear_coe_apply_eq_sum_range (g : R⟦X⟧) {N : ℕ} {B : VertexOperator R V} {v : V}
    (hB : ∀ n : ℤ, N ≤ n → (B[[n]]) v = 0) :
    smear (g : R⸨X⸩) B v = ∑ n ∈ range N, PowerSeries.coeff n g • (B[[(n : ℤ)]]) v := by
  rw [smear_apply_eq_sum_Ico (coe_powerSeries_mem_lattice_zero g) hB, Int.Ico_eq_finset_map,
    sum_map, sub_zero, Int.toNat_natCast]
  simp

/-- The modes of `f(z) B(z)` are finite sums of modes of `B(z)` on each vector. -/
theorem ncoeff_smul_apply_eq_sum_Ico {f : R⸨X⸩} {M N : ℤ} (hf : f ∈ lattice R R M)
    {B : VertexOperator R V} {n : ℤ} {v : V} (hB : ∀ k, N ≤ k → (B[[n + k]]) v = 0) :
    ((f • B)[[n]]) v = ∑ k ∈ Ico M N, f.coeff k • (B[[n + k]]) v := by
  have h (k : ℤ) : ((single n 1 : R⸨X⸩) • B)[[k]] = B[[n + k]] := by
    rw [ncoeff_single_smul, one_smul, add_comm]
  rw [ncoeff_smul, mul_comm, ← smear_smul,
    smear_apply_eq_sum_Ico hf (N := N) fun k hk ↦ (by rw [h, hB k hk])]
  simp only [h]

/-- A vector is killed by the smeared fields `B{f}` for all `f` of sufficiently high order. -/
theorem exists_forall_smear_apply_eq_zero (B : VertexOperator R V) (v : V) :
    ∃ N : ℤ, ∀ f ∈ lattice R R N, smear f B v = 0 :=
  let ⟨N, hN⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  ⟨N, fun _ hf ↦ smear_apply_eq_zero hf hN⟩

/-- The smeared identity field is the residue. -/
@[simp]
theorem smear_idField (f : R⸨X⸩) :
    smear f (idField : VertexOperator R V) = f.coeff (-1) • 1 := by
  ext v
  obtain ⟨M, hM⟩ := exists_forall_mem_lattice R (fun _ : Unit ↦ f)
  have hM' := lattice_antitone (R := R) (V := R) (min_le_left M (-1)) (hM ())
  rw [smear_apply_eq_sum_Ico hM' (N := 0) fun n hn ↦ by
      rw [ncoeff_idField, ite_eq_right (by omega), LinearMap.zero_apply],
    sum_eq_single_of_mem (-1) (by simp) fun k _ hk ↦ (by
      rw [ncoeff_idField, ite_eq_right hk, LinearMap.zero_apply, smul_zero])]
  rw [ncoeff_idField, ite_eq_left rfl, LinearMap.smul_apply]

/-- **Naturality.** A linear map which intertwines the modes of two fields intertwines the smeared
fields. -/
theorem comp_smear {A : VertexOperator R V} {B : VertexOperator R W} (T : V →ₗ[R] W)
    (h : ∀ n : ℤ, T ∘ₗ A[[n]] = B[[n]] ∘ₗ T) (f : R⸨X⸩) :
    T ∘ₗ smear f A = smear f B ∘ₗ T := by
  ext v
  have h' (n : ℤ) (v : V) : T ((A[[n]]) v) = (B[[n]]) (T v) := LinearMap.congr_fun (h n) v
  obtain ⟨M, hM⟩ := exists_forall_mem_lattice R (fun _ : Unit ↦ f)
  obtain ⟨N, hN⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, smear_apply_eq_sum_Ico (hM ()) hN,
    smear_apply_eq_sum_Ico (hM ()) fun n hn ↦ (by rw [← h', hN n hn, map_zero])]
  simp only [map_sum, map_smul, h']

/-- The product `A₍ₙ₎ B` is linear over Laurent series in its second argument. -/
@[simp]
theorem nthProduct_smul_right (n : ℤ) (f : R⸨X⸩) (A B : VertexOperator R V) :
    nthProduct n A (f • B) = f • nthProduct n A B := by
  refine ext_ncoeff fun m ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨M, hM⟩ := exists_forall_mem_lattice R (fun _ : Unit ↦ f)
  obtain ⟨K₁, hK₁⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨K₂, hK₂⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  -- The number of terms of the mode formula can be chosen uniformly in the shift by `k ≥ M`.
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K₁ : ℤ) ≤ K ∧ K₂ - m - M ≤ K :=
    ⟨K₁ + (K₂ - m - M).toNat, by omega, by omega⟩
  have hv (k : ℤ) (hk : M ≤ k) := ncoeff_nthProduct_apply_eq_sum n A B (m + k) v (K := K)
    (fun i hi ↦ hK₁ i (by omega)) fun i hi ↦ hK₂ _ (by omega)
  -- A common cutoff for the modes of `B` on the vectors in the mode formula.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ (i : ℕ) (k : ℤ), N ≤ k → (B[[k]]) ((A[[(i : ℤ)]]) v) = 0 := by
    obtain ⟨N, hN⟩ := B.exists_forall_ncoeff_add_apply_ncoeff_eq_zero A v 0
    refine ⟨N, fun i k hk ↦ ?_⟩
    lift k to ℕ using by omega
    simpa using hN i k (mod_cast hk)
  obtain ⟨K₃, hK₃⟩ := (nthProduct n A B).exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨P, hP⟩ : ∃ P : ℤ, K₂ - m ≤ P ∧ N + K - n - m ≤ P ∧ K₃ - m ≤ P :=
    ⟨max (K₂ - m) (max (N + K - n - m) (K₃ - m)), by omega, by omega, by omega⟩
  rw [ncoeff_smul_apply_eq_sum_Ico (hM ()) (N := P) fun k hk ↦ hK₃ _ (by omega),
    ncoeff_nthProduct_apply_eq_sum n A (f • B) m v (K := K) (fun i hi ↦ hK₁ i (by omega))
      fun i hi ↦ by
        rw [ncoeff_smul_apply_eq_sum_Ico (hM ()) (N := M) fun k hk ↦ hK₂ _ (by omega), Ico_self,
          sum_empty],
    sum_congr rfl fun k hk ↦ congrArg _ (hv k (mem_Ico.1 hk).1)]
  simp only [smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [ncoeff_smul_apply_eq_sum_Ico (hM ()) (N := P) fun k hk ↦ hK₂ _ (by omega),
    ncoeff_smul_apply_eq_sum_Ico (hM ()) (N := P) fun k hk ↦ hN i _ (by
      have := mem_range.1 hi; omega), map_sum, smul_sum, ← sum_sub_distrib, smul_sum, smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [add_right_comm m k, ← add_assoc n m k, add_sub_right_comm (n + m) k]
  simp only [map_smul, smul_sub, Units.smul_def, smul_comm _ (f.coeff k)]

/-- The products `A₍ₙ₎ B` with `n : ℕ` are linear over Laurent series in `B`. This is
`VertexOperator.nthProduct_smul_right` in the simp normal form at natural numbers. -/
@[simp]
theorem nonnegResidueProduct_smul_right (n : ℕ) (f : R⸨X⸩) (A B : VertexOperator R V) :
    nonnegResidueProduct n A (f • B) = f • nonnegResidueProduct n A B := by
  simpa only [nthProduct_natCast] using nthProduct_smul_right n f A B

/-- The normally ordered product is linear over Laurent series in its second argument. This is
`VertexOperator.nthProduct_smul_right` in the simp normal form at `-1`. -/
@[simp]
theorem normalOrder_laurentSeries_smul_right (f : R⸨X⸩) (A B : VertexOperator R V) :
    normalOrder A (f • B) = f • normalOrder A B := by
  simpa only [nthProduct_neg_one, normalOrderₗ_apply] using nthProduct_smul_right (-1) f A B

end VertexOperator
