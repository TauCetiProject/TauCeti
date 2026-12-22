/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Cocharacter
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.KlingenLevel
-- Non-public, used only in the proofs: membership in a conjugate subgroup and its images, and the
-- finiteness of the quotients by the powers of an ideal.
import Mathlib.RingTheory.Ideal.Quotient.Index
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# The Klingen level and the Klingen cocharacters

Let `R` be a commutative ring that embeds into a commutative ring `K`, let `ϖ : R` have invertible
image `π` in `K`, and let `f` be a homomorphism from `R` to a field. Let `Π` be the image in
`GSp(l ⊕ l, K)` of the Klingen level at `i : l`, and let `t = μ_{inl i}(π)` for the Klingen
cocharacter `μ_{inl i}`. This file describes the elements of the conjugates of `Π` by `t`. If
`R ⧸ (ϖ)` is finite, then `Π ∩ t Π t⁻¹` has finite index in `Π`, so that the double coset `Π t Π`
has a Hecke operator. No order on `l` and no Borel subgroup is involved.

## Main results

* `TauCeti.GSp.klingenCocharacter_mem_klingenParabolic`: `μ_{inl i}` takes values in the Klingen
  parabolic subgroup.
* `TauCeti.GSp.exists_mem_klingenLevel_map_mul_klingenCocharacter_eq_of_mem_klingenParabolic`: if a
  similitude `q` over `R` lies in the Klingen parabolic subgroup over `K`, then `t q t⁻¹ ∈ Π`.
* `TauCeti.GSp.map_mem_conjAct_smul_map_klingenLevel_iff`: the elements of `(x t) Π (x t)⁻¹`, for a
  similitude `x` over `R` that maps `e_i` to another basis vector.
* `TauCeti.GSp.isFiniteRelIndex_conjAct_klingenCocharacter`: `Π ∩ t Π t⁻¹` has finite index in `Π`.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, §5.1.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

namespace GSp

/-! ### The Klingen parabolic subgroup -/

section KlingenParabolic

variable {l R K F : Type*} [Fintype l] [DecidableEq l] [CommRing R] [Field K] [Algebra R K]
  [Field F] {f : R →+* F} {ϖ : R} {π : Kˣ} {i : l}

/-- `μ_{inl i}(c)` stabilises the line of `e_i`. -/
theorem klingenCocharacter_mem_klingenParabolic (i : l) (c : Kˣ) :
    klingenCocharacter l K (Sum.inl i) c ∈ klingenParabolic l K i :=
  mem_klingenParabolic_iff.2 fun k hk ↦ by simp [hk]

/-- If a similitude `q` over `R` stabilises the line of `e_i` over `K`, then `t q t⁻¹` lies in the
Klingen level for `t = μ_{inl i}(π)`. -/
theorem exists_mem_klingenLevel_map_mul_klingenCocharacter_eq_of_mem_klingenParabolic
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π) {q : GSp l R}
    (hq : map l (algebraMap R K) q ∈ klingenParabolic l K i) :
    ∃ g ∈ klingenLevel l f i, map l (algebraMap R K) g * klingenCocharacter l K (Sum.inl i) π =
      klingenCocharacter l K (Sum.inl i) π * map l (algebraMap R K) q := by
  have hq₀ (d : l ⊕ l) (hd : d ≠ Sum.inl i) : (q : GL (l ⊕ l) R).val d (Sum.inl i) = 0 :=
    hinj (by simpa using mem_klingenParabolic_iff.1 hq d hd)
  obtain ⟨g, hg⟩ := (exists_map_mul_klingenCocharacter_eq_iff (a := Sum.inl i) (h := q)
    hinj hπ).2 fun d ↦ by
      by_cases hd : d = Sum.inl i
      · simp [hd, klingenWeight_def]
      · simp [hq₀ d hd]
  -- `t q t⁻¹` stabilises the line of `e_i`, because `t` and `q` do.
  have hgP : map l (algebraMap R K) g ∈ klingenParabolic l K i := by
    rw [eq_mul_inv_of_mul_eq hg]
    have ht := klingenCocharacter_mem_klingenParabolic i π
    exact mul_mem (mul_mem ht hq) (inv_mem ht)
  refine ⟨g, mem_klingenLevel_iff.2 fun d hd ↦ ?_, hg⟩
  rw [hinj (a₁ := (g : GL (l ⊕ l) R).val d (Sum.inl i)) (a₂ := 0)
    (by simpa using mem_klingenParabolic_iff.1 hgP d hd), map_zero]

end KlingenParabolic

/-! ### Conjugates of the Klingen level -/

section Conj

variable {l R K F : Type*} [Fintype l] [DecidableEq l] [CommRing R] [CommRing K] [Algebra R K]
  [Field F] {f : R →+* F} {ϖ : R} {π : Kˣ} {i : l} {j : l ⊕ l}

/-- Let `x` be a similitude over `R` that maps `e_i` to `e_j` and `f_i` to a multiple of
`e_{j.swap}`, and let `t = μ_{inl i}(π)`. An element `h` of `x Π x⁻¹`, for the Klingen level `Π`,
lies in `(x t) Π (x t)⁻¹` exactly when the column of `h` with index `j.swap` is divisible by `ϖ²` at
`j` and by `ϖ` at the other indices different from `j.swap`. -/
theorem map_mem_conjAct_smul_map_klingenLevel_iff (hinj : Function.Injective (algebraMap R K))
    (hπ : algebraMap R K ϖ = π) {x h : GSp l R}
    (hx : ((x : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single j 1) {u : R}
    (hx' : ((x : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inr i) 1 =
      Pi.single j.swap u)
    (hh : h ∈ ConjAct.toConjAct x • klingenLevel l f i) :
    map l (algebraMap R K) h ∈ ConjAct.toConjAct
        (map l (algebraMap R K) x * klingenCocharacter l K (Sum.inl i) π) •
          (klingenLevel l f i).map (map l (algebraMap R K)) ↔
      ∀ d, ϖ ^ klingenWeight j d ∣
        ((h : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) d j.swap := by
  -- `ConjAct` acts on subgroups by the images under conjugation.
  have hmap : ConjAct.toConjAct (map l (algebraMap R K) x) •
      (klingenLevel l f i).map (map l (algebraMap R K)) =
        (ConjAct.toConjAct x • klingenLevel l f i).map (map l (algebraMap R K)) :=
    ((klingenLevel l f i).map_map_conj (map l (algebraMap R K)) x).symm
  rw [← exists_klingenCocharacter_mul_map_eq_iff hinj hπ,
    map_mul_klingenCocharacter_eq (algebraMap R K) (a := Sum.inl i) hx hx' π, map_mul, mul_smul,
    hmap, Subgroup.mem_conjAct_smul_iff]
  constructor
  · rintro ⟨g, -, hg⟩
    exact ⟨g, by rw [hg]; group⟩
  · rintro ⟨g, hg⟩
    rw [Subgroup.mem_conjAct_smul_iff, inv_mul_mul_mem_klingenLevel_iff hx] at hh
    refine ⟨g, Subgroup.mem_conjAct_smul_iff.2 <| (inv_mul_mul_mem_klingenLevel_iff hx).2 fun d hd ↦
      by rw [apply_eq_mul_pow_klingenWeight hinj hπ hg, map_mul, hh d hd, zero_mul], ?_⟩
    rw [eq_inv_mul_of_mul_eq hg, mul_assoc]

variable (i) in
/-- For the Klingen level `Π` and `t = μ_{inl i}(π)`, the subgroup `Π ∩ t Π t⁻¹` has finite index in
`Π` if `R ⧸ (ϖ)` is finite: it contains the elements of `Π` that are congruent to `1` modulo
`ϖ²`. -/
theorem isFiniteRelIndex_conjAct_klingenCocharacter [Finite (R ⧸ Ideal.span {ϖ})]
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π) :
    (ConjAct.toConjAct (klingenCocharacter l K (Sum.inl i) π) •
      (klingenLevel l f i).map (map l (algebraMap R K))).IsFiniteRelIndex
        ((klingenLevel l f i).map (map l (algebraMap R K))) := by
  have := Ideal.finite_quotient_pow (Submodule.fg_span_singleton ϖ) 2
  have := Subgroup.isFiniteRelIndex_of_finiteIndex
    (H := (map l (Ideal.Quotient.mk (Ideal.span {ϖ} ^ 2))).ker) (K := klingenLevel l f i)
  have := this.inf (inferInstance : (klingenLevel l f i).IsFiniteRelIndex (klingenLevel l f i))
  rw [← Subgroup.isFiniteRelIndex_comap_iff]
  refine Subgroup.isFiniteRelIndex_of_le_left (H := (map l (Ideal.Quotient.mk
    (Ideal.span {ϖ} ^ 2))).ker ⊓ klingenLevel l f i) _ fun h ⟨hh, hhk⟩ ↦ ?_
  have h1 (a : l ⊕ l) : ((1 : GSp l R) : GL (l ⊕ l) R).val *ᵥ Pi.single a 1 = Pi.single a 1 := by
    rw [OneMemClass.coe_one, Units.val_one, one_mulVec]
  have h₁ := (map_mem_conjAct_smul_map_klingenLevel_iff (f := f) (i := i) (j := Sum.inl i) hinj hπ
    (h1 _) (h1 _) (h := h) (by simpa using hhk)).2 fun d ↦ ?_
  · simpa using h₁
  · have h₂ := congrArg (fun M : GSp l (R ⧸ Ideal.span {ϖ} ^ 2) ↦
      (M : GL (l ⊕ l) (R ⧸ Ideal.span {ϖ} ^ 2)).val d (Sum.inr i)) (MonoidHom.mem_ker.1 hh)
    by_cases hd : d = Sum.inr i
    · simp [hd, klingenWeight_def]
    · refine (pow_dvd_pow ϖ (klingenWeight_le_two _ d)).trans ?_
      rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.Quotient.eq_zero_iff_mem]
      simpa [hd] using h₂

end Conj

end GSp

end TauCeti
