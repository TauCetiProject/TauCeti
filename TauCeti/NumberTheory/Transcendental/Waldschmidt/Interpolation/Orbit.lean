/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Stabilizer
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.VanishingIdeal
import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Stabilizer orbits of the differential-translation ideals

Let `p` be an ideal in the polynomial ring of the additive group times the torus,
and write its stabilizer as `U × μ_N`. At a zero `(u, a)` of `p` with `a ≠ 0`,
every member of `p` vanishes on `(u, a) · (U × μ_N)`. Thus `p` is contained in
the corresponding coset ideal. This includes `N = 0`: taking the closure of the
torus orbit adds the points with torus coordinate zero.

Suppose that `p` contains the next differential-translation ideal
`I((r + 1) A, (r + 1) S₀)`. The first `S₀ + 1` invariant derivatives of
`I(r A, r S₀)` then vanish on every translate by `γ(s)`, `s ∈ A`, of this
stabilizer coset. When the invariant direction is transverse to the stabilizer,
Wüstholz's Hilbert-function inequality supplies the factor `S₀ + 1` for their
union. This connects the differential-translation construction with the coset
Hilbert functions used in the algebraic-group zero estimate.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*,
  Springer (2000), §8.4.1 and §9.2.3, Proposition 9.16.
-/

public section

open MvPolynomial Set
open scoped Pointwise

namespace TauCeti

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- An ideal is contained in the ideal of the stabilizer coset through any of its zeros
whose torus coordinate is nonzero. For an infinite torus stabilizer this also accounts for
the boundary with torus coordinate zero in the closure of the coset. -/
theorem _root_.Ideal.le_waldschmidtCosetIdeal_stabilizer
    (I : Ideal (MvPolynomial (Option (Fin (n + 1))) K))
    {x : Option (Fin (n + 1)) → K} (hx : x ∈ zeroLocus K I) (ha : x none ≠ 0) :
    I ≤ I.waldschmidtStabilizerDirections.waldschmidtCosetIdeal
      (Nat.card I.waldschmidtTorusStabilizer) (fun j ↦ x (some j)) (x none) := by
  let N := Nat.card I.waldschmidtTorusStabilizer
  have hpoint {y : Option (Fin (n + 1)) → K}
      (hy : (fun j ↦ y (some j)) - (fun j ↦ x (some j)) ∈
        I.waldschmidtStabilizerDirections) (hyN : y none ^ N = x none ^ N)
      (hy0 : y none ≠ 0) : y ∈ zeroLocus K I := by
    have hc : (y none / x none) ^ N = 1 := by
      rw [div_pow, hyN, div_self (pow_ne_zero N ha)]
    have hzero : (fun i ↦ i.elim ((y none / x none) * x none)
        (fun j ↦ x (some j) + (y (some j) - x (some j)))) ∈ zeroLocus K I := by
      intro F hF
      have hmem := (le_comap_waldschmidtGroupTranslate_iff (div_ne_zero hy0 ha)).mpr
        ⟨hy, hc⟩ hF
      rw [Ideal.mem_comap, RingHom.coe_coe] at hmem
      simpa only [aeval_eq_eval, eval_waldschmidtGroupTranslate, Pi.sub_apply] using hx _ hmem
    convert hzero using 1
    funext i
    cases i <;> simp [div_mul_cancel₀ _ ha]
  rw [← Submodule.vanishingIdeal_zeroLocus_waldschmidtCosetIdeal
    (U := I.waldschmidtStabilizerDirections)
    (N := N) (u := fun j ↦ x (some j)) (a := x none)
    (by by_cases hN : N = 0 <;> simp_all)]
  apply le_zeroLocus_iff_le_vanishingIdeal.mp
  intro y hy
  rw [Submodule.zeroLocus_waldschmidtCosetIdeal] at hy
  obtain ⟨hy, hyN⟩ := hy
  by_cases hy0 : y none = 0
  · have hN : N = 0 := by
      by_contra hN
      exact pow_ne_zero N ha (by simpa [hy0, zero_pow hN] using hyN.symm)
    have hclosure := mem_zeroLocus_vanishingIdeal_of_forall_add_smul_mem
      (k := K) (S := zeroLocus K I) (x := y) (v := Pi.single none 1) (fun t ht ↦
        hpoint (by simpa using hy) (by simp [hN]) (by simpa [hy0] using ht))
    exact zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus I) hclosure
  · exact hpoint hy hyN hy0

/-- If an ideal contains the next member of the sumset chain, the remaining derivatives
of the preceding member vanish on all grid translates of a stabilizer coset through a zero
of that ideal. No primality, finiteness of the translation set, or transversality is needed. -/
theorem prolongation_waldschmidtDifferentialTranslateIdeal_nsmul_le_iInf_waldschmidtCosetIdeal
    (α : Fin (n + 1) → Kˣ) (b : Fin (n + 1) → K)
    (F : MvPolynomial (Option (Fin (n + 1))) K) (A : Set (Fin (n + 1) → ℤ))
    (r S₀ : ℕ) (p : Ideal (MvPolynomial (Option (Fin (n + 1))) K))
    (hnext : waldschmidtDifferentialTranslateIdeal α b F ((r + 1) • A) ((r + 1) * S₀) ≤ p)
    {x : Option (Fin (n + 1)) → K} (hx : x ∈ zeroLocus K p) (ha : x none ≠ 0) :
    waldschmidtDerivation.prolongation
        (waldschmidtDifferentialTranslateIdeal α b F (r • A) (r * S₀)) S₀ ≤
      ⨅ s : A, p.waldschmidtStabilizerDirections.waldschmidtCosetIdeal
        (Nat.card p.waldschmidtTorusStabilizer)
        ((fun j ↦ x (some j)) + waldschmidtPoint b s) (↑(∏ j, α j ^ s.val j) * x none) := by
  apply le_iInf
  intro s
  rw [← Submodule.comap_waldschmidtTranslate_waldschmidtCosetIdeal α b s,
    prolongation_waldschmidtDifferentialTranslateIdeal]
  refine le_trans ?_ (Ideal.comap_mono (hnext.trans (p.le_waldschmidtCosetIdeal_stabilizer hx ha)))
  simpa only [add_nsmul, one_nsmul, add_mul, one_mul] using
    waldschmidtDifferentialTranslateIdeal_le_comap α b F (r • A) s.property (r * S₀ + S₀)

/-- An ideal containing the next differential-translation ideal, with a zero in the torus and
transverse to the invariant direction, supplies a finite union of stabilizer cosets on which
the preceding ideal vanishes with multiplicity at least `S₀ + 1`. The displayed inequality is
the Hilbert-function form of this multiplicity bound; its shift is independent of `T`. -/
theorem exists_add_one_mul_multiWeightHilbertFunction_waldschmidtDifferentialTranslateIdeal_le
    (α : Fin (n + 1) → Kˣ) (b : Fin (n + 1) → K)
    (F : MvPolynomial (Option (Fin (n + 1))) K)
    {A : Set (Fin (n + 1) → ℤ)} (hA : A.Finite) (r S₀ : ℕ)
    (p : Ideal (MvPolynomial (Option (Fin (n + 1))) K))
    (hY : X none ∉ p.radical) (hD : ∃ Q ∈ p, waldschmidtDerivation Q ∉ p)
    (hnext : waldschmidtDifferentialTranslateIdeal α b F ((r + 1) • A) ((r + 1) * S₀) ≤ p)
    {κ : Type*} {w : κ → Option (Fin (n + 1)) → ℕ} (hw : ∀ i, ∃ k, w k i ≠ 0) :
    ∃ x ∈ zeroLocus K p, x none ≠ 0 ∧ ∃ C : κ → ℕ, ∀ T : κ → ℕ,
      (S₀ + 1) * MvPolynomial.multiWeightHilbertFunction w
          (⨅ s : A, p.waldschmidtStabilizerDirections.waldschmidtCosetIdeal
            (Nat.card p.waldschmidtTorusStabilizer)
            ((fun j ↦ x (some j)) + waldschmidtPoint b s) (↑(∏ j, α j ^ s.val j) * x none)) T ≤
        MvPolynomial.multiWeightHilbertFunction w
          (waldschmidtDifferentialTranslateIdeal α b F (r • A) (r * S₀)) (T + S₀ • C) := by
  have hex : ∃ x ∈ zeroLocus K p, x none ≠ 0 := by
    by_contra! h
    apply hY
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) p]
    intro x hx
    simpa using h x hx
  obtain ⟨x, hx, ha⟩ := hex
  have hUN : Pi.single 0 1 ∉ p.waldschmidtStabilizerDirections ∨
      Nat.card p.waldschmidtTorusStabilizer ≠ 0 := by
    by_contra! h
    obtain ⟨Q, hQ, hDQ⟩ := hD
    exact hDQ (Derivation.mem_logarithmic_iff.mp
      (waldschmidtDerivation_mem_logarithmic_iff.mpr h) Q hQ)
  have := hA.to_subtype
  obtain ⟨C, hC⟩ :=
    exists_add_one_mul_multiWeightHilbertFunction_iInf_waldschmidtCosetIdeal_le
      hw
      (u := fun s : A ↦ (fun j ↦ x (some j)) + waldschmidtPoint b s)
      (a := fun s : A ↦ ↑(∏ j, α j ^ s.val j) * x none)
      (fun s ↦ mul_ne_zero (Units.ne_zero _) ha) hUN
  refine ⟨x, hx, ha, C, hC _ S₀ ?_⟩
  exact (waldschmidtDerivation.prolongation_le_iff _ _ S₀).mp
    (prolongation_waldschmidtDifferentialTranslateIdeal_nsmul_le_iInf_waldschmidtCosetIdeal
      α b F A r S₀ p hnext hx ha)

end TauCeti
