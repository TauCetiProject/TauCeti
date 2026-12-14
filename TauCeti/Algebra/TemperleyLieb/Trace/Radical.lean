/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.QuantumDimension
public import TauCeti.RingTheory.TraceFunctional.Radical

/-!
# Trace radicals in the Temperley–Lieb tower

For an unnormalized Markov trace, strand inclusion pulls back the later trace radical
exactly to the earlier one. Consequently it induces injective algebra maps between the
trace-radical quotients. This is purely algebraic: no positivity or invertibility of the
loop parameter is required.

The Jones–Wenzl projection belongs to the trace radical precisely when its quantum
dimension vanishes, provided the quantum integers used in its construction are units.
These are the negligible projections killed in the positive Jones quotients.

The radical and quotient trace are the general constructions `LinearMap.traceRadical`
and `LinearMap.quotientTrace`; this file supplies the `IsMarkovTrace.traceRadical` and
`IsMarkovTrace.Quotient` shorthands together with their tower-specific properties.
The strand maps `quotientStrandIncl` are defined at every `n ≥ 0` via `strandInclAll`, and are
injective at every successor level `n + 1` and at level `0` whenever multiplication by `δ` is
injective.

## References

* D. Penneys, *Unitary Quantum Symmetries Lite*, Chapter 4, Sections 4.3–4.5.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of algebras*,
  MSRI Publications 14, Springer, 1989.
-/

public section

namespace TauCeti.TemperleyLieb.IsMarkovTrace

variable {R : Type*} [CommRing R] {δ : R}
  {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R}
  (htr : IsMarkovTrace R δ tr)

/-- The multiplication-pairing radical of a Markov trace at level `n`. -/
abbrev traceRadical (n : ℕ) : Ideal (TemperleyLieb R δ n) :=
  (tr n).traceRadical (htr.map_mul_comm n)

/-- Unfolding `htr.traceRadical n` to the underlying `LinearMap.traceRadical`. -/
theorem traceRadical_def (n : ℕ) :
    htr.traceRadical n = (tr n).traceRadical (htr.map_mul_comm n) :=
  rfl

/-- Membership in `htr.traceRadical n` is vanishing of `tr n (x * y)` for all `y`. -/
theorem mem_traceRadical_iff {n : ℕ} {x : TemperleyLieb R δ n} :
    x ∈ htr.traceRadical n ↔ ∀ y, tr n (x * y) = 0 :=
  (tr n).mem_traceRadical (htr.map_mul_comm n)

/-- The trace-radical quotient of `TemperleyLieb R δ n` for a Markov trace `htr`. -/
abbrev Quotient (n : ℕ) := TemperleyLieb R δ n ⧸ htr.traceRadical n

/-- Linear maps from a trace quotient are determined by the two parts of the tower
normal form, as in the characterization of the quotient expectation. -/
theorem quotient_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M] {n : ℕ}
    {f g : htr.Quotient (n + 2) →ₗ[R] M}
    (h₁ : ∀ a, f (Ideal.Quotient.mk _ (strandIncl a)) = g (Ideal.Quotient.mk _ (strandIncl a)))
    (h₂ : ∀ a b, f (Ideal.Quotient.mk _ (strandIncl a * e δ (Fin.last n) * strandIncl b)) =
      g (Ideal.Quotient.mk _ (strandIncl a * e δ (Fin.last n) * strandIncl b))) :
    f = g := by
  let q := (Ideal.Quotient.mkₐ R (htr.traceRadical (n + 2))).toLinearMap
  have hq : f ∘ₗ q = g ∘ₗ q := by
    refine LinearMap.ext_on (span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top n) ?_
    rintro _ (⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩) <;>
      simp only [q, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
    · exact h₁ a
    · exact h₂ a b
  ext x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa only [q, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
    using LinearMap.congr_fun hq a

/-- Reflection preserves and reflects membership in the trace radical. -/
theorem reflect_mem_traceRadical_iff {n : ℕ} (x : TemperleyLieb R δ n) :
    reflect n x ∈ htr.traceRadical n ↔ x ∈ htr.traceRadical n := by
  have h := LinearMap.comap_traceRadical_of_surjective (htr.map_mul_comm n)
    (htr.map_mul_comm n) (reflect n) (by ext; simp [htr.map_reflect])
    (fun y ↦ ⟨reflect n y, reflect_reflect y⟩)
  simpa only [Ideal.mem_comap, RingHom.coe_coe, traceRadical_def] using
    SetLike.ext_iff.mp h x

/-- Strand inclusion pulls back the trace radical exactly, even at zero loop parameter. -/
@[simp]
theorem comap_traceRadical_strandIncl (n : ℕ) :
    Ideal.comap (strandIncl (R := R) (δ := δ) (n := n)) (htr.traceRadical (n + 2)) =
      htr.traceRadical (n + 1) := by
  ext x
  simp only [Ideal.mem_comap, RingHom.coe_coe, mem_traceRadical_iff]
  constructor
  · intro hx y
    have hz := hx (strandIncl y * e δ (Fin.last n))
    simpa only [← mul_assoc, ← map_mul, htr.map_strandIncl_mul_e_last] using hz
  · intro hx
    let f := tr (n + 2) ∘ₗ LinearMap.mulLeft R (strandIncl x)
    have hf : f = 0 := by
      refine LinearMap.ext_on (span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top n) ?_
      rintro _ (⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
      · simp only [f, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
        rw [← map_mul, htr.map_strandIncl, hx a, mul_zero]
      · simp only [f, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
        rw [← mul_assoc, ← mul_assoc, ← map_mul,
          htr.map_strandIncl_mul_e_last_mul, mul_assoc, hx (a * b)]
    exact fun y ↦ LinearMap.congr_fun hf y

/-- Adding a straight strand maps `htr.traceRadical n` into `htr.traceRadical (n + 1)` at every
level `n ≥ 0`, with no hypothesis on `δ`. -/
theorem traceRadical_le_comap_strandInclAll (n : ℕ) :
    htr.traceRadical n ≤
      Ideal.comap (strandInclAll (R := R) (δ := δ) n) (htr.traceRadical (n + 1)) := by
  cases n with
  | zero =>
    intro x hx
    rw [mem_traceRadical_iff] at hx
    have h0 := hx 1
    rw [eq_algebraMap_aug_of_le_one (Nat.zero_le 1) x, Algebra.algebraMap_eq_smul_one, mul_one,
      map_smul, htr.map_one, pow_zero, smul_eq_mul, mul_one] at h0
    rw [Ideal.mem_comap, RingHom.coe_coe, strandInclAll_zero, h0, map_zero]
    exact (htr.traceRadical 1).zero_mem
  | succ n =>
    rw [strandInclAll_succ]
    exact (htr.comap_traceRadical_strandIncl n).ge

/-- `strandInclAll n` pulls back the trace radical exactly at every successor level unconditionally,
and at level `0` whenever multiplication by `δ` is injective. -/
@[simp]
theorem comap_traceRadical_strandInclAll (n : ℕ)
    (hδ : n = 0 → Function.Injective (δ * ·)) :
    Ideal.comap (strandInclAll (R := R) (δ := δ) n) (htr.traceRadical (n + 1)) =
      htr.traceRadical n := by
  cases n with
  | zero =>
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ htr.traceRadical_le_comap_strandInclAll 0 hx⟩
    rw [Ideal.mem_comap, RingHom.coe_coe, mem_traceRadical_iff] at hx
    have h1 := hx 1
    simp only [strandInclAll_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      map_smul, htr.map_one, zero_add, pow_one, smul_eq_mul] at h1
    have haug : aug x = 0 := (hδ rfl) (by simpa [mul_comm] using h1)
    rw [eq_algebraMap_aug_of_le_one (Nat.zero_le 1) x, haug, map_zero]
    exact (htr.traceRadical 0).zero_mem
  | succ n => rw [strandInclAll_succ]; exact htr.comap_traceRadical_strandIncl n

/-- Strand inclusion preserves and reflects trace-radical membership. -/
theorem strandIncl_mem_traceRadical_iff {n : ℕ} (x : TemperleyLieb R δ (n + 1)) :
    strandIncl x ∈ htr.traceRadical (n + 2) ↔ x ∈ htr.traceRadical (n + 1) := by
  rw [← htr.comap_traceRadical_strandIncl n, Ideal.mem_comap, RingHom.coe_coe]

/-- Unital algebra strand map `htr.Quotient n →ₐ[R] htr.Quotient (n + 1)` (`n ≥ 0`),
injective at every successor level `n + 1` and at level `0` whenever `(δ * ·)` is injective.
These are algebraic quotients; no norm or star structure is asserted here. -/
def quotientStrandIncl (n : ℕ) : htr.Quotient n →ₐ[R] htr.Quotient (n + 1) :=
  Ideal.quotientMapₐ (htr.traceRadical (n + 1)) (strandInclAll n)
    (htr.traceRadical_le_comap_strandInclAll n)

/-- The strand inclusion is the quotient map induced by `strandInclAll`. -/
theorem quotientStrandIncl_def (n : ℕ) :
    htr.quotientStrandIncl n = Ideal.quotientMapₐ (htr.traceRadical (n + 1)) (strandInclAll n)
      (htr.traceRadical_le_comap_strandInclAll n) := (rfl)

/-- The induced strand map is computed by applying `strandInclAll` to any representative. -/
@[simp]
theorem quotientStrandIncl_mk (n : ℕ) (x : TemperleyLieb R δ n) :
    htr.quotientStrandIncl n (Ideal.Quotient.mk (htr.traceRadical n) x) =
      Ideal.Quotient.mk (htr.traceRadical (n + 1)) (strandInclAll n x) :=
  Ideal.quotient_map_mkₐ _ _ _

/-- On zero strands, `quotientStrandIncl 0` sends a quotient class to the scalar image of the
representative's augmentation. -/
theorem quotientStrandIncl_zero_mk (x : TemperleyLieb R δ 0) :
    htr.quotientStrandIncl 0 (Ideal.Quotient.mk (htr.traceRadical 0) x) =
      algebraMap R (htr.Quotient 1) (aug x) := by
  rw [quotientStrandIncl_mk, strandInclAll_zero, Ideal.Quotient.mk_algebraMap]

/-- The strand map between trace-radical quotients is injective at every successor level, and at
level `0` whenever multiplication by `δ` is injective. -/
theorem quotientStrandIncl_injective (n : ℕ) (hδ : n = 0 → Function.Injective (δ * ·)) :
    Function.Injective (htr.quotientStrandIncl n) :=
  Ideal.quotientMap_injective' (H := htr.traceRadical_le_comap_strandInclAll n)
    (htr.comap_traceRadical_strandInclAll n hδ).le

/-- The quotient traces retain the unnormalized strand-inclusion factor `δ`. -/
@[simp]
theorem quotientTrace_quotientStrandIncl (n : ℕ) (x : htr.Quotient n) :
    (tr (n + 1)).quotientTrace (htr.map_mul_comm (n + 1)) (htr.quotientStrandIncl n x) =
      δ * (tr n).quotientTrace (htr.map_mul_comm n) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [htr.quotientStrandIncl_mk]
  exact (LinearMap.quotientTrace_mk _ _ _).trans <| (htr.map_strandInclAll n _).trans <|
    congrArg (δ * ·) (LinearMap.quotientTrace_mk _ _ _).symm

/-- A Jones–Wenzl projection is negligible exactly when its next quantum integer vanishes.
No invertibility assumption is imposed on that next quantum integer. -/
theorem jonesWenzl_mem_traceRadical_iff {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    jonesWenzl δ n ∈ htr.traceRadical n ↔ qInt R δ (n + 1) = 0 := by
  rw [mem_traceRadical_iff]
  constructor
  · intro hf
    have hz := hf 1
    simpa only [mul_one, htr.map_jonesWenzl n h] using hz
  · intro hz y
    rw [jonesWenzl_mul h, map_smul, htr.map_jonesWenzl n h, hz, smul_zero]

end TauCeti.TemperleyLieb.IsMarkovTrace
