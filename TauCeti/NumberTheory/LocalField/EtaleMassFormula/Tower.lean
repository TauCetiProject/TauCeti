/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.GaloisSet.Wreath
public import TauCeti.NumberTheory.LocalField.EtaleMassFormula.WreathMass
public import TauCeti.NumberTheory.LocalField.EtaleMassFormula.Relative
import TauCeti.Data.ENNReal.Factorial
import TauCeti.FieldTheory.Galois.GaloisSet.Wreath.FiberCount
import TauCeti.NumberTheory.LocalField.EtaleMassFormula.SubfieldCount

/-!
# The mass of towers with a field as base

Let `ρ` be a wreath Galois set with transitive base, and let `L = ρ.baseField i` be the field
fixed by the stabilizer of any base point. Its full orbits are the orbits of the relative
Galois set `ρ.fiber i`, with the same fixed fields in the separable closure. Thus its
discriminant exponent over the ground field is the relative discriminant exponent
`d_K(ρ.fiber i)` (`TauCeti.WreathGaloisSet.discriminantExponent_eq_fiber`).

The tower law gives `m * d(L/K) ≤ d(X)`, so the subtraction in Wood's counting function is
exact. In particular
`c(ρ) = d(L/K) + (d_K(ρ.fiber i) - m * d(L/K))`
(`TauCeti.WreathGaloisSet.conductor_eq_baseField_add`). The second summand is the relative
weight evaluated by Bhargava's formula over `L`; its mass is `TauCeti.tsum_relativeGaloisSet`.
This separates the base and fibre weights in the mass formula for towers of étale algebras.

Summing first over the wreath Galois sets with a given transitive base
(`TauCeti.WreathGaloisSet.tsum_base_eq`) and then over the bases, that is, over the subextensions
`L` of degree `n` grouped by their residue degree, evaluates the transitive wreath mass
(`TauCeti.wreathTransitiveMass_eq`):
`T_{m,n}(K) = ∑_{f ∣ n} (1 / f) q ^ (-(n - f)) ∑_{k ≤ m} q(k, m - k) q ^ (-f k)`,
where `q` is the residue cardinality of `K` and `q(k, j)` is the number of partitions of `k` into
at most `j` parts. With the recursion `TauCeti.wreathMass_recursion` this determines the masses
`W_{m,n}(K)` of all towers of étale algebras.

## References

* K. S. Kedlaya, *Mass formulas for local Galois representations*, IMRN 2007, rnm021, §8.
* M. M. Wood, *Mass formulas for local Galois representations to wreath products and cross
  products*, Algebra & Number Theory **2** (2008), 391–405, §2, Lemma 2.2 and equations (4)–(7).
-/

public section

noncomputable section

open IntermediateField MulAction ValuativeRel
open scoped ENNReal Nat

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

namespace WreathGaloisSet

variable {m n : ℕ} [NeZero m]

/-- For a transitive base, the full discriminant exponent is the discriminant exponent over
`K` of the relative Galois set on any fibre. -/
theorem discriminantExponent_eq_fiber (ρ : WreathGaloisSet K m n)
    (hρ : ρ.base.IsTransitive) (i : Fin n) :
    ρ.discriminantExponent = (ρ.fiber i).discriminantExponent := by
  let := ρ.mulAction
  let := (ρ.fiber i).mulAction
  let E := ρ.fiberOrbitEquiv hρ i
  have hs (ω : MulAction.orbitRel.Quotient Gal(SeparableClosure K/K) (Fin n × Fin m)) :
      (Quotient.mk'' (i, (E.symm ω).out) :
        MulAction.orbitRel.Quotient Gal(SeparableClosure K/K) (Fin n × Fin m)) = ω := by
    calc
      _ = E (Quotient.mk'' (E.symm ω).out) := (ρ.fiberOrbitEquiv_mk hρ i _).symm
      _ = E (E.symm ω) := congrArg E (Quotient.out_eq' _)
      _ = ω := E.apply_symm_apply ω
  rw [discriminantExponent_def, orbitDiscriminantExponent_eq_finsum K _ hs,
    ← finsum_comp_equiv E, RelativeGaloisSet.discriminantExponent_def,
    subgroupOrbitDiscriminantExponent_def]
  simp only [Equiv.symm_apply_apply]
  exact finsum_congr fun ω ↦ congrArg
    (fun H ↦ (IntermediateField.fixedField H).discriminantExponent)
    (ρ.map_stabilizer_fiber i ω.out).symm

/-- Wood's counting function, when the base is a field, is the discriminant exponent of that
field plus the relative fibre weight. Thus its mass separates into a base weight and the
relative weight occurring in `tsum_relativeGaloisSet`. -/
theorem conductor_eq_baseField_add (ρ : WreathGaloisSet K m n)
    (hρ : ρ.base.IsTransitive) (i : Fin n) :
    ρ.conductor = (ρ.baseField i).discriminantExponent +
      ((ρ.fiber i).discriminantExponent - m * (ρ.baseField i).discriminantExponent) := by
  have hbase : ρ.base.discriminantExponent = (ρ.baseField i).discriminantExponent := by
    rw [baseField_def]
    exact ρ.base.discriminantExponent_of_isTransitive hρ i
  have hle : m * ρ.base.discriminantExponent ≤ ρ.discriminantExponent := by
    rw [hbase, ρ.discriminantExponent_eq_fiber hρ i, RelativeGaloisSet.discriminantExponent_eq]
    exact Nat.le_add_right _ _
  have hmul : (m - 1) * ρ.base.discriminantExponent + ρ.base.discriminantExponent =
      m * ρ.base.discriminantExponent := by
    simpa only [Nat.add_mul, Nat.one_mul] using
      congrArg (fun k ↦ k * ρ.base.discriminantExponent)
        (Nat.sub_add_cancel (NeZero.pos m))
  rw [conductor_def, ← ρ.discriminantExponent_eq_fiber hρ i, ← hbase]
  omega

/-- `conductor_eq_baseField_add` for a Galois set `χ` over a field `L` given only as equal to
`ρ.baseField i`, through which `ρ` acts on the fibre over `i`. -/
private theorem conductor_eq_of_val_apply_eq {ρ : WreathGaloisSet K m n}
    (hρ : ρ.base.IsTransitive) {i : Fin n} {L : IntermediateField K (SeparableClosure K)}
    (hL : ρ.baseField i = L) {χ : RelativeGaloisSet L m}
    (hχ : ∀ σ j, ρ.val σ.val (i, j) = (i, χ.val σ j)) :
    ρ.conductor = L.discriminantExponent +
      (χ.discriminantExponent - m * L.discriminantExponent) := by
  subst hL
  obtain rfl : ρ.fiber i = χ := RelativeGaloisSet.ext fun σ j ↦ by rw [fiber_val_apply, hχ]
  exact ρ.conductor_eq_baseField_add hρ i

/-- **The wreath Galois sets with a given transitive base.** Let `ρ₀` be a transitive Galois set of
size `n` and `L` the field fixed by the stabilizer of a label `i`. The weights `q ^ (-c(ρ))` of the
wreath Galois sets `ρ` with base `ρ₀` sum to `(m!) ^ n q ^ (-d(L / K))` times the mass
`∑_{k ≤ m} q(k, m - k) q ^ (-f k)` of the étale algebras of degree `m` over `L`, where `f` is the
residue degree of `L`, `q` the residue cardinality of `K`, and `q(k, j)` the number of partitions
of `k` into at most `j` parts. -/
theorem tsum_base_eq {ρ₀ : GaloisSet K n} (hρ₀ : ρ₀.IsTransitive) (i : Fin n) :
    ∑' ρ : {ρ : WreathGaloisSet K m n // ρ.base = ρ₀},
        1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.val.conductor =
      letI := ρ₀.mulAction
      letI L := fixedField (stabilizer Gal(SeparableClosure K/K) i)
      (m ! : ℝ≥0∞) ^ n * (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.discriminantExponent *
        ∑ k ∈ Finset.range (m + 1),
          (((Finset.univ : Finset k.Partition).filter fun π ↦ π.parts.card ≤ m - k).card :
              ℝ≥0∞) / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (L.inertiaDegree * k)) := by
  let := ρ₀.mulAction
  set L := fixedField (stabilizer Gal(SeparableClosure K/K) i)
  have : FiniteDimensional K L := ρ₀.finiteDimensional_fixedField_stabilizer i
  have hL (ρ : {ρ : WreathGaloisSet K m n // ρ.base = ρ₀}) : ρ.val.baseField i = L := by
    obtain ⟨ρ, rfl⟩ := ρ
    exact ρ.baseField_def i
  -- Group the wreath Galois sets by their action `Φ ρ` on the fibre over `i`.
  have hex (ρ : {ρ : WreathGaloisSet K m n // ρ.base = ρ₀}) :
      ∃ χ : RelativeGaloisSet L m, ∀ σ j, ρ.val.val σ.val (i, j) = (i, χ.val σ j) :=
    hL ρ ▸ ⟨ρ.val.fiber i, ρ.val.val_apply_fiber i⟩
  choose Φ hΦ using hex
  have hΦ_iff (ρ) (χ : RelativeGaloisSet L m) :
      Φ ρ = χ ↔ ∀ σ j, ρ.val.val σ.val (i, j) = (i, χ.val σ j) :=
    ⟨fun h ↦ h ▸ hΦ ρ, fun h ↦ RelativeGaloisSet.ext fun σ j ↦
      (Prod.ext_iff.1 ((hΦ ρ σ j).symm.trans (h σ j))).2⟩
  have hcard (χ : RelativeGaloisSet L m) : Nat.card (Φ ⁻¹' {χ}) = m ! ^ (n - 1) := by
    rw [← natCard_base_fiber hρ₀ χ]
    exact Nat.card_congr <| (Equiv.subtypeEquivRight fun ρ ↦ hΦ_iff ρ χ).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun ρ : WreathGaloisSet K m n ↦ ρ.base = ρ₀)
        fun ρ ↦ ∀ σ : L.fixingSubgroup, ∀ j, ρ.val σ.val (i, j) = (i, χ.val σ j))
  have hfib (χ : RelativeGaloisSet L m) :
      ∑' ρ : Φ ⁻¹' {χ}, 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.val.val.conductor =
        (m ! : ℝ≥0∞) ^ (n - 1) * (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.discriminantExponent *
          (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^
            (χ.discriminantExponent - m * L.discriminantExponent))) := by
    have : Finite (Φ ⁻¹' {χ}) :=
      Nat.finite_of_card_ne_zero (hcard χ ▸ pow_ne_zero _ m.factorial_ne_zero)
    have hc (ρ : Φ ⁻¹' {χ}) : ρ.val.val.conductor = L.discriminantExponent +
        (χ.discriminantExponent - m * L.discriminantExponent) := by
      have hρ : ρ.val.val.base.IsTransitive := by rwa [ρ.val.property]
      exact conductor_eq_of_val_apply_eq hρ (hL ρ.val) ((hΦ_iff ρ.val χ).1 ρ.property)
    simp only [hc, ENNReal.tsum_const, ENat.card_eq_coe_natCard, hcard, Nat.cast_pow,
      ENat.toENNReal_pow, ENat.toENNReal_coe, pow_add, one_div]
    rw [ENNReal.mul_inv (.inr (by finiteness)) (.inl (by finiteness))]
  rw [← tsum_fiberwise _ Φ, tsum_congr hfib, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ← tsum_relativeGaloisSet L m, ← pow_sub_one_mul i.pos.ne' (m ! : ℝ≥0∞)]
  -- The normalization `1 / m!` of the mass over `L` cancels one of the `n` factors `m!`.
  calc
    _ = (m ! : ℝ≥0∞) ^ (n - 1) * _ * (m ! * (m ! : ℝ≥0∞)⁻¹) := by
      rw [ENNReal.factorial_mul_inv_cancel, mul_one]
    _ = _ := by ring

end WreathGaloisSet

variable (K) in
/-- **The transitive wreath mass** ([Kedlaya 2007, §8], [Wood 2008, §2]): for `m, n ≥ 1`, the mass
of the towers `M / L / K` with `L` a field of degree `n` over `K` and `M` étale of degree `m` over
`L` is
`T_{m,n}(K) = ∑_{f ∣ n} (1 / f) q ^ (-(n - f)) ∑_{k ≤ m} q(k, m - k) q ^ (-f k)`,
where `q` is the residue cardinality of `K` and `q(k, j)` is the number of partitions of `k` into
at most `j` parts. The term of `f` is the contribution of the fields `L` of residue degree `f`. -/
theorem wreathTransitiveMass_eq (m n : ℕ) [NeZero m] (hn : 0 < n) :
    wreathTransitiveMass K m n =
      ∑ f ∈ n.divisors,
        1 / ((f : ℝ≥0∞) * (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n - f)) *
          ∑ k ∈ Finset.range (m + 1),
            (((Finset.univ : Finset k.Partition).filter fun π ↦ π.parts.card ≤ m - k).card :
                ℝ≥0∞) / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (f * k) := by
  let i : Fin n := ⟨0, hn⟩
  let S (f : ℕ) : ℝ≥0∞ := ∑ k ∈ Finset.range (m + 1),
    (((Finset.univ : Finset k.Partition).filter fun π ↦ π.parts.card ≤ m - k).card : ℝ≥0∞) /
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ (f * k)
  let g (L : IntermediateField K (SeparableClosure K)) : ℝ≥0∞ :=
    1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.discriminantExponent * S L.inertiaDegree
  -- Group the wreath Galois sets by their base.
  let B (ρ : {ρ : WreathGaloisSet K m n // ρ.base.IsTransitive}) :
    {ρ₀ : GaloisSet K n // ρ₀.IsTransitive} := ⟨ρ.val.base, ρ.property⟩
  have hB (ρ₀ : {ρ₀ : GaloisSet K n // ρ₀.IsTransitive}) :
      ∑' ρ : B ⁻¹' {ρ₀}, 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.val.val.conductor =
        (m ! : ℝ≥0∞) ^ n * (letI := ρ₀.val.mulAction
          g (fixedField (stabilizer Gal(SeparableClosure K/K) i))) := by
    let e : B ⁻¹' {ρ₀} ≃ {ρ : WreathGaloisSet K m n // ρ.base = ρ₀.val} :=
      (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff).trans
        (Equiv.subtypeSubtypeEquivSubtype (p := fun ρ : WreathGaloisSet K m n ↦ ρ.base.IsTransitive)
          (q := fun ρ ↦ ρ.base = ρ₀.val) fun h ↦ by rw [h]; exact ρ₀.property)
    exact (e.tsum_eq fun ρ ↦ 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ ρ.val.conductor).trans
      (WreathGaloisSet.tsum_base_eq ρ₀.property i)
  have hm : (m ! : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 m.factorial_ne_zero)
  have hcancel (x : ℝ≥0∞) : ((m ! : ℝ≥0∞) ^ n * n !)⁻¹ * ((m ! : ℝ≥0∞) ^ n * x) =
      (n ! : ℝ≥0∞)⁻¹ * x := by
    rw [ENNReal.mul_inv (.inl hm) (.inl (by finiteness)), mul_right_comm,
      ENNReal.inv_mul_cancel_left hm (by finiteness), mul_comm]
  rw [wreathTransitiveMass_def, ← tsum_fiberwise _ B, tsum_congr hB, ENNReal.tsum_mul_left, hcancel,
    GaloisSet.tsum_isTransitive i g, tsum_finrank_eq_sum_divisors hn.ne', ← mul_assoc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  obtain ⟨e, rfl⟩ := Nat.dvd_of_mem_divisors hf
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hn.ne'
  have hf1 : (f : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hf0
  have he : (e : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hn.ne')
  have hfac : ((f * e)! : ℝ≥0∞)⁻¹ * (f * e - 1)! * e = (f : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_factorial_mul_factorial_pred hn.ne', Nat.cast_mul,
      ENNReal.mul_inv (.inl hf1) (.inr he), ENNReal.inv_mul_cancel_right he (by finiteness)]
  have hg (L : {L : IntermediateField K (SeparableClosure K) //
      Module.finrank K L = f * e ∧ L.inertiaDegree = f}) :
      g L.val = 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.val.discriminantExponent * S f := by
    simp only [g, L.property.2]
  rw [tsum_congr hg, ENNReal.tsum_mul_right, tsum_inertiaDegree_eq hf0, Nat.mul_sub_one,
    div_eq_mul_inv, one_div, ENNReal.mul_inv (.inl hf1) (.inl (by finiteness)), ← hfac]
  ring

end TauCeti
