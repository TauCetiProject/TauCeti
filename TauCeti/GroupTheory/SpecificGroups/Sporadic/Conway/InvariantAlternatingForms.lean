/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Monomial
public import TauCeti.LinearAlgebra.IntegralLattice.InvariantAlternatingForms
import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Octad
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.NormalClosure
import TauCeti.LinearAlgebra.Alternating.Basic

/-!
# Invariant alternating forms of the Leech lattice

An alternating `g`-form on `ℚ²⁴` is determined by its values on the families
`(e_{v 1}, …, e_{v g})` of distinct coordinate vectors, and up to sign such a value depends only on
the set `{v 1, …, v g}`. If the form is invariant under the isometry group `Co₀` of the Leech
lattice, then two kinds of isometries constrain these values.

* The sign change along a Golay codeword `c` multiplies the value on `S` by `(-1) ^ |S ∩ c|`. So the
  value vanishes unless `S` meets every codeword evenly; as the Golay code is self-dual, this says
  that `S` is itself a codeword. Hence there are no nonzero invariant forms in degree `g`
  unless `g` is the weight of a Golay codeword, that is, unless `g ∈ {0, 8, 12, 16, 24}`.
* The coordinate permutations by `M₂₄` are transitive on the codewords of weight `8` and on those of
  weight `16`. So in these degrees the value on one codeword determines the form.

In degree `24` the determinant is invariant, because the perfect group `Co₀` has no nontrivial
homomorphism to `{±1}`.

## Main results

* `TauCeti.Sporadic.Co0.invariantAlternatingForms_apply_single_eq_zero_of_indicator_notMem_code`: an
  invariant form vanishes on the coordinate vectors indexed by a set which is not a Golay
  codeword.
* `TauCeti.Sporadic.Co0.invariantAlternatingForms_leechLattice_eq_bot`: there are no nonzero
  invariant forms in degrees other than `0`, `8`, `12`, `16`, `24`.
* `TauCeti.Sporadic.Co0.finrank_invariantAlternatingForms_leechLattice_eight_le_one` and
  `TauCeti.Sporadic.Co0.finrank_invariantAlternatingForms_leechLattice_sixteen_le_one`: in degrees
  `8` and `16` the invariant forms have dimension at most one.
* `TauCeti.Sporadic.Co0.det_eq_one`: every isometry of the Leech lattice has determinant one.
* `TauCeti.Sporadic.Co0.finrank_invariantAlternatingForms_leechLattice_twentyFour`: in degree `24`
  the invariant forms are a line.

## References

* G. Chenevier and O. Taïbi, *Siegel modular forms of weight 13 and the Leech lattice*, §1.
-/

public section

namespace TauCeti.Sporadic.Co0

open IntegralLattice BinaryGolay

variable {g : ℕ} {ω : (Fin 24 → ℚ) [⋀^Fin g]→ₗ[ℚ] ℚ}

/-! ### Sign changes -/

/-- If a Golay codeword `c` has odd intersection with the coordinates `v 1, …, v g`, then an
invariant alternating form vanishes on the corresponding coordinate vectors. -/
private theorem apply_single_eq_zero_of_sum_ne_zero
    (hω : ω ∈ leechLattice.invariantAlternatingForms g) (v : Fin g → Fin 24)
    {c : Fin 24 → ZMod 2} (hc : c ∈ BinaryGolay.code) (hsum : ∑ k, c (v k) ≠ 0) :
    ω (fun k ↦ Pi.single (v k) 1) = 0 := by
  have h := mem_invariantAlternatingForms.mp hω
    (signChangeHom (Multiplicative.ofAdd ⟨c, hc⟩)) fun k ↦ Pi.single (v k) 1
  have hsingle : (fun k ↦ signChangeHom (Multiplicative.ofAdd ⟨c, hc⟩) (Pi.single (v k) 1)) =
      fun k ↦ (if c (v k) = 0 then (1 : ℚ) else -1) • Pi.single (v k) (1 : ℚ) := by
    funext k
    rw [signChangeHom_single, ← Pi.single_smul, smul_eq_mul, mul_one, toAdd_ofAdd]
  -- The product of the signs is `-1` to the number of coordinates `v k` in the support of `c`.
  have hodd : Odd (Finset.card {k | ¬c (v k) = 0}) := by
    rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.ne_zero_iff_eq_one]
    convert hsum using 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases (c (v k)).eq_zero_or_eq_one with hk | hk <;> simp [hk]
  rw [hsingle, ω.map_smul_univ, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul,
    hodd.neg_one_pow, neg_one_smul] at h
  exact self_eq_neg.mp h.symm

/-- **An invariant alternating form of the Leech lattice vanishes on the coordinate vectors indexed
by a set which is not a Golay codeword.** The Golay code is self-dual, so some codeword meets the
set in an odd number of coordinates, and the sign change along it negates the value. -/
theorem invariantAlternatingForms_apply_single_eq_zero_of_indicator_notMem_code
    (hω : ω ∈ leechLattice.invariantAlternatingForms g) {v : Fin g → Fin 24}
    (hv : Function.Injective v) (hcode : (Set.range v).indicator 1 ∉ BinaryGolay.code) :
    ω (fun k ↦ Pi.single (v k) 1) = 0 := by
  classical
  rw [← euclideanDual_code, Submodule.mem_euclideanDual] at hcode
  push Not at hcode
  obtain ⟨c, hc, hsum⟩ := hcode
  refine apply_single_eq_zero_of_sum_ne_zero hω v hc ?_
  convert hsum using 1
  rw [dotProduct, ← Finset.sum_image (s := Finset.univ) (f := c) fun _ _ _ _ h ↦ hv h]
  simp only [Set.indicator_apply, Set.mem_range, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- The indicator of `g` distinct coordinates is a word of weight `g`. -/
private theorem hammingNorm_indicator_range {v : Fin g → Fin 24} (hv : Function.Injective v) :
    hammingNorm ((Set.range v).indicator (1 : Fin 24 → ZMod 2)) = g := by
  classical
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Finset.hammingNorm_indicator_one,
    Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]

/-- **The Leech lattice has no nonzero invariant alternating form of degree `g` unless `g` is `0`,
`8`, `12`, `16` or `24`**, the weights of the Golay codewords. -/
theorem invariantAlternatingForms_leechLattice_eq_bot
    (hg : g ∉ ({0, 8, 12, 16, 24} : Finset ℕ)) :
    leechLattice.invariantAlternatingForms g = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun ω hω ↦
    (Pi.basisFun ℚ (Fin 24)).ext_alternating fun v hv ↦ ?_
  simp only [Pi.basisFun_apply]
  exact invariantAlternatingForms_apply_single_eq_zero_of_indicator_notMem_code hω hv fun hmem ↦
    hg (hammingNorm_indicator_range hv ▸ hammingNorm_mem hmem)

/-! ### Coordinate permutations -/

/-- If a coordinate permutation `σ ∈ M₂₄` carries the coordinates `s 1, …, s g` to `v 1, …, v g` in
some order, then an invariant alternating form vanishing on the first coordinate vectors vanishes on
the second. -/
private theorem apply_single_eq_zero_of_perm
    (hω : ω ∈ leechLattice.invariantAlternatingForms g) {s v : Fin g → Fin 24}
    (hs : Function.Injective s) (σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup)
    (hσ : ∀ k, (σ : Equiv.Perm (Fin 24)) (s k) ∈ Set.range v)
    (h0 : ω (fun k ↦ Pi.single (s k) 1) = 0) : ω (fun k ↦ Pi.single (v k) 1) = 0 := by
  have hinj : Function.Injective fun k ↦
      (Pi.single ((σ : Equiv.Perm (Fin 24)) (s k)) 1 : Fin 24 → ℚ) := fun _ _ h ↦
    hs ((σ : Equiv.Perm (Fin 24)).injective
      ((Pi.basisFun ℚ (Fin 24)).injective (by simpa using h)))
  obtain ⟨ε, hε⟩ := ω.exists_map_eq_units_smul (v := fun k ↦ Pi.single (v k) 1) hinj
    fun k ↦ (hσ k).imp fun _ h ↦ by rw [h]
  have hinv := mem_invariantAlternatingForms.mp hω (coordPermHom σ) fun k ↦ Pi.single (s k) 1
  simp only [coordPermHom_single] at hinv
  rw [hε, hinv, h0, smul_zero]

/-- If `M₂₄` is transitive on the Golay codewords of weight `g`, then the invariant alternating
forms of degree `g` have dimension at most one: the form is determined by its value on one
codeword. -/
private theorem finrank_invariantAlternatingForms_leechLattice_le_one
    (htrans : ∀ x y : BinaryGolay.code.toAddSubgroup, hammingNorm (x : Fin 24 → ZMod 2) = g →
      hammingNorm (y : Fin 24 → ZMod 2) = g →
        ∃ σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup, σ • x = y) :
    Module.finrank ℚ (leechLattice.invariantAlternatingForms g) ≤ 1 := by
  -- An invariant form vanishing on the coordinate vectors of one codeword is zero.
  have hzero {s : Fin g → Fin 24} (hs : Function.Injective s)
      (hscode : (Set.range s).indicator 1 ∈ BinaryGolay.code) {ω : (Fin 24 → ℚ) [⋀^Fin g]→ₗ[ℚ] ℚ}
      (hω : ω ∈ leechLattice.invariantAlternatingForms g)
      (h0 : ω (fun k ↦ Pi.single (s k) 1) = 0) : ω = 0 := by
    refine (Pi.basisFun ℚ (Fin 24)).ext_alternating fun v hv ↦ ?_
    simp only [Pi.basisFun_apply]
    by_cases hvcode : (Set.range v).indicator 1 ∈ BinaryGolay.code
    · obtain ⟨σ, hσ⟩ := htrans ⟨_, hscode⟩ ⟨_, hvcode⟩ (hammingNorm_indicator_range hs)
        (hammingNorm_indicator_range hv)
      refine apply_single_eq_zero_of_perm hω hs σ (fun k ↦ ?_) h0
      have hk : (Set.range s).indicator 1 (s k) =
          (Set.range v).indicator (1 : Fin 24 → ZMod 2) ((σ : Equiv.Perm (Fin 24)) (s k)) := by
        simpa using congrFun (congrArg Subtype.val hσ) ((σ : Equiv.Perm (Fin 24)) (s k))
      rw [Set.indicator_of_mem (Set.mem_range_self k)] at hk
      exact Set.mem_of_indicator_ne_zero (hk.symm.trans_ne one_ne_zero)
    · exact invariantAlternatingForms_apply_single_eq_zero_of_indicator_notMem_code hω hv hvcode
  by_cases hex : ∃ s : Fin g → Fin 24,
      Function.Injective s ∧ (Set.range s).indicator 1 ∈ BinaryGolay.code
  · obtain ⟨s, hs, hscode⟩ := hex
    let φ : leechLattice.invariantAlternatingForms g →ₗ[ℚ] ℚ :=
      { toFun ω := (ω : (Fin 24 → ℚ) [⋀^Fin g]→ₗ[ℚ] ℚ) fun k ↦ Pi.single (s k) 1
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun ω h0 ↦
      Subtype.ext (hzero hs hscode ω.property h0)
    simpa using LinearMap.finrank_le_finrank_of_injective hφ
  · push Not at hex
    have hbot : leechLattice.invariantAlternatingForms g = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun ω hω ↦
        (Pi.basisFun ℚ (Fin 24)).ext_alternating fun v hv ↦ by
          simpa using invariantAlternatingForms_apply_single_eq_zero_of_indicator_notMem_code
            hω hv (hex v hv)
    rw [hbot, finrank_bot]
    exact zero_le_one

/-- The invariant alternating forms of degree `8` of the Leech lattice have dimension at most one,
since `M₂₄` is transitive on the octads. -/
theorem finrank_invariantAlternatingForms_leechLattice_eight_le_one :
    Module.finrank ℚ (leechLattice.invariantAlternatingForms 8) ≤ 1 :=
  finrank_invariantAlternatingForms_leechLattice_le_one fun _ _ ↦
    exists_permutationAut_smul_eq_of_hammingNorm_eq_eight

/-- The invariant alternating forms of degree `16` of the Leech lattice have dimension at most one,
since `M₂₄` is transitive on the complements of the octads. -/
theorem finrank_invariantAlternatingForms_leechLattice_sixteen_le_one :
    Module.finrank ℚ (leechLattice.invariantAlternatingForms 16) ≤ 1 :=
  finrank_invariantAlternatingForms_leechLattice_le_one fun _ _ ↦
    exists_permutationAut_smul_eq_of_hammingNorm_eq_sixteen

/-! ### The determinant -/

/-- **Every isometry of the Leech lattice has determinant one**, since `Co₀` is perfect. -/
@[simp]
theorem det_eq_one (e : Co0) : Isometry.det leechLattice e = 1 :=
  MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker (Isometry.det leechLattice)
    Group.IsPerfect.mem_commutator)

/-- **The invariant alternating forms of degree `24` of the Leech lattice are a line**, spanned by
the determinant. -/
theorem finrank_invariantAlternatingForms_leechLattice_twentyFour :
    Module.finrank ℚ (leechLattice.invariantAlternatingForms 24) = 1 :=
  finrank_invariantAlternatingForms_eq_one_of_forall_det_eq_one (by simp [finrank_carrier])
    det_eq_one

end TauCeti.Sporadic.Co0
