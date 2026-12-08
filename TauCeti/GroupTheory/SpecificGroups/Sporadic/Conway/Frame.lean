/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Monomial

/-!
# The coordinate frame of the Leech lattice and its stabilizer

The Leech lattice `Λ ⊆ ℚ^(Fin 24)` contains the forty-eight vectors `±4 eᵢ`, of norm `8` for the
halved dot product. They are pairwise congruent modulo `2Λ`, because `2 eᵢ - 2 eⱼ` lies in `Λ`,
so they share one class of `Λ / 2Λ`, the *frame class* `Co0.frameClass`. Conversely a vector of
norm `8` in that class is one of them: the minimum of `Λ` is `4`, so by
`TauCeti.IntegralLattice.eq_or_eq_neg_or_form_eq_zero_of_mk_eq` two congruent vectors of norm `8`
are equal, opposite or orthogonal, and a vector orthogonal to every `4 eᵢ` is zero. The
forty-eight vectors are the *coordinate frame* of `Λ`.

An isometry of `Λ` fixing the frame class permutes the coordinate frame, so it is a signed
coordinate change, and by `TauCeti.Sporadic.Co0.mem_monomialSubgroup_iff` it lies in the monomial
subgroup `2¹² : M₂₄`. Hence the monomial subgroup is the full stabilizer of the frame class in
`Co₀ = Aut(Λ)`, and its image is the stabilizer in `Co₁`. Two consequences reduce the structure of
`Co₀` to the orbit of the frame class, which consists of classes represented by vectors of norm
`8`:

* the order of `Co₀` is `1002795171840 = 2¹² · |M₂₄|` times the length of that orbit;
* a subgroup of `Co₀` that contains the monomial subgroup and moves the frame class to each class
  of that orbit is all of `Co₀`.

Neither the length of the orbit nor a generating set of `Co₀` is determined here.

## Main declarations

* `TauCeti.Sporadic.Co0.frameVector`: the vectors `4 eᵢ` of the Leech lattice.
* `TauCeti.Sporadic.Co0.frameClass`: their common class in `Λ / 2Λ`.
* `TauCeti.Sporadic.Co0.mem_vectorsOfNorm_and_mk_eq_frameClass_iff`: the vectors of norm `8` in
  the frame class are exactly the vectors `±4 eᵢ`.
* `TauCeti.Sporadic.Co0.reductionHom_apply_frameClass_eq_iff`: an isometry of the Leech lattice
  fixes the frame class exactly when it lies in the monomial subgroup.
* `TauCeti.Sporadic.Co1.stabilizer_frameClass`: the stabilizer of the frame class in `Co₁` is the
  image of the monomial subgroup.
* `TauCeti.Sporadic.Co0.index_monomialSubgroup` and
  `TauCeti.Sporadic.Co0.natCard_eq_mul_ncard_orbit_frameClass`: the index of the monomial subgroup
  and the order of `Co₀` in terms of the orbit of the frame class.
* `TauCeti.Sporadic.Co0.eq_top_of_monomialSubgroup_le`: the generation criterion.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10, §3.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice BinaryGolay

namespace Co0

/-! ### The coordinate frame -/

/-- An even integer vector whose half has even coordinate sum lies in the Leech lattice: it
reduces to the zero codeword and its coordinate sum is divisible by four. -/
private theorem two_mul_intCast_mem_leechLattice {b : Fin 24 → ℤ} (hb : Even (∑ i, b i)) :
    (fun i ↦ ((2 * b i : ℤ) : ℚ)) ∈ leechLattice.carrier := by
  refine constructionBLattice_carrier_le_leechLattice_carrier ?_
  rw [constructionBLattice_carrier, ConstructionB.intCast_mem_lattice, ← Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · convert code.zero_mem using 1
    funext i
    simp [CharTwo.two_eq_zero]
  · obtain ⟨k, hk⟩ := hb
    exact ⟨k, by rw [hk]; ring⟩

/-- The vector `4 eᵢ` lies in the Leech lattice. -/
private theorem single_four_mem_leechLattice (i : Fin 24) :
    (Pi.single i 4 : Fin 24 → ℚ) ∈ leechLattice.carrier := by
  convert two_mul_intCast_mem_leechLattice (b := Pi.single i 2) (by simp) using 1
  funext k
  by_cases hk : k = i <;> simp [hk]

/-- **The coordinate frame vectors.** The vector `4 eᵢ` of the Leech lattice, of norm `8`. -/
noncomputable def frameVector (i : Fin 24) : leechLattice :=
  ⟨Pi.single i 4, single_four_mem_leechLattice i⟩

/-- The frame vector `frameVector i` is `4 eᵢ`. -/
theorem coe_frameVector (i : Fin 24) : (frameVector i : Fin 24 → ℚ) = Pi.single i 4 := (rfl)

/-- The frame vectors have norm `8`. -/
@[simp]
theorem norm_frameVector (i : Fin 24) : leechLattice.norm (frameVector i : Fin 24 → ℚ) = 8 := by
  rw [coe_frameVector, norm_apply, leechLattice_form, ConstructionA.form_apply,
    single_dotProduct, Pi.single_eq_same]
  norm_num

/-- Pairing with the frame vector `4 eᵢ` reads off twice the coordinate `i`. -/
theorem form_frameVector_right (x : Fin 24 → ℚ) (i : Fin 24) :
    leechLattice.form x (frameVector i) = 2 * x i := by
  rw [coe_frameVector, leechLattice_form, ConstructionA.form_apply, dotProduct_single]
  ring

/-- **The frame class**: the class of the coordinate frame vectors `±4 eᵢ` in `Λ / 2Λ`. -/
noncomputable def frameClass : QuotSMulTop (2 : ℤ) leechLattice :=
  Submodule.Quotient.mk (frameVector 0)

/-- The frame class is the class of `4 e₀`. -/
theorem frameClass_def : frameClass = Submodule.Quotient.mk (frameVector 0) := (rfl)

/-- Every frame vector `4 eᵢ` represents the frame class, because `2 eᵢ - 2 e₀` lies in the Leech
lattice. -/
@[simp]
theorem mk_frameVector (i : Fin 24) :
    (Submodule.Quotient.mk (frameVector i) : QuotSMulTop (2 : ℤ) leechLattice) = frameClass := by
  rw [frameClass_def, Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨⟨_, two_mul_intCast_mem_leechLattice (b := Pi.single i 1 - Pi.single 0 1)
    (by simp [Finset.sum_sub_distrib])⟩, Submodule.mem_top, Subtype.ext (funext fun k ↦ ?_)⟩
  simp only [Submodule.coe_smul, Pi.smul_apply, Submodule.coe_sub, coe_frameVector, Pi.sub_apply,
    Pi.single_apply]
  split_ifs <;> norm_num

/-- The frame class is represented by vectors of norm `8`. -/
theorem frameClass_mem_normClassesModTwo : frameClass ∈ leechLattice.normClassesModTwo 8 :=
  leechLattice.mk_mem_normClassesModTwo (mem_vectorsOfNorm.mpr (norm_frameVector 0))

/-- **The coordinate frame.** The vectors of norm `8` of the Leech lattice that represent the
frame class are exactly the forty-eight vectors `±4 eᵢ`. -/
theorem mem_vectorsOfNorm_and_mk_eq_frameClass_iff {x : leechLattice} :
    x ∈ leechLattice.vectorsOfNorm 8 ∧
        (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) leechLattice) = frameClass ↔
      ∃ i, x = frameVector i ∨ x = -frameVector i := by
  refine ⟨fun ⟨hx, h⟩ ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    -- A vector congruent to every `4 eᵢ` and different from all `±4 eᵢ` is orthogonal to them.
    have hzero (i : Fin 24) : (x : Fin 24 → ℚ) i = 0 := by
      have hmin (z : leechLattice) (hz : z ≠ 0) :
          leechLattice.norm x + leechLattice.norm (frameVector i) ≤ 4 * leechLattice.norm z := by
        rw [mem_vectorsOfNorm.mp hx, norm_frameVector]
        linarith [four_le_norm_leechLattice z.property fun h0 ↦ hz (Subtype.ext h0)]
      rcases leechLattice.eq_or_eq_neg_or_form_eq_zero_of_mk_eq hmin
        (h.trans (mk_frameVector i).symm) with h | h | h
      · exact absurd h (hne i).1
      · exact absurd h (hne i).2
      · rw [form_frameVector_right] at h
        linarith
    have hx0 : (x : Fin 24 → ℚ) = 0 := funext hzero
    rw [mem_vectorsOfNorm, hx0, leechLattice.norm_zero] at hx
    norm_num at hx
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨mem_vectorsOfNorm.mpr (norm_frameVector i), mk_frameVector i⟩
    · exact ⟨by rw [mem_vectorsOfNorm, Submodule.coe_neg, leechLattice.norm_neg, norm_frameVector],
        by rw [Submodule.Quotient.mk_neg, QuotSMulTop.neg_eq_self, mk_frameVector]⟩

/-! ### The stabilizer of the frame class -/

/-- An isometry of the Leech lattice fixing the frame class sends each `4 eᵢ` to some `±4 eⱼ`. -/
private theorem exists_apply_single_four_eq {g : Co0}
    (hg : Isometry.reductionHom leechLattice 2 g frameClass = frameClass) (i : Fin 24) :
    ∃ (j : Fin 24) (u : ℤˣ), g (Pi.single i 4) = (u : ℚ) • (Pi.single j 4 : Fin 24 → ℚ) := by
  have hnorm : g.carrierEquiv (frameVector i) ∈ leechLattice.vectorsOfNorm 8 := by
    rw [mem_vectorsOfNorm, Isometry.coe_carrierEquiv_apply, Isometry.norm_apply, norm_frameVector]
  have hclass : (Submodule.Quotient.mk (g.carrierEquiv (frameVector i)) :
      QuotSMulTop (2 : ℤ) leechLattice) = frameClass := by
    rw [← Isometry.reductionHom_apply_mk, mk_frameVector, hg]
  obtain ⟨j, h | h⟩ := mem_vectorsOfNorm_and_mk_eq_frameClass_iff.mp ⟨hnorm, hclass⟩
  · exact ⟨j, 1, by simpa [coe_frameVector] using congrArg Subtype.val h⟩
  · exact ⟨j, -1, by simpa [coe_frameVector] using congrArg Subtype.val h⟩

/-- **The monomial subgroup is the stabilizer of the frame class.** An isometry of the Leech
lattice fixes the class of the coordinate frame in `Λ / 2Λ` exactly when it lies in the monomial
subgroup `2¹² : M₂₄`: it then permutes the vectors `±4 eᵢ`, so it is a signed coordinate change. -/
theorem reductionHom_apply_frameClass_eq_iff (g : Co0) :
    Isometry.reductionHom leechLattice 2 g frameClass = frameClass ↔ g ∈ monomialSubgroup := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · choose σ u hσ using exists_apply_single_four_eq hg
    have hu (i : Fin 24) : (u i : ℚ) * (u i : ℚ) = 1 := by
      rcases Int.units_eq_one_or (u i) with h | h <;> simp [h]
    -- The images of distinct frame vectors are orthogonal, so `σ` is injective.
    have hinj : Function.Injective σ := by
      intro i k hik
      by_contra hne
      have h := g.map_app (Pi.single i 4) (Pi.single k 4)
      rw [hσ i, hσ k, hik, leechLattice_form] at h
      simp only [ConstructionA.form_apply, smul_dotProduct, dotProduct_smul, single_dotProduct,
        Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_eq_mul] at h
      rcases Int.units_eq_one_or (u i) with hi | hi <;>
        rcases Int.units_eq_one_or (u k) with hk | hk <;> norm_num [hi, hk] at h
    let τ : Equiv.Perm (Fin 24) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
    refine (mem_monomialSubgroup_iff g).mpr ⟨u, τ, fun x ↦ funext fun j ↦ ?_⟩
    -- The coordinate `j` of `g x` is read off by pairing with `4 eⱼ = ± g (4 eᵢ)`.
    obtain ⟨i, rfl⟩ : ∃ i, σ i = j := ⟨τ.symm j, Equiv.ofBijective_apply_symm_apply σ _ j⟩
    have hi : τ.symm (σ i) = i := Equiv.ofBijective_symm_apply_apply σ _ i
    have hframe : (Pi.single (σ i) 4 : Fin 24 → ℚ) = (u i : ℚ) • g (Pi.single i 4) := by
      rw [hσ i, smul_smul, hu, one_smul]
    have h := form_frameVector_right (g x) (σ i)
    rw [coe_frameVector, hframe, map_smul, g.map_app, ← coe_frameVector i,
      form_frameVector_right, smul_eq_mul] at h
    rw [signedEquiv_apply, hi]
    linarith
  · obtain ⟨u, σ, hσ⟩ := (mem_monomialSubgroup_iff g).mp hg
    -- A signed coordinate change sends `4 e₀` to `±4 e_(σ 0)`.
    have h0 : g.carrierEquiv (frameVector 0) = frameVector (σ 0) ∨
        g.carrierEquiv (frameVector 0) = -frameVector (σ 0) := by
      refine (Int.units_eq_one_or (u 0)).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
        refine Subtype.ext (funext fun j ↦ ?_) <;>
        by_cases hj : j = σ 0 <;>
        simp [coe_frameVector, hσ, h, hj, Equiv.symm_apply_eq]
    rw [frameClass_def, Isometry.reductionHom_apply_mk, ← frameClass_def]
    exact (mem_vectorsOfNorm_and_mk_eq_frameClass_iff.mpr ⟨σ 0, h0⟩).2

/-- **The generation criterion for `Co₀`.** A subgroup of the isometry group of the Leech lattice
that contains the monomial subgroup and moves the frame class to every class of its orbit is the
whole group. -/
theorem eq_top_of_monomialSubgroup_le {H : Subgroup Co0} (hH : monomialSubgroup ≤ H)
    (h : ∀ g : Co0, ∃ k ∈ H, Isometry.reductionHom leechLattice 2 k frameClass =
      Isometry.reductionHom leechLattice 2 g frameClass) : H = ⊤ := by
  refine (Subgroup.eq_top_iff' H).mpr fun g ↦ ?_
  obtain ⟨k, hk, hkg⟩ := h g
  have hfix : Isometry.reductionHom leechLattice 2 (k⁻¹ * g) frameClass = frameClass := by
    rw [map_mul, mul_apply_eq_comp, ← hkg, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
      map_one, one_apply_eq_self]
  simpa using H.mul_mem hk (hH ((reductionHom_apply_frameClass_eq_iff _).mp hfix))

end Co0

namespace Co1

/-- **The stabilizer of the frame class in `Co₁`** is the image of the monomial subgroup
`2¹² : M₂₄` of `Co₀`. -/
theorem stabilizer_frameClass :
    MulAction.stabilizer Co1 Co0.frameClass =
      Co0.monomialSubgroup.map (QuotientGroup.mk' _) := by
  ext g
  induction g using QuotientGroup.induction_on with
  | H e =>
    rw [MulAction.mem_stabilizer_iff, mk_smul_modTwo, Co0.reductionHom_apply_frameClass_eq_iff]
    refine ⟨fun he ↦ Subgroup.mem_map_of_mem _ he, ?_⟩
    rintro ⟨k, hk, hke⟩
    -- Two representatives of one element of `Co₁` differ by `±1`, which is monomial.
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Subgroup.zpowers (Isometry.neg leechLattice), e = k * z :=
      ⟨k⁻¹ * e, QuotientGroup.eq.mp hke, by group⟩
    exact mul_mem hk (Subgroup.zpowers_le.mpr Co0.neg_mem_monomialSubgroup hz)

/-- The orbit of the frame class under `Co₁` consists of classes represented by vectors of norm
`8`. -/
theorem orbit_frameClass_subset_normClassesModTwo :
    MulAction.orbit Co1 Co0.frameClass ⊆ leechLattice.normClassesModTwo 8 := by
  intro c hc
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hc
  induction g using QuotientGroup.induction_on with
  | H e =>
    rw [mk_smul_modTwo, Isometry.reductionHom_mem_normClassesModTwo_iff]
    exact Co0.frameClass_mem_normClassesModTwo

end Co1

namespace Co0

/-- The index of the monomial subgroup `2¹² : M₂₄` in `Co₀` is the length of the orbit of the
frame class. -/
theorem index_monomialSubgroup :
    monomialSubgroup.index = (MulAction.orbit Co1 frameClass).ncard := by
  rw [← MulAction.index_stabilizer, Co1.stabilizer_frameClass,
    Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _)
      ((QuotientGroup.ker_mk' _).trans_le (Subgroup.zpowers_le.mpr neg_mem_monomialSubgroup))]

/-- **The order of `Co₀` through the frame class.** The isometry group of the Leech lattice has
order `1002795171840 = 2¹² · |M₂₄|` times the length of the orbit of the frame class. -/
theorem natCard_eq_mul_ncard_orbit_frameClass :
    Nat.card Co0 = 1002795171840 * (MulAction.orbit Co1 frameClass).ncard := by
  rw [← index_monomialSubgroup, ← natCard_monomialSubgroup, Subgroup.card_mul_index]

end Co0

end TauCeti.Sporadic
