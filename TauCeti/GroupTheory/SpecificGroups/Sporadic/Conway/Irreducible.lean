/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Frame
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Sextet
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.Algebra.Module.ZMod.Exponent
import TauCeti.Data.ZMod.Two
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The Leech lattice modulo two is an irreducible module for the first Conway group

The first Conway group `Co₁ = Aut(Λ) / {±1}` acts faithfully on `Λ / 2Λ`, a space of dimension
`24` over `ZMod 2`, by isometries of the nonsingular quadratic form `B(x, x) / 2 mod 2`. This
file proves that the action is irreducible: the only `Co₁`-invariant subspaces of `Λ / 2Λ` are
`0` and `Λ / 2Λ`.

The proof needs neither the order of `Co₁` nor its orbits on `Λ / 2Λ`.

* The sign changes `ε_d` at the Golay codewords `d` form an elementary abelian `2`-group, so they
  fix a nonzero vector of every nonzero subspace that they preserve.
* A class fixed by all sign changes is `0` or the frame class `λ₀`, the class of the vectors
  `±4 eᵢ`. Indeed, if `x` represents such a class then `ε_d x - x` lies in `2Λ`, so the vector
  `x_d` that agrees with `x` on the support of `d` and vanishes elsewhere lies in `Λ`. Taking `d`
  an octad shows that `x` is an integer vector; the reductions of the `x_d` modulo two are then
  the products of the reduction of `x` with the codewords, so the coordinates of `x` have
  constant parity (`TauCeti.BinaryGolay.apply_eq_of_forall_mul_mem_code`), and the coordinate
  sums of the `x_d` are divisible by four. Together these make every pairing of `x` with an
  integer vector of `Λ` even, and such a class is `0` or `λ₀`
  (`TauCeti.mk_eq_zero_or_eq_leechFrameClass_iff`).
* Hence a nonzero invariant subspace `W` contains `λ₀`. If `W` is proper, its orthogonal
  complement is a nonzero invariant subspace as well, so it also contains `λ₀`, and then all
  `Co₁`-translates of `λ₀` are pairwise orthogonal. But three of Conway's sextet isometries
  produce two translates of `4 e₀` with pairing `3`.

## Main declarations

* `TauCeti.Sporadic.Co0.forall_reductionHom_signChangeHom_apply_eq_iff`: the classes of `Λ / 2Λ`
  fixed by every sign change at a Golay codeword are `0` and the frame class.
* `TauCeti.Sporadic.Co0.leechFrameClass_mem_of_forall_signChangeHom_mem`: the frame class lies in
  every nonzero subspace of `Λ / 2Λ` preserved by the sign changes.
* `TauCeti.Sporadic.Co1.eq_bot_or_eq_top_of_forall_smul_mem`: a `Co₁`-invariant subspace of
  `Λ / 2Λ` is `0` or everything.
* `TauCeti.Sporadic.Co1.instIsIrreducibleModTwo`: the representation of `Co₁` on `Λ / 2Λ` over
  `ZMod 2` is irreducible.
* `TauCeti.span_normClassesModTwo_four_leechLattice`: the classes of the minimal vectors span
  `Λ / 2Λ`.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice BinaryGolay Finset

namespace Co0

/-! ### Classes fixed by the sign changes -/

/-- If the sign change at a Golay codeword `d` fixes the class of `x` in `Λ / 2Λ`, then the vector
that agrees with `x` on the support of `d` and vanishes elsewhere lies in the Leech lattice: it
is half of `x - ε_d x`. -/
private theorem ite_mem_leechLattice_carrier {x : leechLattice}
    {d : Multiplicative BinaryGolay.code.toAddSubgroup}
    (h : Isometry.reductionHom leechLattice 2 (signChangeHom d) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x) :
    (fun i ↦ if (d.toAdd : Fin 24 → ZMod 2) i = 0 then 0 else (x : Fin 24 → ℚ) i) ∈
      leechLattice.carrier := by
  rw [Isometry.reductionHom_apply_mk, Submodule.Quotient.eq,
    Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨y, -, hy⟩ := h
  convert (-y).property using 1
  funext i
  have hi := congrArg (fun v : leechLattice ↦ (v : Fin 24 → ℚ) i) hy
  simp only [Submodule.coe_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_ofNat, Submodule.coe_sub,
    Pi.sub_apply, Isometry.coe_carrierEquiv_apply, signChangeHom_apply] at hi
  rw [Submodule.coe_neg, Pi.neg_apply]
  split_ifs at hi ⊢ <;> linarith

/-- Integer vectors `z` with coordinates of constant parity and `y` reducing to a Golay codeword
have dot product divisible by four, as soon as the coordinate sum of `y` and the sum of the
coordinates of `z` over the support of `y` modulo two are divisible by four. -/
private theorem four_dvd_sum_mul {z y : Fin 24 → ℤ}
    (hz : ∀ i, (z i : ZMod 2) = (z 0 : ZMod 2))
    (hy : (fun i ↦ (y i : ZMod 2)) ∈ BinaryGolay.code) (hsum : 4 ∣ ∑ i, y i)
    (h : 4 ∣ ∑ i, if (y i : ZMod 2) = 0 then 0 else z i) :
    4 ∣ ∑ i, z i * y i := by
  have hnorm : (4 : ℤ) ∣ ∑ i, if (y i : ZMod 2) = 0 then 0 else 1 := by
    have h4 := Int.natCast_dvd_natCast.mpr (BinaryCode.isDoublyEven_iff.mp isDoublyEven_code _ hy)
    rw [hammingNorm, natCast_card_filter] at h4
    simpa only [ne_eq, ite_not, Nat.cast_ofNat] using h4
  have hterm (i : Fin 24) : z i * y i =
      (z i - z 0) * (y i - if (y i : ZMod 2) = 0 then 0 else 1) +
        (if (y i : ZMod 2) = 0 then 0 else z i) + z 0 * y i -
        z 0 * if (y i : ZMod 2) = 0 then 0 else 1 := by
    split_ifs <;> ring
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  refine dvd_sub (dvd_add (dvd_add (dvd_sum fun i _ ↦ ?_) h) (hsum.mul_left _))
    (hnorm.mul_left _)
  -- Both factors are even.
  have h1 : ((2 : ℕ) : ℤ) ∣ z i - z 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hz i, sub_self]
  have h2 : ((2 : ℕ) : ℤ) ∣ y i - if (y i : ZMod 2) = 0 then 0 else 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    split_ifs with h0
    · rw [sub_zero, h0]
    · rw [Int.cast_sub, ZMod.ne_zero_iff_eq_one.mp h0, Int.cast_one, sub_self]
  exact mul_dvd_mul h1 h2

/-- A vector of the Leech lattice all of whose restrictions to the supports of Golay codewords
lie in the Leech lattice is an integer vector with coordinates of constant parity, whose
coordinate sums over the supports of the codewords are divisible by four. -/
private theorem exists_intCast_eq_of_forall_ite_mem {x : Fin 24 → ℚ}
    (hx : x ∈ leechLattice.carrier)
    (h : ∀ d ∈ BinaryGolay.code, (fun i ↦ if d i = 0 then 0 else x i) ∈ leechLattice.carrier) :
    ∃ z : Fin 24 → ℤ, (x = fun i ↦ (z i : ℚ)) ∧ (∀ i, (z i : ZMod 2) = (z 0 : ZMod 2)) ∧
      ∀ d ∈ BinaryGolay.code, 4 ∣ ∑ i, if d i = 0 then 0 else z i := by
  -- The restriction of `x` to an octad through `0` has a zero coordinate, so it is integral.
  obtain ⟨o, ho, ho8, ho0⟩ := exists_mem_code_hammingNorm_eq_eight_and_apply_ne_zero 0
  obtain ⟨j, hj⟩ : ∃ j, o j = 0 := by
    by_contra hne
    push Not at hne
    rw [hammingNorm, filter_true_of_mem fun i _ ↦ hne i, card_univ, Fintype.card_fin] at ho8
    omega
  obtain ⟨z₀, hz₀⟩ := ConstructionB.exists_intCast_eq_of_mem (constructionBLattice_carrier ▸
    mem_constructionBLattice_carrier_of_apply_eq_intCast (h o ho) (i := j) (n := 0)
      (by simp only [hj, ↓reduceIte, Int.cast_zero]))
  have hx0 : x 0 = z₀ 0 := by simpa only [ho0, ↓reduceIte] using congrFun hz₀ 0
  obtain ⟨z, rfl⟩ := ConstructionB.exists_intCast_eq_of_mem (constructionBLattice_carrier ▸
    mem_constructionBLattice_carrier_of_apply_eq_intCast hx hx0)
  -- Each restriction is an integer vector of the Leech lattice.
  have hres (d : Fin 24 → ZMod 2) (hd : d ∈ BinaryGolay.code) :
      (fun i ↦ ((if d i = 0 then 0 else z i : ℤ) : ZMod 2)) ∈ BinaryGolay.code ∧
        4 ∣ ∑ i, if d i = 0 then 0 else z i := by
    rw [← ConstructionB.intCast_mem_lattice, ← constructionBLattice_carrier]
    refine mem_constructionBLattice_carrier_of_apply_eq_intCast (i := 0)
      (n := if d 0 = 0 then 0 else z 0) ?_ rfl
    convert h d hd using 2 with i
    split_ifs <;> simp
  refine ⟨z, rfl, fun i ↦ apply_eq_of_forall_mul_mem_code (w := fun i ↦ (z i : ZMod 2))
    (fun d hd ↦ ?_) i 0, fun d hd ↦ (hres d hd).2⟩
  convert (hres d hd).1 using 1
  funext i
  by_cases hi : d i = 0
  · simp [hi]
  · simp [ZMod.ne_zero_iff_eq_one.mp hi]

/-- **The classes of `Λ / 2Λ` fixed by the sign changes.** A class of the Leech lattice modulo
two is fixed by the sign change at every Golay codeword exactly when it is `0` or the frame class,
the class of the vectors `±4 eᵢ`. -/
theorem forall_reductionHom_signChangeHom_apply_eq_iff {c : QuotSMulTop (2 : ℤ) leechLattice} :
    (∀ d, Isometry.reductionHom leechLattice 2 (signChangeHom d) c = c) ↔
      c = 0 ∨ c = leechFrameClass := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · induction c using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨z, hxz, hz, hsum⟩ := exists_intCast_eq_of_forall_ite_mem x.property fun d hd ↦
        ite_mem_leechLattice_carrier (hc (Multiplicative.ofAdd ⟨d, hd⟩))
      -- Every pairing of `x` with an integer vector `y` of the Leech lattice is even.
      refine mk_eq_zero_or_eq_leechFrameClass_iff.mpr fun y hy ↦ ?_
      obtain ⟨w, hyw⟩ := ConstructionB.exists_intCast_eq_of_mem (constructionBLattice_carrier ▸ hy)
      have hw : (fun i ↦ (w i : ZMod 2)) ∈ BinaryGolay.code ∧ 4 ∣ ∑ i, w i := by
        rw [← ConstructionB.intCast_mem_lattice, ← constructionBLattice_carrier, ← hyw]
        exact hy
      obtain ⟨k, hk⟩ := four_dvd_sum_mul hz hw.1 hw.2 (hsum _ hw.1)
      refine even_iff_two_dvd.mpr ⟨k, Int.cast_injective (α := ℚ) ?_⟩
      rw [integralForm_cast, leechLattice_form, ConstructionA.form_apply, hxz, hyw, dotProduct]
      have hcast : ∑ i, (z i : ℚ) * (w i : ℚ) = ((∑ i, z i * w i : ℤ) : ℚ) := by push_cast; rfl
      rw [hcast, hk]
      push_cast
      ring
  · rintro (rfl | rfl) d
    · exact map_zero _
    · -- The sign changes are monomial, and the monomial subgroup fixes the frame class.
      refine (reductionHom_apply_leechFrameClass_eq_iff _).mpr ?_
      rw [monomialSubgroup_def]
      exact ⟨SemidirectProduct.inl d, by
        rw [monomialHom_apply, SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one,
          mul_one]⟩

/-! ### The frame class lies in every invariant subspace -/

/-- **The frame class lies in every nonzero subspace of `Λ / 2Λ` preserved by the sign changes.**
The sign changes at the Golay codewords form an elementary abelian `2`-group, so they fix a
nonzero vector of such a subspace, and the frame class is the only nonzero class that they
fix. -/
theorem leechFrameClass_mem_of_forall_signChangeHom_mem
    {W : Submodule (ZMod 2) (QuotSMulTop (2 : ℤ) leechLattice)}
    (hW : ∀ d, ∀ c ∈ W, Isometry.reductionHom leechLattice 2 (signChangeHom d) c ∈ W)
    (hbot : W ≠ ⊥) : leechFrameClass ∈ W := by
  -- The sign changes act on `Λ / 2Λ` through the linear action of `Co₁`.
  let ρ : Representation (ZMod 2) (Multiplicative BinaryGolay.code.toAddSubgroup)
      (QuotSMulTop (2 : ℤ) leechLattice) :=
    (Representation.ofDistribMulAction (ZMod 2) Co1 _).comp
      ((QuotientGroup.mk' _).comp signChangeHom)
  have hρ (d : Multiplicative BinaryGolay.code.toAddSubgroup)
      (c : QuotSMulTop (2 : ℤ) leechLattice) :
      ρ d c = Isometry.reductionHom leechLattice 2 (signChangeHom d) c :=
    Co1.mk_smul_modTwo _ c
  let σ : Subrepresentation ρ := ⟨W, fun d c hc ↦ by rw [hρ]; exact hW d c hc⟩
  have : Nontrivial σ.toSubmodule := (Submodule.nontrivial_iff_ne_bot).mpr hbot
  obtain ⟨v, hv0, hv⟩ := σ.toRepresentation.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one 2
    fun d ↦ ⟨1, by rw [pow_one, ← map_pow, d.pow_eq_one_of_module_zmod, map_one]⟩
  have hfix (d : Multiplicative BinaryGolay.code.toAddSubgroup) :
      Isometry.reductionHom leechLattice 2 (signChangeHom d) v = v := by
    rw [← hρ, ← Subrepresentation.toRepresentation_apply_coe, hv d]
  rcases forall_reductionHom_signChangeHom_apply_eq_iff.mp hfix with h0 | h1
  · exact absurd (Subtype.ext h0) hv0
  · exact h1 ▸ v.property

/-! ### Two translates of the frame class that are not orthogonal -/

/-- The labelling of the coordinates by the six tetrads

```text
{0, 1, 2, 4}, {3, 17, 21, 23}, {8, 14, 16, 18}, {9, 15, 19, 22}, {5, 6, 10, 13}, {7, 11, 12, 20}
```

of the sextet of the extended binary Golay code containing the tetrad `{0, 1, 2, 4}`. -/
private def sextet0124 : Fin 24 → Fin 6 :=
  ![0, 0, 0, 1, 0, 4, 4, 5, 2, 3, 4, 5, 5, 4, 2, 3, 2, 1, 2, 3, 5, 1, 3, 1]

/-- The labelling of the coordinates by the six tetrads

```text
{0, 5, 6, 7}, {4, 14, 18, 20}, {8, 13, 17, 19}, {10, 16, 21, 22}, {2, 3, 11, 23}, {1, 9, 12, 15}
```

of the sextet of the extended binary Golay code containing the tetrad `{0, 5, 6, 7}`. -/
private def sextet0567 : Fin 24 → Fin 6 :=
  ![0, 5, 4, 4, 1, 0, 0, 0, 2, 5, 3, 4, 5, 2, 1, 5, 3, 2, 1, 2, 1, 3, 3, 4]

/-- The six tetrads of `sextet0124` form a sextet of the extended binary Golay code. -/
private theorem isSextet_sextet0124 : IsSextet sextet0124 := by
  decide +kernel

/-- The six tetrads of `sextet0567` form a sextet of the extended binary Golay code. -/
private theorem isSextet_sextet0567 : IsSextet sextet0567 := by
  decide +kernel

/-- Conway's isometries of the three sextets containing the tetrads `{0, 1, 2, 3}`,
`{0, 1, 2, 4}` and `{0, 5, 6, 7}` carry the frame vector `4 e₀` to the vectors
`(3, -1, -1, -1, 1, 0, …)`, with three further coordinates `1`, and `(2, 0, 0, 0, 0, -2, -2, -2,
0, …)`, whose pairing is `3`. -/
private theorem form_sextetIsometry_single_four :
    leechLattice.form (sextetIsometry isSextet_sextet0567 1 (Pi.single 0 4))
      (sextetIsometry isSextet_sextet0124 2
        (sextetIsometry isSextet_standardSextet 1 (Pi.single 0 4))) = 3 := by
  rw [leechLattice_form, ConstructionA.form_apply, dotProduct]
  norm_num [sextetIsometry_apply, Fin.sum_univ_succ, sum_filter, sextet0124, sextet0567,
    standardSextet_def]

end Co0

namespace Co1

/-- Two translates of the frame class under the first Conway group are not orthogonal for the
polar form of `Λ / 2Λ`. -/
private theorem exists_polar_smul_leechFrameClass_ne_zero :
    ∃ g h : Co1, QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
      (g • leechFrameClass) (h • leechFrameClass) ≠ 0 := by
  refine ⟨(Co0.sextetIsometry Co0.isSextet_sextet0567 1 : Co0),
    (Co0.sextetIsometry Co0.isSextet_sextet0124 2 *
      Co0.sextetIsometry isSextet_standardSextet 1 : Co0), ?_⟩
  have h3 : leechLattice.integralForm
      ((Co0.sextetIsometry Co0.isSextet_sextet0567 1).carrierEquiv (leechFrameVector 0))
      ((Co0.sextetIsometry Co0.isSextet_sextet0124 2 *
        Co0.sextetIsometry isSextet_standardSextet 1).carrierEquiv (leechFrameVector 0)) = 3 :=
    Int.cast_injective (α := ℚ) <| by
      rw [integralForm_cast, Isometry.coe_carrierEquiv_apply, Isometry.coe_carrierEquiv_apply,
        coe_leechFrameVector, Isometry.mul_apply, Co0.form_sextetIsometry_single_four,
        Int.cast_ofNat]
  rw [mk_smul_modTwo, mk_smul_modTwo, leechFrameClass_def, Isometry.reductionHom_apply_mk,
    Isometry.reductionHom_apply_mk, QuadraticForm.polar_reduceModTwo_mk, polar_quadraticForm, h3]
  decide

/-! ### Irreducibility -/

/-- **The Leech lattice modulo two is irreducible under the first Conway group.** A subspace of
`Λ / 2Λ` over `ZMod 2` that is invariant under `Co₁` is `0` or all of `Λ / 2Λ`. -/
theorem eq_bot_or_eq_top_of_forall_smul_mem
    {W : Submodule (ZMod 2) (QuotSMulTop (2 : ℤ) leechLattice)}
    (hW : ∀ g : Co1, ∀ c ∈ W, g • c ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_contra hne
  push Not at hne
  have hnd := nondegenerate_polarBilin_reduceModTwo_quadraticForm isEven_leechLattice
    isUnimodular_leechLattice
  have hrefl := (QuadraticMap.isSymm_polarBilin
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo).isRefl
  -- The orthogonal complement of `W` is invariant, because `Co₁` preserves the polar form.
  have horth (g : Co1) (c : QuotSMulTop (2 : ℤ) leechLattice)
      (hc : c ∈ LinearMap.BilinForm.orthogonal
        (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo.polarBilin W) :
      g • c ∈ LinearMap.BilinForm.orthogonal
        (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo.polarBilin W := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hc ⊢
    intro w hw
    have h := hc (g⁻¹ • w) (hW _ _ hw)
    rw [QuadraticMap.polarBilin_apply_apply] at h ⊢
    rwa [← polar_reduceModTwo_quadraticForm_smul_smul g, smul_inv_smul] at h
  -- It is nonzero, because the polar form is nondegenerate and `W` is proper.
  have hne' : LinearMap.BilinForm.orthogonal
      (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo.polarBilin W ≠ ⊥ :=
    fun h0 ↦ hne.2 <| by
      rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl W, h0,
        LinearMap.BilinForm.orthogonal_bot]
  -- Both subspaces contain the frame class, and hence all its translates.
  have hmem (U : Submodule (ZMod 2) (QuotSMulTop (2 : ℤ) leechLattice))
      (hU : ∀ g : Co1, ∀ c ∈ U, g • c ∈ U) (hU0 : U ≠ ⊥) : leechFrameClass ∈ U :=
    Co0.leechFrameClass_mem_of_forall_signChangeHom_mem
      (fun d c hc ↦ by rw [← mk_smul_modTwo]; exact hU _ c hc) hU0
  obtain ⟨g, h, hgh⟩ := exists_polar_smul_leechFrameClass_ne_zero
  exact hgh (LinearMap.BilinForm.mem_orthogonal_iff.mp (horth h _ (hmem _ horth hne')) _
    (hW g _ (hmem W hW hne.1)))

/-- **The representation of the first Conway group on the Leech lattice modulo two is
irreducible** over `ZMod 2`. -/
instance instIsIrreducibleModTwo :
    (Representation.ofDistribMulAction (ZMod 2) Co1
      (QuotSMulTop (2 : ℤ) leechLattice)).IsIrreducible := by
  -- The space `Λ / 2Λ` is nonzero, because its polar form is.
  have : Nontrivial (QuotSMulTop (2 : ℤ) leechLattice) := by
    obtain ⟨g, h, hgh⟩ := exists_polar_smul_leechFrameClass_ne_zero
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    exact hgh (by rw [Subsingleton.elim (g • leechFrameClass) 0, QuadraticMap.polar_zero_left])
  refine ⟨fun σ ↦ (eq_bot_or_eq_top_of_forall_smul_mem (W := σ.toSubmodule)
    fun g c hc ↦ σ.apply_mem_toSubmodule g hc).imp (fun hσ ↦ ?_) fun hσ ↦ ?_⟩
  · exact Subrepresentation.toSubmodule_injective (hσ.trans Subrepresentation.toSubmodule_bot.symm)
  · exact Subrepresentation.toSubmodule_injective (hσ.trans Subrepresentation.toSubmodule_top.symm)

end Co1

/-- **The classes of the minimal vectors span the Leech lattice modulo two** over `ZMod 2`. -/
theorem _root_.TauCeti.span_normClassesModTwo_four_leechLattice :
    Submodule.span (ZMod 2) (leechLattice.normClassesModTwo 4) = ⊤ := by
  -- The span is invariant under the first Conway group, which preserves these classes.
  refine (Co1.eq_bot_or_eq_top_of_forall_smul_mem fun g c hc ↦ ?_).resolve_left fun h ↦ ?_
  · induction hc using Submodule.span_induction with
    | mem x hx =>
      exact Submodule.subset_span ((Co1.smul_mem_normClassesModTwo_four_iff g x).mpr hx)
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx
  · -- The span is not zero, because there is more than one class of minimal vectors.
    have hle := Set.ncard_le_ncard (fun c hc ↦ Set.mem_singleton_iff.mpr
      (Submodule.span_eq_bot.mp h c hc)) (Set.finite_singleton 0)
    rw [ncard_normClassesModTwo_four_leechLattice, Set.ncard_singleton] at hle
    omega

end TauCeti.Sporadic
