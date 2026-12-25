/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.LinearAlgebra.IntegralLattice.AntipodalPairs.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.AntipodalPairs
public import TauCeti.RingTheory.QuotSMulTop
import TauCeti.Data.Set.Card
import TauCeti.LinearAlgebra.BilinearForm.PairwiseOrthogonal

/-!
# Minimal-vector pairs modulo twice a lattice

Two vectors of minimum positive norm in a positive definite integral lattice have the same
residue modulo `2L` exactly when they differ by sign. Indeed, if `x - y = 2z`, then `z` and `y + z`
belong to the lattice and their norms sum to the minimum. They cannot both be nonzero.
Thus antipodal pairs of minimal vectors identify with the residue classes represented by
minimal vectors. This identification intertwines lattice isometries and reduction modulo two.
In particular an isometry acting trivially on `L / 2L` fixes every such pair, so the congruence
subgroup of level two lies in the kernel of the pair action.

The sign-independent map exists on every norm shell; it is injective whenever the shell
norm is less than twice every nonzero lattice norm. No unimodularity or enumeration of
the lattice is needed.

Under the same bound a class represented on a shell of nonzero norm is represented there by
exactly two vectors, so the vectors of the shell whose class lies in a given set number twice
the classes of that set represented on the shell
(`TauCeti.IntegralLattice.ncard_setOf_mem_vectorsOfNorm_and_mk_mem`).

The same computation separates shells: two shells whose norms are distinct and sum to less than
four times every nonzero lattice norm are represented by disjoint sets of residue classes
(`TauCeti.IntegralLattice.disjoint_normClassesModTwo`).

At the boundary the same computation leaves one more case: congruent vectors whose combined norm
is at most four times every nonzero lattice norm are equal, opposite or orthogonal
(`TauCeti.IntegralLattice.eq_or_eq_neg_or_form_eq_zero_of_mk_eq`), since then the half-difference
and the half-sum both have the least norm. So the vectors of twice the minimum norm in one residue
class are pairwise orthogonal up to sign, and there are at most twice the rank of the lattice of
them (`TauCeti.IntegralLattice.encard_setOf_mem_vectorsOfNorm_and_mk_eq_le`). Summing over the
classes bounds the number of vectors of that norm by twice the rank times the number of classes
they represent (`TauCeti.IntegralLattice.ncard_vectorsOfNorm_le_mul_ncard_normClassesModTwo`).

Translating a vector by `2z` changes its norm by `4 (x · z + z · z)`, so the norm modulo four is
constant on each residue class (`TauCeti.IntegralLattice.integralNorm_modEq_of_mk_eq`). A class
therefore meets only norm shells of a single residue modulo four.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)

/-- The residue classes modulo `2L` represented by vectors of norm `n`. -/
def normClassesModTwo (n : ℚ) : Set (QuotSMulTop (2 : ℤ) L) :=
  Submodule.Quotient.mk '' L.vectorsOfNorm n

/-- The norm-class set is the image of the norm shell under reduction modulo two. -/
theorem normClassesModTwo_def (n : ℚ) :
    L.normClassesModTwo n = Submodule.Quotient.mk '' L.vectorsOfNorm n := (rfl)

/-- A residue class lies in the norm shell image exactly when it has a representative there. -/
theorem mem_normClassesModTwo {n : ℚ} {c : QuotSMulTop (2 : ℤ) L} :
    c ∈ L.normClassesModTwo n ↔
      ∃ x ∈ L.vectorsOfNorm n, Submodule.Quotient.mk x = c := Iff.rfl

/-- A vector on the norm shell represents a class in its mod-two image. -/
theorem mk_mem_normClassesModTwo {n : ℚ} {x : L} (hx : x ∈ L.vectorsOfNorm n) :
    (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) ∈ L.normClassesModTwo n :=
  L.mem_normClassesModTwo.mpr ⟨x, hx, rfl⟩

/-- The classes represented on any norm shell form a finite type. -/
instance instFiniteNormClassesModTwo (n : ℚ) : Finite (L.normClassesModTwo n) := by
  have : Finite (QuotSMulTop (2 : ℤ) L) := finite_quotSMulTop_int 2 L
  infer_instance

/-- Every norm shell has finitely many represented mod-two classes. -/
theorem finite_normClassesModTwo (n : ℚ) : (L.normClassesModTwo n).Finite :=
  Set.toFinite _

/-- Vectors with the same residue modulo `2L` have norms congruent modulo four. -/
theorem integralNorm_modEq_of_mk_eq {x y : L}
    (h : (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = Submodule.Quotient.mk y) :
    L.integralNorm x ≡ L.integralNorm y [ZMOD 4] := by
  obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists
    (x - y) (2 : ℤ) (⊤ : Submodule ℤ L)).mp ((Submodule.Quotient.eq _).mp h)
  rw [show x = y + (2 : ℤ) • z by rw [hz]; abel, integralNorm_add_two_smul]
  exact Int.modEq_iff_dvd.mpr ⟨-(L.integralForm y z + L.integralNorm z), by ring⟩

/-- A class represented on the shell of integer norm `t` consists of vectors whose norms are
congruent to `t` modulo four. -/
theorem modEq_integralNorm_of_mk_mem_normClassesModTwo {x : L} {t : ℤ}
    (h : (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) ∈ L.normClassesModTwo t) :
    t ≡ L.integralNorm x [ZMOD 4] := by
  obtain ⟨y, hy, hyx⟩ := L.mem_normClassesModTwo.mp h
  rw [← (L.mem_vectorsOfNorm_intCast).mp hy]
  exact L.integralNorm_modEq_of_mk_eq hyx

/-- Reduction of an isometry preserves membership in every represented norm shell. -/
@[simp]
theorem Isometry.reductionHom_mem_normClassesModTwo_iff (g : Isometry L L) (n : ℚ)
    (c : QuotSMulTop (2 : ℤ) L) :
    Isometry.reductionHom L 2 g c ∈ L.normClassesModTwo n ↔ c ∈ L.normClassesModTwo n := by
  induction c using Submodule.Quotient.induction_on with
  | _ x =>
    rw [Isometry.reductionHom_apply_mk]
    constructor
    · intro hc
      obtain ⟨y, hy, h⟩ := L.mem_normClassesModTwo.mp hc
      refine L.mem_normClassesModTwo.mpr ⟨g.carrierEquiv.symm y, ?_, ?_⟩
      · exact (g.carrierEquiv_mem_vectorsOfNorm_iff _ n).mp (by simpa using hy)
      · have h' := congrArg (Isometry.reductionHom L 2 g.symm) h
        simpa only [Isometry.reductionHom_apply_mk, Isometry.carrierEquiv_symm,
          LinearEquiv.symm_apply_apply] using h'
    · intro hc
      obtain ⟨y, hy, h⟩ := L.mem_normClassesModTwo.mp hc
      refine L.mem_normClassesModTwo.mpr ⟨g.carrierEquiv y,
        (g.carrierEquiv_mem_vectorsOfNorm_iff y n).mpr hy, ?_⟩
      simpa only [Isometry.reductionHom_apply_mk] using
        congrArg (Isometry.reductionHom L 2 g) h

/-- Vectors congruent modulo `2L` that are neither equal nor opposite have a nonzero
half-difference `z` and a nonzero half-sum `w` in the lattice, whose norms satisfy
`4 ‖z‖ = ‖x‖ + ‖y‖ - 2 (x · y)` and `4 ‖w‖ = ‖x‖ + ‖y‖ + 2 (x · y)`. -/
private theorem exists_ne_zero_four_mul_norm_eq_of_mk_eq {x y : L}
    (h : (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = Submodule.Quotient.mk y)
    (hxy : x ≠ y) (hxy' : x ≠ -y) :
    ∃ z w : L, z ≠ 0 ∧ w ≠ 0 ∧ 4 * L.norm z = L.norm x + L.norm y - 2 * L.form x y ∧
      4 * L.norm w = L.norm x + L.norm y + 2 * L.form x y := by
  obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists
    (x - y) (2 : ℤ) (⊤ : Submodule ℤ L)).mp ((Submodule.Quotient.eq _).mp h)
  have hw : (2 : ℤ) • (y + z) = x + y := by
    rw [smul_add, hz, two_zsmul]
    abel
  refine ⟨z, y + z, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact hxy (sub_eq_zero.mp (by simpa using hz.symm))
  · intro h0
    exact hxy' (eq_neg_of_add_eq_zero_left (by simpa [h0] using hw.symm))
  -- Work on ambient vectors only to use the rational norm's polarization identities.
  · have hz' : (z : V) + z = x - y := by
      simpa only [two_zsmul, Submodule.coe_add, Submodule.coe_sub] using congrArg Subtype.val hz
    rw [← L.norm_sub, ← hz', ← two_smul ℚ (z : V), L.norm_smul]
    norm_num
  · have hw' : ((y + z : L) : V) + (y + z : L) = x + y := by
      simpa only [two_zsmul, Submodule.coe_add] using congrArg Subtype.val hw
    rw [← L.norm_add, ← hw', ← two_smul ℚ ((y + z : L) : V), L.norm_smul]
    norm_num

/-- Vectors whose combined norm is below four times every nonzero lattice norm are
congruent modulo `2L` exactly when they differ by sign. -/
theorem quotSMulTop_two_mk_eq_iff {x y : L}
    (hmin : ∀ z : L, z ≠ 0 → L.norm x + L.norm y < 4 * L.norm z) :
    (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = Submodule.Quotient.mk y ↔
      x = y ∨ x = -y := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    obtain ⟨z, w, hz, hw, hnz, hnw⟩ :=
      L.exists_ne_zero_four_mul_norm_eq_of_mk_eq h hne.1 hne.2
    linarith [hmin z hz, hmin w hw]
  · rintro (rfl | rfl)
    · rfl
    · simp

/-- Two norm shells whose norms are distinct and sum to less than four times every nonzero
lattice norm are represented by disjoint sets of classes modulo `2L`: congruent vectors on them
would differ by sign, and so have the same norm. -/
theorem disjoint_normClassesModTwo {m n : ℚ} (hmn : m ≠ n)
    (hmin : ∀ z : L, z ≠ 0 → m + n < 4 * L.norm z) :
    Disjoint (L.normClassesModTwo m) (L.normClassesModTwo n) := by
  refine Set.disjoint_left.mpr fun c hm hn ↦ hmn ?_
  obtain ⟨x, hx, rfl⟩ := L.mem_normClassesModTwo.mp hm
  obtain ⟨y, hy, hxy⟩ := L.mem_normClassesModTwo.mp hn
  rw [mem_vectorsOfNorm] at hx hy
  have hlt (z : L) (hz : z ≠ 0) : L.norm x + L.norm y < 4 * L.norm z := by
    rw [hx, hy]
    exact hmin z hz
  rcases (L.quotSMulTop_two_mk_eq_iff hlt).mp hxy.symm with rfl | rfl
  · exact hx.symm.trans hy
  · rw [← hx, ← hy, Submodule.coe_neg, norm_neg]

/-- Vectors congruent modulo `2L` whose combined norm is at most four times every nonzero lattice
norm are equal, opposite or orthogonal. In a lattice of minimum `μ`, the vectors of norm `2μ` in
one residue class therefore form a frame of pairwise orthogonal antipodal pairs. -/
theorem eq_or_eq_neg_or_form_eq_zero_of_mk_eq {x y : L}
    (hmin : ∀ z : L, z ≠ 0 → L.norm x + L.norm y ≤ 4 * L.norm z)
    (h : (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = Submodule.Quotient.mk y) :
    x = y ∨ x = -y ∨ L.form x y = 0 := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨z, w, hz, hw, hnz, hnw⟩ :=
    L.exists_ne_zero_four_mul_norm_eq_of_mk_eq h hne.1 hne.2.1
  exact hne.2.2 (by linarith [hmin z hz, hmin w hw])

/-- **A residue class contains at most `2 · rank L` vectors of norm up to twice the minimum.** If
every nonzero vector of the lattice `L` has norm at least `n / 2`, with `n ≠ 0`, then the vectors
of norm `n` in one class modulo `2L` are pairwise opposite or orthogonal, so there are at most
twice as many of them as the rank of `L`. -/
theorem encard_setOf_mem_vectorsOfNorm_and_mk_eq_le {n : ℚ} (hn : n ≠ 0)
    (hmin : ∀ z : L, z ≠ 0 → n ≤ 2 * L.norm z) (c : QuotSMulTop (2 : ℤ) L) :
    {x ∈ L.vectorsOfNorm n | (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) = c}.encard ≤
      (2 * Module.finrank ℤ L : ℕ) := by
  have := L.finiteDimensional
  rw [← Subtype.val_injective.encard_image]
  refine (LinearMap.BilinForm.encard_le_two_mul_toENat_rank_of_pairwise_eq_neg_or_eq_zero
    (B := L.form) ?_ ?_).trans_eq ?_
  · rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩ _ ⟨y, ⟨hy, hyc⟩, rfl⟩ hxy
    rw [mem_vectorsOfNorm] at hx hy
    have hmin' (z : L) (hz : z ≠ 0) : L.norm x + L.norm y ≤ 4 * L.norm z := by
      rw [hx, hy]
      linarith [hmin z hz]
    rcases L.eq_or_eq_neg_or_form_eq_zero_of_mk_eq hmin' (hxc.trans hyc.symm) with h | h | h
    · exact absurd (congrArg Subtype.val h) hxy
    · exact .inl (by rw [h, Submodule.coe_neg])
    · exact .inr h
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    rw [← L.norm_apply, mem_vectorsOfNorm.mp hx]
    exact hn
  · rw [L.finrank_carrier, ← Module.finrank_eq_rank, Cardinal.toENat_nat, Nat.cast_mul,
      Nat.cast_ofNat]

/-- **Counting a shell of norm up to twice the minimum by its residue classes.** If every nonzero
vector of the lattice `L` has norm at least `n / 2`, with `n ≠ 0`, then the vectors of norm `n`
number at most `2 · rank L` times the classes modulo `2L` that they represent. -/
theorem ncard_vectorsOfNorm_le_mul_ncard_normClassesModTwo {n : ℚ} (hn : n ≠ 0)
    (hmin : ∀ z : L, z ≠ 0 → n ≤ 2 * L.norm z) :
    (L.vectorsOfNorm n).ncard ≤ 2 * Module.finrank ℤ L * (L.normClassesModTwo n).ncard := by
  classical
  by_cases hfin : (L.vectorsOfNorm n).Finite
  · have h := Finset.card_le_mul_card_image
      (f := (Submodule.Quotient.mk : L → QuotSMulTop (2 : ℤ) L)) hfin.toFinset
      (2 * Module.finrank ℤ L) fun c _ ↦ by
        rw [← Set.ncard_coe_finset, Finset.coe_filter]
        simp only [Set.Finite.mem_toFinset]
        exact (Set.encard_le_coe_iff_finite_ncard_le.mp
          (L.encard_setOf_mem_vectorsOfNorm_and_mk_eq_le hn hmin c)).2
    rwa [← Set.ncard_eq_toFinset_card _ hfin, ← Set.ncard_coe_finset (Finset.image _ _),
      Finset.coe_image, hfin.coe_toFinset, ← normClassesModTwo_def] at h
  · rw [Set.Infinite.ncard hfin]
    exact Nat.zero_le _

/-- **Counting a shell below twice the minimum by its residue classes.** If every nonzero vector
of the lattice `L` has norm greater than `n / 2`, with `n ≠ 0`, then a class modulo `2L`
represented by a vector `x` of norm `n` is represented by exactly two vectors of norm `n`, the
vectors `x` and `-x`. So the vectors of norm `n` whose class lies in a set `B` number twice the
classes of `B` represented by vectors of norm `n`. -/
theorem ncard_setOf_mem_vectorsOfNorm_and_mk_mem {n : ℚ} (hn : n ≠ 0)
    (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) (B : Set (QuotSMulTop (2 : ℤ) L)) :
    {x ∈ L.vectorsOfNorm n | (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) ∈ B}.ncard =
      2 * (L.normClassesModTwo n ∩ B).ncard := by
  -- Reduction modulo two on the shell is two-to-one, with fibres the pairs `{x, -x}`.
  have hf (x y : L.vectorsOfNorm n) :
      (Submodule.Quotient.mk x.val : QuotSMulTop (2 : ℤ) L) = Submodule.Quotient.mk y.val ↔
        x = y ∨ x = ⟨-y.val, (neg_mem_vectorsOfNorm_iff y.val).mpr y.property⟩ := by
    have hbound (z : L) (hz : z ≠ 0) : L.norm x.val + L.norm y.val < 4 * L.norm z := by
      rw [mem_vectorsOfNorm.mp x.property, mem_vectorsOfNorm.mp y.property]
      linarith [hmin z hz]
    simpa only [Subtype.ext_iff] using L.quotSMulTop_two_mk_eq_iff hbound
  have himage : {x ∈ L.vectorsOfNorm n | (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) ∈ B} =
      Subtype.val '' ((fun x : L.vectorsOfNorm n ↦
        (Submodule.Quotient.mk x.val : QuotSMulTop (2 : ℤ) L)) ⁻¹'
          (L.normClassesModTwo n ∩ B)) := by
    refine Set.ext fun x ↦ ⟨?_, ?_⟩
    · rintro ⟨hx, hxB⟩
      exact ⟨⟨x, hx⟩, ⟨L.mk_mem_normClassesModTwo hx, hxB⟩, rfl⟩
    · rintro ⟨y, ⟨-, hyB⟩, rfl⟩
      exact ⟨y.property, hyB⟩
  rw [himage, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_preimage_eq_two_mul_ncard hf
    (fun x h ↦ neg_ne_self_of_mem_vectorsOfNorm hn x.property (congrArg Subtype.val h))
    fun c hc ↦ by
      obtain ⟨x, hx, rfl⟩ := L.mem_normClassesModTwo.mp hc.left
      exact ⟨⟨x, hx⟩, rfl⟩

/-- Send an antipodal pair to its common residue modulo `2L`. -/
noncomputable def antipodalPairsToModTwo (n : ℚ) (p : L.antipodalPairs n) :
    L.normClassesModTwo n :=
  ⟨Submodule.Quotient.mk (mem_antipodalPairs.mp p.property).choose,
    ⟨(mem_antipodalPairs.mp p.property).choose,
      (mem_antipodalPairs.mp p.property).choose_spec.1, rfl⟩⟩

/-- The residue of a pair is the residue of either of its vector representatives. -/
@[simp]
theorem coe_antipodalPairsToModTwo_mk {n : ℚ} (x : L)
    (hp : s(x, -x) ∈ L.antipodalPairs n) :
    (L.antipodalPairsToModTwo n ⟨s(x, -x), hp⟩ :
      QuotSMulTop (2 : ℤ) L) = Submodule.Quotient.mk x := by
  unfold antipodalPairsToModTwo
  have hpair := (mem_antipodalPairs.mp hp).choose_spec.2
  rcases Sym2.eq_iff.mp hpair with ⟨h, -⟩ | ⟨h, -⟩
  · exact congrArg Submodule.Quotient.mk h
  · exact (congrArg (fun z : L ↦
      (Submodule.Quotient.mk z : QuotSMulTop (2 : ℤ) L)) h).trans (by simp)

/-- Every residue class represented on the shell is the image of an antipodal pair. -/
theorem antipodalPairsToModTwo_surjective (n : ℚ) :
    Function.Surjective (L.antipodalPairsToModTwo n) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx, rfl⟩ := L.mem_normClassesModTwo.mp hc
  exact ⟨⟨s(x, -x), (mk_mem_antipodalPairs_iff x).mpr hx⟩,
    Subtype.ext (L.coe_antipodalPairsToModTwo_mk x _)⟩

/-- Reduction modulo two separates antipodal pairs below twice every nonzero norm. -/
theorem antipodalPairsToModTwo_injective {n : ℚ}
    (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) :
    Function.Injective (L.antipodalPairsToModTwo n) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h
  obtain ⟨x, hx, rfl⟩ := mem_antipodalPairs.mp hp
  obtain ⟨y, hy, rfl⟩ := mem_antipodalPairs.mp hq
  have hxy := congrArg Subtype.val h
  simp only [L.coe_antipodalPairsToModTwo_mk] at hxy
  have hbound (z : L) (hz : z ≠ 0) : L.norm x + L.norm y < 4 * L.norm z := by
    rw [mem_vectorsOfNorm.mp hx, mem_vectorsOfNorm.mp hy]
    linarith [hmin z hz]
  rcases (L.quotSMulTop_two_mk_eq_iff hbound).mp hxy with rfl | rfl <;>
    apply Subtype.ext <;> simp [Sym2.eq_swap]

/-- Antipodal pairs below twice every nonzero norm identify with their actual mod-two classes. -/
noncomputable def antipodalPairsEquivModTwo {n : ℚ}
    (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) :
    L.antipodalPairs n ≃ L.normClassesModTwo n :=
  Equiv.ofBijective (L.antipodalPairsToModTwo n)
    ⟨L.antipodalPairsToModTwo_injective hmin, L.antipodalPairsToModTwo_surjective n⟩

/-- The equivalence sends a pair to the residue of either representative. -/
theorem antipodalPairsEquivModTwo_apply {n : ℚ}
    (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) (p : L.antipodalPairs n) :
    L.antipodalPairsEquivModTwo hmin p = L.antipodalPairsToModTwo n p := (rfl)

/-- Evaluate the equivalence on an explicit antipodal pair. -/
@[simp]
theorem coe_antipodalPairsEquivModTwo_mk {n : ℚ}
    (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) (x : L)
    (hp : s(x, -x) ∈ L.antipodalPairs n) :
    (L.antipodalPairsEquivModTwo hmin ⟨s(x, -x), hp⟩ : QuotSMulTop (2 : ℤ) L) =
      Submodule.Quotient.mk x := by
  rw [L.antipodalPairsEquivModTwo_apply, L.coe_antipodalPairsToModTwo_mk]

/-- The inverse equivalence recovers the sign pair of a representative on the shell. -/
@[simp]
theorem antipodalPairsEquivModTwo_symm_mk {n : ℚ}
    (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) (x : L)
    (hx : x ∈ L.vectorsOfNorm n)
    (hc : (Submodule.Quotient.mk x : QuotSMulTop (2 : ℤ) L) ∈ L.normClassesModTwo n) :
    (L.antipodalPairsEquivModTwo hmin).symm ⟨Submodule.Quotient.mk x, hc⟩ =
      ⟨s(x, -x), (mk_mem_antipodalPairs_iff x).mpr hx⟩ := by
  apply (L.antipodalPairsEquivModTwo hmin).symm_apply_eq.mpr
  exact Subtype.ext (L.coe_antipodalPairsEquivModTwo_mk hmin x _).symm

/-- The pair-to-residue map intertwines the pair action with reduction of a lattice isometry. -/
theorem coe_antipodalPairsToModTwo_antipodalPairsEquiv (n : ℚ) (g : Isometry L L)
    (p : L.antipodalPairs n) :
    (L.antipodalPairsToModTwo n (g.antipodalPairsEquiv n p) : QuotSMulTop (2 : ℤ) L) =
      Isometry.reductionHom L 2 g (L.antipodalPairsToModTwo n p) := by
  rcases p with ⟨p, hp⟩
  obtain ⟨x, hx, rfl⟩ := mem_antipodalPairs.mp hp
  have hgx := (g.carrierEquiv_mem_vectorsOfNorm_iff x n).mpr hx
  have hpair : g.antipodalPairsEquiv n ⟨s(x, -x), hp⟩ =
      ⟨s(g.carrierEquiv x, -g.carrierEquiv x), (mk_mem_antipodalPairs_iff _).mpr hgx⟩ := by
    apply Subtype.ext
    simp
  rw [hpair, L.coe_antipodalPairsToModTwo_mk, L.coe_antipodalPairsToModTwo_mk,
    Isometry.reductionHom_apply_mk]

/-- The equivalence intertwines the pair action with reduction of a lattice isometry. -/
theorem coe_antipodalPairsEquivModTwo_antipodalPairsEquiv {n : ℚ}
    (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) (g : Isometry L L)
    (p : L.antipodalPairs n) :
    (L.antipodalPairsEquivModTwo hmin (g.antipodalPairsEquiv n p) :
      QuotSMulTop (2 : ℤ) L) =
      Isometry.reductionHom L 2 g (L.antipodalPairsEquivModTwo hmin p) := by
  simpa only [L.antipodalPairsEquivModTwo_apply] using
    L.coe_antipodalPairsToModTwo_antipodalPairsEquiv n g p

/-- An isometry carries one pair to another exactly when its reduction carries their classes. -/
theorem antipodalPairsEquiv_eq_iff {n : ℚ}
    (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) (g : Isometry L L)
    (p q : L.antipodalPairs n) :
    g.antipodalPairsEquiv n p = q ↔
      Isometry.reductionHom L 2 g (L.antipodalPairsToModTwo n p) =
        (L.antipodalPairsToModTwo n q : QuotSMulTop (2 : ℤ) L) := by
  rw [← (L.antipodalPairsToModTwo_injective hmin).eq_iff, Subtype.ext_iff,
    L.coe_antipodalPairsToModTwo_antipodalPairsEquiv]

/-- Below twice every nonzero norm, an isometry acting trivially on `L / 2L` fixes every
antipodal pair of norm `n`: the congruence subgroup of level two lies in the kernel of the pair
action. -/
theorem Isometry.congruenceSubgroup_two_le_ker_antipodalPairsHom {L : IntegralLattice V} {n : ℚ}
    (hmin : ∀ z : L, z ≠ 0 → n < 2 * L.norm z) :
    Isometry.congruenceSubgroup L 2 ≤ (Isometry.antipodalPairsHom L n).ker := by
  intro g hg
  rw [← Isometry.ker_reductionHom, MonoidHom.mem_ker] at hg
  refine MonoidHom.mem_ker.mpr <| Equiv.ext fun p ↦ ?_
  rw [Isometry.antipodalPairsHom_apply, Equiv.Perm.one_apply,
    antipodalPairsEquiv_eq_iff L hmin, hg, one_apply_eq_self]

end TauCeti.IntegralLattice
