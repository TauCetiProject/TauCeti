/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Fundamental.HighestWeight
public import TauCeti.LinearAlgebra.Submodule.Primitive

import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# The integral rank-one string in a fundamental module

For the fundamental module `L(ϖᵢ)`, write `v = v⁺ᵢ` and `w = fᵢ v`. The two vectors form the
standard two-dimensional string for the numbered `sl₂` triple: `eᵢ w = v`, `fᵢ v = w`, and
`eᵢ v = fᵢ w = 0`. This file proves that their integral span is a direct summand of the
fundamental lattice, not merely a rational subrepresentation.

The integral assertion matters for root subgroups over arbitrary coefficient rings: the
coefficient one in this string survives reduction in every characteristic. The split embedding
`fundamentalRankOneEmbedding` supplies integral coordinate functionals recovering both string
coefficients; these can be used to detect the additive parameter in a root exponential.
No assertion that the complementary summand is stable under the Lie algebra is made.

The normalization input is `smul_fundamentalModuleGenerator_mem_fundamentalLattice_iff`.
Applying `eᵢ` and `eᵢ fᵢ` to a vector in the rational string detects its two coefficients, so
that input proves saturation of the integral string. The direct-summand assertion then uses
the torsion-free quotient criterion for finitely generated modules over `ℤ`.

When the Lie algebra itself has rank one, there is no other lowering generator, so the string is
the whole fundamental lattice (`fundamentalRankOneEmbedding_surjective_of_rank_eq_one`), which then
has rank two.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 2, Corollary 1 to Theorem 2,
  and Chapter 3 (integral root subgroup actions).
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§7 and 27.
-/

public section

namespace TauCeti.DynkinType

open _root_.TauCeti.UniversalEnvelopingAlgebra

variable (t : DynkinType) (ht : t.Valid)

/-- A rational linear combination of the two vectors in the fundamental rank-one string lies
in the fundamental lattice exactly when both coefficients are integers. -/
@[simp]
theorem smul_add_smul_lie_fundamentalModuleGenerator_mem_fundamentalLattice_iff
    (i : Fin t.rank) (q r : ℚ) :
    q • t.fundamentalModuleGenerator ht i +
        r • ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆ ∈
      t.fundamentalLattice ht i ↔
    (∃ a : ℤ, (a : ℚ) = q) ∧ ∃ b : ℤ, (b : ℚ) = r := by
  constructor
  · intro hx
    have he : r • t.fundamentalModuleGenerator ht i ∈ t.fundamentalLattice ht i := by
      simpa using t.lie_rootGenerator_mem_fundamentalLattice ht i (.inl i) hx
    have hf : q • ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆ ∈
        t.fundamentalLattice ht i := by
      simpa using t.lie_rootGenerator_mem_fundamentalLattice ht i (.inr i) hx
    have hef : q • t.fundamentalModuleGenerator ht i ∈ t.fundamentalLattice ht i := by
      simpa using t.lie_rootGenerator_mem_fundamentalLattice ht i (.inl i) hf
    exact ⟨(t.smul_fundamentalModuleGenerator_mem_fundamentalLattice_iff ht i q).mp hef,
      (t.smul_fundamentalModuleGenerator_mem_fundamentalLattice_iff ht i r).mp he⟩
  · rintro ⟨⟨a, rfl⟩, b, rfl⟩
    simp only [Int.cast_smul_eq_zsmul]
    exact (t.fundamentalLattice ht i).add_mem
      ((t.fundamentalLattice ht i).smul_mem a
        (t.fundamentalModuleGenerator_mem_fundamentalLattice ht i))
      ((t.fundamentalLattice ht i).smul_mem b
        (t.lie_lieBasis_f_fundamentalModuleGenerator_mem_fundamentalLattice ht i))

/-- The integral standard rank-one string inside the fundamental lattice, with coordinates
`(a, b) ↦ a v⁺ᵢ + b fᵢ v⁺ᵢ`. -/
noncomputable def fundamentalRankOneEmbedding (i : Fin t.rank) :
    (ℤ × ℤ) →ₗ[ℤ] t.fundamentalLattice ht i :=
  (LinearMap.fst ℤ ℤ ℤ).smulRight
      ⟨t.fundamentalModuleGenerator ht i,
        t.fundamentalModuleGenerator_mem_fundamentalLattice ht i⟩ +
    (LinearMap.snd ℤ ℤ ℤ).smulRight
      ⟨⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆,
        t.lie_lieBasis_f_fundamentalModuleGenerator_mem_fundamentalLattice ht i⟩

/-- The value of the rank-one embedding in the rational fundamental module. -/
@[simp]
theorem coe_fundamentalRankOneEmbedding (i : Fin t.rank) (a b : ℤ) :
    (t.fundamentalRankOneEmbedding ht i (a, b) : t.fundamentalModule ht i) =
      a • t.fundamentalModuleGenerator ht i +
        b • ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆ :=
  (rfl)

/-- The two integral string coefficients are independent. -/
theorem fundamentalRankOneEmbedding_injective (i : Fin t.rank) :
    Function.Injective (t.fundamentalRankOneEmbedding ht i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, b⟩ hx
  have hval := congrArg (fun x : t.fundamentalLattice ht i => (x : t.fundamentalModule ht i)) hx
  simp only [coe_fundamentalRankOneEmbedding, ZeroMemClass.coe_zero] at hval
  have he : b • t.fundamentalModuleGenerator ht i = 0 := by
    simpa using congrArg (fun x => ⁅(t.lieBasis ht).e i, x⁆) hval
  have hb : b = 0 := (smul_eq_zero.mp he).resolve_right
    (t.fundamentalModuleGenerator_ne_zero ht i)
  subst b
  simp only [zero_smul, add_zero] at hval
  have ha : a = 0 := (smul_eq_zero.mp hval).resolve_right
    (t.fundamentalModuleGenerator_ne_zero ht i)
  simp [ha]

/-- The rank-one string is saturated in the fundamental lattice: divisibility in the ambient
lattice cannot introduce fractional string coefficients. -/
theorem mem_range_fundamentalRankOneEmbedding_of_smul_mem (i : Fin t.rank) (c : ℤ)
    (z : t.fundamentalLattice ht i) (hc : c ≠ 0)
    (hz : c • z ∈ (t.fundamentalRankOneEmbedding ht i).range) :
    z ∈ (t.fundamentalRankOneEmbedding ht i).range := by
  obtain ⟨⟨a, b⟩, hab⟩ := hz
  have hval := congrArg (fun x : t.fundamentalLattice ht i => (x : t.fundamentalModule ht i)) hab
  simp only [coe_fundamentalRankOneEmbedding, SetLike.val_smul] at hval
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hzQ : (z : t.fundamentalModule ht i) =
      ((a : ℚ) / c) • t.fundamentalModuleGenerator ht i +
        ((b : ℚ) / c) • ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆ := by
    have hvalQ : (a : ℚ) • t.fundamentalModuleGenerator ht i +
        (b : ℚ) • ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆ =
          (c : ℚ) • (z : t.fundamentalModule ht i) := by
      simpa only [Int.cast_smul_eq_zsmul] using hval
    have hscaled := congrArg (fun x : t.fundamentalModule ht i => (c : ℚ)⁻¹ • x) hvalQ.symm
    simpa only [smul_add, smul_smul, inv_mul_cancel₀ hcQ, one_smul, div_eq_inv_mul] using hscaled
  have hzmem := z.property
  rw [hzQ] at hzmem
  have hcoeff := (t.smul_add_smul_lie_fundamentalModuleGenerator_mem_fundamentalLattice_iff ht i
    ((a : ℚ) / c) ((b : ℚ) / c)).mp hzmem
  rcases hcoeff with ⟨⟨u, hu⟩, v, hv⟩
  refine ⟨(u, v), Subtype.ext ?_⟩
  rw [coe_fundamentalRankOneEmbedding, hzQ, ← hu, ← hv]
  simp only [Int.cast_smul_eq_zsmul]

/-- The two-dimensional integral string admits a complementary submodule in the fundamental
lattice. The complement is not asserted to be stable under the Lie algebra. -/
theorem exists_isCompl_range_fundamentalRankOneEmbedding (i : Fin t.rank) :
    ∃ N : Submodule ℤ (t.fundamentalLattice ht i),
      IsCompl (t.fundamentalRankOneEmbedding ht i).range N := by
  have := Submodule.IsLattice.finite ℚ (t.fundamentalLattice ht i)
  exact (Submodule.exists_isCompl_iff_isTorsionFree_quotient _).mpr
    (Submodule.isTorsionFree_quotient_iff.mpr fun c z hc ↦
      t.mem_range_fundamentalRankOneEmbedding_of_smul_mem ht i c z hc.ne_zero)

/-- Integral coordinate functionals recover both coefficients of the standard rank-one string.
In particular the embedding stays injective after extension to every coefficient ring. -/
theorem exists_leftInverse_fundamentalRankOneEmbedding (i : Fin t.rank) :
    ∃ p : t.fundamentalLattice ht i →ₗ[ℤ] ℤ × ℤ,
      Function.LeftInverse p (t.fundamentalRankOneEmbedding ht i) := by
  have hcompl := t.exists_isCompl_range_fundamentalRankOneEmbedding ht i
  rcases hcompl with ⟨N, hN⟩
  refine ⟨LinearMap.linearProjOfIsCompl N (t.fundamentalRankOneEmbedding ht i)
      (t.fundamentalRankOneEmbedding_injective ht i) hN, ?_⟩
  intro x
  exact LinearMap.linearProjOfIsCompl_apply_left N (t.fundamentalRankOneEmbedding ht i)
    (t.fundamentalRankOneEmbedding_injective ht i) hN x

/-- The divided powers of `fᵢ` of exponent at least two kill the rank-one string. -/
private theorem representation_dividedPower_add_two_string (i : Fin t.rank) (k : ℕ) (a b : ℤ) :
    representation ℚ (t.lieAlgebra ht) (t.fundamentalModule ht i)
        (Associative.dividedPower (k + 2)
          (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).f i)))
        (a • t.fundamentalModuleGenerator ht i +
          b • ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆) = 0 := by
  have hsq : representation ℚ (t.lieAlgebra ht) (t.fundamentalModule ht i)
      (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).f i) ^ 2)
      (a • t.fundamentalModuleGenerator ht i +
        b • ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆) = 0 := by
    simp [pow_two]
  rw [Associative.dividedPower_def, pow_add, map_smul, map_mul, LinearMap.smul_apply,
    mul_apply_eq_comp, hsq, map_zero, smul_zero]

/-- In rank one, every lowering word sends `v⁺ᵢ` to an integral combination of `v⁺ᵢ` and
`fᵢ v⁺ᵢ`. -/
private theorem exists_representation_loweringWord_eq_of_rank_eq_one (hrank : t.rank = 1)
    (i : Fin t.rank) (l : List (Fin t.rank × ℕ)) : ∃ a b : ℤ,
      representation ℚ (t.lieAlgebra ht) (t.fundamentalModule ht i)
        ((t.lieBasis ht).loweringWord l) (t.fundamentalModuleGenerator ht i) =
      a • t.fundamentalModuleGenerator ht i +
        b • ⁅(t.lieBasis ht).f i, t.fundamentalModuleGenerator ht i⁆ := by
  have hsub : Subsingleton (Fin t.rank) := by rw [hrank]; infer_instance
  induction l with
  | nil => exact ⟨1, 0, by simp⟩
  | cons p l ih =>
    obtain ⟨a, b, hab⟩ := ih
    obtain ⟨j, k⟩ := p
    obtain rfl := Subsingleton.elim j i
    rw [LieAlgebra.Basis.loweringWord_cons, map_mul, mul_apply_eq_comp, hab]
    match k with
    | 0 => exact ⟨a, b, by simp⟩
    | 1 => exact ⟨0, a, by simp⟩
    | k + 2 =>
      exact ⟨0, 0, by simpa using t.representation_dividedPower_add_two_string ht j k a b⟩

/-- **In rank one the string is the whole fundamental lattice**: every vector of the fundamental
lattice is an integral combination of `v⁺ᵢ` and `fᵢ v⁺ᵢ`. -/
theorem fundamentalRankOneEmbedding_surjective_of_rank_eq_one (hrank : t.rank = 1)
    (i : Fin t.rank) : Function.Surjective (t.fundamentalRankOneEmbedding ht i) := by
  intro x
  suffices h : t.fundamentalLattice ht i ≤
      (t.fundamentalRankOneEmbedding ht i).range.map (t.fundamentalLattice ht i).subtype by
    obtain ⟨y, hy, hyx⟩ := h x.property
    rwa [← Subtype.ext hyx]
  refine (t.fundamentalLattice_eq_span_loweringWord ht i).trans_le (Submodule.span_le.2 ?_)
  rintro _ ⟨l, rfl⟩
  obtain ⟨a, b, hab⟩ :=
    t.exists_representation_loweringWord_eq_of_rank_eq_one ht hrank i l
  exact ⟨_, ⟨(a, b), rfl⟩, by simpa using hab.symm⟩

/-- **In rank one the fundamental lattice has rank two.** -/
theorem finrank_fundamentalLattice_of_rank_eq_one (hrank : t.rank = 1) (i : Fin t.rank) :
    Module.finrank ℤ (t.fundamentalLattice ht i) = 2 := by
  rw [← (LinearEquiv.ofBijective _ ⟨t.fundamentalRankOneEmbedding_injective ht i,
    t.fundamentalRankOneEmbedding_surjective_of_rank_eq_one ht hrank i⟩).finrank_eq]
  simp

end TauCeti.DynkinType
