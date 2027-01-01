/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Cartan
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Presentation.Subsystem
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree
import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandTrick

/-!
# Hecke functions on a Chevalley group over an infinite residue field

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ` and torus `T`, and let `R` be a discrete
valuation ring with infinite residue field, fraction field `K` and uniformizer `ϖ`. A Hecke function
for `𝒢(K)` of level `𝒢(R)` is supported on finitely many left cosets of `𝒢(R)`. This file shows that
it vanishes outside `𝒢(R)`.

By the Cartan decomposition it suffices to consider the points `T(ϖ ^ l)` for a dominant cocharacter
`l`. If `l ≠ 0`, then `m = ⟨γ, l⟩ > 0` for some simple root `γ`. For `a, b ∈ R` with different
residues, the left cosets of `x_γ(a) T(ϖ ^ l)` and `x_γ(b) T(ϖ ^ l)` are different, since
`ϖ ^ (-m) (b - a)` is not in `R`. So the double coset of `T(ϖ ^ l)` consists of infinitely many left
cosets.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mem_range_of_heckeFunction_apply_ne_zero`: for an infinite
  residue field, a Hecke function of level `𝒢(R)` is supported on `𝒢(R)`.

The statement for `GL_n` is in `TauCeti/NumberTheory/HeckeRing/GLn/InfiniteResidueField.lean`.
-/

public section

open Multiplicative IsLocalRing
open scoped Matrix Pointwise

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K]
  [IsFractionRing R K]

local notation "G(R)" =>
  MonoidHom.range (GeneralLinear.IntegralPointsPresentation.map (D.pointsPresentation R)
    (D.pointsPresentation K) (algebraMap R K))

/-- **The support of a Hecke function over an infinite residue field.** Let `R` be a discrete
valuation ring with infinite residue field and fraction field `K`. A Hecke function for `𝒢(K)` of
level `𝒢(R)` vanishes outside `𝒢(R)`. -/
theorem mem_range_of_heckeFunction_apply_ne_zero [Infinite (ResidueField R)]
    {A : Type*} [CommSemiring A] (f : Subgroup.HeckeFunctionAlgebra G(R) A)
    {g : D.points K} (hg : f g ≠ 0) : g ∈ G(R) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hp₀ : algebraMap R K p ≠ 0 := by simpa using hp.ne_zero
  obtain ⟨l, hl, k, k', rfl⟩ :=
    D.exists_eq_map_mul_torusPoints_zpow_mul_map hp (π := Units.mk0 _ hp₀) rfl g
  rw [f.isHeckeFunction.mul_right _ ⟨k', rfl⟩, f.isHeckeFunction.mul_left _ ⟨k, rfl⟩] at hg
  set s : Fin t.rank → Kˣ := fun i ↦ Units.mk0 _ hp₀ ^ l i with hs
  obtain rfl | hl₀ := eq_or_ne l 0
  · simpa [hs, ← Pi.one_def] using mul_mem (MonoidHom.mem_range.mpr ⟨k, rfl⟩) ⟨k', rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, 0 < l ⬝ᵥ D.coordinateRoot (t.simpleIndex ht i) := by
    by_contra! h
    exact hl₀ (D.eq_zero_of_forall_dotProduct_coordinateRoot_eq_zero fun i ↦
      (h i).antisymm (D.mem_dominantCocharacters_iff.mp hl i))
  set γ := t.simpleIndex ht i
  choose ρ hρ using IsLocalRing.residue_surjective (R := R)
  have := f.isHeckeFunction.isFiniteRelIndex_of_ne_zero hg
  obtain ⟨x, y, hxy, h⟩ := Finite.exists_ne_map_eq_of_infinite fun x : ResidueField R ↦
    ((⟨D.rootSubgroupPoints γ K (ofAdd (algebraMap R K (ρ x))),
      (D.pointsPresentation R).map (D.pointsPresentation K) (algebraMap R K) |>.mem_range.mpr
        ⟨_, D.map_rootSubgroupPoints (algebraMap R K) γ (ofAdd (ρ x))⟩⟩ : G(R)) :
      G(R) ⧸ (ConjAct.toConjAct (D.torusPoints K s) • G(R)).subgroupOf G(R))
  have hmem := QuotientGroup.eq.1 h
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    ConjAct.toConjAct_smul, inv_inv] at hmem
  -- conjugation by `T(s)⁻¹` gives the root element at `χ⁻¹ (ρ y - ρ x)`, where `χ = γ(s)`
  set χ := torusCharacter s (D.coordinateRoot γ) with hχ
  set z : K := (χ⁻¹ : Kˣ) * algebraMap R K (ρ y - ρ x)
  have hz : D.torusPoints K s * D.rootSubgroupPoints γ K (ofAdd z) * (D.torusPoints K s)⁻¹ =
      (D.rootSubgroupPoints γ K (ofAdd (algebraMap R K (ρ x))))⁻¹ *
        D.rootSubgroupPoints γ K (ofAdd (algebraMap R K (ρ y))) := by
    rw [D.torusPoints_conj_rootSubgroupPoints, Units.mul_inv_cancel_left, map_sub, sub_eq_neg_add,
      ofAdd_add, ofAdd_neg, map_mul, map_inv]
  rw [Subgroup.coe_mul, Subgroup.coe_inv, ← hz, mul_assoc, inv_mul_cancel_right,
    inv_mul_cancel_left] at hmem
  obtain ⟨c, hc⟩ := D.mem_range_of_rootSubgroupPoints_mul_mem_range (N := ∅) (t.weightDegree ht)
    (by simp) (by simp) (t.weightDegree_root_pos ht (simpleIndex_mem_posRoots i)) (by simp)
    (one_mem _) (by simpa using hmem)
  -- so `p` divides `ρ y - ρ x`
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hi.le
  have hpc : p ^ m * c = ρ y - ρ x := IsFractionRing.injective R K <| by
    have hχm : (χ : K) = algebraMap R K p ^ m := by
      rw [hχ, hs, torusCharacter_zpow, ← dotProduct, hm]
      simp
    rw [map_mul, map_pow, ← hχm, hc, Units.mul_inv_cancel_left]
  refine (hxy.symm (sub_eq_zero.mp ?_)).elim
  rw [← hρ x, ← hρ y, ← map_sub, ← hpc, IsLocalRing.residue_eq_zero_iff]
  exact Ideal.mul_mem_right _ _ <| Ideal.pow_mem_of_mem _
    ((IsLocalRing.mem_maximalIdeal _).mpr hp.not_isUnit) m (by lia)

end TauCeti.DynkinType.ChevalleyDatum
