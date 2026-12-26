/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Growth
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
public import TauCeti.Topology.Algebra.Group.FiniteType
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MahlerCriterion
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Compactness of definite quotients and finiteness of classes

Let `E` be a CM field, `V = (J, x)` a hermitian space with an adelic frame of signs
`(1, …, 1)`, `G = G_∞ × G_f` the adelic unitary group, `Γ_V` the rational points of `V` in `G`
and `Γ_{V,f}` their image in `G_f`. This file proves that `Γ_V \ G` and `Γ_{V,f} \ G_f` are
compact, and so that `(Γ_{V,f}, K)` has finite type for every compact open subgroup `K` of `G_f`:
there are finitely many classes `Γ_{V,f} g K`, each with a finite stabiliser.

The argument is one direction of the compactness criterion of Mahler and Godement, proved for any
signs in `TauCeti.FramedHermitianSpace.exists_isCompact_forall_basis_exists_rationalPoints_mul_mem`:
the points `g` whose moved lattice has a basis of bounded length lie in `Γ_V C` for one compact set
`C`. For the signs `(1, …, 1)` the lattice contains its hermitian dual, and the length of a short
basis is bounded independently of `g`
(`TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_norm_traceCoords_sq_le`).

## Main results

* `TauCeti.FramedHermitianSpace.exists_isCompact_rationalPoints_mul_eq_univ` and
  `TauCeti.FramedHermitianSpace.exists_isCompact_finiteRationalPoints_mul_eq_univ`: some compact
  set has `Γ_V`-translates covering `G`, and `Γ_{V,f}`-translates covering `G_f`.
* `TauCeti.FramedHermitianSpace.compactSpace_quotient_finiteRationalPoints` and
  `TauCeti.FramedHermitianSpace.compactSpace_quotient_rationalPoints`: the coset spaces are
  compact.
* `TauCeti.FramedHermitianSpace.IsAutomorphicFunction.hasRapidDecay_of_definite`: automorphic
  functions for `V` decay rapidly.
* `TauCeti.FramedHermitianSpace.hasFiniteType_finiteRationalPoints`: `(Γ_{V,f}, K)` has finite
  type for every compact open `K`, in particular for every level.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, §4.

## Attribution

The statements follow `New.Space.mahler_criterion`, `New.Space.exists_isCompact_of_bounded_frame`,
`New.Space.isCocompact_of_definite`, `New.Space.isCocompact_finitePart` and
`New.Space.hasFiniteType_of_isLevel` in `src/Lib/Adelic/Reduction/DefiniteClassSums.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). For the signs `(1, …, 1)` the short bases come from
`TauCeti.FramedHermitianSpace.exists_basis_traceCoords_sq_le_discr_relIndex` instead of the
short bases of the first minimum used there, so compactness holds without a height bound. The decay
of automorphic functions follows `New.Space.IsAutomorphic.mem_rapidFunctions` in
`src/Lib/Adelic/AutomorphicForms/Basic.lean` of the same repository (commit `bc0e48a9c6`).
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-! ### Compactness of the definite quotients -/

/-- **Mahler's criterion for definite spaces.** For a space `V` of signs `(1, …, 1)` there is a
compact set `C ⊆ G` whose left translates by `Γ_V` cover `G`. -/
theorem exists_isCompact_rationalPoints_mul_eq_univ (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ C : Set (adelicUnitaryGroup E (1 : ι → ℤˣ)), IsCompact C ∧
      (V.rationalPoints : Set (adelicUnitaryGroup E (1 : ι → ℤˣ))) * C = Set.univ := by
  set B : ℝ := (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
    (((discr E).natAbs : ℝ) ^ 2) ^ ((finrank ℚ E : ℝ)⁻¹)
  obtain ⟨C, hC, hmem⟩ := V.exists_isCompact_forall_basis_exists_rationalPoints_mul_mem √B
  refine ⟨C, hC, Set.eq_univ_of_forall fun g ↦ ?_⟩
  -- Every moved space has a basis of bounded trace length, the bound not depending on the frame.
  obtain ⟨b, hb⟩ := (MulOpposite.op g • V).exists_basis_mem_lattice_norm_traceCoords_sq_le
  -- Lengths are at most trace lengths, which are `√2` times larger.
  have hlen (j : ι) : (MulOpposite.op g • V).vectorLength (b j) ≤ √B := by
    have h2 := (hb j).2
    rw [norm_traceCoords, mul_pow, Real.sq_sqrt zero_le_two] at h2
    exact Real.le_sqrt_of_sq_le
      (by nlinarith [sq_nonneg ((MulOpposite.op g • V).vectorLength (b j))])
  obtain ⟨γ, hγ, hγg⟩ := hmem g b fun j ↦ ⟨(hb j).1, hlen j⟩
  exact ⟨γ⁻¹, inv_mem hγ, γ * g, hγg, inv_mul_cancel_left _ _⟩

/-- **Automorphic functions on a definite space decay rapidly**: for a space `V` of signs
`(1, …, 1)`, a continuous function on `G` that is left invariant under `Γ_V` has rapid decay. -/
theorem IsAutomorphicFunction.hasRapidDecay_of_definite {V : FramedHermitianSpace E (1 : ι → ℤˣ)}
    {X : Type*} [SeminormedAddCommGroup X] {F : adelicUnitaryGroup E (1 : ι → ℤˣ) → X}
    (hF : V.IsAutomorphicFunction F) : V.HasRapidDecay F := by
  refine V.hasRapidDecay_iff.2 fun B ↦ ?_
  -- `F` and the height are left invariant under `Γ_V` and bounded on a compact set `C` with
  -- `Γ_V C = G`.
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ
  obtain ⟨H, hH⟩ := V.exists_height_le_of_isCompact hC
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hF.continuous.continuousOn
  refine ⟨M * H ^ B, fun g ↦ ?_⟩
  obtain ⟨_, hγ, c, hc, rfl⟩ := hΓC.ge (Set.mem_univ g)
  beta_reduce
  rw [hF.rationalPoint_mul hγ]
  -- The height is invariant under the image of a rational matrix, so write `γ` as one.
  rw [SetLike.mem_coe, rationalPoints_def] at hγ
  obtain ⟨γ, rfl⟩ := hγ
  rw [height_rationalEmbedding_mul]
  have hc₀ := (V.height_pos c).le
  exact mul_le_mul (hM c hc) (pow_le_pow_left₀ hc₀ (hH c hc) B) (pow_nonneg hc₀ B)
    ((norm_nonneg _).trans (hM c hc))

/-- **Mahler's criterion for definite spaces, finite part.** For a space `V` of signs
`(1, …, 1)` there is a compact set `C ⊆ G_f` whose left translates by `Γ_{V,f}` cover `G_f`. -/
theorem exists_isCompact_finiteRationalPoints_mul_eq_univ
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ C : Set (finiteAdelicUnitaryGroup E ι), IsCompact C ∧
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) * C = Set.univ := by
  -- Take the image of the compact set of the full group.
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ
  refine ⟨adelicUnitaryGroup.finitePart E 1 '' C,
    hC.image (adelicUnitaryGroup.continuous_finitePart 1), Set.eq_univ_of_forall fun h ↦ ?_⟩
  obtain ⟨γ, hγ, c, hc, hγc⟩ := hΓC.ge (Set.mem_univ (adelicUnitaryGroup.ofFinite E 1 h))
  rw [finiteRationalPoints_eq_map]
  refine ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨c, hc, rfl⟩, ?_⟩
  beta_reduce at hγc ⊢
  rw [← map_mul, hγc]
  exact adelicUnitaryGroup.finitePart_ofFinite h

/-- **Compactness of the definite quotient.** For a space `V` of signs `(1, …, 1)`, the coset space
`G ⧸ Γ_V` is compact. -/
instance compactSpace_quotient_rationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    CompactSpace (adelicUnitaryGroup E (1 : ι → ℤˣ) ⧸ V.rationalPoints) := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ hC.inv ?_
  simpa only [_root_.mul_inv_rev, inv_coe_set, Set.inv_univ] using congrArg (·⁻¹) hΓC

/-- **Compactness of the finite definite quotient.** For a space `V` of signs `(1, …, 1)`, the
coset space `G_f ⧸ Γ_{V,f}` is compact. -/
instance compactSpace_quotient_finiteRationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_finiteRationalPoints_mul_eq_univ
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ hC.inv ?_
  simpa only [_root_.mul_inv_rev, inv_coe_set, Set.inv_univ] using congrArg (·⁻¹) hΓC

/-- **Finiteness of classes for definite spaces.** For a space `V` of signs `(1, …, 1)` and a
compact open subgroup `K` of `G_f`, the pair `(Γ_{V,f}, K)` has finite type: there are finitely
many classes `Γ_{V,f} g K`, and every stabiliser `Γ_{V,f} ∩ g K g⁻¹` is finite. -/
theorem hasFiniteType_finiteRationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK_open : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hK_compact : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) :
    HasFiniteType V.finiteRationalPoints K :=
  V.finiteRationalPoints.hasFiniteType_of_compactSpace_quotient K hK_open hK_compact

end TauCeti.FramedHermitianSpace

namespace TauCeti.IsUnitaryLevel

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- For a space `V` of signs `(1, …, 1)` and a level `K`, the pair `(Γ_{V,f}, K)` has finite
type. -/
theorem hasFiniteType_finiteRationalPoints {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsUnitaryLevel K) (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    HasFiniteType V.finiteRationalPoints K :=
  V.hasFiniteType_finiteRationalPoints hK.isOpen hK.isCompact

/-- `TauCeti.IsUnitaryLevel.hasFiniteType_finiteRationalPoints`, with the group of finite rational
points written as the range of the finite rational embedding. -/
theorem hasFiniteType_range_finiteRationalEmbedding {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsUnitaryLevel K) (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    HasFiniteType V.finiteRationalEmbedding.range K := by
  rw [← V.finiteRationalPoints_def]
  exact hK.hasFiniteType_finiteRationalPoints V

end TauCeti.IsUnitaryLevel
