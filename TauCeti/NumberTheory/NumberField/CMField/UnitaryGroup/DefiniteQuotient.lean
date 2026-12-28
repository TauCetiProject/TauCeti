/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Growth
public import TauCeti.Topology.Algebra.Group.FiniteType
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.Definite
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MahlerCriterion
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Compactness of definite quotients and finiteness of classes

Let `E` be a CM field, `V = (J, x)` a hermitian space with an adelic frame of signs `s`,
`G(s) = G_∞(s) × G_f` the adelic unitary group, `Γ_V` the rational points of `V` in `G(s)`
and `Γ_{V,f}` their image in `G_f`. When all signs `s i` are equal (in particular for the
positive definite signs `(1, …, 1)`), this file proves that `Γ_V \ G(s)` and `Γ_{V,f} \ G_f` are
compact, that every automorphic function on `V` decays rapidly, and that `(Γ_{V,f}, K)` has finite
type for every compact open subgroup `K` of `G_f`: there are finitely many classes `Γ_{V,f} g K`,
each with a finite stabiliser.

The argument combines Mahler's criterion
(`TauCeti.FramedHermitianSpace.exists_isCompact_setOf_height_le_subset_rationalPoints_mul`) with
the fact that the height of a space whose signs are all equal is identically one
(`TauCeti.FramedHermitianSpace.height_eq_one_of_forall_eq`). More generally, whenever `Γ_V` is
cocompact in `G(s)`, every automorphic function decays rapidly
(`TauCeti.FramedHermitianSpace.IsAutomorphicFunction.hasRapidDecay_of_isCompact_rationalPoints_mul_eq_univ`).

## Main results

* `TauCeti.FramedHermitianSpace.exists_isCompact_rationalPoints_mul_eq_univ_of_forall_eq` and
  `TauCeti.FramedHermitianSpace.exists_isCompact_finiteRationalPoints_mul_eq_univ_of_forall_eq`:
  when all signs are equal, some compact set has `Γ_V`-translates covering `G(s)`, and
  `Γ_{V,f}`-translates covering `G_f`.
* `TauCeti.FramedHermitianSpace.compactSpace_quotient_rationalPoints_of_forall_eq` and
  `TauCeti.FramedHermitianSpace.compactSpace_quotient_finiteRationalPoints_of_forall_eq`: the coset
  spaces are compact.
* `TauCeti.FramedHermitianSpace.IsAutomorphicFunction.hasRapidDecay_of_isCompact_rationalPoints_mul_eq_univ`
  and `TauCeti.FramedHermitianSpace.IsAutomorphicFunction.hasRapidDecay_of_forall_eq`: automorphic
  functions decay rapidly whenever `Γ_V` is cocompact, in particular when all signs are equal.
* `TauCeti.FramedHermitianSpace.hasFiniteType_finiteRationalPoints_of_forall_eq`: `(Γ_{V,f}, K)`
  has finite type for every compact open `K`, in particular for every level.
* The specialisations for signs `(1, …, 1)` without the suffix `_of_forall_eq`, including
  `TauCeti.FramedHermitianSpace.IsAutomorphicFunction.hasRapidDecay_of_definite` and the
  `CompactSpace` instances.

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
https://github.com/lsernau/grh-lean). The decay of automorphic functions for cocompact rational
points and for spaces with equal signs follows `New.Space.isRapid_of_isCocompact` and
`New.Space.IsAutomorphic.mem_rapidFunctions` in `src/Lib/Adelic/AutomorphicForms/Basic.lean` of
the same repository (commit `bc0e48a9c6`).
-/

public section

open NumberField
open scoped Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-! ### Compactness of the definite quotients -/

/-- **Mahler's criterion for definite spaces.** For a space `V` whose signs are all equal there is
a compact set `C ⊆ G(s)` whose left translates by `Γ_V` cover `G(s)`. -/
theorem exists_isCompact_rationalPoints_mul_eq_univ_of_forall_eq {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (hs : ∀ i j, s i = s j) :
    ∃ C : Set (adelicUnitaryGroup E s), IsCompact C ∧
      (V.rationalPoints : Set (adelicUnitaryGroup E s)) * C = Set.univ := by
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, ∀ i, s i = u := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨1, fun i ↦ isEmptyElim i⟩
    · exact ⟨s i₀, fun i ↦ hs i i₀⟩
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_setOf_height_le_subset_rationalPoints_mul 1
  exact ⟨C, hC, Set.eq_univ_of_forall fun g ↦ hΓC (V.height_eq_one_of_forall_eq hu g).le⟩

/-- **Mahler's criterion for definite spaces of signs `(1, …, 1)`.** There is a compact set
`C ⊆ G` whose left translates by `Γ_V` cover `G`. -/
theorem exists_isCompact_rationalPoints_mul_eq_univ (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ C : Set (adelicUnitaryGroup E (1 : ι → ℤˣ)), IsCompact C ∧
      (V.rationalPoints : Set (adelicUnitaryGroup E (1 : ι → ℤˣ))) * C = Set.univ :=
  V.exists_isCompact_rationalPoints_mul_eq_univ_of_forall_eq fun _ _ ↦ rfl

/-- **Automorphic functions decay rapidly when `Γ_V` is cocompact**: if `Γ_V * C = G(s)` for a
compact set `C`, every continuous left `Γ_V`-invariant function `F` on `G(s)` has rapid decay. -/
theorem IsAutomorphicFunction.hasRapidDecay_of_isCompact_rationalPoints_mul_eq_univ
    {s : ι → ℤˣ} {V : FramedHermitianSpace E s} {X : Type*} [SeminormedAddCommGroup X]
    {F : adelicUnitaryGroup E s → X} (hF : V.IsAutomorphicFunction F)
    {C : Set (adelicUnitaryGroup E s)} (hC : IsCompact C)
    (hΓC : (V.rationalPoints : Set (adelicUnitaryGroup E s)) * C = Set.univ) :
    V.HasRapidDecay F := by
  refine V.hasRapidDecay_iff.2 fun B ↦ ?_
  -- `F` and the height are left invariant under `Γ_V` and bounded on `C`.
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

/-- **Automorphic functions on a definite space decay rapidly**: when all signs of `V` are equal,
every continuous function on `G(s)` that is left invariant under `Γ_V` has rapid decay. -/
theorem IsAutomorphicFunction.hasRapidDecay_of_forall_eq {s : ι → ℤˣ}
    {V : FramedHermitianSpace E s} {X : Type*} [SeminormedAddCommGroup X]
    {F : adelicUnitaryGroup E s → X} (hF : V.IsAutomorphicFunction F) (hs : ∀ i j, s i = s j) :
    V.HasRapidDecay F := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ_of_forall_eq hs
  exact hF.hasRapidDecay_of_isCompact_rationalPoints_mul_eq_univ hC hΓC

/-- **Automorphic functions on a definite space of signs `(1, …, 1)` decay rapidly**: a continuous
function on `G` that is left invariant under `Γ_V` has rapid decay. -/
theorem IsAutomorphicFunction.hasRapidDecay_of_definite {V : FramedHermitianSpace E (1 : ι → ℤˣ)}
    {X : Type*} [SeminormedAddCommGroup X] {F : adelicUnitaryGroup E (1 : ι → ℤˣ) → X}
    (hF : V.IsAutomorphicFunction F) : V.HasRapidDecay F :=
  hF.hasRapidDecay_of_forall_eq fun _ _ ↦ rfl

/-- **Mahler's criterion for definite spaces, finite part.** For a space `V` whose signs are all
equal there is a compact set `C ⊆ G_f` whose left translates by `Γ_{V,f}` cover `G_f`. -/
theorem exists_isCompact_finiteRationalPoints_mul_eq_univ_of_forall_eq {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (hs : ∀ i j, s i = s j) :
    ∃ C : Set (finiteAdelicUnitaryGroup E ι), IsCompact C ∧
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) * C = Set.univ := by
  -- Take the image of the compact set of the full group.
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ_of_forall_eq hs
  refine ⟨adelicUnitaryGroup.finitePart E s '' C,
    hC.image (adelicUnitaryGroup.continuous_finitePart s), Set.eq_univ_of_forall fun h ↦ ?_⟩
  obtain ⟨γ, hγ, c, hc, hγc⟩ := hΓC.ge (Set.mem_univ (adelicUnitaryGroup.ofFinite E s h))
  rw [finiteRationalPoints_eq_map]
  refine ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨c, hc, rfl⟩, ?_⟩
  beta_reduce at hγc ⊢
  rw [← map_mul, hγc]
  exact adelicUnitaryGroup.finitePart_ofFinite h

/-- **Mahler's criterion for definite spaces of signs `(1, …, 1)`, finite part.** There is a
compact set `C ⊆ G_f` whose left translates by `Γ_{V,f}` cover `G_f`. -/
theorem exists_isCompact_finiteRationalPoints_mul_eq_univ
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ C : Set (finiteAdelicUnitaryGroup E ι), IsCompact C ∧
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) * C = Set.univ :=
  V.exists_isCompact_finiteRationalPoints_mul_eq_univ_of_forall_eq fun _ _ ↦ rfl

/-- **Compactness of the definite quotient.** For a space `V` whose signs are all equal, the coset
space `G(s) ⧸ Γ_V` is compact. -/
theorem compactSpace_quotient_rationalPoints_of_forall_eq {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (hs : ∀ i j, s i = s j) :
    CompactSpace (adelicUnitaryGroup E s ⧸ V.rationalPoints) := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ_of_forall_eq hs
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ hC.inv ?_
  simpa only [_root_.mul_inv_rev, inv_coe_set, Set.inv_univ] using congrArg (·⁻¹) hΓC

/-- **Compactness of the definite quotient.** For a space `V` of signs `(1, …, 1)`, the coset space
`G ⧸ Γ_V` is compact. -/
instance compactSpace_quotient_rationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    CompactSpace (adelicUnitaryGroup E (1 : ι → ℤˣ) ⧸ V.rationalPoints) :=
  V.compactSpace_quotient_rationalPoints_of_forall_eq fun _ _ ↦ rfl

/-- **Compactness of the finite definite quotient.** For a space `V` whose signs are all equal,
the coset space `G_f ⧸ Γ_{V,f}` is compact. -/
theorem compactSpace_quotient_finiteRationalPoints_of_forall_eq {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (hs : ∀ i j, s i = s j) :
    CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_finiteRationalPoints_mul_eq_univ_of_forall_eq hs
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ hC.inv ?_
  simpa only [_root_.mul_inv_rev, inv_coe_set, Set.inv_univ] using congrArg (·⁻¹) hΓC

/-- **Compactness of the finite definite quotient.** For a space `V` of signs `(1, …, 1)`, the
coset space `G_f ⧸ Γ_{V,f}` is compact. -/
instance compactSpace_quotient_finiteRationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) :=
  V.compactSpace_quotient_finiteRationalPoints_of_forall_eq fun _ _ ↦ rfl

/-- **Finiteness of classes for definite spaces.** For a space `V` whose signs are all equal and a
compact open subgroup `K` of `G_f`, the pair `(Γ_{V,f}, K)` has finite type: there are finitely
many classes `Γ_{V,f} g K`, and every stabiliser `Γ_{V,f} ∩ g K g⁻¹` is finite. -/
theorem hasFiniteType_finiteRationalPoints_of_forall_eq {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (hs : ∀ i j, s i = s j)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK_open : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hK_compact : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) :
    HasFiniteType V.finiteRationalPoints K := by
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, ∀ i, s i = u := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨1, fun i ↦ isEmptyElim i⟩
    · exact ⟨s i₀, fun i ↦ hs i i₀⟩
  have : CompactSpace (infiniteAdelicUnitaryGroup E s) :=
    isCompact_iff_compactSpace.mp (isCompact_infiniteAdelicUnitaryGroup_of_forall_eq E u hu)
  have : CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) :=
    V.compactSpace_quotient_finiteRationalPoints_of_forall_eq hs
  exact V.finiteRationalPoints.hasFiniteType_of_compactSpace_quotient K hK_open hK_compact

/-- **Finiteness of classes for definite spaces.** For a space `V` of signs `(1, …, 1)` and a
compact open subgroup `K` of `G_f`, the pair `(Γ_{V,f}, K)` has finite type: there are finitely
many classes `Γ_{V,f} g K`, and every stabiliser `Γ_{V,f} ∩ g K g⁻¹` is finite. -/
theorem hasFiniteType_finiteRationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK_open : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hK_compact : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) :
    HasFiniteType V.finiteRationalPoints K :=
  V.hasFiniteType_finiteRationalPoints_of_forall_eq (fun _ _ ↦ rfl) hK_open hK_compact

end TauCeti.FramedHermitianSpace

namespace TauCeti.IsUnitaryLevel

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- For a space `V` whose signs are all equal and a level `K`, the pair `(Γ_{V,f}, K)` has finite
type. -/
theorem hasFiniteType_finiteRationalPoints_of_forall_eq {s : ι → ℤˣ}
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : IsUnitaryLevel K)
    (V : FramedHermitianSpace E s) (hs : ∀ i j, s i = s j) :
    HasFiniteType V.finiteRationalPoints K :=
  V.hasFiniteType_finiteRationalPoints_of_forall_eq hs hK.isOpen hK.isCompact

/-- For a space `V` of signs `(1, …, 1)` and a level `K`, the pair `(Γ_{V,f}, K)` has finite
type. -/
theorem hasFiniteType_finiteRationalPoints {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsUnitaryLevel K) (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    HasFiniteType V.finiteRationalPoints K :=
  hK.hasFiniteType_finiteRationalPoints_of_forall_eq V fun _ _ ↦ rfl

/-- `TauCeti.IsUnitaryLevel.hasFiniteType_finiteRationalPoints_of_forall_eq`, with the group of
finite rational points written as the range of the finite rational embedding. -/
theorem hasFiniteType_range_finiteRationalEmbedding_of_forall_eq {s : ι → ℤˣ}
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : IsUnitaryLevel K)
    (V : FramedHermitianSpace E s) (hs : ∀ i j, s i = s j) :
    HasFiniteType V.finiteRationalEmbedding.range K := by
  rw [← V.finiteRationalPoints_def]
  exact hK.hasFiniteType_finiteRationalPoints_of_forall_eq V hs

/-- `TauCeti.IsUnitaryLevel.hasFiniteType_finiteRationalPoints`, with the group of finite rational
points written as the range of the finite rational embedding. -/
theorem hasFiniteType_range_finiteRationalEmbedding {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsUnitaryLevel K) (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    HasFiniteType V.finiteRationalEmbedding.range K :=
  hK.hasFiniteType_range_finiteRationalEmbedding_of_forall_eq V fun _ _ ↦ rfl

end TauCeti.IsUnitaryLevel
