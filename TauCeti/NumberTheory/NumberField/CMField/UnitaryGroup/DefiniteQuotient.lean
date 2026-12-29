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
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.RapidDecay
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
(`TauCeti.FramedHermitianSpace.height_eq_one_of_forall_eq`), and deduces rapid decay from
cocompactness
(`TauCeti.FramedHermitianSpace.IsAutomorphicFunction.hasRapidDecay_of_isCompact_rationalPoints_mul_eq_univ`).

## Main results

* `TauCeti.FramedHermitianSpace.exists_isCompact_rationalPoints_mul_eq_univ_of_forall_eq` and
  `TauCeti.FramedHermitianSpace.exists_isCompact_finiteRationalPoints_mul_eq_univ_of_forall_eq`:
  when all signs are equal, some compact set has `Γ_V`-translates covering `G(s)`, and
  `Γ_{V,f}`-translates covering `G_f`.
* `TauCeti.FramedHermitianSpace.compactSpace_quotient_rationalPoints_of_forall_eq` and
  `TauCeti.FramedHermitianSpace.compactSpace_quotient_finiteRationalPoints_of_forall_eq`: the coset
  spaces are compact.
* `TauCeti.FramedHermitianSpace.IsAutomorphicFunction.hasRapidDecay_of_forall_eq`: automorphic
  functions decay rapidly when all signs are equal.
* `TauCeti.FramedHermitianSpace.hasFiniteType_finiteRationalPoints_of_forall_eq`: `(Γ_{V,f}, K)`
  has finite type for every compact open `K`, in particular for every level.
* The specialisations for signs `(1, …, 1)` used downstream, including the `CompactSpace` instances
  and `TauCeti.IsUnitaryLevel.hasFiniteType_finiteRationalPoints`.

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
https://github.com/lsernau/grh-lean). The decay of automorphic functions for spaces with equal signs
follows `New.Space.IsAutomorphic.mem_rapidFunctions` in `src/Lib/Adelic/AutomorphicForms/Basic.lean`
of the same repository (commit `bc0e48a9c6`).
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
  obtain ⟨u, hu⟩ := (Function.isConst_iff_exists_forall_eq (f := s)).mp hs
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_setOf_height_le_subset_rationalPoints_mul 1
  exact ⟨C, hC, Set.eq_univ_of_forall fun g ↦ hΓC (V.height_eq_one_of_forall_eq hu g).le⟩

/-- **Mahler's criterion for definite spaces of signs `(1, …, 1)`.** There is a compact set
`C ⊆ G` whose left translates by `Γ_V` cover `G`. -/
theorem exists_isCompact_rationalPoints_mul_eq_univ (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ C : Set (adelicUnitaryGroup E (1 : ι → ℤˣ)), IsCompact C ∧
      (V.rationalPoints : Set (adelicUnitaryGroup E (1 : ι → ℤˣ))) * C = Set.univ :=
  V.exists_isCompact_rationalPoints_mul_eq_univ_of_forall_eq fun _ _ ↦ rfl

/-- **Automorphic functions on a definite space decay rapidly**: when all signs of `V` are equal,
every continuous function on `G(s)` that is left invariant under `Γ_V` has rapid decay. -/
theorem IsAutomorphicFunction.hasRapidDecay_of_forall_eq {s : ι → ℤˣ}
    {V : FramedHermitianSpace E s} {X : Type*} [SeminormedAddCommGroup X]
    {F : adelicUnitaryGroup E s → X} (hF : V.IsAutomorphicFunction F) (hs : ∀ i j, s i = s j) :
    V.HasRapidDecay F := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ_of_forall_eq hs
  exact hF.hasRapidDecay_of_isCompact_rationalPoints_mul_eq_univ hC hΓC

/-- **Mahler's criterion for definite spaces, finite part.** For a space `V` whose signs are all
equal there is a compact set `C ⊆ G_f` whose left translates by `Γ_{V,f}` cover `G_f`. -/
theorem exists_isCompact_finiteRationalPoints_mul_eq_univ_of_forall_eq {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (hs : ∀ i j, s i = s j) :
    ∃ C : Set (finiteAdelicUnitaryGroup E ι), IsCompact C ∧
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) * C = Set.univ := by
  -- Take the image of the compact set of the full group.
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ_of_forall_eq hs
  refine ⟨adelicUnitaryGroup.finitePart E s '' C,
    hC.image (adelicUnitaryGroup.continuous_finitePart s), ?_⟩
  rw [finiteRationalPoints_eq_map, Subgroup.coe_map, ← Set.image_mul, hΓC]
  exact Set.image_univ_of_surjective fun h ↦
    ⟨adelicUnitaryGroup.ofFinite E s h, adelicUnitaryGroup.finitePart_ofFinite h⟩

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
  obtain ⟨u, hu⟩ := (Function.isConst_iff_exists_forall_eq (f := s)).mp hs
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

/-- `TauCeti.IsUnitaryLevel.hasFiniteType_finiteRationalPoints`, with the group of finite rational
points written as the range of the finite rational embedding. -/
theorem hasFiniteType_range_finiteRationalEmbedding {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsUnitaryLevel K) (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    HasFiniteType V.finiteRationalEmbedding.range K := by
  rw [← V.finiteRationalPoints_def]
  exact hK.hasFiniteType_finiteRationalPoints V

end TauCeti.IsUnitaryLevel
