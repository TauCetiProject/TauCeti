/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RationalSingularity.Modification
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Cohomology.Length

import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.Data.Finset.Max
import TauCeti.AlgebraicGeometry.Cohomology.Leray.Linear
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Stalk
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Fiber.Dimension
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Trivial
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Contraction
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Dimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.RingTheory.Length

/-!
# Maximal first cohomology gives rational singularities

Let `A` be a normal Noetherian local domain of dimension two, and let `X → Spec A` be a
normal modification. If no further normal modification increases the length of `H¹(X, 𝒪_X)`,
then every local ring of `X` of dimension two
defines a rational singularity. Thus a bound on the first cohomology of normal modifications can
be used to reduce the resolution of surface singularities to that of rational singularities.
The second theorem chooses a maximizing normal modification from such a bound and proves that
all its local rings of dimension two define rational singularities.

The length is finite without a Nagata hypothesis. Along a further normal modification the Leray
edge map is injective; maximality makes it surjective. The five-term exact sequence then makes
`H⁰(X, R¹ q_* 𝒪)` vanish. For a modification changing only one closed point, this gives
`R¹ q_* 𝒪 = 0`, which is the local criterion for a rational singularity.

## References

* [The Stacks Project, Lemma 54.8.5 (0B4P)](https://stacks.math.columbia.edu/tag/0B4P), the
  maximal-cohomology argument. A uniform length bound gives a maximizing normal modification;
  domination by normalized blowups is separate from the results here.
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.IsModification

/-- A normal modification with maximal first-cohomology length has rational singularities at
its points of dimension two. Maximality need only be tested on normal modifications that are
isomorphisms away from the point in question. No Nagata hypothesis on the local base is needed. -/
theorem isRationalSingularity_stalk_of_forall_length_cohomology_le {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    {X : Scheme.{u}} [IsNormalScheme X] [X.Over (Spec (.of A))]
    [IsModification (X ↘ Spec (.of A))] (hA : ringKrullDim A ≤ 2)
    {x : X} (hdim : ringKrullDim (X.presheaf.stalk x) = 2)
    (hmax : ∀ (Y : Scheme.{u}) [IsNormalScheme Y] (q : Y ⟶ X) [IsModification q],
      q.centre ⊆ {x} →
      let : Y.Over (Spec (.of A)) := ⟨q ≫ (X ↘ Spec (.of A))⟩
      Module.length A (Cohomology (InvertibleSheaf.trivial Y).obj 1) ≤
        Module.length A (Cohomology (InvertibleSheaf.trivial X).obj 1)) :
    IsRationalSingularity (X.presheaf.stalk x) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of A))
  have := Scheme.Birational.irreducibleSpace (IsModification.birational (X ↘ Spec (.of A)))
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  have hXA := (topologicalKrullDim_le (X ↘ Spec (.of A))).trans_eq
    (topologicalKrullDim_Spec (.of A))
  have hpos : 0 < ringKrullDim A := lt_of_lt_of_le (by
    rw [← ringKrullDim_stalk_eq_coheight, hdim]
    exact zero_lt_two) ((coheight_le_topologicalKrullDim x).trans hXA)
  have hx : IsClosed {x} :=
    isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight (n := 2) (hXA.trans hA)
      (Scheme.coheight_eq_of_ringKrullDim_stalk_eq hdim).ge
  have hfin := isFiniteLength_cohomology_of_ringKrullDim_le_two hA
    (InvertibleSheaf.trivial X).obj 0
  refine TauCeti.isRationalSingularity_stalk_of_forall_isZero_higherDirectImage hx hdim
    fun Y _ q _ hq ↦ ?_
  let : Y.Over (Spec (.of A)) := ⟨q ≫ (X ↘ Spec (.of A))⟩
  have : q.IsOver (Spec (.of A)) := ⟨rfl⟩
  have := isContraction q
  let e := q.trivialIsoPushforwardTrivial (fun _ ↦ inferInstance)
  let E := cohomologyBaseLinearEquivOfIso A e 1
  let L := q.lerayEdgeBaseLinear A (InvertibleSheaf.trivial Y).obj 1
  have hL : Function.Injective L := by
    simpa only [Function.Injective, L, Scheme.Hom.lerayEdgeBaseLinear_apply] using
      q.lerayEdge_one_injective (InvertibleSheaf.trivial Y).obj
  have hs : Function.Surjective L := TauCeti.surjective_of_injective_of_length_eq hL
    (E.length_eq.symm ▸ Module.length_ne_top_iff.mpr hfin)
    (le_antisymm (Module.length_le_of_injective L hL) ((hmax Y q (by
      have hd := q.disjoint_centre_iff.mpr hq
      simpa using Set.disjoint_compl_left_iff_subset.mp hd)).trans E.length_eq.le))
  have h0 : Subsingleton (Cohomology ((q.higherDirectImage 1).obj
      (InvertibleSheaf.trivial Y).obj) 0) := by
    apply subsingleton_of_forall_eq 0
    intro z
    have : Subsingleton (Cohomology ((pushforward q).obj
        (InvertibleSheaf.trivial Y).obj) 2) :=
      subsingleton_cohomology_of_topologicalKrullDim_fiber_closedPoint_lt_of_isProper A _
        ((topologicalKrullDim_fiber_closedPoint_lt (X ↘ Spec (.of A)) hpos).trans_le hA)
    obtain ⟨y, rfl⟩ := q.lerayFiveTermMap_surjective (InvertibleSheaf.trivial Y).obj z
    obtain ⟨w, rfl⟩ := hs y
    exact (q.exact_lerayEdge_one_lerayFiveTermMap _ _).mpr
      ⟨w, (q.lerayEdgeBaseLinear_apply A _ 1 w).symm⟩
  have : Subsingleton Γ((q.higherDirectImage 1).obj (InvertibleSheaf.trivial Y).obj, ⊤) :=
    (cohomologyZeroEquiv _).symm.injective.subsingleton
  exact q.isZero_higherDirectImage_succ_of_isAffineHom_morphismRestrict
    (InvertibleSheaf.trivial Y).obj 0 (U := ⟨{x}ᶜ, hx.isOpen_compl⟩) (y := x) (by simp)

/-- A uniform bound on first-cohomology lengths gives a normal modification whose local rings
of dimension two define rational singularities. This is the maximizing-modification step in
Stacks, Lemma 54.8.5; no choice of a normalized blowup sequence is asserted. -/
@[stacks 0B4P "the existence of a normal modification with rational singularities, assuming a
uniform cohomology-length bound; without the Nagata hypothesis"]
theorem exists_isModification_forall_isRationalSingularity_stalk_of_length_cohomology_le
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsIntegrallyClosed A] (hA : ringKrullDim A ≤ 2) (N : ℕ)
    (hbound : ∀ (X : Scheme.{u}) [X.Over (Spec (.of A))] [IsNormalScheme X]
      [IsModification (X ↘ Spec (.of A))],
      Module.length A (Cohomology (InvertibleSheaf.trivial X).obj 1) ≤ N) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of A))), IsNormalScheme X ∧
      IsModification (X ↘ Spec (.of A)) ∧
      ∀ x : X, ringKrullDim (X.presheaf.stalk x) = 2 →
        IsRationalSingularity (X.presheaf.stalk x) := by
  classical
  let s : Set ℕ := {n | ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of A))),
    IsNormalScheme X ∧ IsModification (X ↘ Spec (.of A)) ∧
      Module.length A (Cohomology (InvertibleSheaf.trivial X).obj 1) = n}
  have hs : s.Finite := (Set.finite_Iic N).subset fun n ⟨X, _, _, _, hn⟩ ↦ by
    exact_mod_cast hn ▸ hbound X
  have hne : s.Nonempty := by
    refine ⟨0, Spec (.of A), inferInstance, inferInstance, ?_, ?_⟩
    · infer_instance
    · have : Subsingleton (Cohomology (InvertibleSheaf.trivial (Spec (.of A))).obj 1) :=
        inferInstance
      simp
  obtain ⟨m, hm, hmax⟩ := hs.toFinset.exists_max_image id (by simpa using hne)
  obtain ⟨X, hXover, hXnormal, hXmod, hXm⟩ := hs.mem_toFinset.mp hm
  refine ⟨X, hXover, hXnormal, hXmod, fun x hx ↦
    isRationalSingularity_stalk_of_forall_length_cohomology_le hA hx ?_⟩
  intro Y _ q _ _
  let : Y.Over (Spec (.of A)) := ⟨q ≫ (X ↘ Spec (.of A))⟩
  have : IsModification (Y ↘ Spec (.of A)) := IsModification.comp q _
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top_iff.mpr
    (isFiniteLength_cohomology_of_ringKrullDim_le_two hA (InvertibleSheaf.trivial Y).obj 0))
  have hnmem : n ∈ s := ⟨Y, inferInstance, inferInstance, inferInstance, hn.symm⟩
  dsimp only
  calc
    _ = (n : ℕ∞) := hn.symm
    _ ≤ m := by exact_mod_cast hmax n (hs.mem_toFinset.mpr hnmem)
    _ = _ := hXm.symm

end TauCeti.AlgebraicGeometry.IsModification
