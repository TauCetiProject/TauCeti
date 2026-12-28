/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh
public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.FiniteLevel

import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Cohomology
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Comparison
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Single

/-!
# Pseudo-coherence and coherent cohomology on locally Noetherian schemes

Let `X` be a locally Noetherian scheme. An object of the derived category `D(𝒪_X)` with
quasi-coherent cohomology is `m`-pseudo-coherent exactly when it is locally cohomologically bounded
above and its cohomology sheaves in degrees `≥ m` are coherent. Hence the pseudo-coherent objects
are the locally bounded above objects of `D_Coh(𝒪_X)`
(`TauCeti.AlgebraicGeometry.Coherent.DCoh`), and if `X` is Noetherian they are the bounded above
ones. As on a locally Noetherian scheme coherent sheaves are the finitely presented ones, coherence
is stated as finite presentation.

For the direct implication, the terms of a strictly perfect complex are finitely presented, so its
cohomology sheaves are too, and those of an `m`-pseudo-coherent object in degrees `≥ m` are locally
quotients of them. Conversely a coherent sheaf on a locally Noetherian scheme is pseudo-coherent,
and an object which is bounded above is built from its cohomology sheaves
(`AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE_of_isLE_of_homology`).

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFiniteType_homology_of_isPseudoCoherentGE_of_le`: the
  cohomology sheaves of an `m`-pseudo-coherent object in all degrees `≥ m` are of finite type.
* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentGE_iff_of_isLocallyNoetherian`: the
  description of `m`-pseudo-coherence.
* `TauCeti.AlgebraicGeometry.PseudoCoherence.isPseudoCoherentComplex_iff_of_isLocallyNoetherian`
  and `TauCeti.AlgebraicGeometry.PseudoCoherence.isPseudoCoherentComplex_iff_of_isNoetherian`: the
  descriptions of pseudo-coherence.

## References

* [The Stacks Project, Lemma 36.10.3](https://stacks.math.columbia.edu/tag/08E8), for Noetherian
  schemes.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.PseudoCoherence
open TauCeti.AlgebraicGeometry.Coherent

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]

/-- On a locally Noetherian scheme, the cohomology sheaves of an `m`-pseudo-coherent object are of
finite type in every degree `≥ m`, without any assumption on the higher cohomology sheaves. -/
theorem isFiniteType_homology_of_isPseudoCoherentGE_of_le {m : ℤ} {E : DerivedCategory X.Modules}
    (hE : isPseudoCoherentGE X m E) {i : ℤ} (hi : m ≤ i) :
    ((homologyFunctor _ i).obj E).IsFiniteType := by
  choose U hx P hP f hf using (isPseudoCoherentGE_iff m E).1 hE
  refine isFiniteType_of_isFiniteType_restrict _ U
    (eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩) fun x ↦ ?_
  let := HasDerivedCategory.standard (U x).toScheme.Modules
  -- The terms of `P x` are finitely presented, hence so is its cohomology.
  have : ((homologyFunctor _ i).obj (Q.obj (P x))).IsFinitePresentation :=
    (homologyIn_iff _).1 (homologyIn_Q_obj (P := isFinitePresentation (U x)) fun n ↦
      (((isStrictlyPerfect_iff (P x)).1 (hP x)).2 n).2) i
  have : Epi ((homologyFunctor _ i).map (f x)) :=
    ((homologyEpiIsoAbove_iff (f x)).1 (homologyEpiIsoAbove_monotone hi _ (hf x))).1
  exact isFiniteType_restrict_homology_of_epi (f x) i

/-- On a locally Noetherian scheme, an object which is cohomologically bounded above and whose
cohomology sheaves in degrees `≥ m` are coherent is `m`-pseudo-coherent. -/
theorem isPseudoCoherentGE_of_isLE_of_isFinitePresentation_homology {m : ℤ}
    {E : DerivedCategory X.Modules} (b : ℤ) [E.IsLE b]
    (h : ∀ i, m ≤ i → ((homologyFunctor _ i).obj E).IsFinitePresentation) :
    isPseudoCoherentGE X m E :=
  isPseudoCoherentGE_of_isLE_of_homology b fun i hi ↦
    ((isPseudoCoherentComplex_singleFunctor_obj_iff _ i).2
      ((isPseudoCoherent_iff_isFinitePresentation _).2 (h i hi))).isPseudoCoherentGE m

/-- **`m`-pseudo-coherence on a locally Noetherian scheme** (Stacks, Lemma 36.10.3, Tag 08E8). An
object with quasi-coherent cohomology is `m`-pseudo-coherent exactly when its cohomology sheaves in
degrees `≥ m` are coherent and it is locally cohomologically bounded above. -/
theorem isPseudoCoherentGE_iff_of_isLocallyNoetherian {m : ℤ} {E : DerivedCategory X.Modules}
    (hE : DQCoh X E) : isPseudoCoherentGE X m E ↔
      (∀ i, m ≤ i → ((homologyFunctor _ i).obj E).IsFinitePresentation) ∧
        ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
          letI := HasDerivedCategory.standard U.toScheme.Modules
          ∃ b : ℤ, (U.ι.derivedRestrict.obj E).IsLE b := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, exists_isLE_derivedRestrict_of_isPseudoCoherentGE h⟩,
    fun ⟨hcoh, hb⟩ ↦ ?_⟩
  · have := DQCoh.mem_iff.1 hE i
    exact (isPseudoCoherent_iff_isFinitePresentation _).1 ((isPseudoCoherent_iff_isFiniteType _).2
      (isFiniteType_homology_of_isPseudoCoherentGE_of_le h hi))
  · choose U hxU b hb using hb
    let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
    refine (isPseudoCoherentGE_iff_of_isOpenCover (U := U) (.mk (eq_top_iff.2 fun x _ ↦
      TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩)) m E).2 fun x ↦ ?_
    have := hb x
    refine isPseudoCoherentGE_of_isLE_of_isFinitePresentation_homology (b x) fun i hi ↦ ?_
    have := hcoh i hi
    exact (isFinitePresentation (U x)).prop_of_iso
      (((restrictFunctor (U x).ι).mapDerivedCategoryCompHomologyFunctorIso i).app E).symm
      (isFinitePresentation_restrict (U x).ι ((homologyFunctor _ i).obj E))

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.PseudoCoherence

open _root_.AlgebraicGeometry Scheme.Modules Coherent

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {E : DerivedCategory X.Modules}

/-- On a locally Noetherian scheme, the pseudo-coherent objects of `D(𝒪_X)` are those with coherent
cohomology sheaves that are locally cohomologically bounded above. -/
theorem isPseudoCoherentComplex_iff_of_isLocallyNoetherian [IsLocallyNoetherian X] :
    IsPseudoCoherentComplex E ↔ DCoh X E ∧ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      ∃ b : ℤ, (U.ι.derivedRestrict.obj E).IsLE b := by
  refine ⟨fun h ↦ ⟨DCoh.mem_iff.2 fun i ↦ ?_, exists_isLE_derivedRestrict_of_isPseudoCoherentGE
    (h.isPseudoCoherentGE 0)⟩, fun ⟨hE, hb⟩ ↦ ?_⟩
  · exact ((isPseudoCoherentGE_iff_of_isLocallyNoetherian (DQCoh.of_isPseudoCoherentComplex h)).1
      (h.isPseudoCoherentGE i)).1 i le_rfl
  · exact isPseudoCoherentComplex_iff_forall_isPseudoCoherentGE.2 fun m ↦
      (isPseudoCoherentGE_iff_of_isLocallyNoetherian (DCoh.le_DQCoh X _ hE)).2
        ⟨fun i _ ↦ DCoh.mem_iff.1 hE i, hb⟩

/-- **Pseudo-coherence on a Noetherian scheme** (Stacks, Lemma 36.10.3, Tag 08E8). The
pseudo-coherent objects of `D(𝒪_X)` are the cohomologically bounded above objects with coherent
cohomology sheaves, that is, those of `D⁻_Coh(𝒪_X)`. -/
theorem isPseudoCoherentComplex_iff_of_isNoetherian [IsNoetherian X] :
    IsPseudoCoherentComplex E ↔ DCoh X E ∧ ∃ b : ℤ, E.IsLE b := by
  rw [isPseudoCoherentComplex_iff_of_isLocallyNoetherian,
    exists_isLE_derivedCategory_iff_forall_exists_derivedRestrict]

end TauCeti.AlgebraicGeometry.PseudoCoherence
