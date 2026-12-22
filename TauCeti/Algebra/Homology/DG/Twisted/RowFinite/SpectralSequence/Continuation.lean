/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Equivalence
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence
public import TauCeti.Algebra.Homology.ModuleCat.Subobject
public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Homotopy
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Naturality

/-!
# Row-finite continuation maps and the index spectral sequence

Let `ν` be a row-finite continuation cocycle from a one-sided row-finite twisting cocycle `mP` on
`(P, indP)` to a one-sided row-finite twisting cocycle `mQ` on `(Q, indQ)`, over arbitrary graded
sets of generators. Its coefficient continuation map `P →₀ M → Q →₀ M` sends the coefficient `α`
at `x` to the coefficients `α · ν x y` at the generators `y`. It therefore preserves the index
filtrations `F_p`, the finite-support vectors carried by generators of index at most `p`, as soon as
`ν x y = 0` whenever `indP x < indQ y`. This holds automatically when the algebra is concentrated
in cohomological degrees `≤ 0`, since `ν x y` has degree `indQ y - indP x`
(`RowFiniteContinuationCocycle.ν_eq_zero_of_lt_of_nonpos`); this is the situation of the cubical
chains on a loop space.

The continuation map is then a morphism of filtered complexes, and so induces a morphism of the
row-finite index spectral sequences (`RowFiniteTwistingCocycle.indexSpectralSequence`), compatibly
with the identity cocycle and with composition of continuation cocycles. This extends
`TauCeti.ContinuationCocycle.indexSpectralSequenceMap` from finite to arbitrary generator sets.

Continuation cocycles joined by a row-finite parametrized cocycle `η` give chain homotopic
continuation maps (`TauCeti.RowFiniteParametrizedCocycle.homotopy`). Over an algebra concentrated
in degrees `≤ 0` the entry `η.h x y`, of degree `indQ y - indP x - 1`, vanishes as soon as
`indP x + 1 < indQ y` (`TauCeti.RowFiniteParametrizedCocycle.h_eq_zero_of_add_one_lt_of_nonpos`),
so the homotopy raises the index filtration by at most one
(`TauCeti.RowFiniteParametrizedCocycle.isFiltered_homotopy`) and the two continuation cocycles
induce the same maps of index spectral sequences from the second page `E₂` on, page `3` in
Mathlib's numbering (`TauCeti.RowFiniteParametrizedCocycle.indexSpectralSequenceMap_hom_eq`). Hence
homologous cocycles (`TauCeti.RowFiniteHomologous`) have isomorphic index spectral sequences from
`E₂` on: the composites of the two continuation cocycles of a homology are joined to the identity
cocycles, so induce the identity on every page `r ≥ 3`
(`TauCeti.RowFiniteParametrizedCocycle.indexSpectralSequenceMap_comp_hom_eq_id`), and the
continuation cocycle of a homology induces an isomorphism on every page `r ≥ 3`, with inverse
induced by the continuation cocycle in the other direction
(`TauCeti.RowFiniteHomologous.isIso_indexSpectralSequenceMap_hom`). On the first page they may
differ, since the first page is a sum over the generators.

## Main definitions

* `TauCeti.RowFiniteContinuationCocycle.indexFiltrationMap`: the morphism of filtered complexes
  induced by a row-finite continuation cocycle.
* `TauCeti.RowFiniteContinuationCocycle.indexSpectralSequenceMap`: the induced morphism of index
  spectral sequences.

## Main results

* `TauCeti.RowFiniteContinuationCocycle.indexSpectralSequenceMap_refl`,
  `TauCeti.RowFiniteContinuationCocycle.indexSpectralSequenceMap_comp`: functoriality.
* `TauCeti.RowFiniteParametrizedCocycle.isFiltered_homotopy`: the homotopy of a parametrized
  cocycle without entries raising the index by more than one raises the index filtration by at most
  one.
* `TauCeti.RowFiniteParametrizedCocycle.indexSpectralSequenceMap_hom_eq`: continuation cocycles
  joined by such a parametrized cocycle induce the same morphisms on the pages `r ≥ 3`.
* `TauCeti.RowFiniteParametrizedCocycle.indexSpectralSequenceMap_comp_hom_eq_id`: over an algebra
  concentrated in degrees `≤ 0`, a composite of continuation cocycles joined to an identity cocycle
  induces the identity on the pages `r ≥ 3`.
* `TauCeti.RowFiniteHomologous.isIso_indexSpectralSequenceMap_hom`: over an algebra concentrated in
  degrees `≤ 0`, homologous cocycles have isomorphic index spectral sequences from `E₂` on.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definitions 1.10 and 3.38.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 and Section 4.2.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uM uP

namespace RowFiniteContinuationCocycle

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 d}
  {P Q S : Type uP} {indP : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}
  {mP : RowFiniteTwistingCocycle 𝒜 d P indP} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
  {mS : RowFiniteTwistingCocycle 𝒜 d S indS}

variable {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule hA ℳ dM) (hmP : ∀ x y, indP x ≤ indP y → mP.m x y = 0)
  (hmQ : ∀ x y, indQ x ≤ indQ y → mQ.m x y = 0) (hmS : ∀ x y, indS x ≤ indS y → mS.m x y = 0)

/-- A row-finite continuation cocycle with no entries strictly increasing the index sends each
stage of the index filtration into the corresponding stage. -/
theorem factors_indexSubobject (ν : RowFiniteContinuationCocycle mP mQ)
    (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0) (p : ℤ) :
    (mQ.indexSubobject hM hmQ p).Factors
      ((mP.indexSubobject hM hmP p).arrow ≫ ν.continuationHom hM) := by
  refine Subobject.factors_of_forall_mem_range _ _ fun n x ↦ ?_
  rw [mQ.mem_range_indexSubobject_arrow_f_iff hM hmQ, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, continuationHom_f_apply]
  refine (mem_rowFiniteIndexFiltration_iff indQ).1
    (ν.coefficientMap_mem_rowFiniteIndexFiltration hν
      ((mem_rowFiniteIndexFiltration_iff indP).2 ?_))
  exact (mP.mem_range_indexSubobject_arrow_f_iff hM hmP p n _).1 ⟨x, rfl⟩

/-- **The morphism of filtered complexes of a row-finite continuation cocycle** with no entries
strictly increasing the index: the coefficient continuation map, as a morphism between the
functors of the index filtrations. -/
noncomputable def indexFiltrationMap (ν : RowFiniteContinuationCocycle mP mQ)
    (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0) :
    mP.indexFiltrationFunctor hM hmP ⟶ mQ.indexFiltrationFunctor hM hmQ :=
  CochainComplex.filtrationFunctorMap _ _ (ν.continuationHom hM)
    (ν.factors_indexSubobject hM hmP hmQ hν)

/-- `indexFiltrationMap` is the morphism of filtration functors induced by the continuation map. -/
theorem indexFiltrationMap_eq (ν : RowFiniteContinuationCocycle mP mQ)
    (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0) :
    ν.indexFiltrationMap hM hmP hmQ hν = CochainComplex.filtrationFunctorMap _ _
      (ν.continuationHom hM) (ν.factors_indexSubobject hM hmP hmQ hν) :=
  (rfl)

/-- The components of `indexFiltrationMap` are restrictions of the continuation map. -/
@[reassoc (attr := simp)]
theorem indexFiltrationMap_app_comp (ν : RowFiniteContinuationCocycle mP mQ)
    (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0) (a : EInt) :
    (ν.indexFiltrationMap hM hmP hmQ hν).app a ≫
        (CochainComplex.filtrationFunctorObjIso _ _ a).hom ≫
          (CochainComplex.filtrationEInt (mQ.indexSubobject hM hmQ) a).arrow =
      (CochainComplex.filtrationFunctorObjIso _ _ a).hom ≫
        (CochainComplex.filtrationEInt (mP.indexSubobject hM hmP) a).arrow ≫
          ν.continuationHom hM :=
  CochainComplex.filtrationFunctorMap_app_comp _ _ a

/-- The identity continuation cocycle induces the identity of the filtered complex. -/
@[simp]
theorem indexFiltrationMap_refl (hν : ∀ x y, indP x < indP y → (refl mP hA).ν x y = 0) :
    (refl mP hA).indexFiltrationMap hM hmP hmP hν = 𝟙 _ := by
  rw [indexFiltrationMap, CochainComplex.filtrationFunctorMap_congr (continuationHom_refl hM),
    CochainComplex.filtrationFunctorMap_id]

/-- A composite of row-finite continuation cocycles induces the composite of the morphisms of
filtered complexes. -/
@[simp]
theorem indexFiltrationMap_comp (ν : RowFiniteContinuationCocycle mP mQ)
    (μ : RowFiniteContinuationCocycle mQ mS) (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0)
    (hμ : ∀ x y, indQ x < indS y → μ.ν x y = 0)
    (hνμ : ∀ x y, indP x < indS y → (ν.comp μ hA).ν x y = 0) :
    (ν.comp μ hA).indexFiltrationMap hM hmP hmS hνμ =
      ν.indexFiltrationMap hM hmP hmQ hν ≫ μ.indexFiltrationMap hM hmQ hmS hμ := by
  rw [indexFiltrationMap, CochainComplex.filtrationFunctorMap_congr (continuationHom_comp ν μ hM),
    CochainComplex.filtrationFunctorMap_comp _ _ (ν.factors_indexSubobject hM hmP hmQ hν)
      (μ.factors_indexSubobject hM hmQ hmS hμ)]
  rfl

/-- **The morphism of index spectral sequences of a row-finite continuation cocycle** with no
entries strictly increasing the index: the morphism of spectral sequences induced by its morphism
of filtered complexes. -/
noncomputable def indexSpectralSequenceMap (ν : RowFiniteContinuationCocycle mP mQ)
    (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0) :
    mP.indexSpectralSequence hM hmP ⟶ mQ.indexSpectralSequence hM hmQ :=
  Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
    (CochainComplex.spectralObjectMap (ν.indexFiltrationMap hM hmP hmQ hν))

/-- `indexSpectralSequenceMap` is the morphism of spectral sequences of `indexFiltrationMap`. -/
theorem indexSpectralSequenceMap_eq (ν : RowFiniteContinuationCocycle mP mQ)
    (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0) :
    ν.indexSpectralSequenceMap hM hmP hmQ hν =
      Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
        (CochainComplex.spectralObjectMap (ν.indexFiltrationMap hM hmP hmQ hν)) :=
  (rfl)

/-- The identity continuation cocycle induces the identity of the index spectral sequence. -/
@[simp]
theorem indexSpectralSequenceMap_refl (hν : ∀ x y, indP x < indP y → (refl mP hA).ν x y = 0) :
    (refl mP hA).indexSpectralSequenceMap hM hmP hmP hν = 𝟙 _ := by
  rw [indexSpectralSequenceMap_eq, indexFiltrationMap_refl, CochainComplex.spectralObjectMap_id,
    Abelian.SpectralObject.spectralSequenceMap_id]

/-- A composite of row-finite continuation cocycles induces the composite of the morphisms of
index spectral sequences. -/
@[simp]
theorem indexSpectralSequenceMap_comp (ν : RowFiniteContinuationCocycle mP mQ)
    (μ : RowFiniteContinuationCocycle mQ mS) (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0)
    (hμ : ∀ x y, indQ x < indS y → μ.ν x y = 0)
    (hνμ : ∀ x y, indP x < indS y → (ν.comp μ hA).ν x y = 0) :
    (ν.comp μ hA).indexSpectralSequenceMap hM hmP hmS hνμ =
      ν.indexSpectralSequenceMap hM hmP hmQ hν ≫ μ.indexSpectralSequenceMap hM hmQ hmS hμ := by
  rw [indexSpectralSequenceMap_eq, indexFiltrationMap_comp hM hmP hmQ hmS ν μ hν hμ,
    CochainComplex.spectralObjectMap_comp, Abelian.SpectralObject.spectralSequenceMap_comp]
  rfl

end RowFiniteContinuationCocycle

namespace RowFiniteParametrizedCocycle

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 d}
  {P Q : Type uP} {indP : P → ℤ} {indQ : Q → ℤ}
  {mP : RowFiniteTwistingCocycle 𝒜 d P indP} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule hA ℳ dM) (hmP : ∀ x y, indP x ≤ indP y → mP.m x y = 0)
  (hmQ : ∀ x y, indQ x ≤ indQ y → mQ.m x y = 0)
  {ν₀ ν₁ : RowFiniteContinuationCocycle mP mQ}

/-- **The homotopy of a row-finite parametrized cocycle raises the index filtration by at most
one** when the parametrized cocycle has no entries raising the index by more than one: it sends
the stage `F_n` of the index filtration into the stage `F_(n + 1)`. -/
theorem isFiltered_homotopy (η : RowFiniteParametrizedCocycle ν₀ ν₁)
    (hη : ∀ x y, indP x + 1 < indQ y → η.h x y = 0) :
    (η.homotopy hM).IsFiltered (mP.indexSubobject hM hmP)
      fun n ↦ mQ.indexSubobject hM hmQ (n + 1) := by
  refine Homotopy.isFiltered_iff.2 fun n i j ↦ ?_
  by_cases hij : j + 1 = i
  · subst hij
    refine Subobject.exists_comp_arrow_f_eq_of_forall_mem_range _ _ fun x ↦ ?_
    rw [mQ.mem_range_indexSubobject_arrow_f_iff hM hmQ, ModuleCat.hom_comp, LinearMap.comp_apply,
      homotopy_hom_apply]
    exact (mem_rowFiniteIndexFiltration_iff _).1
      (η.coefficientHomotopy_mem_rowFiniteIndexFiltration hη
        ((mem_rowFiniteIndexFiltration_iff _).2
          ((mP.mem_range_indexSubobject_arrow_f_iff hM hmP n _ _).1 ⟨x, rfl⟩)))
  · exact ⟨0, by rw [(η.homotopy hM).zero i j hij, Limits.comp_zero, Limits.zero_comp]⟩

/-- **Homotopic row-finite continuation cocycles induce the same maps of index spectral sequences
from the second page on.** If the parametrized cocycle `η` joining `ν₀` to `ν₁` has no entries
raising the index by more than one, as over an algebra concentrated in degrees `≤ 0`
(`TauCeti.RowFiniteParametrizedCocycle.h_eq_zero_of_add_one_lt_of_nonpos`), then `ν₀` and `ν₁`
induce the same morphism on every page `r ≥ 3`, that is from `E₂` on. -/
theorem indexSpectralSequenceMap_hom_eq (η : RowFiniteParametrizedCocycle ν₀ ν₁)
    (hν₀ : ∀ x y, indP x < indQ y → ν₀.ν x y = 0) (hν₁ : ∀ x y, indP x < indQ y → ν₁.ν x y = 0)
    (hη : ∀ x y, indP x + 1 < indQ y → η.h x y = 0) (r : ℤ) (hr : 3 ≤ r) :
    (ν₀.indexSpectralSequenceMap hM hmP hmQ hν₀).hom r =
      (ν₁.indexSpectralSequenceMap hM hmP hmQ hν₁).hom r := by
  rw [RowFiniteContinuationCocycle.indexSpectralSequenceMap_eq,
    RowFiniteContinuationCocycle.indexSpectralSequenceMap_eq,
    RowFiniteContinuationCocycle.indexFiltrationMap,
    RowFiniteContinuationCocycle.indexFiltrationMap]
  exact (CochainComplex.spectralSequenceMap_filtrationFunctorMap_hom_eq_of_homotopy
    (η.homotopy hM) 1 (η.isFiltered_homotopy hM hmP hmQ hη) r (by lia) (by lia)).symm

/-- **A composite of continuation cocycles homotopic to the identity cocycle induces the identity
from `E₂` on.** Over an algebra concentrated in cohomological degrees `≤ 0`, if a
parametrized cocycle joins the identity cocycle of `mP` to the composite of `ν` from `mP` to `mQ`
with `ν'` back to `mP`, then the maps induced by `ν` and `ν'` compose to the identity on every
page `r ≥ 3`. -/
theorem indexSpectralSequenceMap_comp_hom_eq_id {ν : RowFiniteContinuationCocycle mP mQ}
    {ν' : RowFiniteContinuationCocycle mQ mP}
    (η : RowFiniteParametrizedCocycle (RowFiniteContinuationCocycle.refl mP hA) (ν.comp ν' hA))
    (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) (r : ℤ) (hr : 3 ≤ r) :
    (ν.indexSpectralSequenceMap hM hmP hmQ fun _ _ ↦ ν.ν_eq_zero_of_lt_of_nonpos h𝒜).hom r ≫
      (ν'.indexSpectralSequenceMap hM hmQ hmP fun _ _ ↦ ν'.ν_eq_zero_of_lt_of_nonpos h𝒜).hom r =
      𝟙 _ := by
  rw [← SpectralSequence.comp_hom _ _ r (by lia),
    ← RowFiniteContinuationCocycle.indexSpectralSequenceMap_comp hM hmP hmQ hmP _ _ _ _
      fun _ _ ↦ RowFiniteContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜,
    ← η.indexSpectralSequenceMap_hom_eq hM hmP hmP
      (fun _ _ ↦ RowFiniteContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜) _
      (fun _ _ ↦ η.h_eq_zero_of_add_one_lt_of_nonpos h𝒜) r hr,
    RowFiniteContinuationCocycle.indexSpectralSequenceMap_refl, SpectralSequence.id_hom]

end RowFiniteParametrizedCocycle

namespace RowFiniteHomologous

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 d}
  {P Q : Type uP} {indP : P → ℤ} {indQ : Q → ℤ}
  {mP : RowFiniteTwistingCocycle 𝒜 d P indP} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule hA ℳ dM) (hmP : ∀ x y, indP x ≤ indP y → mP.m x y = 0)
  (hmQ : ∀ x y, indQ x ≤ indQ y → mQ.m x y = 0)

/-- **Homologous cocycles have isomorphic index spectral sequences from `E₂` on.** Over an algebra
concentrated in cohomological degrees `≤ 0`, the continuation cocycle `ν` of a homology between
one-sided row-finite twisting cocycles induces an isomorphism of index spectral sequences on every
page `r ≥ 3`, that is from `E₂` on. On the first page `ν` need not induce an isomorphism. -/
theorem isIso_indexSpectralSequenceMap_hom (H : RowFiniteHomologous hA mP mQ)
    (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) (r : ℤ) (hr : 3 ≤ r) :
    IsIso ((H.ν.indexSpectralSequenceMap hM hmP hmQ
      fun _ _ ↦ H.ν.ν_eq_zero_of_lt_of_nonpos h𝒜).hom r) :=
  ⟨_, H.homP.indexSpectralSequenceMap_comp_hom_eq_id hM hmP hmQ h𝒜 r hr,
    H.homQ.indexSpectralSequenceMap_comp_hom_eq_id hM hmQ hmP h𝒜 r hr⟩

end RowFiniteHomologous

end TauCeti
