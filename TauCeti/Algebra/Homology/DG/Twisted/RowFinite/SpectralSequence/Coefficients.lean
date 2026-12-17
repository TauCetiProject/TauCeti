/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.QuasiIso
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Classical
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Continuation
import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.ZeroAction
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# The row-finite index spectral sequence is functorial in the DG coefficients

Let `m` be a one-sided row-finite twisting cocycle on an arbitrary graded set of generators
`(P, ind)` over a DG algebra `𝒜`, and let `ℳ ⊗ ⟨P⟩` be its twisted complex with coefficients in a
DG right module `ℳ`, the finite-support vectors `P →₀ M` with the twisted differential. Its index
filtration `F_p`, by the vectors carried by generators of index at most `p`, has the row-finite
index spectral sequence (`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequence`).

A morphism `f : ℳ → 𝒩` of DG right modules, applied to every coefficient, gives a morphism of
twisted complexes `ℳ ⊗ ⟨P⟩ → 𝒩 ⊗ ⟨P⟩`
(`TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplexMap`). It does not change the support
of a vector, so it preserves the index filtrations
(`TauCeti.RowFiniteTwistingCocycle.factors_indexSubobject_coefficientCochainComplexMap`), and
induces a morphism of filtered complexes
(`TauCeti.RowFiniteTwistingCocycle.indexFiltrationCoefficientMap`) and a morphism of index spectral
sequences (`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap`). These are
functorial in `f`, and they commute with the morphisms induced by row-finite continuation
cocycles, which act on the generators only (in the namespace `TauCeti`,
`RowFiniteContinuationCocycle.indexSpectralSequenceMap_comp_indexSpectralSequenceCoefficientMap`).

**A quasi-isomorphism of coefficients induces an isomorphism of index spectral sequences**, from
the first page on, when the generator indices are bounded below
(`TauCeti.RowFiniteTwistingCocycle.isIso_indexSpectralSequenceCoefficientMap`). The coefficient map
is then a quasi-isomorphism on every stage `F_p`
(`TauCeti.RowFiniteTwistingCocycle.quasiIso_indexFiltrationCoefficientMap_app`), by induction on
`p` from a stage below all indices, where both stages vanish. The graded piece `F_{p+1} / F_p` is
the complex of finite-support families of coefficients on the generators of index `p + 1`
(`TauCeti.RowFiniteTwistingCocycle.indexShortComplex_shortExact`), which is the twisted complex of
the zero cocycle on those generators. On it the coefficient map is a quasi-isomorphism
(`TauCeti.RowFiniteTwistingCocycle.quasiIso_coefficientCochainComplexMap`), and two out of three
for the short exact sequences `F_p → F_{p+1} → F_{p+1} / F_p` concludes. A morphism of filtered
complexes which is a quasi-isomorphism on every stage induces an isomorphism of spectral objects
(`CochainComplex.isIso_spectralObjectMap`), hence of spectral sequences.

This extends `TauCeti.TwistingCocycle.indexSpectralSequenceCoefficientMap` from finite to
arbitrary generator sets. The generators of a Brown model are the cells of a CW complex, of
nonnegative index, so for Brown's model the index spectral sequence with coefficients in a DG local
system is natural in the DG local system and depends on it only up to quasi-isomorphism. For a map
`p` with a transitive lifting function, for instance, transport from the chains on the fibre of the
Moore-path replacement of `p` to the chains on the fibre of `p` is a quasi-isomorphism of DG local
systems (`TauCeti.isQuasiIso_transportLocalSystemHom`), to which the isomorphism of index spectral
sequences applies.

**On the first two pages the morphism is the classical one.** On the summands of the first page
it is the map induced on cohomology by `f` restricted to `ℳ (n + p) → 𝒩 (n + p)`, as a morphism
of shifted module complexes (`TauCeti.shiftedModuleComplexMap`,
`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_hom_two_f_comp`). The map
`H^k(ℳ) → H^k(𝒩)` induced by `f` commutes with the action of `H⁰(A)`
(`TauCeti.DGRightModuleHom.cohomologyMap_cohomologyAction`), so applied to every value of a
family it is a morphism between the classical complexes on cohomology
(`TauCeti.RowFiniteTwistingCocycle.indexCohomologyComplexMap`), and under the identifications
`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceSecondPageXIsoCohomology` the morphism of
index spectral sequences on the second page is the map it induces on homology
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_hom_three_f_comp`). For
Brown's model this is the algebraic half of the naturality, in the DG local system `𝓕`, of the
identification of the second page with the homology of the base with coefficients in `H_*(𝓕)`.

## Main definitions

* `TauCeti.RowFiniteTwistingCocycle.indexFiltrationCoefficientMap`: the morphism of filtered
  complexes induced by a morphism of DG right modules.
* `TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap`: the induced morphism of
  index spectral sequences.
* `TauCeti.shiftedModuleComplexMap`: the morphism of shifted module complexes induced by a
  morphism of DG right modules.
* `TauCeti.RowFiniteTwistingCocycle.indexCohomologyComplexMap`: the induced morphism of classical
  complexes on cohomology.

## Main results

* `TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_id`,
  `TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_comp`: functoriality.
* `RowFiniteContinuationCocycle.indexSpectralSequenceMap_comp_indexSpectralSequenceCoefficientMap`
  in the namespace `TauCeti`: the morphisms induced by continuation cocycles and by coefficient
  morphisms commute.
* `TauCeti.RowFiniteTwistingCocycle.quasiIso_indexFiltrationCoefficientMap_app`: a
  quasi-isomorphism of coefficients restricts to quasi-isomorphisms of the stages of the index
  filtration.
* `TauCeti.RowFiniteTwistingCocycle.isIso_indexSpectralSequenceCoefficientMap`: a
  quasi-isomorphism of coefficients induces an isomorphism of index spectral sequences.
* `TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_hom_two_f_comp`: on the
  first page, the morphism of index spectral sequences is the direct sum of the maps induced on
  the cohomology of the shifted module complexes.
* `TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_hom_three_f_comp`: on the
  second page, it is the map induced on homology by `indexCohomologyComplexMap`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4.
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M N K : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup K] [Module R K] [Module Aᵐᵒᵖ K] [IsScalarTower R Aᵐᵒᵖ K]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  {𝒦 : ℤ → Submodule R K} [DirectSum.Decomposition 𝒦]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒦]
  {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dK : K →ₗ[R] K}
  (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN) (hK : IsDGRightModule hA 𝒦 dK)

/-! ### The coefficient map on the shifted complexes of the module -/

/-- The restriction `ℳ (n + p) → 𝒩 (n + p)` of a morphism of DG right modules, on the degree-`n`
terms of the shifted module complexes. -/
private noncomputable def shiftedModuleComplexMapX (f : DGRightModuleHom hM hN) (p n : ℤ) :
    (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n →ₗ[R]
      (shiftedModuleComplex.{uR, uA, uM, uP} hN p).X n :=
  (shiftedModuleComplexXEquiv hN p n).symm.toLinearMap ∘ₗ
    ((f.toLinearMap.restrictScalars R ∘ₗ (ℳ (n + p)).subtype).codRestrict _ fun x ↦
      GradedFunLike.map_mem f x.property) ∘ₗ (shiftedModuleComplexXEquiv hM p n).toLinearMap

private theorem shiftedModuleComplexXEquiv_shiftedModuleComplexMapX (f : DGRightModuleHom hM hN)
    (p n : ℤ) (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hN p n (shiftedModuleComplexMapX hM hN f p n α) : N) =
      f (shiftedModuleComplexXEquiv hM p n α : M) := by
  simp only [shiftedModuleComplexMapX, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  -- The corestriction applies the underlying linear map of `f`, which is `f` by definition.
  rfl

/-- **The morphism of shifted module complexes of a morphism of DG coefficients**: a morphism
`f : ℳ → 𝒩` of DG right modules, restricted to the pieces `ℳ (n + p) → 𝒩 (n + p)`, as a morphism
from `shiftedModuleComplex hM p` to `shiftedModuleComplex hN p`. On the summands of the first page
of the index spectral sequence it induces the morphism of index spectral sequences of `f`
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_hom_two_f_comp`). -/
noncomputable def shiftedModuleComplexMap (f : DGRightModuleHom hM hN) (p : ℤ) :
    shiftedModuleComplex.{uR, uA, uM, uP} hM p ⟶ shiftedModuleComplex.{uR, uA, uM, uP} hN p where
  f n := ModuleCat.ofHom (shiftedModuleComplexMapX hM hN f p n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun α ↦
      (shiftedModuleComplexXEquiv hN p (i + 1)).injective (Subtype.ext ?_))
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [shiftedModuleComplexXEquiv_shiftedModuleComplexMapX, shiftedModuleComplexXEquiv_d,
      shiftedModuleComplexXEquiv_d, shiftedModuleComplexXEquiv_shiftedModuleComplexMapX]
    exact f.map_d' _

/-- `shiftedModuleComplexMap` applies `f` to the underlying elements of `ℳ`. -/
@[simp]
theorem shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f (f : DGRightModuleHom hM hN)
    (p n : ℤ) (α : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).X n) :
    (shiftedModuleComplexXEquiv hN p n (((shiftedModuleComplexMap hM hN f p).f n).hom α) : N) =
      f (shiftedModuleComplexXEquiv hM p n α : M) :=
  shiftedModuleComplexXEquiv_shiftedModuleComplexMapX hM hN f p n α

/-- The identity of a DG right module induces the identity of the shifted module complexes. -/
@[simp]
theorem shiftedModuleComplexMap_id (p : ℤ) :
    shiftedModuleComplexMap.{uR, uA, uM, uP} hM hM (DGRightModuleHom.id hM) p = 𝟙 _ := by
  ext n α : 3
  exact (shiftedModuleComplexXEquiv hM p n).injective (Subtype.ext (by simp))

/-- A composite of morphisms of DG right modules induces the composite of the morphisms of
shifted module complexes. -/
@[simp]
theorem shiftedModuleComplexMap_comp (f : DGRightModuleHom hM hN) (g : DGRightModuleHom hN hK)
    (p : ℤ) :
    shiftedModuleComplexMap.{uR, uA, uM, uP} hM hK (g.comp f) p =
      shiftedModuleComplexMap hM hN f p ≫ shiftedModuleComplexMap hN hK g p := by
  ext n α : 3
  exact (shiftedModuleComplexXEquiv hK p n).injective
    (Subtype.ext (by simp [DGRightModuleHom.comp_apply]))

/-- **The coefficient map on the cohomology of the shifted complexes is the map on cohomology**:
under the identifications `shiftedModuleComplexHomologyEquiv` of the cohomology of the shifted
complexes with `H^{n + p}(ℳ)` and `H^{n + p}(𝒩)`, the map induced by `shiftedModuleComplexMap` is
the map `f.cohomologyGradingMap (n + p)` induced by `f` on cohomology. -/
@[simp]
theorem shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap
    (f : DGRightModuleHom hM hN) (p n : ℤ)
    (c : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology n) :
    shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hN p n
        ((HomologicalComplex.homologyMap (shiftedModuleComplexMap hM hN f p) n).hom c) =
      f.cohomologyGradingMap (n + p)
        (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM p n c) := by
  obtain ⟨α, hα, rfl⟩ := (shiftedModuleComplex.{uR, uA, uM, uP} hM
    p).exists_homologyπ_moduleCatCyclesMk_eq (n + 1) (by simp) c
  refine Subtype.ext ?_
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    shiftedModuleComplexHomologyEquiv_homologyπ, DGRightModuleHom.coe_cohomologyGradingMap_apply,
    shiftedModuleComplexHomologyEquiv_homologyπ, DGRightModuleHom.cohomologyMap_mk]
  congr 1
  ext
  rw [shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f, DGRightModuleHom.cyclesMap_apply_coe]

/-- `shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap` in degree `k - p`, for
the identifications `shiftedModuleComplexHomologySubEquiv` with `H^k(ℳ)` and `H^k(𝒩)`. -/
@[simp]
theorem shiftedModuleComplexHomologySubEquiv_homologyMap_shiftedModuleComplexMap
    (f : DGRightModuleHom hM hN) (p k : ℤ)
    (c : (shiftedModuleComplex.{uR, uA, uM, uP} hM p).homology (k - p)) :
    shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hN p k
        ((HomologicalComplex.homologyMap (shiftedModuleComplexMap hM hN f p) (k - p)).hom c) =
      f.cohomologyGradingMap k (shiftedModuleComplexHomologySubEquiv.{uR, uA, uM, uP} hM p k c) :=
  Subtype.ext <| by
    rw [coe_shiftedModuleComplexHomologySubEquiv_apply,
      shiftedModuleComplexHomologyEquiv_homologyMap_shiftedModuleComplexMap,
      DGRightModuleHom.coe_cohomologyGradingMap_apply,
      DGRightModuleHom.coe_cohomologyGradingMap_apply,
      coe_shiftedModuleComplexHomologySubEquiv_apply]

namespace RowFiniteTwistingCocycle

variable {P : Type uP} {ind : P → ℤ} (m : RowFiniteTwistingCocycle 𝒜 dA P ind)
  (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0)

/-! ### The morphism of filtered complexes -/

/-- **A morphism of DG coefficients preserves the index filtration**: applied to every
coefficient, a morphism of DG right modules sends each stage `F_p` of the index filtration of the
twisted complex with coefficients in `ℳ` into the corresponding stage for `𝒩`, since it does not
change the support of a vector. -/
theorem factors_indexSubobject_coefficientCochainComplexMap (f : DGRightModuleHom hM hN)
    (p : ℤ) :
    (m.indexSubobject hN hm p).Factors
      ((m.indexSubobject hM hm p).arrow ≫ m.coefficientCochainComplexMap hM hN f) := by
  refine Subobject.factors_of_forall_mem_range _ _ fun n x ↦ ?_
  rw [m.mem_range_indexSubobject_arrow_f_iff hN hm, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply]
  intro y hy
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    (m.mem_range_indexSubobject_arrow_f_iff hM hm p n _).1 ⟨x, rfl⟩ y hy, map_zero]

/-- **The morphism of filtered complexes of a morphism of DG coefficients**: the morphism of
row-finite twisted complexes induced by a morphism of DG right modules, as a morphism between the
functors of the index filtrations. -/
noncomputable def indexFiltrationCoefficientMap (f : DGRightModuleHom hM hN) :
    m.indexFiltrationFunctor hM hm ⟶ m.indexFiltrationFunctor hN hm :=
  CochainComplex.filtrationFunctorMap _ _ (m.coefficientCochainComplexMap hM hN f)
    (m.factors_indexSubobject_coefficientCochainComplexMap hM hN hm f)

/-- `indexFiltrationCoefficientMap` is the morphism of filtration functors induced by the
morphism of twisted complexes. -/
theorem indexFiltrationCoefficientMap_eq (f : DGRightModuleHom hM hN) :
    m.indexFiltrationCoefficientMap hM hN hm f =
      CochainComplex.filtrationFunctorMap _ _ (m.coefficientCochainComplexMap hM hN f)
        (m.factors_indexSubobject_coefficientCochainComplexMap hM hN hm f) :=
  (rfl)

/-- The components of `indexFiltrationCoefficientMap` are restrictions of the morphism of twisted
complexes. -/
@[reassoc (attr := simp)]
theorem indexFiltrationCoefficientMap_app_comp (f : DGRightModuleHom hM hN) (a : EInt) :
    (m.indexFiltrationCoefficientMap hM hN hm f).app a ≫
        (CochainComplex.filtrationFunctorObjIso _ _ a).hom ≫
          (CochainComplex.filtrationEInt (m.indexSubobject hN hm) a).arrow =
      (CochainComplex.filtrationFunctorObjIso _ _ a).hom ≫
        (CochainComplex.filtrationEInt (m.indexSubobject hM hm) a).arrow ≫
          m.coefficientCochainComplexMap hM hN f :=
  CochainComplex.filtrationFunctorMap_app_comp _ _ a

/-- The identity of a DG right module induces the identity of the filtered twisted complex. -/
@[simp]
theorem indexFiltrationCoefficientMap_id :
    m.indexFiltrationCoefficientMap hM hM hm (DGRightModuleHom.id hM) = 𝟙 _ := by
  rw [indexFiltrationCoefficientMap, CochainComplex.filtrationFunctorMap_congr
    (m.coefficientCochainComplexMap_id hM), CochainComplex.filtrationFunctorMap_id]

/-- A composite of morphisms of DG right modules induces the composite of the morphisms of
filtered complexes. -/
@[simp]
theorem indexFiltrationCoefficientMap_comp (f : DGRightModuleHom hM hN)
    (g : DGRightModuleHom hN hK) :
    m.indexFiltrationCoefficientMap hM hK hm (g.comp f) =
      m.indexFiltrationCoefficientMap hM hN hm f ≫ m.indexFiltrationCoefficientMap hN hK hm g := by
  rw [indexFiltrationCoefficientMap, CochainComplex.filtrationFunctorMap_congr
    (m.coefficientCochainComplexMap_comp hM hN hK f g),
    CochainComplex.filtrationFunctorMap_comp _ _
      (m.factors_indexSubobject_coefficientCochainComplexMap hM hN hm f)
      (m.factors_indexSubobject_coefficientCochainComplexMap hN hK hm g)]
  rfl

/-! ### The morphism of index spectral sequences -/

/-- **The morphism of index spectral sequences of a morphism of DG coefficients**: the morphism of
spectral sequences induced by the morphism of filtered complexes
`TauCeti.RowFiniteTwistingCocycle.indexFiltrationCoefficientMap`. -/
noncomputable def indexSpectralSequenceCoefficientMap (f : DGRightModuleHom hM hN) :
    m.indexSpectralSequence hM hm ⟶ m.indexSpectralSequence hN hm :=
  Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
    (CochainComplex.spectralObjectMap (m.indexFiltrationCoefficientMap hM hN hm f))

/-- `indexSpectralSequenceCoefficientMap` is the morphism of spectral sequences of
`indexFiltrationCoefficientMap`. -/
theorem indexSpectralSequenceCoefficientMap_eq (f : DGRightModuleHom hM hN) :
    m.indexSpectralSequenceCoefficientMap hM hN hm f =
      Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
        (CochainComplex.spectralObjectMap (m.indexFiltrationCoefficientMap hM hN hm f)) :=
  (rfl)

/-- The identity of a DG right module induces the identity of the index spectral sequence. -/
@[simp]
theorem indexSpectralSequenceCoefficientMap_id :
    m.indexSpectralSequenceCoefficientMap hM hM hm (DGRightModuleHom.id hM) = 𝟙 _ := by
  rw [indexSpectralSequenceCoefficientMap_eq, indexFiltrationCoefficientMap_id,
    CochainComplex.spectralObjectMap_id, Abelian.SpectralObject.spectralSequenceMap_id]

/-- A composite of morphisms of DG right modules induces the composite of the morphisms of index
spectral sequences. -/
@[simp]
theorem indexSpectralSequenceCoefficientMap_comp (f : DGRightModuleHom hM hN)
    (g : DGRightModuleHom hN hK) :
    m.indexSpectralSequenceCoefficientMap hM hK hm (g.comp f) =
      m.indexSpectralSequenceCoefficientMap hM hN hm f ≫
        m.indexSpectralSequenceCoefficientMap hN hK hm g := by
  rw [indexSpectralSequenceCoefficientMap_eq, indexFiltrationCoefficientMap_comp,
    CochainComplex.spectralObjectMap_comp, Abelian.SpectralObject.spectralSequenceMap_comp]
  rfl

/-! ### Quasi-isomorphisms of coefficients -/

/-- The restriction `F_p → F_p` of the morphism of twisted complexes induced by `f` to the stages
of the index filtration, read on the stages `indexCochainComplex`. -/
private noncomputable def stageMap (f : DGRightModuleHom hM hN) (p : ℤ) :
    m.indexCochainComplex hM hm p ⟶ m.indexCochainComplex hN hm p :=
  (m.indexFiltrationFunctorObjIso hM hm p).inv ≫
    (m.indexFiltrationCoefficientMap hM hN hm f).app p ≫
      (m.indexFiltrationFunctorObjIso hN hm p).hom

@[reassoc]
private theorem stageMap_comp_ι (f : DGRightModuleHom hM hN) (p : ℤ) :
    m.stageMap hM hN hm f p ≫ m.indexCochainComplexι hN hm p =
      m.indexCochainComplexι hM hm p ≫ m.coefficientCochainComplexMap hM hN f := by
  rw [stageMap, Category.assoc, Iso.inv_comp_eq]
  simp

/-- On the underlying coefficient vectors, the stage map applies `f` to every coefficient. -/
private theorem indexCochainComplexXEquiv_stageMap_f_apply (f : DGRightModuleHom hM hN)
    (p n : ℤ) (x : (m.indexCochainComplex hM hm p).X n) :
    (m.indexCochainComplexXEquiv hN hm p n (((m.stageMap hM hN hm f p).f n).hom x) : P →₀ N) =
      Finsupp.mapRange.linearMap (f.toLinearMap.restrictScalars R)
        (m.indexCochainComplexXEquiv hM hm p n x) := by
  have e := congrArg (fun φ ↦ (m.coefficientCochainComplexXEquiv hN n ((φ.f n).hom x) : P →₀ N))
    (m.stageMap_comp_ι hM hN hm f p)
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    indexCochainComplexι_apply,
    coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply] using e

/-- The stage maps commute with the inclusions `F_p ⟶ F_{p+1}`. -/
private theorem stageMap_comp_indexCochainComplexMap (f : DGRightModuleHom hM hN) (p : ℤ) :
    m.stageMap hM hN hm f p ≫ m.indexCochainComplexMap hN hm (Int.le_add_one le_rfl) =
      m.indexCochainComplexMap hM hm (Int.le_add_one le_rfl) ≫
        m.stageMap hM hN hm f (p + 1) := by
  rw [← cancel_mono (m.indexCochainComplexι hN hm (p + 1))]
  simp only [Category.assoc, indexCochainComplexMap_ι, stageMap_comp_ι,
    indexCochainComplexMap_ι_assoc]

variable (ind) in
/-- The zero cocycle on the generators of index `p`. Its twisted complex is the graded piece of
index `p` of the index filtration of every row-finite twisted complex on `P`. -/
private noncomputable abbrev gradedPieceCocycle (p : ℤ) :
    RowFiniteTwistingCocycle 𝒜 dA {x // ind x = p} fun x ↦ ind x :=
  0

/-- The graded piece of index `p` is the twisted complex of the zero cocycle on the generators of
index `p`: both consist of the finite-support families of coefficients on those generators, with
the differential of the module in each coordinate. -/
private noncomputable def gradedPieceIso (p : ℤ) :
    rowFiniteIndexGradedPieceComplex ind hM p ≅
      (gradedPieceCocycle ind p).coefficientCochainComplex hM :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ((rowFiniteIndexGradedPieceComplexXEquiv hM p n).trans
      ((gradedPieceCocycle ind p).coefficientCochainComplexXEquiv hM n).symm).toModuleIso)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      ext g
      apply ((gradedPieceCocycle ind p).coefficientCochainComplexXEquiv hM (i + 1)).injective
      apply Subtype.ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply, coefficientCochainComplexXEquiv_d,
        rowFiniteIndexGradedPieceComplexXEquiv_d,
        coefficientDifferential_eq_mapRange_of_forall_op_smul_eq_zero hM
          (m := gradedPieceCocycle ind p) fun _ _ _ ↦ by simp]

private theorem coefficientCochainComplexXEquiv_gradedPieceIso_hom_f_apply (p n : ℤ)
    (g : (rowFiniteIndexGradedPieceComplex ind hM p).X n) :
    (gradedPieceCocycle ind p).coefficientCochainComplexXEquiv hM n
        (((gradedPieceIso hM p).hom.f n).hom g) =
      rowFiniteIndexGradedPieceComplexXEquiv hM p n g := by
  simp [gradedPieceIso]

private theorem rowFiniteIndexGradedPieceComplexXEquiv_gradedPieceIso_inv_f_apply (p n : ℤ)
    (g : ((gradedPieceCocycle ind p).coefficientCochainComplex hM).X n) :
    rowFiniteIndexGradedPieceComplexXEquiv hM p n (((gradedPieceIso hM p).inv.f n).hom g) =
      (gradedPieceCocycle ind p).coefficientCochainComplexXEquiv hM n g := by
  simp [gradedPieceIso]

/-- The morphism of graded pieces induced by `f`: the coefficient map of the zero cocycle on the
generators of index `p`, through the identifications `gradedPieceIso`. -/
private noncomputable def gradedPieceMap (f : DGRightModuleHom hM hN) (p : ℤ) :
    rowFiniteIndexGradedPieceComplex ind hM p ⟶ rowFiniteIndexGradedPieceComplex ind hN p :=
  (gradedPieceIso hM p).hom ≫
    (gradedPieceCocycle ind p).coefficientCochainComplexMap hM hN f ≫ (gradedPieceIso hN p).inv

/-- A quasi-isomorphism of coefficients induces a quasi-isomorphism of graded pieces: the zero
cocycle is semi-free, since its rows are empty. -/
private theorem quasiIso_gradedPieceMap {f : DGRightModuleHom hM hN} (hf : f.IsQuasiIso)
    (p : ℤ) : QuasiIso (gradedPieceMap (ind := ind) hM hN f p) := by
  have := (gradedPieceCocycle ind p).quasiIso_coefficientCochainComplexMap hM hN
    ⟨fun x ↦ ⟨x, fun y hy ↦ by simp at hy⟩⟩ hf
  rw [gradedPieceMap]
  infer_instance

/-- The stage maps commute with the restrictions `F_p ⟶ F_p / F_{p-1}` to the generators of
index `p`, the coefficient map acting on the graded piece. -/
private theorem stageMap_comp_indexCochainComplexProj (f : DGRightModuleHom hM hN) (p : ℤ) :
    m.stageMap hM hN hm f p ≫ m.indexCochainComplexProj hN hm p =
      m.indexCochainComplexProj hM hm p ≫ gradedPieceMap hM hN f p := by
  ext n x : 3
  apply (rowFiniteIndexGradedPieceComplexXEquiv hN p n).injective
  apply Subtype.ext
  ext y
  simp only [gradedPieceMap, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    indexCochainComplexProj_f_apply, rowFiniteIndexProjection_apply,
    indexCochainComplexXEquiv_stageMap_f_apply,
    rowFiniteIndexGradedPieceComplexXEquiv_gradedPieceIso_inv_f_apply,
    coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply,
    coefficientCochainComplexXEquiv_gradedPieceIso_hom_f_apply,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]

/-- A quasi-isomorphism of coefficients restricts to quasi-isomorphisms of the stages, by
induction along the index filtration from a stage below all indices. -/
private theorem quasiIso_stageMap {a : ℤ} (ha : ∀ x, a < ind x) {f : DGRightModuleHom hM hN}
    (hf : f.IsQuasiIso) (p : ℤ) : QuasiIso (m.stageMap hM hN hm f p) := by
  -- Below all indices both stages vanish, so the stage map is an isomorphism.
  have hbot : ∀ q, (∀ x, q < ind x) → QuasiIso (m.stageMap hM hN hm f q) := fun q hq ↦ by
    have : IsIso (m.stageMap hM hN hm f q) := isIso_of_source_target_iso_zero _
      ((m.isZero_indexFiltrationFunctor_obj hM hm hq).of_iso
        (m.indexFiltrationFunctorObjIso hM hm q).symm).isoZero
      ((m.isZero_indexFiltrationFunctor_obj hN hm hq).of_iso
        (m.indexFiltrationFunctorObjIso hN hm q).symm).isoZero
    infer_instance
  rcases lt_or_ge p a with hp | hp
  · exact hbot p fun x ↦ hp.trans (ha x)
  induction p, hp using Int.leInduction with
  | base => exact hbot a ha
  | succ q _ ih =>
    -- The short exact sequences `F_q ⟶ F_{q+1} ⟶ F_{q+1} / F_q` for `ℳ` and `𝒩`, and the
    -- coefficient map between them, a quasi-isomorphism on the graded pieces.
    let φ : m.indexShortComplex hM hm q ⟶ m.indexShortComplex hN hm q :=
      { τ₁ := m.stageMap hM hN hm f q
        τ₂ := m.stageMap hM hN hm f (q + 1)
        τ₃ := gradedPieceMap hM hN f (q + 1)
        comm₁₂ := m.stageMap_comp_indexCochainComplexMap hM hN hm f q
        comm₂₃ := m.stageMap_comp_indexCochainComplexProj hM hN hm f (q + 1) }
    exact HomologicalComplex.HomologySequence.quasiIso_τ₂ φ
      (m.indexShortComplex_shortExact hM hm q) (m.indexShortComplex_shortExact hN hm q) ih
      (quasiIso_gradedPieceMap hM hN hf (q + 1))

/-- **A quasi-isomorphism of coefficients is a quasi-isomorphism on every stage of the index
filtration**: if the generator indices are bounded below and `f : ℳ → 𝒩` is a quasi-isomorphism
of DG right modules, the induced morphism `F_p → F_p` between the stages of the index filtrations
of the row-finite twisted complexes is a quasi-isomorphism for every `p : EInt`. -/
theorem quasiIso_indexFiltrationCoefficientMap_app {a : ℤ} (ha : ∀ x, a < ind x)
    {f : DGRightModuleHom hM hN} (hf : f.IsQuasiIso) (b : EInt) :
    QuasiIso ((m.indexFiltrationCoefficientMap hM hN hm f).app b) := by
  have := m.quasiIso_coefficientCochainComplexMap hM hN
    (m.wellFounded_mem_support hm fun x ↦ (ha x).le) hf
  refine CochainComplex.quasiIso_filtrationFunctorMap_app _ _ (fun p ↦ ?_) b
  have e : (m.indexFiltrationCoefficientMap hM hN hm f).app p =
      (m.indexFiltrationFunctorObjIso hM hm p).hom ≫ m.stageMap hM hN hm f p ≫
        (m.indexFiltrationFunctorObjIso hN hm p).inv := by
    simp only [stageMap, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have := m.quasiIso_stageMap hM hN hm ha hf p
  rw [← indexFiltrationCoefficientMap_eq, e]
  infer_instance

/-- **A quasi-isomorphism of coefficients induces an isomorphism of index spectral sequences**,
from the first page on: if the generator indices are bounded below and `f : ℳ → 𝒩` is a
quasi-isomorphism of DG right modules, the morphism of index spectral sequences of the row-finite
twisted complexes `ℳ ⊗ ⟨P⟩ → 𝒩 ⊗ ⟨P⟩` is an isomorphism. -/
theorem isIso_indexSpectralSequenceCoefficientMap {a : ℤ} (ha : ∀ x, a < ind x)
    {f : DGRightModuleHom hM hN} (hf : f.IsQuasiIso) :
    IsIso (m.indexSpectralSequenceCoefficientMap hM hN hm f) := by
  have := m.quasiIso_indexFiltrationCoefficientMap_app hM hN hm ha hf
  rw [indexSpectralSequenceCoefficientMap_eq]
  infer_instance

/-! ### The first page -/

/-- The insertions at the generators commute with the coefficient maps on the graded pieces and on
the shifted module complexes. -/
@[reassoc]
private theorem rowFiniteIndexGradedPieceSingle_comp_gradedPieceMap (f : DGRightModuleHom hM hN)
    (p : ℤ) (x : {x // ind x = p}) :
    rowFiniteIndexGradedPieceSingle hM ind x ≫ gradedPieceMap hM hN f p =
      shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN f p ≫
        rowFiniteIndexGradedPieceSingle hN ind x := by
  ext n α : 3
  apply (rowFiniteIndexGradedPieceComplexXEquiv hN p n).injective
  apply Subtype.ext
  simp only [gradedPieceMap, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    rowFiniteIndexGradedPieceComplexXEquiv_gradedPieceIso_inv_f_apply,
    coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply,
    coefficientCochainComplexXEquiv_gradedPieceIso_hom_f_apply,
    rowFiniteIndexGradedPieceComplexXEquiv_rowFiniteIndexGradedPieceSingle_f,
    shiftedModuleComplexXEquiv_shiftedModuleComplexMap_f, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single, LinearMap.restrictScalars_apply, DGRightModuleHom.coe_toLinearMap]

/-- Under the splittings of the cohomology of the graded pieces into direct sums, the coefficient
map on the graded pieces is the direct sum of the coefficient maps on the shifted complexes. -/
private theorem homologyMap_gradedPieceMap_comp_rowFiniteIndexGradedPieceHomologyIso_hom
    (f : DGRightModuleHom hM hN) (p n : ℤ) :
    HomologicalComplex.homologyMap (gradedPieceMap (ind := ind) hM hN f p) n ≫
        (rowFiniteIndexGradedPieceHomologyIso hN ind n).hom =
      (rowFiniteIndexGradedPieceHomologyIso hM ind n).hom ≫
        Limits.Sigma.map fun _ ↦ HomologicalComplex.homologyMap
          (shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN f p) n := by
  rw [← cancel_epi (rowFiniteIndexGradedPieceHomologyIso hM ind n).inv, Iso.inv_hom_id_assoc]
  refine Sigma.hom_ext _ _ fun x ↦ ?_
  rw [ι_rowFiniteIndexGradedPieceHomologyIso_inv_assoc, ← HomologicalComplex.homologyMap_comp_assoc,
    rowFiniteIndexGradedPieceSingle_comp_gradedPieceMap, HomologicalComplex.homologyMap_comp_assoc,
    homologyMap_rowFiniteIndexGradedPieceSingle_comp_rowFiniteIndexGradedPieceHomologyIso_hom,
    Limits.Sigma.ι_map]

/-- On the graded pieces `F_p / F_q`, for `q + 1 = p`, the map induced by the coefficient map is
the coefficient map of the graded piece. -/
private theorem cokernel_map_comp_indexCokernelIsoOfEq_hom (f : DGRightModuleHom hM hN)
    (q p : ℤ) (hqp : q + 1 = p) :
    cokernel.map _ _ ((m.indexFiltrationCoefficientMap hM hN hm f).app q)
        ((m.indexFiltrationCoefficientMap hM hN hm f).app p)
        ((m.indexFiltrationCoefficientMap hM hN hm f).naturality _).symm ≫
        (m.indexCokernelIsoOfEq hN hm q p hqp).hom =
      (m.indexCokernelIsoOfEq hM hm q p hqp).hom ≫ gradedPieceMap hM hN f p := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  simp only [cokernel.π_desc_assoc, Category.assoc, cokernel_π_comp_indexCokernelIsoOfEq_hom,
    cokernel_π_comp_indexCokernelIsoOfEq_hom_assoc]
  rw [← m.stageMap_comp_indexCochainComplexProj hM hN hm f p]
  simp only [stageMap, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The morphism of index spectral sequences of a morphism of DG coefficients on the first
page**: under the identifications of the first pages with direct sums of the cohomology of the
shifted module complexes (`indexSpectralSequenceFirstPageXIsoOfEq` followed by
`rowFiniteIndexGradedPieceHomologyIso`), it is the direct sum of the maps induced on cohomology by
`shiftedModuleComplexMap`. The indices are given with equations, as in
`indexSpectralSequenceFirstPageXIsoOfEq`. -/
theorem indexSpectralSequenceCoefficientMap_hom_two_f_comp (f : DGRightModuleHom hM hN)
    (pq : ℤ × ℤ) (i₁ q : ℤ) (hi₁ : i₁ = pq.2) (hq : q = pq.2 + 1) (n : ℤ)
    (hn : n = pq.1 + pq.2) :
    ((m.indexSpectralSequenceCoefficientMap hM hN hm f).hom 2).f pq ≫
        (m.indexSpectralSequenceFirstPageXIsoOfEq hN hm pq i₁ q hi₁ hq n hn ≪≫
          rowFiniteIndexGradedPieceHomologyIso hN ind n).hom =
      (m.indexSpectralSequenceFirstPageXIsoOfEq hM hm pq i₁ q hi₁ hq n hn ≪≫
          rowFiniteIndexGradedPieceHomologyIso hM ind n).hom ≫
        Limits.Sigma.map fun _ ↦ HomologicalComplex.homologyMap
          (shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN f q) n := by
  simp only [Iso.trans_hom, indexSpectralSequenceFirstPageXIsoOfEq_eq,
    HomologicalComplex.homologyMapIso_hom, Category.assoc]
  rw [indexSpectralSequenceCoefficientMap_eq,
    CochainComplex.spectralSequenceFirstPageXIsoCokernel_hom_naturality_assoc,
    ← HomologicalComplex.homologyMap_comp_assoc, cokernel_map_comp_indexCokernelIsoOfEq_hom,
    HomologicalComplex.homologyMap_comp_assoc,
    homologyMap_gradedPieceMap_comp_rowFiniteIndexGradedPieceHomologyIso_hom]

/-! ### The classical complex on cohomology -/

variable (k : ℤ)

/-- **The entries of the classical complex on cohomology are natural in the coefficients**: the
map induced on `H^k` by a morphism of DG right modules commutes with the endomorphisms
`(-1)^k [m x y]`, since it commutes with the action of `H⁰(A)`. -/
theorem cohomologyGradingMap_indexCohomologyEntry (f : DGRightModuleHom hM hN) {x y : P}
    (hxy : ind x = ind y + 1) (c : hM.cohomologyGrading k) :
    f.cohomologyGradingMap k (indexCohomologyEntry hM hm k hxy c) =
      indexCohomologyEntry hN hm k hxy (f.cohomologyGradingMap k c) :=
  Subtype.ext <| by
    rw [DGRightModuleHom.coe_cohomologyGradingMap_apply, coe_indexCohomologyEntry_apply,
      map_zsmul_unit, DGRightModuleHom.cohomologyMap_cohomologyAction,
      coe_indexCohomologyEntry_apply, DGRightModuleHom.coe_cohomologyGradingMap_apply]

/-- The classical differential on cohomology commutes with the coefficient maps applied to every
value of a family. -/
private theorem indexCohomologyD_mapRange (f : DGRightModuleHom hM hN) (q : ℤ)
    (c : {x : P // ind x = q + 1} →₀ hM.cohomologyGrading k) :
    indexCohomologyD hN hm k q (Finsupp.mapRange.linearMap (f.cohomologyGradingMap k) c) =
      Finsupp.mapRange.linearMap (f.cohomologyGradingMap k) (indexCohomologyD hM hm k q c) := by
  ext y
  rw [indexCohomologyD_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, indexCohomologyD_apply,
    Finsupp.sum_mapRange_index fun _ ↦ map_zero _, map_finsuppSum]
  simp only [cohomologyGradingMap_indexCohomologyEntry]

/-- **The morphism of classical complexes on cohomology of a morphism of DG coefficients**: a
morphism `f : ℳ → 𝒩` of DG right modules, applied through the induced map
`f.cohomologyGradingMap k : H^k(ℳ) → H^k(𝒩)` to every value of a finitely supported family, is a
morphism from `indexCohomologyComplex hM hm k` to `indexCohomologyComplex hN hm k`. On the second
page it is the morphism of index spectral sequences of `f`
(`TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_hom_three_f_comp`). -/
noncomputable def indexCohomologyComplexMap (f : DGRightModuleHom hM hN) :
    indexCohomologyComplex hM hm k ⟶ indexCohomologyComplex hN hm k :=
  ChainComplex.ofHom
    (fun _ ↦ ModuleCat.ofHom (Finsupp.mapRange.linearMap (f.cohomologyGradingMap k)))
    fun q ↦ by
      rw [indexCohomologyComplex_d, indexCohomologyComplex_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
      exact m.indexCohomologyD_mapRange hM hN hm k f q c

/-- The components of `indexCohomologyComplexMap` apply `f.cohomologyGradingMap k` to every value
of a family. -/
@[simp]
theorem indexCohomologyComplexMap_f (f : DGRightModuleHom hM hN) (q : ℤ) :
    (m.indexCohomologyComplexMap hM hN hm k f).f q =
      ModuleCat.ofHom (Finsupp.mapRange.linearMap (f.cohomologyGradingMap k)) :=
  (rfl)

/-- The identity of a DG right module induces the identity of the classical complex on
cohomology. -/
@[simp]
theorem indexCohomologyComplexMap_id :
    m.indexCohomologyComplexMap hM hM hm k (DGRightModuleHom.id hM) = 𝟙 _ := by
  ext q : 1
  rw [indexCohomologyComplexMap_f, DGRightModuleHom.cohomologyGradingMap_id,
    Finsupp.mapRange.linearMap_id, HomologicalComplex.id_f]
  -- The terms of `indexCohomologyComplex` are, by definition, the modules of families.
  exact ModuleCat.ofHom_id

/-- A composite of morphisms of DG right modules induces the composite of the morphisms of
classical complexes on cohomology. -/
@[simp]
theorem indexCohomologyComplexMap_comp (f : DGRightModuleHom hM hN)
    (g : DGRightModuleHom hN hK) :
    m.indexCohomologyComplexMap hM hK hm k (g.comp f) =
      m.indexCohomologyComplexMap hM hN hm k f ≫ m.indexCohomologyComplexMap hN hK hm k g := by
  ext q : 1
  rw [indexCohomologyComplexMap_f, HomologicalComplex.comp_f, indexCohomologyComplexMap_f,
    indexCohomologyComplexMap_f, DGRightModuleHom.cohomologyGradingMap_comp,
    Finsupp.mapRange.linearMap_comp]
  -- `ModuleCat.ofHom` of a composite is the composite, by definition; `ModuleCat.ofHom_comp` does
  -- not apply, as it asks for additive groups and finitely supported families carry the
  -- `Finsupp.instAddCommMonoid` structure.
  rfl

/-! ### The second page -/

/-- Under the identifications of the terms of the classical complexes with finitely supported
families in `H^k`, the direct sum of the coefficient maps on the cohomology of the shifted complexes
applies `f.cohomologyGradingMap k` to every value of a family. -/
private theorem sigmaMap_comp_indexClassicalComplexXIsoFinsupp_hom (f : DGRightModuleHom hM hN)
    (q : ℤ) :
    (Limits.Sigma.map fun _ : {x : P // ind x = q} ↦ HomologicalComplex.homologyMap
        (shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN f q) (k - q)) ≫
        (indexClassicalComplexXIso hN hm k q).inv ≫
          (indexClassicalComplexXIsoFinsupp hN hm k q).hom =
      (indexClassicalComplexXIso hM hm k q).inv ≫
        (indexClassicalComplexXIsoFinsupp hM hm k q).hom ≫
          ModuleCat.ofHom (Finsupp.mapRange.linearMap (f.cohomologyGradingMap k)) := by
  refine Sigma.hom_ext _ _ fun x ↦ ?_
  rw [Limits.Sigma.ι_map_assoc]
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  refine (indexClassicalComplexXIsoFinsupp_hom_ι_apply hN hm k q x _).trans (Eq.trans ?_
    (congrArg (Finsupp.mapRange.linearMap (f.cohomologyGradingMap k))
      (indexClassicalComplexXIsoFinsupp_hom_ι_apply hM hm k q x c).symm))
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
    shiftedModuleComplexHomologySubEquiv_homologyMap_shiftedModuleComplexMap]

/-- The coefficient map on the classical complexes, transported from `indexCohomologyComplexMap`
through the isomorphisms `indexClassicalComplexIso`. -/
private noncomputable def indexClassicalComplexMap (f : DGRightModuleHom hM hN) :
    indexClassicalComplex hM hm k ⟶ indexClassicalComplex hN hm k :=
  (indexClassicalComplexIso hM hm k).hom ≫ m.indexCohomologyComplexMap hM hN hm k f ≫
    (indexClassicalComplexIso hN hm k).inv

/-- The components of `indexClassicalComplexMap` are the direct sums of the coefficient maps on
the cohomology of the shifted complexes. -/
private theorem indexClassicalComplexXIso_inv_comp_indexClassicalComplexMap_f
    (f : DGRightModuleHom hM hN) (q : ℤ) :
    (indexClassicalComplexXIso hM hm k q).inv ≫ (m.indexClassicalComplexMap hM hN hm k f).f q ≫
        (indexClassicalComplexXIso hN hm k q).hom =
      Limits.Sigma.map fun _ : {x : P // ind x = q} ↦ HomologicalComplex.homologyMap
        (shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN f q) (k - q) := by
  rw [← cancel_mono ((indexClassicalComplexXIso hN hm k q).inv ≫
    (indexClassicalComplexXIsoFinsupp hN hm k q).hom),
    sigmaMap_comp_indexClassicalComplexXIsoFinsupp_hom]
  simp only [indexClassicalComplexMap, HomologicalComplex.comp_f, indexClassicalComplexIso_hom_f,
    indexClassicalComplexIso_inv_f, indexCohomologyComplexMap_f, Category.assoc,
    Iso.hom_inv_id_assoc]
  -- The terms of `indexCohomologyComplex` are modules of families only after unfolding, so
  -- `Category.assoc` does not reassociate past `ModuleCat.ofHom`; the steps are given explicitly.
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
    (Category.comp_id _))

/-- On the short complexes of the first pages computing the second pages, the morphism of index
spectral sequences is the coefficient map on the classical complexes, under the identifications
`indexSecondPageShortComplexIso`. -/
private theorem indexSecondPageShortComplexIso_hom_naturality (f : DGRightModuleHom hM hN)
    (a b : ℤ) :
    (HomologicalComplex.shortComplexFunctor' _ _ (a - 2, b + 1) (a, b) (a + 2, b - 1)).map
        ((m.indexSpectralSequenceCoefficientMap hM hN hm f).hom 2) ≫
        (indexSecondPageShortComplexIso hN hm a b).hom =
      (indexSecondPageShortComplexIso hM hm a b).hom ≫
        (HomologicalComplex.shortComplexFunctor' _ _ (b + 1 + 1) (b + 1) b).map
          (m.indexClassicalComplexMap hM hN hm (a + 2 * b + 1) f) := by
  -- Each component reduces, through the identifications of the terms of the classical complexes
  -- with direct sums, to the first-page statement
  -- `indexSpectralSequenceCoefficientMap_hom_two_f_comp`.
  have key : ∀ (q : ℤ) {XM XN : ModuleCat.{max uM uP} R} (φ : XM ⟶ XN)
      (eM : XM ⟶ (indexClassicalComplex hM hm (a + 2 * b + 1)).X q)
      (eN : XN ⟶ (indexClassicalComplex hN hm (a + 2 * b + 1)).X q)
      (FM : XM ⟶ ∐ fun _ : {x : P // ind x = q} ↦
        (shiftedModuleComplex.{uR, uA, uM, uP} hM q).homology (a + 2 * b + 1 - q))
      (FN : XN ⟶ ∐ fun _ : {x : P // ind x = q} ↦
        (shiftedModuleComplex.{uR, uA, uM, uP} hN q).homology (a + 2 * b + 1 - q)),
      eM ≫ (indexClassicalComplexXIso hM hm (a + 2 * b + 1) q).hom = FM →
      eN ≫ (indexClassicalComplexXIso hN hm (a + 2 * b + 1) q).hom = FN →
      φ ≫ FN = FM ≫ (Limits.Sigma.map fun _ ↦ HomologicalComplex.homologyMap
        (shiftedModuleComplexMap.{uR, uA, uM, uP} hM hN f q) (a + 2 * b + 1 - q)) →
      φ ≫ eN = eM ≫ (m.indexClassicalComplexMap hM hN hm (a + 2 * b + 1) f).f q := by
    intro q XM XN φ eM eN FM FN hFM hFN hφ
    rw [← cancel_mono (indexClassicalComplexXIso hN hm (a + 2 * b + 1) q).hom, Category.assoc,
      hFN, hφ, ← hFM, Category.assoc, Category.assoc,
      ← indexClassicalComplexXIso_inv_comp_indexClassicalComplexMap_f, Iso.hom_inv_id_assoc]
  refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
  · exact key _ _ _ _ _ _ (indexSecondPageShortComplexIso_hom_τ₁ hM hm a b)
      (indexSecondPageShortComplexIso_hom_τ₁ hN hm a b)
      (m.indexSpectralSequenceCoefficientMap_hom_two_f_comp hM hN hm f (a - 2, b + 1) (b + 1)
        (b + 1 + 1) rfl rfl _ (by dsimp only; ring))
  · exact key _ _ _ _ _ _ (indexSecondPageShortComplexIso_hom_τ₂ hM hm a b)
      (indexSecondPageShortComplexIso_hom_τ₂ hN hm a b)
      (m.indexSpectralSequenceCoefficientMap_hom_two_f_comp hM hN hm f (a, b) b (b + 1) rfl rfl _
        (by dsimp only; ring))
  · exact key _ _ _ _ _ _ (indexSecondPageShortComplexIso_hom_τ₃ hM hm a b)
      (indexSecondPageShortComplexIso_hom_τ₃ hN hm a b)
      (m.indexSpectralSequenceCoefficientMap_hom_two_f_comp hM hN hm f (a + 2, b - 1) (b - 1) b rfl
        (by dsimp only; ring) _ (by dsimp only; ring))

/-- The map induced on the homology of the first page at `(a, b)` is that of the coefficient map
on the classical complexes, under the identifications of `indexSpectralSequenceSecondPageXIso`. -/
private theorem homologyMap_indexSpectralSequenceCoefficientMap_hom_two_comp
    (f : DGRightModuleHom hM hN) (a b : ℤ) :
    HomologicalComplex.homologyMap ((m.indexSpectralSequenceCoefficientMap hM hN hm f).hom 2)
        (a, b) ≫
      (((m.indexSpectralSequence hN hm).page 2).homologyIsoSc' (a - 2, b + 1) (a, b)
        (a + 2, b - 1)
        ((ComplexShape.up' _).prev_eq' (Prod.ext (by dsimp; omega) (by dsimp; omega)))
        ((ComplexShape.up' _).next_eq' (Prod.ext (by dsimp) (by dsimp; omega)))).hom ≫
      ShortComplex.homologyMap (indexSecondPageShortComplexIso hN hm a b).hom ≫
      ((indexClassicalComplex hN hm (a + 2 * b + 1)).homologyIsoSc' (b + 1 + 1) (b + 1) b
        (by simp) (by simp)).inv =
    (((m.indexSpectralSequence hM hm).page 2).homologyIsoSc' (a - 2, b + 1) (a, b)
        (a + 2, b - 1)
        ((ComplexShape.up' _).prev_eq' (Prod.ext (by dsimp; omega) (by dsimp; omega)))
        ((ComplexShape.up' _).next_eq' (Prod.ext (by dsimp) (by dsimp; omega)))).hom ≫
      ShortComplex.homologyMap (indexSecondPageShortComplexIso hM hm a b).hom ≫
      ((indexClassicalComplex hM hm (a + 2 * b + 1)).homologyIsoSc' (b + 1 + 1) (b + 1) b
        (by simp) (by simp)).inv ≫
      HomologicalComplex.homologyMap (m.indexClassicalComplexMap hM hN hm (a + 2 * b + 1) f)
        (b + 1) := by
  rw [HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom_assoc,
    ← ShortComplex.homologyMap_comp_assoc, indexSecondPageShortComplexIso_hom_naturality,
    ShortComplex.homologyMap_comp_assoc]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom,
    Iso.inv_hom_id_assoc]

/-- **The second page of the row-finite index spectral sequence is natural in the DG
coefficients**: under the identifications `indexSpectralSequenceSecondPageXIsoCohomology` of the
second pages with the homology of the classical complexes on cohomology, the morphism of index
spectral sequences of a morphism `f : ℳ → 𝒩` of DG right modules is, at `(a, b)`, the map induced
on homology in degree `b + 1` by `indexCohomologyComplexMap`, which applies the map
`H^{a + 2b + 1}(ℳ) → H^{a + 2b + 1}(𝒩)` induced by `f` to every value of a family. -/
theorem indexSpectralSequenceCoefficientMap_hom_three_f_comp (f : DGRightModuleHom hM hN)
    (a b : ℤ) :
    ((m.indexSpectralSequenceCoefficientMap hM hN hm f).hom 3).f (a, b) ≫
        (indexSpectralSequenceSecondPageXIsoCohomology hN hm a b).hom =
      (indexSpectralSequenceSecondPageXIsoCohomology hM hm a b).hom ≫
        HomologicalComplex.homologyMap (m.indexCohomologyComplexMap hM hN hm (a + 2 * b + 1) f)
          (b + 1) := by
  rw [indexSpectralSequenceSecondPageXIsoCohomology_eq,
    indexSpectralSequenceSecondPageXIsoCohomology_eq, indexSpectralSequenceSecondPageXIso_eq,
    indexSpectralSequenceSecondPageXIso_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, ShortComplex.homologyMapIso_hom,
    HomologicalComplex.homologyMapIso_hom, Category.assoc]
  -- The placeholders make the rewrite reuse the goal's proofs of the page-number conditions.
  rw [SpectralSequence.Hom.hom_f_comp_iso_inv_assoc _ _ _ _ _ _]
  congr 1
  rw [reassoc_of% (m.homologyMap_indexSpectralSequenceCoefficientMap_hom_two_comp hM hN hm f a b),
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    indexClassicalComplexMap, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end RowFiniteTwistingCocycle

/-! ### Naturality of continuation maps -/

namespace RowFiniteContinuationCocycle

variable {P Q : Type uP} {indP : P → ℤ} {indQ : Q → ℤ}
  {mP : RowFiniteTwistingCocycle 𝒜 dA P indP} {mQ : RowFiniteTwistingCocycle 𝒜 dA Q indQ}
  (hmP : ∀ x y, indP x ≤ indP y → mP.m x y = 0) (hmQ : ∀ x y, indQ x ≤ indQ y → mQ.m x y = 0)

/-- **The morphisms of filtered complexes of row-finite continuation cocycles and of coefficient
morphisms commute**: the continuation map acts on the generators and the coefficient map on the
coefficients. -/
@[reassoc]
theorem indexFiltrationMap_comp_indexFiltrationCoefficientMap
    (ν : RowFiniteContinuationCocycle mP mQ) (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0)
    (f : DGRightModuleHom hM hN) :
    ν.indexFiltrationMap hM hmP hmQ hν ≫ mQ.indexFiltrationCoefficientMap hM hN hmQ f =
      mP.indexFiltrationCoefficientMap hM hN hmP f ≫ ν.indexFiltrationMap hN hmP hmQ hν := by
  ext a : 2
  rw [← cancel_mono (CochainComplex.filtrationFunctorArrow _ _ a)]
  simp only [CochainComplex.filtrationFunctorArrow, NatTrans.comp_app, Category.assoc,
    RowFiniteTwistingCocycle.indexFiltrationCoefficientMap_app_comp,
    indexFiltrationMap_app_comp_assoc, indexFiltrationMap_app_comp,
    RowFiniteTwistingCocycle.indexFiltrationCoefficientMap_app_comp_assoc,
    coefficientCochainComplexMap_comp_continuationHom]

/-- **The morphisms of index spectral sequences of row-finite continuation cocycles and of
coefficient morphisms commute.** -/
@[reassoc]
theorem indexSpectralSequenceMap_comp_indexSpectralSequenceCoefficientMap
    (ν : RowFiniteContinuationCocycle mP mQ) (hν : ∀ x y, indP x < indQ y → ν.ν x y = 0)
    (f : DGRightModuleHom hM hN) :
    ν.indexSpectralSequenceMap hM hmP hmQ hν ≫
        mQ.indexSpectralSequenceCoefficientMap hM hN hmQ f =
      mP.indexSpectralSequenceCoefficientMap hM hN hmP f ≫
        ν.indexSpectralSequenceMap hN hmP hmQ hν := by
  rw [indexSpectralSequenceMap_eq, indexSpectralSequenceMap_eq,
    RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_eq,
    RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap_eq,
    ← Abelian.SpectralObject.spectralSequenceMap_comp,
    ← Abelian.SpectralObject.spectralSequenceMap_comp, ← CochainComplex.spectralObjectMap_comp,
    ← CochainComplex.spectralObjectMap_comp,
    indexFiltrationMap_comp_indexFiltrationCoefficientMap]

end RowFiniteContinuationCocycle

end TauCeti
