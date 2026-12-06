/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.QuasiIso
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

## Main definitions

* `TauCeti.RowFiniteTwistingCocycle.indexFiltrationCoefficientMap`: the morphism of filtered
  complexes induced by a morphism of DG right modules.
* `TauCeti.RowFiniteTwistingCocycle.indexSpectralSequenceCoefficientMap`: the induced morphism of
  index spectral sequences.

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
