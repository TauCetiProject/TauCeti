/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.FirstPage
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Continuation
import Mathlib.Data.Fintype.Order
import TauCeti.Algebra.Homology.DG.Module.Right.Truncation
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# The index spectral sequence is functorial in the DG coefficients

Let `m` be a twisting cocycle on a finite graded set `(P, ind)` over a DG algebra `(𝒜, d)`. Its
twisted complex `ℳ ⊗ ⟨P⟩` carries the index filtration `F_p = ⊕_{ind x ≤ p} ℳ ⊗ ⟨x⟩`, whose
spectral sequence is the index spectral sequence
(`TauCeti.TwistingCocycle.indexSpectralSequence`). A morphism `f : ℳ → 𝒩` of DG right modules,
applied to every coefficient, gives a morphism of twisted complexes `ℳ ⊗ ⟨P⟩ → 𝒩 ⊗ ⟨P⟩`
(`TauCeti.TwistingCocycle.twistedCochainComplexMap`). It acts on the coefficients only, so it
preserves the index filtrations
(`TauCeti.TwistingCocycle.factors_twistedIndexSubobject_twistedCochainComplexMap`), and hence
induces a morphism of filtered complexes
(`TauCeti.TwistingCocycle.indexFiltrationCoefficientMap`) and a morphism of index spectral
sequences (`TauCeti.TwistingCocycle.indexSpectralSequenceCoefficientMap`). These are functorial
in `f`, and they commute with the morphisms induced by continuation cocycles, which act on the
generators only
(`TauCeti.ContinuationCocycle.indexSpectralSequenceMap_comp_indexSpectralSequenceCoefficientMap`).

**A quasi-isomorphism of coefficients induces an isomorphism of index spectral sequences**
(`TauCeti.TwistingCocycle.isIso_indexSpectralSequenceCoefficientMap`), on every page from the
first one on. Indeed the coefficient map is a quasi-isomorphism on every piece `F_p` of the
index filtration (`TauCeti.TwistingCocycle.quasiIso_indexFiltrationCoefficientMap_app`), by
induction on `p`: the pieces vanish below all indices, and the quotient `F_{p+1} / F_p` is the
twisted complex of the zero cocycle on the generators of index `p + 1`, on which the coefficient
map is a quasi-isomorphism (`TauCeti.TwistingCocycle.quasiIso_twistedCochainComplexMap`); two out
of three for the short exact sequence `F_p → F_{p+1} → F_{p+1} / F_p` concludes. A morphism of
filtered complexes which is a quasi-isomorphism on every piece induces an isomorphism of spectral
objects (`CochainComplex.isIso_spectralObjectMap`), hence of spectral sequences.

Over a DG algebra concentrated in cohomological degrees `≤ 0`, such as the chains on Moore loops,
this turns bounds on the cohomology of the coefficients into vanishing of the cohomology of the
index filtration. If `H^k(ℳ) = 0` for `k < k₀`, the projection onto the quotient truncation
`τ^{≥ k₀} ℳ` (`TauCeti.DGRightModuleCat.πTruncGE`) is a quasi-isomorphism onto coefficients that
vanish in degrees `< k₀`, so the stage `F_p` has no cohomology in degrees `k` with `k + p < k₀`
(`TauCeti.TwistingCocycle.isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot`).
If `H^k(ℳ) = 0` for `k > 0`, the inclusion of the canonical truncation `τ^{≤ 0} ℳ`
(`TauCeti.DGRightModuleCat.ιTruncLE`) is a quasi-isomorphism from coefficients that vanish in
degrees `> 0`, so the graded piece `F_{i+1} / F_i` has no cohomology in degrees `k` with
`0 < k + i + 1`
(`TwistingCocycle.isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot`).
These are the vanishing hypotheses of the strong convergence of the index spectral sequence
(`TauCeti.TwistingCocycle.indexSpectralSequencePageXIsoGradedOfIsZero`), under the bounds on the
homology of the coefficients of conditions (B) and (A) of Barraud–Damian–Humilière–Oancea,
Theorem 3.49(ii).

For the DG Morse complexes of Barraud, Damian, Humilière and Oancea, the index spectral sequence
of the Barraud–Cornea cocycle with coefficients in a DG local system is thus natural in the DG
local system, and depends on it only up to quasi-isomorphism. For instance, for a map `p` with a
transitive lifting function, transport from the chains on the fibre of the Moore-path replacement
of `p` to the chains on the fibre of `p` is a quasi-isomorphism of DG local systems
(`TauCeti.isQuasiIso_transportLocalSystemHom`), so it induces an isomorphism between the two index
spectral sequences.

## Main definitions

* `TauCeti.TwistingCocycle.indexFiltrationCoefficientMap`: the morphism of filtered complexes
  induced by a morphism of DG right modules.
* `TauCeti.TwistingCocycle.indexSpectralSequenceCoefficientMap`: the induced morphism of index
  spectral sequences.

## Main results

* `TauCeti.TwistingCocycle.indexSpectralSequenceCoefficientMap_id`,
  `TauCeti.TwistingCocycle.indexSpectralSequenceCoefficientMap_comp`: functoriality.
* `TauCeti.ContinuationCocycle.indexSpectralSequenceMap_comp_indexSpectralSequenceCoefficientMap`:
  the morphisms induced by continuation cocycles and by coefficient morphisms commute.
* `TauCeti.TwistingCocycle.quasiIso_indexFiltrationCoefficientMap_app`: a quasi-isomorphism of
  coefficients restricts to quasi-isomorphisms of the pieces of the index filtration.
* `TauCeti.TwistingCocycle.isIso_indexSpectralSequenceCoefficientMap`: a quasi-isomorphism of
  coefficients induces an isomorphism of index spectral sequences.
* `TauCeti.TwistingCocycle.isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot`,
  `TwistingCocycle.isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot`:
  bounds on the cohomology of the coefficients make the cohomology of the stages and of the graded
  pieces of the index filtration vanish.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 3.38 and Theorem 3.49.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Section 4.2.
-/

public section

open CategoryTheory Limits MulOpposite

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M N K : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup K] [Module R K] [Module Aᵐᵒᵖ K] [IsScalarTower R Aᵐᵒᵖ K]
  {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  {𝒦 : ℤ → Submodule R K} [DirectSum.Decomposition 𝒦]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒦]
  {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dK : K →ₗ[R] K}
  (hM : IsDGRightModule h ℳ dM) (hN : IsDGRightModule h 𝒩 dN) (hK : IsDGRightModule h 𝒦 dK)

namespace TwistingCocycle

variable (m : TwistingCocycle 𝒜 d P ind)

/-! ### The morphism of filtered complexes -/

/-- **A morphism of DG coefficients preserves the index filtration**: applied to every
coefficient, a morphism of DG right modules sends each piece `F_p` of the index filtration of the
twisted complex with coefficients in `ℳ` into the corresponding piece for `𝒩`, since it does not
change the support of a family of coefficients. -/
theorem factors_twistedIndexSubobject_twistedCochainComplexMap (f : DGRightModuleHom hM hN)
    (p : ℤ) :
    (m.twistedIndexSubobject hN p).Factors
      ((m.twistedIndexSubobject hM p).arrow ≫ m.twistedCochainComplexMap hM hN f) := by
  refine Subobject.factors_of_forall_mem_range _ _ fun n x ↦ ?_
  rw [m.mem_range_twistedIndexSubobject_arrow_f_iff, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply]
  intro y hy
  rw [Function.comp_apply,
    (m.mem_range_twistedIndexSubobject_arrow_f_iff hM p n _).1 ⟨x, rfl⟩ y hy, map_zero]

/-- **The morphism of filtered complexes of a morphism of DG coefficients**: the morphism of twisted
complexes induced by a morphism of DG right modules, as a morphism between the functors of the
index filtrations. -/
noncomputable def indexFiltrationCoefficientMap (f : DGRightModuleHom hM hN) :
    m.twistedIndexFiltrationFunctor dM hM ⟶ m.twistedIndexFiltrationFunctor dN hN :=
  CochainComplex.filtrationFunctorMap _ _ (m.twistedCochainComplexMap hM hN f)
    (m.factors_twistedIndexSubobject_twistedCochainComplexMap hM hN f)

/-- `indexFiltrationCoefficientMap` is the morphism of filtration functors induced by the
morphism of twisted complexes. -/
theorem indexFiltrationCoefficientMap_eq (f : DGRightModuleHom hM hN) :
    m.indexFiltrationCoefficientMap hM hN f =
      CochainComplex.filtrationFunctorMap _ _ (m.twistedCochainComplexMap hM hN f)
        (m.factors_twistedIndexSubobject_twistedCochainComplexMap hM hN f) :=
  (rfl)

/-- The components of `indexFiltrationCoefficientMap` are restrictions of the morphism of twisted
complexes. -/
@[reassoc (attr := simp)]
theorem indexFiltrationCoefficientMap_app_comp (f : DGRightModuleHom hM hN) (a : EInt) :
    (m.indexFiltrationCoefficientMap hM hN f).app a ≫
        (CochainComplex.filtrationFunctorObjIso _ _ a).hom ≫
          (CochainComplex.filtrationEInt (m.twistedIndexSubobject hN) a).arrow =
      (CochainComplex.filtrationFunctorObjIso _ _ a).hom ≫
        (CochainComplex.filtrationEInt (m.twistedIndexSubobject hM) a).arrow ≫
          m.twistedCochainComplexMap hM hN f :=
  CochainComplex.filtrationFunctorMap_app_comp _ _ a

/-- The identity of a DG right module induces the identity of the filtered twisted complex. -/
@[simp]
theorem indexFiltrationCoefficientMap_id :
    m.indexFiltrationCoefficientMap hM hM (DGRightModuleHom.id hM) = 𝟙 _ := by
  rw [indexFiltrationCoefficientMap, CochainComplex.filtrationFunctorMap_congr
    (m.twistedCochainComplexMap_id hM), CochainComplex.filtrationFunctorMap_id]

/-- A composite of morphisms of DG right modules induces the composite of the morphisms of
filtered complexes. -/
@[simp]
theorem indexFiltrationCoefficientMap_comp (f : DGRightModuleHom hM hN)
    (g : DGRightModuleHom hN hK) :
    m.indexFiltrationCoefficientMap hM hK (g.comp f) =
      m.indexFiltrationCoefficientMap hM hN f ≫ m.indexFiltrationCoefficientMap hN hK g := by
  rw [indexFiltrationCoefficientMap, CochainComplex.filtrationFunctorMap_congr
    (m.twistedCochainComplexMap_comp hM hN hK f g), CochainComplex.filtrationFunctorMap_comp _ _
      (m.factors_twistedIndexSubobject_twistedCochainComplexMap hM hN f)
      (m.factors_twistedIndexSubobject_twistedCochainComplexMap hN hK g)]
  rfl

/-! ### The morphism of index spectral sequences -/

/-- **The morphism of index spectral sequences of a morphism of DG coefficients**: the morphism of
spectral sequences induced by the morphism of filtered complexes
`TauCeti.TwistingCocycle.indexFiltrationCoefficientMap`. -/
noncomputable def indexSpectralSequenceCoefficientMap (f : DGRightModuleHom hM hN) :
    m.indexSpectralSequence dM hM ⟶ m.indexSpectralSequence dN hN :=
  Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
    (CochainComplex.spectralObjectMap (m.indexFiltrationCoefficientMap hM hN f))

/-- `indexSpectralSequenceCoefficientMap` is the morphism of spectral sequences of
`indexFiltrationCoefficientMap`. -/
theorem indexSpectralSequenceCoefficientMap_eq (f : DGRightModuleHom hM hN) :
    m.indexSpectralSequenceCoefficientMap hM hN f =
      Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
        (CochainComplex.spectralObjectMap (m.indexFiltrationCoefficientMap hM hN f)) :=
  (rfl)

/-- The identity of a DG right module induces the identity of the index spectral sequence. -/
@[simp]
theorem indexSpectralSequenceCoefficientMap_id :
    m.indexSpectralSequenceCoefficientMap hM hM (DGRightModuleHom.id hM) = 𝟙 _ := by
  rw [indexSpectralSequenceCoefficientMap_eq, indexFiltrationCoefficientMap_id,
    CochainComplex.spectralObjectMap_id, Abelian.SpectralObject.spectralSequenceMap_id]

/-- A composite of morphisms of DG right modules induces the composite of the morphisms of index
spectral sequences. -/
@[simp]
theorem indexSpectralSequenceCoefficientMap_comp (f : DGRightModuleHom hM hN)
    (g : DGRightModuleHom hN hK) :
    m.indexSpectralSequenceCoefficientMap hM hK (g.comp f) =
      m.indexSpectralSequenceCoefficientMap hM hN f ≫
        m.indexSpectralSequenceCoefficientMap hN hK g := by
  rw [indexSpectralSequenceCoefficientMap_eq, indexFiltrationCoefficientMap_comp,
    CochainComplex.spectralObjectMap_comp, Abelian.SpectralObject.spectralSequenceMap_comp]
  rfl

/-! ### Quasi-isomorphisms of coefficients -/

/-- The restriction `F_p → F_p` of the morphism of twisted complexes induced by `f` to the pieces
of the index filtration, read on the stages `twistedIndexCochainComplex`. -/
private noncomputable def stageMap (f : DGRightModuleHom hM hN) (p : ℤ) :
    m.twistedIndexCochainComplex hM p ⟶ m.twistedIndexCochainComplex hN p :=
  (m.twistedIndexFiltrationFunctorObjIso dM hM p).inv ≫
    (m.indexFiltrationCoefficientMap hM hN f).app p ≫
      (m.twistedIndexFiltrationFunctorObjIso dN hN p).hom

@[reassoc]
private theorem stageMap_comp_ι (f : DGRightModuleHom hM hN) (p : ℤ) :
    m.stageMap hM hN f p ≫ m.twistedIndexCochainComplexι hN p =
      m.twistedIndexCochainComplexι hM p ≫ m.twistedCochainComplexMap hM hN f := by
  rw [stageMap, Category.assoc, Iso.inv_comp_eq]
  simp

/-- On the underlying families of coefficients, the stage map applies `f` to every coefficient. -/
private theorem twistedIndexCochainComplexXEquiv_stageMap_f_apply (f : DGRightModuleHom hM hN)
    (p n : ℤ) (x : (m.twistedIndexCochainComplex hM p).X n) :
    (m.twistedIndexCochainComplexXEquiv hN p n (((m.stageMap hM hN f p).f n).hom x) : P → N) =
      f ∘ (m.twistedIndexCochainComplexXEquiv hM p n x : P → M) := by
  have e := congrArg (fun φ ↦ (twistedCochainComplexXEquiv m.mem_graded m.twisting hN n
    ((φ.f n).hom x) : P → N)) (m.stageMap_comp_ι hM hN f p)
  simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    twistedIndexCochainComplexι_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply] using e

/-- The stage maps commute with the inclusions `F_p ⟶ F_{p+1}`. -/
private theorem stageMap_comp_twistedIndexCochainComplexMap (f : DGRightModuleHom hM hN) (p : ℤ) :
    m.stageMap hM hN f p ≫ m.twistedIndexCochainComplexMap hN (Int.le_add_one le_rfl) =
      m.twistedIndexCochainComplexMap hM (Int.le_add_one le_rfl) ≫
        m.stageMap hM hN f (p + 1) := by
  rw [← cancel_mono (m.twistedIndexCochainComplexι hN (p + 1))]
  simp only [Category.assoc, twistedIndexCochainComplexMap_ι, stageMap_comp_ι,
    twistedIndexCochainComplexMap_ι_assoc]

/-- The stage maps commute with the restrictions `F_p ⟶ ℳ ⊗ ⟨P_p⟩` to the generators of index
`p`, the coefficient map acting on the graded piece. -/
private theorem stageMap_comp_twistedIndexCochainComplexProj (f : DGRightModuleHom hM hN)
    (p : ℤ) :
    m.stageMap hM hN f p ≫ m.twistedIndexCochainComplexProj dN hN p =
      m.twistedIndexCochainComplexProj dM hM p ≫
        (0 : TwistingCocycle 𝒜 d {x // ind x = p} fun x ↦ ind x).twistedCochainComplexMap
          hM hN f :=
  (0 : TwistingCocycle 𝒜 d {x // ind x = p} fun x ↦ ind x).twistedCochainComplex_hom_ext hN
    fun n x ↦ by
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        twistedIndexCochainComplexProj_f_apply,
        twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply,
        twistedIndexCochainComplexXEquiv_stageMap_f_apply]
      ext y
      simp only [LinearMap.funLeft_apply, Function.comp_apply]

/-- A quasi-isomorphism of coefficients restricts to quasi-isomorphisms of the stages, by
induction along the index filtration from a stage below all indices. -/
private theorem quasiIso_stageMap {f : DGRightModuleHom hM hN} (hf : f.IsQuasiIso) (p : ℤ) :
    QuasiIso (m.stageMap hM hN f p) := by
  obtain ⟨a, ha⟩ := Finite.exists_ge ind
  -- Below all indices both stages vanish, so the stage map is an isomorphism.
  have hbot : ∀ q, (∀ x, q < ind x) → QuasiIso (m.stageMap hM hN f q) := fun q hq ↦ by
    have : IsIso (m.stageMap hM hN f q) := isIso_of_source_target_iso_zero _
      ((m.isZero_twistedIndexFiltrationFunctor_obj dM hM hq).of_iso
        (m.twistedIndexFiltrationFunctorObjIso dM hM q).symm).isoZero
      ((m.isZero_twistedIndexFiltrationFunctor_obj dN hN hq).of_iso
        (m.twistedIndexFiltrationFunctorObjIso dN hN q).symm).isoZero
    infer_instance
  rcases lt_or_ge p (a - 1) with hp | hp
  · exact hbot p fun x ↦ by linarith [ha x]
  induction p, hp using Int.leInduction with
  | base => exact hbot (a - 1) fun x ↦ by linarith [ha x]
  | succ q _ ih =>
    -- The short exact sequences `F_q ⟶ F_{q+1} ⟶ F_{q+1} / F_q` for `ℳ` and `𝒩`.
    let S₁ := ShortComplex.mk (m.twistedIndexCochainComplexMap hM (Int.le_add_one (le_refl q)))
      (m.twistedIndexCochainComplexProj dM hM (q + 1)) (m.twistedIndexMap_comp_proj dM hM q)
    let S₂ := ShortComplex.mk (m.twistedIndexCochainComplexMap hN (Int.le_add_one (le_refl q)))
      (m.twistedIndexCochainComplexProj dN hN (q + 1)) (m.twistedIndexMap_comp_proj dN hN q)
    have hS₁ : S₁.ShortExact := by
      have := m.twistedIndexShortComplex_shortExact dM hM q
      rwa [twistedIndexShortComplex_def] at this
    have hS₂ : S₂.ShortExact := by
      have := m.twistedIndexShortComplex_shortExact dN hN q
      rwa [twistedIndexShortComplex_def] at this
    -- The coefficient map is a morphism between them, a quasi-isomorphism on the graded piece.
    let m₀ : TwistingCocycle 𝒜 d {x // ind x = q + 1} fun x ↦ ind x := 0
    let φ : S₁ ⟶ S₂ :=
      { τ₁ := m.stageMap hM hN f q
        τ₂ := m.stageMap hM hN f (q + 1)
        τ₃ := m₀.twistedCochainComplexMap hM hN f
        comm₁₂ := m.stageMap_comp_twistedIndexCochainComplexMap hM hN f q
        comm₂₃ := m.stageMap_comp_twistedIndexCochainComplexProj hM hN f (q + 1) }
    exact HomologicalComplex.HomologySequence.quasiIso_τ₂ φ hS₁ hS₂ ih
      (m₀.quasiIso_twistedCochainComplexMap hM hN hf)

/-- **A quasi-isomorphism of coefficients is a quasi-isomorphism on every piece of the index
filtration**: if `f : ℳ → 𝒩` is a quasi-isomorphism of DG right modules, the induced morphism
`F_p → F_p` between the pieces of the index filtrations of the twisted complexes is a
quasi-isomorphism for every `p : EInt`. -/
theorem quasiIso_indexFiltrationCoefficientMap_app {f : DGRightModuleHom hM hN}
    (hf : f.IsQuasiIso) (a : EInt) :
    QuasiIso ((m.indexFiltrationCoefficientMap hM hN f).app a) := by
  have := m.quasiIso_twistedCochainComplexMap hM hN hf
  refine CochainComplex.quasiIso_filtrationFunctorMap_app _ _ (fun p ↦ ?_) a
  have e : (m.indexFiltrationCoefficientMap hM hN f).app p =
      (m.twistedIndexFiltrationFunctorObjIso dM hM p).hom ≫ m.stageMap hM hN f p ≫
        (m.twistedIndexFiltrationFunctorObjIso dN hN p).inv := by
    simp only [stageMap, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have := m.quasiIso_stageMap hM hN hf p
  rw [← indexFiltrationCoefficientMap_eq, e]
  infer_instance

/-- **A quasi-isomorphism of coefficients induces an isomorphism of index spectral sequences**,
from the first page on: if `f : ℳ → 𝒩` is a quasi-isomorphism of DG right modules, the morphism
of index spectral sequences of the twisted complexes `ℳ ⊗ ⟨P⟩ → 𝒩 ⊗ ⟨P⟩` is an isomorphism. -/
theorem isIso_indexSpectralSequenceCoefficientMap {f : DGRightModuleHom hM hN}
    (hf : f.IsQuasiIso) : IsIso (m.indexSpectralSequenceCoefficientMap hM hN f) := by
  have := m.quasiIso_indexFiltrationCoefficientMap_app hM hN hf
  rw [indexSpectralSequenceCoefficientMap_eq]
  infer_instance

/-! ### Coefficients with cohomology bounded on one side -/

/-- **The index filtration of coefficients with cohomology bounded above.** Over a DG algebra
concentrated in cohomological degrees `≤ 0`, if the cohomology of the coefficients vanishes in every
degree `> 0`, then the graded piece `F_{i+1} / F_i` of the index filtration has no cohomology in
each degree `k` with `0 < k + i + 1`. This is the homological form of
`TauCeti.TwistingCocycle.isZero_homology_cokernel_twistedIndexSubobject`, which asks the
coefficients themselves to vanish in degrees `> 0`. -/
theorem isZero_homology_cokernel_twistedIndexSubobject_of_cohomologyGrading_eq_bot
    (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) (hℳ : ∀ k, 0 < k → hM.cohomologyGrading k = ⊥) {i k : ℤ}
    (hik : 0 < k + (i + 1)) :
    IsZero ((cokernel (Subobject.ofLE (m.twistedIndexSubobject hM i)
      (m.twistedIndexSubobject hM (i + 1))
      (m.twistedIndexSubobject_mono hM (Int.le_add_one le_rfl)))).homology k) := by
  -- The graded piece is the twisted complex of the zero cocycle on the generators of index
  -- `i + 1`. The inclusion of the canonical truncation `τ^{≤ 0} ℳ`, which vanishes in degrees
  -- `> 0`, is a quasi-isomorphism, hence so is the map it induces on that twisted complex.
  let m₀ : TwistingCocycle 𝒜 d {x // ind x = i + 1} fun x ↦ ind x := 0
  let N := (DGRightModuleCat.of hM).truncLE h𝒜 0
  let f : DGRightModuleHom N.isDGRightModule hM := (DGRightModuleCat.of hM).ιTruncLE h𝒜 0
  have := m₀.quasiIso_twistedCochainComplexMap N.isDGRightModule hM
    (f := f) (DGRightModuleCat.isQuasiIso_ιTruncLE hℳ)
  refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor _ _ k).mapIso
    ((CochainComplex.cokernelFiltrationFunctorMapIso _ _ _ ≪≫
      Subobject.cokernelOfLEIsoOfEq (CochainComplex.filtrationEInt_coe _ i)
        (CochainComplex.filtrationEInt_coe _ (i + 1)) _ _).symm ≪≫
      m.twistedIndexCokernelIso dM hM i))
  refine IsZero.of_iso ?_ (asIso (HomologicalComplex.homologyMap
    (m₀.twistedCochainComplexMap N.isDGRightModule hM f) k)).symm
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (m₀.isZero_twistedCochainComplex_X N.isDGRightModule
      (fun _ hk ↦ DGRightModuleCat.truncLE_grading_eq_bot hk)
      fun x ↦ by rw [x.property]; exact hik)

/-- **The index filtration of coefficients with cohomology bounded below.** Over a DG algebra
concentrated in cohomological degrees `≤ 0`, if the cohomology of the coefficients vanishes in every
degree `< k₀`, then the stage `F_p` of the index filtration has no cohomology in each degree `k`
with `k + p < k₀`. This is the homological form of
`TauCeti.TwistingCocycle.isZero_homology_twistedIndexSubobject_of_add_lt`, which asks the
coefficients themselves to vanish in degrees `< k₀`. -/
theorem isZero_homology_twistedIndexSubobject_of_cohomologyGrading_eq_bot
    (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) {k₀ : ℤ} (hℳ : ∀ k < k₀, hM.cohomologyGrading k = ⊥)
    {p k : ℤ} (hpk : k + p < k₀) :
    IsZero ((m.twistedIndexSubobject hM p :
      CochainComplex (ModuleCat.{max uP uM} R) ℤ).homology k) := by
  -- The projection onto the quotient truncation `τ^{≥ k₀} ℳ`, which vanishes in degrees `< k₀`,
  -- is a quasi-isomorphism, hence so is the map it induces on the stages `F_p`.
  let N := (DGRightModuleCat.of hM).truncGE h𝒜 k₀
  let f : DGRightModuleHom hM N.isDGRightModule := (DGRightModuleCat.of hM).πTruncGE h𝒜 k₀
  have := m.quasiIso_indexFiltrationCoefficientMap_app hM N.isDGRightModule
    (f := f) (DGRightModuleCat.isQuasiIso_πTruncGE hℳ) p
  rw [← CochainComplex.filtrationFunctor_obj_coe _ (m.twistedIndexSubobject_mono hM)]
  refine IsZero.of_iso ?_ (asIso (HomologicalComplex.homologyMap
    ((m.indexFiltrationCoefficientMap hM N.isDGRightModule f).app p) k))
  rw [CochainComplex.filtrationFunctor_obj_coe]
  exact m.isZero_homology_twistedIndexSubobject_of_add_lt N.isDGRightModule
    (fun _ hk ↦ DGRightModuleCat.truncGE_grading_eq_bot hk) hpk

end TwistingCocycle

/-! ### Naturality of continuation maps -/

namespace ContinuationCocycle

variable {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}

/-- **The morphisms of filtered complexes of continuation cocycles and of coefficient morphisms
commute**: the continuation map acts on the generators and the coefficient map on the
coefficients. -/
@[reassoc]
theorem indexFiltrationMap_comp_indexFiltrationCoefficientMap (ν : ContinuationCocycle mP mQ)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) (f : DGRightModuleHom hM hN) :
    ν.indexFiltrationMap hM hν ≫ mQ.indexFiltrationCoefficientMap hM hN f =
      mP.indexFiltrationCoefficientMap hM hN f ≫ ν.indexFiltrationMap hN hν := by
  ext a : 2
  rw [← cancel_mono (CochainComplex.filtrationFunctorArrow _ _ a)]
  simp only [CochainComplex.filtrationFunctorArrow, NatTrans.comp_app, Category.assoc,
    TwistingCocycle.indexFiltrationCoefficientMap_app_comp, indexFiltrationMap_app_comp_assoc,
    indexFiltrationMap_app_comp, TwistingCocycle.indexFiltrationCoefficientMap_app_comp_assoc,
    continuationHom_twistedCochainComplexMap]

/-- **The morphisms of index spectral sequences of continuation cocycles and of coefficient
morphisms commute.** -/
@[reassoc]
theorem indexSpectralSequenceMap_comp_indexSpectralSequenceCoefficientMap
    (ν : ContinuationCocycle mP mQ) (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0)
    (f : DGRightModuleHom hM hN) :
    ν.indexSpectralSequenceMap hM hν ≫ mQ.indexSpectralSequenceCoefficientMap hM hN f =
      mP.indexSpectralSequenceCoefficientMap hM hN f ≫ ν.indexSpectralSequenceMap hN hν := by
  rw [indexSpectralSequenceMap_eq, indexSpectralSequenceMap_eq,
    TwistingCocycle.indexSpectralSequenceCoefficientMap_eq,
    TwistingCocycle.indexSpectralSequenceCoefficientMap_eq,
    ← Abelian.SpectralObject.spectralSequenceMap_comp,
    ← Abelian.SpectralObject.spectralSequenceMap_comp, ← CochainComplex.spectralObjectMap_comp,
    ← CochainComplex.spectralObjectMap_comp,
    indexFiltrationMap_comp_indexFiltrationCoefficientMap]

end ContinuationCocycle

end TauCeti
