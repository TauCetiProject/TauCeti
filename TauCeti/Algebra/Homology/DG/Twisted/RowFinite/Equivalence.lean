/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Homotopy.Basic

/-!
# Homologous row-finite twisting cocycles give homotopy equivalent complexes

This file bundles the coefficient continuation maps and coefficient homotopies of row-finite
continuation and parametrized cocycles as morphisms and homotopies of the coefficient complexes
`RowFiniteTwistingCocycle.coefficientCochainComplex`. It deduces that homologous row-finite
twisting cocycles give homotopy equivalent twisted complexes with coefficients in every DG right
module. The generator sets are arbitrary graded sets; no finiteness, one-sidedness or
boundedness hypothesis is used.

This is the row-finite form of `TauCeti.Homologous.homotopyEquiv`. Its typical use is the
comparison of twisted complexes built from different choices, such as different attaching
data of the cells of a CW complex.

Being homologous is an equivalence relation (`TauCeti.RowFiniteHomologous.refl`,
`TauCeti.RowFiniteHomologous.symm`, `TauCeti.RowFiniteHomologous.trans`), so comparisons of
several choices compose. The generators of two homologous cocycles may live in different
universes, and relabelling the generators along an equivalence gives a homologous cocycle
(`TauCeti.RowFiniteHomologous.reindex`). Since the coefficient complexes of cocycles with
generators in different universes lie in different categories, the homotopy equivalence itself is
stated for generators in one universe; relabelling both cocycles along `Equiv.ulift.symm` moves
generators in `Type uP` and `Type uQ` into the common universe `Type (max uP uQ)` first.

## Main definitions

* `TauCeti.RowFiniteContinuationCocycle.continuationHom ν hM`: the coefficient continuation map
  of a row-finite continuation cocycle as a morphism of coefficient complexes.
* `TauCeti.RowFiniteParametrizedCocycle.homotopy η hM`: the homotopy between the morphisms of two
  row-finite continuation cocycles induced by a row-finite parametrized cocycle.
* `TauCeti.RowFiniteHomologous hA mP mQ`: row-finite continuation cocycles in both directions
  whose two composites are joined to the identity cocycles by parametrized cocycles.
* `TauCeti.RowFiniteHomologous.refl`, `TauCeti.RowFiniteHomologous.symm` and
  `TauCeti.RowFiniteHomologous.trans`: being homologous is an equivalence relation.
* `TauCeti.RowFiniteHomologous.reindex`: a cocycle is homologous to its relabelling along an
  equivalence of generators.
* `TauCeti.RowFiniteHomologous.homotopyEquiv`: the induced homotopy equivalence of coefficient
  complexes.

## Main results

* `TauCeti.RowFiniteHomologous.homP_coefficientHomotopy_differential` and
  `TauCeti.RowFiniteHomologous.homQ_coefficientHomotopy_differential`: the two composites of the
  continuation maps are homotopic to the identity on coefficient vectors.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 1.4, Definitions 1.10 and 1.11.
* B. Keller, *Deriving DG categories*, Section 6.1.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe uR uA uM uP uQ uS uP'

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}

open RowFiniteTwistingCocycle

section Morphisms

variable {P Q S : Type uP} {indP : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}
  {mP : RowFiniteTwistingCocycle 𝒜 d P indP} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
  {mS : RowFiniteTwistingCocycle 𝒜 d S indS}

/-! ### The morphism of a continuation cocycle -/

namespace RowFiniteContinuationCocycle

/-- The coefficient continuation map of a row-finite continuation cocycle, as a morphism of the
coefficient complexes of a DG right module. -/
def continuationHom (ν : RowFiniteContinuationCocycle mP mQ) (hM : IsDGRightModule hA ℳ dM) :
    mP.coefficientCochainComplex hM ⟶ mQ.coefficientCochainComplex hM :=
  coefficientCochainComplexHom hM ν.coefficientMap
    (LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦ by
      simpa only [add_zero] using ν.coefficientMap_mem_totalGrading hf)
    (LinearMap.ext fun f ↦ ν.coefficientMap_differential hM f)

/-- The components of the morphism of a continuation cocycle are its coefficient map. -/
@[simp]
theorem continuationHom_f_apply (ν : RowFiniteContinuationCocycle mP mQ)
    (hM : IsDGRightModule hA ℳ dM) (n : ℤ) (x : (mP.coefficientCochainComplex hM).X n) :
    (mQ.coefficientCochainComplexXEquiv hM n (((ν.continuationHom hM).f n).hom x) : Q →₀ M) =
      ν.coefficientMap (mP.coefficientCochainComplexXEquiv hM n x) :=
  coefficientCochainComplexXEquiv_coefficientCochainComplexHom_f_apply hM _ _ _ n x

/-- The identity continuation cocycle induces the identity morphism. -/
@[simp]
theorem continuationHom_refl (hM : IsDGRightModule hA ℳ dM) :
    (refl mP hA).continuationHom hM = 𝟙 (mP.coefficientCochainComplex hM) :=
  coefficientCochainComplex_hom_ext hM fun n x ↦ by
    rw [continuationHom_f_apply, coefficientMap_refl, LinearMap.id_apply,
      HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]

/-- The composite of continuation cocycles induces the composite of the morphisms. -/
@[simp]
theorem continuationHom_comp (ν : RowFiniteContinuationCocycle mP mQ)
    (μ : RowFiniteContinuationCocycle mQ mS) (hM : IsDGRightModule hA ℳ dM) :
    (ν.comp μ hA).continuationHom hM = ν.continuationHom hM ≫ μ.continuationHom hM :=
  coefficientCochainComplex_hom_ext hM fun n x ↦ by
    rw [continuationHom_f_apply, coefficientMap_comp, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, continuationHom_f_apply,
      continuationHom_f_apply]

/-- **Naturality of continuation maps**: the continuation map of a row-finite continuation cocycle
commutes with the coefficient maps of morphisms of DG right modules. -/
@[reassoc]
theorem coefficientCochainComplexMap_comp_continuationHom (ν : RowFiniteContinuationCocycle mP mQ)
    {N : Type uM} [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩] {dN : N →ₗ[R] N}
    (hM : IsDGRightModule hA ℳ dM) (hN : IsDGRightModule hA 𝒩 dN) (f : DGRightModuleHom hM hN) :
    mP.coefficientCochainComplexMap hM hN f ≫ ν.continuationHom hN =
      ν.continuationHom hM ≫ mQ.coefficientCochainComplexMap hM hN f := by
  ext n x
  apply (mQ.coefficientCochainComplexXEquiv hN n).injective
  apply Subtype.ext
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    continuationHom_f_apply, coefficientCochainComplexXEquiv_coefficientCochainComplexMap_f_apply]
  exact ν.coefficientMap_mapRange f.toLinearMap _

end RowFiniteContinuationCocycle

/-! ### The homotopy of a parametrized cocycle -/

namespace RowFiniteParametrizedCocycle

variable {ν₀ ν₁ : RowFiniteContinuationCocycle mP mQ}

/-- A row-finite parametrized cocycle between continuation cocycles `ν₀` and `ν₁` is a homotopy
between their morphisms of coefficient complexes, whose components are the coefficient
homotopy. -/
def homotopy (η : RowFiniteParametrizedCocycle ν₀ ν₁) (hM : IsDGRightModule hA ℳ dM) :
    Homotopy (ν₁.continuationHom hM) (ν₀.continuationHom hM) :=
  coefficientCochainComplexHomotopy hM _ _ _ _ (η.coefficientHomotopy ℳ)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦ by
      simpa only [sub_eq_add_neg] using η.coefficientHomotopy_mem_totalGrading hf)
    (LinearMap.ext fun f ↦ by
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        η.coefficientHomotopy_differential hM, sub_add_cancel])

/-- The component `X (j + 1) ⟶ X j` of the homotopy of a parametrized cocycle is its coefficient
homotopy. -/
@[simp]
theorem homotopy_hom_apply (η : RowFiniteParametrizedCocycle ν₀ ν₁)
    (hM : IsDGRightModule hA ℳ dM) (j : ℤ) (x : (mP.coefficientCochainComplex hM).X (j + 1)) :
    (mQ.coefficientCochainComplexXEquiv hM j (((η.homotopy hM).hom (j + 1) j).hom x) : Q →₀ M) =
      η.coefficientHomotopy ℳ (mP.coefficientCochainComplexXEquiv hM (j + 1) x) :=
  coefficientCochainComplexXEquiv_coefficientCochainComplexHomotopy_hom_apply hM _ _ _ _ _ _ _
    (j + 1) j (by omega) x

end RowFiniteParametrizedCocycle

end Morphisms

/-! ### Homologous row-finite twisting cocycles -/

section Homologous

variable {P : Type uP} {Q : Type uQ} {S : Type uS} {indP : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}
  {mP : RowFiniteTwistingCocycle 𝒜 d P indP} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
  {mS : RowFiniteTwistingCocycle 𝒜 d S indS}

/-- Two row-finite twisting cocycles `mP` and `mQ` are **homologous** when there are
continuation cocycles `ν : mP → mQ` and `ν' : mQ → mP` whose two composites are joined to the
identity cocycles by parametrized cocycles. The generators of `mP` and `mQ` may live in different
universes. -/
structure RowFiniteHomologous (hA : IsDGAlgebra 𝒜 d) (mP : RowFiniteTwistingCocycle 𝒜 d P indP)
    (mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ) where
  /-- The continuation cocycle from `mP` to `mQ`. -/
  ν : RowFiniteContinuationCocycle mP mQ
  /-- The continuation cocycle from `mQ` to `mP`. -/
  ν' : RowFiniteContinuationCocycle mQ mP
  /-- The composite `ν ν'` is homotopic to the identity cocycle of `mP`. -/
  homP : RowFiniteParametrizedCocycle (RowFiniteContinuationCocycle.refl mP hA) (ν.comp ν' hA)
  /-- The composite `ν' ν` is homotopic to the identity cocycle of `mQ`. -/
  homQ : RowFiniteParametrizedCocycle (RowFiniteContinuationCocycle.refl mQ hA) (ν'.comp ν hA)

namespace RowFiniteHomologous

variable (hA) in
/-- Every row-finite twisting cocycle is homologous to itself, through its identity cocycle. -/
def refl (m : RowFiniteTwistingCocycle 𝒜 d P indP) : RowFiniteHomologous hA m m where
  ν := .refl m hA
  ν' := .refl m hA
  homP := .ofEq (RowFiniteContinuationCocycle.refl_comp _ hA).symm
  homQ := .ofEq (RowFiniteContinuationCocycle.refl_comp _ hA).symm

@[simp]
theorem refl_ν (m : RowFiniteTwistingCocycle 𝒜 d P indP) :
    (refl hA m).ν = .refl m hA :=
  (rfl)

@[simp]
theorem refl_ν' (m : RowFiniteTwistingCocycle 𝒜 d P indP) :
    (refl hA m).ν' = .refl m hA :=
  (rfl)

@[simp]
theorem refl_homP_h (m : RowFiniteTwistingCocycle 𝒜 d P indP) : (refl hA m).homP.h = 0 :=
  RowFiniteParametrizedCocycle.ofEq_h _

@[simp]
theorem refl_homQ_h (m : RowFiniteTwistingCocycle 𝒜 d P indP) : (refl hA m).homQ.h = 0 :=
  RowFiniteParametrizedCocycle.ofEq_h _

/-- Being homologous is symmetric: exchange the two continuation cocycles. -/
def symm (H : RowFiniteHomologous hA mP mQ) : RowFiniteHomologous hA mQ mP where
  ν := H.ν'
  ν' := H.ν
  homP := H.homQ
  homQ := H.homP

@[simp]
theorem symm_ν (H : RowFiniteHomologous hA mP mQ) : H.symm.ν = H.ν' :=
  (rfl)

@[simp]
theorem symm_ν' (H : RowFiniteHomologous hA mP mQ) : H.symm.ν' = H.ν :=
  (rfl)

@[simp]
theorem symm_homP_h (H : RowFiniteHomologous hA mP mQ) : H.symm.homP.h = H.homQ.h :=
  (rfl)

@[simp]
theorem symm_homQ_h (H : RowFiniteHomologous hA mP mQ) : H.symm.homQ.h = H.homP.h :=
  (rfl)

/-- Two composites `ν₁ ν₂ ν₂' ν₁'`, with `ν₂ ν₂'` joined to the identity by `η`, are joined to
`ν₁ ν₁'` through `η` placed between `ν₁` and `ν₁'`. -/
private def compCompParametrized {ν₁ : RowFiniteContinuationCocycle mP mQ}
    {ν₁' : RowFiniteContinuationCocycle mQ mP} {ν₂ : RowFiniteContinuationCocycle mQ mS}
    {ν₂' : RowFiniteContinuationCocycle mS mQ}
    (η : RowFiniteParametrizedCocycle (RowFiniteContinuationCocycle.refl mQ hA) (ν₂.comp ν₂' hA)) :
    RowFiniteParametrizedCocycle (ν₁.comp ν₁' hA) ((ν₁.comp ν₂ hA).comp (ν₂'.comp ν₁' hA) hA) :=
  ((η.compRight ν₁' hA).compLeft ν₁ hA).copyEndpoints
    (by rw [RowFiniteContinuationCocycle.refl_comp])
    (by simp only [RowFiniteContinuationCocycle.comp_assoc])

/-- Being homologous is transitive: compose the continuation cocycles in both directions. -/
def trans (H₁ : RowFiniteHomologous hA mP mQ) (H₂ : RowFiniteHomologous hA mQ mS) :
    RowFiniteHomologous hA mP mS where
  ν := H₁.ν.comp H₂.ν hA
  ν' := H₂.ν'.comp H₁.ν' hA
  homP := H₁.homP.trans (compCompParametrized H₂.homP)
  homQ := H₂.homQ.trans (compCompParametrized H₁.homQ)

@[simp]
theorem trans_ν (H₁ : RowFiniteHomologous hA mP mQ) (H₂ : RowFiniteHomologous hA mQ mS) :
    (H₁.trans H₂).ν = H₁.ν.comp H₂.ν hA :=
  (rfl)

@[simp]
theorem trans_ν' (H₁ : RowFiniteHomologous hA mP mQ) (H₂ : RowFiniteHomologous hA mQ mS) :
    (H₁.trans H₂).ν' = H₂.ν'.comp H₁.ν' hA :=
  (rfl)

/-- The homotopy rows of `homP` of a composite: those of `H₁.homP`, plus those of `H₂.homP`
placed between `H₁.ν` and `H₁.ν'`. -/
@[simp]
theorem trans_homP_h (H₁ : RowFiniteHomologous hA mP mQ) (H₂ : RowFiniteHomologous hA mQ mS) :
    (H₁.trans H₂).homP.h =
      H₁.homP.h + ((H₂.homP.compRight H₁.ν' hA).compLeft H₁.ν hA).h := by
  simp only [trans, compCompParametrized, RowFiniteParametrizedCocycle.trans_h,
    RowFiniteParametrizedCocycle.copyEndpoints_h]

/-- The homotopy rows of `homQ` of a composite: those of `H₂.homQ`, plus those of `H₁.homQ`
placed between `H₂.ν'` and `H₂.ν`. -/
@[simp]
theorem trans_homQ_h (H₁ : RowFiniteHomologous hA mP mQ) (H₂ : RowFiniteHomologous hA mQ mS) :
    (H₁.trans H₂).homQ.h =
      H₂.homQ.h + ((H₁.homQ.compRight H₂.ν hA).compLeft H₂.ν' hA).h := by
  simp only [trans, compCompParametrized, RowFiniteParametrizedCocycle.trans_h,
    RowFiniteParametrizedCocycle.copyEndpoints_h]

variable (hA) in
/-- **Relabelling generators gives a homologous cocycle.** A row-finite twisting cocycle is
homologous to its relabelling along an equivalence of generators, through the continuation
cocycles of the relabellings in both directions, whose composites are the identity cocycles. In
particular every cocycle is homologous to its copy on generators in a higher universe. -/
def reindex (m : RowFiniteTwistingCocycle 𝒜 d P indP) {P' : Type uP'} {ind' : P' → ℤ}
    (e : P ≃ P') (hind : ∀ x, ind' (e x) = indP x) :
    RowFiniteHomologous hA m (m.reindex e hind) where
  ν := .ofMapDomain e hind (m.reindex_m_apply_equiv e hind) hA
  ν' := .ofMapDomain e.symm (fun y ↦ by rw [← hind, e.apply_symm_apply])
    (fun y ↦ (m.mapDomain_symm_reindex_m e hind y).symm) hA
  homP := .ofEq (RowFiniteContinuationCocycle.ext fun x y ↦ by simp)
  homQ := .ofEq (RowFiniteContinuationCocycle.ext fun x y ↦ by simp)

@[simp]
theorem reindex_ν (m : RowFiniteTwistingCocycle 𝒜 d P indP) {P' : Type uP'} {ind' : P' → ℤ}
    (e : P ≃ P') (hind : ∀ x, ind' (e x) = indP x) (x : P) :
    (reindex hA m e hind).ν.ν x = Finsupp.single (e x) 1 :=
  RowFiniteContinuationCocycle.ofMapDomain_ν _ _ _ _ x

@[simp]
theorem reindex_ν' (m : RowFiniteTwistingCocycle 𝒜 d P indP) {P' : Type uP'} {ind' : P' → ℤ}
    (e : P ≃ P') (hind : ∀ x, ind' (e x) = indP x) (y : P') :
    (reindex hA m e hind).ν'.ν y = Finsupp.single (e.symm y) 1 :=
  RowFiniteContinuationCocycle.ofMapDomain_ν _ _ _ _ y

@[simp]
theorem reindex_homP_h (m : RowFiniteTwistingCocycle 𝒜 d P indP) {P' : Type uP'}
    {ind' : P' → ℤ} (e : P ≃ P') (hind : ∀ x, ind' (e x) = indP x) :
    (reindex hA m e hind).homP.h = 0 :=
  RowFiniteParametrizedCocycle.ofEq_h _

@[simp]
theorem reindex_homQ_h (m : RowFiniteTwistingCocycle 𝒜 d P indP) {P' : Type uP'}
    {ind' : P' → ℤ} (e : P ≃ P') (hind : ∀ x, ind' (e x) = indP x) :
    (reindex hA m e hind).homQ.h = 0 :=
  RowFiniteParametrizedCocycle.ofEq_h _

/-- The homotopy of `homP` joins `ν' ∘ ν` to the identity on coefficient vectors of `mP`:
`D (h x) + h (D x) = ν' (ν x) - x`. -/
theorem homP_coefficientHomotopy_differential (H : RowFiniteHomologous hA mP mQ)
    (hM : IsDGRightModule hA ℳ dM) (x : P →₀ M) :
    mP.coefficientDifferential hM (H.homP.coefficientHomotopy ℳ x) +
        H.homP.coefficientHomotopy ℳ (mP.coefficientDifferential hM x) =
      H.ν'.coefficientMap (H.ν.coefficientMap x) - x := by
  rw [H.homP.coefficientHomotopy_differential hM, RowFiniteContinuationCocycle.coefficientMap_comp,
    RowFiniteContinuationCocycle.coefficientMap_refl, LinearMap.comp_apply, LinearMap.id_apply]

/-- The homotopy of `homQ` joins `ν ∘ ν'` to the identity on coefficient vectors of `mQ`:
`D (h y) + h (D y) = ν (ν' y) - y`. -/
theorem homQ_coefficientHomotopy_differential (H : RowFiniteHomologous hA mP mQ)
    (hM : IsDGRightModule hA ℳ dM) (y : Q →₀ M) :
    mQ.coefficientDifferential hM (H.homQ.coefficientHomotopy ℳ y) +
        H.homQ.coefficientHomotopy ℳ (mQ.coefficientDifferential hM y) =
      H.ν.coefficientMap (H.ν'.coefficientMap y) - y := by
  rw [H.homQ.coefficientHomotopy_differential hM, RowFiniteContinuationCocycle.coefficientMap_comp,
    RowFiniteContinuationCocycle.coefficientMap_refl, LinearMap.comp_apply, LinearMap.id_apply]

end RowFiniteHomologous

end Homologous

section HomotopyEquiv

variable {P Q : Type uP} {indP : P → ℤ} {indQ : Q → ℤ}
  {mP : RowFiniteTwistingCocycle 𝒜 d P indP} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}

namespace RowFiniteHomologous

/-- **Homologous row-finite twisting cocycles give homotopy equivalent twisted complexes**: for
every DG right module, the coefficient complexes of `mP` and `mQ` are homotopy equivalent. -/
def homotopyEquiv (H : RowFiniteHomologous hA mP mQ) (hM : IsDGRightModule hA ℳ dM) :
    HomotopyEquiv (mP.coefficientCochainComplex hM) (mQ.coefficientCochainComplex hM) where
  hom := H.ν.continuationHom hM
  inv := H.ν'.continuationHom hM
  homotopyHomInvId := by
    have := H.homP.homotopy hM
    rwa [RowFiniteContinuationCocycle.continuationHom_refl,
      RowFiniteContinuationCocycle.continuationHom_comp] at this
  homotopyInvHomId := by
    have := H.homQ.homotopy hM
    rwa [RowFiniteContinuationCocycle.continuationHom_refl,
      RowFiniteContinuationCocycle.continuationHom_comp] at this

@[simp]
theorem homotopyEquiv_hom (H : RowFiniteHomologous hA mP mQ) (hM : IsDGRightModule hA ℳ dM) :
    (H.homotopyEquiv hM).hom = H.ν.continuationHom hM :=
  (rfl)

@[simp]
theorem homotopyEquiv_inv (H : RowFiniteHomologous hA mP mQ) (hM : IsDGRightModule hA ℳ dM) :
    (H.homotopyEquiv hM).inv = H.ν'.continuationHom hM :=
  (rfl)

end RowFiniteHomologous

end HomotopyEquiv

end TauCeti
