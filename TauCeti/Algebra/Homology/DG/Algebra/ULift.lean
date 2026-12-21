/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.CochainComplex
public import TauCeti.Algebra.Module.ULift
public import TauCeti.RingTheory.GradedAlgebra.ULift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Universe lifts of differential graded algebras

This file transports a graded algebra, its differential, and its morphisms across the native
`ULift` equivalences. It contains the single-DG-algebra infrastructure; tensor-specific
comparisons belong in the tensor-product modules.

## Main results

* `TauCeti.uliftRestrictScalarsFunctor`: restriction of scalars along `ULift.ringEquiv` on cochain
  complexes.
* `TauCeti.isDGAlgebra_uliftGrading`: transport a DG algebra to lifted scalars and
  carrier.
* `TauCeti.IsDGAlgebra.uliftCochainIso`: compare the original cochain complex, after scalar
  restriction, with the native complex of the lifted DG algebra.
* `TauCeti.DGAlgHom.ulift`: transport a DG algebra morphism to the lifted DG algebras.
* `TauCeti.DGAlgHom.uliftCochainIso_natural`: naturality of the cochain comparison.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uB uC uLift v

variable {S : Type uR} {M : Type uA} {N : Type uB}
  [CommRing S] [Ring M] [Algebra S M]

attribute [local instance] ULift.algebra'

variable (S) in
/-- Restriction of scalars along `ULift.ringEquiv`, applied termwise to cochain complexes. -/
noncomputable abbrev uliftRestrictScalarsFunctor :
    CochainComplex (ModuleCat.{v} S) ℤ ⥤ CochainComplex (ModuleCat.{v} (ULift.{uLift} S)) ℤ :=
  (ModuleCat.restrictScalars (ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom
    ).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The transported grading and differential form a DG algebra. -/
theorem isDGAlgebra_uliftGrading (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) :
    IsDGAlgebra (uliftGrading.{uR, uA, uLift} 𝓜)
      (LinearMap.ulift.{uR, uA, uA, uLift} dM) where
  map_mem := by
    intro p x hx
    rw [mem_uliftGrading_iff] at hx ⊢
    rw [LinearMap.down_ulift_apply]
    exact h.map_mem hx
  sq_zero := by
    intro x
    apply ULift.ext
    rw [LinearMap.down_ulift_apply, LinearMap.down_ulift_apply]
    exact h.sq_zero x.down
  leibniz := by
    intro p a ha b
    rw [mem_uliftGrading_iff] at ha
    apply ULift.ext
    simp only [LinearMap.down_ulift_apply, ULift.add_down, ULift.mul_down, ULift.smul_down]
    exact h.leibniz ha b.down

/-- Compare one homogeneous component before and after the carrier lift. -/
private noncomputable def uliftPieceEquiv {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜] (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (ModuleCat.of S (ULift.{max uR uLift} (𝓜 p))) ≃ₗ[ULift.{max uR uA uLift} S]
      uliftGrading.{uR, uA, max uR uA uLift} 𝓜 p where
  toFun x := ⟨ULift.up x.down.val, (mem_uliftGrading_iff 𝓜 p _).2 x.down.property⟩
  invFun x := ULift.up ⟨x.val.down, (mem_uliftGrading_iff 𝓜 p _).1 x.property⟩
  -- Each field compares `ULift.up`/`ULift.down` and subtype values, which are definitionally
  -- inverse and act componentwise.
  left_inv x := by
    apply ULift.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    apply ULift.ext
    rfl
  map_add' x y := by
    apply Subtype.ext
    apply ULift.ext
    rfl
  map_smul' r x := by
    apply Subtype.ext
    apply ULift.ext
    rfl

namespace IsDGAlgebra

/-- Identify a term of the scalar-restricted underlying complex with its lifted native term. -/
noncomputable def uliftDegreeIso {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (h.toCochainComplex.{uR, uA, max uR uLift}.X p) ≅
      (nativeCochainComplex
        (isDGAlgebra_uliftGrading.{uR, uA, max uR uA uLift} 𝓜 h)).X p :=
  (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).mapIso
    (eqToIso (h.toCochainComplex_X.{uR, uA, max uR uLift} p)) ≪≫
    (uliftPieceEquiv.{uR, uA, uLift} (𝓜 := 𝓜) p).toModuleIso ≪≫
    (eqToIso (gradedCochainComplex_X p)).symm

/-- The degreewise lift comparison lowers to the original homogeneous component. -/
theorem uliftDegreeIso_down {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ)
    (x : (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (h.toCochainComplex.{uR, uA, max uR uLift}.X p)) :
    ((gradedCochainComplexXEquiv p
      ((uliftDegreeIso.{uR, uA, uLift} h p).hom x)).val).down =
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
          (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} p)) x).down.val := by
  rw [gradedCochainComplexXEquiv_apply]
  dsimp only [uliftDegreeIso]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  repeat rw [ModuleCat.comp_apply]
  rw [← eqToIso.hom (gradedCochainComplex_X p), ModuleCat.hom_inv_apply]
  -- Both sides now lower the same element; `uliftPieceEquiv` acts by `ULift.up`/`ULift.down`.
  rfl

/-- The original differential formula remains valid after restricting scalars. -/
private theorem restrictScalars_d_down {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ)
    (x : (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (h.toCochainComplex.{uR, uA, max uR uLift}.X p)) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
        (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} (p + 1)))
          ((ModuleCat.restrictScalars
            (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
              (h.toCochainComplex.{uR, uA, max uR uLift}.d p (p + 1)) x)).down.val =
      dM ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
          (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} p)) x).down.val := by
  let F := ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom
  let E := F.mapIso (eqToIso (h.toCochainComplex_X.{uR, uA, max uR uLift} p))
  let y := E.hom x
  have hx : E.inv y = x := ModuleCat.inv_hom_apply E x
  have key := h.toCochainComplex_d_apply.{uR, uA, max uR uLift} p y.down
  rw [← hx]
  -- Name the mapped term through `E` so the public `toCochainComplex_d_apply` lemma matches.
  change (F.map (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} (p + 1)))
    (F.map (h.toCochainComplex.{uR, uA, max uR uLift}.d p (p + 1)) (E.inv y))).down.val =
      dM (E.hom (E.inv y)).down.val
  rw [ModuleCat.hom_inv_apply]
  exact key

/-- The degreewise carrier lift comparison commutes with differentials. -/
private theorem uliftDegreeIso_comm {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
        (h.toCochainComplex.{uR, uA, max uR uLift}.d p (p + 1)) ≫
      (uliftDegreeIso.{uR, uA, uLift} h (p + 1)).hom =
    (uliftDegreeIso.{uR, uA, uLift} h p).hom ≫
      (nativeCochainComplex
        (isDGAlgebra_uliftGrading.{uR, uA, max uR uA uLift} 𝓜 h)).d p (p + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (gradedCochainComplexXEquiv (p + 1)).injective
  apply Subtype.ext
  apply ULift.ext
  repeat rw [ModuleCat.comp_apply]
  rw [uliftDegreeIso_down, gradedCochainComplexXEquiv_d, LinearMap.down_ulift_apply,
    uliftDegreeIso_down]
  exact restrictScalars_d_down h p x

/-- Compare the scalar-restricted underlying complex with the lifted native complex. -/
noncomputable def uliftCochainIso {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj h.toCochainComplex.{uR, uA, max uR uLift} ≅
      nativeCochainComplex
        (isDGAlgebra_uliftGrading.{uR, uA, max uR uA uLift} 𝓜 h) :=
  HomologicalComplex.Hom.isoOfComponents (uliftDegreeIso.{uR, uA, uLift} h) fun i j hij ↦ by
    have heq : i + 1 = j := hij
    subst j
    exact (uliftDegreeIso_comm.{uR, uA, uLift} h i).symm

/-- The components of the carrier-lift cochain isomorphism are the degreewise lift maps. -/
@[simp]
theorem uliftCochainIso_hom_f {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ) :
    (uliftCochainIso.{uR, uA, uLift} h).hom.f p =
      (uliftDegreeIso.{uR, uA, uLift} h p).hom := (rfl)

/-- Evaluation of the inverse carrier-lift comparison after lowering. -/
theorem uliftCochainIso_inv_down {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ)
    (y : (nativeCochainComplex
      (isDGAlgebra_uliftGrading.{uR, uA, max uR uA uLift} 𝓜 h)).X p) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
        (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} p))
          ((uliftCochainIso.{uR, uA, uLift} h).inv.f p y)).down.val =
      (gradedCochainComplexXEquiv p y).val.down := by
  have key := (uliftDegreeIso_down.{uR, uA, uLift} h p
    ((uliftCochainIso.{uR, uA, uLift} h).inv.f p y)).symm
  have hy : (uliftDegreeIso.{uR, uA, uLift} h p).hom
      ((uliftCochainIso.{uR, uA, uLift} h).inv.f p y) = y := by
    dsimp only [uliftCochainIso]
    exact ModuleCat.hom_inv_apply (uliftDegreeIso.{uR, uA, uLift} h p) y
  rw [hy] at key
  exact key

end IsDGAlgebra

namespace DGAlgHom

open IsDGAlgebra

variable [Ring N] [Algebra S N]
  {𝓜 : ℤ → Submodule S M} {𝓝 : ℤ → Submodule S N}
  [GradedAlgebra 𝓜] [GradedAlgebra 𝓝]
  {dM : M →ₗ[S] M} {dN : N →ₗ[S] N}
  {hM : IsDGAlgebra 𝓜 dM} {hN : IsDGAlgebra 𝓝 dN}

/-- Transport a DG algebra map to lifted scalar and carrier universes. -/
noncomputable def ulift (f : DGAlgHom hM hN) :
    DGAlgHom (isDGAlgebra_uliftGrading.{uR, uA, uLift} 𝓜 hM)
      (isDGAlgebra_uliftGrading.{uR, uB, uLift} 𝓝 hN) where
  toAlgHom := f.toGradedAlgHom.toAlgHom.ulift
  map_mem := by
    intro p x hx
    rw [mem_uliftGrading_iff] at hx ⊢
    exact f.toGradedAlgHom.map_mem hx
  map_d' := by
    intro x
    apply ULift.ext
    -- The map being defined applies `AlgHom.ulift` of `f`; name it so its evaluation lemma applies.
    change (dN.ulift (AlgHom.ulift.{uLift, uLift, uLift} f.toGradedAlgHom.toAlgHom x)).down =
      (AlgHom.ulift.{uLift, uLift, uLift} f.toGradedAlgHom.toAlgHom (dM.ulift x)).down
    rw [LinearMap.down_ulift_apply, AlgHom.down_ulift_apply, AlgHom.down_ulift_apply,
      LinearMap.down_ulift_apply]
    exact f.map_d x.down

/-- The transported DG map evaluates to the original map after lowering. -/
@[simp]
theorem ulift_down (f : DGAlgHom hM hN) (x : ULift.{uLift} M) :
    (ulift.{uR, uA, uB, uLift} f x).down = f x.down := (rfl)

/-- Transporting the identity DG map gives the identity of the lifted DG algebra. -/
@[simp]
theorem ulift_id (hM : IsDGAlgebra 𝓜 dM) :
    ulift.{uR, uA, uA, uLift} (DGAlgHom.id hM) =
      DGAlgHom.id (isDGAlgebra_uliftGrading.{uR, uA, uLift} 𝓜 hM) :=
  DGAlgHom.ext fun x ↦ ULift.ext (by rw [ulift_down, DGAlgHom.id_apply, DGAlgHom.id_apply])

/-- Transporting DG maps respects composition. -/
theorem ulift_comp {P : Type uC} [Ring P] [Algebra S P] {𝓟 : ℤ → Submodule S P}
    [GradedAlgebra 𝓟] {dP : P →ₗ[S] P} {hP : IsDGAlgebra 𝓟 dP}
    (g : DGAlgHom hN hP) (f : DGAlgHom hM hN) :
    ulift.{uR, uA, uC, uLift} (g.comp f) =
      (ulift.{uR, uB, uC, uLift} g).comp (ulift.{uR, uA, uB, uLift} f) :=
  DGAlgHom.ext fun x ↦ ULift.ext (by
    rw [ulift_down, DGAlgHom.comp_apply, DGAlgHom.comp_apply, ulift_down, ulift_down])

/-- The original DG map formula remains valid after restricting scalars. -/
private theorem restrictScalars_toCochainMap_f_down (f : DGAlgHom hM hN) (p : ℤ)
    (x : (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).obj
        (hM.toCochainComplex.{uR, uA, max uB uR uLift}.X p)) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).map
        (eqToHom (hN.toCochainComplex_X.{uR, uB, max uA uR uLift} p))
          ((ModuleCat.restrictScalars
            (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).map
              (f.toCochainMap.{uR, uA, uB, max uR uLift}.f p) x)).down.val =
      f ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).map
          (eqToHom (hM.toCochainComplex_X.{uR, uA, max uB uR uLift} p)) x).down.val := by
  let F := ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom
  let E := F.mapIso (eqToIso (hM.toCochainComplex_X.{uR, uA, max uB uR uLift} p))
  let y := E.hom x
  have hx : E.inv y = x := ModuleCat.inv_hom_apply E x
  have key := f.toCochainMap_f_apply.{uR, uA, uB, max uR uLift} p y.down
  rw [← hx]
  -- Name the mapped term through `E` so the public `toCochainMap_f_apply` lemma matches.
  change (F.map (eqToHom (hN.toCochainComplex_X.{uR, uB, max uA uR uLift} p))
    (F.map (f.toCochainMap.{uR, uA, uB, max uR uLift}.f p) (E.inv y))).down.val =
      f (E.hom (E.inv y)).down.val
  rw [ModuleCat.hom_inv_apply]
  exact key

/-- The degreewise carrier lift comparison is natural for DG maps. -/
private theorem uliftDegreeIso_natural (f : DGAlgHom hM hN) (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).map
        (f.toCochainMap.{uR, uA, uB, max uR uLift}.f p) ≫
      (uliftDegreeIso.{uR, uB, max uA uLift} hN p).hom =
    (uliftDegreeIso.{uR, uA, max uB uLift} hM p).hom ≫
      (nativeCochainMap (ulift.{uR, uA, uB, max uR uA uB uLift} f)).f p := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (gradedCochainComplexXEquiv p).injective
  apply Subtype.ext
  apply ULift.ext
  repeat rw [ModuleCat.comp_apply]
  rw [uliftDegreeIso_down, nativeCochainMap_f_apply, ulift_down, uliftDegreeIso_down]
  exact restrictScalars_toCochainMap_f_down f p x

/-- The carrier lift comparison of complexes is natural for DG maps. -/
theorem uliftCochainIso_natural (f : DGAlgHom hM hN) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.toCochainMap.{uR, uA, uB, max uR uLift} ≫
      (uliftCochainIso.{uR, uB, max uA uLift} hN).hom =
    (uliftCochainIso.{uR, uA, max uB uLift} hM).hom ≫
      nativeCochainMap (ulift.{uR, uA, uB, max uR uA uB uLift} f) := by
  apply HomologicalComplex.Hom.ext
  funext p
  exact uliftDegreeIso_natural f p

/-- Naturality of the carrier-lift comparison, oriented through its inverse. -/
theorem uliftCochainIso_inv_natural (f : DGAlgHom hM hN) :
    nativeCochainMap (ulift.{uR, uA, uB, max uR uA uB uLift} f) ≫
        (uliftCochainIso.{uR, uB, max uA uLift} hN).inv =
      (uliftCochainIso.{uR, uA, max uB uLift} hM).inv ≫
        ((ModuleCat.restrictScalars
          (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom
            ).mapHomologicalComplex (ComplexShape.up ℤ)).map
              f.toCochainMap.{uR, uA, uB, max uR uLift} := by
  rw [← cancel_epi (uliftCochainIso.{uR, uA, max uB uLift} hM).hom]
  have hn := congrArg
    (fun k ↦ k ≫ (uliftCochainIso.{uR, uB, max uA uLift} hN).inv)
    (uliftCochainIso_natural.{uR, uA, uB, uLift} f)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id, Category.id_comp] using hn.symm

end DGAlgHom
end TauCeti
