/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.CochainComplex
public import TauCeti.RingTheory.GradedAlgebra.ULift
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Universe lifts of differential graded algebras

This file transports a graded algebra, its differential, and its morphisms across the native
`ULift` equivalences. It contains the single-DG-algebra infrastructure; tensor-specific
comparisons belong in the tensor-product modules.

## Main results

* `TauCeti.isDGAlgebra_liftGrading`: transport a DG algebra to lifted scalars and
  carrier.
* `TauCeti.IsDGAlgebra.liftCochainIso`: compare the original cochain complex, after scalar
  restriction, with the native complex of the lifted DG algebra.
* `TauCeti.DGAlgHom.liftMap`: transport a DG algebra morphism to the lifted DG algebras.
* `TauCeti.DGAlgHom.liftCochainIso_natural`: naturality of the cochain comparison.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uB uLift

variable {S : Type uR} {M : Type uA} {N : Type uB}
  [CommRing S] [Ring M] [Algebra S M]

attribute [local instance] ULift.algebra'

/-- Transport the differential along the native carrier lift equivalence. -/
noncomputable def liftDifferential (dM : M →ₗ[S] M) :
    ULift.{uLift} M →ₗ[ULift.{uLift} S] ULift.{uLift} M :=
  (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).symm.toLinearMap ∘ₗ
    dM.restrictScalars (ULift.{uLift} S) ∘ₗ
    (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).toLinearMap

/-- The transported differential evaluates to the original differential after lowering. -/
@[simp]
theorem liftDifferential_down (dM : M →ₗ[S] M) (x : ULift.{uLift} M) :
    (liftDifferential.{uR, uA, uLift} dM x).down = dM x.down := (rfl)

/-- The transported grading and differential form a DG algebra. -/
theorem isDGAlgebra_liftGrading (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) :
    IsDGAlgebra (liftGrading.{uR, uA, uLift} 𝓜)
      (liftDifferential.{uR, uA, uLift} dM) where
  map_mem := by
    intro p x hx
    rw [mem_liftGrading_iff] at hx ⊢
    rw [liftDifferential_down]
    exact h.map_mem hx
  sq_zero := by
    intro x
    apply ULift.ext
    rw [liftDifferential_down, liftDifferential_down]
    exact h.sq_zero x.down
  leibniz := by
    intro p a ha b
    rw [mem_liftGrading_iff] at ha
    apply ULift.ext
    -- Lowering the lifted multiplication and scalar action recovers the original Leibniz law.
    change dM (a.down * b.down) = dM a.down * b.down +
      p.negOnePow • (a.down * dM b.down)
    exact h.leibniz ha b.down

/-- Compare one homogeneous component before and after the carrier lift. -/
private noncomputable def liftPieceEquiv {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜] (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (ModuleCat.of S (ULift.{max uR uLift} (𝓜 p))) ≃ₗ[ULift.{max uR uA uLift} S]
      liftGrading.{uR, uA, max uR uA uLift} 𝓜 p where
  toFun x := ⟨ULift.up x.down.val, (mem_liftGrading_iff 𝓜 p _).2 x.down.property⟩
  invFun x := ULift.up ⟨x.val.down, (mem_liftGrading_iff 𝓜 p _).1 x.property⟩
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
noncomputable def liftDegreeIso {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (h.toCochainComplex.{uR, uA, max uR uLift}.X p) ≅
      (nativeCochainComplex
        (isDGAlgebra_liftGrading.{uR, uA, max uR uA uLift} 𝓜 h)).X p :=
  (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).mapIso
    (eqToIso (h.toCochainComplex_X.{uR, uA, max uR uLift} p)) ≪≫
    (liftPieceEquiv.{uR, uA, uLift} (𝓜 := 𝓜) p).toModuleIso ≪≫
    (eqToIso (gradedCochainComplex_X p)).symm

/-- The degreewise lift comparison lowers to the original homogeneous component. -/
theorem liftDegreeIso_down {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ)
    (x : (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (h.toCochainComplex.{uR, uA, max uR uLift}.X p)) :
    ((gradedCochainComplexXEquiv p
      ((liftDegreeIso.{uR, uA, uLift} h p).hom x)).val).down =
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
          (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} p)) x).down.val := by
  rw [gradedCochainComplexXEquiv_apply]
  dsimp only [liftDegreeIso]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom]
  repeat rw [ModuleCat.comp_apply]
  rw [← eqToIso.hom (gradedCochainComplex_X p), ModuleCat.hom_inv_apply]
  -- Both sides now lower the same element; `liftPieceEquiv` acts by `ULift.up`/`ULift.down`.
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
  rw [h.toCochainComplex_d, Functor.map_comp, Functor.map_comp]
  repeat rw [ModuleCat.comp_apply]
  have hc (y : (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (ModuleCat.of S (ULift.{max uR uLift} (𝓜 (p + 1))))) :
      (ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
          (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} (p + 1)))
            ((ModuleCat.restrictScalars
              (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
                (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} (p + 1)).symm) y) = y := by
    exact ModuleCat.hom_inv_apply ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).mapIso
        (eqToIso (h.toCochainComplex_X.{uR, uA, max uR uLift} (p + 1)))) y
  rw [hc]
  -- Both sides are the original differential on the same lowered element.
  rfl

/-- The degreewise carrier lift comparison commutes with differentials. -/
private theorem liftDegreeIso_comm {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
        (h.toCochainComplex.{uR, uA, max uR uLift}.d p (p + 1)) ≫
      (liftDegreeIso.{uR, uA, uLift} h (p + 1)).hom =
    (liftDegreeIso.{uR, uA, uLift} h p).hom ≫
      (nativeCochainComplex
        (isDGAlgebra_liftGrading.{uR, uA, max uR uA uLift} 𝓜 h)).d p (p + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (gradedCochainComplexXEquiv (p + 1)).injective
  apply Subtype.ext
  apply ULift.ext
  repeat rw [ModuleCat.comp_apply]
  rw [liftDegreeIso_down, gradedCochainComplexXEquiv_d, liftDifferential_down,
    liftDegreeIso_down]
  exact restrictScalars_d_down h p x

/-- Compare the scalar-restricted underlying complex with the lifted native complex. -/
noncomputable def liftCochainIso {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj h.toCochainComplex.{uR, uA, max uR uLift} ≅
      nativeCochainComplex
        (isDGAlgebra_liftGrading.{uR, uA, max uR uA uLift} 𝓜 h) :=
  HomologicalComplex.Hom.isoOfComponents (liftDegreeIso.{uR, uA, uLift} h) fun i j hij ↦ by
    have heq : i + 1 = j := hij
    subst j
    exact (liftDegreeIso_comm.{uR, uA, uLift} h i).symm

/-- The components of the carrier-lift cochain isomorphism are the degreewise lift maps. -/
@[simp]
theorem liftCochainIso_hom_f {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ) :
    (liftCochainIso.{uR, uA, uLift} h).hom.f p =
      (liftDegreeIso.{uR, uA, uLift} h p).hom := (rfl)

/-- Evaluation of the inverse carrier-lift comparison after lowering. -/
theorem liftCochainIso_inv_down {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) (p : ℤ)
    (y : (nativeCochainComplex
      (isDGAlgebra_liftGrading.{uR, uA, max uR uA uLift} 𝓜 h)).X p) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).map
        (eqToHom (h.toCochainComplex_X.{uR, uA, max uR uLift} p))
          ((liftCochainIso.{uR, uA, uLift} h).inv.f p y)).down.val =
      (gradedCochainComplexXEquiv p y).val.down := by
  have key := (liftDegreeIso_down.{uR, uA, uLift} h p
    ((liftCochainIso.{uR, uA, uLift} h).inv.f p y)).symm
  have hy : (liftDegreeIso.{uR, uA, uLift} h p).hom
      ((liftCochainIso.{uR, uA, uLift} h).inv.f p y) = y := by
    dsimp only [liftCochainIso]
    exact ModuleCat.hom_inv_apply (liftDegreeIso.{uR, uA, uLift} h p) y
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
noncomputable def liftMap (f : DGAlgHom hM hN) :
    DGAlgHom (isDGAlgebra_liftGrading.{uR, uA, uLift} 𝓜 hM)
      (isDGAlgebra_liftGrading.{uR, uB, uLift} 𝓝 hN) where
  toAlgHom := f.toGradedAlgHom.toAlgHom.ulift
  map_mem := by
    intro p x hx
    rw [mem_liftGrading_iff] at hx ⊢
    exact f.toGradedAlgHom.map_mem hx
  map_d' := by
    intro x
    apply ULift.ext
    -- Lower both sides of the transported differential compatibility equation.
    change dN (f x.down) = f (dM x.down)
    exact f.map_d x.down

/-- The transported DG map evaluates to the original map after lowering. -/
@[simp]
theorem liftMap_down (f : DGAlgHom hM hN) (x : ULift.{uLift} M) :
    (liftMap.{uR, uA, uB, uLift} f x).down = f x.down := (rfl)

/-- Transporting the identity DG map gives the identity of the lifted DG algebra. -/
@[simp]
theorem liftMap_id (hM : IsDGAlgebra 𝓜 dM) :
    liftMap.{uR, uA, uA, uLift} (DGAlgHom.id hM) =
      DGAlgHom.id (isDGAlgebra_liftGrading.{uR, uA, uLift} 𝓜 hM) :=
  DGAlgHom.ext fun x ↦ ULift.ext (by rw [liftMap_down, DGAlgHom.id_apply, DGAlgHom.id_apply])

/-- Transporting DG maps respects composition. -/
theorem liftMap_comp {P : Type uB} [Ring P] [Algebra S P] {𝓟 : ℤ → Submodule S P}
    [GradedAlgebra 𝓟] {dP : P →ₗ[S] P} {hP : IsDGAlgebra 𝓟 dP}
    (g : DGAlgHom hN hP) (f : DGAlgHom hM hN) :
    liftMap.{uR, uA, uB, uLift} (g.comp f) =
      (liftMap.{uR, uB, uB, uLift} g).comp (liftMap.{uR, uA, uB, uLift} f) :=
  DGAlgHom.ext fun x ↦ ULift.ext (by
    rw [liftMap_down, DGAlgHom.comp_apply, DGAlgHom.comp_apply, liftMap_down, liftMap_down])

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
private theorem liftDegreeIso_natural (f : DGAlgHom hM hN) (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).map
        (f.toCochainMap.{uR, uA, uB, max uR uLift}.f p) ≫
      (liftDegreeIso.{uR, uB, max uA uLift} hN p).hom =
    (liftDegreeIso.{uR, uA, max uB uLift} hM p).hom ≫
      (nativeCochainMap (liftMap.{uR, uA, uB, max uR uA uB uLift} f)).f p := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (gradedCochainComplexXEquiv p).injective
  apply Subtype.ext
  apply ULift.ext
  repeat rw [ModuleCat.comp_apply]
  rw [liftDegreeIso_down, nativeCochainMap_f_apply, liftMap_down, liftDegreeIso_down]
  exact restrictScalars_toCochainMap_f_down f p x

/-- The carrier lift comparison of complexes is natural for DG maps. -/
theorem liftCochainIso_natural (f : DGAlgHom hM hN) :
    ((ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.toCochainMap.{uR, uA, uB, max uR uLift} ≫
      (liftCochainIso.{uR, uB, max uA uLift} hN).hom =
    (liftCochainIso.{uR, uA, max uB uLift} hM).hom ≫
      nativeCochainMap (liftMap.{uR, uA, uB, max uR uA uB uLift} f) := by
  apply HomologicalComplex.Hom.ext
  funext p
  exact liftDegreeIso_natural f p

/-- Naturality of the carrier-lift comparison, oriented through its inverse. -/
theorem liftCochainIso_inv_natural (f : DGAlgHom hM hN) :
    nativeCochainMap (liftMap.{uR, uA, uB, max uR uA uB uLift} f) ≫
        (liftCochainIso.{uR, uB, max uA uLift} hN).inv =
      (liftCochainIso.{uR, uA, max uB uLift} hM).inv ≫
        ((ModuleCat.restrictScalars
          (ULift.ringEquiv : ULift.{max uR uA uB uLift} S ≃+* S).toRingHom
            ).mapHomologicalComplex (ComplexShape.up ℤ)).map
              f.toCochainMap.{uR, uA, uB, max uR uLift} := by
  rw [← cancel_epi (liftCochainIso.{uR, uA, max uB uLift} hM).hom]
  have hn := congrArg
    (fun k ↦ k ≫ (liftCochainIso.{uR, uB, max uA uLift} hN).inv)
    (liftCochainIso_natural.{uR, uA, uB, uLift} f)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id, Category.id_comp] using hn.symm

end DGAlgHom
end TauCeti
