/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.CochainComplex
public import TauCeti.Algebra.Module.GradedModule.Internal
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Field.ULift

/-!
# Universe lifts of differential graded algebras

This file transports a graded algebra, its differential, and its morphisms across the native
`ULift` equivalences. It contains the single-DG-algebra infrastructure; tensor-specific
comparisons belong in the tensor-product modules.

## Main results

* `TauCeti.IsDGAlgebra.isDGAlgebra_liftGrading`: transport a DG algebra to lifted scalars and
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

/-- The original algebra regarded as an algebra over the lifted scalar ring. -/
local instance liftBaseAlgebra : Algebra (ULift.{uLift} S) M :=
  Algebra.compHom M (ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom

/-- The base ring regarded as an algebra over its scalar lift. -/
local instance liftBaseSelfAlgebra : Algebra (ULift.{uLift} S) S :=
  Algebra.compHom S (ULift.ringEquiv : ULift.{uLift} S ≃+* S).toRingHom

/-- The original algebra regarded as a module over the lifted scalar ring. -/
local instance liftBaseModule : Module (ULift.{uLift} S) M := Algebra.toModule

/-- The base ring regarded as a module over its scalar lift. -/
local instance liftBaseSelfModule : Module (ULift.{uLift} S) S := Algebra.toModule

/-- The lifted carrier regarded as an algebra over the lifted scalar ring. -/
local instance liftCarrierAlgebra : Algebra (ULift.{uLift} S) (ULift.{uLift} M) :=
  inferInstance

/-- The lifted carrier regarded as a module over the lifted scalar ring. -/
local instance liftCarrierModule : Module (ULift.{uLift} S) (ULift.{uLift} M) :=
  Algebra.toModule

namespace IsDGAlgebra

/-- Restriction of a grading along the scalar lift equivalence. -/
abbrev scalarGrading (𝓜 : ℤ → Submodule S M) : ℤ → Submodule (ULift.{uLift} S) M :=
  fun n ↦ {
    carrier := 𝓜 n
    zero_mem' := (𝓜 n).zero_mem
    add_mem' := (𝓜 n).add_mem
    smul_mem' := fun r _x hx ↦ (𝓜 n).smul_mem r.down hx }

/-- Scalar restriction does not change membership in a homogeneous component. -/
@[simp]
theorem mem_scalarGrading_iff (𝓜 : ℤ → Submodule S M) (n : ℤ) (x : M) :
    x ∈ scalarGrading.{uR, uA, uLift} 𝓜 n ↔ x ∈ 𝓜 n :=
  Iff.rfl

/-- Restriction of scalars preserves the graded algebra decomposition. -/
noncomputable instance scalarGradedAlgebra (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜] :
    GradedAlgebra (scalarGrading.{uR, uA, uLift} 𝓜) := by
  let g : GradedAlgebra 𝓜 := inferInstance
  exact {
    one_mem := g.one_mem
    mul_mem := g.mul_mem
    decompose' := g.decompose'
    left_inv := g.left_inv
    right_inv := g.right_inv }

/-- The original differential viewed over the lifted scalar ring. -/
noncomputable def scalarDifferential (dM : M →ₗ[S] M) :
    M →ₗ[ULift.{uLift} S] M where
  toFun := dM
  map_add' := dM.map_add
  map_smul' := fun r x ↦ by
    change dM (r.down • x) = r.down • dM x
    exact dM.map_smul r.down x

/-- Restriction of scalars preserves the DG algebra laws. -/
theorem isDGAlgebra_scalarGrading (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) :
    IsDGAlgebra (scalarGrading.{uR, uA, uLift} 𝓜)
      (scalarDifferential.{uR, uA, uLift} dM) := by
  dsimp only [scalarGrading, scalarDifferential]
  exact {
    map_mem := h.map_mem
    sq_zero := h.sq_zero
    leibniz := fun ha b ↦ h.leibniz ha b }

/-- Transport the grading to a lifted carrier using the native internal grading map. -/
noncomputable abbrev liftGrading (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜] :
    ℤ → Submodule (ULift.{uLift} S) (ULift.{uLift} M) :=
  ((InternalGrading.ofDecomposition (scalarGrading.{uR, uA, uLift} 𝓜)).map
    (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).symm).piece

/-- Membership in the lifted grading is membership of the underlying element. -/
theorem mem_liftGrading_iff (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜]
    (p : ℤ) (x : ULift.{uLift} M) :
    x ∈ liftGrading.{uR, uA, uLift} 𝓜 p ↔ x.down ∈ 𝓜 p := by
  rw [liftGrading, InternalGrading.mem_map_ulift_piece_iff,
    InternalGrading.ofDecomposition_piece]
  rfl

/-- The lifted grading carries the transported graded algebra structure. -/
noncomputable instance liftGradedAlgebra (𝓜 : ℤ → Submodule S M) [GradedAlgebra 𝓜] :
    GradedAlgebra (liftGrading.{uR, uA, uLift} 𝓜) where
  toDecomposition := by
    -- `liftGrading` is the piece family of this mapped internal grading by definition.
    change DirectSum.Decomposition
      ((InternalGrading.ofDecomposition (scalarGrading.{uR, uA, uLift} 𝓜)).map
        (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).symm).piece
    infer_instance
  one_mem := by
    rw [mem_liftGrading_iff]
    exact SetLike.GradedOne.one_mem (A := 𝓜)
  mul_mem := by
    intro i j a b ha hb
    rw [mem_liftGrading_iff] at ha hb ⊢
    exact SetLike.GradedMul.mul_mem ha hb

/-- Transport the differential along the native carrier lift equivalence. -/
noncomputable abbrev liftDifferential (dM : M →ₗ[S] M) :
    ULift.{uLift} M →ₗ[ULift.{uLift} S] ULift.{uLift} M :=
  (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).symm.toLinearMap ∘ₗ
    scalarDifferential.{uR, uA, uLift} dM ∘ₗ
    (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).toLinearMap

/-- The transported differential evaluates to the original differential after lowering. -/
theorem liftDifferential_down (dM : M →ₗ[S] M) (x : ULift.{uLift} M) :
    (liftDifferential.{uR, uA, uLift} dM x).down = dM x.down := by
  rfl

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

/-- The native graded cochain complex of a DG algebra, before lifting its carrier. -/
noncomputable abbrev nativeCochainComplex {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
    {dM : M →ₗ[S] M} (h : IsDGAlgebra 𝓜 dM) :=
  gradedCochainComplex 𝓜 dM
    (LinearMap.isHomogeneous_def.mpr fun _ _ ha ↦ h.map_mem ha)
    (fun _ x ↦ h.sq_zero x)

/-- Compare one homogeneous component before and after the carrier lift. -/
noncomputable def liftPieceEquiv {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜] (p : ℤ) :
    (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{max uR uA uLift} S ≃+* S).toRingHom).obj
        (ModuleCat.of S (ULift.{max uR uLift} (𝓜 p))) ≃ₗ[ULift.{max uR uA uLift} S]
      liftGrading.{uR, uA, max uR uA uLift} 𝓜 p where
  toFun x := ⟨ULift.up x.down.val, (mem_liftGrading_iff 𝓜 p _).2 x.down.property⟩
  invFun x := ULift.up ⟨x.val.down, (mem_liftGrading_iff 𝓜 p _).1 x.property⟩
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
  rfl

/-- The original differential formula remains valid after restricting scalars. -/
theorem restrictScalars_d_down {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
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
  rfl

/-- The degreewise carrier lift comparison commutes with differentials. -/
theorem liftDegreeIso_comm {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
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
noncomputable abbrev liftCochainIso {𝓜 : ℤ → Submodule S M} [GradedAlgebra 𝓜]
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
      (liftDegreeIso.{uR, uA, uLift} h p).hom := rfl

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

/-- Restrict the scalars of a DG algebra map along the scalar lift equivalence. -/
noncomputable def scalarMap (f : DGAlgHom hM hN) :
    DGAlgHom (isDGAlgebra_scalarGrading.{uR, uA, uLift} 𝓜 hM)
      (isDGAlgebra_scalarGrading.{uR, uB, uLift} 𝓝 hN) where
  toAlgHom := {
    toFun := f
    map_add' := map_add f
    map_zero' := map_zero f
    map_mul' := map_mul f
    map_one' := map_one f
    commutes' := fun r ↦ by
      change f (algebraMap S M r.down) = algebraMap S N r.down
      exact f.toGradedAlgHom.toAlgHom.commutes r.down }
  map_mem := f.toGradedAlgHom.map_mem
  map_d' := f.map_d

/-- Restriction of scalars leaves the underlying DG map unchanged. -/
@[simp]
theorem scalarMap_apply (f : DGAlgHom hM hN) (x : M) :
    scalarMap.{uR, uA, uB, uLift} f x = f x := by
  rfl

/-- Transport a DG algebra map to lifted scalar and carrier universes. -/
noncomputable def liftMap (f : DGAlgHom hM hN) :
    DGAlgHom (isDGAlgebra_liftGrading.{uR, uA, uLift} 𝓜 hM)
      (isDGAlgebra_liftGrading.{uR, uB, uLift} 𝓝 hN) where
  toAlgHom := (ULift.algEquiv : ULift.{uLift} N ≃ₐ[ULift.{uLift} S] N).symm.toAlgHom.comp
    ((scalarMap.{uR, uA, uB, uLift} f).toGradedAlgHom.toAlgHom.comp
      (ULift.algEquiv : ULift.{uLift} M ≃ₐ[ULift.{uLift} S] M).toAlgHom)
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
    (liftMap.{uR, uA, uB, uLift} f x).down = f x.down := by
  rfl

section NativeCochainMap

variable {N₀ : Type uA} [Ring N₀] [Algebra S N₀]
  {𝓝₀ : ℤ → Submodule S N₀} [GradedAlgebra 𝓝₀]
  {dN₀ : N₀ →ₗ[S] N₀} {hN₀ : IsDGAlgebra 𝓝₀ dN₀}

/-- The native graded-complex map induced by a DG algebra homomorphism whose source and target
carriers live in the same universe. -/
noncomputable def nativeCochainMap (f : DGAlgHom hM hN₀) :
    nativeCochainComplex hM ⟶ nativeCochainComplex hN₀ :=
  gradedCochainComplexHom f.toGradedAlgHom.toAlgHom.toLinearMap
    f.toGradedAlgHom.isHomogeneous_toLinearMap (fun _ x ↦ by simp)

/-- On homogeneous components, the native cochain map is the underlying DG algebra map. -/
@[simp]
theorem nativeCochainMap_f_apply (f : DGAlgHom hM hN₀) (p : ℤ)
    (x : (nativeCochainComplex hM).X p) :
    (gradedCochainComplexXEquiv p ((nativeCochainMap f).f p x) : N₀) =
      f (gradedCochainComplexXEquiv p x) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ _ _

end NativeCochainMap

/-- The original DG map formula remains valid after restricting scalars. -/
theorem restrictScalars_toCochainMap_f_down (f : DGAlgHom hM hN) (p : ℤ)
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
theorem liftDegreeIso_natural (f : DGAlgHom hM hN) (p : ℤ) :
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
