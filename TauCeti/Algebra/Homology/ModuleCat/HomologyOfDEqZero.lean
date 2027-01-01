/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Logic.Equiv.Set

/-!
# Homology of a complex of modules next to a vanishing differential

Next to a vanishing differential, the homology is read off from a linear equivalence `e` of the
term with a module `M`: it is `M` modulo the image of the boundaries when the outgoing differential
vanishes (`HomologicalComplex.homologyEquivQuotOfOutgoingDEqZero`), the image of the cycles when
the incoming one does (`HomologicalComplex.homologyEquivOfIncomingDEqZero`), and `M` itself when
both do (`HomologicalComplex.homologyEquivOfDEqZero`); each sends the class of a cycle `z` to
`e z` or its class
(`HomologicalComplex.homologyEquivQuotOfOutgoingDEqZero_homologyπ`,
`HomologicalComplex.coe_homologyEquivOfIncomingDEqZero_homologyπ`,
`HomologicalComplex.homologyEquivOfDEqZero_homologyπ`). A chain map to a complex whose adjacent
differentials both vanish is surjective in that degree if it is so on homology
(`HomologicalComplex.surjective_f_of_surjective_homologyMap`). For `e` the identity, the homology
is the kernel of the outgoing differential when the incoming one vanishes
(`HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero`), and the cokernel of the incoming
differential when the outgoing one vanishes
(`HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero`); both are described on homology
classes of kernel elements and their inverses on kernel elements and classes modulo the
boundaries. A quasi-isomorphism between complexes with vanishing incoming differentials is
bijective on the kernels of the outgoing ones (`HomologicalComplex.bijOn_ker_of_quasiIsoAt`).
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}

section HomologyOfDEqZero

variable (K : HomologicalComplex (ModuleCat R) c) {i j k : ι} (hi : c.prev j = i)
  (hk : c.next j = k) {M : Type*} [AddCommGroup M] [Module R M] (e : K.X j ≃ₗ[R] M)

/-- If the outgoing differential `K.d j k` vanishes and the linear equivalence `e` carries the
boundaries in degree `j` onto `p`, the homology in degree `j` is `M ⧸ p`. -/
noncomputable def homologyEquivQuotOfOutgoingDEqZero (hjk : K.d j k = 0) {p : Submodule R M}
    (hp : (LinearMap.range (K.d i j).hom).map (e : K.X j →ₗ[R] M) = p) :
    K.homology j ≃ₗ[R] M ⧸ p :=
  (K.homologyIsoSc' i j k hi hk ≪≫ (K.sc' i j k).asIsoHomologyι hjk ≪≫
      (K.sc' i j k).moduleCatOpcyclesIso).toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv _ _ e hp

/-- The equivalence `homologyEquivQuotOfOutgoingDEqZero` sends the class of a cycle `z` to the
class of `e z` modulo `p`. -/
@[simp]
lemma homologyEquivQuotOfOutgoingDEqZero_homologyπ (hjk : K.d j k = 0) {p : Submodule R M}
    (hp : (LinearMap.range (K.d i j).hom).map (e : K.X j →ₗ[R] M) = p) (z : K.cycles j) :
    K.homologyEquivQuotOfOutgoingDEqZero hi hk e hjk hp (K.homologyπ j z) =
      Submodule.Quotient.mk (e (K.iCycles j z)) := by
  have h : K.homologyπ j ≫ (K.homologyIsoSc' i j k hi hk).hom ≫
      ((K.sc' i j k).asIsoHomologyι hjk).hom ≫ (K.sc' i j k).moduleCatOpcyclesIso.hom =
        K.iCycles j ≫ ModuleCat.ofHom (Submodule.mkQ _) := by
    simp
  exact congr(Submodule.Quotient.equiv _ _ e hp (($h).hom z))

/-- If the incoming differential `K.d i j` vanishes and the linear equivalence `e` carries the
cycles in degree `j` onto `p`, the homology in degree `j` is `p`. -/
noncomputable def homologyEquivOfIncomingDEqZero (hij : K.d i j = 0) {p : Submodule R M}
    (hp : (LinearMap.ker (K.d j k).hom).map (e : K.X j →ₗ[R] M) = p) :
    K.homology j ≃ₗ[R] p :=
  (K.homologyIsoSc' i j k hi hk ≪≫ ((K.sc' i j k).asIsoHomologyπ hij).symm ≪≫
      (K.sc' i j k).moduleCatCyclesIso).toLinearEquiv ≪≫ₗ
    LinearEquiv.ofSubmodules e _ _ hp

/-- The equivalence `homologyEquivOfIncomingDEqZero` sends the class of a cycle `z` to `e z`. -/
@[simp]
lemma coe_homologyEquivOfIncomingDEqZero_homologyπ (hij : K.d i j = 0) {p : Submodule R M}
    (hp : (LinearMap.ker (K.d j k).hom).map (e : K.X j →ₗ[R] M) = p) (z : K.cycles j) :
    (K.homologyEquivOfIncomingDEqZero hi hk e hij hp (K.homologyπ j z) : M) =
      e (K.iCycles j z) := by
  have h : K.homologyπ j ≫ (K.homologyIsoSc' i j k hi hk).hom ≫
      ((K.sc' i j k).asIsoHomologyπ hij).inv ≫ (K.sc' i j k).moduleCatCyclesIso.hom ≫
        (K.sc' i j k).moduleCatLeftHomologyData.i = K.iCycles j := by
    simp [π_homologyIsoSc'_hom_assoc]
  rw [homologyEquivOfIncomingDEqZero, LinearEquiv.trans_apply, LinearEquiv.ofSubmodules_apply]
  exact congr(e (($h).hom z))

/-- If both differentials adjacent to degree `j` vanish, the homology in degree `j` is the term
`K.X j`, here identified with `M` along the linear equivalence `e`. -/
noncomputable def homologyEquivOfDEqZero (hij : K.d i j = 0) (hjk : K.d j k = 0) :
    K.homology j ≃ₗ[R] M :=
  K.homologyEquivQuotOfOutgoingDEqZero hi hk e hjk (p := ⊥) (by simp [hij]) ≪≫ₗ
    Submodule.quotEquivOfEqBot ⊥ rfl

/-- The equivalence `homologyEquivOfDEqZero` sends the class of a cycle `z` to `e z`. -/
@[simp]
lemma homologyEquivOfDEqZero_homologyπ (hij : K.d i j = 0) (hjk : K.d j k = 0)
    (z : K.cycles j) :
    K.homologyEquivOfDEqZero hi hk e hij hjk (K.homologyπ j z) = e (K.iCycles j z) := by
  simp [homologyEquivOfDEqZero]

variable {K} in
include hi hk in
/-- If both differentials of `L` adjacent to degree `j` vanish, a chain map to `L` which is
surjective on homology in degree `j` is surjective in degree `j`. -/
lemma surjective_f_of_surjective_homologyMap {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    (hij : L.d i j = 0) (hjk : L.d j k = 0) (h : Function.Surjective (homologyMap φ j)) :
    Function.Surjective (φ.f j) := by
  let e := L.homologyEquivOfDEqZero hi hk (.refl R (L.X j)) hij hjk
  intro y
  obtain ⟨x, hx⟩ := h (e.symm y)
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective j x
  refine ⟨K.iCycles j z, e.symm.injective ?_⟩
  rw [← hx, LinearEquiv.symm_apply_eq]
  have h₁ := ConcreteCategory.congr_hom (homologyπ_naturality φ j) z
  have h₂ := ConcreteCategory.congr_hom (cyclesMap_i φ j) z
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  rw [h₁, L.homologyEquivOfDEqZero_homologyπ, h₂, LinearEquiv.refl_apply]

/-- **Homology with zero incoming differential.** If the incoming differential `K.d i j` vanishes,
the homology in degree `j` is the kernel of the outgoing differential `K.d j k`, by the
equivalence `HomologicalComplex.homologyEquivOfIncomingDEqZero` for the identity of `K.X j`. It
sends the class of `z` to `z`
(`HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero_moduleCatKerHomologyClass`). -/
noncomputable def homologyLinearEquivKerOfIncomingDEqZero (hij : K.d i j = 0) :
    K.homology j ≃ₗ[R] LinearMap.ker (K.d j k).hom :=
  K.homologyEquivOfIncomingDEqZero hi hk (LinearEquiv.refl R _) hij
    (by rw [LinearEquiv.refl_toLinearMap, Submodule.map_id])

/-- The equivalence `HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero` sends the class
of a cycle `z` to `z`, as an element of the kernel. -/
@[simp]
theorem homologyLinearEquivKerOfIncomingDEqZero_homologyπ (hij : K.d i j = 0) (z : K.cycles j) :
    K.homologyLinearEquivKerOfIncomingDEqZero hi hk hij (K.homologyπ j z) =
      K.moduleCatCyclesToKer j k z := by
  apply Subtype.ext
  rw [homologyLinearEquivKerOfIncomingDEqZero, coe_homologyEquivOfIncomingDEqZero_homologyπ,
    LinearEquiv.refl_apply, coe_moduleCatCyclesToKer]

/-- The equivalence `HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero` sends the
homology class of `z` to `z`. -/
@[simp]
theorem homologyLinearEquivKerOfIncomingDEqZero_moduleCatKerHomologyClass (hij : K.d i j = 0)
    (z : LinearMap.ker (K.d j k).hom) :
    K.homologyLinearEquivKerOfIncomingDEqZero hi hk hij (K.moduleCatKerHomologyClass hk z) = z := by
  have hz : K.moduleCatCyclesToKer j k (K.moduleCatCyclesMk z k hk z.property) = z :=
    Subtype.ext ((K.coe_moduleCatCyclesToKer j k _).trans (K.iCycles_moduleCatCyclesMk j _ k hk _))
  rw [← hz, moduleCatKerHomologyClass_moduleCatCyclesToKer,
    homologyLinearEquivKerOfIncomingDEqZero_homologyπ]

/-- The inverse of `HomologicalComplex.homologyLinearEquivKerOfIncomingDEqZero` sends `z` to its
homology class. -/
@[simp]
theorem homologyLinearEquivKerOfIncomingDEqZero_symm_apply (hij : K.d i j = 0)
    (z : LinearMap.ker (K.d j k).hom) :
    (K.homologyLinearEquivKerOfIncomingDEqZero hi hk hij).symm z =
      K.moduleCatKerHomologyClass hk z := by
  rw [LinearEquiv.symm_apply_eq, homologyLinearEquivKerOfIncomingDEqZero_moduleCatKerHomologyClass]

include hi hk in
/-- **Quasi-isomorphisms and kernels next to a vanishing differential.** If the incoming
differentials of `K` and `L` in degree `j` vanish, a chain map `φ : K ⟶ L` which is a
quasi-isomorphism in degree `j` restricts to a bijection between the kernels of the outgoing
differentials. -/
theorem bijOn_ker_of_quasiIsoAt {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    (hK : K.d i j = 0) (hL : L.d i j = 0) [QuasiIsoAt φ j] :
    Set.BijOn (φ.f j) (LinearMap.ker (K.d j k).hom) (LinearMap.ker (L.d j k).hom) := by
  let a := K.homologyLinearEquivKerOfIncomingDEqZero hi hk hK
  let b := L.homologyLinearEquivKerOfIncomingDEqZero hi hk hL
  let e := a.symm ≪≫ₗ (asIso (homologyMap φ j)).toLinearEquiv ≪≫ₗ b
  have he (z) : (e z : L.X j) = φ.f j z := by
    have h : e z = b (homologyMap φ j (K.moduleCatKerHomologyClass hk z)) :=
      congrArg (fun y ↦ b (homologyMap φ j y))
        (K.homologyLinearEquivKerOfIncomingDEqZero_symm_apply hi hk hK z)
    rw [h, homologyMap_moduleCatKerHomologyClass]
    exact congrArg Subtype.val
      (L.homologyLinearEquivKerOfIncomingDEqZero_moduleCatKerHomologyClass hi hk hL _)
  exact Equiv.bijOn_of_coe_eq e.toEquiv he

/-- **Homology with zero outgoing differential.** If the outgoing differential `K.d j k` vanishes,
the homology in degree `j` is the cokernel of the incoming differential `K.d i j`, by the
equivalence `HomologicalComplex.homologyEquivQuotOfOutgoingDEqZero` for the identity of `K.X j`.
It sends the class of `z` to the class of `z` modulo the boundaries
(`HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero_moduleCatKerHomologyClass`). -/
noncomputable def homologyLinearEquivQuotOfOutgoingDEqZero (hjk : K.d j k = 0) :
    K.homology j ≃ₗ[R] K.X j ⧸ LinearMap.range (K.d i j).hom :=
  K.homologyEquivQuotOfOutgoingDEqZero hi hk (LinearEquiv.refl R _) hjk
    (by rw [LinearEquiv.refl_toLinearMap, Submodule.map_id])

/-- The equivalence `HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero` sends the class
of a cycle `z` to the class of `z` modulo the boundaries. -/
@[simp]
theorem homologyLinearEquivQuotOfOutgoingDEqZero_homologyπ (hjk : K.d j k = 0)
    (z : K.cycles j) :
    K.homologyLinearEquivQuotOfOutgoingDEqZero hi hk hjk (K.homologyπ j z) =
      Submodule.Quotient.mk (K.iCycles j z) := by
  rw [homologyLinearEquivQuotOfOutgoingDEqZero, homologyEquivQuotOfOutgoingDEqZero_homologyπ,
    LinearEquiv.refl_apply]

/-- The equivalence `HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero` sends the
homology class of `z` to the class of `z` modulo the boundaries. -/
@[simp]
theorem homologyLinearEquivQuotOfOutgoingDEqZero_moduleCatKerHomologyClass (hjk : K.d j k = 0)
    (z : LinearMap.ker (K.d j k).hom) :
    K.homologyLinearEquivQuotOfOutgoingDEqZero hi hk hjk (K.moduleCatKerHomologyClass hk z) =
      Submodule.Quotient.mk (z : K.X j) := by
  rw [moduleCatKerHomologyClass_apply, homologyLinearEquivQuotOfOutgoingDEqZero_homologyπ,
    iCycles_moduleCatCyclesMk]

/-- The inverse of `HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero` sends the class
of `x` modulo the boundaries to the homology class of `x`. -/
@[simp]
theorem homologyLinearEquivQuotOfOutgoingDEqZero_symm_mk (hjk : K.d j k = 0) (x : K.X j) :
    (K.homologyLinearEquivQuotOfOutgoingDEqZero hi hk hjk).symm (Submodule.Quotient.mk x) =
      K.moduleCatKerHomologyClass hk
        ⟨x, by rw [LinearMap.mem_ker, hjk, ModuleCat.hom_zero, LinearMap.zero_apply]⟩ := by
  rw [LinearEquiv.symm_apply_eq,
    homologyLinearEquivQuotOfOutgoingDEqZero_moduleCatKerHomologyClass]

/-- Under `HomologicalComplex.homologyLinearEquivQuotOfOutgoingDEqZero`, the inclusion of the
homology into the opcycles sends the class of `x` modulo the boundaries to the image of `x` in the
opcycles. -/
theorem homologyι_homologyLinearEquivQuotOfOutgoingDEqZero_symm_mk (hjk : K.d j k = 0)
    (x : K.X j) :
    K.homologyι j ((K.homologyLinearEquivQuotOfOutgoingDEqZero hi hk hjk).symm
      (Submodule.Quotient.mk x)) = K.pOpcycles j x := by
  rw [homologyLinearEquivQuotOfOutgoingDEqZero_symm_mk, moduleCatKerHomologyClass_apply,
    ← ModuleCat.comp_apply, homology_π_ι, ModuleCat.comp_apply, iCycles_moduleCatCyclesMk]

end HomologyOfDEqZero

end HomologicalComplex
