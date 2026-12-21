/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Quotient
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Group.FreeAbelianCharacter
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.LinearAlgebra.Submodule.Primitive
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Image points and relation characters of a split torus

For a finite family of vectors with combination map `V`, the tuples arising from characters
of `range V` form the points of a diagonalizable subgroup, the kernel of evaluation on `ker V`.
When `range V` is torsion-free it is a lattice and this subgroup is a subtorus.

The homomorphism `periodHom` evaluates a tuple on the relations. Its kernel is the image of
`imagePointsMap`, and it is surjective when `range V` is torsion-free.
-/

public section

namespace TauCeti.SplitTorus

variable {N : Type*} [AddCommGroup N] {κ : Type*} [Fintype κ] (v : κ → N)
  {A : Type*} [CommRing A]

/-- Characters of the image group are characters of the quotient by the relations. -/
private noncomputable def imageCharEquiv :
    (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ v)) →* Aˣ) ≃*
      AddChar ((κ → ℤ) ⧸ LinearMap.ker (Fintype.linearCombination ℤ v)) Aˣ :=
  let e := (Fintype.linearCombination ℤ v).quotKerEquivRange.toAddEquiv.toMultiplicative
  e.symm.monoidHomCongrLeft.trans AddChar.toMonoidHomMulEquiv.symm

private theorem imageCharEquiv_apply_mk
    (s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ v)) →* Aˣ) (x : κ → ℤ) :
    imageCharEquiv v s (Submodule.Quotient.mk x) =
      s (Multiplicative.ofAdd ⟨Fintype.linearCombination ℤ v x, LinearMap.mem_range_self _ x⟩) := by
  let e := (Fintype.linearCombination ℤ v).quotKerEquivRange.toAddEquiv.toMultiplicative
  rw [imageCharEquiv, MulEquiv.trans_apply]
  have heval := AddChar.toMonoidHomEquiv_symm_apply
    (e.symm.monoidHomCongrLeft s) (Submodule.Quotient.mk x)
  refine heval.trans ?_
  rw [MulEquiv.monoidHomCongrLeft_apply, MonoidHom.comp_apply, MulEquiv.symm_symm]
  exact congrArg s <|
    (AddEquiv.toMultiplicative_apply_apply
      (Fintype.linearCombination ℤ v).quotKerEquivRange.toAddEquiv
      (Multiplicative.ofAdd (Submodule.Quotient.mk x))).trans
    (congrArg Multiplicative.ofAdd
      (Subtype.ext ((Fintype.linearCombination ℤ v).quotKerEquivRange_apply_mk x)))

/-- The inclusion `T_V(A) ↪ (κ → Aˣ)` sending `s` to `i ↦ s (v_i)`. -/
noncomputable def imagePointsMap :
    (Multiplicative (LinearMap.range (Fintype.linearCombination ℤ v)) →* Aˣ) →* (κ → Aˣ) :=
  open Classical in
  (quotientCharTorusPoint (LinearMap.ker (Fintype.linearCombination ℤ v))).comp
    (imageCharEquiv v).toMonoidHom

/-- The inclusion into point tuples evaluates the character at the chosen vector. -/
@[simp] theorem imagePointsMap_apply
    (s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ v)) →* Aˣ)
    (i : κ) :
    imagePointsMap v s i =
      s (Multiplicative.ofAdd ⟨v i, Fintype.mem_range_linearCombination ℤ v i⟩) := by
  classical
  rw [imagePointsMap, MonoidHom.comp_apply, quotientCharTorusPoint_apply, Submodule.mkQ_apply,
    MulEquiv.coe_toMonoidHom, imageCharEquiv_apply_mk]
  exact congrArg (s ∘ Multiplicative.ofAdd) (Subtype.ext (by simp))

/-- Evaluating a character at an image point evaluates the image-group character on the
corresponding linear combination of the chosen vectors. -/
@[simp] theorem torusCharacter_imagePointsMap
    (s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ v)) →* Aˣ) (x : κ → ℤ) :
    torusCharacter (imagePointsMap v s) x =
      s (Multiplicative.ofAdd ⟨Fintype.linearCombination ℤ v x, LinearMap.mem_range_self _ x⟩) := by
  classical
  rw [imagePointsMap, MonoidHom.comp_apply, torusCharacter_quotientCharTorusPoint,
    Submodule.mkQ_apply, MulEquiv.coe_toMonoidHom, imageCharEquiv_apply_mk]

/-- Characters of the image group are determined by the chosen generators. -/
theorem imagePointsMap_injective : Function.Injective (imagePointsMap v (A := A)) := by
  classical
  exact (quotientCharTorusPoint_injective _).comp (imageCharEquiv v).injective

/-- The homomorphism `t ↦ (x ↦ ∏ i, t i ^ x i)` evaluates a tuple on the relations
`ker V`. -/
noncomputable def periodHom :
    (κ → Aˣ) →* (Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v)) →* Aˣ) :=
  let e := (LinearMap.ker (Fintype.linearCombination ℤ v)).subtype.toAddMonoidHom
  (MonoidHom.compHom' e.toMultiplicative).comp freeAbelianPiCharEquiv.symm.toMonoidHom

/-- Evaluation of the period homomorphism on a relation of the vectors. -/
@[simp] theorem periodHom_apply (t : κ → Aˣ)
    (x : Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v))) :
    periodHom v t x = torusCharacter t x.toAdd.val := by
  simp only [torusCharacter_def, periodHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.compHom'_apply_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
    LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply, freeAbelianPiCharEquiv_symm_apply_ofAdd]

/-- The kernel of `periodHom` is the image of `T_V(A) ↪ (κ → Aˣ)`. -/
theorem ker_periodHom_eq_range_imagePointsMap :
    (periodHom v (A := A)).ker = (imagePointsMap v (A := A)).range := by
  classical
  rw [imagePointsMap, MonoidHom.range_comp_of_surjective _ _
    (imageCharEquiv v).surjective, range_quotientCharTorusPoint]
  ext t
  rw [mem_torusAnnihilator]
  constructor
  · intro ht x hx
    simpa only [periodHom_apply, toAdd_ofAdd, MonoidHom.one_apply] using
      DFunLike.congr_fun (MonoidHom.mem_ker.mp ht) (Multiplicative.ofAdd ⟨x, hx⟩)
  · intro ht
    exact MonoidHom.mem_ker.mpr (MonoidHom.ext fun x ↦ by
      simpa only [periodHom_apply, MonoidHom.one_apply] using
        ht _ x.toAdd.property)

/-- The period homomorphism sends an image-group point to the trivial character. -/
@[simp] theorem periodHom_imagePointsMap
    (s : Multiplicative (LinearMap.range (Fintype.linearCombination ℤ v)) →* Aˣ) :
    periodHom v (imagePointsMap v s) = 1 := by
  rw [← MonoidHom.mem_ker, ker_periodHom_eq_range_imagePointsMap]
  exact ⟨s, rfl⟩

/-- When the image of the combination map is torsion-free, every character of its kernel is
`periodHom v t` for some tuple `t`. -/
theorem periodHom_surjective
    [Module.IsTorsionFree ℤ (LinearMap.range (Fintype.linearCombination ℤ v))] :
    Function.Surjective (periodHom v (A := A)) := by
  classical
  let V := Fintype.linearCombination ℤ v
  have : Module.IsTorsionFree ℤ ((κ → ℤ) ⧸ V.ker) :=
    Function.Injective.moduleIsTorsionFree V.quotKerEquivRange V.quotKerEquivRange.injective
      (map_smul V.quotKerEquivRange)
  obtain ⟨Q, hQ⟩ := V.ker.exists_isCompl_iff_isTorsionFree_quotient.mpr inferInstance
  let r := V.ker.projectionOnto Q hQ
  intro χ
  let χ' := χ.comp r.toAddMonoidHom.toMultiplicative
  refine ⟨freeAbelianPiCharEquiv χ', ?_⟩
  rw [periodHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  apply MonoidHom.ext
  intro x
  simp only [χ', MonoidHom.comp_apply, MonoidHom.compHom'_apply_apply,
    AddMonoidHom.coe_toMultiplicative, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
    Submodule.subtype_apply, toAdd_ofAdd, r, Submodule.projectionOnto_apply_left, ofAdd_toAdd]

end TauCeti.SplitTorus
