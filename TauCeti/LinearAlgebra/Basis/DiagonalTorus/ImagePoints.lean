/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Quotient
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.BigOperators.ZPow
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
  rw [imagePointsMap, MonoidHom.comp_apply, quotientCharTorusPoint_apply]
  apply congrArg s
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  exact ((Fintype.linearCombination ℤ v).quotKerEquivRange_apply_mk (Pi.single i 1)).trans
    (by simp)

/-- Characters of the image group are determined by the chosen generators. -/
theorem imagePointsMap_injective : Function.Injective (imagePointsMap v (A := A)) := by
  classical
  exact (quotientCharTorusPoint_injective _).comp (imageCharEquiv v).injective

/-- The homomorphism `t ↦ (x ↦ ∏ i, t i ^ x i)` evaluates a tuple on the relations
`ker V`. -/
noncomputable def periodHom :
    (κ → Aˣ) →* (Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v)) →* Aˣ) where
  toFun t :=
    { toFun := fun x ↦ torusCharacter t x.toAdd.val
      map_one' := torusCharacter_zero t
      map_mul' := fun x y ↦ torusCharacter_add t x.toAdd.val y.toAdd.val }
  map_one' := MonoidHom.ext fun x ↦ torusCharacter_one x.toAdd.val
  map_mul' t s := MonoidHom.ext fun x ↦ torusCharacter_mul t s x.toAdd.val
/-- Evaluation of the period homomorphism on a relation of the vectors. -/
@[simp] theorem periodHom_apply (t : κ → Aˣ)
    (x : Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v))) :
    periodHom v t x = ∏ i : κ, t i ^ (x.toAdd.val i) :=
  torusCharacter_def _ _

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
    exact DFunLike.congr_fun (MonoidHom.mem_ker.mp ht) (Multiplicative.ofAdd ⟨x, hx⟩)
  · intro ht
    exact MonoidHom.mem_ker.mpr (MonoidHom.ext fun x ↦ ht _ x.toAdd.property)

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
  refine ⟨fun i ↦ χ (Multiplicative.ofAdd (r (Pi.single i 1))), MonoidHom.ext fun x ↦ ?_⟩
  have hrx : r x.toAdd.val = x.toAdd := Submodule.projectionOnto_apply_left hQ x.toAdd
  have hx := pi_eq_sum_univ' x.toAdd.val
  rw [periodHom_apply, ← χ.map_ofAdd_sum_zsmul x.toAdd.val (fun i ↦ r (Pi.single i 1))]
  have hsum : ∑ i : κ, x.toAdd.val i • r (Pi.single i 1) = x.toAdd := by
    conv_rhs => rw [← hrx, hx, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (map_smul r _ _).symm
  rw [hsum, ofAdd_toAdd]
end TauCeti.SplitTorus
