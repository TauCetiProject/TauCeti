/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Quotient
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.LinearAlgebra.Submodule.Primitive
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Periods of tuples of split torus points

For a finite family of vectors with combination map `V`, the tuples arising from characters
of `range V` form the points of a diagonalizable subgroup, the kernel of evaluation on `ker V`.
When `range V` is torsion-free it is a lattice and this subgroup is a subtorus.
-/

public section

namespace TauCeti.SplitTorus

variable {N : Type*} [AddCommGroup N] {κ : Type*} [Fintype κ] (v : κ → N)
  {A : Type*} [CommRing A]

/-- Characters of the image group are characters of the quotient by the relations. -/
noncomputable def imageCharEquiv :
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

/-- The homomorphism `t ↦ (x ↦ ∏ i, t i ^ x i)` on `ker V`.
The period map precomposes this homomorphism with `t ↦ -t⁻¹`. -/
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

/-- The sign character `x ↦ ∏ i, (-1 : Aˣ) ^ (x i)` on `ker V`. -/
noncomputable def signChar :
    Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v)) →* Aˣ :=
  periodHom v (fun _ ↦ (-1 : Aˣ))
/-- Evaluation of the sign character on a relation of the vectors. -/
@[simp] theorem signChar_apply
    (x : Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v))) :
    signChar v (A := A) x = ∏ i : κ, (-1 : Aˣ) ^ (x.toAdd.val i) :=
  periodHom_apply v _ x

/-- The **period map** `t ↦ (x ↦ ∏ i, (-(t i)⁻¹) ^ (x i))`. -/
noncomputable def periodMap (t : κ → Aˣ) :
    Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v)) →* Aˣ :=
  periodHom v (fun i ↦ -(t i)⁻¹)
/-- Evaluation of `periodMap`. -/
@[simp] theorem periodMap_apply (t : κ → Aˣ)
    (x : Multiplicative (LinearMap.ker (Fintype.linearCombination ℤ v))) :
    periodMap v t x = ∏ i : κ, (-(t i)⁻¹) ^ (x.toAdd.val i) :=
  torusCharacter_def _ _

/-- The period map is a translation of `t ↦ (periodHom t)⁻¹` by `signChar`. -/
theorem periodMap_eq_signChar_mul_inv (t : κ → Aˣ) :
    periodMap v t = signChar v * (periodHom v t)⁻¹ := by
  have ht : (fun i ↦ -(t i)⁻¹) = (fun _ ↦ (-1 : Aˣ)) * t⁻¹ := by
    funext i
    apply Units.ext
    simp
  rw [periodMap, ht, map_mul, map_inv, signChar]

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

/-- Two centre tuples have the same period iff they differ by a unique element of `T_V(A)`. -/
theorem periodMap_eq_iff_existsUnique_imagePointsMap {t₁ t₂ : κ → Aˣ} :
    periodMap v t₁ = periodMap v t₂ ↔ ∃! s, imagePointsMap v s * t₁ = t₂ := by
  have h1 : periodMap v t₁ = periodMap v t₂ ↔
      t₂ / t₁ ∈ (periodHom v (A := A)).ker := by
    rw [periodMap_eq_signChar_mul_inv, periodMap_eq_signChar_mul_inv, mul_right_inj,
      MonoidHom.div_mem_ker_iff]
    exact ⟨fun h ↦ (inv_injective h).symm, fun h ↦ congrArg Inv.inv h.symm⟩
  rw [h1, ker_periodHom_eq_range_imagePointsMap, MonoidHom.mem_range, div_eq_mul_inv]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, by dsimp only; rw [hs, inv_mul_cancel_right], fun _ hs' ↦
      imagePointsMap_injective v (by dsimp only at hs'; rw [hs, ← hs', mul_inv_cancel_right])⟩,
    fun ⟨s, hs, _⟩ ↦ ⟨s, by dsimp only at hs; rw [← hs, mul_inv_cancel_right]⟩⟩
/-- When `N` is torsion-free every character of `ker V` is `periodHom v t` for some `t`. -/
theorem periodHom_surjective [Module.IsTorsionFree ℤ N] :
    Function.Surjective (periodHom v (A := A)) := by
  classical
  let V := Fintype.linearCombination ℤ v
  obtain ⟨Q, hQ⟩ := V.ker.exists_isCompl_iff_isTorsionFree_quotient.mpr inferInstance
  let r := V.ker.projectionOnto Q hQ
  intro χ
  refine ⟨fun i ↦ χ (Multiplicative.ofAdd (r (Pi.single i 1))), MonoidHom.ext fun x ↦ ?_⟩
  have hrx : r x.toAdd.val = x.toAdd := Submodule.projectionOnto_apply_left hQ x.toAdd
  have hx := pi_eq_sum_univ' x.toAdd.val
  rw [periodHom_apply, ← χ.map_ofAdd_sum_zsmul x.toAdd.val (fun i ↦ r (Pi.single i 1))]
  rw [show ∑ i : κ, x.toAdd.val i • r (Pi.single i 1) = x.toAdd by
    conv_rhs => rw [← hrx, hx, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (map_smul r _ _).symm]; rfl
/-- When `N` is torsion-free, every character of `ker V` is a period. -/
theorem periodMap_surjective [Module.IsTorsionFree ℤ N] :
    Function.Surjective (periodMap v (A := A)) := fun χ ↦ by
  obtain ⟨t, ht⟩ := periodHom_surjective v (A := A) (signChar v * χ⁻¹)
  refine ⟨t, ?_⟩
  rw [periodMap_eq_signChar_mul_inv, ht]
  rw [mul_inv_rev (signChar v) χ⁻¹, inv_inv χ,
    mul_comm χ (signChar v)⁻¹, ← mul_assoc,
    mul_inv_cancel (signChar v (A := A)), one_mul]

end TauCeti.SplitTorus
