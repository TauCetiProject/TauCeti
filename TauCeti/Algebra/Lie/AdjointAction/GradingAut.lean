/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Weights.Eigenvector
public import TauCeti.LinearAlgebra.Submodule.EqOn
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.LinearAlgebra.Eigenspace.BaseChange
import TauCeti.LinearAlgebra.End.DiagonalAction
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The grading automorphisms attached to an integral semisimple element

Let `L` be a Lie algebra over a commutative ring `R` and let `h ∈ L` be an element whose adjoint
action is diagonalizable with integer eigenvalues: `L` is the internal direct sum of the
eigenspaces `L(j)` of `ad h` at the integers `j`. The bracket adds eigenvalues
(`TauCeti.lie_mem_eigenspace_toEnd_add`, in `TauCeti.Algebra.Lie.Weights.Eigenvector`), so
`L = ⨁ⱼ L(j)` is a `ℤ`-graded Lie algebra, and every unit `s` of `R` defines a Lie automorphism
`TauCeti.gradingAut` of `L` acting on `L(j)` by `s ^ j`.

When `L` is the Lie algebra of an algebraic group `G` over a field of characteristic zero and `h`
is the differential of a cocharacter `λ : 𝔾ₘ → G`, the eigenspace `L(j)` is the weight space of
`Ad ∘ λ` of weight `j`, so `Ad (λ s)` acts on `L(j)` by `s ^ j`. Since the `L(j)` span `L`,
`Ad (λ s)` is the grading automorphism at `s`. This is how the adjoint action of the cocharacter
attached to an `sl₂` triple enters the geometry of nilpotent orbits, for instance in the
contracting action on a Slodowy slice (`TauCeti.Algebra.Lie.Sl2.SlodowySlice.Basic`).

## Main definitions

* `TauCeti.gradingAut hh s`: the Lie automorphism of `L` acting on `L(j)` by `s ^ j`, where
  `hh` states that the integer eigenspaces of `ad h` form an internal direct sum.

## Main results

* `TauCeti.gradingAut_apply_of_mem`: the characterizing property of `TauCeti.gradingAut`.
* `TauCeti.gradingAut_mul_apply`, `TauCeti.gradingAut_one_apply` and `TauCeti.gradingAut_symm`:
  `s ↦ gradingAut hh s` is a group homomorphism from `Rˣ` to the automorphisms of `L`.
* `TauCeti.subsingleton_of_isInternal_eigenspace_of_charP_pos`: in positive characteristic the
  grading forces `L` to be trivial, so for nontrivial `L` it forces characteristic zero
  (`TauCeti.charZero_of_isInternal_eigenspace`).
* `LieHom.map_gradingAut`: a Lie algebra homomorphism `φ` with `φ h = h'` intertwines the
  grading automorphisms of `h` and of `h'`. In particular Lie endomorphisms fixing `h` commute
  with the grading automorphisms.
* `TauCeti.isInternal_eigenspace_ad_one_tmul`: over a flat extension of scalars the integer
  eigenspaces of `1 ⊗ h` again form an internal direct sum, so `1 ⊗ h` has grading automorphisms at
  all units of the extended coefficients. They are computed on pure tensors by
  `TauCeti.gradingAut_tmul_of_mem`.
* `LieAlgebra.ExtendScalars.map_gradingAut`: naturality in the coefficients.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

section Grading

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {h : L}
  (hh : DirectSum.IsInternal fun j : ℤ ↦ (ad R L h).eigenspace (j : R))

include hh in
/-- **In positive characteristic the grading forces `L` to be trivial.** In characteristic `q > 0`,
the eigenspaces of `ad h` at the integers `j` and `j + q` coincide for every `j`, so independence of
the integer eigenspaces makes them all trivial, and `L` is trivial. -/
theorem subsingleton_of_isInternal_eigenspace_of_charP_pos {q : ℕ} [CharP R q] (hq : 0 < q) :
    Subsingleton L := by
  -- The eigenspaces at the integers `j` and `j + q` coincide, so independence kills them all.
  have hbot (j : ℤ) : (ad R L h).eigenspace (j : R) = ⊥ := by
    have hne : j ≠ j + q := by omega
    have hcoe : (((j + q : ℤ)) : R) = (j : R) := by
      push_cast
      rw [CharP.cast_eq_zero, add_zero]
    have hd := hh.submodule_iSupIndep.pairwiseDisjoint hne
    simp only [Function.onFun, hcoe] at hd
    exact disjoint_self.mp hd
  have htop := hh.submodule_iSup_eq_top
  simp only [hbot, iSup_bot] at htop
  exact (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top htop)

include hh in
/-- **The grading forces characteristic zero.** If the integer eigenspaces of `ad h` decompose a
nontrivial Lie algebra over `R`, then `R` has characteristic zero. -/
theorem charZero_of_isInternal_eigenspace [Nontrivial L] : CharZero R := by
  obtain ⟨q, hq⟩ := CharP.exists R
  obtain rfl | hq0 := q.eq_zero_or_pos
  · exact CharP.charP_to_charZero R
  · exact absurd (subsingleton_of_isInternal_eigenspace_of_charP_pos hh hq0)
      (not_subsingleton L)

/-- The linear endomorphism of `L` acting on the `j`-eigenspace of `ad h` by `s ^ j`: decompose,
scale each component, and add the components back up. -/
private noncomputable def gradingMap (s : Rˣ) : L →ₗ[R] L :=
  hh.diagonalAlgHom fun j : ℤ ↦ ((s ^ j : Rˣ) : R)

private theorem gradingMap_apply_of_mem (s : Rˣ) {j : ℤ} {x : L}
    (hx : x ∈ (ad R L h).eigenspace (j : R)) :
    gradingMap hh s x = ((s ^ j : Rˣ) : R) • x :=
  hh.diagonalAlgHom_apply_of_mem _ hx

private theorem gradingMap_gradingMap (s r : Rˣ) (x : L) :
    gradingMap hh s (gradingMap hh r x) = gradingMap hh (s * r) x := by
  have hmul : (fun j : ℤ ↦ (((s * r) ^ j : Rˣ) : R)) =
      (fun j : ℤ ↦ ((s ^ j : Rˣ) : R)) * fun j : ℤ ↦ ((r ^ j : Rˣ) : R) := by
    ext j; simp [mul_zpow]
  rw [gradingMap, gradingMap, gradingMap, hmul, map_mul, mul_apply_eq_comp]

private theorem gradingMap_one (x : L) : gradingMap hh 1 x = x := by
  have hone : (fun j : ℤ ↦ (((1 : Rˣ) ^ j : Rˣ) : R)) = 1 := by ext j; simp
  rw [gradingMap, hone, map_one, one_apply_eq_self]

/-- `gradingMap hh s` preserves brackets with an eigenvector of `ad h`. -/
private theorem gradingMap_lie_of_mem (s : Rˣ) {i : ℤ} {x : L}
    (hx : x ∈ (ad R L h).eigenspace (i : R)) (y : L) :
    gradingMap hh s ⁅x, y⁆ = ⁅gradingMap hh s x, gradingMap hh s y⁆ := by
  -- Both sides are linear in `y`, so it suffices to compare them on eigenvectors.
  refine LinearMap.congr_fun (Submodule.hom_ext_of_iSup_eq_top hh.submodule_iSup_eq_top
    (f := gradingMap hh s ∘ₗ ad R L x) (g := ad R L (gradingMap hh s x) ∘ₗ gradingMap hh s)
    fun j y hy ↦ ?_) y
  have hxy : ⁅x, y⁆ ∈ (ad R L h).eigenspace ((i + j : ℤ) : R) := by
    rw [ad_eq_toEnd] at hy ⊢
    rw [Int.cast_add]
    exact lie_mem_eigenspace_toEnd_add hx hy
  simp only [LinearMap.comp_apply, ad_apply]
  rw [gradingMap_apply_of_mem hh s hxy, gradingMap_apply_of_mem hh s hx,
    gradingMap_apply_of_mem hh s hy]
  simp [smul_smul, zpow_add, mul_comm]

private theorem gradingMap_lie (s : Rˣ) (x y : L) :
    gradingMap hh s ⁅x, y⁆ = ⁅gradingMap hh s x, gradingMap hh s y⁆ := by
  -- Both sides are linear in `y`; on an eigenvector `y` use antisymmetry and the previous lemma.
  refine LinearMap.congr_fun (Submodule.hom_ext_of_iSup_eq_top hh.submodule_iSup_eq_top
    (f := gradingMap hh s ∘ₗ ad R L x) (g := ad R L (gradingMap hh s x) ∘ₗ gradingMap hh s)
    fun j y hy ↦ ?_) y
  simp only [LinearMap.comp_apply, ad_apply]
  rw [← lie_skew, map_neg, gradingMap_lie_of_mem hh s hy, lie_skew]

/-- **The grading automorphism.** If `L` is the internal direct sum of the integer eigenspaces
`L(j)` of `ad h`, then for a unit `s` of `R` this is the Lie automorphism of `L` acting on `L(j)` by
`s ^ j`. It is characterized by `TauCeti.gradingAut_apply_of_mem`.

When `h` is the differential of a cocharacter `λ` of an algebraic group with Lie algebra `L`, this
is the adjoint action `Ad (λ s)`. -/
noncomputable def gradingAut (s : Rˣ) : L ≃ₗ⁅R⁆ L where
  __ := gradingMap hh s
  map_lie' {x y} := gradingMap_lie hh s x y
  invFun := gradingMap hh s⁻¹
  left_inv x := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
    rw [gradingMap_gradingMap, inv_mul_cancel, gradingMap_one]
  right_inv x := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
    rw [gradingMap_gradingMap, mul_inv_cancel, gradingMap_one]

/-- **The grading automorphism at `s` acts on the `j`-eigenspace of `ad h` by `s ^ j`.** -/
theorem gradingAut_apply_of_mem (s : Rˣ) {j : ℤ} {x : L}
    (hx : x ∈ (ad R L h).eigenspace (j : R)) :
    gradingAut hh s x = ((s ^ j : Rˣ) : R) • x :=
  gradingMap_apply_of_mem hh s hx

/-- A linear map out of `L` acting on each integer eigenspace `L(j)` of `ad h` by `s ^ j` is the
grading automorphism at `s`. -/
theorem eq_gradingAut {s : Rˣ} {φ : L →ₗ[R] L}
    (hφ : ∀ (j : ℤ) (x : L), x ∈ (ad R L h).eigenspace (j : R) → φ x = ((s ^ j : Rˣ) : R) • x) :
    φ = ((gradingAut hh s : L ≃ₗ[R] L) : L →ₗ[R] L) :=
  Submodule.hom_ext_of_iSup_eq_top hh.submodule_iSup_eq_top fun j x hx ↦ by
    rw [hφ j x hx, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
      gradingAut_apply_of_mem hh s hx]

/-- The grading automorphisms compose like the units: `gradingAut (s * r) = gradingAut s ∘
gradingAut r`. -/
theorem gradingAut_mul_apply (s r : Rˣ) (x : L) :
    gradingAut hh (s * r) x = gradingAut hh s (gradingAut hh r x) :=
  (gradingMap_gradingMap hh s r x).symm

/-- The grading automorphism at `1` is the identity. -/
@[simp]
theorem gradingAut_one_apply (x : L) : gradingAut hh 1 x = x :=
  gradingMap_one hh x

/-- The inverse of the grading automorphism at `s` is the grading automorphism at `s⁻¹`. -/
@[simp]
theorem gradingAut_symm (s : Rˣ) : (gradingAut hh s).symm = gradingAut hh s⁻¹ :=
  LieEquiv.ext fun x ↦ by
    rw [LieEquiv.symm_apply_eq, ← gradingAut_mul_apply, mul_inv_cancel, gradingAut_one_apply]

/-- The grading automorphisms fix `h`, which lies in the `0`-eigenspace of `ad h`. -/
@[simp]
theorem gradingAut_apply_self (s : Rˣ) : gradingAut hh s h = h := by
  have hh0 : h ∈ (ad R L h).eigenspace ((0 : ℤ) : R) := by
    simp
  rw [gradingAut_apply_of_mem hh s hh0, zpow_zero, Units.val_one, one_smul]

end Grading

section Naturality

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- **Lie algebra homomorphisms intertwine grading automorphisms.** If the integer eigenspaces of
`ad h` decompose `L`, those of `ad h'` decompose `L'` and `φ h = h'`, then `φ ∘ gradingAut s` is
`gradingAut s ∘ φ` for every unit `s`. In particular Lie endomorphisms fixing `h` commute with the
grading automorphisms; for an algebraic group, this says that the centralizer of `h` commutes with
the adjoint action of the cocharacter attached to `h`. -/
theorem _root_.LieHom.map_gradingAut (φ : L →ₗ⁅R⁆ L') {h : L} {h' : L'}
    (hh : DirectSum.IsInternal fun j : ℤ ↦ (ad R L h).eigenspace (j : R))
    (hh' : DirectSum.IsInternal fun j : ℤ ↦ (ad R L' h').eigenspace (j : R)) (hφ : φ h = h')
    (s : Rˣ) (x : L) : φ (gradingAut hh s x) = gradingAut hh' s (φ x) := by
  -- Both sides are linear in `x`; on the `j`-eigenspace of `ad h` both scale by `s ^ j`, because
  -- `φ` carries it into the `j`-eigenspace of `ad h'`.
  refine LinearMap.congr_fun (Submodule.hom_ext_of_iSup_eq_top hh.submodule_iSup_eq_top
    (f := (φ : L →ₗ[R] L') ∘ₗ (gradingAut hh s : L →ₗ[R] L))
    (g := (gradingAut hh' s : L' →ₗ[R] L') ∘ₗ (φ : L →ₗ[R] L')) fun j y hy ↦ ?_) x
  have hφy : φ y ∈ (ad R L' h').eigenspace (j : R) := by
    rw [Module.End.mem_eigenspace_iff, ad_apply] at hy ⊢
    rw [← hφ, ← LieHom.map_lie, hy, map_smul]
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    LieEquiv.coe_toLinearEquiv]
  rw [gradingAut_apply_of_mem hh s hy, gradingAut_apply_of_mem hh' s hφy, map_smul]

end Naturality

/-! ### Extension of scalars -/

section BaseChange

open scoped TensorProduct

variable {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [CommRing A] [Algebra R A]
  {h : L}

/-- If `x` is an eigenvector of `ad h` with integer eigenvalue `j`, then so is `a ⊗ x` for
`ad (1 ⊗ h)`. -/
theorem tmul_mem_eigenspace_ad_one_tmul {j : ℤ} {x : L}
    (hx : x ∈ (ad R L h).eigenspace (j : R)) (a : A) :
    a ⊗ₜ x ∈ (ad A (A ⊗[R] L) (1 ⊗ₜ h)).eigenspace (j : A) := by
  rw [End.mem_eigenspace_iff, ad_apply] at hx ⊢
  rw [ExtendScalars.bracket_tmul, one_mul, hx, ← map_intCast (algebraMap R A), algebraMap_smul,
    TensorProduct.tmul_smul]

variable (A) in
/-- **The integer eigenspaces after extension of scalars.** If the integer eigenspaces of `ad h`
decompose `L`, then those of `ad (1 ⊗ h)` decompose `A ⊗ L`, for every flat `R`-algebra `A`. -/
theorem isInternal_eigenspace_ad_one_tmul [Module.Flat R A]
    (hh : DirectSum.IsInternal fun j : ℤ ↦ (ad R L h).eigenspace (j : R)) :
    DirectSum.IsInternal fun j : ℤ ↦ (ad A (A ⊗[R] L) (1 ⊗ₜ h)).eigenspace (j : A) := by
  convert DirectSum.IsInternal.baseChange (S := A) _ hh using 2 with j
  rw [ad_eq_toEnd, LieModule.toEnd_baseChange, ← map_intCast (algebraMap R A),
    Module.End.eigenspace_baseChange_of_flat, ad_eq_toEnd]

variable [Module.Flat R A] (hh : DirectSum.IsInternal fun j : ℤ ↦ (ad R L h).eigenspace (j : R))

/-- The grading automorphism of `1 ⊗ h` at a unit `s` of `A` sends `a ⊗ x` to `s ^ j a ⊗ x`, for
`x` in the `j`-eigenspace of `ad h`. -/
theorem gradingAut_tmul_of_mem (s : Aˣ) {j : ℤ} {x : L} (hx : x ∈ (ad R L h).eigenspace (j : R))
    (a : A) : gradingAut (isInternal_eigenspace_ad_one_tmul A hh) s (a ⊗ₜ x) =
      (((s ^ j : Aˣ) : A) * a) ⊗ₜ x := by
  rw [gradingAut_apply_of_mem _ s (tmul_mem_eigenspace_ad_one_tmul hx a),
    TensorProduct.smul_tmul', smul_eq_mul]

/-- **Naturality of the grading automorphisms in the coefficients.** A homomorphism `g : A → B` of
flat `R`-algebras carries the grading automorphism of `1 ⊗ h` at `s` to the one at `g s`. -/
theorem _root_.LieAlgebra.ExtendScalars.map_gradingAut {B : Type*} [CommRing B] [Algebra R B]
    [Module.Flat R B] (g : A →ₐ[R] B) (s : Aˣ) (z : A ⊗[R] L) :
    ExtendScalars.map g LieHom.id
        (gradingAut (isInternal_eigenspace_ad_one_tmul A hh) s z) =
      gradingAut (isInternal_eigenspace_ad_one_tmul B hh) (Units.map (g : A →* B) s)
        (ExtendScalars.map g LieHom.id z) := by
  induction z using TensorProduct.inductionOn_iSup hh.submodule_iSup_eq_top with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul j a x hx =>
    rw [gradingAut_tmul_of_mem hh s hx, ExtendScalars.map_apply_tmul,
      ExtendScalars.map_apply_tmul, LieHom.id_apply, gradingAut_tmul_of_mem hh _ hx, map_mul,
      ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

end BaseChange

end TauCeti
