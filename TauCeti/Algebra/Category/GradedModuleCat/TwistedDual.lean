/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.GradedDimension
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Graded duals twisted by an anti-homomorphism

Let `A` be a `k`-algebra with homogeneous pieces `𝒜 : ℤ → Submodule k A`, and let
`ω : A →ₐ[k] Aᵐᵒᵖ` be an anti-homomorphism of degree zero: `ω(𝒜 i) ⊆ 𝒜 i`. For a graded
`A`-module `M` that is finite over `k`, the linear dual

`M^⊛ = Hom_k(M, k) = ⨁_d Hom_k(M_(-d), k)`,

with a functional of degree `d` supported on `M_(-d)`, is again a graded `A`-module for the action
`(a • f)(m) = f(ω(a) • m)` (`TauCeti.GradedModuleCat.twistedDual`). The anti-homomorphism is what
makes this a left action. For a quiver Hecke algebra `ω` is the anti-involution fixing the
generators, and `M ↦ M^⊛` is the duality of Khovanov and Lauda on finite-dimensional graded
modules, used to single out the self-dual shift of each graded simple module.

The construction is contravariant in `M` (`TauCeti.GradedModuleCat.twistedDualMap`), turns the
shift `M{s}` into `M^⊛{-s}` (`TauCeti.GradedModuleCat.twistedDualShiftIso`), and is an involution
up to isomorphism when `ω` is, on modules finite projective over `k`
(`TauCeti.GradedModuleCat.twistedDualTwistedDualIso`). It inverts graded dimensions: over a field,
for `e` of degree zero fixed by `ω`, the subspace `e • (M^⊛)_d` is the range of the transpose of
the action of `e` on `M_(-d)`, so the graded dimension of `e • M^⊛` is that of `e • M` with `q`
replaced by `q⁻¹` (`TauCeti.GradedModuleCat.smulGradedDimension_twistedDual`). Applied to the
idempotents `e(𝐢)` of a quiver Hecke algebra, this says that the character of `M^⊛` is the bar
conjugate of the character of `M`.

The anti-homomorphism may be given as any `AlgHomClass`, for instance an anti-automorphism
`A ≃ₐ[k] Aᵐᵒᵖ`.

## Main definitions

* `TauCeti.GradedModuleCat.TwistedDual`: the ungraded `A`-module `Hom_k(M, k)` twisted by `ω`.
* `TauCeti.GradedModuleCat.twistedDual`: the graded module `M^⊛`.
* `TauCeti.GradedModuleCat.twistedDualMap`: the transpose `N^⊛ ⟶ M^⊛` of a morphism `M ⟶ N`.
* `TauCeti.GradedModuleCat.twistedDualShiftIso`: the isomorphism `(M{s})^⊛ ≅ M^⊛{-s}`.
* `TauCeti.GradedModuleCat.twistedDualTwistedDualIso`: the evaluation isomorphism `M ≅ M^⊛⊛`.

## Main results

* `TauCeti.GradedModuleCat.mem_twistedDual_piece_iff`: a functional of degree `d` vanishes on
  every homogeneous piece of `M` except `M_(-d)`.
* `TauCeti.GradedModuleCat.smulGradedDimension_twistedDual`: `gdim(e • M^⊛)` is the bar conjugate
  of `gdim(e • M)`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, for the duality `⊛` on graded modules over quiver Hecke
  algebras.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory MulOpposite LaurentPolynomial
open scoped Pointwise

universe v uk uA

section Construction

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]

/-! ### The twisted dual of a module -/

section Module

/-- The linear dual `Hom_k(M, k)` of an `A`-module `M`, on which `A` acts through the
anti-homomorphism `ω` by `(a • f)(m) = f(ω(a) • m)`. The anti-homomorphism is what makes this a
left action. -/
def TwistedDual (_ω : A →ₐ[k] Aᵐᵒᵖ) (M : Type v) [AddCommGroup M] [Module k M] :
    Type (max v uk) :=
  Module.Dual k M

variable (ω : A →ₐ[k] Aᵐᵒᵖ) (M : Type v) [AddCommGroup M] [Module k M]

namespace TwistedDual

instance : AddCommGroup (TwistedDual ω M) := inferInstanceAs (AddCommGroup (Module.Dual k M))

instance : Module k (TwistedDual ω M) := inferInstanceAs (Module k (Module.Dual k M))

instance : FunLike (TwistedDual ω M) M k := inferInstanceAs (FunLike (Module.Dual k M) M k)

instance : LinearMapClass (TwistedDual ω M) k M k :=
  inferInstanceAs (LinearMapClass (Module.Dual k M) k M k)

variable {M ω}

/-- Functionals on `M` are determined by their values. -/
@[ext]
theorem ext {φ ψ : TwistedDual ω M} (h : ∀ m, φ m = ψ m) : φ = ψ :=
  DFunLike.ext _ _ h

/-- Functionals add pointwise. -/
@[simp]
theorem add_apply (φ ψ : TwistedDual ω M) (m : M) : (φ + ψ) m = φ m + ψ m :=
  (rfl)

/-- The zero functional vanishes everywhere. -/
@[simp]
theorem zero_apply (m : M) : (0 : TwistedDual ω M) m = 0 :=
  (rfl)

/-- The base ring acts on the twisted dual pointwise. -/
@[simp]
theorem smul_apply_base (c : k) (φ : TwistedDual ω M) (m : M) : (c • φ) m = c • φ m :=
  (rfl)

variable (ω M) in
/-- The twisted dual is the linear dual as a `k`-module. -/
def toDual : TwistedDual ω M ≃ₗ[k] Module.Dual k M :=
  LinearEquiv.refl k (Module.Dual k M)

@[simp]
theorem toDual_apply (φ : TwistedDual ω M) (m : M) : toDual ω M φ m = φ m :=
  (rfl)

@[simp]
theorem toDual_symm_apply (φ : Module.Dual k M) (m : M) : (toDual ω M).symm φ m = φ m :=
  (rfl)

variable [Module A M] [IsScalarTower k A M]

instance : Module A (TwistedDual ω M) :=
  letI : Module Aᵈᵐᵃ (TwistedDual ω M) := inferInstanceAs (Module Aᵈᵐᵃ (Module.Dual k M))
  Module.compHom (TwistedDual ω M)
    { toFun a := DomMulAct.mk (unop (ω a))
      map_one' := by rw [map_one, unop_one, DomMulAct.mk_one]
      map_mul' a b := by rw [map_mul, unop_mul, DomMulAct.mk_mul]
      map_zero' := by rw [map_zero, unop_zero]; rfl
      map_add' a b := by rw [map_add, MulOpposite.unop_add]; rfl : A →+* Aᵈᵐᵃ }

/-- `A` acts on the twisted dual through `ω`: `(a • f)(m) = f(ω(a) • m)`. -/
@[simp]
theorem smul_apply (a : A) (φ : TwistedDual ω M) (m : M) : (a • φ) m = φ (unop (ω a) • m) :=
  (rfl)

instance : IsScalarTower k A (TwistedDual ω M) :=
  ⟨fun c a φ ↦ ext fun m ↦ by
    rw [smul_apply, smul_apply_base, smul_apply, AlgHom.map_smul_of_tower,
      MulOpposite.unop_smul, smul_assoc, map_smul]⟩

end TwistedDual

end Module

/-! ### The twisted graded dual -/

variable {𝒜 : ℤ → Submodule k A} {F : Type*} [FunLike F A Aᵐᵒᵖ] [AlgHomClass F k A Aᵐᵒᵖ] (ω : F)

/-- For `ω` of degree zero, the twisted action on the graded dual raises degrees as the action
of `A` does. -/
theorem gradedSMul_twistedDual
    (hω : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → unop (ω a) ∈ 𝒜 i) (M : GradedModuleCat.{v} 𝒜)
    (hD : {p | M.grading.dualPiece p ≠ ⊥}.Finite) :
    SetLike.GradedSMul 𝒜
      ((M.grading.dual hD).map (TwistedDual.toDual (AlgHom.ofClass ω) M).symm).piece := by
  refine ⟨fun {i p} a φ ha hφ ↦ ?_⟩
  simp only [InternalGrading.mem_map_piece_iff, InternalGrading.dual_piece,
    InternalGrading.mem_dualPiece_iff] at hφ ⊢
  intro q m hm hq
  have ham : unop (ω a) • m ∈ M.grading.piece (i + q) :=
    SetLike.GradedSMul.smul_mem (B := M.grading.piece) (hω ha) hm
  rw [vadd_eq_add] at hq
  simp only [LinearEquiv.symm_symm, TwistedDual.toDual_apply, TwistedDual.smul_apply,
    AlgHom.coe_ofClass] at hφ ⊢
  exact hφ (i + q) _ ham (by omega)

variable (hω : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → unop (ω a) ∈ 𝒜 i)

/-- The **twisted graded dual** `M^⊛` of a graded module `M` finite over `k`: the linear dual
`Hom_k(M, k)`, graded with the functionals supported on `M_(-d)` in degree `d`, on which `A` acts
through the anti-homomorphism `ω` by `(a • f)(m) = f(ω(a) • m)`. -/
def twistedDual (M : GradedModuleCat.{v} 𝒜) [Module.Finite k M] :
    GradedModuleCat.{max v uk} 𝒜 where
  carrier := TwistedDual (AlgHom.ofClass ω) M
  grading := (M.grading.dual (M.grading.finite_dualPiece_ne_bot
    M.grading.finite_piece_ne_bot)).map (TwistedDual.toDual (AlgHom.ofClass ω) M).symm
  gradedSMul := gradedSMul_twistedDual ω hω M _

variable (M : GradedModuleCat.{v} 𝒜) [Module.Finite k M]

instance : FunLike (twistedDual ω hω M) M k :=
  inferInstanceAs (FunLike (TwistedDual (AlgHom.ofClass ω) M) M k)

instance : LinearMapClass (twistedDual ω hω M) k M k :=
  inferInstanceAs (LinearMapClass (TwistedDual (AlgHom.ofClass ω) M) k M k)

variable {ω hω M} in
/-- Elements of the twisted dual are determined by their values. -/
@[ext]
theorem twistedDual_ext {φ ψ : twistedDual ω hω M} (h : ∀ m, φ m = ψ m) : φ = ψ :=
  DFunLike.ext _ _ h

/-- `A` acts on the twisted dual through `ω`: `(a • f)(m) = f(ω(a) • m)`. -/
@[simp]
theorem twistedDual_smul_apply (a : A) (φ : twistedDual ω hω M) (m : M) :
    (a • φ) m = φ (unop (ω a) • m) :=
  (rfl)

/-- The base ring acts on the twisted dual pointwise. -/
@[simp]
theorem twistedDual_smul_apply_base (c : k) (φ : twistedDual ω hω M) (m : M) :
    (c • φ) m = c • φ m :=
  (rfl)

/-- Functionals on the twisted dual add pointwise. -/
@[simp]
theorem twistedDual_add_apply (φ ψ : twistedDual ω hω M) (m : M) : (φ + ψ) m = φ m + ψ m :=
  (rfl)

/-- The zero functional of the twisted dual vanishes everywhere. -/
@[simp]
theorem twistedDual_zero_apply (m : M) : (0 : twistedDual ω hω M) m = 0 :=
  (rfl)

/-- The underlying `k`-module of the twisted dual is the linear dual. -/
def twistedDualEquiv : twistedDual ω hω M ≃ₗ[k] Module.Dual k M :=
  TwistedDual.toDual (AlgHom.ofClass ω) M

@[simp]
theorem twistedDualEquiv_apply (φ : twistedDual ω hω M) (m : M) :
    twistedDualEquiv ω hω M φ m = φ m :=
  (rfl)

@[simp]
theorem twistedDualEquiv_symm_apply (φ : Module.Dual k M) (m : M) :
    (twistedDualEquiv ω hω M).symm φ m = φ m :=
  (rfl)

/-- A functional has degree `d` in the twisted dual exactly when it vanishes on every homogeneous
piece of `M` other than `M_(-d)`. -/
theorem mem_twistedDual_piece_iff (d : ℤ) (φ : twistedDual ω hω M) :
    φ ∈ (twistedDual ω hω M).grading.piece d ↔
      ∀ q (m : M), m ∈ M.grading.piece q → q ≠ -d → φ m = 0 := by
  -- The grading of `M^⊛` is the dual grading of `M`, transported along `toDual`.
  have h := InternalGrading.mem_map_piece_iff
    (M.grading.dual (M.grading.finite_dualPiece_ne_bot M.grading.finite_piece_ne_bot))
    (TwistedDual.toDual (AlgHom.ofClass ω) M).symm d φ
  rw [InternalGrading.dual_piece, InternalGrading.mem_dualPiece_iff, LinearEquiv.symm_symm] at h
  exact h

/-- A functional of degree `d` sees only the degree-`(-d)` component of its argument. -/
theorem twistedDual_apply_eq_apply_decompose {d : ℤ} {φ : twistedDual ω hω M}
    (hφ : φ ∈ (twistedDual ω hω M).grading.piece d) (m : M) :
    φ m = φ (DirectSum.decompose M.grading.piece m (-d) : M) :=
  M.grading.map_eq_map_decompose (twistedDualEquiv ω hω M φ).toAddMonoidHom
    (fun _ x hx hq ↦ (mem_twistedDual_piece_iff ω hω M d φ).1 hφ _ x hx hq) m

/-! ### Transposes of morphisms -/

variable {M} {N P : GradedModuleCat.{v} 𝒜} [Module.Finite k N] [Module.Finite k P]

/-- The transpose `N^⊛ ⟶ M^⊛` of a morphism `f : M ⟶ N`, precomposition with `f`. -/
def twistedDualMap (f : M ⟶ N) : twistedDual ω hω N ⟶ twistedDual ω hω M :=
  ofHom
    { toFun φ := (twistedDualEquiv ω hω M).symm
        (twistedDualEquiv ω hω N φ ∘ₗ f.hom.restrictScalars k)
      map_add' φ ψ := twistedDual_ext fun m ↦ by simp
      map_smul' a φ := twistedDual_ext fun m ↦ by simp }
    (LinearMap.isHomogeneous_def.2 fun p φ hφ ↦ by
      rw [add_zero, mem_twistedDual_piece_iff]
      intro q m hm hq
      simpa using (mem_twistedDual_piece_iff ω hω N p φ).1 hφ q (f.hom m) (map_mem f hm) hq)

/-- The transpose of `f` precomposes with `f`. -/
@[simp]
theorem twistedDualMap_hom_apply (f : M ⟶ N) (φ : twistedDual ω hω N) (m : M) :
    (twistedDualMap ω hω f).hom φ m = φ (f.hom m) :=
  (rfl)

/-- The transpose of the identity is the identity. -/
@[simp]
theorem twistedDualMap_id : twistedDualMap ω hω (𝟙 M) = 𝟙 (twistedDual ω hω M) :=
  hom_ext <| LinearMap.ext fun φ ↦ twistedDual_ext fun m ↦ by simp

/-- Transposition reverses composition. -/
@[simp]
theorem twistedDualMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    twistedDualMap ω hω (f ≫ g) = twistedDualMap ω hω g ≫ twistedDualMap ω hω f :=
  hom_ext <| LinearMap.ext fun φ ↦ twistedDual_ext fun m ↦ by simp

/-! ### Shifts -/

variable (M) in
/-- The twisted dual turns the shift `M{s}` into the opposite shift: `(M{s})^⊛ ≅ M^⊛{-s}`.
The underlying map is the identity of `Hom_k(M, k)`. -/
def twistedDualShiftIso (s : ℤ) :
    twistedDual ω hω (M.shiftObj s) ≅ (twistedDual ω hω M).shiftObj (-s) :=
  isoMk
    { toFun φ := (twistedDualEquiv ω hω M).symm (twistedDualEquiv ω hω (M.shiftObj s) φ)
      invFun φ := (twistedDualEquiv ω hω (M.shiftObj s)).symm (twistedDualEquiv ω hω M φ)
      map_add' φ ψ := twistedDual_ext fun m ↦ by simp
      map_smul' a φ := twistedDual_ext fun m ↦ by simp
      left_inv φ := twistedDual_ext fun m ↦ by simp
      right_inv φ := twistedDual_ext fun m ↦ by simp } fun p φ ↦ by
    rw [mem_shiftObj_piece_iff, mem_twistedDual_piece_iff, mem_twistedDual_piece_iff]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, twistedDualEquiv_symm_apply,
      twistedDualEquiv_apply]
    constructor
    · intro h q m hm hq
      exact h (q + s) m (by simpa using hm) (by omega)
    · intro h q m hm hq
      exact h (q - s) m (by simpa [sub_eq_add_neg] using hm) (by omega)

/-- The isomorphism `(M{s})^⊛ ≅ M^⊛{-s}` is the identity on functionals. -/
@[simp]
theorem twistedDualShiftIso_hom_apply (s : ℤ) (φ : twistedDual ω hω (M.shiftObj s)) (m : M) :
    (twistedDualShiftIso ω hω M s).hom.hom φ m = φ m :=
  (rfl)

/-- The inverse of `(M{s})^⊛ ≅ M^⊛{-s}` is the identity on functionals. -/
@[simp]
theorem twistedDualShiftIso_inv_apply (s : ℤ) (φ : (twistedDual ω hω M).shiftObj (-s)) (m : M) :
    (twistedDualShiftIso ω hω M s).inv.hom φ m = φ m :=
  (rfl)

/-- The twisted dual of a finite projective module is finite. -/
instance [Module.Projective k M] : Module.Finite k (twistedDual ω hω M) :=
  inferInstanceAs (Module.Finite k (Module.Dual k M))

/-! ### The double dual -/

section DoubleDual

variable (hωω : ∀ a, unop (ω (unop (ω a))) = a) (M : GradedModuleCat.{max v uk} 𝒜)
  [Module.Finite k M] [Module.Projective k M]

/-- A homogeneous element of `M^⊛⊛` evaluated at the functionals of `M^⊛`: evaluation at `x` has
degree `p` exactly when `x` has degree `p`. Functionals of degree `-r` detect the degree-`r`
component of `x`, since `M` is projective. -/
private theorem mem_piece_iff_eval {p : ℤ} {x : M} :
    x ∈ M.grading.piece p ↔
      ∀ q (φ : twistedDual ω hω M), φ ∈ (twistedDual ω hω M).grading.piece q → q ≠ -p →
        φ x = 0 := by
  refine ⟨fun hx q φ hφ hq ↦ (mem_twistedDual_piece_iff ω hω M q φ).1 hφ p x hx (by omega),
    fun h ↦ ?_⟩
  -- Every component of `x` of degree `r ≠ p` is killed by all functionals, hence vanishes.
  have hcomp (r : ℤ) (hr : r ≠ p) : (DirectSum.decompose M.grading.piece x r : M) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ ↦ ?_
    let proj : M →ₗ[k] M := (M.grading.piece r).subtype ∘ₗ
      DirectSum.component k ℤ (fun q ↦ M.grading.piece q) r ∘ₗ
        (DirectSum.decomposeLinearEquiv M.grading.piece).toLinearMap
    have hproj (m : M) : proj m = DirectSum.decompose M.grading.piece m r := rfl
    have hφ : (twistedDualEquiv ω hω M).symm (ψ ∘ₗ proj) ∈
        (twistedDual ω hω M).grading.piece (-r) := by
      rw [mem_twistedDual_piece_iff]
      intro q m hm hq
      simp [hproj, DirectSum.decompose_of_mem_ne _ hm (by omega : q ≠ r)]
    simpa [hproj] using h (-r) _ hφ (by omega)
  classical
  rw [← DirectSum.sum_support_decompose M.grading.piece x]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  by_cases hr : r = p
  · exact hr ▸ (DirectSum.decompose M.grading.piece x r).property
  · rw [hcomp r hr]
    exact zero_mem _

/-- **The twisted double dual.** For an involutive `ω`, a graded module finite and projective
over `k` is isomorphic to its twisted double dual `M^⊛⊛` by evaluation, `x ↦ (φ ↦ φ x)`. -/
def twistedDualTwistedDualIso : M ≅ twistedDual ω hω (twistedDual ω hω M) :=
  isoMk
    { toFun x := (twistedDualEquiv ω hω (twistedDual ω hω M)).symm
        ((Module.Dual.eval k M x) ∘ₗ (twistedDualEquiv ω hω M).toLinearMap)
      invFun χ := (Module.evalEquiv k M).symm
        (twistedDualEquiv ω hω (twistedDual ω hω M) χ ∘ₗ
          (twistedDualEquiv ω hω M).symm.toLinearMap)
      map_add' x y := twistedDual_ext fun φ ↦ by simp
      map_smul' a x := twistedDual_ext fun φ ↦ by simp [hωω]
      left_inv x := by
        apply (Module.evalEquiv k M).injective
        ext φ
        simp
      right_inv χ := twistedDual_ext fun φ ↦ by simp }
    fun p x ↦ by
      rw [mem_twistedDual_piece_iff, mem_piece_iff_eval ω hω M]
      simp

@[simp]
theorem twistedDualTwistedDualIso_hom_apply (x : M) (φ : twistedDual ω hω M) :
    (twistedDualTwistedDualIso ω hω hωω M).hom.hom x φ = φ x :=
  (rfl)

end DoubleDual

end Construction

/-! ### Graded dimensions -/

section GradedDimension

variable {K : Type uk} [Field K] {A : Type uA} [Ring A] [Algebra K A]
  {𝒜 : ℤ → Submodule K A} {F : Type*} [FunLike F A Aᵐᵒᵖ] [AlgHomClass F K A Aᵐᵒᵖ] (ω : F)
  (hω : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → unop (ω a) ∈ 𝒜 i) (M : GradedModuleCat.{v} 𝒜)
  [Module.Finite K M]

/-- For `e` of degree zero fixed by `ω`, the subspace `e • (M^⊛)_d` has the dimension of
`e • M_(-d)`: under the identification of `M^⊛` with the dual of `M`, it is the range of the
transpose of `m ↦ e • m_(-d)`, whose range is `e • M_(-d)`. -/
theorem finrank_smul_twistedDual_piece {e : A} (he₀ : e ∈ 𝒜 0) (hωe : unop (ω e) = e) (d : ℤ) :
    Module.finrank K ↥(e • (twistedDual ω hω M).grading.piece d) =
      Module.finrank K ↥(e • M.grading.piece (-d)) := by
  -- `E m = e • m_(-d)`, through the projection onto the degree-`(-d)` piece.
  let proj : M →ₗ[K] M := (M.grading.piece (-d)).subtype ∘ₗ
    DirectSum.component K ℤ (fun q ↦ M.grading.piece q) (-d) ∘ₗ
      (DirectSum.decomposeLinearEquiv M.grading.piece).toLinearMap
  have hproj (m : M) : proj m = DirectSum.decompose M.grading.piece m (-d) := rfl
  let E : M →ₗ[K] M := DistribSMul.toLinearMap K M e ∘ₗ proj
  have he : LinearMap.IsHomogeneous (DistribSMul.toLinearMap K M e) M.grading.piece
      M.grading.piece 0 :=
    LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      simpa using SetLike.GradedSMul.smul_mem (B := M.grading.piece) he₀ hx
  -- `E` commutes the action of `e` with the projection.
  have hE (m : M) : E m = DirectSum.decompose M.grading.piece (e • m) (-d) := by
    have h := he.map_decompose (-d) m
    rw [add_zero] at h
    simpa [E, hproj] using h
  have hrange : LinearMap.range E = e • M.grading.piece (-d) := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨_, (DirectSum.decompose M.grading.piece m (-d)).property, by simp [E, hproj]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, by simp [E, hproj, DirectSum.decompose_of_mem_same _ hy]⟩
  have hdual : (e • (twistedDual ω hω M).grading.piece d).map
      (twistedDualEquiv ω hω M).toLinearMap = LinearMap.range E.dualMap := by
    ext ψ
    simp only [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_range,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      refine ⟨twistedDualEquiv ω hω M φ, LinearMap.ext fun m ↦ ?_⟩
      rw [LinearMap.dualMap_apply, twistedDualEquiv_apply, twistedDualEquiv_apply,
        twistedDual_smul_apply, hωe, hE, ← twistedDual_apply_eq_apply_decompose ω hω M hφ]
    · rintro ⟨χ, rfl⟩
      let φ : twistedDual ω hω M := (twistedDualEquiv ω hω M).symm (χ ∘ₗ proj)
      have hφ : φ ∈ (twistedDual ω hω M).grading.piece d := by
        rw [mem_twistedDual_piece_iff]
        intro q m hm hq
        simp [φ, hproj, DirectSum.decompose_of_mem_ne _ hm hq]
      refine ⟨e • φ, ⟨φ, hφ, rfl⟩, LinearMap.ext fun m ↦ ?_⟩
      simp [φ, hωe, hproj, ← hE, E]
  rw [← LinearEquiv.finrank_map_eq (twistedDualEquiv ω hω M), hdual,
    LinearMap.finrank_range_dualMap_eq_finrank_range, hrange]

/-- **The twisted dual inverts graded dimensions.** For `e` of degree zero fixed by `ω`, the
graded dimension of `e • M^⊛` is that of `e • M` with `q` replaced by `q⁻¹`. -/
theorem smulGradedDimension_twistedDual {e : A} (he₀ : e ∈ 𝒜 0) (hωe : unop (ω e) = e) :
    (twistedDual ω hω M).smulGradedDimension e = invert (M.smulGradedDimension e) := by
  ext d
  rw [coeff_smulGradedDimension, invert_apply, coeff_smulGradedDimension,
    finrank_smul_twistedDual_piece ω hω M he₀ hωe d]

end GradedDimension

end TauCeti.GradedModuleCat
