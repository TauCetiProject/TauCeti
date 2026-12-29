/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm.Sections
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.Sections
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.Coefficient

/-!
# The alternating form of a tensor product of line bundles

Let `e : V → A(ℂ)` be a uniformisation of the complex points of a group scheme `A`, with kernel `L`.
The form on `L` attached to a line bundle on `A`
(`TauCeti.SchemePointTopology.IsUniformization.lineBundleForm`) is additive in tensor products: the
products `T₁.value s z * T₂.value t z` of the values of sections of `M` and `N` are, up to one
factor for each `z`, the values of the sections `s ⊗ t` of `M ⊗ N`, and the factors of automorphy
are multiplied. Hence the form is a homomorphism from the group of isomorphism classes of line
bundles to the group of integral bilinear forms on `L`.

## Main definitions

* `TauCeti.SchemePointTopology.IsUniformization.lineBundleClassForm`: the form of a line bundle as a
  homomorphism on the group of line bundle classes.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_tensorObj`: the form of `M ⊗ N` is
  the sum of the forms.
* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_dual`: the form of the dual is the
  negative of the form.
* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_tensorPow`: the form of a tensor
  power.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1, 4.1.
* D. Mumford, *Abelian Varieties*, §2.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory Multiplicative
open TauCeti.AlgebraicGeometry TauCeti.AutomorphicBundles

namespace TauCeti.SchemePointTopology

namespace IsUniformization

variable {k : Type} [CommRing k] [Algebra k ℂ] {A : Over (Spec (.of k))} [GrpObj A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.hom)} {L : Submodule ℤ V}
  (h : IsUniformization e) (hL : e.ker = L.toAddSubgroup)

/-- **The form of a tensor product of line bundles is the sum of their forms.** -/
@[simp]
theorem lineBundleForm_tensorObj (M N : A.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left N] :
    h.lineBundleForm hL (M ⊗ N) = h.lineBundleForm hL M + h.lineBundleForm hL N := by
  obtain ⟨T₁, J₁, hJ₁, hT₁, hE₁⟩ := h.exists_lineBundleForm_eq_alternatingForm hL M
  obtain ⟨T₂, J₂, hJ₂, hT₂, hE₂⟩ := h.exists_lineBundleForm_eq_alternatingForm hL N
  obtain ⟨T⟩ := nonempty_analyticTrivialization (M ⊗ N) h.isAnalyticFamilyAt_toMul
  have hJ (g : Multiplicative L) : Differentiable ℂ fun z ↦ ((J₁ * J₂) g z : ℂ) := by
    simp only [AutomorphyFactor.mul_apply, Units.val_mul]
    exact (hJ₁ g).mul (hJ₂ g)
  rw [hE₁, hE₂, ← AutomorphyFactor.alternatingForm_mul _ _ fun g ↦ (hJ g).continuous]
  -- Compute on the products `s ⊗ t` of all sections of `M` and `N` over a common open.
  refine h.lineBundleForm_eq_alternatingForm_of_family hL T
    (ι := Σ U : A.left.Opens, Γ(M, U) × Γ(N, U)) (U := fun p ↦ p.1)
    (fun p ↦ Scheme.Modules.tmulRight M p.2.2 p.2.1)
    (w := fun p z ↦ T₁.value p.2.1 z * T₂.value p.2.2 z)
    (fun p z hz ↦ (T₁.analyticAt_value p.2.1 hz).mul (T₂.analyticAt_value p.2.2 hz))
    (fun z ↦ ?_) (fun z ↦ ?_) hJ fun l p z _ ↦ ?_
  · obtain ⟨O, σ, τ, hσ, hτ⟩ :=
      Scheme.Modules.exists_mem_nonvanishingLocus_and_mem M N ((e z).toMul.val (closedPoint ℂ))
    refine ⟨⟨O, σ, τ⟩, ?_⟩
    rw [Scheme.Modules.nonvanishingLocus_tmulRight]
    exact ⟨hσ, hτ⟩
  · obtain ⟨c, hc⟩ := T.exists_value_tmulRight_eq_mul T₁ T₂ z
    exact ⟨c, fun p hp ↦ hc p.2.1 p.2.2 hp⟩
  · rw [hT₁, hT₂, AutomorphyFactor.mul_apply, Units.val_mul]
    ring

/-- **The form of a tensor power** of a line bundle is the multiple of the form. -/
@[simp]
theorem lineBundleForm_tensorPow (M : A.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M] (n : ℕ) :
    h.lineBundleForm hL (TauCeti.tensorPow M n) = n • h.lineBundleForm hL M := by
  induction n with
  | zero =>
    rw [zero_nsmul, ← h.lineBundleForm_unit hL]
    exact h.lineBundleForm_eq_of_iso hL
      (eqToIso ((TauCeti.tensorPow_zero M).trans (SheafOfModules.tensorUnit_eq _)))
  | succ n ih =>
    rw [h.lineBundleForm_eq_of_iso hL (eqToIso (TauCeti.tensorPow_succ M n)),
      h.lineBundleForm_tensorObj hL, ih, succ_nsmul']

/-- **The form of a line bundle as a homomorphism** from the group of isomorphism classes of line
bundles on `A`, written additively, to the integral bilinear forms on `L`. -/
noncomputable def lineBundleClassForm :
    Additive (LineBundleClass A.left) →+ LinearMap.BilinForm ℤ L :=
  AddMonoidHom.mk' (fun c ↦ LineBundleClass.lift (fun N ↦ h.lineBundleForm hL N.obj)
    (fun _ _ ⟨i⟩ ↦ h.lineBundleForm_eq_of_iso hL i) c.toMul) fun c d ↦ by
      obtain ⟨N, hN⟩ := LineBundleClass.mk_surjective c.toMul
      obtain ⟨N', hN'⟩ := LineBundleClass.mk_surjective d.toMul
      simp only [toMul_add]
      rw [← hN, ← hN', ← LineBundleClass.mk_tensorProduct, LineBundleClass.lift_mk,
        LineBundleClass.lift_mk, LineBundleClass.lift_mk,
        h.lineBundleForm_eq_of_iso hL (InvertibleSheaf.tensorProductObjIso N N'),
        h.lineBundleForm_tensorObj hL]

/-- The homomorphism `lineBundleClassForm` sends the class of a line bundle to its form. -/
@[simp]
theorem lineBundleClassForm_ofMul_mk (N : InvertibleSheaf A.left) :
    h.lineBundleClassForm hL (.ofMul (.mk N)) = h.lineBundleForm hL N.obj :=
  LineBundleClass.lift_mk N

/-- **The form of the dual line bundle** is the negative of the form. -/
@[simp]
theorem lineBundleForm_dual (M : A.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M] :
    haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left (SheafOfModules.dual M) :=
      SheafOfModules.IsInvertible.dual M
    h.lineBundleForm hL (SheafOfModules.dual M) = -h.lineBundleForm hL M := by
  let N : InvertibleSheaf A.left := ⟨M, inferInstance⟩
  have hN : h.lineBundleForm hL (InvertibleSheaf.dual N).obj = -h.lineBundleForm hL N.obj := by
    rw [← lineBundleClassForm_ofMul_mk, ← LineBundleClass.inv_mk, ofMul_inv, map_neg,
      lineBundleClassForm_ofMul_mk]
  simpa only [InvertibleSheaf.dual_obj] using hN

end IsUniformization

end TauCeti.SchemePointTopology
