/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# The algebra of periodic holomorphic functions meromorphic at the cusp

For a real number `h`, the holomorphic functions on the upper half-plane which have period `h` and
whose cusp function in `exp (2 π i τ / h)` is meromorphic at `0` form a `ℂ`-algebra
`TauCeti.UpperHalfPlane.periodicCuspMeromorphicSubalgebra h`. Its units are the functions without
zeros on `ℍ` (`periodicCuspMeromorphicSubalgebra.isUnit_iff`): inverting such a function creates no
pole in `ℍ`, and the inverse of a meromorphic germ is meromorphic. So an algebraic object given by
equations and inequations between such functions, for instance an elliptic curve, is an object over
this algebra as soon as it is one at every point of `ℍ`.

Weak forms on `Γ(N)`, of any weight, lie in the algebra at period `N`
(`TauCeti.IsWeakForm.mem_periodicCuspMeromorphicSubalgebra`).
-/

public section

open UpperHalfPlane ModularForm Function
open scoped Manifold MatrixGroups

namespace TauCeti.UpperHalfPlane

/-- **The algebra of holomorphic functions on `ℍ` of period `h` that are meromorphic at `i∞`**,
as a subalgebra of all functions on `ℍ`. -/
def periodicCuspMeromorphicSubalgebra (h : ℝ) : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f ∧ Periodic (f ∘ ofComplex) h ∧ MeromorphicAt (cuspFunction h f) 0}
  algebraMap_mem' c := ⟨mdifferentiable_const, fun _ ↦ rfl,
    meromorphicAt_cuspFunction_const c⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    meromorphicAt_cuspFunction_add hf.2.2 hg.2.2⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1,
    meromorphicAt_cuspFunction_mul hf.2.2 hg.2.2⟩

variable {h : ℝ} {f : ℍ → ℂ}

/-- Membership is holomorphy, periodicity and meromorphy of the cusp function at `0`. -/
theorem mem_periodicCuspMeromorphicSubalgebra : f ∈ periodicCuspMeromorphicSubalgebra h ↔
    MDiff f ∧ Periodic (f ∘ ofComplex) h ∧ MeromorphicAt (cuspFunction h f) 0 :=
  Iff.rfl

namespace periodicCuspMeromorphicSubalgebra

/-- Evaluation at a point of the upper half-plane. -/
def eval (τ : ℍ) : periodicCuspMeromorphicSubalgebra h →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : ℍ ↦ ℂ) τ).comp (periodicCuspMeromorphicSubalgebra h).val

@[simp]
theorem eval_apply (τ : ℍ) (f : periodicCuspMeromorphicSubalgebra h) : eval τ f = f.val τ := (rfl)

/-- An element is determined by its values. -/
theorem ext_eval {f g : periodicCuspMeromorphicSubalgebra h}
    (H : ∀ τ, eval τ f = eval τ g) : f = g :=
  Subtype.ext (funext H)

/-- **The units are the functions without zeros on `ℍ`.** -/
theorem isUnit_iff {f : periodicCuspMeromorphicSubalgebra h} : IsUnit f ↔ ∀ τ, eval τ f ≠ 0 := by
  refine ⟨fun hf τ ↦ (hf.map (eval τ)).ne_zero, fun hf ↦ ?_⟩
  obtain ⟨hhol, hper, hmer⟩ := mem_periodicCuspMeromorphicSubalgebra.mp f.property
  refine .of_mul_eq_one ⟨f.val⁻¹, mem_periodicCuspMeromorphicSubalgebra.mpr ⟨hhol.inv hf,
    hper.comp (·⁻¹), UpperHalfPlane.meromorphicAt_cuspFunction_inv hmer⟩⟩ (ext_eval fun τ ↦ ?_)
  simpa using mul_inv_cancel₀ (hf τ)

instance : IsReduced (periodicCuspMeromorphicSubalgebra h) :=
  isReduced_of_injective (periodicCuspMeromorphicSubalgebra h).val Subtype.val_injective

end periodicCuspMeromorphicSubalgebra

end TauCeti.UpperHalfPlane

namespace TauCeti

open TauCeti.UpperHalfPlane

/-- A weak form on `Γ(N)`, of any weight, lies in the algebra at period `N`. -/
theorem IsWeakForm.mem_periodicCuspMeromorphicSubalgebra {N : ℕ} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm (CongruenceSubgroup.Gamma N) k f) : f ∈ periodicCuspMeromorphicSubalgebra N :=
  UpperHalfPlane.mem_periodicCuspMeromorphicSubalgebra.mpr
    ⟨hf.mdifferentiable, hf.periodic_level, hf.meromorphicAt_cuspFunction_level⟩

end TauCeti
