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
`TauCeti.UpperHalfPlane.periodicCuspSubalgebra h`. Its units are the functions without zeros on `ℍ`
(`periodicCuspSubalgebra.isUnit_iff`): inverting such a function creates no pole in `ℍ`, and the
inverse of a meromorphic germ is meromorphic. So an algebraic object given by equations and
inequations between such functions, for instance an elliptic curve, is an object over this algebra
as soon as it is one at every point of `ℍ`.

Weak forms on `Γ(N)`, of any weight, lie in the algebra at period `N`
(`TauCeti.IsWeakForm.mem_periodicCuspSubalgebra`), and a function invariant under a
subgroup is a weak form as soon as its translates by `SL₂(ℤ)` lie in it
(`TauCeti.isWeakForm_of_mem_periodicCuspSubalgebra`).
-/

public section

open UpperHalfPlane ModularForm Function
open scoped Manifold MatrixGroups

namespace TauCeti.UpperHalfPlane

/-- **The algebra of holomorphic functions on `ℍ` of period `h` that are meromorphic at `i∞`**,
as a subalgebra of all functions on `ℍ`. -/
def periodicCuspSubalgebra (h : ℝ) : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f ∧ Periodic (f ∘ ofComplex) h ∧ MeromorphicAt (cuspFunction h f) 0}
  algebraMap_mem' c := ⟨mdifferentiable_const, fun _ ↦ rfl,
    meromorphicAt_cuspFunction_const c⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    meromorphicAt_cuspFunction_add hf.2.2 hg.2.2⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1,
    meromorphicAt_cuspFunction_mul hf.2.2 hg.2.2⟩

variable {h : ℝ} {f : ℍ → ℂ}

/-- Membership is holomorphy, periodicity and meromorphy of the cusp function at `0`. -/
theorem mem_periodicCuspSubalgebra : f ∈ periodicCuspSubalgebra h ↔
    MDiff f ∧ Periodic (f ∘ ofComplex) h ∧ MeromorphicAt (cuspFunction h f) 0 :=
  Iff.rfl

namespace periodicCuspSubalgebra

/-- Evaluation at a point of the upper half-plane. -/
def eval (τ : ℍ) : periodicCuspSubalgebra h →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : ℍ ↦ ℂ) τ).comp (periodicCuspSubalgebra h).val

@[simp]
theorem eval_apply (τ : ℍ) (f : periodicCuspSubalgebra h) : eval τ f = f.val τ := (rfl)

/-- An element is determined by its values. -/
theorem ext_eval {f g : periodicCuspSubalgebra h} (H : ∀ τ, eval τ f = eval τ g) : f = g :=
  Subtype.ext (funext H)

/-- **The units are the functions without zeros on `ℍ`.** -/
theorem isUnit_iff {f : periodicCuspSubalgebra h} : IsUnit f ↔ ∀ τ, eval τ f ≠ 0 := by
  refine ⟨fun hf τ ↦ (hf.map (eval τ)).ne_zero, fun hf ↦ ?_⟩
  obtain ⟨hhol, hper, hmer⟩ := mem_periodicCuspSubalgebra.mp f.property
  refine .of_mul_eq_one ⟨f.val⁻¹, mem_periodicCuspSubalgebra.mpr ⟨hhol.inv hf,
    hper.comp (·⁻¹), UpperHalfPlane.meromorphicAt_cuspFunction_inv hmer⟩⟩ (ext_eval fun τ ↦ ?_)
  simpa using mul_inv_cancel₀ (hf τ)

instance : IsReduced (periodicCuspSubalgebra h) :=
  isReduced_of_injective (periodicCuspSubalgebra h).val Subtype.val_injective

end periodicCuspSubalgebra

end TauCeti.UpperHalfPlane

namespace TauCeti

open TauCeti.UpperHalfPlane

/-- A weak form on `Γ(N)`, of any weight, lies in the algebra at period `N`. -/
theorem IsWeakForm.mem_periodicCuspSubalgebra {N : ℕ} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm (CongruenceSubgroup.Gamma N) k f) : f ∈ periodicCuspSubalgebra N :=
  UpperHalfPlane.mem_periodicCuspSubalgebra.mpr
    ⟨hf.mdifferentiable, hf.periodic_level, hf.meromorphicAt_cuspFunction_level⟩

/-- **A criterion for weak forms**: a function invariant under the weight-`k` slash action of `Γ` is
a weak form on `Γ` as soon as all its translates by `SL₂(ℤ)` are holomorphic and periodic of period
`h > 0`, and meromorphic at `i∞`. -/
theorem isWeakForm_of_mem_periodicCuspSubalgebra {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h) (hinv : ∀ γ ∈ Γ, f ∣[k] γ = f)
    (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ ∈ periodicCuspSubalgebra h) : IsWeakForm Γ k f := by
  refine ⟨?_, hinv, fun g ↦ ?_⟩
  swap
  · obtain ⟨-, hper, hmer⟩ := UpperHalfPlane.mem_periodicCuspSubalgebra.mp (hf g)
    exact UpperHalfPlane.exists_isBigO_exp_of_meromorphicAt_cuspFunction hh hper hmer
  simpa using (UpperHalfPlane.mem_periodicCuspSubalgebra.mp (hf 1)).1

end TauCeti
