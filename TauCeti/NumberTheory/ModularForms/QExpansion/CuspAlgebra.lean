/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.PolynomialRelation
import TauCeti.NumberTheory.ModularForms.QExpansion.CoeffBound
import TauCeti.NumberTheory.ModularForms.QExpansion.SeriesDerivative

/-!
# The algebra of periodic holomorphic functions with meromorphic cusp function

For a real number `h`, the holomorphic functions on the upper half-plane which have period `h` and
whose cusp function in `exp (2 π i τ / h)` is meromorphic at `0` form a `ℂ`-algebra
`TauCeti.UpperHalfPlane.periodicCuspMeromorphicSubalgebra h`. For `h > 0` the last condition says
that the function is meromorphic at `i∞`; for `h ≤ 0` it holds automatically, since the cusp
function is then constant near `0`, away from `0` itself.

The units of this algebra are the functions without zeros on `ℍ`
(`periodicCuspMeromorphicSubalgebra.isUnit_iff`): inverting such a function creates no pole in `ℍ`,
and the inverse of a meromorphic germ is meromorphic. So an algebraic object given by
equations and inequations between such functions, for instance an elliptic curve, is an object over
this algebra as soon as it is one at every point of `ℍ`.

Two families of homomorphisms leave the algebra: evaluation at the points of `ℍ`
(`periodicCuspMeromorphicSubalgebra.eval`), and the Laurent expansion at `i∞` in
`exp (2 π i τ / h)` (`periodicCuspMeromorphicSubalgebra.laurentQExpansionAlgHom`). A convergent
power series in `exp (2 π i τ / h)` gives an element whose Laurent expansion is that power series
(`periodicCuspMeromorphicSubalgebra.exists_eval_eq_and_laurentQExpansionAlgHom_eq`).

For an example, see `TauCeti.IsWeakForm.mem_periodicCuspMeromorphicSubalgebra`: weak forms, of any
weight, lie in the algebra at each of their periods.
-/

public section

open UpperHalfPlane Function
open scoped Manifold

namespace TauCeti.UpperHalfPlane

/-- **The algebra of holomorphic functions on `ℍ` of period `h` whose cusp function at period `h` is
meromorphic at `0`**, as a subalgebra of all functions on `ℍ`. For `h > 0` this means that they are
meromorphic at `i∞`; for `h ≤ 0` the condition on the cusp function holds automatically. -/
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
@[simp]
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
  Subtype.ext (funext fun τ ↦ by simpa using H τ)

/-- **The units are the functions without zeros on `ℍ`.** -/
theorem isUnit_iff {f : periodicCuspMeromorphicSubalgebra h} : IsUnit f ↔ ∀ τ, eval τ f ≠ 0 := by
  refine ⟨fun hf τ ↦ (hf.map (eval τ)).ne_zero, fun hf ↦ ?_⟩
  obtain ⟨hhol, hper, hmer⟩ := mem_periodicCuspMeromorphicSubalgebra.mp f.property
  refine .of_mul_eq_one ⟨f.val⁻¹, mem_periodicCuspMeromorphicSubalgebra.mpr ⟨hhol.inv hf,
    hper.comp (·⁻¹), UpperHalfPlane.meromorphicAt_cuspFunction_inv hmer⟩⟩ (ext_eval fun τ ↦ ?_)
  simpa using mul_inv_cancel₀ (hf τ)

instance : IsReduced (periodicCuspMeromorphicSubalgebra h) :=
  isReduced_of_injective (periodicCuspMeromorphicSubalgebra h).val Subtype.val_injective

/-! ### Laurent expansion at `i∞` -/

/-- The Laurent expansion at `i∞` in `exp (2 π i τ / h)`, as a homomorphism on the algebra of
periodic holomorphic functions with meromorphic cusp function. -/
noncomputable def laurentQExpansionAlgHom (h : ℝ) :
    periodicCuspMeromorphicSubalgebra h →ₐ[ℂ] LaurentSeries ℂ :=
  (UpperHalfPlane.laurentQExpansionAlgHom h).comp (Subalgebra.inclusion fun _ hf ↦
    mem_cuspMeromorphicSubalgebra.mpr (mem_periodicCuspMeromorphicSubalgebra.mp hf).2.2)

@[simp]
theorem laurentQExpansionAlgHom_apply (f : periodicCuspMeromorphicSubalgebra h) :
    laurentQExpansionAlgHom h f = laurentQExpansion h f.val := by
  simp [laurentQExpansionAlgHom]

/-- **Functions given by a power series at `i∞`.** For `h > 0`, a function on `ℍ` which is the sum
of a power series `G` in `exp (2 π i τ / h)` lies in the algebra, and `G` is its Laurent
expansion. -/
theorem exists_eval_eq_and_laurentQExpansionAlgHom_eq (hh : 0 < h) {G : PowerSeries ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ G.coeff n * Periodic.qParam h τ ^ n) (f τ)) :
    ∃ F : periodicCuspMeromorphicSubalgebra h, (∀ τ, eval τ F = f τ) ∧
      laurentQExpansionAlgHom h F = G := by
  have hf' (τ : ℍ) : HasSum
      (fun n : ℕ ↦ G.coeff n * Complex.exp (2 * Real.pi * Complex.I * n * τ / h)) (f τ) :=
    (hf τ).congr_fun fun n ↦ by
      rw [Periodic.qParam, ← Complex.exp_natCast_mul]
      ring_nf
  have hhol : MDiff f := mdifferentiable_of_hasSum_cexp hh hf'
  have hper : Periodic (f ∘ ofComplex) h :=
    UpperHalfPlane.periodic_comp_ofComplex (apply_vadd_of_hasSum_cexp hh.ne' hf')
  have han := UpperHalfPlane.analyticAt_cuspFunction_zero hh hper hhol
    (UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion hh hf)
  refine ⟨⟨f, hhol, hper, han.meromorphicAt⟩, fun τ ↦ by simp, ?_⟩
  rw [laurentQExpansionAlgHom_apply, laurentQExpansion_of_analyticAt han]
  exact congrArg _ (PowerSeries.ext fun n ↦
    qExpansion_coeff_of_hasSum_cexp hh hf' n)

end periodicCuspMeromorphicSubalgebra

end TauCeti.UpperHalfPlane
