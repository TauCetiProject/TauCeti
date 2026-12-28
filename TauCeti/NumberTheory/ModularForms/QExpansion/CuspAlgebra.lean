/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.PolynomialRelation
public import TauCeti.RingTheory.LaurentSeries.Norm
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.CoeffBound
import TauCeti.NumberTheory.ModularForms.QExpansion.SeriesDerivative
import TauCeti.RingTheory.PowerSeries.Expand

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
(`periodicCuspMeromorphicSubalgebra.exists_eval_eq_and_laurentQExpansionAlgHom_eq`). It is also
the sum of the series at the variable `X`, for the `X`-adic norm
(`periodicCuspMeromorphicSubalgebra.exists_eval_eq_and_laurentQExpansionAlgHom_eq_of_hasSum`). For
an integral power series in `q = exp (2 π i τ)` and the period `M`, a positive integer, it is the
value of that power series at `q = X ^ M`
(`periodicCuspMeromorphicSubalgebra.exists_eval_eq_and_laurentQExpansionAlgHom_eq_evalIntSeries`).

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

open TauCeti.LaurentSeries in
/-- **Functions and Laurent series given by the same power series.** For `h > 0`, let `G` be a power
series with sum `f τ` at `exp (2 π i τ / h)` for every `τ`, and with sum `Z` at `X` for the `X`-adic
norm. Then some element of the algebra has the values `f τ` and the Laurent expansion `Z`. -/
theorem exists_eval_eq_and_laurentQExpansionAlgHom_eq_of_hasSum (hh : 0 < h) {G : PowerSeries ℂ}
    {f : ℍ → ℂ} {Z : LaurentSeries ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ G.coeff n * Periodic.qParam h τ ^ n) (f τ))
    (hZ : letI := xAdicNormedField ℂ
      HasSum (fun n ↦ HahnSeries.C (G.coeff n) *
        ((unitX : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) ^ n) Z) :
    ∃ F : periodicCuspMeromorphicSubalgebra h, (∀ τ, eval τ F = f τ) ∧
      laurentQExpansionAlgHom h F = Z := by
  obtain ⟨F, hF, hG⟩ := exists_eval_eq_and_laurentQExpansionAlgHom_eq hh hf
  let _ := xAdicNormedField ℂ
  refine ⟨F, hF, hG.trans (HasSum.unique (G.hasSum_coe_monomial.congr_fun fun n ↦ ?_) hZ)⟩
  rw [PowerSeries.monomial_eq_C_mul_X_pow, map_mul, map_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X, val_unitX]

open TauCeti.LaurentSeries in
/-- **Integral power series in `q = exp (2 π i τ)`** give elements of the algebra at every period
`M ≥ 1`: if `P` has sum `f τ` at `exp (2 π i τ)` for every `τ`, some element has the values `f τ`,
and its Laurent expansion in `X = exp (2 π i τ / M)` is the value of `P` at `X ^ M`. -/
theorem exists_eval_eq_and_laurentQExpansionAlgHom_eq_evalIntSeries (M : ℕ) [NeZero M]
    (P : PowerSeries ℤ) {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum
      (fun n ↦ ((P.coeff n : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) (f τ)) :
    ∃ F : periodicCuspMeromorphicSubalgebra M, (∀ τ, eval τ F = f τ) ∧
      laurentQExpansionAlgHom M F =
        (letI := xAdicNormedField ℂ
        letI := xAdicNormedField_completeSpace (K := ℂ)
        letI := xAdicNormedField_isUltrametricDist (K := ℂ)
        evalIntSeries ((unitX ^ M : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ)
          (xAdicNormedField_norm_unitX_pow_lt_one M) P) := by
  let _ := xAdicNormedField ℂ
  let _ := xAdicNormedField_completeSpace (K := ℂ)
  let _ := xAdicNormedField_isUltrametricDist (K := ℂ)
  have hM := NeZero.ne M
  refine exists_eval_eq_and_laurentQExpansionAlgHom_eq_of_hasSum
    (Nat.cast_pos.mpr (NeZero.pos M)) (G := (P.map (Int.castRingHom ℂ)).expand M hM)
    (fun τ ↦ ?_) ?_
  · refine (PowerSeries.hasSum_expand_iff (RingHom.id ℂ) M hM).mpr ?_
    have h := TauCeti.Periodic.qParam_nat_mul_pow (h := 1) hM τ
    rw [mul_one] at h
    rw [h]
    simpa [Periodic.qParam] using hf τ
  · refine (PowerSeries.hasSum_expand_iff
      (HahnSeries.C : ℂ →+* LaurentSeries ℂ) M hM).mpr ?_
    simp only [PowerSeries.coeff_map, eq_intCast, map_intCast]
    rw [evalIntSeries_apply, Units.val_pow_eq_pow_val]
    exact (summable_intCast_mul_pow (fun n ↦ P.coeff n)
      (by simpa using xAdicNormedField_norm_unitX_pow_lt_one (K := ℂ) M)).hasSum

end periodicCuspMeromorphicSubalgebra

end TauCeti.UpperHalfPlane
