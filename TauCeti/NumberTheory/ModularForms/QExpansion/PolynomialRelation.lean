/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
public import TauCeti.Analysis.Meromorphic.BivariatePolynomial
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-!
# Polynomial relations between Laurent expansions at the cusp

Laurent expansion from the algebra of functions meromorphic at the cusp preserves their
complex polynomial relations. In particular, if a polynomial `P (φ, Y)` is a product of linear
factors `Y - g` over the functions meromorphic at the cusp, then the expansions of the `g` are roots
of `P (φ, Y)` over the Laurent series, and `P (φ, Y)` splits over the meromorphic germs at the cusp
(`TauCeti.UpperHalfPlane.splits_map_aeval_mk_cuspFunction`).

## Provenance

Xiangmiao Yin proved the univariate evaluation identity in
[laurentqExpansion_polynomial_eval](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/LaurentQExpansion/Algebra.lean#L282-L296).
Here Laurent expansion is an algebra homomorphism on cusp-meromorphic functions.
-/

public noncomputable section

open UpperHalfPlane Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti.UpperHalfPlane

/-- Functions on the upper half-plane whose cusp function is meromorphic at zero. -/
def cuspMeromorphicSubalgebra (h : ℝ) : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | MeromorphicAt (cuspFunction h f) 0}
  algebraMap_mem' := meromorphicAt_cuspFunction_const
  add_mem' := meromorphicAt_cuspFunction_add
  mul_mem' := meromorphicAt_cuspFunction_mul

/-- Membership in the cusp-meromorphic subalgebra is meromorphicity of the cusp function at zero. -/
@[simp] theorem mem_cuspMeromorphicSubalgebra {h : ℝ} {f : ℍ → ℂ} :
    f ∈ cuspMeromorphicSubalgebra h ↔ MeromorphicAt (cuspFunction h f) 0 := Iff.rfl

/-- Laurent expansion at the cusp as a complex algebra homomorphism. -/
def laurentQExpansionAlgHom (h : ℝ) :
    cuspMeromorphicSubalgebra h →ₐ[ℂ] LaurentSeries ℂ where
  toFun f := laurentQExpansion h f.val
  map_zero' := laurentQExpansion_zero h
  map_one' := laurentQExpansion_one h
  map_add' f g := laurentQExpansion_add f.property g.property
  map_mul' f g := laurentQExpansion_mul f.property g.property
  commutes' c := by
    -- The algebra map into the function algebra is the constant function.
    change laurentQExpansion h (fun _ ↦ c) = algebraMap ℂ (LaurentSeries ℂ) c
    rw [laurentQExpansion_const, LaurentSeries.algebraMap_eq_C_comp, RingHom.comp_apply,
      Algebra.algebraMap_self_apply]

@[simp] theorem laurentQExpansionAlgHom_apply (h : ℝ) (f : cuspMeromorphicSubalgebra h) :
    laurentQExpansionAlgHom h f = laurentQExpansion h f.val := (rfl)

/-- A pointwise bivariate polynomial relation between cusp-meromorphic functions persists
after Laurent expansion. -/
theorem aevalAeval_laurentQExpansion_eq_zero_of_forall {h : ℝ} {f g : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction h f) 0) (hg : MeromorphicAt (cuspFunction h g) 0)
    (P : ℂ[X][Y]) (he : ∀ τ, aevalAeval (f τ) (g τ) P = 0) :
    aevalAeval (laurentQExpansion h f) (laurentQExpansion h g) P = 0 := by
  let a : cuspMeromorphicSubalgebra h := ⟨f, hf⟩
  let b : cuspMeromorphicSubalgebra h := ⟨g, hg⟩
  have hab : aevalAeval a b P = 0 := by
    apply Subtype.ext
    funext τ
    let ev := (Pi.evalAlgHom ℂ (fun _ : ℍ ↦ ℂ) τ).comp (cuspMeromorphicSubalgebra h).val
    -- This is evaluation at τ after forgetting the subalgebra membership proof.
    change ev (aevalAeval a b P) = 0
    exact (Polynomial.aevalAeval_algHom_apply ev a b P).symm.trans (he τ)
  exact (Polynomial.aevalAeval_algHom_apply (laurentQExpansionAlgHom h) a b P).trans
    (by rw [hab, map_zero])

/-- Let `P (φ, Y)` be a product of linear factors `Y - g` over the functions on `ℍ`, where `φ` is
meromorphic at `i∞` in the variable `exp (2 π i τ / h)`. Then the expansion of each `g` that is also
meromorphic at `i∞` in this variable is a root of `P (φ, Y)` among the Laurent series. -/
theorem aevalAeval_laurentQExpansion_eq_zero_of_map_aeval_eq_prod {h : ℝ} {φ f : ℍ → ℂ}
    (hφ : MeromorphicAt (cuspFunction h φ) 0) (hf : MeromorphicAt (cuspFunction h f) 0)
    {P : ℂ[X][Y]} {S : Finset (ℍ → ℂ)} (hfS : f ∈ S)
    (hP : P.map (aeval φ).toRingHom = ∏ g ∈ S, (X - C g)) :
    aevalAeval (laurentQExpansion h φ) (laurentQExpansion h f) P = 0 := by
  refine aevalAeval_laurentQExpansion_eq_zero_of_forall hφ hf P fun τ ↦ ?_
  rw [coe_aevalAeval_eq_evalEval, ← map_evalRingHom_eval, map_evalRingHom_eq_prod hP,
    eval_prod, Finset.prod_eq_zero hfS (by simp)]

/-- If `P (φ, Y)` is a product of linear factors `Y - g`, where `φ` and all the `g` are meromorphic
at `i∞` in `q = exp (2 π i τ / h)`, then it splits over the meromorphic germs at `q = 0`. -/
theorem splits_map_aeval_mk_cuspFunction {h : ℝ} {φ : ℍ → ℂ} {P : ℂ[X][Y]} {S : Finset (ℍ → ℂ)}
    (hφ : MeromorphicAt (cuspFunction h φ) 0) (hS : ∀ g ∈ S, MeromorphicAt (cuspFunction h g) 0)
    (hP : P.map (aeval φ).toRingHom = ∏ g ∈ S, (X - C g)) :
    (P.map (aeval (meromorphicGerms.mk _ hφ)).toRingHom).Splits := by
  refine meromorphicGerms.splits_map_aeval_mk_of_eventually hφ hS ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp only [cuspFunction_of_ne_zero (Set.mem_compl_singleton_iff.mp hq)]
  exact map_evalRingHom_eq_prod hP _

end TauCeti.UpperHalfPlane
