/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.Meromorphic.Germ
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Order.Filter.Germ.Polynomial

/-!
# Polynomials in a meromorphic function

Let `g : 𝕜 → 𝕜'` be meromorphic at `x`, with values in a normed field extension `𝕜'` of `𝕜`, and
let `P` be a polynomial over `𝕜'`. Then `z ↦ P (g z)` is meromorphic at `x`. If `g` has a pole at
`x` and `P` is nonzero, the leading term of `P` dominates near `x`, so the order of `P (g z)` is
the order of `g` times the degree of `P`.

Taking `g` to be the identity, a polynomial defines a meromorphic germ at each point.

## Main definitions

* `TauCeti.meromorphicGerms.ofPolynomial`: the germ at `a` of a polynomial function, as a ring
  homomorphism.

## Main results

* `MeromorphicAt.polynomial_eval`: a polynomial in a function meromorphic at `x` is meromorphic
  at `x`.
* `TauCeti.meromorphicOrderAt_polynomial_eval`: if `g` has negative order `n` at `x`, a nonzero
  polynomial `P` in `g` has order `n · deg P` at `x`.
* `TauCeti.meromorphicGerms.ofPolynomial_injective`: a polynomial is determined by its germ at any
  point.
-/

public section

open Polynomial Topology

namespace TauCeti

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {g : 𝕜 → 𝕜'} {x : 𝕜}

/-- A polynomial in a function meromorphic at `x` is meromorphic at `x`. -/
theorem _root_.MeromorphicAt.polynomial_eval (hg : MeromorphicAt g x) (P : 𝕜'[X]) :
    MeromorphicAt (fun z ↦ P.eval (g z)) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [eval_add]
    exact hP.add hQ
  | monomial n c =>
    simp only [eval_monomial]
    exact (MeromorphicAt.const c x).mul (hg.pow n)

/-- If `g` has a pole at `x`, of negative order `n`, then a nonzero polynomial `P` in `g` has order
`n · deg P` at `x`: the leading term dominates. -/
theorem meromorphicOrderAt_polynomial_eval {n : ℤ} (hg : meromorphicOrderAt g x = n)
    (hn : n < 0) {P : 𝕜'[X]} (hP : P ≠ 0) :
    meromorphicOrderAt (fun z ↦ P.eval (g z)) x = ((n * P.natDegree : ℤ) : WithTop ℤ) := by
  classical
  have hgm : MeromorphicAt g x :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hg]; exact_mod_cast hn.ne)
  induction P using Polynomial.recOnHorner with
  | M0 => exact absurd rfl hP
  | MC p c hp0 hc ih =>
    rcases eq_or_ne p 0 with rfl | hp
    · simp [meromorphicOrderAt_const, hc]
    have hdeg : p.natDegree ≠ 0 := fun h ↦ hp (by rw [eq_C_of_natDegree_eq_zero h, hp0, C_0])
    have hlt : meromorphicOrderAt (fun z ↦ p.eval (g z)) x <
        meromorphicOrderAt (fun _ ↦ c) x := by
      simp only [ih hp, meromorphicOrderAt_const, hc, ↓reduceIte]
      exact_mod_cast mul_neg_of_neg_of_pos hn (by omega)
    have hadd := meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const c x) hlt
    rw [Pi.add_def] at hadd
    simp only [eval_add, eval_C]
    rw [hadd, ih hp, natDegree_add_C]
  | MX p hp ih =>
    simp only [eval_mul, eval_X]
    rw [fun_meromorphicOrderAt_mul (hgm.polynomial_eval p) hgm, ih hp, hg, natDegree_mul_X hp,
      ← WithTop.coe_add]
    congr 1
    push_cast
    ring

/-! ### Germs of polynomial functions -/

/-- If the scalars embed in `𝕜`, then a nonzero polynomial does not vanish near any point `a`,
except possibly at `a` itself. -/
theorem _root_.Polynomial.eventually_aeval_ne_zero {k : Type*} [CommSemiring k] [Algebra k 𝕜]
    [FaithfulSMul k 𝕜] {P : k[X]} (hP : P ≠ 0) (a : 𝕜) : ∀ᶠ z in 𝓝[≠] a, aeval z P ≠ 0 := by
  have hP' : P.map (algebraMap k 𝕜) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective k 𝕜)).2 hP
  filter_upwards [(eventually_eval_ne_zero_cofinite hP').filter_mono (nhdsNE_le_cofinite a)]
    with z hz
  rwa [eval_map_algebraMap] at hz

namespace meromorphicGerms

variable (k : Type*) [CommSemiring k] [Algebra k 𝕜]

/-- The germ at `a` of the function `z ↦ P(z)` attached to a polynomial `P` with coefficients in
a ring `k` of scalars. The variable is the global coordinate `z`, not the local coordinate
`z - a`. -/
noncomputable def ofPolynomial (a : 𝕜) : k[X] →+* meromorphicGerms 𝕜 a :=
  eval₂RingHom ((algebraMap 𝕜 _).comp (algebraMap k 𝕜)) (mk id (.id a))

variable {k}

/-- The germ of a constant polynomial is the germ of the constant. -/
@[simp]
theorem ofPolynomial_C (a : 𝕜) (c : k) :
    ofPolynomial k a (C c) = algebraMap 𝕜 _ (algebraMap k 𝕜 c) := by
  simp [ofPolynomial]

/-- The germ of the variable is the germ of the identity function. -/
@[simp]
theorem ofPolynomial_X (a : 𝕜) : ofPolynomial k a X = mk id (.id a) := by
  simp [ofPolynomial]

/-- The underlying punctured germ of a polynomial is that of its evaluation function. -/
@[simp]
theorem coe_ofPolynomial (a : 𝕜) (P : k[X]) :
    (ofPolynomial k a P : Filter.Germ (𝓝[≠] a) 𝕜) = (fun z ↦ aeval z P : 𝕜 → 𝕜) := by
  -- `Germ.const c` is by definition the germ of the constant function, as in `mk_const`.
  have hC : (meromorphicGerms 𝕜 a).subtype.comp ((algebraMap 𝕜 _).comp (algebraMap k 𝕜)) =
      (Filter.Germ.coeRingHom (𝓝[≠] a)).comp ((Pi.constRingHom 𝕜 𝕜).comp (algebraMap k 𝕜)) :=
    RingHom.ext fun c ↦ coe_algebraMap (algebraMap k 𝕜 c)
  have heval (z : 𝕜) : (Pi.evalRingHom (fun _ : 𝕜 ↦ 𝕜) z).comp
      ((Pi.constRingHom 𝕜 𝕜).comp (algebraMap k 𝕜)) = algebraMap k 𝕜 :=
    RingHom.ext fun _ ↦ by simp
  rw [ofPolynomial, coe_eval₂RingHom, ← Subring.subtype_apply, hom_eval₂, hC, Subring.subtype_apply,
    coe_mk, Filter.Germ.eval₂_coeRingHom_comp_coe]
  simp only [heval, eval_map_algebraMap, id_eq]

/-- The germ of a polynomial is represented by its evaluation function. -/
theorem ofPolynomial_eq_mk (a : 𝕜) (P : k[X]) :
    ofPolynomial k a P = mk (fun z ↦ aeval z P)
      (by simpa using (MeromorphicAt.id a).polynomial_eval (P.map (algebraMap k 𝕜))) :=
  Subtype.ext (by rw [coe_ofPolynomial, coe_mk])

/-- If the scalars embed in `𝕜`, then a polynomial is determined by its germ at any point. -/
theorem ofPolynomial_injective [FaithfulSMul k 𝕜] (a : 𝕜) :
    Function.Injective (ofPolynomial k a) := by
  intro P Q hPQ
  rw [ofPolynomial_eq_mk, ofPolynomial_eq_mk, mk_eq_mk_iff] at hPQ
  refine Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective k 𝕜) (sub_eq_zero.1 ?_)
  by_contra h
  obtain ⟨z, hz, hz0⟩ := (hPQ.and (eventually_aeval_ne_zero h a)).exists
  exact hz0 (by simpa [sub_eq_zero] using hz)

end meromorphicGerms

end TauCeti
