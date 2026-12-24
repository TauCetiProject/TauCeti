/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.SingularPoints

/-!
# Tangent hyperplanes of a quadric

Let `Q` be a quadratic form on `K^n` and `p` a point with `Q p = 0`. If `p` is the only zero of `Q`
on a hyperplane and the linear form `polar Q p` is not zero, then the hyperplane is the polar
hyperplane of `p`, that is, the set of the points `x` with `polar Q p x = 0`. This holds in every
characteristic. It fails without `polar Q p ≠ 0`: the only zero of `x² + y²` on `ℚ³` is
`[0 : 0 : 1]`, and it lies on many lines.

As in `Projectivization.orthogonal`, a hyperplane is given by a normal `t`, and its points are the
points `x` with `x.orthogonal t`. A vector `v`, or the point `[v]`, is singular if `Q v = 0`.

## Main results

* `QuadraticMap.polar_eq_zero_of_forall_mem_span_singleton`: over a reduced commutative ring, a
  submodule whose singular vectors are multiples of one singular vector `p` of it is orthogonal to
  `p` for the polar form.
* `QuadraticMap.eq_mk_dotProductEquiv_symm_polarBilin`: over a field, if `p` is the only singular
  point of `Q` on a hyperplane and `polar Q p` is not zero, then the coefficient vector of
  `polar Q p` is a normal vector of that hyperplane.
* `QuadraticMap.orthogonal_iff_polar_rep_eq_zero`: under the same hypotheses, a point `x` lies on
  that hyperplane exactly when `polar Q p x = 0`.
-/

public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace QuadraticMap

/-- **Tangency.** Let `Q` be a quadratic form over a reduced commutative ring, `W` a submodule and
`p ∈ W` a singular vector. If every singular vector of `W` is a multiple of `p`, then `W` is
orthogonal to `p`. -/
theorem polar_eq_zero_of_forall_mem_span_singleton {R M : Type*} [CommRing R] [IsReduced R]
    [AddCommGroup M] [Module R M] {Q : QuadraticForm R M} {W : Submodule R M} {p w : M}
    (hpW : p ∈ W) (hp : Q p = 0) (h : ∀ x ∈ W, Q x = 0 → x ∈ R ∙ p) (hw : w ∈ W) :
    polar Q p w = 0 := by
  -- The vector `polar Q p w • w - Q w • p` of `W` is singular, so `polar Q p w • w` is a multiple
  -- of `p`, and pairing it with `p` gives `polar Q p w ^ 2 = 0`.
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 <|
    h (polar Q p w • w - Q w • p) (W.sub_mem (W.smul_mem _ hw) (W.smul_mem _ hpW)) <| by
      rw [apply_sub_smul_of_apply_eq_zero hp, QuadraticMap.map_smul, polar_smul_left,
        polar_comm Q w p]
      simp only [smul_eq_mul]
      ring
  have hw' : polar Q p w • w = (c + Q w) • p := by rw [add_smul, hc, sub_add_cancel]
  have h₀ : polar Q p (polar Q p w • w) = 0 := by
    rw [hw', polar_smul_right, polar_self, hp]
    simp
  exact (pow_eq_zero_iff two_ne_zero).1 (by rwa [pow_two, ← smul_eq_mul, ← polar_smul_right])

variable {K n : Type*} [Field K] [Fintype n] {Q : QuadraticForm K (n → K)} {t p : ℙ K (n → K)}

/-- Let `Q` be a quadratic form on `K^n` over a field `K`, and let `p` be its only singular point on
the hyperplane with normal `t`. If the linear form `polar Q p` is not zero, then its coefficient
vector is a normal vector of that hyperplane. -/
theorem eq_mk_dotProductEquiv_symm_polarBilin [DecidableEq n]
    (hpt : p.orthogonal t) (hQp : Q p.rep = 0)
    (htan : ∀ x : ℙ K (n → K), x.orthogonal t → Q x.rep = 0 → x = p)
    (hp : Q.polarBilin p.rep ≠ 0) :
    t = .mk K ((dotProductEquiv K n).symm (Q.polarBilin p.rep))
      ((dotProductEquiv K n).symm.map_ne_zero_iff.2 hp) := by
  induction t with | h v hv =>
  have hker : (dotProductEquiv K n v).ker ≤ (Q.polarBilin p.rep).ker := fun w hw => by
    rw [LinearMap.mem_ker, polarBilin_apply_apply]
    refine polar_eq_zero_of_forall_mem_span_singleton (W := (dotProductEquiv K n v).ker) ?_ hQp
      (fun x hx hQx => ?_) hw
    · rw [← p.mk_rep, Projectivization.orthogonal_mk] at hpt
      simpa [dotProduct_comm] using hpt
    · rcases eq_or_ne x 0 with rfl | hx₀
      · exact zero_mem _
      · rw [← Projectivization.mk_eq_mk_iff_mem_span hx₀ p.rep_ne_zero, p.mk_rep]
        exact htan _ (by simpa [Projectivization.orthogonal_mk, dotProduct_comm] using hx)
          ((map_rep_mk_eq_zero_iff hx₀).2 hQx)
  obtain ⟨c, hc⟩ :=
    Submodule.mem_span_singleton.1 (Module.Dual.mem_span_singleton_of_ker_le_ker hker)
  rw [eq_comm, Projectivization.mk_eq_mk_iff']
  exact ⟨c, by rw [← hc, map_smul, LinearEquiv.symm_apply_apply]⟩

/-- Let `Q` be a quadratic form on `K^n` over a field `K`, and let `p` be its only singular point on
the hyperplane with normal `t`. If the linear form `polar Q p` is not zero, then the points of that
hyperplane are the points orthogonal to `p` for the polar form of `Q`. -/
theorem orthogonal_iff_polar_rep_eq_zero (hpt : p.orthogonal t) (hQp : Q p.rep = 0)
    (htan : ∀ x : ℙ K (n → K), x.orthogonal t → Q x.rep = 0 → x = p)
    (hp : Q.polarBilin p.rep ≠ 0) (x : ℙ K (n → K)) :
    x.orthogonal t ↔ polar Q p.rep x.rep = 0 := by
  classical
  conv_lhs => rw [eq_mk_dotProductEquiv_symm_polarBilin hpt hQp htan hp, ← x.mk_rep]
  rw [Projectivization.orthogonal_mk, dotProduct_comm, ← dotProductEquiv_apply_apply,
    LinearEquiv.apply_symm_apply, polarBilin_apply_apply]

end QuadraticMap
