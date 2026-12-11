/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Passage
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth gluing through a Morse–Bott box

Near a critical submanifold `E` of a Morse–Bott function, in the standard normal form, the
negative gradient flow is the split hyperbolic flow `(x, y) ↦ (e^{-t} x, e^t y)`
(`TauCeti.splitQuadraticFlow`) on the normal coordinates, the contracting coordinate `x ∈ Eₛ` and
the expanding coordinate `y ∈ Eᵤ`, times the identity on the *centre* coordinate `z ∈ Z`, a
coordinate along `E`. So an orbit keeps its centre while it crosses the box `‖x‖ ≤ ε, ‖y‖ ≤ ε`,
and its normal part crosses as in the isolated case: the point `(x₀, r • w)` of the entrance face,
with `‖w‖ = ε` and `r > 0`, leaves through the point `(r • x₀, w)` of the exit face
(`TauCeti.splitPassage_toLp_smul`). The number `r = e^{-T}`, for the time `T` spent in the box,
is the gluing parameter.

A broken trajectory through `E` consists of a trajectory entering the box along the stable set
`y = 0` and converging to the point of `E` with its centre, followed by a trajectory leaving
along the unstable set `x = 0` from a point of `E` with the same centre. The trajectories from
the source of the first to the target of the second meet the entrance face in a disc `S` that is
transverse to the stable set, and the exit face in a disc `T` that is transverse to the unstable
set. Transversality makes them families of graphs, near the broken trajectory:

* `S` is the set of points `(g (p, y), y)` with centre `c (p, y)`;
* `T` is the set of points `(x, k (p, x))` with centre `κ (p, x)`.

Here `p` ranges over a space `Λ × U` of parameters. In the Morse–Bott application the disc `S`
depends only on a trajectory into `E`, with `y = 0` giving the trajectory itself and `c (p, 0)`
its endpoint in `E`, and the disc `T` depends only on a trajectory out of `E`, with `κ (p, 0)`
its starting point. The broken trajectories through `E` are then the pairs with
`c (p, 0) = κ (p, 0)`: the fibre product of the endpoint map and the starting-point map over `E`.
Coordinates `(a, u) ∈ Λ × U` on the pairs are chosen so that `u ↦ c ((a, u), 0) - κ ((a, u), 0)`
has invertible derivative, which in finite dimensions is possible exactly when the two maps to
`E` are transverse.

For `r > 0` and `‖w‖ = ε`, the orbit through the point `(g (p, r • w), r • w)` of `S` reaches
the exit sphere `‖y‖ = ε` at a point of `T`, with matching centre, exactly when the **matching
equations**

`k (p, r • g (p, r • w)) = w`, `c (p, r • w) = κ (p, r • g (p, r • w))`

hold (`TauCeti.IsBottGluing`, `TauCeti.IsBottGluing.splitPassage_eq`,
`TauCeti.isBottGluing_of_splitPassage_eq`). At `r = 0` they say that `w = k (p, 0)` and that `p`
is a broken trajectory (`TauCeti.isBottGluing_zero_iff`).

The main theorem (`TauCeti.exists_contDiffOn_isBottGluing`) solves the matching equations for the
unknowns `(u, w)` as `C^n` functions of the gluing parameter `r` and of the remaining coordinate
`a` near a broken solution `((0, a₀), (u₀, k ((a₀, u₀), 0)))`, across `r = 0`. At `r = 0` the
derivative of the equations in `(u, w)` is `(δu, δw) ↦ (δw - ∂ᵤk δu, ∂ᵤ(c - κ) δu)`, which is
invertible because `∂ᵤ(c - κ)` is, so the Banach implicit function theorem applies. It also gives:

* **local exhaustiveness:** every solution of the matching equations near the broken one lies on
  this branch;
* **the broken stratum:** near `(a₀, u₀)`, the broken trajectories are exactly the points
  `(a, u)` with `u` the `U`-component of the branch at `(0, a)`, so the broken stratum is the
  graph of a `C^n` function of `a`.

Along any family of solutions differentiable at `r = 0`, the entrance coordinate `r • w` has
derivative `k (p, 0)` in the gluing parameter there (`TauCeti.IsBottGluing.hasDerivAt_smul`).
When `k (p, 0) ≠ 0`, for instance when the exit disc lies on the exit sphere `‖y‖ = ε`, this makes
`r` a nondegenerate collar coordinate along the broken stratum. The sphere conditions on the two
discs, `‖g‖ = ε` on the entrance face and `‖k‖ = ε` on the exit face, hold in the application but
are not assumed here: the matching equations and their solution branch make sense without them.

With a zero centre and trivial parameter spaces the main theorem reduces to the isolated case
`TauCeti.exists_contDiffOn_splitGluing_fixedPoint`, which is derived from it. These are local
assertions in the model box; the identification of the traces of the unstable and stable
manifolds on the faces of a box around a critical submanifold with such families of graphs, and
the compatibility of these local collars, are not made here.

## Main declarations

* `TauCeti.IsBottGluing`: the matching equations of gluing through the Morse–Bott box.
* `TauCeti.isBottGluing_zero_iff`: at the gluing parameter `0` they cut out the broken
  trajectories.
* `TauCeti.IsBottGluing.splitPassage_eq`, `TauCeti.isBottGluing_of_splitPassage_eq`: they say
  that the orbit through a point of the entrance disc reaches the exit sphere at a point of the
  exit disc with the same centre.
* `TauCeti.exists_contDiffOn_isBottGluing`: the smooth, locally exhaustive branch of solutions
  through a broken trajectory, and the broken stratum as a graph.
* `TauCeti.IsBottGluing.hasDerivAt_smul`: the derivative of the entrance coordinate in the gluing
  parameter.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (Morse–Bott trajectories, their endpoint maps and fibre
  products over critical submanifolds).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing with a pseudo-gradient linear near critical points).
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace TauCeti

variable {Eₛ Eᵤ Z Λ U : Type*}
  [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]

section Matching

variable (g : (Λ × U) × Eᵤ → Eₛ) (c : (Λ × U) × Eᵤ → Z) (k : (Λ × U) × Eₛ → Eᵤ)
  (κ : (Λ × U) × Eₛ → Z)

/-- **The matching equations of gluing through a Morse–Bott box.** For an entrance disc of
points `(g (p, y), y)` with centres `c (p, y)` and an exit disc of points `(x, k (p, x))` with
centres `κ (p, x)`, indexed by `p = (a, u)`, the gluing parameter `r` and the exit coordinate `w`
satisfy `k (p, r • g (p, r • w)) = w` and `c (p, r • w) = κ (p, r • g (p, r • w))`. For `r > 0`
and `‖w‖ = ε` this says that the orbit through the point `(g (p, r • w), r • w)` of the entrance
disc reaches the exit sphere `‖y‖ = ε` at a point of the exit disc with the same centre
(`TauCeti.IsBottGluing.splitPassage_eq`); for `r = 0` it says that `w = k (p, 0)` and that the
endpoints `c (p, 0)` and `κ (p, 0)` agree (`TauCeti.isBottGluing_zero_iff`). -/
def IsBottGluing (r : ℝ) (a : Λ) (u : U) (w : Eᵤ) : Prop :=
  k ((a, u), r • g ((a, u), r • w)) = w ∧ c ((a, u), r • w) = κ ((a, u), r • g ((a, u), r • w))

variable {g c k κ} {r : ℝ} {a : Λ} {u : U} {w : Eᵤ}

theorem isBottGluing_iff : IsBottGluing g c k κ r a u w ↔
    k ((a, u), r • g ((a, u), r • w)) = w ∧
      c ((a, u), r • w) = κ ((a, u), r • g ((a, u), r • w)) :=
  Iff.rfl

/-- At the gluing parameter `0` the matching equations say that `w` is the exit point
`k ((a, u), 0)` of the unstable set and that `(a, u)` is a broken trajectory: the endpoint of the
trajectory into the critical submanifold is the starting point of the trajectory out of it. -/
@[simp]
theorem isBottGluing_zero_iff : IsBottGluing g c k κ 0 a u w ↔
    k ((a, u), 0) = w ∧ c ((a, u), 0) = κ ((a, u), 0) := by
  simp [isBottGluing_iff]

variable {ε : ℝ}

/-- **A solution of the matching equations is a glued orbit.** For `r > 0` and `‖w‖ = ε`, the
orbit through the point `(g (p, r • w), r • w)` of the entrance disc reaches the exit sphere
`‖y‖ = ε` at the point `(x, k (p, x))` of the exit disc, `x = r • g (p, r • w)`; since the box flow
keeps the centre, the second matching equation says that the centres `c (p, r • w)` and `κ (p, x)`
of the two points agree. The starting point lies on the entrance face `‖x‖ = ε` of the box when
`‖g (p, r • w)‖ = ε` and `r ≤ 1`, which is not needed for the identity. -/
theorem IsBottGluing.splitPassage_eq (h : IsBottGluing g c k κ r a u w) (hr : 0 < r)
    (hε : 0 < ε) (hw : ‖w‖ = ε) :
    splitPassage ε (WithLp.toLp 2 (g ((a, u), r • w), r • w)) =
      WithLp.toLp 2 (r • g ((a, u), r • w), k ((a, u), r • g ((a, u), r • w))) := by
  rw [splitPassage_toLp_smul _ hw hε hr, h.1]

/-- **A glued orbit solves the matching equations.** If the orbit through the entrance point
`(g (p, y), y)`, `y ≠ 0`, leaves the box at the point `(x, k (p, x))` of the exit disc, and the
centres `c (p, y)` and `κ (p, x)` agree, then `y = r • w` for the gluing parameter `r = ‖y‖ / ε`
and the point `w = (ε / ‖y‖) • y` of the exit sphere, which solve the matching equations. -/
theorem isBottGluing_of_splitPassage_eq {y : Eᵤ} {x : Eₛ} (hε : 0 < ε) (hy : y ≠ 0)
    (hpass : splitPassage ε (WithLp.toLp 2 (g ((a, u), y), y)) =
      WithLp.toLp 2 (x, k ((a, u), x)))
    (hc : c ((a, u), y) = κ ((a, u), x)) :
    IsBottGluing g c k κ (‖y‖ / ε) a u ((ε / ‖y‖) • y) := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hry : (‖y‖ / ε) • (ε / ‖y‖) • y = y := by
    rw [smul_smul, div_mul_div_cancel₀ hε.ne', div_self hy'.ne', one_smul]
  have hw : ‖(ε / ‖y‖) • y‖ = ε := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hy'.le), div_mul_cancel₀ _ hy'.ne']
  have hpass' := splitPassage_toLp_smul (g ((a, u), y)) hw hε (div_pos hy' hε)
  rw [hry, hpass] at hpass'
  obtain ⟨hx, hk⟩ := Prod.mk.inj (WithLp.toLp_injective 2 hpass')
  rw [isBottGluing_iff, hry, ← hx]
  exact ⟨hk, hc⟩

/-- **The derivative of the entrance coordinate in the gluing parameter.** If `w` is
differentiable at `0` and `(0, a, u, w 0)` solves the matching equations, then the entrance
coordinate `r • w r` has derivative `k ((a, u), 0)` in `r` at `r = 0`, the exit point of the broken
trajectory on the unstable set. When this point is nonzero, for instance when the exit disc lies on
the exit sphere `‖y‖ = ε`, the gluing parameter is a nondegenerate collar coordinate; that is not
assumed here. -/
theorem IsBottGluing.hasDerivAt_smul {w : ℝ → Eᵤ} (h : IsBottGluing g c k κ 0 a u (w 0))
    (hw : DifferentiableAt ℝ w 0) : HasDerivAt (fun r ↦ r • w r) (k ((a, u), 0)) 0 := by
  rw [(isBottGluing_zero_iff.1 h).1]
  have h' := (hasDerivAt_id (0 : ℝ)).smul hw.hasDerivAt
  rw [id_eq, zero_smul, zero_add, one_smul] at h'
  exact h'

variable [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup U] [NormedSpace ℝ U]

omit [NormedSpace ℝ Λ] [NormedSpace ℝ U] in
/-- A locally unique family `φ` of solutions of the matching equations through
`((0, a₀), (u₀, k ((a₀, u₀), 0)))` cuts out the broken trajectories near `(a₀, u₀)` at the gluing
parameter `0`. -/
private theorem eventually_eq_iff_fst_eq {a₀ : Λ} {u₀ : U} {V : Set (ℝ × Λ)}
    {φ : ℝ × Λ → U × Eᵤ} (hV : IsOpen V) (h₀ : (0, a₀) ∈ V)
    (hsol : ∀ x ∈ V, IsBottGluing g c k κ x.1 x.2 (φ x).1 (φ x).2)
    (huniq : ∀ᶠ q : (ℝ × Λ) × (U × Eᵤ) in 𝓝 ((0, a₀), (u₀, k ((a₀, u₀), 0))),
      IsBottGluing g c k κ q.1.1 q.1.2 q.2.1 q.2.2 ↔ φ q.1 = q.2)
    (hk : ContinuousAt k ((a₀, u₀), 0)) :
    ∀ᶠ p : Λ × U in 𝓝 (a₀, u₀), c (p, 0) = κ (p, 0) ↔ (φ (0, p.1)).1 = p.2 := by
  have hkc : ContinuousAt (fun p : Λ × U ↦ k (p, 0)) (a₀, u₀) :=
    ContinuousAt.comp (g := k) hk (by fun_prop)
  have hmap : Tendsto (fun p : Λ × U ↦ (((0 : ℝ), p.1), (p.2, k (p, 0)))) (𝓝 (a₀, u₀))
      (𝓝 ((0, a₀), (u₀, k ((a₀, u₀), 0)))) :=
    ((continuousAt_const.prodMk continuousAt_fst).prodMk (continuousAt_snd.prodMk hkc)).tendsto
  have hVmap : Tendsto (fun p : Λ × U ↦ ((0 : ℝ), p.1)) (𝓝 (a₀, u₀)) (𝓝 (0, a₀)) :=
    (continuousAt_const.prodMk continuousAt_fst).tendsto
  filter_upwards [hmap.eventually huniq, hVmap.eventually (hV.mem_nhds h₀)] with p hp hpV
  simp only [isBottGluing_zero_iff, Prod.mk.eta, true_and] at hp
  rw [hp]
  refine ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h ?_⟩
  have hk' := (isBottGluing_zero_iff.1 (hsol _ hpV)).1
  rw [h] at hk'
  exact hk'.symm

end Matching

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]

variable [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {g : (Λ × U) × Eᵤ → Eₛ} {c : (Λ × U) × Eᵤ → Z} {k : (Λ × U) × Eₛ → Eᵤ}
  {κ : (Λ × U) × Eₛ → Z} {s : Set ((Λ × U) × Eᵤ)} {t : Set ((Λ × U) × Eₛ)} {a₀ : Λ} {u₀ : U}
  {n : ℕ∞ω}

variable (g c k κ) in
/-- The residual of the matching equations, as a function of the parameters `(r, a)` and the
unknowns `(u, w)`. -/
private def bottResidual (q : (ℝ × Λ) × (U × Eᵤ)) : Eᵤ × Z :=
  (q.2.2 - k ((q.1.2, q.2.1), q.1.1 • g ((q.1.2, q.2.1), q.1.1 • q.2.2)),
    c ((q.1.2, q.2.1), q.1.1 • q.2.2) -
      κ ((q.1.2, q.2.1), q.1.1 • g ((q.1.2, q.2.1), q.1.1 • q.2.2)))

omit [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] in
private theorem bottResidual_eq_zero_iff (q : (ℝ × Λ) × (U × Eᵤ)) :
    bottResidual g c k κ q = 0 ↔ IsBottGluing g c k κ q.1.1 q.1.2 q.2.1 q.2.2 := by
  simp only [bottResidual, Prod.mk_eq_zero, sub_eq_zero, isBottGluing_iff]
  exact and_congr eq_comm Iff.rfl

/-- The residual is `C^n` on an open neighbourhood of every point `((0, a₀), (u₀, w))`. -/
private theorem exists_contDiffOn_bottResidual (hg : ContDiffOn ℝ n g s)
    (hc : ContDiffOn ℝ n c s) (hs : IsOpen s) (hs₀ : ((a₀, u₀), 0) ∈ s) (hk : ContDiffOn ℝ n k t)
    (hκ : ContDiffOn ℝ n κ t) (ht : IsOpen t) (ht₀ : ((a₀, u₀), 0) ∈ t) (w : Eᵤ) :
    ∃ D, IsOpen D ∧ ((0, a₀), (u₀, w)) ∈ D ∧ ContDiffOn ℝ n (bottResidual g c k κ) D := by
  -- The entrance argument `P` and the exit argument `Q` of the residual.
  let P : (ℝ × Λ) × (U × Eᵤ) → (Λ × U) × Eᵤ := fun q ↦ ((q.1.2, q.2.1), q.1.1 • q.2.2)
  let Q : (ℝ × Λ) × (U × Eᵤ) → (Λ × U) × Eₛ := fun q ↦ ((q.1.2, q.2.1), q.1.1 • g (P q))
  have hpair : ContDiff ℝ n fun q : (ℝ × Λ) × (U × Eᵤ) ↦ (q.1.2, q.2.1) := by fun_prop
  have hP : ContDiff ℝ n P := hpair.prodMk (by fun_prop)
  have hQ : ContDiffOn ℝ n Q (P ⁻¹' s) :=
    hpair.contDiffOn.prodMk ((contDiff_fst.comp contDiff_fst).contDiffOn.smul
      (hg.comp hP.contDiffOn fun _ h ↦ h))
  refine ⟨P ⁻¹' s ∩ Q ⁻¹' t,
    hQ.continuousOn.isOpen_inter_preimage (hs.preimage hP.continuous) ht,
    ⟨by simpa [P] using hs₀, by simpa [Q, P] using ht₀⟩, ?_⟩
  have hF : bottResidual g c k κ = fun q ↦ (q.2.2 - k (Q q), c (P q) - κ (Q q)) := rfl
  rw [hF]
  exact ((contDiff_snd.comp contDiff_snd).contDiffOn.sub
    (hk.comp (hQ.mono inter_subset_left) fun _ h ↦ h.2)).prodMk
    ((hc.comp (hP.contDiffOn.mono inter_subset_left) fun _ h ↦ h.1).sub
      (hκ.comp (hQ.mono inter_subset_left) fun _ h ↦ h.2))

/-- At a point `((0, a₀), (u₀, w))`, the derivative of the residual in the unknowns `(u, w)` is
`(δu, δw) ↦ (δw - K δu, D δu)`, with `K` and `D` the derivatives of `u ↦ k ((a₀, u), 0)` and of
`u ↦ c ((a₀, u), 0) - κ ((a₀, u), 0)`, because the gluing parameter `0` removes `g`. It is
invertible when `D` is: it is the invertible map `(δu, δw) ↦ (δw - K δu, δu)`
(`ContinuousLinearMap.isInvertible_coprod_id_prod_fst`) followed by `id × D`. -/
private theorem isInvertible_fderiv_bottResidual_comp_inr {w : Eᵤ}
    (hF : DifferentiableAt ℝ (bottResidual g c k κ) ((0, a₀), (u₀, w)))
    (hK : DifferentiableAt ℝ (fun u ↦ k ((a₀, u), 0)) u₀)
    (hD : DifferentiableAt ℝ (fun u ↦ c ((a₀, u), 0) - κ ((a₀, u), 0)) u₀)
    (htrans : (fderiv ℝ (fun u ↦ c ((a₀, u), 0) - κ ((a₀, u), 0)) u₀).IsInvertible) :
    (fderiv ℝ (bottResidual g c k κ) ((0, a₀), (u₀, w)) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × Λ) (U × Eᵤ)).IsInvertible := by
  have hslice : (fun v : U × Eᵤ ↦ bottResidual g c k κ ((0, a₀), v)) =
      fun v ↦ (v.2 - k ((a₀, v.1), 0), c ((a₀, v.1), 0) - κ ((a₀, v.1), 0)) := by
    funext v
    simp [bottResidual]
  have hcomp := hF.hasFDerivAt.comp (u₀, w) (hasFDerivAt_prodMk_right ((0 : ℝ), a₀) (u₀, w))
  rw [comp_def, hslice] at hcomp
  have hG := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (u₀, w))).sub
    (hK.hasFDerivAt.comp (u₀, w) (hasFDerivAt_fst (𝕜 := ℝ) (p := (u₀, w))))).prodMk
      (hD.hasFDerivAt.comp (u₀, w) (hasFDerivAt_fst (𝕜 := ℝ) (p := (u₀, w))))
  rw [hcomp.unique hG]
  convert (ContinuousLinearMap.isInvertible_prodMap_iff.2
    ⟨ContinuousLinearMap.isInvertible_id, htrans⟩).comp
    (ContinuousLinearMap.isInvertible_coprod_id_prod_fst
      (-fderiv ℝ (fun u ↦ k ((a₀, u), 0)) u₀)) using 1
  ext <;> simp [sub_eq_neg_add]

variable [CompleteSpace Eᵤ] [CompleteSpace Z] [CompleteSpace Λ] [CompleteSpace U]

/-- **Smooth gluing through a Morse–Bott box.** Let the entrance disc `(g (p, y), y)` with centres
`c (p, y)` and the exit disc `(x, k (p, x))` with centres `κ (p, x)` be `C^n`, `n ≠ 0`, near
`p₀ = (a₀, u₀)` and `y = 0`, `x = 0`, and let `p₀` be a broken trajectory,
`c (p₀, 0) = κ (p₀, 0)`, at which `u ↦ c ((a₀, u), 0) - κ ((a₀, u), 0)` has invertible derivative.
Then there are an open set `V` of pairs `(r, a)` containing `(0, a₀)` and a `C^n` map
`φ : (r, a) ↦ (u, w)` on `V`, through `(u₀, k (p₀, 0))` at `(0, a₀)`, such that

* `φ` solves the matching equations `TauCeti.IsBottGluing` on `V`;
* every solution near `((0, a₀), (u₀, k (p₀, 0)))` lies on the branch `φ`;
* near `p₀`, the broken trajectories, the points `p = (a, u)` with `c (p, 0) = κ (p, 0)`, are
  exactly the points with `u` the `U`-component of `φ (0, a)`.

At `r = 0` the branch is the broken stratum, a `C^n` graph over the coordinate `a`. Its points with
`r > 0` and `‖(φ (r, a)).2‖ = ε` are glued orbits through the box
(`TauCeti.IsBottGluing.splitPassage_eq`); when the exit disc lies on the exit sphere, `‖k‖ = ε`,
the first matching equation gives `‖(φ (r, a)).2‖ = ε` automatically. -/
theorem exists_contDiffOn_isBottGluing (hg : ContDiffOn ℝ n g s) (hc : ContDiffOn ℝ n c s)
    (hs : IsOpen s) (hs₀ : ((a₀, u₀), 0) ∈ s) (hk : ContDiffOn ℝ n k t)
    (hκ : ContDiffOn ℝ n κ t) (ht : IsOpen t) (ht₀ : ((a₀, u₀), 0) ∈ t) (hn : n ≠ 0)
    (hbroken : c ((a₀, u₀), 0) = κ ((a₀, u₀), 0))
    (htrans : (fderiv ℝ (fun u ↦ c ((a₀, u), 0) - κ ((a₀, u), 0)) u₀).IsInvertible) :
    ∃ (V : Set (ℝ × Λ)) (φ : ℝ × Λ → U × Eᵤ), IsOpen V ∧ (0, a₀) ∈ V ∧ ContDiffOn ℝ n φ V ∧
      φ (0, a₀) = (u₀, k ((a₀, u₀), 0)) ∧
      (∀ x ∈ V, IsBottGluing g c k κ x.1 x.2 (φ x).1 (φ x).2) ∧
      (∀ᶠ q : (ℝ × Λ) × (U × Eᵤ) in 𝓝 ((0, a₀), (u₀, k ((a₀, u₀), 0))),
        IsBottGluing g c k κ q.1.1 q.1.2 q.2.1 q.2.2 ↔ φ q.1 = q.2) ∧
      ∀ᶠ p : Λ × U in 𝓝 (a₀, u₀), c (p, 0) = κ (p, 0) ↔ (φ (0, p.1)).1 = p.2 := by
  set w₀ := k ((a₀, u₀), 0)
  obtain ⟨D, hD, hq₀, hF⟩ := exists_contDiffOn_bottResidual hg hc hs hs₀ hk hκ ht ht₀ w₀
  have hF₀ : bottResidual g c k κ ((0, a₀), (u₀, w₀)) = 0 :=
    (bottResidual_eq_zero_iff _).2 (by simp [w₀, hbroken])
  have hF₀' : ContDiffAt ℝ n (bottResidual g c k κ) ((0, a₀), (u₀, w₀)) :=
    hF.contDiffAt (hD.mem_nhds hq₀)
  have hinv := isInvertible_fderiv_bottResidual_comp_inr (hF₀'.differentiableAt hn)
    (((hk.contDiffAt (ht.mem_nhds ht₀)).differentiableAt hn).comp u₀ (by fun_prop))
    ((((hc.contDiffAt (hs.mem_nhds hs₀)).differentiableAt hn).comp u₀ (by fun_prop)).sub
      (((hκ.contDiffAt (ht.mem_nhds ht₀)).differentiableAt hn).comp u₀ (by fun_prop))) htrans
  -- The implicit function theorem gives the branch, smooth on one neighbourhood.
  let φ := hF₀'.implicitFunction hn hinv
  obtain ⟨V₀, hV₀, hq₀V₀, hφV₀⟩ := hF.exists_isOpen_contDiffOn_implicitFunction hD hq₀ hn hinv
  have hsolev := hF₀'.eventually_apply_implicitFunction hn hinv
  rw [hF₀] at hsolev
  obtain ⟨W, hWsub, hW, hW₀⟩ := _root_.mem_nhds_iff.mp hsolev
  have hsol (x) (hx : x ∈ V₀ ∩ W) : IsBottGluing g c k κ x.1 x.2 (φ x).1 (φ x).2 :=
    (bottResidual_eq_zero_iff (x, φ x)).1 (hWsub hx.2)
  have huniq : ∀ᶠ q : (ℝ × Λ) × (U × Eᵤ) in 𝓝 ((0, a₀), (u₀, w₀)),
      IsBottGluing g c k κ q.1.1 q.1.2 q.2.1 q.2.2 ↔ φ q.1 = q.2 := by
    have h := hF₀'.eventually_apply_eq_iff_implicitFunction hn hinv
    rw [hF₀] at h
    filter_upwards [h] with q hq
    exact (bottResidual_eq_zero_iff q).symm.trans hq
  exact ⟨V₀ ∩ W, φ, hV₀.inter hW, ⟨hq₀V₀, hW₀⟩, hφV₀.mono inter_subset_left,
    hF₀'.implicitFunction_apply_self hn hinv, hsol, huniq,
    eventually_eq_iff_fst_eq (hV₀.inter hW) ⟨hq₀V₀, hW₀⟩ hsol huniq
      (hk.continuousOn.continuousAt (ht.mem_nhds ht₀))⟩

end TauCeti
