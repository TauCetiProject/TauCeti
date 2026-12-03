/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.GeneratingFunction.Chain
public import TauCeti.Geometry.Symplectic.Cotangent.GeneratingFunction.Oscillator
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
import TauCeti.Data.ZMod.Two

/-!
# Examples: the chain dictionary for the quarter turn of `T*ℝ`

The function `S(q, Q) = q Q` on `ℝ × ℝ` generates, in the convention `p = ∂_q S`, `P = -∂_Q S` of
`TauCeti.CotangentBundle.generatingSource` and `TauCeti.CotangentBundle.generatingTarget`, the
quarter turn `φ(q, p) = (p, -q)` of the whole cotangent bundle `T*ℝ`, read in the coordinates
`(q, p 1)` of `TauCeti.CotangentBundle.lineDiffeomorph`. This file computes both sides of the chain
dictionary `TauCeti.CotangentBundle.exists_equiv_iterate_of_generating` for this pair, where each
can be written down. Unqualified names below are in `TauCeti.Examples.CotangentQuarterTurn`.

* **The generated map.** The source and target points of the relation of `S` over `(q, Q)` are
  `(q, Q)` and `(Q, -q)` (`lineDiffeomorph_generatingSource_mul`,
  `lineDiffeomorph_generatingTarget_mul`), so the relation is the graph of `quarterTurn` over all
  of `T*ℝ` (`generatingCorrespondence_mul_quarterTurn`). The quarter turn is the evolution of the
  harmonic oscillator for a quarter period (`lineDiffeomorph_quarterTurn_eq_oscillatorEvolution`),
  and `S` is the oscillator generating function at `t = π / 2`
  (`oscillatorGeneratingFunction_pi_div_two`).
  On the linear model `ℝ × StrongDual ℝ ℝ` the same map is `TauCeti.realCotangentRotation (π / 2)`;
  the chain dictionary needs it on the manifold `T*ℝ`.
* **Periodic points.** `φ² = -id` (`lineDiffeomorph_quarterTurn_quarterTurn`) and `φ⁴ = id`
  (`quarterTurn_iterate_four`), so a covector is a point of period `N` of `φ` exactly when
  `4 ∣ N` or it is the origin (`isPeriodicPt_quarterTurn_iff`).
* **Critical points.** For every `N ≥ 1`, a configuration `q : ℤ/N → ℝ` is critical for
  `A_N(q) = Σ_i q_i q_(i+1)` exactly when `q_(i+2) = -q_i` for every `i`
  (`mvfderiv_cyclicAction_mul_eq_zero_iff`), and the dictionary matches these configurations with
  the points of period `N` (`exists_equiv_isPeriodicPt_quarterTurn`). Hence `A_N` has a critical
  point other than `0` exactly when `4 ∣ N`
  (`exists_ne_zero_mvfderiv_cyclicAction_mul_eq_zero_iff`).
* **The cases `N = 1, 2, 4`.** `ψ(q) = S(q, q) = q²` has the single critical point `0`
  (`mvfderiv_mul_self_eq_zero_iff`), matching the single fixed point, the origin, of `φ`
  (`isFixedPt_quarterTurn_iff`). `A₂ = 2 q₀ q₁` (`cyclicAction_mul_two`) has the single critical
  point `0` (`mvfderiv_cyclicAction_mul_two_eq_zero_iff`), matching the fixed points of `φ² = -id`.
  `A₄ = (q₀ + q₂)(q₁ + q₃)` (`cyclicAction_mul_four`) is critical exactly on the plane
  `q₂ = -q₀`, `q₃ = -q₁` (`mvfderiv_cyclicAction_mul_four_eq_zero_iff`), matching `φ⁴ = id`,
  all of whose points are fixed: the dictionary sends a critical
  configuration to the covector with coordinates `(q₀, d₁S(q₀, q₁)) = (q₀, q₁)`. So the
  dictionary holds on a degenerate critical set.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 5.1 (periodic points), Propositions 5.1 and 5.2.
-/

public section

noncomputable section

open Bundle Function Real TauCeti TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentQuarterTurn

/-! ### The quarter turn and its iterates -/

/-- The **quarter turn** `(q, p) ↦ (p, -q)` of the cotangent bundle of the line, in the
coordinates `(q, p 1)` of `TauCeti.CotangentBundle.lineDiffeomorph`. -/
def quarterTurn (z : CotangentBundle 𝓘(ℝ) ℝ) : CotangentBundle 𝓘(ℝ) ℝ :=
  (lineDiffeomorph ℝ).symm (z.snd (1 : ℝ), -z.proj)

/-- The quarter turn sends the covector with coordinates `(q, p)` to the one with coordinates
`(p, -q)`. -/
theorem lineDiffeomorph_quarterTurn (z : CotangentBundle 𝓘(ℝ) ℝ) :
    lineDiffeomorph ℝ (quarterTurn z) = (z.snd (1 : ℝ), -z.proj) :=
  (lineDiffeomorph ℝ).apply_symm_apply _

/-- The base point of the quarter turn of a covector `p` is its value `p 1`. -/
@[simp]
theorem proj_quarterTurn (z : CotangentBundle 𝓘(ℝ) ℝ) : (quarterTurn z).proj = z.snd (1 : ℝ) := by
  simpa using congrArg Prod.fst (lineDiffeomorph_quarterTurn z)

/-- The quarter turn of a covector at `q` has the value `-q` on `1`. -/
@[simp]
theorem quarterTurn_snd_apply_one (z : CotangentBundle 𝓘(ℝ) ℝ) :
    (quarterTurn z).snd (1 : ℝ) = -z.proj := by
  simpa using congrArg Prod.snd (lineDiffeomorph_quarterTurn z)

/-- The quarter turn is the evolution of the harmonic oscillator for a quarter period. -/
theorem lineDiffeomorph_quarterTurn_eq_oscillatorEvolution (z : CotangentBundle 𝓘(ℝ) ℝ) :
    lineDiffeomorph ℝ (quarterTurn z) = oscillatorEvolution (π / 2) (lineDiffeomorph ℝ z) := by
  simp [oscillatorEvolution_apply]

/-- The square of the quarter turn is `-id`: it sends the covector with coordinates `(q, p)` to the
one with coordinates `(-q, -p)`. -/
theorem lineDiffeomorph_quarterTurn_quarterTurn (z : CotangentBundle 𝓘(ℝ) ℝ) :
    lineDiffeomorph ℝ (quarterTurn (quarterTurn z)) = -lineDiffeomorph ℝ z := by
  simp

/-- The iterates of the quarter turn are the iterates of the quarter-period oscillator
evolution. -/
theorem lineDiffeomorph_quarterTurn_iterate (n : ℕ) (z : CotangentBundle 𝓘(ℝ) ℝ) :
    lineDiffeomorph ℝ (quarterTurn^[n] z) =
      (oscillatorEvolution (π / 2))^[n] (lineDiffeomorph ℝ z) :=
  Semiconj.iterate_right (f := lineDiffeomorph ℝ)
    (fun z ↦ lineDiffeomorph_quarterTurn_eq_oscillatorEvolution z) n z

/-- The fourth iterate of the quarter turn is the identity. -/
theorem quarterTurn_iterate_four : quarterTurn^[4] = id := by
  funext z
  rw [← EmbeddingLike.apply_eq_iff_eq (lineDiffeomorph ℝ), lineDiffeomorph_quarterTurn_iterate, id]
  simp [iterate_succ_apply', oscillatorEvolution_apply]

/-- The only fixed point of the quarter turn is the origin of `T*ℝ`. -/
theorem isFixedPt_quarterTurn_iff {z : CotangentBundle 𝓘(ℝ) ℝ} :
    IsFixedPt quarterTurn z ↔ lineDiffeomorph ℝ z = 0 := by
  simp only [IsFixedPt, ← EmbeddingLike.apply_eq_iff_eq (lineDiffeomorph ℝ), lineDiffeomorph_apply,
    proj_quarterTurn, quarterTurn_snd_apply_one, Prod.mk.injEq, Prod.mk_eq_zero]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **Periodic points of the quarter turn.** A covector is a point of period `N` of the quarter
turn exactly when `4 ∣ N` or it is the origin of `T*ℝ`. -/
theorem isPeriodicPt_quarterTurn_iff {N : ℕ} {z : CotangentBundle 𝓘(ℝ) ℝ} :
    IsPeriodicPt quarterTurn N z ↔ 4 ∣ N ∨ lineDiffeomorph ℝ z = 0 := by
  have hN : quarterTurn^[N] z = quarterTurn^[N % 4] z :=
    (IsPeriodicPt.iterate_mod_apply (congrFun quarterTurn_iterate_four z) N).symm
  rw [IsPeriodicPt, IsFixedPt, hN, Nat.dvd_iff_mod_eq_zero,
    ← EmbeddingLike.apply_eq_iff_eq (lineDiffeomorph ℝ), lineDiffeomorph_quarterTurn_iterate]
  have h4 := Nat.mod_lt N (show 0 < 4 by norm_num)
  generalize N % 4 = r at h4 ⊢
  generalize lineDiffeomorph ℝ z = x
  obtain ⟨a, b⟩ := x
  -- Read off the iterates `(b, -a)`, `(-a, -b)` and `(-b, a)` of the oscillator evolution.
  interval_cases r
  · simp
  all_goals
    simp only [iterate_succ_apply', iterate_zero_apply, oscillatorEvolution_apply, cos_pi_div_two,
      sin_pi_div_two, zero_mul, one_mul, neg_mul, zero_add, add_zero, Prod.mk.injEq,
      Prod.mk_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, false_or]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-! ### The generating function `S(q, Q) = q Q` -/

/-- At a quarter period the oscillator generating function is `S(q, Q) = q Q`. -/
theorem oscillatorGeneratingFunction_pi_div_two :
    oscillatorGeneratingFunction (π / 2) = fun x ↦ x.1 * x.2 := by
  funext x
  simp only [oscillatorGeneratingFunction_apply, cos_pi_div_two, mul_zero, sub_zero,
    sin_pi_div_two, mul_one]
  ring

/-- On the line, the manifold derivative of a function applied to `1` is its derivative. -/
private theorem mvfderiv_apply_one_eq_deriv (f : ℝ → ℝ) (x : ℝ) :
    mvfderiv 𝓘(ℝ) f x (1 : ℝ) = deriv f x :=
  (mvfderiv_eq_fderiv_apply f x (1 : ℝ)).trans (fderiv_apply_one_eq_deriv ..)

/-- The source point of the relation generated by `S(q, Q) = q Q` over `(q, Q)` has coordinates
`(q, Q)`: its covector is `d_q S = Q`. -/
theorem lineDiffeomorph_generatingSource_mul (x : ℝ × ℝ) :
    lineDiffeomorph ℝ (generatingSource 𝓘(ℝ) (fun y : ℝ × ℝ ↦ y.1 * y.2) x) = x := by
  have h : (generatingSource 𝓘(ℝ) (fun y : ℝ × ℝ ↦ y.1 * y.2) x).snd (1 : ℝ) = x.2 := by
    rw [generatingSource_snd]
    exact (mvfderiv_apply_one_eq_deriv (fun q : ℝ ↦ q * x.2) x.1).trans (by simp)
  rw [lineDiffeomorph_apply, h, proj_generatingSource]

/-- The target point of the relation generated by `S(q, Q) = q Q` over `(q, Q)` has coordinates
`(Q, -q)`: its covector is `-d_Q S = -q`. -/
theorem lineDiffeomorph_generatingTarget_mul (x : ℝ × ℝ) :
    lineDiffeomorph ℝ (generatingTarget 𝓘(ℝ) (fun y : ℝ × ℝ ↦ y.1 * y.2) x) = (x.2, -x.1) := by
  have h : (generatingTarget 𝓘(ℝ) (fun y : ℝ × ℝ ↦ y.1 * y.2) x).snd (1 : ℝ) = -x.1 := by
    -- State the negation for a covector of `ℝ`, which the covector of the tangent space then
    -- instantiates.
    have key (L : ℝ →L[ℝ] ℝ) (hL : L 1 = x.1) : (-L) 1 = -x.1 := by simp [hL]
    rw [generatingTarget_snd]
    exact key _ ((mvfderiv_apply_one_eq_deriv (fun Q : ℝ ↦ x.1 * Q) x.2).trans (by simp))
  rw [lineDiffeomorph_apply, h, proj_generatingTarget]

/-- Over every `(q, Q)`, the target point of the relation generated by `S(q, Q) = q Q` is the
quarter turn of its source point. -/
theorem generatingTarget_mul_eq_quarterTurn (x : ℝ × ℝ) :
    generatingTarget 𝓘(ℝ) (fun y : ℝ × ℝ ↦ y.1 * y.2) x =
      quarterTurn (generatingSource 𝓘(ℝ) (fun y : ℝ × ℝ ↦ y.1 * y.2) x) := by
  rw [← EmbeddingLike.apply_eq_iff_eq (lineDiffeomorph ℝ),
    lineDiffeomorph_quarterTurn_eq_oscillatorEvolution, lineDiffeomorph_generatingSource_mul,
    lineDiffeomorph_generatingTarget_mul]
  simp [oscillatorEvolution_apply]

/-- **`S(q, Q) = q Q` generates the quarter turn.** The cotangent relation generated by
`S(q, Q) = q Q` is the graph of the quarter turn of all of `T*ℝ`: over the base pair
`(π z, π (φ z))` of every covector `z` it is the pair `(z, φ z)`. -/
theorem generatingCorrespondence_mul_quarterTurn (z : CotangentBundle 𝓘(ℝ) ℝ) :
    generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) (fun y : ℝ × ℝ ↦ y.1 * y.2)
      (z.proj, (quarterTurn z).proj) = (z, quarterTurn z) := by
  have hz : generatingSource 𝓘(ℝ) (fun y : ℝ × ℝ ↦ y.1 * y.2)
      (z.proj, (quarterTurn z).proj) = z := by
    rw [← EmbeddingLike.apply_eq_iff_eq (lineDiffeomorph ℝ), lineDiffeomorph_generatingSource_mul,
      proj_quarterTurn, lineDiffeomorph_apply]
  rw [generatingCorrespondence_apply, generatingTarget_mul_eq_quarterTurn, hz]

/-- The product `S(q, Q) = q Q` is differentiable on the product manifold `ℝ × ℝ`. -/
private theorem mdifferentiableAt_mul (x : ℝ × ℝ) :
    MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (fun y : ℝ × ℝ ↦ y.1 * y.2) x := by
  have h : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 * y.2) x := by fun_prop
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact h.mdifferentiableAt

/-! ### The cyclic action `A_N(q) = Σ_i q_i q_(i+1)` -/

/-- **Critical points of `A_N(q) = Σ_i q_i q_(i+1)`.** A configuration `q : ℤ/N → ℝ` is a
critical point of the cyclic action of `S(q, Q) = q Q` exactly when `q_(i+2) = -q_i` for every
`i`. -/
theorem mvfderiv_cyclicAction_mul_eq_zero_iff {N : ℕ} [NeZero N] (q : ZMod N → ℝ) :
    mvfderiv (ModelWithCorners.pi fun _ : ZMod N ↦ 𝓘(ℝ))
        (cyclicAction fun _ ↦ fun y : ℝ × ℝ ↦ y.1 * y.2) q = 0 ↔
      ∀ i, q (i + 2) = -q i := by
  rw [mvfderiv_cyclicAction_eq_zero_iff fun _ ↦ mdifferentiableAt_mul _]
  simp only [← EmbeddingLike.apply_eq_iff_eq (lineDiffeomorph ℝ),
    lineDiffeomorph_generatingSource_mul, lineDiffeomorph_generatingTarget_mul, Prod.mk.injEq,
    true_and]
  -- Both conditions say that `q` changes sign along every step of length two.
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · simpa [add_assoc, one_add_one_eq_two] using (h (i + 1)).symm
  · have h₂ : i - 1 + 2 = i + 1 := by ring
    simpa [h₂] using (h (i - 1)).symm

/-- **The chain dictionary for the quarter turn.** For every `N ≥ 1`, taking base points along the
orbit is a bijection from the points of period `N` of the quarter turn onto the critical points of
`A_N(q) = Σ_i q_i q_(i+1)`: it sends `z` to `i ↦ π (φ^[i] z)`, and its inverse sends `q` to the
covector with coordinates `(q_0, d₁S(q_0, q_1)) = (q_0, q_1)`. -/
theorem exists_equiv_isPeriodicPt_quarterTurn (N : ℕ) [NeZero N] :
    ∃ e : {z : CotangentBundle 𝓘(ℝ) ℝ // IsPeriodicPt quarterTurn N z} ≃
        {q : ZMod N → ℝ // mvfderiv (ModelWithCorners.pi fun _ : ZMod N ↦ 𝓘(ℝ))
          (cyclicAction fun _ ↦ fun y : ℝ × ℝ ↦ y.1 * y.2) q = 0},
      (∀ z i, (e z : ZMod N → ℝ) i = (quarterTurn^[i.val] z.val).proj) ∧
        ∀ q, lineDiffeomorph ℝ (e.symm q) = ((q : ZMod N → ℝ) 0, (q : ZMod N → ℝ) 1) := by
  obtain ⟨e, he, he', -⟩ := exists_equiv_iterate_of_generating (N := N) (I := 𝓘(ℝ))
    (S := fun y : ℝ × ℝ ↦ y.1 * y.2) (W := Set.univ) (D := Set.univ) (φ := quarterTurn)
    (fun x _ ↦ mdifferentiableAt_mul x)
    (fun z _ ↦ ⟨Set.mem_univ _, generatingCorrespondence_mul_quarterTurn z⟩)
    (fun x _ ↦ ⟨generatingSource 𝓘(ℝ) (fun y : ℝ × ℝ ↦ y.1 * y.2) x, Set.mem_univ _, by
      rw [proj_quarterTurn, ← lineDiffeomorph_apply, lineDiffeomorph_generatingSource_mul]⟩)
  refine ⟨(Equiv.subtypeEquivRight fun z ↦ by simp).trans
    (e.trans (Equiv.subtypeEquivRight fun q ↦ by simp)), fun z i ↦ he _ i, fun q ↦ ?_⟩
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.subtypeEquivRight_symm_apply_coe, he',
    lineDiffeomorph_generatingSource_mul, Equiv.subtypeEquivRight_symm_apply_coe]

/-- The cyclic action `A_N(q) = Σ_i q_i q_(i+1)` has a critical point other than `0` exactly when
`4 ∣ N`, the periods for which the quarter turn has a periodic point other than the origin. -/
theorem exists_ne_zero_mvfderiv_cyclicAction_mul_eq_zero_iff (N : ℕ) [NeZero N] :
    (∃ q : ZMod N → ℝ, q ≠ 0 ∧ mvfderiv (ModelWithCorners.pi fun _ : ZMod N ↦ 𝓘(ℝ))
        (cyclicAction fun _ ↦ fun y : ℝ × ℝ ↦ y.1 * y.2) q = 0) ↔ 4 ∣ N := by
  obtain ⟨e, he, -⟩ := exists_equiv_isPeriodicPt_quarterTurn N
  constructor
  · rintro ⟨q, hq, hcrit⟩
    by_contra h4
    -- The covector of period `N` matched with `q` is the origin, a fixed point, so every base
    -- point along its orbit, and hence every `q i`, vanishes.
    obtain ⟨z, hz⟩ := e.surjective ⟨q, hcrit⟩
    have h0 : lineDiffeomorph ℝ z = 0 :=
      (isPeriodicPt_quarterTurn_iff.1 z.property).resolve_left h4
    refine hq (funext fun i ↦ ?_)
    have hi := he z i
    rw [hz, ((isFixedPt_quarterTurn_iff.2 h0).iterate i.val).eq] at hi
    rw [lineDiffeomorph_apply, Prod.mk_eq_zero] at h0
    exact hi.trans h0.1
  · intro h4
    let z : CotangentBundle 𝓘(ℝ) ℝ := (lineDiffeomorph ℝ).symm (1, 0)
    refine ⟨e ⟨z, isPeriodicPt_quarterTurn_iff.2 (Or.inl h4)⟩, fun h ↦ ?_, (e _).property⟩
    have h0 := he ⟨z, isPeriodicPt_quarterTurn_iff.2 (Or.inl h4)⟩ 0
    rw [h, ZMod.val_zero, iterate_zero_apply] at h0
    have h1 := congrArg Prod.fst ((lineDiffeomorph ℝ).apply_symm_apply ((1 : ℝ), (0 : ℝ)))
    rw [lineDiffeomorph_apply] at h1
    exact zero_ne_one (h0.trans h1)

/-! ### The cases `N = 1, 2, 4` -/

/-- **The case `N = 1`.** `ψ(q) = S(q, q) = q²` has the single critical point `0`, matching the
single fixed point of the quarter turn (`isFixedPt_quarterTurn_iff`). -/
theorem mvfderiv_mul_self_eq_zero_iff (q : ℝ) :
    mvfderiv 𝓘(ℝ) (fun x : ℝ ↦ x * x) q = 0 ↔ q = 0 := by
  -- State the criterion for a covector of `ℝ`, which the covector of the tangent space then
  -- instantiates.
  have key (L : ℝ →L[ℝ] ℝ) (hL : L 1 = 2 * q) : L = 0 ↔ q = 0 := by
    rw [ContinuousLinearMap.ext_ring_iff, hL]
    simp
  exact key _ ((mvfderiv_apply_one_eq_deriv _ q).trans (by
    simp only [differentiableAt_fun_id, deriv_fun_mul, deriv_id'', one_mul, mul_one]
    ring))

/-- The cyclic action of `S(q, Q) = q Q` with two vertices is `A₂(q) = 2 q₀ q₁`. -/
theorem cyclicAction_mul_two (q : ZMod 2 → ℝ) :
    cyclicAction (fun _ ↦ fun y : ℝ × ℝ ↦ y.1 * y.2) q = 2 * q 0 * q 1 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [cyclicAction_apply, ZMod.sum_univ_two, zero_add, h]
  ring

/-- **The case `N = 2`.** `A₂(q) = 2 q₀ q₁` has the single critical point `0`, matching the single
fixed point of the square `-id` of the quarter turn. -/
theorem mvfderiv_cyclicAction_mul_two_eq_zero_iff (q : ZMod 2 → ℝ) :
    mvfderiv (ModelWithCorners.pi fun _ : ZMod 2 ↦ 𝓘(ℝ))
        (cyclicAction fun _ ↦ fun y : ℝ × ℝ ↦ y.1 * y.2) q = 0 ↔ q = 0 := by
  have h₂ : (2 : ZMod 2) = 0 := by decide
  have h (i : ZMod 2) : i + 2 = i := by rw [h₂, add_zero]
  simp [mvfderiv_cyclicAction_mul_eq_zero_iff, h, funext_iff, CharZero.eq_neg_self_iff]

/-- The cyclic action of `S(q, Q) = q Q` with four vertices is
`A₄(q) = (q₀ + q₂)(q₁ + q₃)`. -/
theorem cyclicAction_mul_four (q : ZMod 4 → ℝ) :
    cyclicAction (fun _ ↦ fun y : ℝ × ℝ ↦ y.1 * y.2) q = (q 0 + q 2) * (q 1 + q 3) := by
  have h₀₁ : (0 : ZMod 4) + 1 = 1 := by decide
  have h₁₁ : (1 : ZMod 4) + 1 = 2 := by decide
  have h₂₁ : (2 : ZMod 4) + 1 = 3 := by decide
  have h₃₁ : (3 : ZMod 4) + 1 = 0 := by decide
  rw [cyclicAction_apply, show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h₀₁, h₁₁, h₂₁, h₃₁]
  ring

/-- **The case `N = 4`.** `A₄(q) = (q₀ + q₂)(q₁ + q₃)` is critical exactly on the plane
`q₂ = -q₀`, `q₃ = -q₁`, matching the fourth iterate of the quarter turn, the identity
(`quarterTurn_iterate_four`), all of whose points are fixed. This critical set is degenerate. -/
theorem mvfderiv_cyclicAction_mul_four_eq_zero_iff (q : ZMod 4 → ℝ) :
    mvfderiv (ModelWithCorners.pi fun _ : ZMod 4 ↦ 𝓘(ℝ))
        (cyclicAction fun _ ↦ fun y : ℝ × ℝ ↦ y.1 * y.2) q = 0 ↔ q 2 = -q 0 ∧ q 3 = -q 1 := by
  rw [mvfderiv_cyclicAction_mul_eq_zero_iff]
  have h₁₂ : (1 : ZMod 4) + 2 = 3 := by decide
  have h₂ : (2 : ZMod 4) + 2 = 0 := by decide
  have h₃ : (3 : ZMod 4) + 2 = 1 := by decide
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa [h₁₂] using h 1⟩, fun ⟨h₀, h₁⟩ i ↦ ?_⟩
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  · simpa using h₀
  · rw [h₁₂, h₁]
  · rw [h₂, h₀, neg_neg]
  · rw [h₃, h₁, neg_neg]

end TauCeti.Examples.CotangentQuarterTurn
