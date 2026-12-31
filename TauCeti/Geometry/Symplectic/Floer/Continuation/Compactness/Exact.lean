/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Exact
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Dynamics.Flow.BrokenOrbit
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.Action
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.ConnectingOrbit
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Exact

/-!
# Breaking of continuation cylinders in a compact subset of an exact symplectic manifold

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, and let `G(s, t)` be a homotopy of
time-dependent Hamiltonians, equal to `H₀` for `s ≤ a` and to `H₁` for `s ≥ b`. Let `J(s, t)` be a
homotopy of the same kind, from `J₀` to `J₁`, of almost complex structures tamed by `ω`. A
*continuation cylinder* is a map `u : ℝ × ℝ → M` of period one in `t` with
`∂ₛu + J(s, t, u) (∂ₜu - X_{G(s, t)}(u)) = 0`. Counting them defines the continuation map from the
Floer complex of `H₀` to that of `H₁`.

This file proves that a sequence of continuation cylinders with values in a compact set `Q ⊆ M` and
with fixed asymptotic orbits has a subsequence converging in `C¹` on compact sets to a broken
trajectory, if the one-periodic orbits of `H₀` and of `H₁` in `Q` are isolated: a chain of Floer
cylinders of `(H₀, J₀)`, then one continuation cylinder, then a chain of Floer cylinders of
`(H₁, J₁)`. The compact set `Q` replaces compactness of `M`; in a Liouville completion the maximum
principle provides it. No bubbles appear, since the form is exact, and no bound on the energies
is assumed.

## Method

The Floer equation of the homotopy is not invariant under translations in `s`: the translate of a
solution by `c` solves the equation of the data `G(s + c, t)`, `J(s + c, t)`. So consider all pairs
`(σ, u)` of a shift `σ ∈ [-∞, ∞]` and a solution `u` in `Q` for the data shifted by `σ`, where the
data shifted by `∓∞` are those of the two ends. Translation is a flow on the space of these pairs
(`TauCeti.SmoothTwoForm.shiftedCylinderSpace`), which is compact.
The rest points are the one-periodic orbits of `H₀` at `-∞` and those of `H₁` at `+∞`
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.ConnectingOrbit`).

The action may increase along this flow where `∂ₛG < 0`. But the action minus a large multiple of
the hyperbolic tangent of `σ` decreases strictly along every orbit that is not a rest point
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.Action`). The theorem on
sequences of connecting orbits of a flow with such a function
(`Flow.exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet`) then gives a chain of
orbits from `-∞` to `+∞`. Exactly one of them lies at finite shifts, and it is the continuation
cylinder.

## Main results

* `SmoothTwoForm.IsNondegenerate`
  `.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_ends_of_mextDeriv_eq`:
  convergence of continuation cylinders in `Q` to a broken trajectory, with the energy of each
  level.

The corresponding theorem for data independent of `s` is in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Exact.Breaking`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and compactness up to breaking.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on continuation maps.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (continuation maps in the completion of a Liouville domain).
-/

public section

open Filter Function MeasureTheory Set TauCeti.Floer Topology
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  {G : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Q : Set M} {r : ℝ≥0} {σ : EReal}
  {hω : ω.IsNondegenerate}

/-! ### Broken orbits of the translation flow -/

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- **Exactly one level of a broken orbit lies at a finite shift.** Along a chain of rest points
from `-∞` to `+∞`, joined by cylinders `g j`, there is one level `j₀` at a finite shift; the levels
before it lie over `-∞` and those after it over `+∞`. -/
private theorem exists_level {ℓ : ℕ} {g : Fin (ℓ + 1) → shiftedCylinderSpace ω r G J Q}
    {y : Fin (ℓ + 2) → shiftedCylinderSpace ω r G J Q} (hy₀ : (y 0).val.1 = ⊥)
    (hy₁ : (y (Fin.last (ℓ + 1))).val.1 = ⊤)
    (hg : ∀ j, g j ∈ (shiftedCylinderFlow ω r G J Q).unstableSet (y j.castSucc) ∩
      (shiftedCylinderFlow ω r G J Q).stableSet (y j.succ)) :
    ∃ j₀ : Fin (ℓ + 1), (∃ s : ℝ, (g j₀).val.1 = s) ∧
      (∀ i ≤ j₀.castSucc, (y i).val.1 = ⊥) ∧ (∀ i > j₀.castSucc, (y i).val.1 = ⊤) ∧
      (∀ j < j₀, (g j).val.1 = ⊥) ∧ ∀ j > j₀, (g j).val.1 = ⊤ := by
  have hcases (j : Fin (ℓ + 1)) :=
    fst_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet (hg j)
  obtain ⟨j₀, hj₀⟩ : ∃ j, ∃ s : ℝ, (g j).val.1 = s := by
    by_contra! hne
    have hbot (i : Fin (ℓ + 2)) : (y i).val.1 = ⊥ := by
      induction i using Fin.induction with
      | zero => exact hy₀
      | succ j ih =>
        rcases hcases j with h | ⟨⟨s, hs⟩, -⟩ | h
        · exact h.2.2
        · exact absurd hs (hne j s)
        · exact absurd (ih.symm.trans h.2.1) bot_ne_top
    exact bot_ne_top ((hbot _).symm.trans hy₁)
  have hmono : Monotone fun i ↦ (y i).val.1 := Fin.monotone_iff_le_succ.2 fun j ↦ by
    rcases hcases j with h | h | h <;> simp [h.2.1, h.2.2]
  have hj₀' : (y j₀.castSucc).val.1 = ⊥ ∧ (y j₀.succ).val.1 = ⊤ := by
    obtain ⟨s, hs⟩ := hj₀
    rcases hcases j₀ with h | h | h
    · exact absurd (hs.symm.trans h.1) (EReal.coe_ne_bot s)
    · exact h.2
    · exact absurd (hs.symm.trans h.1) (EReal.coe_ne_top s)
  have hle (i) (hi : i ≤ j₀.castSucc) : (y i).val.1 = ⊥ := le_bot_iff.1 (hj₀'.1 ▸ hmono hi)
  have hgt (i) (hi : i > j₀.castSucc) : (y i).val.1 = ⊤ :=
    top_le_iff.1 (hj₀'.2 ▸ hmono (Fin.castSucc_lt_iff_succ_le.1 hi))
  refine ⟨j₀, hj₀, hle, hgt, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have h' := hle j.succ (Fin.succ_le_castSucc_iff.2 hj)
    rcases hcases j with h | h | h
    · exact h.1
    all_goals exact absurd (h'.symm.trans h.2.2) bot_ne_top
  · have h' := hgt j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj)
    rcases hcases j with h | h | h
    · exact absurd (h.2.1.symm.trans h') bot_ne_top
    · exact absurd (h.2.1.symm.trans h') bot_ne_top
    · exact h.1

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **A cylinder at shift `0` runs between two rest points**: the stationary cylinders at `∓∞` over
the limits of its loops. Here `f` is any continuous function that decreases strictly along the
orbits of the translation flow that are not rest points, and there are finitely many rest
points. -/
private theorem exists_mem_unstableSet_inter_stableSet
    [CompactSpace (shiftedCylinderSpace ω r G J Q)] {f : shiftedCylinderSpace ω r G J Q → ℝ}
    (hf : Continuous f) (hlt : ∀ x c, 0 < c → shiftedCylinderFlow ω r G J Q c x ≠ x →
      f (shiftedCylinderFlow ω r G J Q c x) < f x)
    (hfin : {x : shiftedCylinderSpace ω r G J Q |
      ∀ c, shiftedCylinderFlow ω r G J Q c x = x}.Finite)
    {x : shiftedCylinderSpace ω r G J Q} (hx : x.val.1 = 0) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ t, Tendsto (fun s ↦ x.val.2 (s, t)) atBot (𝓝 (x₀ t)))
    (hx₁ : ∀ t, Tendsto (fun s ↦ x.val.2 (s, t)) atTop (𝓝 (x₁ t))) :
    ∃ p q : shiftedCylinderSpace ω r G J Q,
      (p.val.1 = ⊥ ∧ ∀ z, p.val.2 z = x₀ z.2) ∧ (q.val.1 = ⊤ ∧ ∀ z, q.val.2 z = x₁ z.2) ∧
        x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet p ∩
          (shiftedCylinderFlow ω r G J Q).stableSet q := by
  obtain ⟨p, q, hp, hq, hmem⟩ :=
    Flow.exists_mem_unstableSet_inter_stableSet_of_finite hf (Flow.antitone_apply_of_lt hlt x)
      (fun x hx ↦ by_contra fun h ↦ (Flow.apply_lt_of_not_forall_eq hlt h one_pos).ne (hx 1)) hfin
  have hfst : p.val.1 = ⊥ ∧ q.val.1 = ⊤ := by
    rcases fst_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet hmem with h | h | h
    · simp [hx] at h
    · exact h.2
    · simp [hx] at h
  refine ⟨p, q, ⟨hfst.1, fun z ↦ ?_⟩, ⟨hfst.2, fun z ↦ ?_⟩, hmem⟩
  · exact ((forall_shiftedCylinderFlow_eq_iff.1 hp).2 z.1 z.2).trans (tendsto_nhds_unique
      ((tendsto_of_tendsto_shiftedCylinderFlow (Flow.mem_unstableSet.1 hmem.1) z.2).comp
        (tendsto_id.prodMk tendsto_const_nhds)) (hx₀ z.2))
  · exact ((forall_shiftedCylinderFlow_eq_iff.1 hq).2 z.1 z.2).trans (tendsto_nhds_unique
      ((tendsto_of_tendsto_shiftedCylinderFlow (Flow.mem_stableSet.1 hmem.2) z.2).comp
        (tendsto_id.prodMk tendsto_const_nhds)) (hx₁ z.2))

/-- **Convergence of cylinders at shift `0` to a broken orbit of the translation flow**, with the
level at a finite shift normalised to shift `0`. -/
private theorem IsFloerHomotopy.exists_subseq_brokenOrbit (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hiso : ∀ σ : EReal, σ = ⊥ ∨ σ = ⊤ → ∀ y ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r σ (0, t)))) 1,
      (∀ t, y t ∈ Q) → ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (G (shiftPoint r σ (0, t)))) 1,
        (∀ t, y' t ∈ Q) → y' 0 = p → y' = y)
    {v : ℕ → shiftedCylinderSpace ω r G J Q} (hv : ∀ k, (v k).val.1 = 0) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ k t, Tendsto (fun s ↦ (v k).val.2 (s, t)) atBot (𝓝 (x₀ t)))
    (hx₁ : ∀ k t, Tendsto (fun s ↦ (v k).val.2 (s, t)) atTop (𝓝 (x₁ t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ j₀ : Fin (ℓ + 1), ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → shiftedCylinderSpace ω r G J Q,
      ∃ y : Fin (ℓ + 2) → shiftedCylinderSpace ω r G J Q,
      ((∀ t, (y 0).val.2 (0, t) = x₀ t) ∧ ∀ t, (y (Fin.last (ℓ + 1))).val.2 (0, t) = x₁ t) ∧
      (∀ i c, shiftedCylinderFlow ω r G J Q c (y i) = y i) ∧
      ((∀ i ≤ j₀.castSucc, (y i).val.1 = ⊥) ∧ ∀ i > j₀.castSucc, (y i).val.1 = ⊤) ∧
      ((∀ j < j₀, (g j).val.1 = ⊥) ∧ (g j₀).val.1 = 0 ∧ ∀ j > j₀, (g j).val.1 = ⊤) ∧
      (∀ j, Tendsto (fun n ↦ shiftedCylinderFlow ω r G J Q (τ j n) (v (φ n))) atTop (𝓝 (g j))) ∧
      (∀ n, τ j₀ n = 0) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, g j ∈ (shiftedCylinderFlow ω r G J Q).unstableSet (y j.castSucc) ∩
        (shiftedCylinderFlow ω r G J Q).stableSet (y j.succ)) ∧
      ∀ j ≠ j₀, shiftedAction α r G (y j.succ).val < shiftedAction α r G (y j.castSucc).val := by
  have := h.compactSpace_shiftedCylinderSpace (Q := Q) hα hQ
  have := metrizableSpace_shiftedCylinderSpace (ω := ω) (r := r) (G := G) (J := J) hQ
  -- The tilted action, of which only the comparison with the action over one end is needed.
  obtain ⟨f, hf, hlt, hact⟩ : ∃ f : shiftedCylinderSpace ω r G J Q → ℝ, Continuous f ∧
      (∀ x c, 0 < c → shiftedCylinderFlow ω r G J Q c x ≠ x →
        f (shiftedCylinderFlow ω r G J Q c x) < f x) ∧
      ∀ x x', x.val.1 = x'.val.1 → f x < f x' →
        shiftedAction α r G x.val < shiftedAction α r G x'.val := by
    obtain ⟨m, hm⟩ := h.exists_forall_tiltedAction_lt (Q := Q) hα hQ
    exact ⟨_, h.continuous_tiltedAction hα hQ (m + 1), hm (m + 1) (lt_add_one m),
      fun x x' hx hlt ↦ by simpa only [tiltedAction_def, hx, sub_lt_sub_iff_right] using hlt⟩
  have hfin := finite_setOf_shiftedCylinderFlow_eq (J := J) hiso
  choose p q hp hq hpq using fun k ↦
    exists_mem_unstableSet_inter_stableSet hf hlt hfin (hv k) (hx₀ k) (hx₁ k)
  have hp' (k : ℕ) : p k = p 0 := shiftedCylinderSpace_ext (by simp [hp]) (by simp [hp])
  have hq' (k : ℕ) : q k = q 0 := shiftedCylinderSpace_ext (by simp [hq]) (by simp [hq])
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hy, hconv, hdiv, hg, hdrop⟩ :=
    Flow.exists_subseq_forall_tendsto_mem_unstableSet_inter_stableSet hf
      (Flow.antitone_apply_of_lt hlt)
      (fun x hx ↦ by_contra fun h' ↦ (Flow.apply_lt_of_not_forall_eq hlt h' one_pos).ne (hx 1)) hfin
      (x := v) (fun h' ↦ bot_ne_top
        ((hp 0).1.symm.trans ((congrArg (fun x ↦ x.val.1) h').trans (hq 0).1)))
      fun k ↦ hp' k ▸ hq' k ▸ hpq k
  obtain ⟨j₀, ⟨s, hs⟩, hle, hgt, hgle, hggt⟩ := exists_level (hy0 ▸ (hp 0).1) (hyl ▸ (hq 0).1) hg
  -- The shifts of the level `j₀` converge to `s`; subtract them from all shifts.
  have hτ : Tendsto (τ j₀) atTop (𝓝 s) := by
    have h' := ((continuous_fst.comp continuous_subtypeVal).tendsto (g j₀)).comp (hconv j₀)
    simpa only [comp_def, fst_shiftedCylinderFlow, hv, zero_add, hs, EReal.tendsto_coe] using h'
  refine ⟨φ, hφ, ℓ, j₀, fun j n ↦ τ j n - τ j₀ n,
    fun j ↦ shiftedCylinderFlow ω r G J Q (-s) (g j), y,
    ⟨fun t ↦ by rw [hy0, (hp 0).2], fun t ↦ by rw [hyl, (hq 0).2]⟩, fun i c ↦ hy i c, ⟨hle, hgt⟩,
    ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ ?_⟩, fun j ↦ ?_, fun n ↦ sub_self _, fun j ↦ ?_, fun j ↦
      ⟨Flow.isInvariant_unstableSet _ _ _ (hg j).1, Flow.isInvariant_stableSet _ _ _ (hg j).2⟩,
    fun j hj ↦ ?_⟩
  · simp [fst_shiftedCylinderFlow, hgle j hj]
  · rw [fst_shiftedCylinderFlow, hs, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  · simp [fst_shiftedCylinderFlow, hggt j hj]
  · refine ((((shiftedCylinderFlow ω r G J Q).continuous continuous_fst continuous_snd).tendsto
      (-s, g j)).comp (hτ.neg.prodMk_nhds (hconv j))).congr fun n ↦ ?_
    simp only [comp_apply]
    rw [← Flow.map_add, neg_add_eq_sub]
  · simpa only [sub_sub_sub_cancel_right] using hdiv j
  · refine hact _ _ ?_ ((hdrop j).1.trans (hdrop j).2)
    rcases hj.lt_or_gt with hj | hj
    · rw [hle _ (Fin.succ_le_castSucc_iff.2 hj), hle _ (Fin.castSucc_le_castSucc_iff.2 hj.le)]
    · rw [hgt _ (Fin.castSucc_lt_castSucc_iff.2 hj),
        hgt _ ((Fin.castSucc_lt_castSucc_iff.2 hj).trans j.castSucc_lt_succ)]

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a Floer cylinder over an end** is the difference of the limits of its
action. -/
private theorem IsFloerHomotopy.lintegral_of_end (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val)
    (x : shiftedCylinderSpace ω r G J Q) (hx : x.val.1 = ⊥ ∨ x.val.1 = ⊤) {A₀ A₁ : ℝ}
    (h₀ : Tendsto (fun c ↦ shiftedAction α r G (shiftedCylinderFlow ω r G J Q c x).val)
      atBot (𝓝 A₀))
    (h₁ : Tendsto (fun c ↦ shiftedAction α r G (shiftedCylinderFlow ω r G J Q c x).val)
      atTop (𝓝 A₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ G (shiftPoint r x.val.1 (0, w.2))) x.val.2 z) = ENNReal.ofReal (A₀ - A₁) := by
  have hx' := isShiftedFloerCylinder_val x
  simp only [shiftedAction_shiftedCylinderFlow,
    shiftPoint_eq_of_eq_bot_or_eq_top hx (_, _)] at h₀ h₁
  refine hω.lintegral_floerEnergyDensity_eq_of_tendsto_of_mextDeriv_eq
    hα (H := fun t ↦ G (shiftPoint r x.val.1 (0, t))) ?_
    (hx'.contMDiff.of_le (by simp)) (fun z ↦ hx'.apply_add_one z.1 z.2)
    (fun z ↦ J (shiftPoint r x.val.1 (0, z.2)) (x.val.2 z)) (fun z _ ↦ h.tames _ _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1
      (hx'.isComplexLinearMap_of_eq_bot_or_eq_top hx z)) h₀ h₁
  exact ((h.contMDiff_shiftPoint x.val.1).of_le (by simp)).comp
    (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

omit [I.Boundaryless] [T2Space M] in
/-- **The energy of a cylinder at shift `0`** is the difference of the limits of its action, minus
the integral of `∂ₛG` along it. -/
private theorem IsFloerHomotopy.lintegral_of_fst_eq_zero (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val)
    {H₀ H₁ : ℝ → M → ℝ} {a b : ℝ} (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t)
    (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (x : shiftedCylinderSpace ω r G J Q) (hx : x.val.1 = 0) {A₀ A₁ : ℝ}
    (h₀ : Tendsto (fun c ↦ shiftedAction α r G (shiftedCylinderFlow ω r G J Q c x).val)
      atBot (𝓝 A₀))
    (h₁ : Tendsto (fun c ↦ shiftedAction α r G (shiftedCylinderFlow ω r G J Q c x).val)
      atTop (𝓝 A₁)) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G x.val.2 z) =
      ENNReal.ofReal (A₀ - A₁ -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (x.val.2 z)) z stdComplexLineReal) := by
  have hpt (z : ℝ × ℝ) : shiftPoint r x.val.1 z = z := by rw [hx, shiftPoint_zero]
  simp only [shiftedAction_shiftedCylinderFlow, hpt] at h₀ h₁
  have hG := h.contMDiff.of_le (m := 1) (by simp)
  have hx' := isShiftedFloerCylinder_val x
  have hx₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 x.val.2 := hx'.contMDiff.of_le (by simp)
  rw [← Floer.setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod hG₀ hG₁ x.val.2]
  exact hω.lintegral_floerEnergyDensity_eq_of_tendsto_sub_integral_of_mextDeriv_eq
    hα hG (hx'.contMDiff.of_le (by simp)) (fun z ↦ hx'.apply_add_one z.1 z.2)
    (fun z ↦ J z (x.val.2 z)) (fun z _ ↦ h.tames _ _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (by
      simpa only [hpt] using hx'.isComplexLinearMap z))
    (Floer.integrableOn_univ_prod_fderiv hG hx₁ hG₀ hG₁) h₀ h₁

omit [I.Boundaryless] [T2Space M] in
/-- **The levels over an end** are Floer cylinders of the data of that end, and their energy is the
drop of the action. -/
private theorem IsFloerHomotopy.level_of_end (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val)
    (hcont : Continuous fun x : shiftedCylinderSpace ω r G J Q ↦ shiftedAction α r G x.val)
    {x y y' : shiftedCylinderSpace ω r G J Q} (hσ : σ = ⊥ ∨ σ = ⊤) (hx : x.val.1 = σ)
    (hy : y.val.1 = σ) (hy' : y'.val.1 = σ)
    (hxy : x ∈ (shiftedCylinderFlow ω r G J Q).unstableSet y ∩
      (shiftedCylinderFlow ω r G J Q).stableSet y')
    (hlt : shiftedAction α r G y'.val < shiftedAction α r G y.val) {K : ℝ → M → ℝ}
    {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hK : ∀ t, G (shiftPoint r σ (0, t)) = K t) (hJ' : ∀ t, J (shiftPoint r σ (0, t)) = J' t) :
    (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z.2 (x.val.2 z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ K w.2) x.val.2 z).toLinearMap) ∧
      -pathIntegral α.val (fun t ↦ y'.val.2 (0, t)) 0 1 - ∫ t in 0..1, K t (y'.val.2 (0, t)) <
        -pathIntegral α.val (fun t ↦ y.val.2 (0, t)) 0 1 - ∫ t in 0..1, K t (y.val.2 (0, t)) ∧
      ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ K w.2) x.val.2 z) =
        ENNReal.ofReal
          ((-pathIntegral α.val (fun t ↦ y.val.2 (0, t)) 0 1 - ∫ t in 0..1, K t (y.val.2 (0, t))) -
            (-pathIntegral α.val (fun t ↦ y'.val.2 (0, t)) 0 1 -
              ∫ t in 0..1, K t (y'.val.2 (0, t)))) := by
  have hE := h.lintegral_of_end hα x (hx ▸ hσ)
    ((hcont.tendsto _).comp (Flow.mem_unstableSet.1 hxy.1))
    ((hcont.tendsto _).comp (Flow.mem_stableSet.1 hxy.2))
  have hfl := (isShiftedFloerCylinder_val x).isComplexLinearMap_of_eq_bot_or_eq_top (hx ▸ hσ)
  simp only [shiftedAction_def, hx, hy, hy', hK, hJ'] at hE hfl hlt
  exact ⟨hfl, hlt, hE⟩

/-- Convergence of translates in the space of shifted cylinders, as convergence of maps. -/
private theorem IsFloerHomotopy.tendsto_translates (h : hω.IsFloerHomotopy r G J)
    (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q) {F : Type*} [UniformSpace F] {e : M → F}
    (he : Continuous e) {x : ℕ → shiftedCylinderSpace ω r G J Q} {o : ℕ → ℝ}
    {y : shiftedCylinderSpace ω r G J Q}
    (hy : Tendsto (fun n ↦ shiftedCylinderFlow ω r G J Q (o n) (x n)) atTop (𝓝 y)) :
    TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ (x n).val.2 (z + (o n, 0))) (e ∘ y.val.2) atTop ∧
      (∀ z, Tendsto (fun n ↦ (x n).val.2 (z + (o n, 0))) atTop (𝓝 (y.val.2 z))) ∧
      ∀ p ∈ Q, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I p ∘ fun z ↦ (x n).val.2 (z + (o n, 0))))
        (fderiv ℝ (extChartAt I p ∘ y.val.2)) atTop (y.val.2 ⁻¹' (extChartAt I p).source) := by
  have hcoe (n : ℕ) : ⇑(shiftedCylinderFlow ω r G J Q (o n) (x n)).val.2 =
      fun z ↦ (x n).val.2 (z + (o n, 0)) :=
    funext fun z ↦ snd_shiftedCylinderFlow_apply (o n) (x n) z
  have hy' : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (o n) (x n).val.2) atTop
      (𝓝 y.val.2) := by
    simpa only [comp_def, snd_shiftedCylinderFlow] using
      ((continuous_snd.comp continuous_subtypeVal).tendsto y).comp hy
  exact ⟨by
      simpa using ContinuousMap.tendstoLocallyUniformly_comp_of_tendsto_translationFlow hy' he,
    by simpa using ContinuousMap.tendsto_apply_add_of_tendsto_translationFlow hy',
    fun p hp ↦ by simpa only [hcoe] using
      h.tendstoLocallyUniformlyOn_fderiv_of_tendsto hα hQ hy hp⟩

/-- **Continuation cylinders in a compact subset of an exact manifold converge to broken
trajectories.** Let `ω = dα` be a nondegenerate exact two-form on `M` and let `Q ⊆ M` be compact.
Let `G(s, t)` be a smooth homotopy of time-dependent Hamiltonians, equal to `H₀` for `s ≤ a` and to
`H₁` for `s ≥ b`, and let `J(s, t)` be a smooth family of almost complex structures tamed by `ω`,
equal to `J₀` for `s ≤ a` and to `J₁` for `s ≥ b`. Let the one-periodic orbits of `H₀` in `Q` be
isolated at `t = 0` among those in `Q`, as they are when they are nondegenerate
(`forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq`), and similarly for `H₁`. Let
`e : M → F` be a continuous map into a uniform space.

Let `u_k : ℝ × ℝ → M` be `C¹` solutions of the Floer equation
`∂ₛu + J(s, t, u) (∂ₜu - X_{G(s, t)}(u)) = 0`, of period one in `t`, with values in `Q`, whose loops
converge pointwise to `x₀` as `s → -∞` and to `x₁` as `s → ∞`. Then there are a subsequence `φ`, a
number `ℓ`, a distinguished level `j₀ ≤ ℓ`, shifts `τ 0, …, τ ℓ`, maps `g 0, …, g ℓ` and loops
`x₀ = y 0, y 1, …, y (ℓ + 1) = x₁` in `Q`, such that:

* `y 0, …, y j₀` are one-periodic orbits of `H₀`, and `y (j₀ + 1), …, y (ℓ + 1)` of `H₁`;
* the translates `(s, t) ↦ u_{φ n} (s + τ j n, t)` converge to `g j`, locally uniformly after `e`,
  pointwise in `M` and in `C¹` in the charts at points of `Q`; the shift `τ j₀` is `0`, and
  `τ (j + 1) n - τ j n → ∞`;
* each `g j` is smooth, of period one in `t` and with values in `Q`, and its loops converge to `y j`
  as `s → -∞` and to `y (j + 1)` as `s → ∞`;
* for `j < j₀` the map `g j` is a Floer cylinder of `(H₀, J₀)`, along which the action
  `A_{H₀}(x) = -∫_x α - ∫₀¹ H₀(t, x(t)) dt` drops strictly, by the energy of `g j`; similarly for
  `j > j₀` and `(H₁, J₁)`;
* the map `g j₀` solves the Floer equation of `(G, J)`, so it is a continuation cylinder, and its
  energy is `A_{H₀}(y j₀) - A_{H₁}(y (j₀ + 1)) - ∫ ∂ₛG`, for the integral over `[a, b] × [0, 1]`
  along `g j₀`.

The loops `x₀` and `x₁` may agree, and no bound on the energies of the `u_k` is assumed. -/
theorem exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_ends_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val) (hQ : IsCompact Q)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry G)) {H₀ H₁ : ℝ → M → ℝ}
    {a b : ℝ} (hG₀ : ∀ s ≤ a, ∀ t, G (s, t) = H₀ t) (hG₁ : ∀ s ≥ b, ∀ t, G (s, t) = H₁ t)
    (hiso₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      (∀ t, x t ∈ Q) → ∀ᶠ p in 𝓝 (x 0),
        ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
          (∀ t, x' t ∈ Q) → x' 0 = p → x' = x)
    (hiso₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      (∀ t, x t ∈ Q) → ∀ᶠ p in 𝓝 (x 0),
        ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
          (∀ t, x' t ∈ Q) → x' 0 = p → x' = x)
    (hJ : ∀ β, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I β J)
      (univ ×ˢ (extChartAt I β).target))
    {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ₀ : ∀ s ≤ a, ∀ t, J (s, t) = J₀ t) (hJ₁ : ∀ s ≥ b, ∀ t, J (s, t) = J₁ t)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {F : Type*} [UniformSpace F]
    {e : M → F} (he : Continuous e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t)) (huQ : ∀ k z, u k z ∈ Q)
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) G (u k) z).toLinearMap) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ k t, Tendsto (fun s ↦ u k (s, t)) atBot (𝓝 (x₀ t)))
    (hx₁ : ∀ k t, Tendsto (fun s ↦ u k (s, t)) atTop (𝓝 (x₁ t))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ j₀ : Fin (ℓ + 1), ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → M, ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧ (∀ i t, y i t ∈ Q) ∧
      (∀ i ≤ j₀.castSucc, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1) ∧
      (∀ i > j₀.castSucc, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1) ∧
      (∀ j, TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (τ j n, 0))) (e ∘ g j)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (τ j n, 0))) atTop (𝓝 (g j z))) ∧
        ∀ x ∈ Q, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I x ∘ fun z ↦ u (φ n) (z + (τ j n, 0))))
          (fderiv ℝ (extChartAt I x ∘ g j)) atTop (g j ⁻¹' (extChartAt I x).source)) ∧
      (∀ n, τ j₀ n = 0) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (g j) ∧ (∀ s t, g j (s, t + 1) = g j (s, t)) ∧
        ∀ z, g j z ∈ Q) ∧
      (∀ j t, Tendsto (g j) (atBot ×ˢ 𝓝 t) (𝓝 (y j.castSucc t)) ∧
        Tendsto (g j) (atTop ×ˢ 𝓝 t) (𝓝 (y j.succ t))) ∧
      (∀ j < j₀, (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀ z.2 (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (g j) z).toLinearMap) ∧
        -pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₀ t (y j.succ t) <
          -pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₀ t (y j.castSucc t) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₀ w.2) (g j) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₀ t (y j.castSucc t)) -
              (-pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₀ t (y j.succ t)))) ∧
      ((∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (g j₀ z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) G (g j₀) z).toLinearMap) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) G (g j₀) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j₀.castSucc) 0 1 - ∫ t in 0..1, H₀ t (y j₀.castSucc t)) -
              (-pathIntegral α.val (y j₀.succ) 0 1 - ∫ t in 0..1, H₁ t (y j₀.succ t)) -
              ∫ z in Icc a b ×ˢ Icc 0 1,
                fderiv ℝ (fun w ↦ G w (g j₀ z)) z stdComplexLineReal)) ∧
      ∀ j > j₀, (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₁ z.2 (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (g j) z).toLinearMap) ∧
        -pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₁ t (y j.succ t) <
          -pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₁ t (y j.castSucc t) ∧
        ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (g j) z) =
          ENNReal.ofReal
            ((-pathIntegral α.val (y j.castSucc) 0 1 - ∫ t in 0..1, H₁ t (y j.castSucc t)) -
              (-pathIntegral α.val (y j.succ) 0 1 - ∫ t in 0..1, H₁ t (y j.succ t))) := by
  obtain ⟨r, h, ⟨hGb, hJb⟩, hGt, hJt'⟩ :=
    hω.exists_isFloerHomotopy hG hG₀ hG₁ hJ hJ₀ hJ₁ hJt
  have hcont := h.continuous_shiftedAction (Q := Q) hα hQ
  let v (k : ℕ) : shiftedCylinderSpace ω r G J Q :=
    ⟨(0, ⟨u k, (hu k).continuous⟩), mem_shiftedCylinderSpace.2
      (h.isShiftedFloerCylinder_zero (hu k) (hper k) (huQ k) (hfl k))⟩
  obtain ⟨φ, hφ, ℓ, j₀, τ, g, y, ⟨hy0, hyl⟩, hy, ⟨hle, hgt⟩, ⟨hgle, hg0, hggt⟩, hconv, hτ, hdiv,
    hg, hlt⟩ := h.exists_subseq_brokenOrbit hα hQ (by
      rintro σ (rfl | rfl)
      · simpa only [hGb] using hiso₀
      · simpa only [hGt] using hiso₁) (v := v) (fun _ ↦ rfl) hx₀ hx₁
  refine ⟨φ, hφ, ℓ, j₀, τ, fun j ↦ (g j).val.2, fun i t ↦ (y i).val.2 (0, t), funext hy0,
    funext hyl, fun i t ↦ (isShiftedFloerCylinder_val (y i)).mem _, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun j ↦ h.tendsto_translates hα hQ he (hconv j), hτ, hdiv,
    fun j ↦ ⟨(isShiftedFloerCylinder_val (g j)).contMDiff,
      (isShiftedFloerCylinder_val (g j)).apply_add_one, (isShiftedFloerCylinder_val (g j)).mem⟩,
    fun j t ↦ ⟨tendsto_of_tendsto_shiftedCylinderFlow (Flow.mem_unstableSet.1 (hg j).1) t,
      tendsto_of_tendsto_shiftedCylinderFlow (Flow.mem_stableSet.1 (hg j).2) t⟩,
    fun j hj ↦ h.level_of_end hα hcont (.inl rfl) (hgle j hj)
      (hle _ (Fin.castSucc_le_castSucc_iff.2 hj.le)) (hle _ (Fin.succ_le_castSucc_iff.2 hj))
      (hg j) (hlt j hj.ne) hGb hJb, ⟨?_, ?_⟩,
    fun j hj ↦ h.level_of_end hα hcont (.inr rfl) (hggt j hj)
      (hgt _ (Fin.castSucc_lt_castSucc_iff.2 hj))
      (hgt _ ((Fin.castSucc_lt_castSucc_iff.2 hj).trans j.castSucc_lt_succ))
      (hg j) (hlt j hj.ne') hGt hJt'⟩
  · simpa only [hle i hi, hGb] using mem_periodicSolutions_of_shiftedCylinderFlow_eq (hy i)
  · simpa only [hgt i hi, hGt] using mem_periodicSolutions_of_shiftedCylinderFlow_eq (hy i)
  · simpa only [hg0, shiftPoint_zero] using (isShiftedFloerCylinder_val (g j₀)).isComplexLinearMap
  · have hE := h.lintegral_of_fst_eq_zero hα hG₀ hG₁ (g j₀) hg0
      ((hcont.tendsto _).comp (Flow.mem_unstableSet.1 (hg j₀).1))
      ((hcont.tendsto _).comp (Flow.mem_stableSet.1 (hg j₀).2))
    simpa only [shiftedAction_def, hle _ le_rfl, hgt _ j₀.castSucc_lt_succ, hGb, hGt] using hE

end TauCeti.SmoothTwoForm.IsNondegenerate
