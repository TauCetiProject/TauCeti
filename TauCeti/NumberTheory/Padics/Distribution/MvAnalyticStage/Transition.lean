/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage
public import TauCeti.NumberTheory.Padics.Distribution.PolydiscStage.Reexpand

/-!
# Transitions between the analytic stages of `ℤ_pⁿ`

A function analytic on the polydisc `a + pʰℤ_pᶥ` is again analytic on each of the smaller
polydiscs `a' + p^(h+1)ℤ_pᶥ` it contains. In the polydisc coordinates the passage is affine,
coordinate by coordinate: `wᵢ = bᵢ + p vᵢ` with `bᵢ = ⌊a'ᵢ.val / pʰ⌋`. Substituting it into the
power series `∑ₙ wⁿ • c(a, n)` and collecting the monomials `vʲ` re-expands the series around the
smaller polydisc, by the pullback `TauCeti.polydiscReexpand` of polydisc stages along affine chart
maps. This file builds from it the transitions `LA_h(ℤ_pᶥ, E) → LA_{h+1}(ℤ_pᶥ, E)` between the
analytic stages `TauCeti.MvAnalyticStage`. They are the several-variable counterparts of
`TauCeti.AnalyticStage.transition`, and make the stages a directed system whose direct limit is
the space of locally analytic functions on `ℤ_pᶥ`.

* `TauCeti.MvAnalyticStage.transition` is the pullback along the inclusion of the polydiscs of
  level `h + 1` into those of level `h`, and `TauCeti.MvAnalyticStage.transitionLE` is the
  composite `ContinuousLinearMap.natLERec` of adjacent transitions. They preserve the evaluated
  function (`eval_transition`, `eval_transitionLE`), do not increase norms, and are injective when
  multiplication by `p` on `E` is.

## Main definitions

* `TauCeti.MvAnalyticStage.transition`, `TauCeti.MvAnalyticStage.transitionLE`: the transitions
  between the analytic stages of `ℤ_pᶥ`.

## Main results

* `TauCeti.MvAnalyticStage.norm_transitionLE_eq_of_norm_le_norm_eval`: transitions preserve
  the Gauss norm when evaluation attains it.
* `TauCeti.MvAnalyticStage.eval_transitionLE`: transitions preserve the evaluated function.
* `TauCeti.MvAnalyticStage.transitionLE_injective`: transitions are injective for `p`-regular
  coefficients.
* `TauCeti.MvAnalyticStage.instDirectedSystemTransitionLE`: the stages form a directed system.

## References

* G. Dospinescu, V. Paškūnas, B. Schraen, *Infinitesimal characters in arithmetic families*,
  arXiv:2012.01041 (2020), §7, proof of Theorem 7.4.
* P. Schneider, *p-Adic Lie Groups*, Grundlehren der mathematischen Wissenschaften 344,
  Springer, 2011, §§5–6.
-/

public section

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

/-! ### Transitions between the analytic stages of `ℤ_pⁿ` -/

namespace MvAnalyticStage

variable {ι : Type*} [Fintype ι] {h : ℕ}
  {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- The transition `LA_h(ℤ_pᶥ, E) → LA_{h+1}(ℤ_pᶥ, E)`. The polydisc of `a' ∈ (ZMod (p^(h+1)))ᶥ`
lies in the polydisc of its reduction `a` modulo `pʰ`, and on it the coordinates are related by
`wᵢ = bᵢ + p vᵢ`, where `bᵢ = ⌊a'ᵢ.val / pʰ⌋`. The transition re-expands `∑ₙ wⁿ • c(a, n)` in the
monomials `vʲ`. -/
noncomputable def transition : MvAnalyticStage p ι h E →L[S] MvAnalyticStage p ι (h + 1) E :=
  polydiscReexpand S (fun a' i ↦ ((a' i).val : ZMod (p ^ h)))
    (fun a' i ↦ (((a' i).val / p ^ h : ℕ) : ℤ_[p])) fun _ _ ↦ (p : ℤ_[p])

/-- The re-expansion formula for the transition: on the polydisc of `a'`, the transition
re-expands the coefficients on the polydisc of level `h` containing it along
`⌊a'.val / pʰ⌋ + p v`. -/
theorem transition_apply (c : MvAnalyticStage p ι h E) (a' : ι → ZMod (p ^ (h + 1)))
    (j : ι → ℕ) :
    transition S c (a', j) =
      reexpand (fun i ↦ (((a' i).val / p ^ h : ℕ) : ℤ_[p])) (fun _ ↦ (p : ℤ_[p]))
        (fun n ↦ c (fun i ↦ ((a' i).val : ZMod (p ^ h)), n)) j := by
  rw [transition, polydiscReexpand_apply]

/-- The underlying vector of `transition S c` does not depend on the auxiliary scalar ring `S`. -/
theorem transition_eq_transition_padicInt (c : MvAnalyticStage p ι h E) :
    transition S c = transition ℤ_[p] c := by
  ext ⟨a', j⟩
  rw [transition_apply, transition_apply]

/-- The transition does not increase norms. -/
theorem norm_transition_le (c : MvAnalyticStage p ι h E) : ‖transition S c‖ ≤ ‖c‖ :=
  norm_polydiscReexpand_le S _ _ _ c

/-- The transition is compatible with evaluation: a coefficient vector and its re-expansion on
the smaller polydiscs define the same function. -/
@[simp]
theorem eval_transition (c : MvAnalyticStage p ι h E) : eval S (transition S c) = eval S c := by
  ext z
  obtain ⟨a', v, rfl⟩ : ∃ (a' : ι → ZMod (p ^ (h + 1))) (v : ι → ℤ_[p]),
      z = fun i ↦ ((a' i).val : ℤ_[p]) + (p : ℤ_[p]) ^ (h + 1) * v i :=
    ⟨_, _, funext fun i ↦
      (PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm (h + 1) (z i)).symm⟩
  -- The point `a' + p^(h+1) v` is `a + pʰ (b + p v)` in the polydisc of level `h` containing it.
  have hz : (fun i ↦ ((a' i).val : ℤ_[p]) + (p : ℤ_[p]) ^ (h + 1) * v i) =
      fun i ↦ (((a' i).val : ZMod (p ^ h)).val : ℤ_[p]) +
        (p : ℤ_[p]) ^ h * ((((a' i).val / p ^ h : ℕ) : ℤ_[p]) + p * v i) := by
    funext i
    rw [PadicInt.natCast_eq_natCast_val_add_mul h (a' i).val]
    ring
  rw [eval_natCast_val_add_mul, transition, polydiscEval_polydiscReexpand, hz,
    eval_natCast_val_add_mul]

/-- Evaluation after the transition is evaluation, as an identity of continuous linear maps. -/
@[simp]
theorem eval_comp_transition :
    (eval (p := p) (ι := ι) (h := h + 1) (E := E) S).comp (transition S) = eval S :=
  ContinuousLinearMap.ext (eval_transition S)

/-- Raising the level is injective if multiplication by `p` on the coefficient module is
injective. -/
theorem transition_injective (hpE : IsSMulRegular E (p : ℤ_[p])) :
    Function.Injective (transition (p := p) (ι := ι) (h := h) (E := E) S) := fun c d hcd ↦
  eval_injective S hpE (by rw [← eval_transition S c, hcd, eval_transition])

variable {k l : ℕ}

/-- Re-expansion from level `h` to level `k`, the composite `ContinuousLinearMap.natLERec` of the
adjacent transitions. -/
noncomputable def transitionLE (hhk : h ≤ k) :
    MvAnalyticStage p ι h E →L[S] MvAnalyticStage p ι k E :=
  ContinuousLinearMap.natLERec (F := fun n ↦ MvAnalyticStage p ι n E) (fun _ ↦ transition S) h k
    hhk

/-- Re-expansion from level `h` to level `k` is the composite `ContinuousLinearMap.natLERec` of
the adjacent transitions. -/
theorem transitionLE_def (hhk : h ≤ k) :
    transitionLE (p := p) (ι := ι) (E := E) S hhk =
      ContinuousLinearMap.natLERec (F := fun n ↦ MvAnalyticStage p ι n E) (fun _ ↦ transition S) h k
        hhk :=
  (rfl)

/-- Re-expansion from a level to itself is the identity. -/
@[simp]
theorem transitionLE_self :
    transitionLE (p := p) (ι := ι) (E := E) S (le_refl h) = ContinuousLinearMap.id S _ :=
  ContinuousLinearMap.natLERec_self _ _ _

/-- Re-expansion to the next target level appends one adjacent transition. -/
theorem transitionLE_succ (hhk : h ≤ k) :
    transitionLE (p := p) (ι := ι) (E := E) S (Nat.le_succ_of_le hhk) =
      (transition S).comp (transitionLE S hhk) :=
  ContinuousLinearMap.natLERec_succ _ hhk _

/-- Re-expansion to the adjacent level is the transition. -/
@[simp]
theorem transitionLE_succ_self :
    transitionLE (p := p) (ι := ι) (E := E) S (Nat.le_succ h) = transition S :=
  ContinuousLinearMap.natLERec_self_succ _ _ _

/-- Appending an adjacent transition is re-expansion to the next target level. -/
@[simp]
theorem transition_comp_transitionLE (hhk : h ≤ k) :
    (transition (p := p) (ι := ι) (E := E) S).comp (transitionLE S hhk) =
      transitionLE S (Nat.le_succ_of_le hhk) :=
  (transitionLE_succ S hhk).symm

/-- Applying an adjacent transition after re-expansion raises the target level by one. -/
@[simp]
theorem transition_transitionLE (hhk : h ≤ k) (c : MvAnalyticStage p ι h E) :
    transition S (transitionLE S hhk c) = transitionLE S (Nat.le_succ_of_le hhk) c := by
  rw [transitionLE_succ, ContinuousLinearMap.comp_apply]

/-- Re-expansion through an intermediate level equals re-expansion to the final level. -/
@[simp]
theorem transitionLE_comp (hhk : h ≤ k) (hkl : k ≤ l) :
    (transitionLE (p := p) (ι := ι) (E := E) S hkl).comp (transitionLE S hhk) =
      transitionLE S (hhk.trans hkl) :=
  ContinuousLinearMap.natLERec_comp _ hhk hkl

/-- Applying two successive re-expansions is the re-expansion across the combined levels. -/
@[simp]
theorem transitionLE_transitionLE (hhk : h ≤ k) (hkl : k ≤ l) (c : MvAnalyticStage p ι h E) :
    transitionLE S hkl (transitionLE S hhk c) = transitionLE S (hhk.trans hkl) c :=
  ContinuousLinearMap.natLERec_natLERec (fun n ↦ transition (h := n) S) hhk hkl c

/-- Re-expansion after an adjacent transition starts one level earlier. -/
@[simp]
theorem transitionLE_comp_transition (hkl : h + 1 ≤ k) :
    (transitionLE (p := p) (ι := ι) (E := E) S hkl).comp (transition S) =
      transitionLE S ((Nat.le_succ h).trans hkl) := by
  simpa only [transitionLE_succ_self] using
    transitionLE_comp (p := p) (ι := ι) (E := E) S (Nat.le_succ h) hkl

/-- Applying re-expansion after an adjacent transition starts one level earlier. -/
@[simp]
theorem transitionLE_transition (hkl : h + 1 ≤ k) (c : MvAnalyticStage p ι h E) :
    transitionLE S hkl (transition S c) = transitionLE S ((Nat.le_succ h).trans hkl) c := by
  rw [← transitionLE_comp_transition S hkl, ContinuousLinearMap.comp_apply]

/-- Two adjacent transitions compose to re-expansion across two levels. -/
@[simp]
theorem transition_comp_transition :
    (transition (p := p) (ι := ι) (h := h + 1) (E := E) S).comp (transition S) =
      transitionLE S (Nat.le_add_right h 2) := by
  simpa only [transitionLE_succ_self] using
    transitionLE_comp_transition (p := p) (ι := ι) (E := E) S (Nat.le_succ (h + 1))

/-- Two adjacent transitions re-expand a coefficient vector across two levels. -/
@[simp]
theorem transition_transition (c : MvAnalyticStage p ι h E) :
    transition S (transition S c) = transitionLE S (Nat.le_add_right h 2) c := by
  rw [← transition_comp_transition S, ContinuousLinearMap.comp_apply]

/-- The analytic stages of `ℤ_pᶥ` form a directed system under re-expansion. -/
instance instDirectedSystemTransitionLE :
    DirectedSystem (fun h ↦ MvAnalyticStage p ι h E)
      (fun {_ _} hhk ↦ transitionLE (p := p) (ι := ι) (E := E) S hhk) :=
  ContinuousLinearMap.natLERec.directedSystem (F := fun n ↦ MvAnalyticStage p ι n E)
    (fun n ↦ transition (h := n) S)

/-- Re-expansion between any two levels does not increase the Gauss norm. -/
theorem norm_transitionLE_le (hhk : h ≤ k) (c : MvAnalyticStage p ι h E) :
    ‖transitionLE S hhk c‖ ≤ ‖c‖ :=
  ContinuousLinearMap.norm_natLERec_apply_le (F := fun n ↦ MvAnalyticStage p ι n E)
    (f := fun n ↦ transition (h := n) S) (fun _ ↦ norm_transition_le S) hhk c

/-- Re-expansion between any two levels preserves the evaluated function. -/
@[simp]
theorem eval_transitionLE (hhk : h ≤ k) (c : MvAnalyticStage p ι h E) :
    eval S (transitionLE S hhk c) = eval S c :=
  ContinuousLinearMap.apply_natLERec_eq (fun n ↦ transition (h := n) S) (fun n ↦ eval (h := n) S)
    (fun _ ↦ eval_transition S) hhk c

/-- Re-expansion preserves the Gauss norm if the norm is attained at a point. -/
theorem norm_transitionLE_eq_of_norm_le_norm_eval (hhk : h ≤ k)
    {c : MvAnalyticStage p ι h E} {z : ι → ℤ_[p]} (hz : ‖c‖ ≤ ‖eval S c z‖) :
    ‖transitionLE S hhk c‖ = ‖c‖ := by
  refine le_antisymm (norm_transitionLE_le S hhk c) ?_
  calc
    ‖c‖ ≤ ‖eval S c‖ := hz.trans ((eval S c).norm_coe_le_norm z)
    _ = ‖eval S (transitionLE S hhk c)‖ := by rw [eval_transitionLE]
    _ ≤ ‖transitionLE S hhk c‖ := norm_eval_le S _

/-- Evaluation after re-expansion between two levels is evaluation, as an identity of continuous
linear maps. -/
@[simp]
theorem eval_comp_transitionLE (hhk : h ≤ k) :
    (eval (p := p) (ι := ι) (h := k) (E := E) S).comp (transitionLE S hhk) = eval S :=
  ContinuousLinearMap.ext (eval_transitionLE S hhk)

/-- Re-expansion between any two levels is injective if multiplication by `p` on the coefficient
module is injective. -/
theorem transitionLE_injective (hpE : IsSMulRegular E (p : ℤ_[p])) (hhk : h ≤ k) :
    Function.Injective (transitionLE (p := p) (ι := ι) (E := E) S hhk) :=
  ContinuousLinearMap.natLERec_injective (f := fun n ↦ transition (h := n) S)
    (fun _ ↦ transition_injective S hpE) hhk

end MvAnalyticStage

end TauCeti
