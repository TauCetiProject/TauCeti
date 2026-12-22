/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.Transition

/-!
# Locally analytic functions on `ℤ_pⁿ`

A function on `ℤ_pᶥ` is locally analytic when it is analytic on each polydisc `a + pʰℤ_pᶥ` of some
level `h`, that is, when it is the evaluation of a coefficient vector of some analytic stage
`LA_h(ℤ_pᶥ, E) = TauCeti.MvAnalyticStage p ι h E`. A vector of level `h` and its re-expansion
`TauCeti.MvAnalyticStage.transitionLE` on the smaller polydiscs of a higher level define the same
function, so the space of locally analytic functions is the direct limit of the stages along
re-expansion:

`LA(ℤ_pᶥ, E) = lim→ LA_h(ℤ_pᶥ, E)`.

`TauCeti.MvLocallyAnalytic p ι S E` is Mathlib's `Module.DirectLimit` of the stages. Its canonical
maps `ofStage S h` identify a vector with each of its re-expansions, every element has a stage
representative of arbitrarily large level (`exists_ofStage_ge`), and compatible linear maps out of
the stages extend uniquely (`lift_ofStage`, together with Mathlib's
`Module.DirectLimit.hom_ext`). Evaluation descends to a linear map into `C(ℤ_pᶥ, E)` whose range is
the union of the stage evaluation images (`range_eval`).

When multiplication by `p` on `E` is injective, for instance for a Banach space over `ℚ_p`, each
stage embeds in the direct limit (`ofStage_injective`) and evaluation is injective
(`eval_injective`): a locally analytic function is then determined by its values. The carrier
also makes sense for torsion coefficients, where distinct vectors can have equal re-expansions.

No topology is put on the direct limit here. For one variable this is
`TauCeti.LocallyAnalytic`.

## Main definitions

* `TauCeti.MvLocallyAnalytic p ι S E`: the direct limit of the analytic stages of `ℤ_pᶥ`.
* `TauCeti.MvLocallyAnalytic.ofStage`: the canonical map from a stage.
* `TauCeti.MvLocallyAnalytic.eval`: evaluation `LA(ℤ_pᶥ, E) →ₗ[S] C(ℤ_pᶥ, E)`.

## Main results

* `TauCeti.MvLocallyAnalytic.exists_ofStage_ge`: every element comes from a stage of any large
  enough level.
* `TauCeti.MvLocallyAnalytic.eval_injective`: evaluation is injective for `p`-regular
  coefficients.
* `TauCeti.MvLocallyAnalytic.range_eval`: the evaluated functions are those analytic on the
  polydiscs of some level.

## References

* G. Dospinescu, V. Paškūnas, B. Schraen, *Infinitesimal characters in arithmetic families*,
  arXiv:2012.01041 (2020), §7.
* P. Schneider, *p-Adic Lie Groups*, Grundlehren der mathematischen Wissenschaften 344,
  Springer, 2011, §§5–6.
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
  [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E]

variable (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E]
  [SMulCommClass ℤ_[p] S E]

variable (p ι) in
/-- The space `LA(ℤ_pᶥ, E)` of locally analytic functions on `ℤ_pᶥ`, as the algebraic direct limit
of the analytic stages `LA_h(ℤ_pᶥ, E)` under re-expansion, a module over every scalar ring `S`
acting on `E` compatibly with `ℤ_p`. -/
abbrev MvLocallyAnalytic (S E : Type*) [Semiring S] [NormedAddCommGroup E] [Module ℤ_[p] E]
    [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [Module S E]
    [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E] : Type _ :=
  Module.DirectLimit (fun h ↦ MvAnalyticStage p ι h E)
    (fun _ _ hhk ↦ (MvAnalyticStage.transitionLE S hhk).toLinearMap)

namespace MvLocallyAnalytic

/-- The canonical linear map from an analytic stage to the space of locally analytic functions. -/
noncomputable def ofStage (h : ℕ) : MvAnalyticStage p ι h E →ₗ[S] MvLocallyAnalytic p ι S E :=
  Module.DirectLimit.of S ℕ (fun h ↦ MvAnalyticStage p ι h E)
    (fun _ _ hhk ↦ (MvAnalyticStage.transitionLE S hhk).toLinearMap) h

/-- The canonical stage map agrees with Mathlib's direct-limit constructor. -/
theorem ofStage_def (h : ℕ) :
    ofStage (p := p) (ι := ι) (E := E) S h =
      Module.DirectLimit.of S ℕ (fun k ↦ MvAnalyticStage p ι k E)
        (fun _ _ hhk ↦ (MvAnalyticStage.transitionLE S hhk).toLinearMap) h := (rfl)

/-- Every locally analytic function comes from a vector of some analytic stage. -/
theorem exists_ofStage (f : MvLocallyAnalytic p ι S E) : ∃ h c, ofStage S h c = f :=
  Module.DirectLimit.exists_of f

/-- Mathlib's universal property of the direct limit, read on the named stage maps: the linear
map induced by a compatible family restricts to each member of the family. -/
@[simp]
theorem lift_ofStage {P : Type*} [AddCommMonoid P] [Module S P]
    (g : ∀ h, MvAnalyticStage p ι h E →ₗ[S] P)
    (hg : ∀ h k (hhk : h ≤ k) c, g k (MvAnalyticStage.transitionLE S hhk c) = g h c) (h : ℕ)
    (c : MvAnalyticStage p ι h E) :
    Module.DirectLimit.lift S ℕ (fun k ↦ MvAnalyticStage p ι k E)
      (fun _ _ hhk ↦ (MvAnalyticStage.transitionLE S hhk).toLinearMap) g hg (ofStage S h c) =
      g h c :=
  Module.DirectLimit.lift_of g hg c

/-- A stage vector and its re-expansion define the same locally analytic function. -/
@[simp]
theorem ofStage_transitionLE {h k : ℕ} (hhk : h ≤ k) (c : MvAnalyticStage p ι h E) :
    ofStage S k (MvAnalyticStage.transitionLE S hhk c) = ofStage S h c :=
  Module.DirectLimit.of_f

/-- Adjacent re-expansion does not change a locally analytic function. -/
@[simp]
theorem ofStage_transition {h : ℕ} (c : MvAnalyticStage p ι h E) :
    ofStage S (h + 1) (MvAnalyticStage.transition S c) = ofStage S h c := by
  simpa using ofStage_transitionLE S (Nat.le_succ h) c

/-- Every locally analytic function comes from a vector of a stage of level at least `n`. -/
theorem exists_ofStage_ge (n : ℕ) (f : MvLocallyAnalytic p ι S E) :
    ∃ h, n ≤ h ∧ ∃ c : MvAnalyticStage p ι h E, ofStage S h c = f := by
  obtain ⟨h, c, rfl⟩ := exists_ofStage S f
  exact ⟨max h n, le_max_right h n, MvAnalyticStage.transitionLE S (le_max_left h n) c,
    ofStage_transitionLE S _ c⟩

/-- With `p`-regular coefficients, each stage maps injectively into the locally analytic
functions. -/
theorem ofStage_injective (hpE : IsSMulRegular E (p : ℤ_[p])) (h : ℕ) :
    Function.Injective (ofStage (p := p) (ι := ι) (E := E) S h) := by
  intro c d hcd
  obtain ⟨k, hhk, hcd⟩ := Module.DirectLimit.exists_eq_of_of_eq hcd
  exact MvAnalyticStage.transitionLE_injective S hpE hhk hcd

/-- Evaluation of locally analytic functions: stage evaluation descends to the direct limit. -/
noncomputable def eval : MvLocallyAnalytic p ι S E →ₗ[S] C(ι → ℤ_[p], E) :=
  Module.DirectLimit.lift S ℕ _ _ (fun _ ↦ (MvAnalyticStage.eval S).toLinearMap)
    (fun _ _ hhk c ↦ MvAnalyticStage.eval_transitionLE S hhk c)

/-- Evaluation of locally analytic functions restricts to evaluation at every analytic stage. -/
@[simp]
theorem eval_ofStage (h : ℕ) (c : MvAnalyticStage p ι h E) :
    eval S (ofStage S h c) = MvAnalyticStage.eval S c :=
  Module.DirectLimit.lift_of
    (fun k ↦ (MvAnalyticStage.eval (p := p) (ι := ι) (h := k) (E := E) S).toLinearMap)
    (fun _ _ hhk c ↦ MvAnalyticStage.eval_transitionLE S hhk c) c

/-- **Injectivity of evaluation.** If multiplication by `p` on `E` is injective, a locally
analytic function on `ℤ_pᶥ` is determined by its values. -/
theorem eval_injective (hpE : IsSMulRegular E (p : ℤ_[p])) :
    Function.Injective (eval (p := p) (ι := ι) (E := E) S) :=
  Module.DirectLimit.lift_injective
    (fun h ↦ (MvAnalyticStage.eval (p := p) (ι := ι) (h := h) (E := E) S).toLinearMap)
    (fun _ _ hhk c ↦ MvAnalyticStage.eval_transitionLE S hhk c)
    (fun _ ↦ MvAnalyticStage.eval_injective S hpE)

/-- The evaluated functions are exactly the functions analytic on the polydiscs of some level:
the range of evaluation is the union of the stage evaluation images. -/
theorem range_eval :
    Set.range (eval (p := p) (ι := ι) (E := E) S) =
      ⋃ h, Set.range (MvAnalyticStage.eval (p := p) (ι := ι) (h := h) (E := E) S) := by
  ext f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨h, c, rfl⟩ := exists_ofStage S z
    exact Set.mem_iUnion.mpr ⟨h, c, (eval_ofStage S h c).symm⟩
  · intro hf
    obtain ⟨h, c, rfl⟩ := Set.mem_iUnion.mp hf
    exact ⟨ofStage S h c, eval_ofStage S h c⟩

/-- The range of evaluation is the supremum of the stage evaluation submodules. -/
theorem range_eval_eq_iSup :
    LinearMap.range (eval (p := p) (ι := ι) (E := E) S) =
      ⨆ h, LinearMap.range
        (MvAnalyticStage.eval (p := p) (ι := ι) (h := h) (E := E) S).toLinearMap := by
  have hmono : Monotone (fun h ↦ LinearMap.range
      (MvAnalyticStage.eval (p := p) (ι := ι) (h := h) (E := E) S).toLinearMap) := by
    intro h k hhk f ⟨c, hc⟩
    exact ⟨MvAnalyticStage.transitionLE S hhk c,
      (MvAnalyticStage.eval_transitionLE S hhk c).trans hc⟩
  apply SetLike.coe_injective
  rw [Submodule.coe_iSup_of_directed _ hmono.directed_le]
  simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
    range_eval (p := p) (ι := ι) (E := E) S

end MvLocallyAnalytic

end TauCeti
