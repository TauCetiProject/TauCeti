/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact.FrameStabilizer
import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.FrameStabilizer
import TauCeti.Analysis.HeisenbergModel.Fock.Tensor.Density

/-!
# Invariant functionals under a compact frame stabilizer at one place

Let `T` be a finite type of places. On the Fock space of families of `R × C` matrices indexed by
`T`, with the signs `ε i * ε' j`, an element of `U(ε)` can act on the left at a single place `τ`.
For a frame `X` whose Gram matrix for the form `diag ε` is not negative semidefinite, some
`u ∈ U(ε)` has the property that no nonzero bounded functional is invariant under the compact
stabilizer of `u X` acting at `τ` alone, if the weight at `τ` is small and `ε` has enough negative
signs.

## Main results

* `TauCeti.Fock.exists_forall_piPairWeil_mulSingle_left_apply_eq_imp_eq_zero`: the compact
  stabilizer of a moved frame, acting at one place, has no nonzero invariant functional.

## Attribution

Adapted from `New.Exchange.exists_isometry_fock_functional_eq_zero` in
`src/New/Determinant/Exchange/NegativeIndices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source works with the infinite places of a
CM field and argues on the Fock space of all places; here `T` is any finite type, and the statement
is deduced from the one for a single place.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.Fock

variable {R C T b : Type*} [Fintype R] [Fintype C] [Fintype T] [DecidableEq R] [DecidableEq C]
  [DecidableEq T] {ε : R → ℤˣ} {ε' : C → ℤˣ}

/-- Let `X` be a frame whose Gram matrix `Xᴴ diag(ε) X` is not negative semidefinite, and let the
negative signs of `ε` be at least as many as the columns of `X` and the negative columns
`ε' j = -1` together. Let `τ` be a place at which the row twist weight `γ τ` is less than the
number of positive columns. Then there is `u ∈ U(ε)` such that a bounded functional on the Fock
space of the places `T` is zero as soon as it is invariant under the left action, at the place `τ`
alone, of the compact stabilizer of `u X`. -/
theorem exists_forall_piPairWeil_mulSingle_left_apply_eq_imp_eq_zero [Fintype b]
    (γ γ' : T → ℤ) (τ : T) (hγ : γ τ < (Fintype.card {j // ε' j = 1} : ℤ)) (X : Matrix R b ℂ)
    (hX : ¬ (-(Xᴴ * signMatrix ε * X)).PosSemidef)
    (hcard : Fintype.card b + Fintype.card {j // ε' j = -1} ≤ Fintype.card {i // ε i = -1}) :
    ∃ u : unitaryGroup ε, ∀ l : FockSpace (blockSign T (pairSigns ε ε')) →L[ℂ] ℂ,
      (∀ g ∈ compactFrameStabilizer ε (((u : GL R ℂ) : Matrix R R ℂ) * X), ∀ v,
        l (piPairWeil ε ε' T γ γ' (Pi.mulSingle τ g, 1) v) = l v) → l = 0 := by
  obtain ⟨u, hu⟩ :=
    exists_forall_pairWeil_left_apply_eq_imp_eq_zero (γ τ) (γ' τ) hγ X hX hcard
  refine ⟨u, fun l hl ↦ ext_piTensor fun v ↦ ?_⟩
  -- With the factors at the other places fixed, `l` is an invariant functional of the factor at
  -- `τ`.
  have h_zero : l.comp ((piTensor (pairSigns ε ε') T).toContinuousLinearMap v τ) = 0 := by
    refine hu _ fun g hg w ↦ ?_
    have h_factor : (fun σ ↦ pairWeil ε ε' (γ σ) (γ' σ)
        ((Pi.mulSingle τ g : T → unitaryGroup ε) σ, 1) (Function.update v τ w σ)) =
        Function.update v τ (pairWeil ε ε' (γ τ) (γ' τ) (g, 1) w) := by
      funext σ
      simpa [Pi.mulSingle, Prod.mk_one_one] using Function.apply_update₂
        (fun σ (g : unitaryGroup ε) w ↦ pairWeil ε ε' (γ σ) (γ' σ) (g, 1) w) 1 v τ g w σ
    have := hl g hg (piTensor _ T (Function.update v τ w))
    rw [piPairWeil_piTensor] at this
    simpa [h_factor] using this
  simpa using DFunLike.congr_fun h_zero (v τ)

end TauCeti.Fock
