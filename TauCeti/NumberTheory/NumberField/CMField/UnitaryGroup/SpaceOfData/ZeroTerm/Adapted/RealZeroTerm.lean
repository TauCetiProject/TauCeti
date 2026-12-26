/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.MixedModel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier
import TauCeti.Analysis.HeisenbergModel.Fock.PrescribedSlices

/-!
# Real zero terms of splittings adapted at `1`

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, adapted at
the point `1` to some `t` (`TauCeti.IsotropicSplitting.IsAdapted`). For a nonzero form `θ` on
`𝒮(V)` invariant under the rational vectors, a theta functional `θ₀` of `V₀` and a right-invariant
probability measure `μ` on `𝔸^p / E^p`, the slices of `D` have the mixed law and are nonzero at
`0`. The **real zero term** of `D` (`TauCeti.IsotropicSplitting.IsAdapted.realZeroTerm`) is the
value at `0` in their real mixed model (`TauCeti.IsotropicSplitting.IsAdapted.mixedModel`): a
continuous linear map from the Fock space of the real coordinates of `V` to that of `V₀`. On real
insertions `v ⊗ f` the zero term `ev` of `D` is `ev(v ⊗ f) = v[0] ⊗ ev(pr_∞ f)`, with `v[0]` the
real zero term of `v` and `pr_∞` the real projection (`TauCeti.WeilData.projReal`).

The splittings of spaces of maps out of and into a base-adapted space are adapted at `1`, so this
gives the real zero terms `TauCeti.IsotropicSplitting.realZeroTerm` and
`TauCeti.IsotropicSplitting.realTargetZeroTerm`.

## Main results

* `TauCeti.IsotropicSplitting.IsAdapted.zeroTerm_realIntegrated`: the zero term `ev` on a real
  insertion is `ev(v ⊗ f) = v[0] ⊗ ev(pr_∞ f)`.
* `TauCeti.IsotropicSplitting.IsAdapted.realZeroTerm_apply_eq_smul`: operators acting on real
  insertions through the Fock vector and intertwined by the zero term up to `c` are intertwined
  by the real zero term up to `c`.
* `TauCeti.IsotropicSplitting.IsAdapted.realZeroTerm_vacuum`: the real zero term fixes the vacuum.
* `TauCeti.IsotropicSplitting.IsAdapted.hasFiniteMoments_realZeroTerm`: it keeps finite moments.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_hasFiniteMoments_realZeroTerm_eq`: every Fock
  vector of finite moments is the real zero term of one.

## References

The real zero term is `New.Exchange.realSlice D T 0` in
`src/New/Determinant/Exchange/RemovingPlanes.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean), and `realTargetZeroTerm` in
`grh/src/Lib/Weil/MixedModel/TargetZeroTerm.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC). Both are stated there for one splitting of a space of
maps; here they are one construction for any splitting adapted at `1`.
-/

public section

noncomputable section

open MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {D : IsotropicSplitting V.gram V₀.gram p}
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
  (hg : D.IsAdapted 1 t)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} (hθ : IsLatticeInvariant V.rationalVectors θ) (h_ne : θ ≠ 0)
  {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

/-- The **real zero term** of a splitting `D` adapted at `1`: the value at `0` in the real mixed
model of the slices of `D`, for a nonzero form `θ` invariant under the rational vectors (so that
the zero term is nonzero), the theta functional `θ₀` of the core and the slices taken against the
right-invariant probability measure `μ`. -/
def IsAdapted.realZeroTerm :
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀) :=
  (hg.mixedModel W h₄ h₇ (D.isMixedLaw_slice W μ hθ hθ₀)
    (D.slice_zero_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne)).slice 0

/-- The real zero term is the value at `0` in the real mixed model of the slices. -/
theorem IsAdapted.realZeroTerm_def :
    hg.realZeroTerm W h₄ h₇ μ hθ h_ne hθ₀ =
      (hg.mixedModel W h₄ h₇ (D.isMixedLaw_slice W μ hθ hθ₀)
        (D.slice_zero_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne)).slice 0 :=
  (rfl)

/-- **The real zero term keeps finite moments**: the real zero term of a Fock vector with finite
moments has finite moments. -/
theorem IsAdapted.hasFiniteMoments_realZeroTerm
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)} (hv : Fock.HasFiniteMoments v) :
    Fock.HasFiniteMoments (hg.realZeroTerm W h₄ h₇ μ hθ h_ne hθ₀ v) := by
  rw [IsAdapted.realZeroTerm_def]
  exact Fock.MixedModel.hasFiniteMoments_slice _ 0 hv

/-- **The zero term on real insertions**: the zero term `ev` of `D` satisfies
`ev(v ⊗ f) = v[0] ⊗ ev(pr_∞ f)`, where `v[0]` is the real zero term of `v` and `pr_∞` is the real
projection `W.projReal`. -/
theorem IsAdapted.zeroTerm_realIntegrated
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.realIntegrated s v f) =
      W.realIntegrated s₀ (hg.realZeroTerm W h₄ h₇ μ hθ h_ne hθ₀ v)
        (D.zeroTerm W μ θ θ₀ (W.projReal s f)) := by
  rw [← slice_zero, IsAdapted.realZeroTerm_def]
  exact hg.apply_zero_realIntegrated W h₄ h₇ _ _ v f

/-- **Intertwining through the real zero term.** Let `A`, `B` be operators on the Fock spaces of
`V` and `V₀`, and `P`, `Q` operators on `𝒮(V)` and `𝒮(V₀)` that act on real insertions through
the Fock vector: `P(v ⊗ f) = A v ⊗ f` and `Q(v ⊗ f) = B v ⊗ f`. If the zero term `ev` of `D`
satisfies `ev ∘ P = c • Q ∘ ev`, then the real zero term satisfies `(A v)[0] = c • B (v[0])`. -/
theorem IsAdapted.realZeroTerm_apply_eq_smul
    {A : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)}
    {B : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀) →L[ℂ]
      Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀)}
    {P : W.spaceOfData s →ₗ[ℂ] W.spaceOfData s} {Q : W.spaceOfData s₀ →ₗ[ℂ] W.spaceOfData s₀}
    (c : ℂ) (hP : ∀ v f, P (W.realIntegrated s v f) = W.realIntegrated s (A v) f)
    (hQ : ∀ v f, Q (W.realIntegrated s₀ v f) = W.realIntegrated s₀ (B v) f)
    (hPQ : ∀ f, D.zeroTerm W μ θ θ₀ (P f) = c • Q (D.zeroTerm W μ θ θ₀ f))
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    hg.realZeroTerm W h₄ h₇ μ hθ h_ne hθ₀ (A v) =
      c • B (hg.realZeroTerm W h₄ h₇ μ hθ h_ne hθ₀ v) := by
  -- Both sides, inserted against `ev(pr_∞ vac)`, are `ev(P(v ⊗ vac))`; such insertions determine
  -- the Fock vector.
  refine hg.eq_of_realIntegrated_apply_zero_dataWeilRep_projReal W h₄ h₇
    (D.isMixedLaw_slice W μ hθ hθ₀) (D.slice_zero_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne) ?_
  rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, slice_zero,
    ← hg.zeroTerm_realIntegrated W h₄ h₇ μ hθ h_ne hθ₀, ← hP, hPQ,
    hg.zeroTerm_realIntegrated W h₄ h₇ μ hθ h_ne hθ₀, hQ, map_smul, _root_.smul_apply]

/-- **The real zero term fixes the vacuum.** -/
@[simp]
theorem IsAdapted.realZeroTerm_vacuum :
    hg.realZeroTerm W h₄ h₇ μ hθ h_ne hθ₀ ReproducingModel.vacuum = ReproducingModel.vacuum := by
  rw [IsAdapted.realZeroTerm_def, Fock.MixedModel.slice_vacuum, dotProduct_zero, neg_zero,
    Complex.exp_zero, one_smul]

/-- **Real zero terms are onto on vectors of finite moments**: every Fock vector of finite
moments of `V₀` is the real zero term of a Fock vector of finite moments of `V`. -/
theorem IsAdapted.exists_hasFiniteMoments_realZeroTerm_eq
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₀)} (hv : Fock.HasFiniteMoments v) :
    ∃ w, Fock.HasFiniteMoments w ∧ hg.realZeroTerm W h₄ h₇ μ hθ h_ne hθ₀ w = v := by
  rw [IsAdapted.realZeroTerm_def]
  exact Fock.MixedModel.exists_hasFiniteMoments_slice_eq_of_hasFiniteMoments _ 0 hv

end IsotropicSplitting

end TauCeti
