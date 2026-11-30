/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Mixed.MinMax
public import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import TauCeti.Analysis.PDE.Neumann.Multiplicity

/-!
# Zero mixed eigenvalues of the Laplacian

For the Laplacian `-Δ` with energy `a(u, v) = ⟪∇u, ∇v⟫_{L²(Ω)}`, the min–max values
`λₖ(Γ) = TauCeti.PDE.mixedEigenvalue mu Ω Γ 1 0 0 k` are nonnegative with no hypothesis on `Ω` or
`Γ` (`TauCeti.PDE.mixedEigenvalue_laplacian_nonneg`): every constant admissible in the min–max
is nonnegative (`TauCeti.PDE.nonneg_of_mem_mixedEigenvalue_laplacian_set`).

Functions of `H¹_Γ(Ω)` with vanishing weak gradient have zero energy. If they span a space of
values of dimension at least `k + 1`, that space is admissible with the constant `0`, so
`λ₀(Γ) = ⋯ = λₖ(Γ) = 0` (`TauCeti.PDE.mixedEigenvalue_laplacian_eq_zero_of_le_finrank`). On a
nonempty bounded `Ω` with `Γ = ∅` the constants are such functions, so `λ₀(∅) = 0`
(`TauCeti.PDE.mixedEigenvalue_laplacian_empty_zero`). When the zero-gradient functions of
`H¹_Γ(Ω)` have values spanning at least two dimensions, `λ₀(Γ) = λ₁(Γ) = 0`, as on
`(0, 1) ∪ (2, 3)` with `Γ = ∅` (`Examples/Analysis/PDE/Neumann/TwoIntervals.lean`). These
vanishing results use no Rellich property; among them only `λ₀(∅) = 0` needs `Ω` to be bounded and
nonempty.

Conversely, under the Rellich property, on a nonempty open set of finite measure with finitely
many connected components and for every `Γ` missing `Ω`, `λₖ(Γ) > 0` as soon as `k` is at least
the number `N` of components (`TauCeti.PDE.mixedEigenvalue_laplacian_pos_of_card_le`): the
min–max value `λₖ` is attained, and a subspace of zero energy consists of functions with vanishing
gradient, whose values span `N` dimensions (`TauCeti.W1p.finrank_map_valueL_ker_gradientL`). On a
preconnected `Ω` this gives `λ₁(Γ) > 0` (`TauCeti.PDE.mixedEigenvalue_laplacian_one_pos`). When
`H¹_∅(Ω) = H¹(Ω)`, as on a bounded Lipschitz domain, the functions with vanishing gradient are
admissible for `Γ = ∅`, and their values form the kernel of the Neumann Laplacian
(`TauCeti.PDE.finrank_ker_mixedOperator_laplacian_empty`), so `λₖ(∅) = 0` exactly for `k < N`
(`TauCeti.PDE.mixedEigenvalue_laplacian_empty_eq_zero_iff`): the eigenvalue `0` of the Neumann
Laplacian occurs `N` times in the min–max sequence.

## Main declarations

* `TauCeti.PDE.mixedEigenvalue_laplacian_eq_zero_of_le_finrank`: `λₖ(Γ) = 0` when the functions of
  some subspace of `H¹_Γ(Ω)` have vanishing gradient and values spanning at least `k + 1`
  dimensions.
* `TauCeti.PDE.mixedEigenvalue_laplacian_empty_zero`: `λ₀(∅) = 0` on a nonempty bounded `Ω`.
* `TauCeti.PDE.mixedEigenvalue_laplacian_pos_of_card_le`: under the Rellich property, `λₖ(Γ) > 0`
  when `k` is at least the number of connected components of `Ω`.
* `TauCeti.PDE.mixedEigenvalue_laplacian_one_pos`: `λ₁(Γ) > 0` on a preconnected domain.
* `TauCeti.PDE.mixedEigenvalue_laplacian_empty_eq_zero_iff`: under the Rellich property and
  `H¹_∅(Ω) = H¹(Ω)`, `λₖ(∅) = 0` if and only if `k` is less than the number of components.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}

attribute [local instance] W1pVanishingOn.instNormedAddCommGroup
  W1pVanishingOn.instInnerProductSpace

/-- **Zero mixed eigenvalues of `-Δ` from functions of vanishing gradient.** If the functions of a
subspace `W` of `H¹_Γ(Ω)` have vanishing weak gradient and their values span a subspace of `L²(Ω)`
of dimension at least `k + 1`, then `λₖ(Γ) = 0`: `W` is admissible with the constant `0`. -/
theorem mixedEigenvalue_laplacian_eq_zero_of_le_finrank {k : ℕ}
    (W : Submodule ℝ (W1pVanishingOn mu Omega 2 Γ))
    (hW : ∀ v ∈ W, W1p.gradient (v : W1p mu Omega 2) = 0)
    (hk : k + 1 ≤ Module.finrank ℝ
      (W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)).toLinearMap)) :
    mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k = 0 := by
  rw [mixedEigenvalue_def]
  refine IsLeast.csInf_eq ⟨⟨W, hk, fun v hv ↦ ?_⟩, fun _ hC ↦
    nonneg_of_mem_mixedEigenvalue_laplacian_set hC⟩
  rw [energyFormH1_one_zero_zero_eq_inner, hW v hv, inner_zero_left, zero_mul]

/-- **The least mixed eigenvalue of `-Δ` with `Γ = ∅` is `0`** (the Neumann eigenvalue where
`H¹_∅(Ω) = H¹(Ω)`). On a nonempty bounded open set, `λ₀(∅) = 0`, with no Rellich property: the
line of the constants is admissible with the constant `0`. -/
theorem mixedEigenvalue_laplacian_empty_zero
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    mixedEigenvalue mu Omega ∅ (fun _ ↦ 1) 0 0 0 = 0 := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let one : W1pVanishingOn mu Omega 2 ∅ :=
    ⟨W1p.const 1, W1p.const_mem_w1pVanishingOnSubmodule_empty (mu := mu) ENNReal.ofNat_ne_top hb 1⟩
  refine mixedEigenvalue_laplacian_eq_zero_of_le_finrank (ℝ ∙ one) (fun v hv ↦ ?_) ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp [one, W1p.gradient_const]
  · rw [Submodule.map_span, Set.image_singleton, finrank_span_singleton (by
      simpa [one] using W1p.value_const_ne_zero (mu := mu) (p := 2) hOmega one_ne_zero)]

/-- **The mixed eigenvalues of `-Δ` from the number of components on are positive.** On a
nonempty open set of finite measure with finitely many connected components and the Rellich
property, for every `Γ` missing `Ω`, `λₖ(Γ) > 0` when `k` is at least the number of components:
the functions of zero energy have vanishing gradient, and their values span at most as many
dimensions as there are components. -/
theorem mixedEigenvalue_laplacian_pos_of_card_le [Nonempty ι]
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    [Finite (ConnectedComponents (Omega : Set (EuclideanSpace ℝ ι)))] (hΓ : Disjoint Γ Omega)
    (hK : IsCompactOperator (W1p.valueL (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) {k : ℕ}
    (hk : Nat.card (ConnectedComponents (Omega : Set (EuclideanSpace ℝ ι))) ≤ k) :
    0 < mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 k := by
  refine (mixedEigenvalue_laplacian_nonneg k).lt_of_ne' fun h ↦ ?_
  obtain ⟨W, hW, hC⟩ := (isLeast_mixedEigenvalue _ isCoercive_mixedForm_laplacian_one hΓ
    (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) hK hOmega k).1
  -- A subspace on which `∫_Ω |∇v|² ≤ 0` consists of functions with vanishing gradient.
  have hle : W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2)
      (Γ := Γ)).toLinearMap ≤ (LinearMap.ker
        (W1p.gradientL : W1p mu Omega 2 →L[ℝ] _).toLinearMap).map
        (W1p.valueL : W1p mu Omega 2 →L[ℝ] _).toLinearMap := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := hC v hv
    rw [h, zero_mul, energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] at hv'
    have hg : W1p.gradient (v : W1p mu Omega 2) = 0 :=
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hv' (sq_nonneg _)))
    exact ⟨v, by simpa [W1p.gradientL_apply] using hg, by simp⟩
  have hrank := (Submodule.finrank_mono hle).trans_eq
    (W1p.finrank_map_valueL_ker_gradientL (mu := mu) (p := 2))
  omega

/-- **On a connected domain the second mixed eigenvalue of `-Δ` is positive.** On a nonempty
preconnected open set of finite measure with the Rellich property, for every `Γ` missing `Ω`,
`λ₁(Γ) > 0`. In particular, for `Γ = ∅` on a bounded `Ω`,
`λ₀(∅) = 0 < λ₁(∅)` (`TauCeti.PDE.mixedEigenvalue_laplacian_empty_zero`), so `0` occurs once in
the min–max sequence. -/
theorem mixedEigenvalue_laplacian_one_pos [Nonempty ι]
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))] (hΓ : Disjoint Γ Omega)
    (hK : IsCompactOperator (W1p.valueL (mu := mu) (Omega := Omega) (p := 2)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    0 < mixedEigenvalue mu Omega Γ (fun _ ↦ 1) 0 0 1 := by
  have : PreconnectedSpace (Omega : Set (EuclideanSpace ℝ ι)) := Subtype.preconnectedSpace hconn
  have : Nonempty (Omega : Set (EuclideanSpace ℝ ι)) := hOmega.to_subtype
  exact mixedEigenvalue_laplacian_pos_of_card_le hΓ hK hOmega
    (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩).le

/-- **The multiplicity of the Neumann eigenvalue `0` in the min–max sequence.** On a nonempty open
set of finite measure with finitely many connected components, the Rellich property and
`H¹_∅(Ω) = H¹(Ω)`, as on a nonempty bounded Lipschitz domain, `λₖ(∅) = 0` if and only if `k` is
less than the number of components. -/
theorem mixedEigenvalue_laplacian_empty_eq_zero_iff [Nonempty ι]
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    [Finite (ConnectedComponents (Omega : Set (EuclideanSpace ℝ ι)))]
    (htop : w1pVanishingOnSubmodule mu Omega 2 ∅ = ⊤)
    (hK : IsCompactOperator (W1p.valueL (mu := mu) (Omega := Omega) (p := 2)))
    (hOmega : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) (k : ℕ) :
    mixedEigenvalue mu Omega ∅ (fun _ ↦ 1) 0 0 k = 0 ↔
      k < Nat.card (ConnectedComponents (Omega : Set (EuclideanSpace ℝ ι))) := by
  refine ⟨fun h ↦ not_le.1 fun hk ↦ (mixedEigenvalue_laplacian_pos_of_card_le
    (Set.empty_disjoint _) hK hOmega hk).ne' h, fun hk ↦ ?_⟩
  -- The functions with vanishing gradient, as a subspace of `H¹_∅(Ω)`.
  let W : Submodule ℝ (W1pVanishingOn mu Omega 2 ∅) :=
    (LinearMap.ker (W1p.gradientL : W1p mu Omega 2 →L[ℝ] _).toLinearMap).comap
      (W1pVanishingOn mu Omega 2 ∅).subtype
  refine mixedEigenvalue_laplacian_eq_zero_of_le_finrank W
    (fun v hv ↦ by simpa [W, W1p.gradientL_apply] using hv) ?_
  -- Their values form the kernel of the Neumann Laplacian, of dimension the number of components.
  have hmap : W.map (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2)
      (Γ := ∅)).toLinearMap = (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu)
        (Omega := Omega) (1 : Matrix ι ι ℝ)) ∅).ker := by
    ext f
    simp only [W, mem_ker_mixedOperator_laplacian_iff (Set.empty_disjoint _), Submodule.mem_map,
      Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      W1pVanishingOn.valueL_apply, W1p.gradientL_apply, Submodule.subtype_apply]
    exact ⟨fun ⟨v, hv, hf⟩ ↦ ⟨v, hf, hv⟩, fun ⟨v, hf, hv⟩ ↦ ⟨v, hv, hf⟩⟩
  rw [hmap, finrank_ker_mixedOperator_laplacian_empty htop]
  omega

end PDE

end TauCeti
