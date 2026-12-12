/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.Faces
public import TauCeti.Analysis.Calculus.WittenLaplacian.Integration
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal

/-!
# The Witten integration map of the Euclidean quartic

Helffer and Sjöstrand compare the low-lying spectral subcomplex of the Witten Laplacian with the
Morse cochain complex through the integration map `I_t(φ)(p) = ∫_{D(p)} e^{tf} φ` over the
descending manifolds `D(p)` of the critical points, and the first thing to know about it is the
cochain identity `I_t ∘ d_t = δ ∘ I_t` with the Morse coboundary `δ`. On a coordinate plane, the
local model of a descending manifold, the identity has no boundary terms
(`TauCeti.euclideanWittenIntegral_euclideanWittenExtDeriv`). This file proves it, with its
boundary terms, for the Euclidean quartic `f = ∑ᵢ (yᵢ² - 1)² / 4` on `ℝ^ι`
(`TauCeti.quarticWellSum`), whose closed descending cells in the invariant cube `[-1, 1]^ι` are the
faces of the cube.

**The descending cells.** The critical points of the quartic are the sign vectors
`σ ∈ {-1, 0, 1}^ι`, of Morse index the number of zero coordinates of `σ`. In the cube, the points
flowing backward to `σ` form the open face through `σ`
(`TauCeti.tendsto_quarticWellSumFlow_atBot_iff`), so the closure of the descending cell of `σ`
is the closed face `σ + [-1, 1]^{σ⁻¹(0)}`
(`TauCeti.closure_setOf_tendsto_quarticWellSumFlow_atBot`).

**The integration map.** For a form `φ` on `ℝ^ι`, written in the coordinates of the exterior
basis as in `TauCeti.euclideanWittenExtDeriv`, the cochain `TauCeti.quarticWittenIntegral t φ`
sends `σ` to the integral of the `dx^{σ⁻¹(0)}`-coefficient of `e^{tf} φ` over this closed face, the
cube integral `TauCeti.euclideanWittenCubeIntegral`.

**The coboundary.** The critical points of index one less joined to `σ` by a trajectory are the
points `σ[i ↦ ±1]` with `σ i = 0` (`TauCeti.quarticDescends_update`,
`TauCeti.card_filter_update_eq_zero_add_one`, `TauCeti.exists_eq_update_of_quarticDescends`):
the centres of the codimension-one faces of the face of `σ`. The coboundary
`TauCeti.quarticCoboundary` weights `σ[i ↦ ±1]` by `±ε(i, σ⁻¹(0))`, with `ε(i, s)` the shuffle sign
`ExteriorAlgebra.basisEraseSign i s` of `dx^s = ε(i, s) dxᵢ ∧ dx^{s ∖ {i}}`. This is the
incidence of the face in the boundary of the cube with its outward-normal-first orientation, the
outward normal at `σ[i ↦ ±1]` being `±eᵢ`. It squares to zero
(`TauCeti.quarticCoboundary_comp_quarticCoboundary`): the cellular cochain complex of the cube.

**The cochain identity.** For a `C¹` form `φ`, `I_t(d_t φ) = δ (I_t φ)`
(`TauCeti.quarticWittenIntegral_euclideanWittenExtDeriv`). Since `e^{tf} d_t φ = d (e^{tf} φ)`,
this is Stokes' theorem on each closed face, in the form of the cochain identity on a coordinate
cube (`TauCeti.euclideanWittenCubeIntegral_euclideanWittenExtDeriv`).

## Main definitions

* `TauCeti.quarticWittenIntegral`: the integration map `I_t` of the Euclidean quartic.
* `TauCeti.quarticCoboundary`: the Morse coboundary of the Euclidean quartic.

## Main results

* `TauCeti.closure_setOf_tendsto_quarticWellSumFlow_atBot`: the closed descending cells are the
  faces of the cube.
* `TauCeti.quarticCoboundary_comp_quarticCoboundary`: `δ ∘ δ = 0`.
* `TauCeti.quarticWittenIntegral_euclideanWittenExtDeriv`: the cochain identity
  `I_t ∘ d_t = δ ∘ I_t`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the low-lying spectral subcomplex with the Morse complex by integration over the
  descending manifolds).
-/

public section

noncomputable section

namespace TauCeti

open Filter Function Topology
open scoped Finset

variable {ι : Type*}

/-! ### Helpers on updates of sign vectors -/

private theorem coe_update_of_eq_zero [DecidableEq ι] {σ : ι → SignType} {i : ι} (hσ : σ i = 0)
    (a : SignType) :
    (fun k ↦ (update σ i a k : ℝ)) = (fun k ↦ (σ k : ℝ)) + Pi.single i (a : ℝ) := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [hσ]
  · simp [hk]

private theorem filter_update_eq_zero [Fintype ι] [DecidableEq ι] {σ : ι → SignType} {i : ι}
    {a : SignType} (ha : a ≠ 0) :
    ({j | update σ i a j = 0} : Finset ι) = ({j | σ j = 0} : Finset ι).erase i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [ha]
  · simp [hj]

/-! ### The descending cells -/

/-- The cube `σ + [-1, 1]^{σ⁻¹(0)}` through a critical point `σ` of the Euclidean quartic is the
closed face through `σ`: the coordinates `i` with `σ i = 0` range over `[-1, 1]` and the others
are fixed at `σ i`. -/
private theorem image_add_extendByZero_Icc [Fintype ι] (σ : ι → SignType) :
    (fun z : ({i | σ i = 0} : Finset ι) → ℝ ↦
        (fun i ↦ (σ i : ℝ)) + ExtendByZero.linearMap ℝ ℝ ((↑) : _ → ι) z) '' Set.Icc (-1) 1 =
      Set.univ.pi fun i ↦ if σ i = 0 then Set.Icc (-1) 1 else {(σ i : ℝ)} := by
  ext y
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    by_cases hσ : σ i = 0
    · have hi : i ∈ ({i | σ i = 0} : Finset ι) := by simpa using hσ
      simp only [hσ, ↓reduceIte, Pi.add_apply, ExtendByZero.linearMap_apply,
        Function.extend_val_apply hi, SignType.coe_zero, zero_add]
      exact ⟨hz.1 _, hz.2 _⟩
    · simp [hσ, ExtendByZero.linearMap_apply]
  · intro hy
    have hz : ∀ j : ({i | σ i = 0} : Finset ι), y j ∈ Set.Icc (-1) 1 := fun j ↦ by
      have h := hy j
      simpa [(Finset.mem_filter.1 j.property).2] using h
    refine ⟨fun j ↦ y j, ⟨fun j ↦ (hz j).1, fun j ↦ (hz j).2⟩, funext fun i ↦ ?_⟩
    by_cases hσ : σ i = 0
    · have hi : i ∈ ({i | σ i = 0} : Finset ι) := by simpa using hσ
      simp [hσ, ExtendByZero.linearMap_apply, Function.extend_val_apply hi]
    · have hi : i ∉ ({i | σ i = 0} : Finset ι) := by simpa using hσ
      have h := hy i
      simp only [hσ, ↓reduceIte, Set.mem_singleton_iff] at h
      simp [ExtendByZero.linearMap_apply, Function.extend_val_apply' hi, h]

/-- **The descending cells of the Euclidean quartic.** The closure of the descending manifold of a
critical point `σ ∈ {-1, 0, 1}^ι` in the cube `[-1, 1]^ι` is the cube `σ + [-1, 1]^{σ⁻¹(0)}`,
the closed face of `[-1, 1]^ι` through `σ`. This is the domain of the integration map
`TauCeti.quarticWittenIntegral`. -/
theorem closure_setOf_tendsto_quarticWellSumFlow_atBot [Fintype ι] (σ : ι → SignType) :
    closure {y | y ∈ Set.Icc (-1) 1 ∧
        Tendsto (fun s ↦ quarticWellSumFlow s y) atBot (𝓝 fun i ↦ (σ i : ℝ))} =
      (fun z : ({i | σ i = 0} : Finset ι) → ℝ ↦
        (fun i ↦ (σ i : ℝ)) + ExtendByZero.linearMap ℝ ℝ ((↑) : _ → ι) z) '' Set.Icc (-1) 1 := by
  have hset : {y | y ∈ Set.Icc (-1) 1 ∧
      Tendsto (fun s ↦ quarticWellSumFlow s y) atBot (𝓝 fun i ↦ (σ i : ℝ))} =
      Set.univ.pi fun i ↦ if σ i = 0 then Set.Ioo (-1) 1 else {(σ i : ℝ)} := by
    ext y
    rw [Set.mem_univ_pi]
    refine ⟨fun h ↦ (tendsto_quarticWellSumFlow_atBot_iff h.1 σ).1 h.2, fun h ↦ ?_⟩
    have hmem : ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
      have hi := h i
      split_ifs at hi
      · exact Set.Ioo_subset_Icc_self hi
      · rw [Set.mem_singleton_iff.1 hi]
        cases σ i <;> norm_num
    have hy : y ∈ Set.Icc (-1) 1 := ⟨fun i ↦ (hmem i).1, fun i ↦ (hmem i).2⟩
    exact ⟨hy, (tendsto_quarticWellSumFlow_atBot_iff hy σ).2 h⟩
  rw [hset, closure_pi_set, image_add_extendByZero_Icc]
  refine Set.pi_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact closure_Ioo (by norm_num)
  · exact closure_singleton

/-! ### Critical points of index one less -/

/-- Replacing a zero coordinate of a critical point `σ` of the Euclidean quartic by `±1` gives a
critical point joined to `σ` by a trajectory. -/
theorem quarticDescends_update [DecidableEq ι] {σ : ι → SignType} {i : ι} (hσ : σ i = 0)
    {a : SignType} (ha : a ≠ 0) : QuarticDescends σ (update σ i a) := by
  refine quarticDescends_iff_ne_and_signSpecializes.2
    ⟨fun h ↦ ha ?_, signSpecializes_iff.2 fun j ↦ ?_⟩
  · simpa [hσ] using (congrFun h i).symm
  · by_cases hj : j = i
    · exact Or.inl (hj ▸ hσ)
    · exact Or.inr (by simp [hj])

/-- Replacing a zero coordinate of a critical point of the Euclidean quartic by `±1` lowers its
Morse index, the number of its zero coordinates, by one. -/
theorem card_filter_update_eq_zero_add_one [Fintype ι] [DecidableEq ι] {σ : ι → SignType}
    {i : ι} (hσ : σ i = 0) {a : SignType} (ha : a ≠ 0) :
    #{j | update σ i a j = 0} + 1 = #{j | σ j = 0} := by
  rw [filter_update_eq_zero ha, Finset.card_erase_add_one (by simpa using hσ)]

/-- Conversely, a critical point `ρ` of the Euclidean quartic joined to `σ` by a trajectory, of
Morse index one less, is obtained from `σ` by replacing one zero coordinate by `±1`. -/
theorem exists_eq_update_of_quarticDescends [Fintype ι] [DecidableEq ι] {σ ρ : ι → SignType}
    (h : QuarticDescends σ ρ) (hcard : #{j | ρ j = 0} + 1 = #{j | σ j = 0}) :
    ∃ i, σ i = 0 ∧ ρ i ≠ 0 ∧ ρ = update σ i (ρ i) := by
  have hsub : ({j | ρ j = 0} : Finset ι) ⊆ ({j | σ j = 0} : Finset ι) := fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases signSpecializes_iff.1 h.signSpecializes j with h' | h'
    · exact h'
    · exact h'.trans hj
  have hsdiff : #(({j | σ j = 0} : Finset ι) \ ({j | ρ j = 0} : Finset ι)) = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hsdiff
  have hmem : ∀ j, j ∈ ({j | σ j = 0} : Finset ι) \ ({j | ρ j = 0} : Finset ι) ↔ j = i := fun j ↦ by
    rw [hi, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨hσi, hρi⟩ := (hmem i).2 rfl
  refine ⟨i, hσi, hρi, funext fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    simp
  · rw [update_of_ne hj]
    by_cases hσj : σ j = 0
    · have : ρ j = 0 := by
        by_contra hρj
        exact hj ((hmem j).1 ⟨hσj, hρj⟩)
      rw [this, hσj]
    · exact h.apply_eq hσj

/-! ### The integration map and the cochain identity -/

variable [Fintype ι]

/-- **The Witten integration map of the Euclidean quartic**: for a form `φ` on `ℝ^ι`, written in
the coordinates of the exterior basis, the cochain on the critical points `σ ∈ {-1, 0, 1}^ι`
whose value at `σ` is `I_t(φ)(σ) = ∫_{D(σ)} e^{t f} φ`, the integral of the
`dx^{σ⁻¹(0)}`-coefficient of `e^{t f} φ` over the closure `σ + [-1, 1]^{σ⁻¹(0)}` of the descending
cell of `σ` (`TauCeti.closure_setOf_tendsto_quarticWellSumFlow_atBot`), oriented by
`dx^{σ⁻¹(0)}`. -/
def quarticWittenIntegral (t : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) (σ : ι → SignType) : ℝ :=
  euclideanWittenCubeIntegral quarticWellSum t (fun i ↦ (σ i : ℝ)) {i | σ i = 0} φ

theorem quarticWittenIntegral_def (t : ℝ) (φ : (ι → ℝ) → Finset ι → ℝ) (σ : ι → SignType) :
    quarticWittenIntegral t φ σ =
      euclideanWittenCubeIntegral quarticWellSum t (fun i ↦ (σ i : ℝ)) {i | σ i = 0} φ :=
  (rfl)

variable [LinearOrder ι]

/-- **The Morse coboundary of the Euclidean quartic**, on real cochains on the critical points
`{-1, 0, 1}^ι`: `δ c (σ) = ∑_{σ i = 0} ε(i, σ⁻¹(0)) (c(σ[i ↦ 1]) - c(σ[i ↦ -1]))`, with
`ε(i, s)` the shuffle sign `ExteriorAlgebra.basisEraseSign i s`. The critical points
`σ[i ↦ ±1]`, `σ i = 0`, are those of index one less joined to `σ` by a trajectory
(`TauCeti.quarticDescends_update`, `TauCeti.exists_eq_update_of_quarticDescends`), and
`ε(i, σ⁻¹(0)) · (±1)` is the incidence of the face `σ[i ↦ ±1] + [-1, 1]^{σ⁻¹(0) ∖ {i}}` in the
boundary of the cube `σ + [-1, 1]^{σ⁻¹(0)}`, both oriented by their coordinate forms. -/
def quarticCoboundary : ((ι → SignType) → ℝ) →ₗ[ℝ] (ι → SignType) → ℝ where
  toFun c σ := ∑ i ∈ ({i | σ i = 0} : Finset ι),
    ((ExteriorAlgebra.basisEraseSign i {j | σ j = 0} : ℤ) : ℝ) *
      (c (update σ i 1) - c (update σ i (-1)))
  map_add' c c' := funext fun σ ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  map_smul' a c := funext fun σ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem quarticCoboundary_apply (c : (ι → SignType) → ℝ) (σ : ι → SignType) :
    quarticCoboundary c σ = ∑ i ∈ ({i | σ i = 0} : Finset ι),
      ((ExteriorAlgebra.basisEraseSign i {j | σ j = 0} : ℤ) : ℝ) *
        (c (update σ i 1) - c (update σ i (-1))) :=
  (rfl)

/-- **The Morse coboundary of the Euclidean quartic squares to zero**: the two ways of reaching a
critical point of index two less, through `σ[i ↦ a]` or through `σ[j ↦ b]`, carry opposite
products of shuffle signs. -/
theorem quarticCoboundary_comp_quarticCoboundary :
    quarticCoboundary ∘ₗ quarticCoboundary =
      (0 : ((ι → SignType) → ℝ) →ₗ[ℝ] (ι → SignType) → ℝ) := by
  refine LinearMap.ext fun c ↦ funext fun σ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, quarticCoboundary_apply]
  set Z : Finset ι := {i | σ i = 0}
  let ε : ι → Finset ι → ℝ := fun i s ↦ ((ExteriorAlgebra.basisEraseSign i s : ℤ) : ℝ)
  -- The coefficient of `c (σ[i ↦ a][j ↦ b])` is `ε(i, Z) ε(j, Z ∖ {i}) a b`.
  let T : ι → ι → ℝ := fun i j ↦
    c (update (update σ i 1) j 1) - c (update (update σ i 1) j (-1)) -
      (c (update (update σ i (-1)) j 1) - c (update (update σ i (-1)) j (-1)))
  calc _ = ∑ i ∈ Z, ∑ j ∈ Z.erase i, ε i Z * ε j (Z.erase i) * T i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [quarticCoboundary_apply, quarticCoboundary_apply, filter_update_eq_zero one_ne_zero,
          filter_update_eq_zero (show (-1 : SignType) ≠ 0 by decide), ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by
        refine Finset.sum_sum_erase_eq_zero Z fun i hi j hj hij ↦ ?_
        have hε := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ))
          (ExteriorAlgebra.basisEraseSign_mul_basisEraseSign_erase hi hj hij)
        push_cast at hε
        have hT : T j i = T i j := by
          simp only [T, Function.update_comm hij]
          ring
        rw [hT]
        linear_combination T i j * hε

/-- **The cochain identity of the Witten integration map of the Euclidean quartic**,
`I_t ∘ d_t = δ ∘ I_t`: for a `C¹` form `φ`, the integral of `e^{t f} d_t φ = d (e^{t f} φ)` over
the closed descending cell of `σ` is the signed sum of the integrals of `e^{t f} φ` over the closed
descending cells of the critical points of index one less on its boundary, with the incidences of
the Morse coboundary `TauCeti.quarticCoboundary`. -/
theorem quarticWittenIntegral_euclideanWittenExtDeriv {φ : (ι → ℝ) → Finset ι → ℝ}
    (hφ : ContDiff ℝ 1 φ) (t : ℝ) :
    quarticWittenIntegral t (euclideanWittenExtDeriv quarticWellSum t φ) =
      quarticCoboundary (quarticWittenIntegral t φ) := by
  funext σ
  rw [quarticCoboundary_apply, quarticWittenIntegral_def,
    euclideanWittenCubeIntegral_euclideanWittenExtDeriv contDiff_quarticWellSum hφ]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hσ : σ i = 0 := (Finset.mem_filter.1 hi).2
  rw [quarticWittenIntegral_def, quarticWittenIntegral_def, coe_update_of_eq_zero hσ,
    coe_update_of_eq_zero hσ, filter_update_eq_zero one_ne_zero,
    filter_update_eq_zero (show (-1 : SignType) ≠ 0 by decide)]
  simp [sub_eq_add_neg, Pi.single_neg]

end TauCeti
