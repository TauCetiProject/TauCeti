/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Module.Orientation

/-!
# The sign of an isomorphism is locally constant

Let `E` and `F` be real normed spaces, `E` finite-dimensional, oriented by `o` and `o'`. The sign
`Orientation.linearMapSign o o' L` of a continuous linear map `L : E → F` is `1` or `-1` when `L`
is an isomorphism, according to whether it carries `o` to `o'`, and `0` otherwise. The isomorphisms
form an open set of continuous linear maps, on which the sign is locally constant
(`Orientation.eventually_bijective_and_linearMapSign_eq`): nearby isomorphisms transport
orientations alike (`Orientation.eventually_map_eq_map_of_continuousAt`). So the signs of a
continuous family of linear maps are constant near every parameter at which the map is an
isomorphism.

## Main results

* `Orientation.eventually_bijective_and_linearMapSign_eq`: the continuous linear maps near an
  isomorphism are isomorphisms with the same sign.
* `Orientation.eventually_bijective_and_linearMapSign_prod_eq_of_tendsto`: linear maps to a product
  whose components, rescaled by positive factors, converge to an isomorphism are eventually
  isomorphisms with the sign of the limit.
-/

public section

open Filter Function Module
open scoped Topology

namespace Orientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]

/-- **The sign of an isomorphism is locally constant.** Let `L₀ : E → F` be a bijective continuous
linear map out of a finite-dimensional real normed space, and `o` and `o'` orientations of `E` and
`F`. Then every continuous linear map near `L₀` is bijective, with the same sign
`Orientation.linearMapSign` for `o` and `o'` as `L₀`. -/
theorem eventually_bijective_and_linearMapSign_eq (hι : Fintype.card ι = finrank ℝ E)
    (o : Orientation ℝ E ι) (o' : Orientation ℝ F ι) {L₀ : E →L[ℝ] F} (hL₀ : Bijective L₀) :
    ∀ᶠ L : E →L[ℝ] F in 𝓝 L₀, Bijective L ∧
      linearMapSign o o' L.toLinearMap = linearMapSign o o' L₀.toLinearMap := by
  set f₀ : E ≃L[ℝ] F := (LinearEquiv.ofBijective L₀.toLinearMap hL₀).toContinuousLinearEquiv
  have hf₀ : (f₀ : E →L[ℝ] F) = L₀ := ContinuousLinearMap.ext fun v ↦ by
    simp [f₀, LinearEquiv.coe_toContinuousLinearEquiv']
  filter_upwards [ContinuousLinearEquiv.isOpen.mem_nhds ⟨f₀, hf₀⟩,
    eventually_map_eq_map_of_continuousAt (X := E →L[ℝ] F) hι o (L := id)
      (fun _ ↦ continuousAt_id) hf₀.symm] with L ⟨f, hf⟩ hL
  have hb : Bijective L := by
    rw [← hf]
    exact f.bijective
  have h : LinearEquiv.ofBijective L.toLinearMap hb = f.toLinearEquiv :=
    LinearEquiv.ext fun v ↦ by simp [← hf]
  refine ⟨hb, ?_⟩
  rw [linearMapSign_of_bijective hb, linearMapSign_of_bijective hL₀, h, hL f hf,
    LinearEquiv.toLinearEquiv_toContinuousLinearEquiv]

/-- **The sign of a map to a product with rescaled components.** Let `v ↦ (Aₙ v, Bₙ v)` be
continuous linear maps `E → F × G` whose components, rescaled by positive factors `aₙ` and `bₙ`,
converge to a bijective map `L₀`. Then they are eventually bijective, with the same sign
`Orientation.linearMapSign` as `L₀`: the factors may tend to `0`, so that the maps themselves need
not converge. -/
theorem eventually_bijective_and_linearMapSign_prod_eq_of_tendsto {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hι : Fintype.card ι = finrank ℝ E)
    (o : Orientation ℝ E ι) (o' : Orientation ℝ (F × G) ι) {L₀ : E →L[ℝ] F × G}
    (hL₀ : Bijective L₀) {α : Type*} {l : Filter α} {A : α → E →L[ℝ] F} {B : α → E →L[ℝ] G}
    {a b : α → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (h : Tendsto (fun n ↦ (a n • A n).prod (b n • B n)) l (𝓝 L₀)) :
    ∀ᶠ n in l, Bijective ((A n).prod (B n)) ∧
      linearMapSign o o' ((A n).prod (B n)).toLinearMap = linearMapSign o o' L₀.toLinearMap := by
  have := FiniteDimensional.of_surjective ((LinearMap.fst ℝ F G) ∘ₗ L₀.toLinearMap)
    (Prod.fst_surjective.comp hL₀.2)
  have := FiniteDimensional.of_surjective ((LinearMap.snd ℝ F G) ∘ₗ L₀.toLinearMap)
    (Prod.snd_surjective.comp hL₀.2)
  filter_upwards [h.eventually (eventually_bijective_and_linearMapSign_eq hι o o' hL₀)]
    with n ⟨hbij, hsign⟩
  -- The rescaled map is the map followed by the isomorphism `(x, y) ↦ (aₙ x, bₙ y)`.
  set e := (LinearEquiv.smulOfNeZero ℝ F (a n) (ha n).ne').prodCongr
    (LinearEquiv.smulOfNeZero ℝ G (b n) (hb n).ne')
  have he : ⇑((a n • A n).prod (b n • B n)) = e ∘ (A n).prod (B n) := rfl
  refine ⟨(Bijective.of_comp_iff' e.bijective _).1 (he ▸ hbij), ?_⟩
  rw [← hsign]
  exact (linearMapSign_prod_smul_smul_of_pos
    (hι.trans (LinearEquiv.ofBijective L₀.toLinearMap hL₀).finrank_eq) (ha n) (hb n)).symm

end Orientation
