/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Module.Orientation

/-!
# The sign of an isomorphism is locally constant, and its limits along products

Let `E` and `F` be real normed spaces, `E` finite-dimensional, oriented by `o` and `o'`. The sign
`Orientation.linearMapSign o o' L` of a continuous linear map `L : E → F` is `1` or `-1` when `L`
is an isomorphism, according to whether it carries `o` to `o'`, and `0` otherwise. The isomorphisms
form an open set of continuous linear maps, on which the sign is locally constant
(`Orientation.eventually_bijective_and_linearMapSign_eq`): nearby isomorphisms transport
orientations alike (`Orientation.eventually_map_eq_map_of_continuousAt`). So the signs of a
continuous family of linear maps are constant near every parameter at which the map is an
isomorphism.

The same holds for linear maps to a product `F × G` whose components, each rescaled by positive
factors, converge to an isomorphism: they are eventually isomorphisms with the sign of the limit.
When one component converges to `A` and the other, rescaled, to `B ∘ A'`, with `(A, A')` and `B`
isomorphisms, the limit is not itself the product map `(A, A')`. Its sign then factors as the sign
of `(A, A')` times the sign of `B`.

## Main results

* `Orientation.eventually_bijective_and_linearMapSign_eq`: the continuous linear maps near an
  isomorphism are isomorphisms with the same sign.
* `Orientation.eventually_bijective_and_linearMapSign_prod_eq_of_tendsto`: linear maps to a product
  whose components, rescaled by positive factors, converge to an isomorphism are eventually
  isomorphisms with the sign of the limit.
* `Orientation.eventually_bijective_and_linearMapSign_prod_eq_mul_right`: if `Aₙ → A` and
  `cₙ Bₙ → B ∘ A'` with `cₙ > 0`, the maps `(Aₙ, Bₙ)` are eventually isomorphisms whose sign is
  the product of the signs of `(A, A')` and `B`.
* `Orientation.eventually_bijective_and_linearMapSign_prod_eq_mul_left`: the same with the
  factoring component first, for the maps `(Bₙ, Aₙ)` with `Aₙ → A'` and `cₙ Bₙ → B ∘ A`.
-/

public section

open Filter Function Module
open scoped Topology

namespace Orientation

section LocallyConstant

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
  have he : ⇑((a n • A n).prod (b n • B n)) = e ∘ (A n).prod (B n) := by
    funext v
    simp [e]
  refine ⟨(Bijective.of_comp_iff' e.bijective _).1 (he ▸ hbij), ?_⟩
  rw [← hsign]
  simp only [ContinuousLinearMap.coe_prod, ContinuousLinearMap.toLinearMap_smul]
  exact (linearMapSign_prod_smul_smul_of_pos
    (hι.trans (LinearEquiv.ofBijective L₀.toLinearMap hL₀).finrank_eq) (ha n) (hb n)).symm

end LocallyConstant

/-! ### Maps to a product one component of which factors in the limit -/

section Factor

variable {V F G F' G' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G'] {k m m' n n' : ℕ}
  {ι : Type*} {l : Filter ι} {c : ι → ℝ}

/-- If `Aₙ → A` and `cₙ Bₙ → B ∘ A'` with `cₙ > 0`, and `(A, A')` and `B` are isomorphisms, then
`(Aₙ, Bₙ)` is eventually an isomorphism, with the product of the signs of `(A, A')` and `B`. -/
theorem eventually_bijective_and_linearMapSign_prod_eq_mul_right (o : Orientation ℝ V (Fin k))
    (o₁ : Orientation ℝ F (Fin m)) (oₑ : Orientation ℝ G (Fin n)) (o' : Orientation ℝ G' (Fin n'))
    (hF : finrank ℝ F = m) (hG : finrank ℝ G = n) (hG' : finrank ℝ G' = n') (hk : m + n = k)
    (hn : n' = n) {A : V →L[ℝ] F} {A' : V →L[ℝ] G} {B : G →L[ℝ] G'} (hA : Bijective (A.prod A'))
    (hB : Bijective B)
    {Aₙ : ι → V →L[ℝ] F} {Bₙ : ι → V →L[ℝ] G'} (hc : ∀ i, 0 < c i) (hAₙ : Tendsto Aₙ l (𝓝 A))
    (hBₙ : Tendsto (fun i ↦ c i • Bₙ i) l (𝓝 (B.comp A'))) :
    ∀ᶠ i in l, Bijective ((Aₙ i).prod (Bₙ i)) ∧
      o.linearMapSign (reindex ℝ _ (finCongr ((congrArg (m + ·) hn).trans hk))
          (o₁.prod o' hF hG')) ((Aₙ i).prod (Bₙ i)).toLinearMap =
        o.linearMapSign (reindex ℝ _ (finCongr hk) (o₁.prod oₑ hF hG))
            (A.prod A').toLinearMap *
          oₑ.linearMapSign (reindex ℝ _ (finCongr hn) o') B.toLinearMap := by
  have := FiniteDimensional.of_injective (A.prod A').toLinearMap hA.1
  have hV : finrank ℝ V = k := (LinearEquiv.ofBijective (A.prod A').toLinearMap hA).finrank_eq.trans
    (by rw [finrank_prod, hF, hG, hk])
  have he : ⇑(A.prod (B.comp A')) = Prod.map id B ∘ A.prod A' := by
    funext v
    simp
  have hb : Bijective (A.prod (B.comp A')) := by
    rw [he]
    exact (Prod.map_bijective.2 ⟨bijective_id, hB⟩).comp hA
  filter_upwards [eventually_bijective_and_linearMapSign_prod_eq_of_tendsto
    (by rw [Fintype.card_fin, hV]) o
    (reindex ℝ _ (finCongr ((congrArg (m + ·) hn).trans hk)) (o₁.prod o' hF hG')) hb
    (a := fun _ ↦ 1) (fun _ ↦ one_pos) hc
    (((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto _).comp
      (Tendsto.prodMk_nhds (by simpa only [one_smul] using hAₙ) hBₙ))] with i ⟨hi, hsign⟩
  refine ⟨hi, hsign.trans ?_⟩
  simp only [ContinuousLinearMap.coe_prod, ContinuousLinearMap.toLinearMap_comp]
  exact linearMapSign_prod_comp_right o o₁ oₑ o' hF hG hG' hk hn A.toLinearMap A'.toLinearMap hB

/-- If `Aₙ → A'` and `cₙ Bₙ → B ∘ A` with `cₙ > 0`, and `(A, A')` and `B` are isomorphisms, then
`(Bₙ, Aₙ)` is eventually an isomorphism, with the product of the signs of `(A, A')` and `B`. -/
theorem eventually_bijective_and_linearMapSign_prod_eq_mul_left (o : Orientation ℝ V (Fin k))
    (oₑ : Orientation ℝ F (Fin m)) (o' : Orientation ℝ F' (Fin m')) (o₃ : Orientation ℝ G (Fin n))
    (hF : finrank ℝ F = m) (hF' : finrank ℝ F' = m') (hG : finrank ℝ G = n) (hk : m + n = k)
    (hm : m' = m) {A : V →L[ℝ] F} {A' : V →L[ℝ] G} {B : F →L[ℝ] F'} (hA : Bijective (A.prod A'))
    (hB : Bijective B)
    {Aₙ : ι → V →L[ℝ] G} {Bₙ : ι → V →L[ℝ] F'} (hc : ∀ i, 0 < c i) (hAₙ : Tendsto Aₙ l (𝓝 A'))
    (hBₙ : Tendsto (fun i ↦ c i • Bₙ i) l (𝓝 (B.comp A))) :
    ∀ᶠ i in l, Bijective ((Bₙ i).prod (Aₙ i)) ∧
      o.linearMapSign (reindex ℝ _ (finCongr ((congrArg (· + n) hm).trans hk))
          (o'.prod o₃ hF' hG)) ((Bₙ i).prod (Aₙ i)).toLinearMap =
        o.linearMapSign (reindex ℝ _ (finCongr hk) (oₑ.prod o₃ hF hG))
            (A.prod A').toLinearMap *
          oₑ.linearMapSign (reindex ℝ _ (finCongr hm) o') B.toLinearMap := by
  have := FiniteDimensional.of_injective (A.prod A').toLinearMap hA.1
  have hV : finrank ℝ V = k := (LinearEquiv.ofBijective (A.prod A').toLinearMap hA).finrank_eq.trans
    (by rw [finrank_prod, hF, hG, hk])
  have he : ⇑((B.comp A).prod A') = Prod.map B id ∘ A.prod A' := by
    funext v
    simp
  have hb : Bijective ((B.comp A).prod A') := by
    rw [he]
    exact (Prod.map_bijective.2 ⟨hB, bijective_id⟩).comp hA
  filter_upwards [eventually_bijective_and_linearMapSign_prod_eq_of_tendsto
    (by rw [Fintype.card_fin, hV]) o
    (reindex ℝ _ (finCongr ((congrArg (· + n) hm).trans hk)) (o'.prod o₃ hF' hG)) hb
    (b := fun _ ↦ 1) hc (fun _ ↦ one_pos)
    (((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto _).comp
      (Tendsto.prodMk_nhds hBₙ (by simpa only [one_smul] using hAₙ)))] with i ⟨hi, hsign⟩
  refine ⟨hi, hsign.trans ?_⟩
  simp only [ContinuousLinearMap.coe_prod, ContinuousLinearMap.toLinearMap_comp]
  exact linearMapSign_prod_comp_left o oₑ o' o₃ hF hF' hG hk hm A.toLinearMap A'.toLinearMap hB

end Factor

end Orientation
