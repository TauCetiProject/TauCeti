/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Gluing
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.OrientingCoordinates
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Signed.Basic
import TauCeti.Analysis.Normed.Module.Orientation.LinearMapSign
import TauCeti.Data.Set.Card
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.YSliceOrientation
import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.TargetBroken

/-!
# Signs of metric flow trees with a long internal edge

Let `f₀`, `f₁`, `f₂`, `f₃`, `g` and `g'` be Morse functions on a compact boundaryless manifold `M`,
with Morse–Smale pseudo-gradients `X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` adapted to them. Let `p`,
`q`, `r` and `s` be critical points of `f₀`, `f₁`, `f₂` and `f₃` with
`ind p = ind q + ind r + ind s`.
The metric flow trees from `p` to `q`, `r` and `s` then form a one-dimensional tree slice
(`TauCeti.IsAdaptedPseudoGradient.morseTreeSlice`), and as the length of the internal edge tends to
infinity they break along it into two rigid Y-flow lines meeting at a critical point `e`: with
vertices `v` and `w` in the Y-slices of `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` for signed lengths tending
to `+∞`, and of `(X₀; Y, X₃)` and `(Y; X₁, X₂)` for signed lengths tending to `-∞`. Near each broken
tree there is one tree of each large length
(`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Gluing`). This file computes its
sign, for orientations of the unstable manifolds of the critical points.

**The sign.** The sign of a tree at fixed length
(`TauCeti.IsAdaptedPseudoGradient.morseTreeFixedLengthSign`) compares, through the comparison map
`C : Vp → Vq × Vr × Vs`, the orientation `o₀` of `W^u_{X₀}(p)` with the product orientation
`o₁ × o₂ × o₃`. For a tree of the second shape with root vertex `u` and length `T`, the first
component of `C` is read at `u`, and the other two at the inner vertex `Φ_{Y'}^T(u)`, after the
derivative of the flow. When `u → v`, `T → ∞` and `Φ_{Y'}^T(u) → w`, this derivative stretches the
unstable directions of `e` by `e^T`; after multiplication by the positive number `e^{-T}`, which
does not change the sign, the last two components converge by the λ-lemma
(`TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_stableNormal_comp_mfderiv_flow_of_targetBroken`).
The limit is the composite

`Vp → Vq × Ve → Vq × (Vr × Vs)`

of the comparison map of the Y-flow line at `v` with `id × C'`, where `C'` is that of the Y-flow
line at `w`. Both are isomorphisms, so the sign of the long tree is the product of the signs of the
two Y-flow lines, whatever the orientation of `W^u(e)`. For the first shape the limit is
`Vp → Ve × Vs → (Vq × Vr) × Vs`, again without a further sign, since the first factor is replaced in
place.

**The count.** The sum of the products of signs over all trees broken along the internal edge is
`∑ₑ Δ(p; q, e) Δ'(e; r, s)` for the second shape and `∑ₑ Δ(p; e, s) Δ'(e; q, r)` for the first,
where `Δ` and `Δ'` are the coefficients of the integral Morse diagonals of the two triples. These
are the coefficients of the two bracketings `a ∪ (b ∪ c)` and `(a ∪ b) ∪ c` of the integral Morse
cup product, the two terms of `TauCeti.IsAdaptedPseudoGradient.signedMorseTreeDefect` that do not
involve the rigid trees. So for all large `T` they are the signed counts of the trees of length `T`
and `-T`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseLeftBrokenTreeSign`, `morseRightBrokenTreeSign`: the sign of a tree broken along the
  internal edge of the first and of the second shape, the product of the signs of its two Y-flow
  lines.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_bijective_and_morseTreeFixedLengthSign_eq_atTop` and
  `eventually_bijective_and_morseTreeFixedLengthSign_eq_atBot`: near a tree broken
  along its internal edge, the sign of a long tree at fixed length is the product of the signs of
  the two Y-flow lines.
* `finsum_mem_morseLeftBrokenTreeSign`, `finsum_mem_morseRightBrokenTreeSign`: the signed counts of
  the broken trees are the coefficients of the composites of two integral Morse diagonals.
* `eventually_finsum_mem_morseTreeFixedLengthSign_atTop` and
  `eventually_finsum_mem_morseTreeFixedLengthSign_atBot`: so are the signed counts of the trees of
  each large positive, respectively negative, signed length.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 and Appendix A (moduli spaces of
  metric trees with three leaves, their orientations and the signs of their ends).
* K. Fukaya, *Morse homotopy, A∞-category, and Floer homologies*, Proceedings of GARC Workshop on
  Geometry and Topology '93, Seoul National University, 1993 (associativity of the products up to
  homotopy by the ends of the moduli spaces of flow trees).
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### Signs of maps to a product, one component of which factors in the limit -/

section LinearAlgebra

variable {V F G F' G' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G'] {k m m' n n' : ℕ}
  {ι : Type*} {l : Filter ι} {c : ι → ℝ}

/-- If `Aₙ → A` and `cₙ Bₙ → B ∘ A'` with `cₙ > 0`, and `(A, A')` and `B` are isomorphisms, then
`(Aₙ, Bₙ)` is eventually an isomorphism, with the product of the signs of `(A, A')` and `B`. -/
private theorem eventually_linearMapSign_prod_eq_mul_right (o : Orientation ℝ V (Fin k))
    (o₁ : Orientation ℝ F (Fin m)) (oₑ : Orientation ℝ G (Fin n)) (o' : Orientation ℝ G' (Fin n'))
    (hV : finrank ℝ V = k) (hF : finrank ℝ F = m) (hG : finrank ℝ G = n)
    (hG' : finrank ℝ G' = n') (hk : m + n = k) (hn : n' = n) (hk' : m + n' = k) {A : V →L[ℝ] F}
    {A' : V →L[ℝ] G} {B : G →L[ℝ] G'} (hA : Bijective (A.prod A')) (hB : Bijective B)
    {Aₙ : ι → V →L[ℝ] F} {Bₙ : ι → V →L[ℝ] G'} (hc : ∀ i, 0 < c i) (hAₙ : Tendsto Aₙ l (𝓝 A))
    (hBₙ : Tendsto (fun i ↦ c i • Bₙ i) l (𝓝 (B.comp A'))) :
    ∀ᶠ i in l, Bijective ((Aₙ i).prod (Bₙ i)) ∧
      o.linearMapSign (Orientation.reindex ℝ _ (finCongr hk') (o₁.prod o' hF hG'))
          ((Aₙ i).prod (Bₙ i)).toLinearMap =
        o.linearMapSign (Orientation.reindex ℝ _ (finCongr hk) (o₁.prod oₑ hF hG))
            (A.prod A').toLinearMap *
          oₑ.linearMapSign (Orientation.reindex ℝ _ (finCongr hn) o') B.toLinearMap := by
  have hb : Bijective (A.prod (B.comp A')) :=
    (Prod.map_bijective.2 ⟨bijective_id, hB⟩).comp hA
  filter_upwards [Orientation.eventually_bijective_and_linearMapSign_prod_eq_of_tendsto
    (by rw [Fintype.card_fin, hV]) o
    (Orientation.reindex ℝ _ (finCongr hk') (o₁.prod o' hF hG')) hb (a := fun _ ↦ 1)
    (fun _ ↦ one_pos) hc (((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto _).comp
      (Tendsto.prodMk_nhds (by simpa only [one_smul] using hAₙ) hBₙ))] with i ⟨hi, hsign⟩
  exact ⟨hi, hsign.trans (Orientation.linearMapSign_prod_comp_right o o₁ oₑ o' hF hG hG' hk hn
    A.toLinearMap A'.toLinearMap (B := B.toLinearMap) hB)⟩

/-- If `Aₙ → A'` and `cₙ Bₙ → B ∘ A` with `cₙ > 0`, and `(A, A')` and `B` are isomorphisms, then
`(Bₙ, Aₙ)` is eventually an isomorphism, with the product of the signs of `(A, A')` and `B`. -/
private theorem eventually_linearMapSign_prod_eq_mul_left (o : Orientation ℝ V (Fin k))
    (oₑ : Orientation ℝ F (Fin m)) (o' : Orientation ℝ F' (Fin m')) (o₃ : Orientation ℝ G (Fin n))
    (hV : finrank ℝ V = k) (hF : finrank ℝ F = m) (hF' : finrank ℝ F' = m')
    (hG : finrank ℝ G = n) (hk : m + n = k) (hm : m' = m) (hk' : m' + n = k) {A : V →L[ℝ] F}
    {A' : V →L[ℝ] G} {B : F →L[ℝ] F'} (hA : Bijective (A.prod A')) (hB : Bijective B)
    {Aₙ : ι → V →L[ℝ] G} {Bₙ : ι → V →L[ℝ] F'} (hc : ∀ i, 0 < c i) (hAₙ : Tendsto Aₙ l (𝓝 A'))
    (hBₙ : Tendsto (fun i ↦ c i • Bₙ i) l (𝓝 (B.comp A))) :
    ∀ᶠ i in l, Bijective ((Bₙ i).prod (Aₙ i)) ∧
      o.linearMapSign (Orientation.reindex ℝ _ (finCongr hk') (o'.prod o₃ hF' hG))
          ((Bₙ i).prod (Aₙ i)).toLinearMap =
        o.linearMapSign (Orientation.reindex ℝ _ (finCongr hk) (oₑ.prod o₃ hF hG))
            (A.prod A').toLinearMap *
          oₑ.linearMapSign (Orientation.reindex ℝ _ (finCongr hm) o') B.toLinearMap := by
  have hb : Bijective ((B.comp A).prod A') :=
    (Prod.map_bijective.2 ⟨hB, bijective_id⟩).comp hA
  filter_upwards [Orientation.eventually_bijective_and_linearMapSign_prod_eq_of_tendsto
    (by rw [Fintype.card_fin, hV]) o
    (Orientation.reindex ℝ _ (finCongr hk') (o'.prod o₃ hF' hG)) hb (b := fun _ ↦ 1) hc
    (fun _ ↦ one_pos) (((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto _).comp
      (Tendsto.prodMk_nhds hBₙ (by simpa only [one_smul] using hAₙ)))] with i ⟨hi, hsign⟩
  exact ⟨hi, hsign.trans (Orientation.linearMapSign_prod_comp_left o oₑ o' o₃ hF hF' hG hk hm
    A.toLinearMap A'.toLinearMap (B := B.toLinearMap) hB)⟩

omit [FiniteDimensional ℝ V] in
/-- The sign of a map to a triple product is that of the map reassociated to the left. -/
private theorem linearMapSign_prodAssoc_comp (o : Orientation ℝ V (Fin k))
    (o₁ : Orientation ℝ F (Fin m)) (o₂ : Orientation ℝ F' (Fin m')) (o₃ : Orientation ℝ G (Fin n))
    (hF : finrank ℝ F = m) (hF' : finrank ℝ F' = m') (hG : finrank ℝ G = n)
    (h₁₂ : finrank ℝ (F × F') = m + m') (h₂₃ : finrank ℝ (F' × G) = m' + n)
    (hk : m + (m' + n) = k) (hk' : m + m' + n = k) (L : V →ₗ[ℝ] (F × F') × G) :
    o.linearMapSign (Orientation.reindex ℝ _ (finCongr hk) (o₁.prod (o₂.prod o₃ hF' hG) hF h₂₃))
        ((LinearEquiv.prodAssoc ℝ F F' G).toLinearMap ∘ₗ L) =
      o.linearMapSign
        (Orientation.reindex ℝ _ (finCongr hk') ((o₁.prod o₂ hF hF').prod o₃ h₁₂ hG)) L := by
  have h := Orientation.linearMapSign_map_map (o := o)
    (o' := Orientation.reindex ℝ _ (finCongr hk') ((o₁.prod o₂ hF hF').prod o₃ h₁₂ hG)) (L := L)
    (LinearEquiv.refl ℝ V) (LinearEquiv.prodAssoc ℝ F F' G)
    (L' := (LinearEquiv.prodAssoc ℝ F F' G).toLinearMap ∘ₗ L) fun _ ↦ rfl
  rwa [Orientation.map_refl, Orientation.map_reindex, Orientation.map_prodAssoc_prod,
    Orientation.reindex_finCongr_reindex_finCongr] at h

end LinearAlgebra

/-! ### Sums over the glued trees -/

/-- **Sums over sets glued at finitely many limits.** Let the points `v` of sets `S t` be read
through maps `j t` to a Hausdorff space, and let `R` be a finite set of indices `b` with distinct
points `x b`. Suppose that `j t (u t) → x b` for some `u`, and near `x b` the only point of `S t`
is `u t`, where `F t` has the value `G b`; and that for all large `t` every point of `S t` is near
some `x b`. Then for all large `t` the sum of `F t` over `S t` is the sum of `G` over `R`. -/
private theorem eventually_finsum_mem_eq_finsum_mem_of_glue {α β γ Z A : Type*}
    [Nonempty γ] [TopologicalSpace Z] [T2Space Z] [AddCommMonoid A] {l : Filter α} {R : Set β}
    (hR : R.Finite) {x : β → Z} (hx : InjOn x R) {S : α → Set γ} {j : α → γ → Z}
    {F : α → γ → A} {G : β → A}
    (hglue : ∀ b ∈ R, ∃ u : α → γ, Tendsto (fun t ↦ j t (u t)) l (𝓝 (x b)) ∧
      (∃ N ∈ 𝓝 (x b), ∀ᶠ t in l, {v | v ∈ S t ∧ j t v ∈ N} = {u t}) ∧ ∀ᶠ t in l, F t (u t) = G b)
    (hcover : ∀ W : β → Set Z, (∀ b ∈ R, W b ∈ 𝓝 (x b)) →
      ∀ᶠ t in l, ∀ v ∈ S t, ∃ b ∈ R, j t v ∈ W b) :
    ∀ᶠ t in l, ∑ᶠ v ∈ S t, F t v = ∑ᶠ b ∈ R, G b := by
  choose! u hu hN hF using hglue
  choose! N hN hsing using hN
  -- Separate the limit points by disjoint open sets.
  obtain ⟨O, hO, hOdisj⟩ := (hR.image x).t2_separation
  have hOx (b : β) : O (x b) ∈ 𝓝 (x b) := (hO _).2.mem_nhds (hO _).1
  filter_upwards [hR.eventually_all.2 hsing, hR.eventually_all.2 hF,
    hR.eventually_all.2 fun b hb ↦ (hu b hb).eventually_mem (hOx b), hcover N hN]
    with t hs hFt hOt hc
  have hmem (b : β) (hb : b ∈ R) : u b t ∈ S t :=
    (show u b t ∈ {v | v ∈ S t ∧ j t v ∈ N b} from hs b hb ▸ mem_singleton _).1
  refine (finsum_mem_eq_of_bijOn (fun b ↦ u b t) ⟨hmem, fun b hb b' hb' h ↦ ?_, fun v hv ↦ ?_⟩
    fun b hb ↦ (hFt b hb).symm).symm
  · by_contra hne
    refine Set.disjoint_left.1 (hOdisj (mem_image_of_mem x hb) (mem_image_of_mem x hb')
      (hx.ne hb hb' hne)) (hOt b hb) ?_
    rw [show u b t = u b' t from h]
    exact hOt b' hb'
  · obtain ⟨b, hb, hbN⟩ := hc v hv
    have hv' : v ∈ ({u b t} : Set γ) := hs b hb ▸ ⟨hv, hbN⟩
    exact ⟨b, hb, (mem_singleton_iff.1 hv').symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
  {hY : IsAdaptedPseudoGradient g Y} {hY' : IsAdaptedPseudoGradient g' Y'}

/-! ### The sign of a long tree near a broken tree -/

section Sign

variable {p q r s e : M} {φp : MorseChart E f₀ p} {φq : MorseChart E f₁ q}
  {φr : MorseChart E f₂ r} {φs : MorseChart E f₃ s}

/-- The comparison map of a tree of the second shape at fixed length: the comparison map of the
first leaf at the root vertex, and the normal coordinates of the other two leaves at the inner
vertex along the image of the unstable frame under the flow of `Y'` for the length of the tree. -/
private theorem morseTreeComparison_comp_inr_of_nonneg {x : ℝ × M} (hx : 0 ≤ x.1) :
    (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
        LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ) =
      (hX₀.pairComparison hX₁ φp φq x.2).toLinearMap.prod
        (((hX₂.stableNormal φr (hY'.flow x.1 x.2)).comp
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hY'.flow x.1) x.2).comp (hX₀.unstableFrame φp x.2))).prod
          ((hX₃.stableNormal φs (hY'.flow x.1 x.2)).comp
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hY'.flow x.1) x.2).comp
              (hX₀.unstableFrame φp x.2)))).toLinearMap := by
  refine LinearMap.ext fun v ↦ ?_
  have hd := MDifferentiableAt.mfderiv_apply_inr_eq_of_eventuallyEq
    (τ := fun y : ℝ × M ↦ hY'.flow y.1 y.2) (g := hY'.flow x.1)
    ((hY'.contMDiff_flow_uncurry.mdifferentiable (by simp)) (x.1, x.2)) .rfl
    (hX₀.unstableFrame φp x.2 v)
  refine (morseTreeComparison_apply_of_nonneg _ _ _ _ _ _ _ _ _ _ hx (0, v)).trans ?_
  dsimp only
  rw [hd]
  -- The composites and products of linear maps evaluate by definition.
  exact Prod.ext (pairComparison_apply ..).symm rfl

/-- The comparison map of a tree of the first shape at fixed length: the normal coordinates of the
first two leaves at the inner vertex along the image of the unstable frame under the flow of `Y`
for the length of the tree, and the comparison map of the third leaf at the root vertex. -/
private theorem morseTreeComparison_comp_inr_of_neg {x : ℝ × M} (hx : x.1 < 0) :
    (hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs x).toLinearMap ∘ₗ
        LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ) =
      (LinearEquiv.prodAssoc ℝ _ _ _).toLinearMap ∘ₗ
        (((hX₁.stableNormal φq (hY.flow (-x.1) x.2)).comp
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hY.flow (-x.1)) x.2).comp (hX₀.unstableFrame φp x.2))).prod
          ((hX₂.stableNormal φr (hY.flow (-x.1) x.2)).comp
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hY.flow (-x.1)) x.2).comp
              (hX₀.unstableFrame φp x.2)))).toLinearMap.prod
          (hX₀.pairComparison hX₃ φp φs x.2).toLinearMap := by
  refine LinearMap.ext fun v ↦ ?_
  have hd := MDifferentiableAt.mfderiv_apply_inr_eq_of_eventuallyEq
    (τ := fun y : ℝ × M ↦ hY.flow (-y.1) y.2) (g := hY.flow (-x.1))
    ((hY.contMDiff_flow_neg_fst.mdifferentiable (by simp)) (x.1, x.2)) .rfl
    (hX₀.unstableFrame φp x.2 v)
  refine (morseTreeComparison_apply_of_neg _ _ _ _ _ _ _ _ _ _ hx (0, v)).trans ?_
  dsimp only
  rw [hd]
  -- The composites and products of linear maps evaluate by definition.
  exact Prod.ext rfl (Prod.ext rfl (pairComparison_apply ..).symm)

/-- **The comparison map of the inner vertex near a broken tree.** Let `uₙ → v` and
`Φ_Y^{Tₙ}(uₙ) → w` with `Tₙ → ∞`, for a point `v` of `W^u_{X₀}(p) ∩ W^s_Y(e)` and a point `w` of the
Y-slice of `(Y; X₁, X₂)` from `e` to `q` and `r`. Then the normal coordinates of the two leaves at
`Φ_Y^{Tₙ}(uₙ)`, along the image of the unstable frame of `W^u_{X₀}(p)`, rescaled by `e^{-Tₙ}`, tend
to the comparison map of the Y-flow line at `w` after that of the pair `(X₀, Y)` at `v`. -/
private theorem tendsto_exp_smul_prod_stableNormal_comp {φe : MorseChart E g e}
    (hφp : ∀ y ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source, φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hφr : ∀ y ∈ φr.toChart.source, φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
    (hφe : ∀ y ∈ φe.toChart.source, φe.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φe.toChart y (Y y)) =
      fun i ↦ -(φe.weight i * φe.coord (φe.toChart y) i))
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg : IsMorse 𝓘(ℝ, E) g) {v w : M}
    (hv : v ∈ hX₀.flow.unstableSet p ∩ hY.flow.stableSet e) (hw : w ∈ hY.morseYSlice hX₁ hX₂ e q r)
    {ι : Type*} {l : Filter ι} {u : ι → M} {T : ι → ℝ} (hT : Tendsto T l atTop)
    (hu : Tendsto u l (𝓝 v)) (hu' : Tendsto (fun n ↦ hY.flow (T n) (u n)) l (𝓝 w))
    (hup : ∀ᶠ n in l, u n ∈ hX₀.flow.unstableSet p)
    (huq : ∀ᶠ n in l, hY.flow (T n) (u n) ∈ hX₁.flow.stableSet q)
    (hur : ∀ᶠ n in l, hY.flow (T n) (u n) ∈ hX₂.flow.stableSet r) :
    Tendsto (fun n ↦ Real.exp (-T n) •
        ((hX₁.stableNormal φq (hY.flow (T n) (u n))).comp
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hY.flow (T n)) (u n)).comp
              (hX₀.unstableFrame φp (u n)))).prod
          ((hX₂.stableNormal φr (hY.flow (T n) (u n))).comp
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hY.flow (T n)) (u n)).comp
              (hX₀.unstableFrame φp (u n))))) l
      (𝓝 ((hY.morseYComparison hX₁ hX₂ φe φq φr w).comp (hX₀.pairComparison hY φp φe v))) := by
  obtain ⟨hwe, hwq, hwr⟩ := (hY.mem_morseYSlice hX₁ hX₂).1 hw
  have h₁ := tendsto_exp_smul_stableNormal_comp_mfderiv_flow_of_targetBroken hφp hφe hf₀ hg hφq hv
    ⟨hwe, hwq⟩ hu hup hT hu' huq
  have h₂ := tendsto_exp_smul_stableNormal_comp_mfderiv_flow_of_targetBroken hφp hφe hf₀ hg hφr hv
    ⟨hwe, hwr⟩ hu hup hT hu' hur
  rw [morseYComparison_eq_prod]
  exact ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.tendsto _).comp (h₁.prodMk_nhds h₂)

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X₁ y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₂ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφs : ∀ y ∈ φs.toChart.source,
    φs.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φs.toChart y (X₃ y)) =
      fun i ↦ -(φs.weight i * φs.coord (φs.toChart y) i))
include hφp hφq hφr hφs

/-- **The sign of a long tree of the second shape.** Let `(X₀; X₁, Y')` and `(Y'; X₂, X₃)` be
Morse–Smale triples, with `f₀` and `g'` Morse, and let `v` and `w` be the vertices of a tree from
`p` to `q`, `r` and `s` broken along the internal edge of the second shape at `e`, with
`ind p = ind q + ind e` and `ind e = ind r + ind s`. Let `(tₙ, uₙ)` be trees of the tree slice with
`tₙ → ∞`, `uₙ → v` and `Φ_{Y'}^{tₙ}(uₙ) → w`. Then eventually the comparison map at `(tₙ, uₙ)`
restricts to an isomorphism on `0 × Vp`, and the sign of the tree at fixed length is the product of
the signs of the Y-flow lines at `v` and at `w`, for any orientation `oₑ` of the unstable manifold
of `Y'` at `e`. -/
theorem eventually_bijective_and_morseTreeFixedLengthSign_eq_atTop {φe : MorseChart E g' e}
    (hφe : ∀ y ∈ φe.toChart.source,
      φe.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φe.toChart y (Y' y)) =
        fun i ↦ -(φe.weight i * φe.coord (φe.toChart y) i))
    (hR : IsMorseSmaleTriple hX₀ hX₁ hY') (hR' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg' : IsMorse 𝓘(ℝ, E) g')
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (oₑ : Orientation ℝ ({i // φe.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) g' e)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hpe : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g' e)
    (her : manifoldMorseIndex 𝓘(ℝ, E) g' e =
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) {v w : M}
    (hv : v ∈ hX₀.morseYSlice hX₁ hY' p q e) (hw : w ∈ hY'.morseYSlice hX₂ hX₃ e r s)
    {ι : Type*} {l : Filter ι} {x : ι → ℝ × M}
    (hx : ∀ᶠ n in l, x n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hT : Tendsto (fun n ↦ (x n).1) l atTop) (hxv : Tendsto (fun n ↦ (x n).2) l (𝓝 v))
    (hxw : Tendsto (fun n ↦ hY'.flow (x n).1 (x n).2) l (𝓝 w)) :
    ∀ᶠ n in l, Bijective
        ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (x n)).toLinearMap ∘ₗ
          LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) ∧
      hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk (x n) =
        hX₀.morseYSign hX₁ hY' φp φq φe o₀ o₁ oₑ hpe v *
          hY'.morseYSign hX₂ hX₃ φe φr φs oₑ o₂ o₃ her w := by
  obtain ⟨hvp, hvq, hve⟩ := (hX₀.mem_morseYSlice hX₁ hY').1 hv
  have hx₀ := hT.eventually_ge_atTop 0
  have hmem : ∀ᶠ n in l, (x n).2 ∈ hX₀.flow.unstableSet p ∧ (x n).2 ∈ hX₁.flow.stableSet q ∧
      hY'.flow (x n).1 (x n).2 ∈ hX₂.flow.stableSet r ∧
        hY'.flow (x n).1 (x n).2 ∈ hX₃.flow.stableSet s := by
    filter_upwards [hx, hx₀] with n hn hn₀
    exact (hX₀.mk_mem_morseTreeSlice_iff_of_nonneg hX₁ hX₂ hX₃ hY hY' hn₀).1 hn
  -- The comparison maps, rescaled by `e^{-T}` in the last two leaves, converge to an isomorphism.
  have hA : Tendsto (fun n ↦ hX₀.pairComparison hX₁ φp φq (x n).2) l
      (𝓝 (hX₀.pairComparison hX₁ φp φq v)) :=
    (continuousWithinAt_pairComparison hφp hφq hf₀ ⟨hvp, hvq⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hxv, hmem.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩⟩)
  have hB := tendsto_exp_smul_prod_stableNormal_comp hφp hφr hφs hφe hf₀ hg' ⟨hvp, hve⟩ hw hT hxv
    hxw (hmem.mono fun _ hn ↦ hn.1) (hmem.mono fun _ hn ↦ hn.2.2.1)
    (hmem.mono fun _ hn ↦ hn.2.2.2)
  have hbv := hR.bijective_morseYComparison hφp hφq hφe hf₀ hpe hv
  have hbw := hR'.bijective_morseYComparison hφe hφr hφs hg' her hw
  rw [morseYComparison_eq_prod] at hbv
  filter_upwards [eventually_linearMapSign_prod_eq_mul_right o₀ o₁ oₑ
    (o₂.prod o₃ φr.finrank_negativeWeight_fun φs.finrank_negativeWeight_fun)
    φp.finrank_negativeWeight_fun φq.finrank_negativeWeight_fun φe.finrank_negativeWeight_fun
    (φr.finrank_negativeWeight_fun_prod φs) hpe.symm her.symm (Nat.add_left_cancel hk).symm hbv hbw
    (fun n ↦ Real.exp_pos (-(x n).1)) hA hB, hx₀] with n ⟨hn, hsign⟩ hn₀
  rw [morseTreeFixedLengthSign_def, morseTreeComparison_comp_inr_of_nonneg hn₀, morseYSign_def,
    morseYSign_def, morseYComparison_eq_prod]
  exact ⟨hn, hsign⟩

/-- **The sign of a long tree of the first shape.** Let `(X₀; Y, X₃)` and `(Y; X₁, X₂)` be
Morse–Smale triples, with `f₀` and `g` Morse, and let `v` and `w` be the vertices of a tree from
`p` to `q`, `r` and `s` broken along the internal edge of the first shape at `e`, with
`ind p = ind e + ind s` and `ind e = ind q + ind r`. Let `(tₙ, uₙ)` be trees of the tree slice with
`tₙ → -∞`, `uₙ → v` and `Φ_Y^{-tₙ}(uₙ) → w`. Then eventually the comparison map at `(tₙ, uₙ)`
restricts to an isomorphism on `0 × Vp`, and the sign of the tree at fixed length is the product of
the signs of the Y-flow lines at `v` and at `w`, for any orientation `oₑ` of the unstable manifold
of `Y` at `e`. -/
theorem eventually_bijective_and_morseTreeFixedLengthSign_eq_atBot {φe : MorseChart E g e}
    (hφe : ∀ y ∈ φe.toChart.source,
      φe.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φe.toChart y (Y y)) =
        fun i ↦ -(φe.weight i * φe.coord (φe.toChart y) i))
    (hL : IsMorseSmaleTriple hX₀ hY hX₃) (hL' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hg : IsMorse 𝓘(ℝ, E) g)
    (o₀ : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (o₁ : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ q)))
    (o₂ : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₂ r)))
    (o₃ : Orientation ℝ ({i // φs.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (oₑ : Orientation ℝ ({i // φe.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) g e)))
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
      (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
    (hpe : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) g e + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (heq : manifoldMorseIndex 𝓘(ℝ, E) g e =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) {v w : M}
    (hv : v ∈ hX₀.morseYSlice hY hX₃ p e s) (hw : w ∈ hY.morseYSlice hX₁ hX₂ e q r)
    {ι : Type*} {l : Filter ι} {x : ι → ℝ × M}
    (hx : ∀ᶠ n in l, x n ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s)
    (hT : Tendsto (fun n ↦ (x n).1) l atBot) (hxv : Tendsto (fun n ↦ (x n).2) l (𝓝 v))
    (hxw : Tendsto (fun n ↦ hY.flow (-(x n).1) (x n).2) l (𝓝 w)) :
    ∀ᶠ n in l, Bijective
        ((hX₀.morseTreeComparison hX₁ hX₂ hX₃ hY hY' φp φq φr φs (x n)).toLinearMap ∘ₗ
          LinearMap.inr ℝ ℝ ({i // φp.weight i < 0} → ℝ)) ∧
      hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' φp φq φr φs o₀ o₁ o₂ o₃ hk (x n) =
        hX₀.morseYSign hY hX₃ φp φe φs o₀ oₑ o₃ hpe v *
          hY.morseYSign hX₁ hX₂ φe φq φr oₑ o₁ o₂ heq w := by
  obtain ⟨hvp, hve, hvs⟩ := (hX₀.mem_morseYSlice hY hX₃).1 hv
  have hx₀ := hT.eventually_lt_atBot 0
  have hmem : ∀ᶠ n in l, (x n).2 ∈ hX₀.flow.unstableSet p ∧ (x n).2 ∈ hX₃.flow.stableSet s ∧
      hY.flow (-(x n).1) (x n).2 ∈ hX₁.flow.stableSet q ∧
        hY.flow (-(x n).1) (x n).2 ∈ hX₂.flow.stableSet r := by
    filter_upwards [hx, hx₀] with n hn hn₀
    exact (hX₀.mk_mem_morseTreeSlice_iff_of_nonpos hX₁ hX₂ hX₃ hY hY' hn₀.le).1 hn
  -- The comparison maps, rescaled by `e^{-T}` in the first two leaves, converge to an isomorphism.
  have hA : Tendsto (fun n ↦ hX₀.pairComparison hX₃ φp φs (x n).2) l
      (𝓝 (hX₀.pairComparison hX₃ φp φs v)) :=
    (continuousWithinAt_pairComparison hφp hφs hf₀ ⟨hvp, hvs⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hxv, hmem.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩⟩)
  have hB := tendsto_exp_smul_prod_stableNormal_comp hφp hφq hφr hφe hf₀ hg ⟨hvp, hve⟩ hw
    (tendsto_neg_atBot_atTop.comp hT) hxv hxw (hmem.mono fun _ hn ↦ hn.1)
    (hmem.mono fun _ hn ↦ hn.2.2.1) (hmem.mono fun _ hn ↦ hn.2.2.2)
  have hbv := hL.bijective_morseYComparison hφp hφe hφs hf₀ hpe hv
  have hbw := hL'.bijective_morseYComparison hφe hφq hφr hg heq hw
  rw [morseYComparison_eq_prod] at hbv
  filter_upwards [eventually_linearMapSign_prod_eq_mul_left o₀ oₑ
    (o₁.prod o₂ φq.finrank_negativeWeight_fun φr.finrank_negativeWeight_fun) o₃
    φp.finrank_negativeWeight_fun φe.finrank_negativeWeight_fun
    (φq.finrank_negativeWeight_fun_prod φr) φs.finrank_negativeWeight_fun hpe.symm heq.symm
    (by omega) hbv hbw (fun n ↦ Real.exp_pos (- -(x n).1)) hA hB, hx₀] with n ⟨hn, hsign⟩ hn₀
  rw [morseTreeFixedLengthSign_def, morseTreeComparison_comp_inr_of_neg hn₀, morseYSign_def,
    morseYSign_def, morseYComparison_eq_prod]
  exact ⟨(LinearEquiv.prodAssoc ℝ _ _ _).bijective.comp hn,
    (linearMapSign_prodAssoc_comp o₀ o₁ o₂ o₃ _ _ _ _ _ _ _ _).trans hsign⟩

end Sign

/-! ### The signs of the broken trees -/

section BrokenSign

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
  (hY : IsAdaptedPseudoGradient g Y) (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  (𝔬₂ : MorseOrientation f₂ X₂) (𝔬₃ : MorseOrientation f₃ X₃) (𝔬ₑ : MorseOrientation g Y)
  (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
  (r : criticalPoints 𝓘(ℝ, E) f₂) (s : criticalPoints 𝓘(ℝ, E) f₃)

/-- The **sign of a tree broken along the internal edge of the first shape** `x = (e, v, w)` from
`p` to `q`, `r` and `s`: the product of the sign of the Y-flow line of `(X₀; Y, X₃)` from `p` to `e`
and `s` with vertex `v` and the sign of the Y-flow line of `(Y; X₁, X₂)` from `e` to `q` and `r`
with vertex `w`, when `ind p = ind e + ind s` and `ind e = ind q + ind r`, and `0` otherwise. -/
noncomputable def morseLeftBrokenTreeSign (x : criticalPoints 𝓘(ℝ, E) g × M × M) : ℤ :=
  if h : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) g x.1 + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
      manifoldMorseIndex 𝓘(ℝ, E) g x.1 =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r then
    hX₀.morseYSign hY hX₃ (𝔬₀.chart p) (𝔬ₑ.chart x.1) (𝔬₃.chart s) (𝔬₀.orientation p)
        (𝔬ₑ.orientation x.1) (𝔬₃.orientation s) h.1 x.2.1 *
      hY.morseYSign hX₁ hX₂ (𝔬ₑ.chart x.1) (𝔬₁.chart q) (𝔬₂.chart r) (𝔬ₑ.orientation x.1)
        (𝔬₁.orientation q) (𝔬₂.orientation r) h.2 x.2.2
  else 0

/-- The **sign of a tree broken along the internal edge of the second shape** `x = (e, v, w)` from
`p` to `q`, `r` and `s`: the product of the sign of the Y-flow line of `(X₀; X₁, Y)` from `p` to `q`
and `e` with vertex `v` and the sign of the Y-flow line of `(Y; X₂, X₃)` from `e` to `r` and `s`
with vertex `w`, when `ind p = ind q + ind e` and `ind e = ind r + ind s`, and `0` otherwise. -/
noncomputable def morseRightBrokenTreeSign (x : criticalPoints 𝓘(ℝ, E) g × M × M) : ℤ :=
  if h : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g x.1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) g x.1 =
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s then
    hX₀.morseYSign hX₁ hY (𝔬₀.chart p) (𝔬₁.chart q) (𝔬ₑ.chart x.1) (𝔬₀.orientation p)
        (𝔬₁.orientation q) (𝔬ₑ.orientation x.1) h.1 x.2.1 *
      hY.morseYSign hX₂ hX₃ (𝔬ₑ.chart x.1) (𝔬₂.chart r) (𝔬₃.chart s) (𝔬ₑ.orientation x.1)
        (𝔬₂.orientation r) (𝔬₃.orientation s) h.2 x.2.2
  else 0

variable {hX₀ hX₁ hX₂ hX₃ hY 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ p q r s} {x : criticalPoints 𝓘(ℝ, E) g × M × M}

/-- When the indices fit, the sign of a tree broken along the internal edge of the first shape is
the product of the signs of its two Y-flow lines. -/
theorem morseLeftBrokenTreeSign_of_morseIndex_eq
    (hpe : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) g x.1 + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)
    (heq : manifoldMorseIndex 𝓘(ℝ, E) g x.1 =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :
    hX₀.morseLeftBrokenTreeSign hX₁ hX₂ hX₃ hY 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ p q r s x =
      hX₀.morseYSign hY hX₃ (𝔬₀.chart p) (𝔬ₑ.chart x.1) (𝔬₃.chart s) (𝔬₀.orientation p)
          (𝔬ₑ.orientation x.1) (𝔬₃.orientation s) hpe x.2.1 *
        hY.morseYSign hX₁ hX₂ (𝔬ₑ.chart x.1) (𝔬₁.chart q) (𝔬₂.chart r) (𝔬ₑ.orientation x.1)
          (𝔬₁.orientation q) (𝔬₂.orientation r) heq x.2.2 :=
  dite_eq_left ⟨hpe, heq⟩

/-- The sign of a tree broken along the internal edge of the first shape is `0` unless
`ind p = ind e + ind s` and `ind e = ind q + ind r`. -/
theorem morseLeftBrokenTreeSign_of_not_morseIndex_eq
    (h : ¬(manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) g x.1 + manifoldMorseIndex 𝓘(ℝ, E) f₃ s ∧
      manifoldMorseIndex 𝓘(ℝ, E) g x.1 =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r)) :
    hX₀.morseLeftBrokenTreeSign hX₁ hX₂ hX₃ hY 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ p q r s x = 0 :=
  dite_eq_right h

/-- When the indices fit, the sign of a tree broken along the internal edge of the second shape is
the product of the signs of its two Y-flow lines. -/
theorem morseRightBrokenTreeSign_of_morseIndex_eq
    (hpe : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g x.1)
    (her : manifoldMorseIndex 𝓘(ℝ, E) g x.1 =
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :
    hX₀.morseRightBrokenTreeSign hX₁ hX₂ hX₃ hY 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ p q r s x =
      hX₀.morseYSign hX₁ hY (𝔬₀.chart p) (𝔬₁.chart q) (𝔬ₑ.chart x.1) (𝔬₀.orientation p)
          (𝔬₁.orientation q) (𝔬ₑ.orientation x.1) hpe x.2.1 *
        hY.morseYSign hX₂ hX₃ (𝔬ₑ.chart x.1) (𝔬₂.chart r) (𝔬₃.chart s) (𝔬ₑ.orientation x.1)
          (𝔬₂.orientation r) (𝔬₃.orientation s) her x.2.2 :=
  dite_eq_left ⟨hpe, her⟩

/-- The sign of a tree broken along the internal edge of the second shape is `0` unless
`ind p = ind q + ind e` and `ind e = ind r + ind s`. -/
theorem morseRightBrokenTreeSign_of_not_morseIndex_eq
    (h : ¬(manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g x.1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) g x.1 =
        manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)) :
    hX₀.morseRightBrokenTreeSign hX₁ hX₂ hX₃ hY 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ p q r s x = 0 :=
  dite_eq_right h

/-- **The composite of two integral diagonals counts trees broken along the internal edge of the
first shape.** When the Y-slices of the two Y-flow lines are finite, the sum of the signs of these
broken trees from `p` to `q`, `r` and `s` is the coefficient `∑ₑ Δ(p; e, s) Δ'(e; q, r)` of the
integral Morse diagonals `Δ` of `(X₀; Y, X₃)` and `Δ'` of `(Y; X₁, X₂)`. -/
theorem finsum_mem_morseLeftBrokenTreeSign (hg : IsMorse 𝓘(ℝ, E) g)
    (hS : ∀ e : criticalPoints 𝓘(ℝ, E) g, manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) g e + manifoldMorseIndex 𝓘(ℝ, E) f₃ s →
        (hX₀.morseYSlice hY hX₃ p e s).Finite)
    (hS' : ∀ e : criticalPoints 𝓘(ℝ, E) g, manifoldMorseIndex 𝓘(ℝ, E) g e =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r →
        (hY.morseYSlice hX₁ hX₂ e q r).Finite) :
    ∑ᶠ x ∈ morseLeftBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hY hX₃)
        (hY.morseYSlice hX₁ hX₂) p q r s,
        hX₀.morseLeftBrokenTreeSign hX₁ hX₂ hX₃ hY 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ p q r s x =
      ∑ᶠ e, hX₀.signedMorseDiagonalCoeff hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ p e s *
        hY.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ e q r := by
  have := hg.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g)
  -- Sort the broken trees by their critical point `e`.
  refine Eq.trans ?_ ((finsum_mem_setOf_and_and_mem_and_mem hS hS'
    (fun _ ↦ signedMorseDiagonalCoeff_eq_finsum_mem)
    (fun _ ↦ signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne)
    (fun _ ↦ signedMorseDiagonalCoeff_eq_finsum_mem)
    (fun _ ↦ signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne)).trans
    (finsum_eq_sum_of_fintype _).symm)
  refine finsum_mem_congr (Set.ext fun _ ↦ mem_morseLeftBrokenTreeSet) fun x hx ↦ ?_
  obtain ⟨hpe, heq, -⟩ := hx
  rw [morseLeftBrokenTreeSign_of_morseIndex_eq hpe heq, dite_eq_left hpe, dite_eq_left heq]

/-- **The composite of two integral diagonals counts trees broken along the internal edge of the
second shape.** When the Y-slices of the two Y-flow lines are finite, the sum of the signs of these
broken trees from `p` to `q`, `r` and `s` is the coefficient `∑ₑ Δ(p; q, e) Δ'(e; r, s)` of the
integral Morse diagonals `Δ` of `(X₀; X₁, Y)` and `Δ'` of `(Y; X₂, X₃)`. -/
theorem finsum_mem_morseRightBrokenTreeSign (hg : IsMorse 𝓘(ℝ, E) g)
    (hS : ∀ e : criticalPoints 𝓘(ℝ, E) g, manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g e →
        (hX₀.morseYSlice hX₁ hY p q e).Finite)
    (hS' : ∀ e : criticalPoints 𝓘(ℝ, E) g, manifoldMorseIndex 𝓘(ℝ, E) g e =
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s →
        (hY.morseYSlice hX₂ hX₃ e r s).Finite) :
    ∑ᶠ x ∈ morseRightBrokenTreeSet f₀ f₁ f₂ f₃ g (hX₀.morseYSlice hX₁ hY)
        (hY.morseYSlice hX₂ hX₃) p q r s,
        hX₀.morseRightBrokenTreeSign hX₁ hX₂ hX₃ hY 𝔬₀ 𝔬₁ 𝔬₂ 𝔬₃ 𝔬ₑ p q r s x =
      ∑ᶠ e, hX₀.signedMorseDiagonalCoeff hX₁ hY 𝔬₀ 𝔬₁ 𝔬ₑ p q e *
        hY.signedMorseDiagonalCoeff hX₂ hX₃ 𝔬ₑ 𝔬₂ 𝔬₃ e r s := by
  have := hg.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) g)
  -- Sort the broken trees by their critical point `e`.
  refine Eq.trans ?_ ((finsum_mem_setOf_and_and_mem_and_mem hS hS'
    (fun _ ↦ signedMorseDiagonalCoeff_eq_finsum_mem)
    (fun _ ↦ signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne)
    (fun _ ↦ signedMorseDiagonalCoeff_eq_finsum_mem)
    (fun _ ↦ signedMorseDiagonalCoeff_eq_zero_of_manifoldMorseIndex_ne)).trans
    (finsum_eq_sum_of_fintype _).symm)
  refine finsum_mem_congr (Set.ext fun _ ↦ mem_morseRightBrokenTreeSet) fun x hx ↦ ?_
  obtain ⟨hpe, her, -⟩ := hx
  rw [morseRightBrokenTreeSign_of_morseIndex_eq hpe her, dite_eq_left hpe, dite_eq_left her]

end BrokenSign

/-! ### The signed count of the trees of a large length -/

section Count

variable (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (𝔬₂ : MorseOrientation f₂ X₂)
  (𝔬₃ : MorseOrientation f₃ X₃) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (h₂ : hX₂.IsMorseSmale) (h₃ : hX₃.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂) (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
  {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
  {r : criticalPoints 𝓘(ℝ, E) f₂} {s : criticalPoints 𝓘(ℝ, E) f₃}
  (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + (manifoldMorseIndex 𝓘(ℝ, E) f₁ q +
    (manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s)))
include h₀ h₁ h₂ h₃ hf₀ hf₁ hf₂ hf₃

/-- **The signed count of the trees of a large signed length.** Let `X₀`, `X₁`, `X₂`, `X₃` and `Y'`
be Morse–Smale pseudo-gradients adapted to Morse functions, with orientation data and Morse–Smale
triples `(X₀; X₁, Y')` and `(Y'; X₂, X₃)`, and let `ind p = ind q + ind r + ind s`. Then for all
large `T` the trees from `p` to `q`, `r` and `s` of signed length `T`, counted with their signs at
fixed length, are as many as the coefficient `∑ₑ Δ(p; q, e) Δ'(e; r, s)` of the composite of the
integral Morse diagonals `Δ` of `(X₀; X₁, Y')` and `Δ'` of `(Y'; X₂, X₃)`, the coefficient of the
bracketing `a ∪ (b ∪ c)` of the integral Morse cup product. -/
theorem eventually_finsum_mem_morseTreeFixedLengthSign_atTop (𝔬ₑ : MorseOrientation g' Y')
    (hR : IsMorseSmaleTriple hX₀ hX₁ hY') (hR' : IsMorseSmaleTriple hY' hX₂ hX₃)
    (hY's : hY'.IsMorseSmale) (hg' : IsMorse 𝓘(ℝ, E) g') :
    ∀ᶠ T in atTop, ∑ᶠ v ∈ {v | (T, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s},
        hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
          (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
          (𝔬₃.orientation s) hk (T, v) =
      ∑ᶠ e, hX₀.signedMorseDiagonalCoeff hX₁ hY' 𝔬₀ 𝔬₁ 𝔬ₑ p q e *
        hY'.signedMorseDiagonalCoeff hX₂ hX₃ 𝔬ₑ 𝔬₂ 𝔬₃ e r s := by
  have hS (e : criticalPoints 𝓘(ℝ, E) g') (he : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) g' e) :=
    hR.finite_morseYSlice h₀ h₁ hY's hf₀ hf₁ hg' he.le
  have hS' (e : criticalPoints 𝓘(ℝ, E) g') (he : manifoldMorseIndex 𝓘(ℝ, E) g' e =
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :=
    hR'.finite_morseYSlice hY's h₂ h₃ hg' hf₂ hf₃ he.le
  rw [← finsum_mem_morseRightBrokenTreeSign hg' hS hS']
  have : Nonempty M := ⟨p⟩
  refine eventually_finsum_mem_eq_finsum_mem_of_glue (x := Prod.snd)
    (j := fun t v ↦ (v, hY'.flow t v)) (finite_morseRightBrokenTreeSet hg' p q r s hS hS')
    injOn_snd_morseRightBrokenTreeSet (fun b hb ↦ ?_) fun W hW ↦
      eventually_forall_mk_mem_morseTreeSlice_exists_mem_morseRightBrokenTreeSet hR hR' h₀ h₁ h₂
        h₃ hY's hf₀ hf₁ hf₂ hf₃ hg' (by omega) hW
  -- Glue at the broken tree `b`; the sign of the glued trees is that of `b`.
  obtain ⟨u, hu, hu', -, Nv, hNv, Nw, hNw, hsing⟩ :=
    exists_tendsto_eventually_eq_singleton_of_mem_morseRightBrokenTreeSet (hY := hY) hR hR' hf₀
      hg' hb
  obtain ⟨hpe, her, hv, hw⟩ := mem_morseRightBrokenTreeSet.1 hb
  refine ⟨u, hu.prodMk_nhds hu', ⟨Nv ×ˢ Nw, prod_mem_nhds hNv hNw, hsing⟩, ?_⟩
  have hmem : ∀ᶠ t in atTop, (t, u t) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s :=
    hsing.mono fun t ht ↦ (ht.symm ▸ mem_singleton (u t) : u t ∈ {u' | _ ∧ _}).1
  rw [morseRightBrokenTreeSign_of_morseIndex_eq hpe her]
  exact (eventually_bijective_and_morseTreeFixedLengthSign_eq_atTop (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s)
    (𝔬ₑ.coord_mfderiv_chart b.1) hR hR' hf₀ hg' _ _ _ _ _ hk hpe her hv hw hmem tendsto_id hu
    hu').mono fun _ ht ↦ ht.2

/-- **The signed count of the trees of a very negative signed length.** Let `X₀`, `X₁`, `X₂`, `X₃`
and `Y` be Morse–Smale pseudo-gradients adapted to Morse functions, with orientation data and
Morse–Smale triples `(X₀; Y, X₃)` and `(Y; X₁, X₂)`, and let `ind p = ind q + ind r + ind s`. Then
for all `t` negative enough the trees from `p` to `q`, `r` and `s` of signed length `t`, counted
with their signs at fixed length, are as many as the coefficient `∑ₑ Δ(p; e, s) Δ'(e; q, r)` of the
composite of the integral Morse diagonals `Δ` of `(X₀; Y, X₃)` and `Δ'` of `(Y; X₁, X₂)`, the
coefficient of the bracketing `(a ∪ b) ∪ c` of the integral Morse cup product. -/
theorem eventually_finsum_mem_morseTreeFixedLengthSign_atBot (𝔬ₑ : MorseOrientation g Y)
    (hL : IsMorseSmaleTriple hX₀ hY hX₃) (hL' : IsMorseSmaleTriple hY hX₁ hX₂)
    (hYs : hY.IsMorseSmale) (hg : IsMorse 𝓘(ℝ, E) g) :
    ∀ᶠ t in atBot, ∑ᶠ v ∈ {v | (t, v) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s},
        hX₀.morseTreeFixedLengthSign hX₁ hX₂ hX₃ hY hY' (𝔬₀.chart p) (𝔬₁.chart q) (𝔬₂.chart r)
          (𝔬₃.chart s) (𝔬₀.orientation p) (𝔬₁.orientation q) (𝔬₂.orientation r)
          (𝔬₃.orientation s) hk (t, v) =
      ∑ᶠ e, hX₀.signedMorseDiagonalCoeff hY hX₃ 𝔬₀ 𝔬ₑ 𝔬₃ p e s *
        hY.signedMorseDiagonalCoeff hX₁ hX₂ 𝔬ₑ 𝔬₁ 𝔬₂ e q r := by
  have hS (e : criticalPoints 𝓘(ℝ, E) g) (he : manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
      manifoldMorseIndex 𝓘(ℝ, E) g e + manifoldMorseIndex 𝓘(ℝ, E) f₃ s) :=
    hL.finite_morseYSlice h₀ hYs h₃ hf₀ hg hf₃ he.le
  have hS' (e : criticalPoints 𝓘(ℝ, E) g) (he : manifoldMorseIndex 𝓘(ℝ, E) g e =
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q + manifoldMorseIndex 𝓘(ℝ, E) f₂ r) :=
    hL'.finite_morseYSlice hYs h₁ h₂ hg hf₁ hf₂ he.le
  rw [← finsum_mem_morseLeftBrokenTreeSign hg hS hS']
  have : Nonempty M := ⟨p⟩
  refine eventually_finsum_mem_eq_finsum_mem_of_glue (x := Prod.snd)
    (j := fun t v ↦ (v, hY.flow (-t) v)) (finite_morseLeftBrokenTreeSet hg p q r s hS hS')
    injOn_snd_morseLeftBrokenTreeSet (fun b hb ↦ ?_) fun W hW ↦
      eventually_forall_mk_mem_morseTreeSlice_exists_mem_morseLeftBrokenTreeSet hL hL' h₀ h₁ h₂
        h₃ hYs hf₀ hf₁ hf₂ hf₃ hg (by omega) hW
  -- Glue at the broken tree `b`; the sign of the glued trees is that of `b`.
  obtain ⟨u, hu, hu', -, Nv, hNv, Nw, hNw, hsing⟩ :=
    exists_tendsto_eventually_eq_singleton_of_mem_morseLeftBrokenTreeSet (hY' := hY') hL hL' hf₀
      hg hb
  obtain ⟨hpe, heq, hv, hw⟩ := mem_morseLeftBrokenTreeSet.1 hb
  refine ⟨u, hu.prodMk_nhds hu', ⟨Nv ×ˢ Nw, prod_mem_nhds hNv hNw, hsing⟩, ?_⟩
  have hmem : ∀ᶠ t in atBot, (t, u t) ∈ hX₀.morseTreeSlice hX₁ hX₂ hX₃ hY hY' p q r s :=
    hsing.mono fun t ht ↦ (ht.symm ▸ mem_singleton (u t) : u t ∈ {u' | _ ∧ _}).1
  rw [morseLeftBrokenTreeSign_of_morseIndex_eq hpe heq]
  exact (eventually_bijective_and_morseTreeFixedLengthSign_eq_atBot (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) (𝔬₂.coord_mfderiv_chart r) (𝔬₃.coord_mfderiv_chart s)
    (𝔬ₑ.coord_mfderiv_chart b.1) hL hL' hf₀ hg _ _ _ _ _ hk hpe heq hv hw hmem tendsto_id hu
    hu').mono fun _ ht ↦ ht.2

end Count

end IsAdaptedPseudoGradient

end TauCeti
