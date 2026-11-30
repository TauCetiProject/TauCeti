/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Action
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.BasisChange
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# The action on the smooth vectors is jointly continuous

Let `π` be a strongly continuous representation of a real Lie group `G` on a real Banach space
`V` (the orbit maps `g ↦ π(g) v` are continuous), and let `b` be a real basis of the Lie algebra.
This file proves that the action of `G` on `LieSmoothSpace I π b`, the smooth vectors with the
topology of the word seminorms `P_k`, is jointly continuous, and transfers this to the word
seminorms along any spanning family by `ContRepresentation.LieSmoothSpace.changeFamilyCLE`.

Two estimates give this.

* **Local equicontinuity.** On a compact set `K ⊆ G` the operators `π(g)` are uniformly bounded
  (Banach–Steinhaus, `ContRepresentation.exists_norm_apply_le_of_isCompact`), and the coordinates
  of `Ad(g⁻¹) b_j` in the basis `b` are bounded, since `Ad` is continuous
  (`TauCeti.Lie.continuous_repr_Ad`). With
  `P^b_k(π(g) v) ≤ C P^{Ad(g⁻¹) b}_k(v)` and the comparison of word seminorms of two families this
  gives `P_k(π(g) v) ≤ C M^k P_k(v)` for `g ∈ K`.
* **Continuity of orbits at the identity.** By `dπ(b_w) π(g) = π(g) dπ((Ad(g⁻¹) b)_w)`, it suffices
  that `dπ((Ad(g⁻¹) b)_w) v → dπ(b_w) v` in every `P_k` as `g → 1`. This follows by induction on
  the word `w` from `Ad(g⁻¹) b_i → b_i` and the derivative estimate
  `P_k(dπ(Y) u) ≤ (∑ j, |b.repr Y j|) P_{k+1}(u)`.

## Main results

* `ContRepresentation.exists_wordSeminorm_lieSmoothVectorsAction_le_of_isCompact`: on a compact
  set the operators `π(g)` are equicontinuous for the word seminorms along a basis.
* `ContRepresentation.tendsto_wordSeminorm_lieSmoothVectorsAction_sub`: for a smooth vector `v`,
  `P_k(π(g) v − v) → 0` as `g → 1`.
* `ContRepresentation.LieSmoothSpace.continuous_contRepresentation_basis`: the action
  `G × LieSmoothSpace I π b → LieSmoothSpace I π b` is jointly continuous.
* `ContRepresentation.LieSmoothSpace.continuous_contRepresentation`: the same for the word
  seminorms along any family `X` spanning the Lie algebra, by change of family.
* `ContRepresentation.LieSmoothSpace.continuous_contRepresentation_apply`: the orbit maps of the
  action on `LieSmoothSpace I π X` are continuous.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), §§2.1–2.4.
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology

open Filter

namespace ContRepresentation

open TauCeti TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι : Type*} [Fintype ι]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

omit [BoundarylessManifold I G] in
/-- The constant `1 + ∑ j, ∑ i, |b.repr (Ad(g⁻¹) b_j) i|` of the comparison of the word seminorms
along `b` and along `Ad(g⁻¹) b` is continuous in `g`. -/
private theorem continuous_one_add_sum_abs_repr_Ad_inv
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G)) :
    Continuous fun g : G ↦ 1 + ∑ j, ∑ i, |b.repr (Ad (I := I) g⁻¹ (b j)) i| :=
  continuous_const.add <| continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun i _ ↦
    ((continuous_repr_Ad b (b j) i).comp (topologicalGroup_of_lieGroup I ∞).continuous_inv).abs

variable [CompleteSpace V]

/-- **Local equicontinuity on the smooth vectors.** For a strongly continuous representation on a
Banach space, a real basis `b` of the Lie algebra and a compact set `K ⊆ G`, there are constants
`C, M` with `P_k(π(g) v) ≤ C M^k P_k(v)` for every `g ∈ K`, every `k` and every smooth vector
`v`, where `P_k` are the word seminorms along `b`. -/
theorem exists_wordSeminorm_lieSmoothVectorsAction_le_of_isCompact
    (hπ : ∀ v, Continuous fun g ↦ π g v) (b : Module.Basis ι ℝ (LeftInvariantDerivation I G))
    {K : Set G} (hK : IsCompact K) :
    ∃ C M : ℝ, 0 ≤ C ∧ ∀ g ∈ K, ∀ (k : ℕ) (v : lieSmoothVectors I π),
      wordSeminorm I π b k (lieSmoothVectorsAction I π g v) ≤
        C * M ^ k * wordSeminorm I π b k v := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_apply_le_of_isCompact hπ hK
  obtain ⟨M, hM⟩ :=
    hK.exists_bound_of_continuousOn (continuous_one_add_sum_abs_repr_Ad_inv b).continuousOn
  refine ⟨C, M, hC0, fun g hg k v ↦ ?_⟩
  have hpos : 0 ≤ 1 + ∑ j, ∑ i, |b.repr (Ad (I := I) g⁻¹ (b j)) i| := by positivity
  have hle : 1 + ∑ j, ∑ i, |b.repr (Ad (I := I) g⁻¹ (b j)) i| ≤ M := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hpos] using hM g hg
  calc wordSeminorm I π b k (lieSmoothVectorsAction I π g v)
      ≤ C * wordSeminorm I π (fun j ↦ Ad (I := I) g⁻¹ (b j)) k v :=
        wordSeminorm_lieSmoothVectorsAction_le b k g (hC g hg) v
    _ ≤ C * ((1 + ∑ j, ∑ i, |b.repr (Ad (I := I) g⁻¹ (b j)) i|) ^ k *
          wordSeminorm I π b k v) :=
        mul_le_mul_of_nonneg_left (wordSeminorm_le_basis b _ k v) hC0
    _ ≤ C * (M ^ k * wordSeminorm I π b k v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hle k)
          (apply_nonneg _ _)) hC0
    _ = C * M ^ k * wordSeminorm I π b k v := by ring

omit [CompleteSpace V] in
/-- **Words along `Ad(g⁻¹) b` converge to words along `b`.** For a smooth vector `v` and a word
`w`, `dπ((Ad(g⁻¹) b)_w) v → dπ(b_w) v` in every word seminorm along `b` as `g → 1`. -/
theorem tendsto_wordSeminorm_wordAction_Ad_inv_sub
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G)) (w : List ι)
    (v : lieSmoothVectors I π) (k : ℕ) :
    Tendsto (fun g : G ↦ wordSeminorm I π b k
      (wordAction I π (fun i ↦ Ad (I := I) g⁻¹ (b i)) w v - wordAction I π b w v)) (𝓝 1)
      (𝓝 0) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hAd (i j : ι) : Continuous fun g : G ↦ b.repr (Ad (I := I) g⁻¹ (b i)) j :=
    (continuous_repr_Ad b (b i) j).comp continuous_inv
  induction w generalizing k with
  | nil => simp
  | cons i w ih =>
    set a : G → lieSmoothVectors I π := fun g ↦
      wordAction I π (fun i ↦ Ad (I := I) g⁻¹ (b i)) w v
    set a₀ := wordAction I π b w v
    have hsplit (g : G) :
        wordAction I π (fun i ↦ Ad (I := I) g⁻¹ (b i)) (i :: w) v - wordAction I π b (i :: w) v =
          lieSmoothVectorsDerivative I π (Ad (I := I) g⁻¹ (b i)) (a g - a₀) +
            lieSmoothVectorsDerivative I π (Ad (I := I) g⁻¹ (b i) - b i) a₀ := by
      have hd := lieSmoothVectorsDerivative_add (π := π) (Ad (I := I) g⁻¹ (b i) - b i) (b i)
      rw [sub_add_cancel] at hd
      simp only [wordAction_cons, mul_apply_eq_comp, map_sub, hd, LinearMap.add_apply, a, a₀]
      abel
    -- The two coefficients: the first tends to its value at `1`, the second to `0`.
    have h₁ : Tendsto (fun g : G ↦ ∑ j, |b.repr (Ad (I := I) g⁻¹ (b i)) j|) (𝓝 1)
        (𝓝 (∑ j, |b.repr (Ad (I := I) (1 : G)⁻¹ (b i)) j|)) :=
      (continuous_finsetSum _ fun j _ ↦ (hAd i j).abs).tendsto 1
    have h₂ : Tendsto (fun g : G ↦ ∑ j, |b.repr (Ad (I := I) g⁻¹ (b i) - b i) j|) (𝓝 1)
        (𝓝 0) := by
      have hc : Continuous fun g : G ↦ ∑ j, |b.repr (Ad (I := I) g⁻¹ (b i) - b i) j| := by
        simp only [map_sub, Finsupp.sub_apply]
        exact continuous_finsetSum _ fun j _ ↦
          ((hAd i j).sub continuous_const).abs
      simpa [Ad_one] using hc.tendsto 1
    have hbound := ((h₁.mul (ih (k + 1))).add (h₂.mul_const (wordSeminorm I π b (k + 1) a₀)))
    rw [mul_zero, zero_mul, add_zero] at hbound
    refine squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun g ↦ ?_) hbound
    rw [hsplit]
    exact (map_add_le_add _ _ _).trans (add_le_add
      (wordSeminorm_lieSmoothVectorsDerivative_le_basis b k _ _)
      (wordSeminorm_lieSmoothVectorsDerivative_le_basis b k _ _))

/-- **Orbits of smooth vectors are continuous at the identity in the smooth topology.** For a
strongly continuous representation on a Banach space, a real basis `b` of the Lie algebra and a
smooth vector `v`, `P_k(π(g) v − v) → 0` as `g → 1`, where `P_k` is the word seminorm along
`b`. -/
theorem tendsto_wordSeminorm_lieSmoothVectorsAction_sub (hπ : ∀ v, Continuous fun g ↦ π g v)
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G)) (v : lieSmoothVectors I π) (k : ℕ) :
    Tendsto (fun g ↦ wordSeminorm I π b k (lieSmoothVectorsAction I π g v - v)) (𝓝 1)
      (𝓝 0) := by
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  simp only [wordSeminorm_apply]
  rw [← Finset.sum_const_zero (s := Finset.univ (α := BoundedWord ι k))]
  refine tendsto_finsetSum _ fun w _ ↦ ?_
  set u := List.ofFn w.2
  have hw (g : G) : (wordAction I π b u (lieSmoothVectorsAction I π g v - v) : V) =
      π g (wordAction I π (fun i ↦ Ad (I := I) g⁻¹ (b i)) u v : V) -
        (wordAction I π b u v : V) := by
    rw [map_sub, ← mul_apply_eq_comp, wordAction_mul_lieSmoothVectorsAction,
      mul_apply_eq_comp, Submodule.coe_sub, coe_lieSmoothVectorsAction_apply]
  simp only [hw]
  rw [← tendsto_iff_norm_sub_tendsto_zero]
  have hconv : Tendsto (fun g : G ↦ (wordAction I π (fun i ↦ Ad (I := I) g⁻¹ (b i)) u v : V))
      (𝓝 1) (𝓝 (wordAction I π b u v : V)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [wordSeminorm_zero, Submodule.coe_sub] using
      tendsto_wordSeminorm_wordAction_Ad_inv_sub b u v 0
  simpa only [Function.comp_def, id, map_one, one_apply_eq_self] using
    ((continuous_apply_prod hπ).tendsto (1, _)).comp (tendsto_id.prodMk_nhds hconv)

namespace LieSmoothSpace

/-- **The action on the smooth vectors is jointly continuous, for a basis.** For a strongly
continuous representation `π` of `G` on a Banach space and a real basis `b` of the Lie algebra,
the action `(g, v) ↦ π(g) v` of `G` on `LieSmoothSpace I π b` is continuous on
`G × LieSmoothSpace I π b`. -/
theorem continuous_contRepresentation_basis (hπ : ∀ v, Continuous fun g ↦ π g v)
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G)) :
    Continuous fun p : G × LieSmoothSpace I π b ↦ contRepresentation I π b b.span_eq p.1 p.2 := by
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine continuous_iff_continuousAt.mpr fun ⟨g₀, v₀⟩ ↦ ?_
  rw [ContinuousAt, tendsto_nhds]
  intro k
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds g₀
  obtain ⟨C, M, -, hCM⟩ := exists_wordSeminorm_lieSmoothVectorsAction_le_of_isCompact hπ b hKc
  obtain ⟨C₀, M₀, -, hCM₀⟩ :=
    exists_wordSeminorm_lieSmoothVectorsAction_le_of_isCompact hπ b (isCompact_singleton (x := g₀))
  -- `π(g) v − π(g₀) v₀ = π(g) (v − v₀) + π(g₀) (π(g₀⁻¹ g) v₀ − v₀)`.
  have hsplit (p : G × LieSmoothSpace I π b) :
      (contRepresentation I π b b.span_eq p.1 p.2 -
          contRepresentation I π b b.span_eq g₀ v₀).toSmooth =
        lieSmoothVectorsAction I π p.1 (p.2.toSmooth - v₀.toSmooth) +
          lieSmoothVectorsAction I π g₀
            (lieSmoothVectorsAction I π (g₀⁻¹ * p.1) v₀.toSmooth - v₀.toSmooth) := by
    rw [toSmooth_sub, toSmooth_contRepresentation_apply, toSmooth_contRepresentation_apply,
      map_sub, map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    abel
  have h₁ : Tendsto (fun p : G × LieSmoothSpace I π b ↦
      C * M ^ k * wordSeminorm I π b k (p.2.toSmooth - v₀.toSmooth)) (𝓝 (g₀, v₀)) (𝓝 0) := by
    have hc : Continuous fun v : LieSmoothSpace I π b ↦ seminormFamily I π b k (v - v₀) :=
      ((withSeminorms I π b).continuous_seminorm k).comp (continuous_id.sub continuous_const)
    have := (hc.comp continuous_snd).tendsto (g₀, v₀)
    simp only [Function.comp_def, sub_self, map_zero, seminormFamily_apply, toSmooth_sub] at this
    simpa using this.const_mul (C * M ^ k)
  have h₂ : Tendsto (fun p : G × LieSmoothSpace I π b ↦ C₀ * M₀ ^ k *
      wordSeminorm I π b k (lieSmoothVectorsAction I π (g₀⁻¹ * p.1) v₀.toSmooth - v₀.toSmooth))
      (𝓝 (g₀, v₀)) (𝓝 0) := by
    have hg : Tendsto (fun p : G × LieSmoothSpace I π b ↦ g₀⁻¹ * p.1) (𝓝 (g₀, v₀)) (𝓝 1) := by
      have h := ((continuous_const (y := g₀⁻¹)).mul continuous_fst).tendsto (g₀, v₀)
      convert h using 2
      simp
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_wordSeminorm_lieSmoothVectorsAction_sub hπ b v₀.toSmooth k).comp hg).const_mul
        (C₀ * M₀ ^ k)
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ apply_nonneg _ _) ?_ hsum
  have hK' : K ×ˢ Set.univ ∈ 𝓝 (g₀, v₀) := prod_mem_nhds hK univ_mem
  filter_upwards [hK'] with p hp
  rw [seminormFamily_apply, hsplit]
  exact (map_add_le_add _ _ _).trans (add_le_add (hCM p.1 hp.1 k _)
    (hCM₀ g₀ rfl k _))

/-- **The action on the smooth vectors is jointly continuous.** For a strongly continuous
representation `π` of `G` on a Banach space and a family `X` spanning the Lie algebra, the action
`(g, v) ↦ π(g) v` of `G` on `LieSmoothSpace I π X` is continuous on `G × LieSmoothSpace I π X`.
This reduces to `continuous_contRepresentation_basis` through `changeFamilyCLE`. -/
theorem continuous_contRepresentation (hπ : ∀ v, Continuous fun g ↦ π g v)
    {X : ι → LeftInvariantDerivation I G} (hX : Submodule.span ℝ (Set.range X) = ⊤) :
    Continuous fun p : G × LieSmoothSpace I π X ↦ contRepresentation I π X hX p.1 p.2 := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
  let e := changeFamilyCLE I π (𝕜 := 𝕜) (X := X) (Y := ⇑b) (by rw [hX, b.span_eq])
  have h : (fun p : G × LieSmoothSpace I π X ↦ contRepresentation I π X hX p.1 p.2) =
      fun p ↦ e.symm (contRepresentation I π b b.span_eq p.1 (e p.2)) := by
    funext p
    ext1
    simp [e]
  rw [h]
  exact e.symm.continuous.comp ((continuous_contRepresentation_basis hπ b).comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd)))

/-- **Orbit maps on the smooth vectors are continuous.** For a strongly continuous representation
`π` of `G` on a Banach space and a family `X` spanning the Lie algebra, `g ↦ π(g) v` is continuous
into `LieSmoothSpace I π X` for every smooth vector `v`. -/
theorem continuous_contRepresentation_apply (hπ : ∀ v, Continuous fun g ↦ π g v)
    {X : ι → LeftInvariantDerivation I G} (hX : Submodule.span ℝ (Set.range X) = ⊤)
    (v : LieSmoothSpace I π X) :
    Continuous fun g ↦ contRepresentation I π X hX g v :=
  (continuous_contRepresentation hπ hX).comp (continuous_id.prodMk continuous_const)

end LieSmoothSpace

end ContRepresentation
