/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Reversal
public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Volume
import TauCeti.Dynamics.HardSphere.TwoBody.ExceptionalNull
import TauCeti.MeasureTheory.Measure.Haar.Prod.LinearEquiv
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# The two-body map preserves volume

For a diameter `0 ≤ ε` and a time `0 ≤ s`, the two-body map `B_s(a, u)`
(`TauCeti.HardSphere.twoBodyMap`) maps the hard-core region `K = {ε ≤ ‖a‖}` of relative states
into itself (`TauCeti.HardSphere.mapsTo_twoBodyMap`) and preserves every additive Haar measure
`μ` on it: `B_s` is measure preserving from `μ` restricted to `K` to itself
(`TauCeti.HardSphere.measurePreserving_twoBodyMap`). On `K` it is injective off the null set of
incoming contact states `{‖a‖ = ε, ⟪a, u⟫ < 0}` (`TauCeti.HardSphere.injOn_twoBodyMap`), its image
contains every state off the sphere `‖a‖ = ε` (`TauCeti.HardSphere.surjOn_twoBodyMap`), and it
preserves the measure of every set of states off the sphere, measurable or not
(`TauCeti.HardSphere.addHaar_image_twoBodyMap`). The image of a measurable set of states off the
sphere is measurable (`TauCeti.HardSphere.measurableSet_image_twoBodyMap`).

The proof has two halves.

* *Upper bound.* On the states `P` colliding by time `s`, `B_s = S_s ∘ C` with `C` the collision
  map and `S_s(a, u) = (a + s u, u)` a shear, and off `P`, `B_s = S_s`. The collision map
  preserves the measure of measurable subsets of `{D > 0}` (by the change of variables formula,
  `TauCeti.HardSphere.addHaar_image_collisionMap`), and the shear has determinant one, so
  `μ (B_s '' X) ≤ μ (X ∩ P) + μ (X \ P) = μ X` for every set `X`.
* *Lower bound.* Off the sphere, `B_s` is inverted by its time reversal
  `G(b, w) = ℛ B_s ℛ (b, w)` with `ℛ(a, u) = (a, −u)` (`TauCeti.HardSphere.twoBodyMap_reverse`).
  The reflection `ℛ` has determinant `±1`, so `G` satisfies the same upper bound, and
  `μ X = μ (G '' (B_s '' X)) ≤ μ (B_s '' X)`.

The sphere `‖a‖ = ε` is null in positive dimension, and `B_s` maps `K` into itself with an image
containing every state off the sphere, which gives measure preservation on `K`.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  p. 28 (the measure preservation of the two-body map).
* Y. Deng, Z. Hani, X. Ma, *Long time derivation of the Boltzmann equation from hard sphere
  dynamics*, 2024, Proposition 1.2(3).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Bijectivity

/-- The time reversal `ℛ B_s ℛ` of the two-body map, where `ℛ(a, u) = (a, −u)` reverses the
velocity. -/
private def twoBodyMapReverse (ε s : ℝ) (q : E × E) : E × E :=
  Prod.map id Neg.neg (twoBodyMap ε s q.1 (-q.2))

/-- Off the sphere `‖a‖ = ε`, the time reversal `ℛ B_s ℛ` of the two-body map is a left inverse
of `B_s`. -/
private theorem twoBodyMapReverse_twoBodyMap {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) {p : E × E}
    (hp : ε < ‖p.1‖) : twoBodyMapReverse ε s (twoBodyMap ε s p.1 p.2) = p := by
  rw [twoBodyMapReverse, twoBodyMap_reverse hε hp hs, Prod.map_apply, id, neg_neg]

/-- For a diameter `0 ≤ ε` and a time `0 ≤ s`, the two-body map sends the hard-core region
`{ε ≤ ‖a‖}` into itself. -/
theorem mapsTo_twoBodyMap {ε s : ℝ} (hs : 0 ≤ s) :
    MapsTo (fun p : E × E ↦ twoBodyMap ε s p.1 p.2) {p | ε ≤ ‖p.1‖} {p | ε ≤ ‖p.1‖} :=
  fun _ hp ↦ le_norm_twoBodyMap_fst hp hs

/-- At a grazing contact state, `‖a‖ = ε` and `⟪a, u⟫ = 0`, the time reversal `ℛ B_s ℛ` of the
two-body map is a left inverse of `B_s`. -/
private theorem twoBodyMapReverse_twoBodyMap_of_grazing {ε s : ℝ} {p : E × E}
    (hp : ‖p.1‖ = ε) (h0 : ⟪p.1, p.2⟫_ℝ = 0) :
    twoBodyMapReverse ε s (twoBodyMap ε s p.1 p.2) = p := by
  have hb : p.1 + s • p.2 = p.1 + (-s) • -p.2 := by simp
  -- The reversed flight has zero reduced discriminant, so it does not collide either.
  have hn : ¬ HasCollisionBy ε s (p.1 + s • p.2) (-p.2) := fun hc ↦ by
    have hD := ((hasCollisionBy_iff _ _ _ _).1 hc).2.1
    rw [hb, collisionDiscriminant_add_smul, collisionDiscriminant_neg_velocity,
      collisionDiscriminant_eq_inner_sq_of_norm_eq hp, h0] at hD
    simp at hD
  rw [twoBodyMapReverse, twoBodyMap_of_inner_nonneg h0.ge, twoBodyMap_of_not_hasCollisionBy hn]
  ext <;> simp

/-- At an outgoing contact state, `‖a‖ = ε` and `0 < ⟪a, u⟫`, the time reversal `ℛ B_s ℛ` of the
two-body map sends `B_s(a, u)` to an incoming contact state. -/
private theorem twoBodyMapReverse_twoBodyMap_of_outgoing {ε s : ℝ} (hs : 0 ≤ s) {p : E × E}
    (hp : ‖p.1‖ = ε) (hout : 0 < ⟪p.1, p.2⟫_ℝ) :
    twoBodyMapReverse ε s (twoBodyMap ε s p.1 p.2) ∈
      {p : E × E | ‖p.1‖ = ε ∧ ⟪p.1, p.2⟫_ℝ < 0} := by
  rw [twoBodyMapReverse, twoBodyMap_of_inner_nonneg hout.le, twoBodyMap_add_smul_neg hp hout hs]
  -- Reflecting across `(ℝ ∙ a)ᗮ` negates the inner product with `a`.
  simpa [hp, TauCeti.inner_reflection_orthogonal_singleton] using hout

/-- **The two-body map is injective off the incoming contact states.** For a diameter `0 ≤ ε`
and every time `s`, the two-body map is injective on the hard-core region `{ε ≤ ‖a‖}` with the
incoming contact states `{‖a‖ = ε, ⟪a, u⟫ < 0}` removed. -/
theorem injOn_twoBodyMap {ε s : ℝ} (hε : 0 ≤ ε) :
    InjOn (fun p : E × E ↦ twoBodyMap ε s p.1 p.2)
      ({p | ε ≤ ‖p.1‖} \ {p | ‖p.1‖ = ε ∧ ⟪p.1, p.2⟫_ℝ < 0}) := by
  rcases lt_or_ge s 0 with hs | hs
  · intro p hp p' hp' h
    simp only [twoBodyMap_of_neg hε hs hp.1, twoBodyMap_of_neg hε hs hp'.1] at h
    exact (s • ContinuousLinearMap.id ℝ E).shearEquiv.injective (by simpa using h)
  -- Off the outgoing contact states, the time reversal `ℛ B_s ℛ` is a left inverse of `B_s`.
  have hinv {p : E × E} (hp : ε ≤ ‖p.1‖) (hin : ¬ (‖p.1‖ = ε ∧ ⟪p.1, p.2⟫_ℝ < 0))
      (ho : ¬ (‖p.1‖ = ε ∧ 0 < ⟪p.1, p.2⟫_ℝ)) :
      twoBodyMapReverse ε s (twoBodyMap ε s p.1 p.2) = p := by
    rcases hp.lt_or_eq with h | h
    · exact twoBodyMapReverse_twoBodyMap hε hs h
    · refine twoBodyMapReverse_twoBodyMap_of_grazing h.symm (le_antisymm ?_ ?_)
      · exact not_lt.1 fun hlt ↦ ho ⟨h.symm, hlt⟩
      · exact not_lt.1 fun hlt ↦ hin ⟨h.symm, hlt⟩
  intro p hp p' hp' h
  simp only at h
  by_cases ho : ‖p.1‖ = ε ∧ 0 < ⟪p.1, p.2⟫_ℝ <;> by_cases ho' : ‖p'.1‖ = ε ∧ 0 < ⟪p'.1, p'.2⟫_ℝ
  · -- Two outgoing contact states move freely, so their images determine them.
    rw [twoBodyMap_of_inner_nonneg ho.2.le, twoBodyMap_of_inner_nonneg ho'.2.le] at h
    exact (s • ContinuousLinearMap.id ℝ E).shearEquiv.injective (by simpa using h)
  · -- The reversal sends the image of an outgoing contact state to an incoming one.
    have hp'' := twoBodyMapReverse_twoBodyMap_of_outgoing hs ho.1 ho.2
    rw [h, hinv hp'.1 hp'.2 ho'] at hp''
    exact absurd hp'' hp'.2
  · have hp'' := twoBodyMapReverse_twoBodyMap_of_outgoing hs ho'.1 ho'.2
    rw [← h, hinv hp.1 hp.2 ho] at hp''
    exact absurd hp'' hp.2
  · rw [← hinv hp.1 hp.2 ho, ← hinv hp'.1 hp'.2 ho', h]

/-- For a diameter `0 ≤ ε` and a time `0 ≤ s`, every state off the sphere, `ε < ‖b‖`, is the
image under the two-body map of a state of the hard-core region `{ε ≤ ‖a‖}`. -/
theorem surjOn_twoBodyMap {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    SurjOn (fun p : E × E ↦ twoBodyMap ε s p.1 p.2) {p | ε ≤ ‖p.1‖} {p | ε < ‖p.1‖} := by
  intro y hy
  let x := twoBodyMap ε s y.1 (-y.2)
  refine ⟨(x.1, -x.2), le_norm_twoBodyMap_fst (le_of_lt hy) hs, ?_⟩
  simp only [x]
  rw [twoBodyMap_reverse hε hy hs, neg_neg]

end Bijectivity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section Measurability

/-- The states colliding by time `s` form a measurable set. -/
theorem measurableSet_hasCollisionBy (ε s : ℝ) :
    MeasurableSet {p : E × E | HasCollisionBy ε s p.1 p.2} := by
  have hi : Measurable fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ :=
    (continuous_fst.inner continuous_snd).measurable
  simp only [hasCollisionBy_iff, ofPred_and]
  exact (measurableSet_lt hi measurable_const).inter
    ((isOpen_collisionDiscriminant_pos ε).measurableSet.inter
      (measurableSet_le (measurable_collisionTime ε) measurable_const))

/-- The two-body map at a fixed time is measurable. -/
@[fun_prop]
theorem measurable_twoBodyMap (ε s : ℝ) :
    Measurable fun p : E × E ↦ twoBodyMap ε s p.1 p.2 := by
  classical
  have he : (fun p : E × E ↦ twoBodyMap ε s p.1 p.2) =
      {p | HasCollisionBy ε s p.1 p.2}.piecewise
        (fun p ↦ ((collisionMap ε p).1 + s • (collisionMap ε p).2, (collisionMap ε p).2))
        (fun p ↦ (p.1 + s • p.2, p.2)) := by
    funext p
    by_cases h : HasCollisionBy ε s p.1 p.2
    · simp [h, twoBodyMap_eq_collisionMap h]
    · simp [h, twoBodyMap_of_not_hasCollisionBy h]
  have hC := measurable_collisionMap (E := E) ε
  rw [he]
  exact Measurable.piecewise (measurableSet_hasCollisionBy (E := E) ε s)
    ((hC.fst.add (measurable_const.smul hC.snd)).prodMk hC.snd)
    ((measurable_fst.add (measurable_const.smul measurable_snd)).prodMk measurable_snd)

/-- **The two-body map sends measurable sets off the sphere to measurable sets.** For a diameter
`0 ≤ ε` and a time `s`, the image under the two-body map of a measurable set of states with
`ε < ‖a‖` is measurable. -/
theorem measurableSet_image_twoBodyMap {ε s : ℝ} (hε : 0 ≤ ε) {A : Set (E × E)}
    (hA : MeasurableSet A) (hAε : A ⊆ {p | ε < ‖p.1‖}) :
    MeasurableSet ((fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' A) := by
  have hsub : A ⊆ {p | ε ≤ ‖p.1‖} \ {p | ‖p.1‖ = ε ∧ ⟪p.1, p.2⟫_ℝ < 0} := fun p hp ↦ by
    have h : ε < ‖p.1‖ := hAε hp
    exact ⟨h.le, fun h' ↦ h.ne' h'.1⟩
  exact hA.image_of_measurable_injOn (measurable_twoBodyMap ε s) ((injOn_twoBodyMap hε).mono hsub)

end Measurability

variable (μ : Measure (E × E)) [μ.IsAddHaarMeasure]

/-- The collision map does not increase the measure of any subset of `{D > 0}`, measurable or
not. -/
private theorem addHaar_image_collisionMap_le {ε : ℝ} {X : Set (E × E)}
    (hX : X ⊆ {p : E × E | 0 < collisionDiscriminant ε p.1 p.2}) :
    μ (collisionMap ε '' X) ≤ μ X := by
  let M := toMeasurable μ X ∩ {p : E × E | 0 < collisionDiscriminant ε p.1 p.2}
  have hM : MeasurableSet M :=
    (measurableSet_toMeasurable μ X).inter (isOpen_collisionDiscriminant_pos ε).measurableSet
  calc μ (collisionMap ε '' X) ≤ μ (collisionMap ε '' M) :=
        measure_mono (image_mono (subset_inter (subset_toMeasurable μ X) hX))
    _ = μ M := addHaar_image_collisionMap μ hM.nullMeasurableSet inter_subset_right
    _ ≤ μ (toMeasurable μ X) := measure_mono inter_subset_left
    _ = μ X := measure_toMeasurable X

/-- The two-body map at a fixed time does not increase the measure of any set. -/
private theorem addHaar_image_twoBodyMap_le (ε s : ℝ) (X : Set (E × E)) :
    μ ((fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' X) ≤ μ X := by
  let S := (s • ContinuousLinearMap.id ℝ E).shearEquiv
  let P := {p : E × E | HasCollisionBy ε s p.1 p.2}
  -- `B_s = S_s ∘ C` on the colliding states `P`, and `B_s = S_s` off `P`.
  have hsub : (fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' X ⊆
      S '' (collisionMap ε '' (X ∩ P)) ∪ S '' (X \ P) := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases h : HasCollisionBy ε s p.1 p.2
    · refine Or.inl ⟨collisionMap ε p, ⟨p, ⟨hp, h⟩, rfl⟩, ?_⟩
      simp [S, twoBodyMap_eq_collisionMap h]
    · refine Or.inr ⟨p, ⟨hp, h⟩, ?_⟩
      simp [S, twoBodyMap_of_not_hasCollisionBy h]
  have hP : X ∩ P ⊆ {p : E × E | 0 < collisionDiscriminant ε p.1 p.2} :=
    fun _ hp ↦ ((hasCollisionBy_iff _ _ _ _).1 hp.2).2.1
  calc μ ((fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' X)
      ≤ μ (S '' (collisionMap ε '' (X ∩ P))) + μ (S '' (X \ P)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = μ (collisionMap ε '' (X ∩ P)) + μ (X \ P) := by
        rw [Measure.addHaar_image_shearEquiv, Measure.addHaar_image_shearEquiv]
    _ ≤ μ (X ∩ P) + μ (X \ P) := add_le_add_left (addHaar_image_collisionMap_le μ hP) _
    _ = μ X := measure_inter_add_sdiff X (measurableSet_hasCollisionBy ε s)

/-- The time reversal `ℛ B_s ℛ` of the two-body map does not increase the measure of any set. -/
private theorem addHaar_image_twoBodyMapReverse_le (ε s : ℝ) (X : Set (E × E)) :
    μ (twoBodyMapReverse ε s '' X) ≤ μ X := by
  -- By definition, `ℛ B_s ℛ` is the composite of `ℛ`, `B_s` and `ℛ`.
  have h : twoBodyMapReverse ε s = Prod.map id Neg.neg ∘
      (fun p : E × E ↦ twoBodyMap ε s p.1 p.2) ∘ Prod.map id Neg.neg := rfl
  rw [h, image_comp, image_comp, Measure.addHaar_image_prodMap_id_neg]
  exact (addHaar_image_twoBodyMap_le μ ε s _).trans_eq (Measure.addHaar_image_prodMap_id_neg μ X)

variable {μ}

/-- **The two-body map preserves the measure of every set off the sphere.** For a diameter
`0 ≤ ε`, a time `s` and every set `X` of states with `ε < ‖a‖`, measurable or not,
`μ (B_s '' X) = μ X` for every additive Haar measure `μ`. -/
theorem addHaar_image_twoBodyMap {ε s : ℝ} (hε : 0 ≤ ε) {X : Set (E × E)}
    (hX : X ⊆ {p | ε < ‖p.1‖}) :
    μ ((fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' X) = μ X := by
  rcases lt_or_ge s 0 with hs | hs
  · -- At negative times `B_s` is the free transport `S_s` on `X`.
    rw [← Measure.addHaar_image_shearEquiv μ (s • ContinuousLinearMap.id ℝ E) X]
    congr 1
    refine image_congr fun p hp ↦ ?_
    simp [twoBodyMap_of_neg hε hs (hX hp).le]
  refine le_antisymm (addHaar_image_twoBodyMap_le μ ε s X) ?_
  -- The time reversal `ℛ B_s ℛ` is a left inverse of `B_s` on `X`.
  calc μ X ≤ μ (twoBodyMapReverse ε s '' ((fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' X)) :=
        measure_mono fun p hp ↦
          ⟨_, mem_image_of_mem _ hp, twoBodyMapReverse_twoBodyMap hε hs (hX hp)⟩
    _ ≤ μ ((fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' X) :=
        addHaar_image_twoBodyMapReverse_le μ ε s _

/-- Restricting a set of states of the hard-core region `{ε ≤ ‖a‖}` to the states off the sphere
does not change its measure. -/
private theorem addHaar_inter_lt_norm_fst [Nontrivial E] (ε : ℝ) (A : Set (E × E)) :
    μ (A ∩ {p | ε < ‖p.1‖}) = μ (A ∩ {p | ε ≤ ‖p.1‖}) := by
  refine le_antisymm (measure_mono (inter_subset_inter_right _ fun _ (hp : ε < _) ↦ hp.le)) ?_
  calc μ (A ∩ {p | ε ≤ ‖p.1‖}) ≤ μ (A ∩ {p | ε < ‖p.1‖} ∪ {p : E × E | ‖p.1‖ = ε}) := by
        refine measure_mono fun p hp ↦ ?_
        simp only [mem_inter_iff, mem_ofPred_eq] at hp
        rcases hp.2.lt_or_eq with h | h
        · exact Or.inl ⟨hp.1, h⟩
        · exact Or.inr h.symm
    _ ≤ μ (A ∩ {p | ε < ‖p.1‖}) + μ {p : E × E | ‖p.1‖ = ε} := measure_union_le _ _
    _ = μ (A ∩ {p | ε < ‖p.1‖}) := by rw [addHaar_norm_fst_eq_eq_zero μ, add_zero]

/-- **The two-body map preserves volume.** For a diameter `0 ≤ ε` and a time `0 ≤ s`, the
two-body map `B_s` is measure preserving from every additive Haar measure `μ`, restricted to the
hard-core region `{ε ≤ ‖a‖}` of relative states, to itself. -/
theorem measurePreserving_twoBodyMap {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    MeasurePreserving (fun p : E × E ↦ twoBodyMap ε s p.1 p.2)
      (μ.restrict {p | ε ≤ ‖p.1‖}) (μ.restrict {p | ε ≤ ‖p.1‖}) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero every map of `E × E` to itself is the identity.
    convert MeasurePreserving.id (μ.restrict {p : E × E | ε ≤ ‖p.1‖})
    exact Subsingleton.elim _ _
  let B := fun p : E × E ↦ twoBodyMap ε s p.1 p.2
  refine ⟨measurable_twoBodyMap ε s, Measure.ext fun T hT ↦ ?_⟩
  rw [Measure.map_apply (measurable_twoBodyMap ε s) hT,
    Measure.restrict_apply ((measurable_twoBodyMap ε s) hT), Measure.restrict_apply hT,
    ← addHaar_inter_lt_norm_fst, ← addHaar_inter_lt_norm_fst]
  refine le_antisymm ?_ ?_
  · -- `B` maps `B⁻¹ T ∩ {ε < ‖a‖}` into `T ∩ {ε ≤ ‖a‖}`, without changing its measure.
    calc μ (B ⁻¹' T ∩ {p | ε < ‖p.1‖}) = μ (B '' (B ⁻¹' T ∩ {p | ε < ‖p.1‖})) :=
          (addHaar_image_twoBodyMap hε inter_subset_right).symm
      _ ≤ μ (T ∩ {p | ε ≤ ‖p.1‖}) := by
          refine measure_mono ?_
          rintro _ ⟨p, hp, rfl⟩
          simp only [mem_inter_iff, mem_ofPred_eq] at hp
          exact ⟨hp.1, mapsTo_twoBodyMap hs hp.2.le⟩
      _ = μ (T ∩ {p | ε < ‖p.1‖}) := (addHaar_inter_lt_norm_fst ε T).symm
  · -- Every state of `T ∩ {ε < ‖a‖}` is the image of a state of `B⁻¹ T ∩ {ε ≤ ‖a‖}`.
    calc μ (T ∩ {p | ε < ‖p.1‖}) ≤ μ (B '' (B ⁻¹' T ∩ {p | ε ≤ ‖p.1‖})) := by
          refine measure_mono fun y hy ↦ ?_
          obtain ⟨x, hx, rfl⟩ := surjOn_twoBodyMap hε hs hy.2
          exact ⟨x, ⟨hy.1, hx⟩, rfl⟩
      _ ≤ μ (B ⁻¹' T ∩ {p | ε ≤ ‖p.1‖}) := addHaar_image_twoBodyMap_le μ ε s _
      _ = μ (B ⁻¹' T ∩ {p | ε < ‖p.1‖}) := (addHaar_inter_lt_norm_fst ε _).symm

end TauCeti.HardSphere
