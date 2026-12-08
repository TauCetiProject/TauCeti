/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.TwoBody.Reversal
public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Volume
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Shear
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.MeasureTheory.Measure.Haar.Disintegration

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
(`TauCeti.HardSphere.addHaar_image_twoBodyMap`).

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

The sphere `‖a‖ = ε` is null in positive dimension, and `B_s` maps `K` onto the states off it,
which gives measure preservation on `K`.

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

/-- Off the sphere `‖a‖ = ε`, the time reversal `ℛ B_s ℛ` of the two-body map is a left inverse
of `B_s`. -/
private theorem twoBodyMap_reverse_apply {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) {p : E × E}
    (hp : ε < ‖p.1‖) :
    ((twoBodyMap ε s (twoBodyMap ε s p.1 p.2).1 (-(twoBodyMap ε s p.1 p.2).2)).1,
      -(twoBodyMap ε s (twoBodyMap ε s p.1 p.2).1 (-(twoBodyMap ε s p.1 p.2).2)).2) = p := by
  rw [twoBodyMap_reverse hε hp hs, neg_neg]

/-- For a diameter `0 ≤ ε` and a time `0 ≤ s`, the two-body map sends the hard-core region
`{ε ≤ ‖a‖}` into itself. -/
theorem mapsTo_twoBodyMap {ε s : ℝ} (hs : 0 ≤ s) :
    MapsTo (fun p : E × E ↦ twoBodyMap ε s p.1 p.2) {p | ε ≤ ‖p.1‖} {p | ε ≤ ‖p.1‖} :=
  fun _ hp ↦ le_norm_twoBodyMap_fst hp hs

/-- A state with `0 ≤ ⟪a, u⟫` does not collide, so the two-body map is free transport. -/
private theorem twoBodyMap_of_inner_nonneg {ε s : ℝ} {p : E × E} (h : 0 ≤ ⟪p.1, p.2⟫_ℝ) :
    twoBodyMap ε s p.1 p.2 = (p.1 + s • p.2, p.2) :=
  twoBodyMap_of_not_hasCollisionBy fun hc ↦ ((hasCollisionBy_iff _ _ _ _).1 hc).1.not_ge h

/-- On the hard-core region, at a negative time `s < 0` the two-body map is free transport: the
collision time is nonnegative there. -/
private theorem twoBodyMap_of_neg {ε s : ℝ} (hε : 0 ≤ ε) (hs : s < 0) {p : E × E}
    (hp : ε ≤ ‖p.1‖) : twoBodyMap ε s p.1 p.2 = (p.1 + s • p.2, p.2) :=
  twoBodyMap_of_not_hasCollisionBy fun hc ↦ by
    obtain ⟨hi, -, ht⟩ := (hasCollisionBy_iff _ _ _ _).1 hc
    linarith [collisionTime_nonneg hε hp hi.le]

/-- Free transport over a fixed time is injective. -/
private theorem eq_of_add_smul_eq {s : ℝ} {p p' : E × E}
    (h : (p.1 + s • p.2, p.2) = (p'.1 + s • p'.2, p'.2)) : p = p' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  rw [h₂, add_left_inj] at h₁
  exact Prod.ext h₁ h₂

/-- At a grazing contact state, `‖a‖ = ε` and `⟪a, u⟫ = 0`, the time reversal `ℛ B_s ℛ` of the
two-body map is a left inverse of `B_s`. -/
private theorem twoBodyMap_reverse_apply_of_grazing {ε s : ℝ} {p : E × E} (hp : ‖p.1‖ = ε)
    (h0 : ⟪p.1, p.2⟫_ℝ = 0) :
    ((twoBodyMap ε s (twoBodyMap ε s p.1 p.2).1 (-(twoBodyMap ε s p.1 p.2).2)).1,
      -(twoBodyMap ε s (twoBodyMap ε s p.1 p.2).1 (-(twoBodyMap ε s p.1 p.2).2)).2) = p := by
  have hb : p.1 + s • p.2 = p.1 + (-s) • -p.2 := by simp
  -- The reversed flight has zero reduced discriminant, so it does not collide either.
  have hn : ¬ HasCollisionBy ε s (p.1 + s • p.2) (-p.2) := fun hc ↦ by
    have hD := ((hasCollisionBy_iff _ _ _ _).1 hc).2.1
    rw [hb, collisionDiscriminant_add_smul, collisionDiscriminant_neg_velocity,
      collisionDiscriminant_eq_inner_sq_of_norm_eq hp, h0] at hD
    simp at hD
  rw [twoBodyMap_of_inner_nonneg h0.ge, twoBodyMap_of_not_hasCollisionBy hn]
  ext <;> simp

/-- At an outgoing contact state, `‖a‖ = ε` and `0 < ⟪a, u⟫`, the time reversal `ℛ B_s ℛ` of the
two-body map sends `B_s(a, u)` to an incoming contact state. -/
private theorem twoBodyMap_reverse_apply_of_outgoing {ε s : ℝ} (hs : 0 ≤ s) {p : E × E}
    (hp : ‖p.1‖ = ε) (hout : 0 < ⟪p.1, p.2⟫_ℝ) :
    ((twoBodyMap ε s (twoBodyMap ε s p.1 p.2).1 (-(twoBodyMap ε s p.1 p.2).2)).1,
      -(twoBodyMap ε s (twoBodyMap ε s p.1 p.2).1 (-(twoBodyMap ε s p.1 p.2).2)).2) ∈
      {p : E × E | ‖p.1‖ = ε ∧ ⟪p.1, p.2⟫_ℝ < 0} := by
  rw [twoBodyMap_of_inner_nonneg hout.le, twoBodyMap_add_smul_neg hp hout hs]
  simpa [hp] using hout

/-- **The two-body map is injective off the incoming contact states.** For a diameter `0 ≤ ε`
and every time `s`, the two-body map is injective on the hard-core region `{ε ≤ ‖a‖}` with the
incoming contact states `{‖a‖ = ε, ⟪a, u⟫ < 0}` removed. -/
theorem injOn_twoBodyMap {ε s : ℝ} (hε : 0 ≤ ε) :
    InjOn (fun p : E × E ↦ twoBodyMap ε s p.1 p.2)
      ({p | ε ≤ ‖p.1‖} \ {p | ‖p.1‖ = ε ∧ ⟪p.1, p.2⟫_ℝ < 0}) := by
  rcases lt_or_ge s 0 with hs | hs
  · intro p hp p' hp' h
    simp only [twoBodyMap_of_neg hε hs hp.1, twoBodyMap_of_neg hε hs hp'.1] at h
    exact eq_of_add_smul_eq h
  -- Off the outgoing contact states, the time reversal `ℛ B_s ℛ` is a left inverse of `B_s`.
  have hinv {p : E × E} (hp : p ∈ {p | ε ≤ ‖p.1‖} \ {p | ‖p.1‖ = ε ∧ ⟪p.1, p.2⟫_ℝ < 0})
      (ho : ¬ (‖p.1‖ = ε ∧ 0 < ⟪p.1, p.2⟫_ℝ)) :
      ((twoBodyMap ε s (twoBodyMap ε s p.1 p.2).1 (-(twoBodyMap ε s p.1 p.2).2)).1,
        -(twoBodyMap ε s (twoBodyMap ε s p.1 p.2).1 (-(twoBodyMap ε s p.1 p.2).2)).2) = p := by
    rcases (show ε ≤ ‖p.1‖ from hp.1).lt_or_eq with h | h
    · exact twoBodyMap_reverse_apply hε hs h
    · refine twoBodyMap_reverse_apply_of_grazing h.symm (le_antisymm ?_ ?_)
      · exact not_lt.1 fun hlt ↦ ho ⟨h.symm, hlt⟩
      · exact not_lt.1 fun hlt ↦ hp.2 ⟨h.symm, hlt⟩
  intro p hp p' hp' h
  simp only at h
  by_cases ho : ‖p.1‖ = ε ∧ 0 < ⟪p.1, p.2⟫_ℝ <;> by_cases ho' : ‖p'.1‖ = ε ∧ 0 < ⟪p'.1, p'.2⟫_ℝ
  · -- Two outgoing contact states move freely, so their images determine them.
    rw [twoBodyMap_of_inner_nonneg ho.2.le, twoBodyMap_of_inner_nonneg ho'.2.le] at h
    exact eq_of_add_smul_eq h
  · -- The reversal sends the image of an outgoing contact state to an incoming one.
    have hp'' := twoBodyMap_reverse_apply_of_outgoing hs ho.1 ho.2
    rw [h, hinv hp' ho'] at hp''
    exact absurd hp'' hp'.2
  · have hp'' := twoBodyMap_reverse_apply_of_outgoing hs ho'.1 ho'.2
    rw [← h, hinv hp ho] at hp''
    exact absurd hp'' hp.2
  · rw [← hinv hp ho, ← hinv hp' ho', h]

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

/-- The free transport `S_s(a, u) = (a + s u, u)` preserves the measure of every set. -/
private theorem addHaar_image_shearEquiv (s : ℝ) (X : Set (E × E)) :
    μ ((s • ContinuousLinearMap.id ℝ E).shearEquiv '' X) = μ X := by
  have hS : ((s • ContinuousLinearMap.id ℝ E).shearEquiv : (E × E) →ₗ[ℝ] (E × E)) =
      (((s • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).shear : (E × E) →ₗ[ℝ] (E × E)) :=
    LinearMap.ext fun _ ↦ by simp
  rw [Measure.addHaar_image_continuousLinearEquiv, hS,
    LinearMap.det_coe_shear, abs_one, ENNReal.ofReal_one, one_mul]

/-- The velocity reversal `ℛ(a, u) = (a, −u)` preserves the measure of every set. -/
private theorem addHaar_image_negSnd (X : Set (E × E)) :
    μ ((fun p : E × E ↦ (p.1, -p.2)) '' X) = μ X := by
  let R : (E × E) ≃L[ℝ] (E × E) :=
    (ContinuousLinearEquiv.refl ℝ E).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hR : (R : (E × E) →ₗ[ℝ] (E × E)) =
      LinearMap.prodMap LinearMap.id ((-1 : ℝ) • LinearMap.id) :=
    LinearMap.ext fun _ ↦ by simp [R]
  have himage : (fun p : E × E ↦ (p.1, -p.2)) '' X = R '' X := image_congr fun _ _ ↦ by simp [R]
  rw [himage, Measure.addHaar_image_continuousLinearEquiv, hR,
    LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id]
  simp

/-- The two-body map at a fixed time does not increase the measure of any set. -/
private theorem addHaar_image_twoBodyMap_le (ε s : ℝ) (X : Set (E × E)) :
    μ ((fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' X) ≤ μ X := by
  let S := (s • ContinuousLinearMap.id ℝ E).shearEquiv
  let P := {p : E × E | HasCollisionBy ε s p.1 p.2}
  -- `B_s = S_s ∘ C` on the colliding states `P`, and `B_s = S_s` off `P`.
  have hsub : (fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' X ⊆
      S '' (collisionMap ε '' (X ∩ P)) ∪ S '' (X \ P) := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases h : p ∈ P
    · refine Or.inl ⟨collisionMap ε p, ⟨p, ⟨hp, h⟩, rfl⟩, ?_⟩
      simp [S, twoBodyMap_eq_collisionMap (show HasCollisionBy ε s p.1 p.2 from h)]
    · refine Or.inr ⟨p, ⟨hp, h⟩, ?_⟩
      simp [S, twoBodyMap_of_not_hasCollisionBy (show ¬ HasCollisionBy ε s p.1 p.2 from h)]
  have hP : X ∩ P ⊆ {p : E × E | 0 < collisionDiscriminant ε p.1 p.2} :=
    fun _ hp ↦ ((hasCollisionBy_iff _ _ _ _).1 hp.2).2.1
  calc μ ((fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' X)
      ≤ μ (S '' (collisionMap ε '' (X ∩ P))) + μ (S '' (X \ P)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = μ (collisionMap ε '' (X ∩ P)) + μ (X \ P) := by
        rw [addHaar_image_shearEquiv, addHaar_image_shearEquiv]
    _ ≤ μ (X ∩ P) + μ (X \ P) := add_le_add_left (addHaar_image_collisionMap_le μ hP) _
    _ = μ X := measure_inter_add_sdiff X (measurableSet_hasCollisionBy ε s)

variable {μ}

/-- **The two-body map preserves the measure of every set off the sphere.** For a diameter
`0 ≤ ε`, a time `s` and every set `X` of states with `ε < ‖a‖`, measurable or not,
`μ (B_s '' X) = μ X` for every additive Haar measure `μ`. -/
theorem addHaar_image_twoBodyMap {ε s : ℝ} (hε : 0 ≤ ε) {X : Set (E × E)}
    (hX : X ⊆ {p | ε < ‖p.1‖}) :
    μ ((fun p : E × E ↦ twoBodyMap ε s p.1 p.2) '' X) = μ X := by
  rcases lt_or_ge s 0 with hs | hs
  · -- At negative times `B_s` is the free transport `S_s` on `X`.
    rw [← addHaar_image_shearEquiv μ s X]
    congr 1
    refine image_congr fun p hp ↦ ?_
    simp [twoBodyMap_of_neg hε hs (hX hp).le]
  refine le_antisymm (addHaar_image_twoBodyMap_le μ ε s X) ?_
  let B := fun p : E × E ↦ twoBodyMap ε s p.1 p.2
  let R := fun p : E × E ↦ (p.1, -p.2)
  -- The time reversal `R ∘ B ∘ R` is a left inverse of `B` on `X`.
  have hX' : X ⊆ R '' (B '' (R '' (B '' X))) := by
    intro p hp
    refine ⟨_, ⟨_, ⟨B p, mem_image_of_mem B hp, rfl⟩, rfl⟩, ?_⟩
    exact twoBodyMap_reverse_apply hε hs (hX hp)
  calc μ X ≤ μ (R '' (B '' (R '' (B '' X)))) := measure_mono hX'
    _ = μ (B '' (R '' (B '' X))) := addHaar_image_negSnd μ _
    _ ≤ μ (R '' (B '' X)) := addHaar_image_twoBodyMap_le μ ε s _
    _ = μ (B '' X) := addHaar_image_negSnd μ _

/-- In positive dimension the sphere `‖a‖ = ε` of relative positions is null. -/
private theorem addHaar_norm_fst_eq [Nontrivial E] (ε : ℝ) :
    μ {p : E × E | ‖p.1‖ = ε} = 0 := by
  have h := ((LinearMap.fst ℝ E E).quasiMeasurePreserving_of_surjective LinearMap.fst_surjective
    μ Measure.addHaar).preimage_null (Measure.addHaar_sphere (Measure.addHaar : Measure E) 0 ε)
  convert h using 2
  ext p
  simp

/-- Restricting a set of states of the hard-core region `{ε ≤ ‖a‖}` to the states off the sphere
does not change its measure. -/
private theorem addHaar_inter_lt_norm_fst [Nontrivial E] (ε : ℝ) (A : Set (E × E)) :
    μ (A ∩ {p | ε < ‖p.1‖}) = μ (A ∩ {p | ε ≤ ‖p.1‖}) := by
  refine le_antisymm (measure_mono (inter_subset_inter_right _ fun _ (hp : ε < _) ↦ hp.le)) ?_
  calc μ (A ∩ {p | ε ≤ ‖p.1‖}) ≤ μ (A ∩ {p | ε < ‖p.1‖} ∪ {p : E × E | ‖p.1‖ = ε}) := by
        refine measure_mono fun p hp ↦ ?_
        rcases (show ε ≤ ‖p.1‖ from hp.2).lt_or_eq with h | h
        · exact Or.inl ⟨hp.1, h⟩
        · exact Or.inr h.symm
    _ ≤ μ (A ∩ {p | ε < ‖p.1‖}) + μ {p : E × E | ‖p.1‖ = ε} := measure_union_le _ _
    _ = μ (A ∩ {p | ε < ‖p.1‖}) := by rw [addHaar_norm_fst_eq, add_zero]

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
          exact ⟨hp.1, mapsTo_twoBodyMap hs (show ε ≤ ‖p.1‖ from hp.2.le)⟩
      _ = μ (T ∩ {p | ε < ‖p.1‖}) := (addHaar_inter_lt_norm_fst ε T).symm
  · -- Every state of `T ∩ {ε < ‖a‖}` is the image of a state of `B⁻¹ T ∩ {ε ≤ ‖a‖}`.
    calc μ (T ∩ {p | ε < ‖p.1‖}) ≤ μ (B '' (B ⁻¹' T ∩ {p | ε ≤ ‖p.1‖})) := by
          refine measure_mono fun y hy ↦ ?_
          obtain ⟨x, hx, rfl⟩ := surjOn_twoBodyMap hε hs hy.2
          exact ⟨x, ⟨hy.1, hx⟩, rfl⟩
      _ ≤ μ (B ⁻¹' T ∩ {p | ε ≤ ‖p.1‖}) := addHaar_image_twoBodyMap_le μ ε s _
      _ = μ (B ⁻¹' T ∩ {p | ε < ‖p.1‖}) := (addHaar_inter_lt_norm_fst ε _).symm

end TauCeti.HardSphere
