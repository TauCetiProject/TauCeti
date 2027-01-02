/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hyperbolic.EReal
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder.End
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder.Family
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Topology.CompactOpen

/-!
# The space of shifted continuation cylinders of a family of homotopies

Let `(G_p, J_p)` be a smooth family of homotopies of Floer data on a manifold `M`, constant in `s`
for `s ≤ -r` and for `s ≥ r`. For one parameter `p`, the shifted cylinders are the pairs `(σ, u)` of
a shift `σ ∈ [-∞, ∞]` and a solution `u` of the Floer equation of the data shifted by `σ`
(`TauCeti.SmoothTwoForm.shiftedCylinderSpace`). This file constructs the space of the shifted
cylinders for all parameters `p` in a set `K`, with its translation flow.

The space of triples `(p, σ, u)` is not the right one. If the data `(H₀, J₀)` and `(H₁, J₁)` of the
two ends do not depend on `p`, a stationary cylinder over `σ = ±∞` would give one rest point for
every parameter, so the rest points would not be isolated. We therefore forget the parameter over
`±∞`: the parameter `p` of a triple is replaced by the curve `s ↦ (1 - tanh²(σ + s)) p`
(`TauCeti.Floer.parameterCurve`), which is zero for `σ = ±∞`, and from which `p` can be recovered
for finite `σ`. Translating this curve shifts `σ`, so the translations act on the triples
`(e, σ, u)` of such a curve, a shift and a solution
(`TauCeti.SmoothTwoForm.shiftedCylinderFamilySpace`).

If the data of the two ends do not depend on the parameter, the rest points of this flow are those
of the two ends, each counted once. The compactness of this space and its tilted action, which need
an exact form, are in `TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.Family`.

## Main definitions

* `TauCeti.Floer.parameterCurve`, `TauCeti.Floer.curveParameter`: the curve of a parameter, and the
  parameter of a curve.
* `TauCeti.SmoothTwoForm.shiftedCylinderFamilySpace`,
  `TauCeti.SmoothTwoForm.shiftedCylinderFamilyFlow`: the space of shifted cylinders of a family, and
  its translation flow.
* `TauCeti.SmoothTwoForm.shiftedCylinderFamilyIncl`: the inclusion of the shifted cylinders of one
  parameter.
* `TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopyFamily.endCylinder`: the embedding of the
  Floer cylinders of an end.

## Main results

* `TauCeti.SmoothTwoForm.metrizableSpace_shiftedCylinderFamilySpace`: the space is metrizable, for
  values in a compact set.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopyFamily`, if the data of the
two ends do not depend on the parameter:

* `exists_endCylinder_eq_of_forall_eq`, `finite_setOf_forall_shiftedCylinderFamilyFlow_eq`: the rest
  points are those of the two ends, and there are finitely many of them if both ends have finitely
  many one-periodic orbits.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on parametrized moduli spaces.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on homotopies of homotopies.
-/

public section

open Filter Function Set Topology
open scoped Manifold NNReal

namespace TauCeti

namespace Floer

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ### The curve of a parameter -/

/-- The weight `1 - tanh² σ` of the parameter over the shift `σ`, which is zero exactly for
`σ = ±∞`. -/
noncomputable def parameterWeight (σ : EReal) : ℝ := 1 - EReal.tanh σ ^ 2

/-- The weight of the parameter, written out. -/
theorem parameterWeight_def (σ : EReal) : parameterWeight σ = 1 - EReal.tanh σ ^ 2 :=
  (rfl)

@[fun_prop]
theorem continuous_parameterWeight : Continuous parameterWeight :=
  continuous_const.sub (EReal.continuous_tanh.pow 2)

/-- The weight of the parameter is zero exactly over `±∞`. -/
@[simp]
theorem parameterWeight_eq_zero_iff {σ : EReal} : parameterWeight σ = 0 ↔ σ = ⊥ ∨ σ = ⊤ := by
  rw [parameterWeight_def, sub_eq_zero, eq_comm, sq_eq_one_iff, or_comm,
    EReal.tanh_eq_one_iff, EReal.tanh_eq_neg_one_iff]

/-- **The curve of a parameter** `p` over the shift `σ`: the map `s ↦ (1 - tanh²(σ + s)) p`. It is
zero for `σ = ±∞`, and it determines `p` for finite `σ`. -/
noncomputable def parameterCurve (p : P) (σ : EReal) : C(ℝ, P) where
  toFun s := parameterWeight (σ + s) • p
  continuous_toFun := by
    have h : Continuous fun s : ℝ ↦ EReal.translationFlow s σ :=
      EReal.translationFlow.continuous continuous_id continuous_const
    simp only [EReal.translationFlow_apply] at h
    fun_prop

@[simp]
theorem parameterCurve_apply (p : P) (σ : EReal) (s : ℝ) :
    parameterCurve p σ s = parameterWeight (σ + s) • p :=
  (rfl)

/-- Over `±∞` the curve of a parameter is zero. -/
@[simp]
theorem parameterCurve_of_eq_bot_or_eq_top (p : P) {σ : EReal} (hσ : σ = ⊥ ∨ σ = ⊤) :
    parameterCurve p σ = 0 := by
  ext s
  have : parameterWeight (σ + s) = 0 := parameterWeight_eq_zero_iff.2 (by
    rcases hσ with rfl | rfl <;> simp)
  simp [this]

/-- The curve of a parameter depends continuously on the parameter and on the shift. -/
theorem continuous_parameterCurve : Continuous fun q : P × EReal ↦ parameterCurve q.1 q.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun q : (P × EReal) × ℝ ↦ EReal.translationFlow q.2 q.1.2 :=
    EReal.translationFlow.continuous continuous_snd (continuous_snd.comp continuous_fst)
  simp only [EReal.translationFlow_apply] at h
  simp only [uncurry_def, parameterCurve_apply]
  fun_prop

/-- Translating the curve of a parameter shifts it. -/
@[simp]
theorem translationFlow_parameterCurve (p : P) (σ : EReal) (c : ℝ) :
    translationFlow (1 : ℝ) c (parameterCurve p σ) = parameterCurve p (σ + c) := by
  ext s
  simp [add_assoc, add_comm (c : EReal)]

/-- **The parameter of a curve** `e` over the shift `σ`, which is `p` if `e` is the curve of `p` and
`σ` is finite, and zero if `σ = ±∞`. -/
noncomputable def curveParameter (e : C(ℝ, P)) (σ : EReal) : P := (parameterWeight σ)⁻¹ • e 0

/-- The parameter of a curve, written out. -/
theorem curveParameter_def (e : C(ℝ, P)) (σ : EReal) :
    curveParameter e σ = (parameterWeight σ)⁻¹ • e 0 :=
  (rfl)

/-- Over a finite shift, the parameter of the curve of `p` is `p`. -/
@[simp]
theorem curveParameter_parameterCurve (p : P) {σ : EReal} (hσ : ¬(σ = ⊥ ∨ σ = ⊤)) :
    curveParameter (parameterCurve p σ) σ = p := by
  rw [curveParameter_def, parameterCurve_apply, EReal.coe_zero, add_zero,
    inv_smul_smul₀ (parameterWeight_eq_zero_iff.not.2 hσ)]

end Floer

namespace SmoothTwoForm

open Floer

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ω : SmoothTwoForm I M} {r : ℝ≥0} {G : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {K : Set P} {Q : Set M}
  {p : P}

/-! ### The space and its translation flow -/

/-- **The space of shifted cylinders of a family** with parameters in `K` and values in `Q`: the
triples `(e, σ, u)` of a shift `σ ∈ [-∞, ∞]`, a cylinder `u` for the data of a parameter `p ∈ K`
shifted by `σ`, and the curve `e` of the parameter `p` over `σ`. For finite `σ` the curve is
equivalent to the parameter `p`. Over `σ = ±∞` the curve is zero, and the parameter is forgotten. -/
def shiftedCylinderFamilySpace (ω : SmoothTwoForm I M) (r : ℝ≥0) (G : P → ℝ × ℝ → M → ℝ)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (K : Set P) (Q : Set M) :
    Set (C(ℝ, P) × (EReal × C(ℝ × ℝ, M))) :=
  {x | ∃ p ∈ K, x.1 = parameterCurve p x.2.1 ∧ x.2 ∈ shiftedCylinderSpace ω r (G p) (J p) Q}

@[simp]
theorem mem_shiftedCylinderFamilySpace {x : C(ℝ, P) × (EReal × C(ℝ × ℝ, M))} :
    x ∈ shiftedCylinderFamilySpace ω r G J K Q ↔
      ∃ p ∈ K, x.1 = parameterCurve p x.2.1 ∧ x.2 ∈ shiftedCylinderSpace ω r (G p) (J p) Q :=
  Iff.rfl

/-- Translating a cylinder along `s` shifts its data and the curve of its parameter. -/
theorem isInvariant_shiftedCylinderFamilySpace :
    IsInvariant ((translationFlow (1 : ℝ)).prod
      (EReal.translationFlow.prod (translationFlow ((1, 0) : ℝ × ℝ))))
        (shiftedCylinderFamilySpace ω r G J K Q) := by
  rintro c x ⟨p, hp, he, hx⟩
  have hx' := isInvariant_shiftedCylinderSpace c hx
  rw [Flow.prod_apply] at hx' ⊢
  rw [Flow.prod_apply]
  exact ⟨p, hp, by simp [he], hx'⟩

/-- The translation flow along `s` on the space of shifted cylinders of a family. -/
noncomputable def shiftedCylinderFamilyFlow (ω : SmoothTwoForm I M) (r : ℝ≥0)
    (G : P → ℝ × ℝ → M → ℝ)
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (K : Set P) (Q : Set M) :
    Flow ℝ (shiftedCylinderFamilySpace ω r G J K Q) :=
  ((translationFlow (1 : ℝ)).prod
    (EReal.translationFlow.prod (translationFlow ((1, 0) : ℝ × ℝ)))).restrict
      isInvariant_shiftedCylinderFamilySpace

/-- Translating by `c` adds `c` to the shift. -/
@[simp]
theorem fst_snd_shiftedCylinderFamilyFlow (c : ℝ) (x : shiftedCylinderFamilySpace ω r G J K Q) :
    (shiftedCylinderFamilyFlow ω r G J K Q c x).val.2.1 = x.val.2.1 + c := by
  simp [shiftedCylinderFamilyFlow]

/-- Translating by `c` translates the curve of the parameter by `c`. -/
@[simp]
theorem fst_shiftedCylinderFamilyFlow (c : ℝ) (x : shiftedCylinderFamilySpace ω r G J K Q) :
    (shiftedCylinderFamilyFlow ω r G J K Q c x).val.1 = translationFlow (1 : ℝ) c x.val.1 := by
  rw [shiftedCylinderFamilyFlow, Flow.coe_restrict_apply, Flow.prod_apply]

/-- Translating by `c` replaces the cylinder `u` by `u(· + c, ·)`. -/
@[simp]
theorem snd_snd_shiftedCylinderFamilyFlow_apply (c : ℝ)
    (x : shiftedCylinderFamilySpace ω r G J K Q) (z : ℝ × ℝ) :
    (shiftedCylinderFamilyFlow ω r G J K Q c x).val.2.2 z = x.val.2.2 (z + (c, 0)) := by
  simp [shiftedCylinderFamilyFlow]

/-- The translation flow acts on the cylinders by the translation flow of `C(ℝ × ℝ, M)`. -/
theorem snd_snd_shiftedCylinderFamilyFlow (c : ℝ) (x : shiftedCylinderFamilySpace ω r G J K Q) :
    (shiftedCylinderFamilyFlow ω r G J K Q c x).val.2.2 =
      translationFlow ((1, 0) : ℝ × ℝ) c x.val.2.2 := by
  rw [shiftedCylinderFamilyFlow, Flow.coe_restrict_apply, Flow.prod_apply, Flow.prod_apply]

/-- The rest points between which a cylinder runs lie over the same end as the cylinder, except for
the cylinders at a finite shift, which run from `-∞` to `+∞`. -/
theorem fst_snd_eq_bot_or_eq_coe_or_eq_top_of_mem_unstableSet_inter_stableSet
    {x y y' : shiftedCylinderFamilySpace ω r G J K Q}
    (hx : x ∈ (shiftedCylinderFamilyFlow ω r G J K Q).unstableSet y ∩
      (shiftedCylinderFamilyFlow ω r G J K Q).stableSet y') :
    (x.val.2.1 = ⊥ ∧ y.val.2.1 = ⊥ ∧ y'.val.2.1 = ⊥) ∨
      ((∃ s : ℝ, x.val.2.1 = s) ∧ y.val.2.1 = ⊥ ∧ y'.val.2.1 = ⊤) ∨
        (x.val.2.1 = ⊤ ∧ y.val.2.1 = ⊤ ∧ y'.val.2.1 = ⊤) := by
  have hfst (z : shiftedCylinderFamilySpace ω r G J K Q) :=
    (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)).tendsto z
  have h₀ := (hfst y).comp (Flow.mem_unstableSet.1 hx.1)
  have h₁ := (hfst y').comp (Flow.mem_stableSet.1 hx.2)
  exact EReal.eq_bot_or_eq_coe_or_eq_top_of_tendsto_translationFlow (x := x.val.2.1)
    (by simpa [comp_def] using h₀) (by simpa [comp_def] using h₁)

/-! ### The fibers over the parameters -/

/-- **The inclusion of the shifted cylinders for the data of one parameter** `p ∈ K` into the space
of shifted cylinders of the family. -/
noncomputable def shiftedCylinderFamilyIncl (hp : p ∈ K)
    (x : shiftedCylinderSpace ω r (G p) (J p) Q) : shiftedCylinderFamilySpace ω r G J K Q :=
  ⟨(parameterCurve p x.val.1, x.val), p, hp, rfl, x.property⟩

@[simp]
theorem coe_shiftedCylinderFamilyIncl (hp : p ∈ K) (x : shiftedCylinderSpace ω r (G p) (J p) Q) :
    (shiftedCylinderFamilyIncl (G := G) (J := J) hp x).val =
      (parameterCurve p x.val.1, x.val) :=
  (rfl)

/-- Every shifted cylinder of a family is a shifted cylinder for the data of some parameter. -/
theorem exists_shiftedCylinderFamilyIncl_eq (x : shiftedCylinderFamilySpace ω r G J K Q) :
    ∃ (p : P) (hp : p ∈ K) (y : shiftedCylinderSpace ω r (G p) (J p) Q),
      shiftedCylinderFamilyIncl hp y = x := by
  obtain ⟨⟨e, x⟩, p, hp, he, hx⟩ := x
  exact ⟨p, hp, ⟨x, hx⟩, Subtype.ext (Prod.ext he.symm rfl)⟩

/-- The inclusion of the cylinders of one parameter is an embedding. -/
theorem isEmbedding_shiftedCylinderFamilyIncl (hp : p ∈ K) :
    IsEmbedding (shiftedCylinderFamilyIncl (ω := ω) (r := r) (G := G) (J := J) (Q := Q) hp) := by
  refine .of_comp (g := fun x ↦ x.val.2) ?_ (continuous_snd.comp continuous_subtypeVal)
    IsEmbedding.subtypeVal
  exact ((continuous_parameterCurve.comp (continuous_const.prodMk
    (continuous_fst.comp continuous_subtypeVal))).prodMk continuous_subtypeVal).subtype_mk _

/-- The inclusion of the cylinders of one parameter commutes with the translations. -/
theorem shiftedCylinderFamilyIncl_shiftedCylinderFlow (hp : p ∈ K) (c : ℝ)
    (x : shiftedCylinderSpace ω r (G p) (J p) Q) :
    shiftedCylinderFamilyIncl hp (shiftedCylinderFlow ω r (G p) (J p) Q c x) =
      shiftedCylinderFamilyFlow ω r G J K Q c (shiftedCylinderFamilyIncl hp x) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (ContinuousMap.ext fun z ↦ ?_))) <;>
    simp [shiftedCylinderFamilyFlow, Flow.prod_apply]

/-- The rest points among the cylinders of one parameter are those of its translation flow. -/
theorem forall_shiftedCylinderFamilyFlow_incl_eq_iff (hp : p ∈ K)
    {x : shiftedCylinderSpace ω r (G p) (J p) Q} :
    (∀ c, shiftedCylinderFamilyFlow ω r G J K Q c (shiftedCylinderFamilyIncl hp x) =
      shiftedCylinderFamilyIncl hp x) ↔ ∀ c, shiftedCylinderFlow ω r (G p) (J p) Q c x = x :=
  forall_congr' fun c ↦ by
    rw [← shiftedCylinderFamilyIncl_shiftedCylinderFlow,
      (isEmbedding_shiftedCylinderFamilyIncl hp).injective.eq_iff]

/-! ### Topology -/

/-- **The space of shifted cylinders of a family is metrizable**, for values in a compact set. -/
theorem metrizableSpace_shiftedCylinderFamilySpace [FiniteDimensional ℝ E] [T2Space M]
    (hQ : IsCompact Q) :
    TopologicalSpace.MetrizableSpace (shiftedCylinderFamilySpace ω r G J K Q) := by
  obtain ⟨n, f, hf, hf_inj, -⟩ := hQ.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  let S : Set C(ℝ × ℝ, M) := {u | ∀ z, u z ∈ Q}
  have := (ContinuousMap.isInducing_postcomp_of_injOn hQ (e := ⟨f, hf.continuous⟩) hf_inj
    (S := S) fun _ hu ↦ hu).isEmbedding.metrizableSpace
  let i (x : shiftedCylinderFamilySpace ω r G J K Q) : C(ℝ, P) × EReal × S :=
    (x.val.1, x.val.2.1, ⟨x.val.2.2, by
      obtain ⟨p, -, -, hx⟩ := x.property
      exact (mem_shiftedCylinderSpace.1 hx).mem⟩)
  have hi : IsEmbedding i := .of_comp (g := Prod.map id (Prod.map id Subtype.val))
    (by fun_prop) (by fun_prop) IsEmbedding.subtypeVal
  exact hi.metrizableSpace

namespace IsNondegenerate.IsFloerHomotopyFamily

variable [FiniteDimensional ℝ E] [I.Boundaryless] {hω : ω.IsNondegenerate}
  (h : hω.IsFloerHomotopyFamily r G J)

/-! ### The two ends -/

section End

variable {σ : EReal} {H' : ℝ → M → ℝ}
  {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hE : ∀ p, IsFloerEnd r (G p) (J p) σ H' J') (hK : K.Nonempty)

/-- **The Floer cylinders of an end as shifted cylinders of a family**, if the data of this end `σ`
do not depend on the parameter: a Floer cylinder `u` is sent to the point `(0, σ, u)`. -/
noncomputable def endCylinder (u : floerCylinderSpace ω H' J' Q) :
    shiftedCylinderFamilySpace ω r G J K Q :=
  shiftedCylinderFamilyIncl hK.some_mem ((h.isFloerHomotopy hK.some).endCylinder (hE hK.some) u)

@[simp]
theorem coe_endCylinder (u : floerCylinderSpace ω H' J' Q) :
    (h.endCylinder hE hK u).val = (0, σ, u.val) := by
  rw [endCylinder, coe_shiftedCylinderFamilyIncl, IsFloerHomotopy.coe_endCylinder,
    parameterCurve_of_eq_bot_or_eq_top _ (hE hK.some).eq_bot_or_eq_top]

/-- The Floer cylinders of an end are included through the cylinders of any parameter `p ∈ K`. -/
theorem shiftedCylinderFamilyIncl_endCylinder (hp : p ∈ K) (u : floerCylinderSpace ω H' J' Q) :
    shiftedCylinderFamilyIncl hp ((h.isFloerHomotopy p).endCylinder (hE p) u) =
      h.endCylinder hE hK u :=
  Subtype.ext <| by
    rw [coe_endCylinder, coe_shiftedCylinderFamilyIncl, IsFloerHomotopy.coe_endCylinder,
      parameterCurve_of_eq_bot_or_eq_top _ (hE p).eq_bot_or_eq_top]

/-- The Floer cylinders of an end form a subspace. -/
theorem isEmbedding_endCylinder : IsEmbedding (h.endCylinder (Q := Q) hE hK) :=
  (isEmbedding_shiftedCylinderFamilyIncl hK.some_mem).comp
    ((h.isFloerHomotopy hK.some).isEmbedding_endCylinder (hE hK.some))

/-- The embedding of an end commutes with the translations in `s`. -/
theorem endCylinder_floerCylinderFlow (c : ℝ) (u : floerCylinderSpace ω H' J' Q) :
    h.endCylinder hE hK (floerCylinderFlow ω H' J' Q c u) =
      shiftedCylinderFamilyFlow ω r G J K Q c (h.endCylinder hE hK u) := by
  rw [endCylinder, IsFloerHomotopy.endCylinder_floerCylinderFlow,
    shiftedCylinderFamilyIncl_shiftedCylinderFlow, endCylinder]

/-- The image of the embedding of an end consists of the shifted cylinders over this end. -/
theorem mem_range_endCylinder_iff {x : shiftedCylinderFamilySpace ω r G J K Q} :
    x ∈ range (h.endCylinder (Q := Q) hE hK) ↔ x.val.2.1 = σ := by
  refine ⟨fun ⟨u, hu⟩ ↦ by simp [← hu], fun hx ↦ ?_⟩
  obtain ⟨p, hp, y, rfl⟩ := exists_shiftedCylinderFamilyIncl_eq x
  obtain ⟨u, rfl⟩ := ((h.isFloerHomotopy p).mem_range_endCylinder_iff (hE p)).2 hx
  exact ⟨u, (h.shiftedCylinderFamilyIncl_endCylinder hE hK hp u).symm⟩

end End

section Ends

variable {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (h₀ : ∀ p, IsFloerEnd r (G p) (J p) ⊥ H₀ J₀) (h₁ : ∀ p, IsFloerEnd r (G p) (J p) ⊤ H₁ J₁)
  (hK : K.Nonempty)

/-- **The rest points of the translation flow of a family** are the images of the rest points of the
translation flows of the two ends, if the data of the two ends do not depend on the parameter. They
do not depend on a parameter. -/
theorem exists_endCylinder_eq_of_forall_eq {x : shiftedCylinderFamilySpace ω r G J K Q}
    (hx : ∀ c, shiftedCylinderFamilyFlow ω r G J K Q c x = x) :
    (∃ z : {z | ∀ c, floerCylinderFlow ω H₀ J₀ Q c z = z}, h.endCylinder h₀ hK z.val = x) ∨
      ∃ z : {z | ∀ c, floerCylinderFlow ω H₁ J₁ Q c z = z}, h.endCylinder h₁ hK z.val = x := by
  obtain ⟨p, hp, y, rfl⟩ := exists_shiftedCylinderFamilyIncl_eq x
  refine ((h.isFloerHomotopy p).exists_endCylinder_eq_of_forall_eq (h₀ p) (h₁ p)
    ((forall_shiftedCylinderFamilyFlow_incl_eq_iff hp).1 hx)).imp ?_ ?_ <;>
  · rintro ⟨z, rfl⟩
    exact ⟨z, (h.shiftedCylinderFamilyIncl_endCylinder _ hK hp z.val).symm⟩

include h h₀ h₁ in
/-- **There are finitely many rest points** of the translation flow of a family if the data of the
two ends do not depend on the parameter and there are finitely many one-periodic orbits in `Q` at
both ends. -/
theorem finite_setOf_forall_shiftedCylinderFamilyFlow_eq
    (hfin₀ :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1 | ∀ t, x t ∈ Q}.Finite)
    (hfin₁ :
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1 | ∀ t, x t ∈ Q}.Finite) :
    {x : shiftedCylinderFamilySpace ω r G J K Q |
      ∀ c, shiftedCylinderFamilyFlow ω r G J K Q c x = x}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact (finite_empty).subset fun x _ ↦ by
      obtain ⟨_, hp, -⟩ := x.property
      exact hp
  refine (((h.isFloerHomotopy p).finite_setOf_forall_shiftedCylinderFlow_eq (h₀ p) (h₁ p) hfin₀
    hfin₁).image (shiftedCylinderFamilyIncl hp)).subset fun x hx ↦ ?_
  rcases h.exists_endCylinder_eq_of_forall_eq h₀ h₁ ⟨p, hp⟩ hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
  · rw [← h.shiftedCylinderFamilyIncl_endCylinder _ ⟨p, hp⟩ hp] at hx ⊢
    exact mem_image_of_mem _ ((forall_shiftedCylinderFamilyFlow_incl_eq_iff hp).1 hx)

end Ends

end IsNondegenerate.IsFloerHomotopyFamily

end SmoothTwoForm

end TauCeti
