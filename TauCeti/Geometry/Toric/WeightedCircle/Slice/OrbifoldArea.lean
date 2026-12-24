/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Basic
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure.Complex
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure.Integral
public import TauCeti.Geometry.Toric.WeightedCircle.Area
public import TauCeti.Geometry.Toric.WeightedCircle.Slice.Groupoid
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Sum

import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Manifold.Groupoid.Cutoff

/-!
# The orbifold area of the weighted projective line

Let `a` and `b` be positive integers. The weighted projective line, the orbit space `E / S¹` of the
ellipsoid `E : a |z₁|² + b |z₂|² = 2 ε` under the weighted circle action, is presented by the
groupoid `TauCeti.Toric.WeightedSliceGroupoid a b ε` of its two slice charts, on which the reduced
symplectic form is the invariant form `ω = TauCeti.Toric.weightedSliceForm a b ε`. This file
computes integrals over this orbifold, in which every orbit counts with the inverse of the order of
its stabilizer.

The integral of an invariant top form over a proper étale groupoid is the integral of `c • ω` over
the objects, for a cutoff function `c`: a nonnegative function whose values at the targets of the
arrows out of each object sum to `1` (`TauCeti.Quiver.weightedIntegral`). We show that for every
continuous cutoff function `c` the measure `c ω` on the two discs is carried to the orbit space
as the weighted area measure `TauCeti.Toric.weightedReducedMeasure a b ε`, the area of the first
disc divided by `a`, or equally that of the second divided by `b`. So

* `∫ (h ∘ π) • ω = ∫ h` for every continuous function `h` on the orbit space, where `π` is the
  projection of the two discs to the orbit space and the right side is taken against the weighted
  area measure (`TauCeti.Toric.weightedIntegral_smul_weightedSliceForm`);
* the area of the weighted projective line is `(1 / a) π (2 ε / b) = 2 π ε / (a b)`
  (`TauCeti.Toric.weightedIntegral_weightedSliceForm`).

Weights with a common factor are allowed, and the ineffective isotropy is counted. For `a = b = 2`
the area is `π ε / 2`, half the area `π ε` of the sphere underlying the effective quotient.

The proof does not localize `ω` in one chart, since the pole omitted by each chart lies in the
support of `ω`. Instead the arrows out of an object are split by the disc containing their target.
The sum of `c` over the arrows into the first disc is a function `k₁` of the orbit. Averaging over
the residual group `ℤ / a`, which preserves the area of the disc, shows that the integral of `c`
over the first disc is that of `k₁` over the orbit space. The same holds for the second disc, and
`k₁ + k₂ = 1`.

## Main results

* `TauCeti.Toric.liouvilleMeasure_weightedSliceForm`: the area measure of the reduced form is
  Lebesgue measure on each disc.
* `TauCeti.Toric.lintegral_ofReal_mul_liouvilleMeasure_weightedSliceForm`,
  `TauCeti.Toric.integral_smul_liouvilleMeasure_weightedSliceForm`: integration of a function on the
  orbit space against `c ω` is integration against the weighted area measure.
* `TauCeti.Toric.weightedIntegral_smul_weightedSliceForm`: the same for the weighted integral.
* `TauCeti.Toric.weightedIntegral_weightedSliceForm`: the orbifold area is `2 π ε / (a b)`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (weighted projective spaces as
  symplectic quotients).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Section 2.1 (integration on orbifolds).
* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371
  (integration on proper étale groupoids with cutoff functions).
-/

public section

noncomputable section

open Complex MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace TauCeti.Toric

variable {a b d n : ℕ} {ε : ℝ}

/-! ### Sums over the arrows into a slice -/

section SliceSum

variable {G M X : Type*} [Group G] [MulAction G M]

/-- The sum of the values of `f` over the arrows into a slice. For a map `s : X → M` and a function
`f` on `X`, its value at the orbit of `z` is the sum of `f x` over the pairs `(g, x)` with
`g • z = s x`. Replacing `z` by `g₀ • z` multiplies the elements `g` by `g₀` on the right, so the
sum depends only on the orbit. -/
private def sliceSum (s : X → M) (f : X → ℝ≥0∞) : MulAction.orbitRel.Quotient G M → ℝ≥0∞ :=
  Quotient.lift (fun z ↦ ∑' p : {p : G × X // p.1 • z = s p.2}, f p.val.2) <| by
    rintro _ z ⟨g, rfl⟩
    let e : {p : G × X // p.1 • g • z = s p.2} ≃ {p : G × X // p.1 • z = s p.2} :=
      ((Equiv.mulRight g).prodCongr (Equiv.refl X)).subtypeEquiv fun p ↦ by
        simp [mul_smul]
    exact e.tsum_eq fun p ↦ f p.val.2

/-- The sum over the arrows into a slice, at the orbit of `z`. -/
private theorem sliceSum_mk (s : X → M) (f : X → ℝ≥0∞) (z : M) :
    sliceSum (G := G) s f (Quotient.mk _ z) =
      ∑' p : {p : G × X // p.1 • z = s p.2}, f p.val.2 :=
  rfl

/-- The sum over the arrows into a slice vanishes at the orbits which do not meet the slice. -/
private theorem sliceSum_eq_zero {s : X → M} (f : X → ℝ≥0∞) {q : MulAction.orbitRel.Quotient G M}
    (hq : q ∉ range fun x ↦ Quotient.mk (MulAction.orbitRel G M) (s x)) : sliceSum s f q = 0 := by
  induction q using Quotient.inductionOn with | _ z
  rw [sliceSum_mk]
  have : IsEmpty {p : G × X // p.1 • z = s p.2} :=
    ⟨fun p ↦ hq ⟨p.val.2, Quotient.sound ⟨p.val.1, p.property⟩⟩⟩
  exact tsum_empty

/-- If the slice maps openly to the orbit space, and the sum over the arrows into it is continuous
on the slice, then the sum is a measurable function on the orbit space. -/
private theorem measurable_sliceSum [TopologicalSpace X] [TopologicalSpace M]
    [MeasurableSpace (MulAction.orbitRel.Quotient G M)]
    [OpensMeasurableSpace (MulAction.orbitRel.Quotient G M)] {s : X → M} {f : X → ℝ≥0∞}
    (hs : IsOpenMap fun x ↦ Quotient.mk (MulAction.orbitRel G M) (s x))
    (hf : Continuous fun x ↦ sliceSum (G := G) s f (Quotient.mk _ (s x))) :
    Measurable (sliceSum (G := G) s f) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  -- On the open set of orbits meeting the slice the sum is continuous, and it vanishes elsewhere.
  have : sliceSum (G := G) s f ⁻¹' U =
      (fun x ↦ Quotient.mk (MulAction.orbitRel G M) (s x)) ''
          ((fun x ↦ sliceSum (G := G) s f (Quotient.mk _ (s x))) ⁻¹' U) ∪
        ((range fun x ↦ Quotient.mk (MulAction.orbitRel G M) (s x))ᶜ ∩ {_q | (0 : ℝ≥0∞) ∈ U}) := by
    ext q
    by_cases hq : q ∈ range fun x ↦ Quotient.mk (MulAction.orbitRel G M) (s x)
    · obtain ⟨x, rfl⟩ := hq
      simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, mem_compl_iff, mem_range_self,
        not_true, false_and, or_false]
      exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩
    · simp only [mem_preimage, sliceSum_eq_zero f hq, mem_union, mem_inter_iff, mem_compl_iff, hq,
        not_false_iff, true_and, mem_ofPred_eq, iff_or_self]
      rintro ⟨x, -, rfl⟩
      exact (hq (mem_range_self x)).elim
  rw [this]
  exact (hs _ (hU.preimage hf)).measurableSet.union
    (hs.isOpen_range.measurableSet.compl.inter (.const _))

end SliceSum

/-! ### Averaging over the residual group of a slice -/

/-- The rotation `w ↦ ζ w` of the disc `d |w|² < 2 ε`. -/
private def discRotation (d : ℕ) (ε : ℝ) (ζ : Circle) (w : weightedSliceDisc d ε) :
    weightedSliceDisc d ε :=
  ⟨(ζ : ℂ) * w, by simpa [-SetLike.coe_mem] using mem_weightedSliceDisc.1 w.property⟩

/-- The rotations of the disc are continuous. -/
private theorem continuous_discRotation (ζ : Circle) : Continuous (discRotation d ε ζ) :=
  (continuous_const.mul continuous_subtypeVal).subtype_mk _

/-- The rotations preserve the area of the disc `d |w|² < 2 ε`. -/
private theorem measurePreserving_discRotation (ζ : Circle) :
    MeasurePreserving (discRotation d ε ζ) (volume.comap Subtype.val)
      (volume.comap Subtype.val) := by
  have hme := MeasurableEmbedding.subtypeVal (weightedSliceDisc d ε).isOpen.measurableSet
  have hcont := continuous_discRotation (d := d) (ε := ε) ζ
  refine ⟨hcont.measurable, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply hcont.measurable hS]
  refine (hme.comap_apply _ _).trans (Eq.trans ?_ (hme.comap_apply _ _).symm)
  have himage : (Subtype.val '' (discRotation d ε ζ ⁻¹' S) : Set ℂ) =
      rotation ζ ⁻¹' (Subtype.val '' S) := by
    ext w
    simp only [mem_image, mem_preimage, rotation_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hw, rfl⟩
    · rintro ⟨v, hv, hvw⟩
      have hw : w ∈ weightedSliceDisc d ε := by
        simpa [hvw, -SetLike.coe_mem] using mem_weightedSliceDisc.1 v.property
      exact ⟨⟨w, hw⟩, by
        rwa [show discRotation d ε ζ ⟨w, hw⟩ = v from Subtype.ext hvw.symm], rfl⟩
  refine (congrArg volume himage).trans ?_
  exact (rotation ζ).measurePreserving.measure_preimage
    (hme.measurableSet_image' hS).nullMeasurableSet

section Slice

variable {s : weightedSliceDisc d ε → weightedEllipsoid a b ε}
  (hs : ∀ (u : Circle) w w', u • s w = s w' ↔ u ^ n = 1 ∧ (w' : ℂ) = (u : ℂ) ^ d * w)

include hs in
/-- An `n`-th root of unity `ζ` rotates the slice point over `w` to the one over `ζ ^ d w`. -/
private theorem smul_eq_apply_discRotation (ζ : (powMonoidHom n : Circle →* Circle).ker)
    (w : weightedSliceDisc d ε) : (ζ : Circle) • s w = s (discRotation d ε (ζ ^ d : Circle) w) :=
  (hs _ _ _).2 ⟨ζ.property, by simp [discRotation]⟩

include hs in
/-- **The arrows within a slice.** At a point of a slice with residual group the `n`-th roots of
unity, the sum over the arrows into the slice is the sum over the residual group. -/
private theorem sliceSum_mk_eq_sum [Fintype (powMonoidHom n : Circle →* Circle).ker]
    (f : weightedSliceDisc d ε → ℝ≥0∞) (w : weightedSliceDisc d ε) :
    sliceSum (G := Circle) s f (Quotient.mk _ (s w)) =
      ∑ ζ : (powMonoidHom n : Circle →* Circle).ker, f (discRotation d ε (ζ ^ d : Circle) w) := by
  rw [sliceSum_mk, ← tsum_fintype (L := .unconditional _)]
  let e : (powMonoidHom n : Circle →* Circle).ker ≃
      {p : Circle × weightedSliceDisc d ε // p.1 • s w = s p.2} :=
    { toFun := fun ζ ↦ ⟨(ζ, discRotation d ε (ζ ^ d : Circle) w), smul_eq_apply_discRotation hs ζ w⟩
      invFun := fun p ↦ ⟨p.val.1, ((hs _ _ _).1 p.property).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨u, v⟩, hp⟩ ↦ Subtype.ext <| Prod.ext rfl <| Subtype.ext <| by
        simpa [discRotation] using ((hs _ _ _).1 hp).2.symm }
  exact (e.tsum_eq fun p ↦ f p.val.2).symm

include hs in
/-- **Averaging over the residual group.** Let `s` be a slice over the disc `d |w|² < 2 ε`, on which
the residual group of `n`-th roots of unity acts by `w ↦ ζ ^ d w`. For a continuous function `f` on
the disc, the integral of `f` against a function `h` of the orbit is `1 / n` times the integral of
`h` times the sum of `f` over the residual group. -/
private theorem lintegral_mul_eq_of_slice [NeZero n] (hsc : Continuous s)
    (hopen : IsOpenMap fun w ↦
      Quotient.mk (MulAction.orbitRel Circle (weightedEllipsoid a b ε)) (s w))
    {f : weightedSliceDisc d ε → ℝ≥0∞} (hf : Continuous f) :
    Measurable (sliceSum (G := Circle) s f) ∧
    ∀ h : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞, Measurable h →
      ∫⁻ w, f w * h (Quotient.mk _ (s w)) ∂(volume.comap Subtype.val) =
        (n : ℝ≥0∞)⁻¹ * ∫⁻ w, sliceSum (G := Circle) s f (Quotient.mk _ (s w)) *
          h (Quotient.mk _ (s w)) ∂(volume.comap Subtype.val) := by
  let K := (powMonoidHom n : Circle →* Circle).ker
  have hK : Nat.card K = n := natCard_powMonoidHom_ker Circle n
  have : Finite K := Nat.finite_of_card_ne_zero (hK ▸ NeZero.ne n)
  have := Fintype.ofFinite K
  have : OpensMeasurableSpace (MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)) :=
    ⟨MeasurableSpace.generateFrom_le fun U hU ↦
      measurableSet_quotient.2 (hU.preimage continuous_quotient_mk').measurableSet⟩
  have hπ : Measurable fun w ↦
      Quotient.mk (MulAction.orbitRel Circle (weightedEllipsoid a b ε)) (s w) :=
    measurable_quotient_mk''.comp hsc.measurable
  refine ⟨measurable_sliceSum hopen ?_, fun h hh ↦ ?_⟩
  · simp only [sliceSum_mk_eq_sum hs]
    exact continuous_finsetSum _ fun ζ _ ↦ hf.comp (continuous_discRotation _)
  have hm : Measurable fun w ↦ f w * h (Quotient.mk _ (s w)) :=
    hf.measurable.mul (hh.comp hπ)
  -- Each root of unity contributes the same integral, since the rotations preserve area.
  have hterm (ζ : K) : ∫⁻ w, f (discRotation d ε (ζ ^ d : Circle) w) * h (Quotient.mk _ (s w))
      ∂(volume.comap Subtype.val) =
        ∫⁻ w, f w * h (Quotient.mk _ (s w)) ∂(volume.comap Subtype.val) := by
    rw [← (measurePreserving_discRotation (d := d) (ε := ε) (ζ ^ d : Circle)).lintegral_comp hm]
    refine lintegral_congr fun w ↦ ?_
    rw [← smul_eq_apply_discRotation hs,
      show Quotient.mk (MulAction.orbitRel Circle (weightedEllipsoid a b ε))
      ((ζ : Circle) • s w) = Quotient.mk _ (s w) from Quotient.sound ⟨ζ, rfl⟩]
  simp only [sliceSum_mk_eq_sum hs, Finset.sum_mul]
  rw [lintegral_finsetSum (f := fun (ζ : K) w ↦ f (discRotation d ε (ζ ^ d : Circle) w) *
    h (Quotient.mk _ (s w))) _ fun ζ _ ↦ (hf.comp (continuous_discRotation _)).measurable.mul
    (hh.comp hπ)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hK,
    nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simpa using NeZero.ne n) (by simp), one_mul]

end Slice

/-! ### The area measure of the reduced form -/

variable [NeZero a] [NeZero b] [NeZero ε]

/-- **The area measure of the reduced form** on the two slice discs is Lebesgue measure on each. -/
theorem liouvilleMeasure_weightedSliceForm :
    (weightedSliceForm a b ε).liouvilleMeasure 1 =
      (volume.comap Subtype.val).map Sum.inl + (volume.comap Subtype.val).map Sum.inr := by
  set m := (weightedSliceForm a b ε).liouvilleMeasure 1
  -- Each inclusion is an open embedding pulling the reduced form back to the area form.
  have key {D : Opens ℂ} {i : D → weightedSliceDisc b ε ⊕ weightedSliceDisc a ε}
      (hi : MeasurableEmbedding i) (his : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ i)
      (hval : Sum.elim Subtype.val Subtype.val ∘ i = Subtype.val) :
      (volume.comap Subtype.val).map i = m.restrict (range i) := by
    rw [← liouvilleMeasure_constSmooth_stdComplexSymplecticForm,
      ← SmoothTwoForm.liouvilleMeasure_mpullback_subtypeVal]
    refine hi.map_liouvilleMeasure (his.mdifferentiable (by simp)) ?_
    rw [weightedSliceForm_eq_mpullback, ← SmoothForm.coe_mpullback _ his,
      SmoothForm.mpullback_mpullback]
    exact congrArg Subtype.val (SmoothForm.mpullback_congr _ _ hval _)
  rw [key Topology.IsOpenEmbedding.inl.measurableEmbedding ContMDiff.inl rfl,
    key Topology.IsOpenEmbedding.inr.measurableEmbedding ContMDiff.inr rfl,
    ← Set.compl_range_inl, Measure.restrict_add_restrict_compl measurableSet_range_inl]

/-- **The sums over the arrows into the two slices add up to one**, for a cutoff function `c`. -/
private theorem sliceSum_add_sliceSum {c : weightedSliceDisc b ε ⊕ weightedSliceDisc a ε → ℝ}
    (hc : Quiver.IsCutoff (C := WeightedSliceGroupoid a b ε) c)
    (q : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε)) :
    sliceSum (G := Circle) (fun w ↦ weightedSlice a b ε (.inl w))
        (fun w ↦ ENNReal.ofReal (c (.inl w))) q +
      sliceSum (G := Circle) (fun u ↦ weightedSlice a b ε (.inr u))
        (fun u ↦ ENNReal.ofReal (c (.inr u))) q = 1 := by
  induction q using Quotient.inductionOn with | _ z
  obtain ⟨u, x, rfl⟩ := exists_smul_weightedSlice_eq z
  rw [show Quotient.mk (MulAction.orbitRel Circle (weightedEllipsoid a b ε))
    (u • weightedSlice a b ε x) = Quotient.mk _ (weightedSlice a b ε x) from
      Quotient.sound ⟨u, rfl⟩, sliceSum_mk, sliceSum_mk]
  let x' : WeightedSliceGroupoid a b ε := x
  have hfin := hc.finite_support_sigma (isLocalHomeomorph_source_weightedSliceGroupoid a b ε) x'
  have h1 : ∑' p : Σ y : WeightedSliceGroupoid a b ε, (x' ⟶ y),
      ENNReal.ofReal (c p.1) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (f := fun p : Σ y : WeightedSliceGroupoid a b ε, (x' ⟶ y) ↦ c p.1)
      (fun p ↦ hc.nonneg p.1) (summable_of_hasFiniteSupport hfin), tsum_eq_finsum hfin,
      hc.finsum_sigma_eq_one, ENNReal.ofReal_one]
  -- The arrows out of `x` are those into the first disc and those into the second.
  let e : ({p : Circle × weightedSliceDisc b ε //
        p.1 • weightedSlice a b ε x = weightedSlice a b ε (.inl p.2)} ⊕
      {p : Circle × weightedSliceDisc a ε //
        p.1 • weightedSlice a b ε x = weightedSlice a b ε (.inr p.2)}) ≃
      Σ y : WeightedSliceGroupoid a b ε, (x' ⟶ y) :=
    { toFun := Sum.elim
        (fun p ↦ ⟨.inl p.val.2, (weightedSliceGroupoidHomEquiv x' _).symm ⟨p.val.1, p.property⟩⟩)
        (fun p ↦ ⟨.inr p.val.2, (weightedSliceGroupoidHomEquiv x' _).symm ⟨p.val.1, p.property⟩⟩)
      invFun := fun
        | ⟨.inl w, f⟩ => .inl ⟨(weightedSliceGroupoidHomEquiv x' (.inl w) f, w),
            (weightedSliceGroupoidHomEquiv x' (.inl w) f).property⟩
        | ⟨.inr w, f⟩ => .inr ⟨(weightedSliceGroupoidHomEquiv x' (.inr w) f, w),
            (weightedSliceGroupoidHomEquiv x' (.inr w) f).property⟩
      left_inv := by rintro (p | p) <;> simp
      right_inv := by rintro ⟨w | w, f⟩ <;> simp }
  rw [← h1, ← e.tsum_eq, CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  rfl

/-! ### Integration on the orbifold -/

/-- **Cutoff integration computes the weighted area measure.** For a continuous cutoff function `c`
of the groupoid of the two slice charts and a measurable function `h ≥ 0` on the orbit space
`E / S¹`, the integral of `c` times `h` over the two slice discs, against the area measure of the
reduced form, is the integral of `h` against the weighted area measure. -/
theorem lintegral_ofReal_mul_liouvilleMeasure_weightedSliceForm
    {c : weightedSliceDisc b ε ⊕ weightedSliceDisc a ε → ℝ}
    (hc : Quiver.IsCutoff (C := WeightedSliceGroupoid a b ε) c) (hcc : Continuous c)
    {h : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ x, ENNReal.ofReal (c x) * h (Quotient.mk _ (weightedSlice a b ε x))
        ∂(weightedSliceForm a b ε).liouvilleMeasure 1 =
      ∫⁻ q, h q ∂weightedReducedMeasure a b ε := by
  have hs : Continuous (weightedSlice a b ε) := contMDiff_weightedSlice.continuous
  have hπ : Measurable fun x ↦ Quotient.mk (MulAction.orbitRel Circle (weightedEllipsoid a b ε))
      (weightedSlice a b ε x) := measurable_quotient_mk''.comp hs.measurable
  have hF : Measurable fun x ↦ ENNReal.ofReal (c x) * h (Quotient.mk _ (weightedSlice a b ε x)) :=
    hcc.measurable.ennreal_ofReal.mul (hh.comp hπ)
  obtain ⟨hm₁, h₁⟩ := lintegral_mul_eq_of_slice (n := a) (d := b)
    (s := fun w ↦ weightedSlice a b ε (.inl w)) (fun _ _ _ ↦ smul_weightedSlice_inl_eq_inl_iff)
    (hs.comp continuous_inl) (by simpa only [mk_weightedSlice_inl] using
      isOpenMap_weightedSliceChartFst)
    (ENNReal.continuous_ofReal.comp (hcc.comp continuous_inl))
  obtain ⟨hm₂, h₂⟩ := lintegral_mul_eq_of_slice (n := b) (d := a)
    (s := fun w ↦ weightedSlice a b ε (.inr w)) (fun _ _ _ ↦ smul_weightedSlice_inr_eq_inr_iff)
    (hs.comp continuous_inr) (by simpa only [mk_weightedSlice_inr] using
      isOpenMap_weightedSliceChartSnd)
    (ENNReal.continuous_ofReal.comp (hcc.comp continuous_inr))
  rw [liouvilleMeasure_weightedSliceForm, lintegral_add_measure, lintegral_map hF measurable_inl,
    lintegral_map hF measurable_inr]
  simp only [mk_weightedSlice_inl, mk_weightedSlice_inr] at h₁ h₂ ⊢
  refine (congrArg₂ (· + ·)
    ((h₁ h hh).trans (lintegral_weightedReducedMeasure (hm₁.mul hh)).symm)
    ((h₂ h hh).trans
      (lintegral_weightedReducedMeasure_eq_weightedSliceChartSnd (hm₂.mul hh)).symm)).trans ?_
  rw [← lintegral_add_left (hm₁.mul hh)]
  refine lintegral_congr fun q ↦ ?_
  simp only [Pi.mul_apply]
  rw [← add_mul]
  exact (congrArg (· * h q) (sliceSum_add_sliceSum hc q)).trans (one_mul _)

/-- **Cutoff integration computes the weighted area measure**, for functions with values in a normed
space. -/
theorem integral_smul_liouvilleMeasure_weightedSliceForm
    {c : weightedSliceDisc b ε ⊕ weightedSliceDisc a ε → ℝ}
    (hc : Quiver.IsCutoff (C := WeightedSliceGroupoid a b ε) c) (hcc : Continuous c)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → F}
    (hh : AEStronglyMeasurable h (weightedReducedMeasure a b ε)) :
    ∫ x, c x • h (Quotient.mk _ (weightedSlice a b ε x))
        ∂(weightedSliceForm a b ε).liouvilleMeasure 1 =
      ∫ q, h q ∂weightedReducedMeasure a b ε := by
  have hs : Continuous (weightedSlice a b ε) := contMDiff_weightedSlice.continuous
  have hπ : Measurable fun x ↦ Quotient.mk (MulAction.orbitRel Circle (weightedEllipsoid a b ε))
      (weightedSlice a b ε x) := measurable_quotient_mk''.comp hs.measurable
  have hmap : (((weightedSliceForm a b ε).liouvilleMeasure 1).withDensity
      fun x ↦ ENNReal.ofReal (c x)).map (fun x ↦ Quotient.mk _ (weightedSlice a b ε x)) =
        weightedReducedMeasure a b ε := by
    refine Measure.ext_of_lintegral _ fun h hh ↦ ?_
    rw [lintegral_map hh hπ, lintegral_withDensity_eq_lintegral_mul _
      hcc.measurable.ennreal_ofReal (g := fun x ↦ h (Quotient.mk _ (weightedSlice a b ε x)))
      (hh.comp hπ)]
    exact lintegral_ofReal_mul_liouvilleMeasure_weightedSliceForm hc hcc hh
  rw [← hmap, integral_map hπ.aemeasurable (by rwa [hmap]),
    integral_withDensity_eq_integral_toReal_smul hcc.measurable.ennreal_ofReal (by simp)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [ENNReal.toReal_ofReal (hc.nonneg x)])

omit [NeZero a] [NeZero b] in
/-- The points of the disc `d |w|² < 2 ε` with `d |w|² ≤ ε` form a compact set. -/
private theorem isCompact_setOf_mul_norm_sq_le (hd : 0 < d) :
    IsCompact {w : weightedSliceDisc d ε | d * ‖(w : ℂ)‖ ^ 2 ≤ ε} := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Subtype.isCompact_iff]
  have himage : ((↑) '' {w : weightedSliceDisc d ε | d * ‖(w : ℂ)‖ ^ 2 ≤ ε} : Set ℂ) =
      {w | d * ‖w‖ ^ 2 ≤ ε} := by
    refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hw) fun w hw ↦ ?_
    have h₀ : 0 ≤ d * ‖w‖ ^ 2 := by positivity
    have hε : 0 < ε := lt_of_le_of_ne (h₀.trans hw) (NeZero.ne ε).symm
    exact ⟨⟨w, mem_weightedSliceDisc.2 (by linarith [show d * ‖w‖ ^ 2 ≤ ε from hw])⟩, hw, rfl⟩
  rw [himage]
  refine (isCompact_closedBall (0 : ℂ) √(ε / d)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun w hw ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hd').2 hw)

/-- **The coarse space is compact**: there is a compact set of objects meeting every isomorphism
class of the groupoid of the two slice charts, the points `w` and `v` with `b |w|² ≤ ε` and
`a |v|² ≤ ε`. -/
private theorem exists_isCompact_forall_exists_hom :
    ∃ K : Set (WeightedSliceGroupoid a b ε), IsCompact K ∧
      Quiver.Total.right '' (Quiver.Total.left ⁻¹' K) = univ := by
  refine ⟨Sum.inl '' {w : weightedSliceDisc b ε | b * ‖(w : ℂ)‖ ^ 2 ≤ ε} ∪
      Sum.inr '' {v : weightedSliceDisc a ε | a * ‖(v : ℂ)‖ ^ 2 ≤ ε},
    ((isCompact_setOf_mul_norm_sq_le (NeZero.pos b)).image continuous_inl).union
      ((isCompact_setOf_mul_norm_sq_le (NeZero.pos a)).image continuous_inr),
    eq_univ_of_forall fun x ↦ ?_⟩
  -- It suffices to rotate the slice point of `x` to a slice point over the compact set.
  suffices h : ∃ y ∈ Sum.inl '' {w : weightedSliceDisc b ε | b * ‖(w : ℂ)‖ ^ 2 ≤ ε} ∪
      Sum.inr '' {v : weightedSliceDisc a ε | a * ‖(v : ℂ)‖ ^ 2 ≤ ε},
      ∃ u : Circle, u • weightedSlice a b ε x = weightedSlice a b ε y by
    obtain ⟨y, hy, u, hu⟩ := h
    exact ⟨⟨y, x, (weightedSliceGroupoidHomEquiv y x).symm ⟨u⁻¹, by rw [← hu, inv_smul_smul]⟩⟩,
      hy, rfl⟩
  have hz := (weightedSlice a b ε x).property
  have hsum := mem_weightedEllipsoid.1 hz
  have h₁ : 0 ≤ a * ‖(weightedSlice a b ε x : ℂ × ℂ).1‖ ^ 2 := by positivity
  have h₂ : 0 ≤ b * ‖(weightedSlice a b ε x : ℂ × ℂ).2‖ ^ 2 := by positivity
  have hε : 0 < ε := lt_of_le_of_ne (by linarith) (NeZero.ne ε).symm
  rcases le_or_gt (b * ‖(weightedSlice a b ε x : ℂ × ℂ).2‖ ^ 2) ε with h | h
  · obtain ⟨u, hu⟩ := exists_weightedRotation_eq_weightedSliceFst (NeZero.pos a) hz
    have hw : b * ‖(u : ℂ) ^ b * (weightedSlice a b ε x : ℂ × ℂ).2‖ ^ 2 ≤ ε := by
      simpa [norm_pow] using h
    exact ⟨.inl ⟨_, mem_weightedSliceDisc.2 (by linarith)⟩, .inl ⟨_, hw, rfl⟩, u,
      Subtype.ext (by rw [coe_smul_weightedEllipsoid, hu, coe_weightedSlice_inl])⟩
  · obtain ⟨u, hu⟩ := exists_weightedRotation_eq_weightedSliceSnd (NeZero.pos b) hz
    have hv : a * ‖(u : ℂ) ^ a * (weightedSlice a b ε x : ℂ × ℂ).1‖ ^ 2 ≤ ε := by
      have : a * ‖(weightedSlice a b ε x : ℂ × ℂ).1‖ ^ 2 ≤ ε := by linarith
      simpa [norm_pow] using this
    exact ⟨.inr ⟨_, mem_weightedSliceDisc.2 (by linarith)⟩, .inr ⟨_, hv, rfl⟩, u,
      Subtype.ext (by rw [coe_smul_weightedEllipsoid, hu, coe_weightedSlice_inr])⟩

/-- **Integration on the weighted projective line.** For a continuous function `h` on the orbit
space `E / S¹`, the weighted integral of `h • ω` over the groupoid of the two slice charts, for the
reduced form `ω` and its symplectic orientation, is the integral of `h` against the weighted area
measure `TauCeti.Toric.weightedReducedMeasure a b ε`. -/
theorem weightedIntegral_smul_weightedSliceForm
    {h : MulAction.orbitRel.Quotient Circle (weightedEllipsoid a b ε) → ℝ} (hh : Continuous h) :
    Quiver.weightedIntegral (C := WeightedSliceGroupoid a b ε) (I := 𝓘(ℝ, ℂ)) (k := 2 * 1)
        (isSymplectic_weightedSliceForm.isNondegenerate.volumeOrientation
          Complex.finrank_real_complex)
        (fun x ↦ h (Quotient.mk _ (weightedSlice a b ε x)) • (weightedSliceForm a b ε).val x) =
      ∫ q, h q ∂weightedReducedMeasure a b ε := by
  have hs : Continuous (weightedSlice a b ε) := contMDiff_weightedSlice.continuous
  have ht := (IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ))
    (C := WeightedSliceGroupoid a b ε))
  have : LocallyCompactSpace (WeightedSliceGroupoid a b ε) :=
    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, ℂ)
  obtain ⟨c₀, hc₀, hc₀s⟩ := Quiver.exists_isCutoff_contMDiff (C := WeightedSliceGroupoid a b ε)
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (n := ⊤)
    (IsProperEtaleGroupoid.isProperMap_source_target (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)))
    IsProperEtaleGroupoid.isLocalDiffeomorph_source ht
  refine Quiver.weightedIntegral_eq_of_forall_isCutoff _ ⟨c₀, hc₀, hc₀s.continuous⟩
    fun c hc hcc ↦ ?_
  obtain ⟨K, hK, hKuniv⟩ := exists_isCompact_forall_exists_hom (a := a) (b := b) (ε := ε)
  have hcomp : HasCompactSupport fun x ↦ c x • h (Quotient.mk _ (weightedSlice a b ε x)) :=
    hc.isCompact_tsupport_smul ht.contMDiff.continuous hK (hKuniv ▸ subset_univ _)
  have hcont : Continuous fun x ↦ c x • h (Quotient.mk _ (weightedSlice a b ε x)) :=
    hcc.smul (hh.comp (continuous_quotient_mk'.comp hs))
  have hhm : Measurable h :=
    measurable_from_quotient.2 (hh.comp continuous_quotient_mk').measurable
  have key := isSymplectic_weightedSliceForm.isNondegenerate.integralTopForm_fun_smul_volumeForm
    (n := 1) hcont hcomp
  rw [integral_smul_liouvilleMeasure_weightedSliceForm hc hcc hhm.aestronglyMeasurable,
    SmoothTwoForm.volumeForm_one] at key
  exact (congrArg _ (funext fun x ↦ smul_smul _ _ _)).trans key

/-- **The orbifold area of the weighted projective line.** For positive weights `a`, `b` and
`ε > 0`, the weighted integral of the reduced form over the groupoid of the two slice charts of the
ellipsoid `a |z₁|² + b |z₂|² = 2 ε` is `2 π ε / (a b)`. Every orbit is weighted by the inverse order
of its stabilizer, including any ineffective part. -/
theorem weightedIntegral_weightedSliceForm (hε : 0 < ε) :
    Quiver.weightedIntegral (C := WeightedSliceGroupoid a b ε) (I := 𝓘(ℝ, ℂ)) (k := 2 * 1)
        (isSymplectic_weightedSliceForm.isNondegenerate.volumeOrientation
          Complex.finrank_real_complex) (weightedSliceForm a b ε).val =
      2 * Real.pi * ε / (a * b) := by
  have := weightedIntegral_smul_weightedSliceForm (a := a) (b := b) (ε := ε)
    (h := fun _ ↦ 1) continuous_const
  simp only [one_smul] at this
  refine this.trans ?_
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, weightedReducedMeasure_univ,
    ENNReal.toReal_ofReal (by positivity)]

end TauCeti.Toric
