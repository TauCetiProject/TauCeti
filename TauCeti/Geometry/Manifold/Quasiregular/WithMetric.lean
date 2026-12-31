/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.HilbertSchmidtDistortion
public import TauCeti.Geometry.Manifold.Quasiregular.InnerDistortion
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Orientation
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison
import TauCeti.Geometry.Manifold.Quasiregular.ContMDiff
import TauCeti.Geometry.Manifold.Quasiregular.Postcomposition
import TauCeti.Geometry.Manifold.Quasiregular.Precomposition
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving

/-!
# Quasiregular maps under a change of metrics

Let `M` and `N` be oriented manifolds of dimension `n ≥ 1` with boundaryless models, let `g`, `g'`
be continuous metrics on `M` and `h`, `h'` continuous metrics on `N`, and let `f : M → N` be any
map. This file compares the distortions of `f` for `(g, h)` and for `(g', h')`, that is, of the
maps

    toWithMetric h ∘ f ∘ ofWithMetric : WithMetric g → WithMetric h,
    toWithMetric h' ∘ f ∘ ofWithMetric : WithMetric g' → WithMetric h'.

**Comparable metrics.** If `a |v|_g ≤ |v|_{g'} ≤ b |v|_g` and `α |w|_h ≤ |w|_{h'} ≤ β |w|_h` with
`0 < a ≤ b` and `0 < α ≤ β`, then the outer distortions for the two pairs of metrics are at most
`(b β / (a α))ⁿ` times each other. The comparisons are stated for the squares of the norms. Any two
continuous metrics on a compact manifold are comparable, so the quasiregular maps between compact
manifolds do not depend on the metrics, nor do those from a fixed Riemannian manifold, such as
`ℝⁿ`, to a compact manifold depend on the metric of the target.

**Conformal metrics.** If `g' = c g` and `h' = d h` for functions `c` on `M` and `d` on `N`, bounded
or not, then the outer, inner, maximal and Hilbert–Schmidt distortions of every map are the same
for `(g, h)` and for `(g', h')`. The functions `c` and `d` are automatically positive.

Both statements follow from the behaviour of the distortions under composition, since the second map
above is the first one preceded and followed by the identity between the copies of one manifold
carrying two metrics (`TauCeti.WithMetric.diffeomorphWithMetric`).

## Main results

* `TauCeti.isKQuasiregularMap_diffeomorphWithMetric`,
  `TauCeti.Manifold.Orientation.outerDistortion_diffeomorphWithMetric_eq_one`: the identity between
  two copies of one manifold, for comparable and for conformal metrics.
* `TauCeti.Manifold.Orientation.outerDistortion_withMetric_le`,
  `TauCeti.Manifold.Orientation.outerDistortion_withMetric_le_symm`,
  `TauCeti.IsKQuasiregularMap.withMetric`: comparable metrics.
* `TauCeti.isQuasiregularMap_withMetric_iff`, `TauCeti.isQuasiregularMap_withMetric_target_iff`:
  independence of the metrics on compact manifolds.
* `TauCeti.Manifold.Orientation.outerDistortion_withMetric_eq`,
  `TauCeti.Manifold.Orientation.innerDistortion_withMetric_eq`,
  `TauCeti.Manifold.Orientation.maximalDistortion_withMetric_eq`,
  `TauCeti.Manifold.Orientation.hilbertSchmidtDistortion_withMetric_eq`,
  `TauCeti.isKQuasiregularMap_withMetric_iff`: conformal metrics.

## References

* S. Rickman, *Quasiregular Mappings*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 26,
  Springer, 1993, Ch. I.
* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1, p. 1.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff ENNReal Manifold

namespace TauCeti

open WithMetric Manifold.Orientation

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {n : ℕ} [NeZero n] {k k' l l' : ℕ∞ω}
  {oM : Manifold.Orientation I M (Fin n)} {oN : Manifold.Orientation J N (Fin n)}
  {g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)}
  {g' : ContMDiffRiemannianMetric I k' E (fun x : M ↦ TangentSpace I x)}
  {h : ContMDiffRiemannianMetric J l F (fun y : N ↦ TangentSpace J y)}
  {h' : ContMDiffRiemannianMetric J l' F (fun y : N ↦ TangentSpace J y)}
  {a b α β K : ℝ} {c : M → ℝ} {d : N → ℝ} {f : M → N}

/-! ### The identity between two copies of a manifold -/

/-- If the norms of the metrics `g` and `g'` satisfy `a |v| ≤ |v|' ≤ b |v|` with `0 < a ≤ b`, then
the identity from the copy of `M` carrying `g` to the copy carrying `g'` is
`(b / a)ⁿ`-quasiregular. The comparison is stated for the squares of the norms. -/
theorem isKQuasiregularMap_diffeomorphWithMetric (ha : 0 < a) (hab : a ≤ b)
    (hlower : ∀ x (v : TangentSpace I x), a ^ 2 * g.inner x v v ≤ g'.inner x v v)
    (hupper : ∀ x (v : TangentSpace I x), g'.inner x v v ≤ b ^ 2 * g.inner x v v) :
    IsKQuasiregularMap (oM.withMetric g) (oM.withMetric g') ((b / a) ^ n)
      (diffeomorphWithMetric g g' 1) := by
  refine (diffeomorphWithMetric g g' 1).contMDiff.isKQuasiregularMap_of_isOrientationPreservingAt
    (oM.isOrientationPreservingAt_diffeomorphWithMetric g g' 1) ha hab (fun x v ↦ ?_) fun x v ↦ ?_
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, norm_sq_mfderiv_diffeomorphWithMetric g' one_ne_zero, norm_sq_eq_inner]
    exact hlower _ _
  · refine le_of_sq_le_sq ?_ (mul_nonneg (ha.le.trans hab) (norm_nonneg _))
    rw [mul_pow, norm_sq_mfderiv_diffeomorphWithMetric g' one_ne_zero, norm_sq_eq_inner]
    exact hupper _ _

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [FiniteDimensional ℝ E] in
/-- If `g' = c g`, then `c⁻¹ g' = g`: at a point where `c` vanishes there are no nonzero tangent
vectors. -/
private theorem inner_eq_inv_mul_of_inner_eq_mul
    (hg : ∀ x (v : TangentSpace I x), g'.inner x v v = c x * g.inner x v v) (x : M)
    (v : TangentSpace I x) : g.inner x v v = (c x)⁻¹ * g'.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  have hc : c x ≠ 0 := fun hc ↦ (g'.pos x v hv).ne' (by rw [hg, hc, zero_mul])
  rw [hg, inv_mul_cancel_left₀ hc]

namespace Manifold.Orientation

/-- If `g' = c g` for a function `c` on `M`, then the identity from the copy of `M` carrying `g` to
the copy carrying `g'` has outer distortion one. -/
theorem outerDistortion_diffeomorphWithMetric_eq_one
    (hg : ∀ x (v : TangentSpace I x), g'.inner x v v = c x * g.inner x v v) :
    (oM.withMetric g).outerDistortion (oM.withMetric g') (diffeomorphWithMetric g g' 1) = 1 := by
  refine le_antisymm ((diffeomorphWithMetric g g' 1).contMDiff.outerDistortion_le_iff.mpr
    ⟨le_rfl, fun x ↦ ?_⟩) one_le_outerDistortion
  let := (oM.withMetric g).fact_finrank_tangentSpace x
  let := (oM.withMetric g').fact_finrank_tangentSpace (diffeomorphWithMetric g g' 1 x)
  have : Nontrivial (TangentSpace I x) := Module.nontrivial_of_finrank_pos (R := ℝ)
    ((Fact.out : Module.finrank ℝ (TangentSpace I x) = n).symm ▸ NeZero.pos n)
  have hnorm (v : TangentSpace I x) :
      ‖mfderiv I I (diffeomorphWithMetric g g' 1) x v‖ ^ 2 = c x.ofWithMetric * ‖v‖ ^ 2 := by
    rw [norm_sq_mfderiv_diffeomorphWithMetric g' one_ne_zero, norm_sq_eq_inner, hg]
  have hpres := oM.isOrientationPreservingAt_diffeomorphWithMetric g g' 1 x
  have hc : 0 < c x.ofWithMetric := by
    obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
    have hv' : mfderiv I I (diffeomorphWithMetric g g' 1) x v ≠ 0 := fun h₀ ↦
      hv (hpres.isInvertible_mfderiv.injective (h₀.trans (map_zero _).symm))
    exact pos_of_mul_pos_left (hnorm v ▸ pow_pos (norm_pos_iff.mpr hv') 2) (sq_nonneg _)
  have hnorm' (v : TangentSpace I x) :
      ‖mfderiv I I (diffeomorphWithMetric g g' 1) x v‖ = √(c x.ofWithMetric) * ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (mfderiv I I (diffeomorphWithMetric g g' 1) x v)), hnorm,
      Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg v)]
  have hle := _root_.Orientation.outerDistortion_le_ofReal_div_pow _ _
    (isOrientationPreservingAt_iff_orientedJacobian_pos.mp hpres) (Real.sqrt_pos.mpr hc)
    (Real.sqrt_nonneg _) (fun v ↦ (hnorm' v).ge) fun v ↦ (hnorm' v).le
  rwa [div_self (Real.sqrt_pos.mpr hc).ne', one_pow, ENNReal.ofReal_one] at hle

end Manifold.Orientation

variable [I.Boundaryless] [J.Boundaryless]

/-! ### Comparable metrics -/

namespace Manifold.Orientation

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ F] [I.Boundaryless]
  [J.Boundaryless] in
/-- The map `f` for the metrics `g'` and `h'` is `f` for `g` and `h`, preceded and followed by
identity diffeomorphisms. -/
private theorem toWithMetric_comp_ofWithMetric_eq :
    toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M) =
      diffeomorphWithMetric h h' 1 ∘ (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) ∘
        diffeomorphWithMetric g' g 1 := by
  ext x
  simp

/-- The outer distortion of `f` for the metrics `g'` and `h'` is at most that for `g` and `h`,
multiplied by the outer distortions of the identity diffeomorphisms. -/
private theorem outerDistortion_withMetric_le_mul [MeasureSpace F] [BorelSpace F]
    [(volume : Measure F).IsAddHaarMeasure] :
    (oM.withMetric g').outerDistortion (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) ≤
      (oN.withMetric h).outerDistortion (oN.withMetric h') (diffeomorphWithMetric h h' 1) *
        ((oM.withMetric g').outerDistortion (oM.withMetric g) (diffeomorphWithMetric g' g 1) *
          (oM.withMetric g).outerDistortion (oN.withMetric h)
            (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M))) := by
  rw [toWithMetric_comp_ofWithMetric_eq (g := g) (h := h)]
  exact (outerDistortion_contMDiff_comp_le (oN := oN.withMetric h)
    (diffeomorphWithMetric h h' 1).contMDiff).trans
      (mul_le_mul' le_rfl (outerDistortion_comp_isLocalDiffeomorph_le
        (diffeomorphWithMetric g' g 1).isLocalDiffeomorph le_rfl))

/-- **Outer distortion under a change of metrics.** If the norms of the metrics satisfy
`a |v|_g ≤ |v|_{g'} ≤ b |v|_g` on `M` and `α |w|_h ≤ |w|_{h'} ≤ β |w|_h` on `N`, then the outer
distortion of `f` for `g'` and `h'` is at most `(b β / (a α))ⁿ` times that for `g` and `h`. The
comparisons are stated for the squares of the norms. -/
theorem outerDistortion_withMetric_le (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hαβ : α ≤ β)
    (hgl : ∀ x (v : TangentSpace I x), a ^ 2 * g.inner x v v ≤ g'.inner x v v)
    (hgu : ∀ x (v : TangentSpace I x), g'.inner x v v ≤ b ^ 2 * g.inner x v v)
    (hhl : ∀ y (w : TangentSpace J y), α ^ 2 * h.inner y w w ≤ h'.inner y w w)
    (hhu : ∀ y (w : TangentSpace J y), h'.inner y w w ≤ β ^ 2 * h.inner y w w) (f : M → N) :
    (oM.withMetric g').outerDistortion (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) ≤
      ENNReal.ofReal ((b * β / (a * α)) ^ n) *
        (oM.withMetric g).outerDistortion (oN.withMetric h)
          (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : MeasureSpace F := ⟨Measure.addHaar⟩
  have : (volume : Measure F).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar).IsAddHaarMeasure
  have hb : 0 < b := ha.trans_le hab
  have hM : IsKQuasiregularMap (oM.withMetric g') (oM.withMetric g) ((a⁻¹ / b⁻¹) ^ n)
      (diffeomorphWithMetric g' g 1) :=
    isKQuasiregularMap_diffeomorphWithMetric (inv_pos.mpr hb) (inv_anti₀ ha hab)
      (fun x v ↦ by rw [inv_pow, inv_mul_le_iff₀ (pow_pos hb 2)]; exact hgu x v)
      fun x v ↦ by rw [inv_pow, le_inv_mul_iff₀ (pow_pos ha 2)]; exact hgl x v
  have hN : IsKQuasiregularMap (oN.withMetric h) (oN.withMetric h') ((β / α) ^ n)
      (diffeomorphWithMetric h h' 1) :=
    isKQuasiregularMap_diffeomorphWithMetric hα hαβ hhl hhu
  have hconst : (b * β / (a * α)) ^ n = (β / α) ^ n * (a⁻¹ / b⁻¹) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [hconst, ENNReal.ofReal_mul (pow_nonneg (div_nonneg (hα.le.trans hαβ) hα.le) n), mul_assoc]
  exact outerDistortion_withMetric_le_mul.trans
    (mul_le_mul' (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hN)
      (mul_le_mul' (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hM) le_rfl))

/-- The bound of `outerDistortion_withMetric_le` with the roles of the metrics exchanged: under the
same comparisons, the outer distortion of `f` for `g` and `h` is at most `(b β / (a α))ⁿ` times that
for `g'` and `h'`. -/
theorem outerDistortion_withMetric_le_symm (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hαβ : α ≤ β)
    (hgl : ∀ x (v : TangentSpace I x), a ^ 2 * g.inner x v v ≤ g'.inner x v v)
    (hgu : ∀ x (v : TangentSpace I x), g'.inner x v v ≤ b ^ 2 * g.inner x v v)
    (hhl : ∀ y (w : TangentSpace J y), α ^ 2 * h.inner y w w ≤ h'.inner y w w)
    (hhu : ∀ y (w : TangentSpace J y), h'.inner y w w ≤ β ^ 2 * h.inner y w w) (f : M → N) :
    (oM.withMetric g).outerDistortion (oN.withMetric h)
        (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) ≤
      ENNReal.ofReal ((b * β / (a * α)) ^ n) *
        (oM.withMetric g').outerDistortion (oN.withMetric h')
          (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) := by
  have hb : 0 < b := ha.trans_le hab
  have hβ : 0 < β := hα.trans_le hαβ
  have hconst : b * β / (a * α) = a⁻¹ * α⁻¹ / (b⁻¹ * β⁻¹) := by field_simp
  rw [hconst]
  exact outerDistortion_withMetric_le (inv_pos.mpr hb) (inv_anti₀ ha hab) (inv_pos.mpr hβ)
    (inv_anti₀ hα hαβ)
    (fun x v ↦ by rw [inv_pow, inv_mul_le_iff₀ (pow_pos hb 2)]; exact hgu x v)
    (fun x v ↦ by rw [inv_pow, le_inv_mul_iff₀ (pow_pos ha 2)]; exact hgl x v)
    (fun y w ↦ by rw [inv_pow, inv_mul_le_iff₀ (pow_pos hβ 2)]; exact hhu y w)
    (fun y w ↦ by rw [inv_pow, le_inv_mul_iff₀ (pow_pos hα 2)]; exact hhl y w) f

end Manifold.Orientation

/-- **Quasiregularity under a change of metrics.** If the norms of the metrics satisfy
`a |v|_g ≤ |v|_{g'} ≤ b |v|_g` on `M` and `α |w|_h ≤ |w|_{h'} ≤ β |w|_h` on `N`, then a map that is
`K`-quasiregular for `g` and `h` is `(b β / (a α))ⁿ K`-quasiregular for `g'` and `h'`. The
comparisons are stated for the squares of the norms. -/
theorem IsKQuasiregularMap.withMetric
    (hf : IsKQuasiregularMap (oM.withMetric g) (oN.withMetric h) K
      (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)))
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hαβ : α ≤ β)
    (hgl : ∀ x (v : TangentSpace I x), a ^ 2 * g.inner x v v ≤ g'.inner x v v)
    (hgu : ∀ x (v : TangentSpace I x), g'.inner x v v ≤ b ^ 2 * g.inner x v v)
    (hhl : ∀ y (w : TangentSpace J y), α ^ 2 * h.inner y w w ≤ h'.inner y w w)
    (hhu : ∀ y (w : TangentSpace J y), h'.inner y w w ≤ β ^ 2 * h.inner y w w) :
    IsKQuasiregularMap (oM.withMetric g') (oN.withMetric h') ((b * β / (a * α)) ^ n * K)
      (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) := by
  rw [isKQuasiregularMap_iff_outerDistortion_le_ofReal, ENNReal.ofReal_mul (pow_nonneg (div_nonneg
    (mul_nonneg (ha.le.trans hab) (hα.le.trans hαβ)) (mul_pos ha hα).le) n)]
  exact (outerDistortion_withMetric_le ha hab hα hαβ hgl hgu hhl hhu f).trans
    (mul_le_mul' le_rfl (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hf))

/-! ### Compact manifolds -/

omit [I.Boundaryless] in
/-- On a compact manifold the identity between the copies carrying two metrics is quasiregular. -/
private theorem isQuasiregularMap_diffeomorphWithMetric [CompactSpace M] :
    IsQuasiregularMap (oM.withMetric g) (oM.withMetric g') (diffeomorphWithMetric g g' 1) :=
  (diffeomorphWithMetric g g' 1).contMDiff.isQuasiregularMap_of_isOrientationPreservingAt
    (oM.isOrientationPreservingAt_diffeomorphWithMetric g g' 1)

/-- One direction of `isQuasiregularMap_withMetric_target_iff`. -/
private theorem IsQuasiregularMap.withMetric_target
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [CompactSpace N]
    (hf : IsQuasiregularMap oM (oN.withMetric h) (toWithMetric h ∘ f)) :
    IsQuasiregularMap oM (oN.withMetric h') (toWithMetric h' ∘ f) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : MeasureSpace F := ⟨Measure.addHaar⟩
  have : (volume : Measure F).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar).IsAddHaarMeasure
  have hcomp : toWithMetric h' ∘ f = diffeomorphWithMetric h h' 1 ∘ (toWithMetric h ∘ f) := by
    ext x
    simp
  rw [hcomp]
  exact hf.contMDiff_comp isQuasiregularMap_diffeomorphWithMetric
    (diffeomorphWithMetric h h' 1).contMDiff

variable (oM oN h h' f) in
/-- **The quasiregular maps into a compact manifold do not depend on its metric.** The source is any
oriented Riemannian manifold, for instance `ℝⁿ`. -/
theorem isQuasiregularMap_withMetric_target_iff [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [CompactSpace N] :
    IsQuasiregularMap oM (oN.withMetric h) (toWithMetric h ∘ f) ↔
      IsQuasiregularMap oM (oN.withMetric h') (toWithMetric h' ∘ f) :=
  ⟨.withMetric_target, .withMetric_target⟩

/-- One direction of `isQuasiregularMap_withMetric_iff`. -/
private theorem IsQuasiregularMap.withMetric [CompactSpace M] [CompactSpace N]
    (hf : IsQuasiregularMap (oM.withMetric g) (oN.withMetric h)
      (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M))) :
    IsQuasiregularMap (oM.withMetric g') (oN.withMetric h')
      (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) := by
  have hcomp : toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g' → M) =
      (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) ∘ diffeomorphWithMetric g' g 1 := by
    ext x
    simp
  refine .withMetric_target (h := h) ?_
  rw [hcomp]
  exact hf.comp_isLocalDiffeomorph isQuasiregularMap_diffeomorphWithMetric
    (diffeomorphWithMetric g' g 1).isLocalDiffeomorph le_rfl

variable (oM oN g g' h h' f) in
/-- **The quasiregular maps between compact manifolds do not depend on the metrics.** -/
theorem isQuasiregularMap_withMetric_iff [CompactSpace M] [CompactSpace N] :
    IsQuasiregularMap (oM.withMetric g) (oN.withMetric h)
        (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) ↔
      IsQuasiregularMap (oM.withMetric g') (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) :=
  ⟨.withMetric, .withMetric⟩

/-! ### Conformal metrics -/

namespace Manifold.Orientation

/-- A conformal change of the metrics does not increase the distortions. Exchanging the metrics
gives equality. -/
private theorem distortion_withMetric_le_of_inner_eq_mul
    (hg : ∀ x (v : TangentSpace I x), g'.inner x v v = c x * g.inner x v v)
    (hh : ∀ y (w : TangentSpace J y), h'.inner y w w = d y * h.inner y w w) :
    let f₁ := toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)
    let f₂ := toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)
    (oM.withMetric g').outerDistortion (oN.withMetric h') f₂ ≤
        (oM.withMetric g).outerDistortion (oN.withMetric h) f₁ ∧
      (oM.withMetric g').innerDistortion (oN.withMetric h') f₂ ≤
        (oM.withMetric g).innerDistortion (oN.withMetric h) f₁ ∧
      (oM.withMetric g').hilbertSchmidtDistortion (oN.withMetric h') f₂ ≤
        (oM.withMetric g).hilbertSchmidtDistortion (oN.withMetric h) f₁ := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : MeasureSpace F := ⟨Measure.addHaar⟩
  have : (volume : Measure F).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar).IsAddHaarMeasure
  have hM := outerDistortion_diffeomorphWithMetric_eq_one (oM := oM)
    (inner_eq_inv_mul_of_inner_eq_mul hg)
  have hN := outerDistortion_diffeomorphWithMetric_eq_one (oM := oN) hh
  have hMI := innerDistortion_eq_one_iff_outerDistortion_eq_one.mpr hM
  have hNI := innerDistortion_eq_one_iff_outerDistortion_eq_one.mpr hN
  have hΦ := (diffeomorphWithMetric g' g 1).isLocalDiffeomorph
  have hΨ := (diffeomorphWithMetric h h' 1).contMDiff
  dsimp only
  rw [toWithMetric_comp_ofWithMetric_eq (g := g) (h := h)]
  refine ⟨(outerDistortion_contMDiff_comp_le (oN := oN.withMetric h) hΨ).trans ?_,
    (innerDistortion_contMDiff_comp_le (oN := oN.withMetric h) hΨ).trans ?_,
    (hilbertSchmidtDistortion_contMDiff_comp_le (oN := oN.withMetric h) hΨ).trans ?_⟩
  · rw [hN, one_mul]
    exact (outerDistortion_comp_isLocalDiffeomorph_le hΦ le_rfl).trans_eq (by rw [hM, one_mul])
  · rw [hNI, one_mul]
    exact (innerDistortion_comp_isLocalDiffeomorph_le hΦ le_rfl).trans_eq (by rw [hMI, one_mul])
  · rw [hN, one_mul]
    exact (hilbertSchmidtDistortion_comp_isLocalDiffeomorph_le hΦ le_rfl).trans_eq
      (by rw [hM, one_mul])

/-- **Conformal invariance of the outer distortion.** If `g' = c g` and `h' = d h` for functions `c`
on `M` and `d` on `N`, then every map has the same outer distortion for `g'` and `h'` as for `g` and
`h`. -/
theorem outerDistortion_withMetric_eq
    (hg : ∀ x (v : TangentSpace I x), g'.inner x v v = c x * g.inner x v v)
    (hh : ∀ y (w : TangentSpace J y), h'.inner y w w = d y * h.inner y w w) (f : M → N) :
    (oM.withMetric g').outerDistortion (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) =
      (oM.withMetric g).outerDistortion (oN.withMetric h)
        (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) :=
  le_antisymm (distortion_withMetric_le_of_inner_eq_mul hg hh).1
    (distortion_withMetric_le_of_inner_eq_mul (inner_eq_inv_mul_of_inner_eq_mul hg)
      (inner_eq_inv_mul_of_inner_eq_mul hh)).1

/-- **Conformal invariance of the inner distortion.** If `g' = c g` and `h' = d h` for functions `c`
on `M` and `d` on `N`, then every map has the same inner distortion for `g'` and `h'` as for `g` and
`h`. -/
theorem innerDistortion_withMetric_eq
    (hg : ∀ x (v : TangentSpace I x), g'.inner x v v = c x * g.inner x v v)
    (hh : ∀ y (w : TangentSpace J y), h'.inner y w w = d y * h.inner y w w) (f : M → N) :
    (oM.withMetric g').innerDistortion (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) =
      (oM.withMetric g).innerDistortion (oN.withMetric h)
        (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) :=
  le_antisymm (distortion_withMetric_le_of_inner_eq_mul hg hh).2.1
    (distortion_withMetric_le_of_inner_eq_mul (inner_eq_inv_mul_of_inner_eq_mul hg)
      (inner_eq_inv_mul_of_inner_eq_mul hh)).2.1

/-- **Conformal invariance of the maximal distortion.** If `g' = c g` and `h' = d h` for functions
`c` on `M` and `d` on `N`, then every map has the same maximal distortion for `g'` and `h'` as for
`g` and `h`. -/
theorem maximalDistortion_withMetric_eq
    (hg : ∀ x (v : TangentSpace I x), g'.inner x v v = c x * g.inner x v v)
    (hh : ∀ y (w : TangentSpace J y), h'.inner y w w = d y * h.inner y w w) (f : M → N) :
    (oM.withMetric g').maximalDistortion (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) =
      (oM.withMetric g).maximalDistortion (oN.withMetric h)
        (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) := by
  rw [maximalDistortion_def, maximalDistortion_def, outerDistortion_withMetric_eq hg hh,
    innerDistortion_withMetric_eq hg hh]

/-- **Conformal invariance of the Hilbert–Schmidt distortion.** If `g' = c g` and `h' = d h` for
functions `c` on `M` and `d` on `N`, then every map has the same Hilbert–Schmidt distortion for `g'`
and `h'` as for `g` and `h`. -/
theorem hilbertSchmidtDistortion_withMetric_eq
    (hg : ∀ x (v : TangentSpace I x), g'.inner x v v = c x * g.inner x v v)
    (hh : ∀ y (w : TangentSpace J y), h'.inner y w w = d y * h.inner y w w) (f : M → N) :
    (oM.withMetric g').hilbertSchmidtDistortion (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) =
      (oM.withMetric g).hilbertSchmidtDistortion (oN.withMetric h)
        (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) :=
  le_antisymm (distortion_withMetric_le_of_inner_eq_mul hg hh).2.2
    (distortion_withMetric_le_of_inner_eq_mul (inner_eq_inv_mul_of_inner_eq_mul hg)
      (inner_eq_inv_mul_of_inner_eq_mul hh)).2.2

end Manifold.Orientation

/-- **Conformal invariance of quasiregularity.** If `g' = c g` and `h' = d h` for functions `c` on
`M` and `d` on `N`, then a map is `K`-quasiregular for `g'` and `h'` exactly when it is for `g` and
`h`. -/
theorem isKQuasiregularMap_withMetric_iff
    (hg : ∀ x (v : TangentSpace I x), g'.inner x v v = c x * g.inner x v v)
    (hh : ∀ y (w : TangentSpace J y), h'.inner y w w = d y * h.inner y w w) :
    IsKQuasiregularMap (oM.withMetric g') (oN.withMetric h') K
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M)) ↔
      IsKQuasiregularMap (oM.withMetric g) (oN.withMetric h) K
        (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) := by
  rw [isKQuasiregularMap_iff_outerDistortion_le_ofReal,
    isKQuasiregularMap_iff_outerDistortion_le_ofReal, outerDistortion_withMetric_eq hg hh]

end TauCeti
