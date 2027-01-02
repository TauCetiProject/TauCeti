/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Parameter
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.MeasureTheory.Function.Lp.ApplyToLp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Family
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp
import TauCeti.MeasureTheory.Function.Lp.Deriv
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The part of the Floer equation of a family of continuation data that depends on the parameter

Let `(V, ω)` be a finite-dimensional symplectic vector space and let `(J_p, H_p)` be homotopies of
Floer data on the cylinder, smooth in the parameter `p` in an open subset `O` of a normed space
`P`, and cylindrical near the ends, with radius and end data independent of `p`. Fix `p₀ ∈ O` and a
`C¹` map `w` with `∂_t w` bounded. For `ξ ∈ W^{1,q}(ℝ × S¹, V)` the Floer equation of `(J_p, H_p)`
for `w + ξ` is the one of `(J_{p₀}, H_{p₀})` plus the further term
`J_p(w + ξ) (∂_t w + ξ_t - X_{H_p}(w + ξ)) - J_{p₀}(w + ξ) (∂_t w + ξ_t - X_{H_{p₀}}(w + ξ))`.

* `TauCeti.SymplecticForm.exists_hasStrictFDerivAt_ae_eq_floer_sub`: this term is a map
  `W^{1,q}(ℝ × S¹, V) × P → L^q(ℝ × S¹, V)`. It vanishes at `p = p₀`, and it is strictly
  differentiable at `(0, p₀)`. The derivative is zero on `W^{1,q}`, and on `P` it is the parameter
  derivative `TauCeti.SymplecticForm.floerParameterDeriv` of the family along `w`.

The data depend on the parameter only over a compact part of the cylinder, since they are fixed on
the ends. There `W^{1,q}` embeds into the continuous maps, on which the superposition operators with
`C¹` coefficients are `C¹`, so no bound on the data away from a compact subset of `V` is needed.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix B, on superposition operators between
  Sobolev spaces.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (stripMeasure)

section Superposition

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {O : Set P} {p₀ : P} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Let `f_p(z, y)` be `C¹` in the parameter `p ∈ O`, the point `z` of the plane and the point `y`
of `V`, and let `K` be a compact set of points `z`. Then the restriction to `K` of
`z ↦ f_p(z, w + ξ) - f_{p₀}(z, w + ξ)` is `C¹` in `(ξ, p)` as a continuous map on `K`. -/
private theorem exists_contDiffAt_forall_apply_eq_sub {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (K : Set (ℝ × ℝ)) [CompactSpace K] (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    {f : P → ℝ × ℝ → V → W} (hf : ContDiffOn ℝ 1 (uncurry (uncurry f)) ((O ×ˢ univ) ×ˢ univ))
    {w : ℝ × ℝ → V} (hw : Continuous w) :
    ∃ N : CylinderSobolev.W1p V q × P → C(K, W), ∀ x, x.2 ∈ O → ContDiffAt ℝ 1 N x ∧
      ∀ t : K, N x t =
        f x.2 t (w t + continuousValue q x.1 t) - f p₀ t (w t + continuousValue q x.1 t) := by
  refine ⟨fun x ↦ ContinuousMap.mkD (fun t : K ↦ f x.2 t (w t + continuousValue q x.1 t) -
      f p₀ t (w t + continuousValue q x.1 t)) 0, fun x hx ↦ ?_⟩
  have hd : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞)
      (fun y : (P × (ℝ × ℝ)) × V ↦ f y.1.1 y.1.2 y.2 - f p₀ y.1.2 y.2) ((O ×ˢ univ) ×ˢ univ) := by
    exact hf.sub ((hf.contDiff_slice hp₀).comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffOn
  have hmem (t : K) : ((x.2, (t : ℝ × ℝ)), w t + continuousValue q x.1 t) ∈
      (O ×ˢ univ) ×ˢ (univ : Set V) := ⟨⟨hx, mem_univ _⟩, mem_univ _⟩
  refine ⟨ContinuousMap.contDiffAt_mkD_comp_graph 1 ((hO.prod isOpen_univ).prod isOpen_univ) hd
    hw.continuousOn (continuousValue q) hmem 0, fun t ↦ ?_⟩
  exact ContinuousMap.mkD_apply_of_continuous (hd.continuousOn.comp_continuous
    ((continuous_const.prodMk continuous_subtypeVal).prodMk ((hw.comp continuous_subtypeVal).add
      ((continuousValue q x.1).continuous.comp continuous_subtypeVal))) hmem)

/-- **The part of the Floer operator that depends on the parameter.** Let the coefficients
`A_p(z, y)` and `G_p(z, y)` of a quasilinear first-order operator be `C¹` in the parameter `p ∈ O`,
the point `z` of the plane and the point `y` of `V`, and depend on `p` only over a compact set `K`
of points `z`. Let `w` be continuous and `b` bounded and measurable. Then
`(ξ, p) ↦ (A_p - A_{p₀})(w + ξ) (b + ξ_t) + (G_p - G_{p₀})(w + ξ)` is `C¹` as a map from
`W^{1,q}(ℝ × S¹, V) × O` to `L^q(ℝ × S¹, V)`. -/
private theorem exists_contDiffAt_ae_eq_sub {K : Set (ℝ × ℝ)} [CompactSpace K] (hO : IsOpen O)
    (hp₀ : p₀ ∈ O) {A : P → ℝ × ℝ → V → V →L[ℝ] V} {G : P → ℝ × ℝ → V → V}
    (hA : ContDiffOn ℝ 1 (uncurry (uncurry A)) ((O ×ˢ univ) ×ˢ univ))
    (hG : ContDiffOn ℝ 1 (uncurry (uncurry G)) ((O ×ˢ univ) ×ˢ univ))
    (hAG : ∀ p ∈ O, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, z ∉ K → A p z = A p₀ z ∧ G p z = G p₀ z)
    {w b : ℝ × ℝ → V} (hw : Continuous w) (hb : AEStronglyMeasurable b stripMeasure) {M : ℝ}
    (hbM : ∀ z, ‖b z‖ ≤ M) :
    ∃ T : CylinderSobolev.W1p V q × P → Lp V q stripMeasure,
      (∀ x, x.2 ∈ O → ContDiffAt ℝ 1 T x) ∧
      ∀ x, x.2 ∈ O → T x =ᵐ[stripMeasure] fun z ↦
        (A x.2 z (w z + continuousValue q x.1 z) - A p₀ z (w z + continuousValue q x.1 z))
            (b z + ((x.1 : Lp (V × V × V) q stripMeasure) z).2.2) +
          (G x.2 z (w z + continuousValue q x.1 z) - G p₀ z (w z + continuousValue q x.1 z)) := by
  have hKc : IsCompact K := isCompact_iff_compactSpace.2 ‹_›
  have hKn : NullMeasurableSet K (stripMeasure) := hKc.measurableSet.nullMeasurableSet
  have hKfin : stripMeasure K ≠ ∞ :=
    (hKc.measure_lt_top.trans_le' (Measure.restrict_apply_le _ _)).ne
  -- The coefficients along `w + ξ` are superposition operators with values in `C(K, ·)`.
  obtain ⟨NA, hNA⟩ := exists_contDiffAt_forall_apply_eq_sub (q := q) K hO hp₀ hA hw
  obtain ⟨NG, hNG⟩ := exists_contDiffAt_forall_apply_eq_sub (q := q) K hO hp₀ hG hw
  -- The derivative `b + ξ_t`, cut off outside `K`, is an affine function of `ξ`.
  have hbK : MemLp (K.indicator b) q stripMeasure :=
    memLp_indicator_of_forall_norm_le hb hKc.measurableSet hKfin (fun z _ ↦ hbM z) q
  have h1K : MemLp (K.indicator fun _ ↦ (1 : ℝ)) q stripMeasure :=
    memLp_indicator_const q hKc.measurableSet.nullMeasurableSet 1 (.inr hKfin)
  let L := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let Y : CylinderSobolev.W1p V q →L[ℝ] Lp V q stripMeasure :=
    (L.compLpL q stripMeasure).comp (CylinderSobolev.W1p V q).subtypeL
  let E₁ := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).extendZeroHolderL hKn q
  let E₂ := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).flip.extendZeroHolderL hKn q
  refine ⟨fun x ↦ E₁ (NA x) (hbK.toLp _ + Y x.1) + E₂ (NG x) (h1K.toLp _), fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact ((E₁.contDiff.contDiffAt.comp x (hNA x hx).1).clm_apply
      (contDiff_const.add (Y.contDiff.comp contDiff_fst)).contDiffAt).add
      ((E₂.contDiff.contDiffAt.comp x (hNG x hx).1).clm_apply contDiffAt_const)
  · filter_upwards [Lp.coeFn_add (E₁ (NA x) (hbK.toLp _ + Y x.1)) (E₂ (NG x) (h1K.toLp _)),
      (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).coeFn_extendZeroHolderL hKn q (NA x)
        (hbK.toLp _ + Y x.1),
      (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).flip.coeFn_extendZeroHolderL hKn q (NG x)
        (h1K.toLp _), Lp.coeFn_add (hbK.toLp _) (Y x.1), hbK.coeFn_toLp, h1K.coeFn_toLp,
      L.coeFn_compLpL (p := q) (μ := stripMeasure) (x.1 : Lp (V × V × V) q stripMeasure),
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ hz
    have h₇' : (Y x.1 : Lp V q stripMeasure) z =
        ((x.1 : Lp (V × V × V) q stripMeasure) z).2.2 := h₇
    rw [h₁, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, h₅, h₆, h₇', ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
    by_cases hzK : z ∈ K
    · rw [(NA x).extendZero_of_mem hzK, (NG x).extendZero_of_mem hzK, (hNA x hx).2,
        (hNG x hx).2, indicator_of_mem hzK, indicator_of_mem hzK, one_smul]
    · obtain ⟨e₁, e₂⟩ := hAG x.2 hx z hz hzK
      rw [(NA x).extendZero_of_notMem hzK, (NG x).extendZero_of_notMem hzK, e₁, e₂]
      simp

end Superposition

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {H : P → ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B B₀ : Set V}
  {O : Set P} {p₀ : P} {u₀ w : ℝ × ℝ → V} {xm xp : ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The part of Floer's equation that depends on the parameter.** Let the data `(J_p, H_p)` be
smooth in `(p, z, x)` for `p` in an open set `O` and cylindrical near the ends, with radius and end
data independent of `p`, and let `w` be a `C¹` map with `∂_t w` bounded. There is a map `T`, of
class `C¹` on `W^{1,q}(ℝ × S¹, V) × O`, such that `T (ξ, p)` is represented by the difference of
`J_p(w + ξ) (∂_t w + ξ_t - X_{H_p}(w + ξ))` and the same expression at `p₀`. -/
private theorem exists_contDiffAt_ae_eq_floer_sub (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hw : ContDiff ℝ 1 w) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ M) :
    ∃ T : CylinderSobolev.W1p V q × P → Lp V q stripMeasure,
      (∀ x, x.2 ∈ O → ContDiffAt ℝ 1 T x) ∧
      ∀ x, x.2 ∈ O → T x =ᵐ[stripMeasure] fun z ↦
        (J x.2 z (w z + continuousValue q x.1 z)).toLinearMap.toContinuousLinearMap
            (fderiv ℝ w z (0, 1) + ((x.1 : Lp (V × V × V) q stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H x.2 z) (w z + continuousValue q x.1 z)) -
          (J p₀ z (w z + continuousValue q x.1 z)).toLinearMap.toContinuousLinearMap
            (fderiv ℝ w z (0, 1) + ((x.1 : Lp (V × V × V) q stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H p₀ z) (w z + continuousValue q x.1 z)) := by
  let A (p : P) (z : ℝ × ℝ) (y : V) : V →L[ℝ] V := (J p z y).toLinearMap.toContinuousLinearMap
  let G (p : P) (z : ℝ × ℝ) (y : V) : V := -A p z y (ω.hamiltonianVectorField (H p z) y)
  have hA : ContDiffOn ℝ 1 (uncurry (uncurry A)) ((O ×ˢ univ) ×ˢ univ) := hJ.of_le (by simp)
  have hG : ContDiffOn ℝ 1 (uncurry (uncurry G)) ((O ×ˢ univ) ×ˢ univ) :=
    (hA.clm_apply (ω.contDiffOn_hamiltonianVectorField_uncurry (K := uncurry H)
      ((hO.prod isOpen_univ).prod isOpen_univ) (hH.of_le (by simp)))).neg
  have : CompactSpace (Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨T, hT, hTae⟩ := exists_contDiffAt_ae_eq_sub (q := q)
    (K := Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1) hO hp₀ hA hG (fun p hp z hz hzK ↦ by
      obtain ⟨h₁, -, h₂⟩ := (hcyl p hp).eq_of_notMem_Ioo (hcyl p₀ hp₀) fun h ↦
        hzK ⟨⟨(neg_le_neg (le_abs_self R)).trans h.1.le, h.2.le.trans (le_abs_self R)⟩, hz.2⟩
      exact ⟨by simp only [A, h₁], by simp only [G, A, h₁, h₂]⟩) hw.continuous
    ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable hM
  refine ⟨T, hT, fun x hx ↦ (hTae x hx).trans (.of_forall fun z ↦ ?_)⟩
  simp only [G, A, sub_apply, map_sub]
  abel

/-- **The derivative of the part that depends on the parameter.** The derivative at `(0, p₀)` of a
map `T` as in `exists_contDiffAt_ae_eq_floer_sub` vanishes on `W^{1,q}`, and on the parameters it is
the parameter derivative of Floer's equation along `w`. -/
private theorem fderiv_eq_coprod_applyToLpL (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hw : ContDiff ℝ 1 w) {T : CylinderSobolev.W1p V q × P → Lp V q stripMeasure}
    (hT0 : ∀ ξ, T (ξ, p₀) = 0) (hdT : DifferentiableAt ℝ T (0, p₀))
    (hT : ∀ p ∈ O, T (0, p) =ᵐ[stripMeasure] fun z ↦
      ω.floerOperator (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H p)
          w z -
        ω.floerOperator (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (H p₀) w z) :
    fderiv ℝ T (0, p₀) = (0 : CylinderSobolev.W1p V q →L[ℝ] _).coprod (applyToLpL
      (ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun _ _ _ ↦ 0) H w p₀) q stripMeasure) := by
  refine ContinuousLinearMap.prod_ext (ContinuousLinearMap.ext fun ξ ↦ ?_)
    (ContinuousLinearMap.ext fun μ ↦ ?_)
  · have h : HasDerivAt (fun s : ℝ ↦ T ((0, p₀) + s • (ξ, 0))) (fderiv ℝ T (0, p₀) (ξ, 0)) 0 :=
      hdT.hasFDerivAt.hasLineDerivAt (ξ, 0)
    have h0 : (fun s : ℝ ↦ T ((0, p₀) + s • (ξ, 0))) = fun _ ↦ 0 := funext fun s ↦ by
      simpa using hT0 (s • ξ)
    rw [h0] at h
    simpa using h.unique (hasDerivAt_const _ _)
  · have hdF (z : ℝ × ℝ) := ω.hasFDerivAt_floerOperator_parameter
      (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (Ks := fun _ _ _ ↦ 0) (Kt := H) (u := w) (p := p₀) (z := z)
      ((hJ.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) (w z)
        (n := 1) (by simp)).comp p₀ (f := fun p ↦ ((p, z), w z)) (by fun_prop)
          |>.differentiableAt one_ne_zero) contDiffAt_const
      ((hH.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) (w z)
        (n := 2) (by simp)).comp (p₀, w z) (f := fun y : P × V ↦ ((y.1, z), y.2)) (by fun_prop))
    have hO' : ∀ᶠ s : ℝ in 𝓝 0, p₀ + s • μ ∈ O :=
      (by fun_prop : Continuous fun s : ℝ ↦ p₀ + s • μ).continuousAt.preimage_mem_nhds
        (hO.mem_nhds (by simpa using hp₀))
    have h := ae_eq_of_hasDerivAt_Lp (F := fun s : ℝ ↦ T ((0, p₀) + s • (0, μ)))
      (f' := fun _ z ↦ ω.floerParameterDeriv
        (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0) H w p₀ z μ)
      (hdT.hasFDerivAt.hasLineDerivAt (0, μ)) (hO'.mono fun s hs ↦ by
        simpa using hT (p₀ + s • μ) hs)
      (.of_forall fun z ↦ ((hdF z).hasLineDerivAt μ).sub_const _)
    rw [ContinuousLinearMap.coprod_comp_inr]
    exact Lp.ext (h.trans (coeFn_applyToLpL (memLp_floerParameterDeriv_of_isCylindricalNearEnds
      hO hcyl contDiffOn_const hH hJ hp₀ hw q) μ).symm)

/-- **The part of the Floer equation that depends on the parameter.** Let the data `(J_p, H_p)` be
smooth in `(p, z, x)` for `p` in an open set `O` of parameters, and cylindrical near the ends, with
radius and end data independent of `p`. Let `p₀ ∈ O` and let `w` be a `C¹` map with `∂_t w` bounded.
Then there is a map `T : W^{1,q}(ℝ × S¹, V) × P → L^q(ℝ × S¹, V)` whose value at `(ξ, p)`, for
`p ∈ O`, is the difference of `J_p(w + ξ) (∂_t w + ξ_t - X_{H_p}(w + ξ))` and the same expression at
`p₀`. It vanishes at `p = p₀` and is strictly differentiable at `(0, p₀)`, with derivative
`(ξ, μ) ↦ S μ`, where `S` is the parameter derivative of the family along `w` at `p₀`. -/
theorem exists_hasStrictFDerivAt_ae_eq_floer_sub (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hw : ContDiff ℝ 1 w) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ M) :
    ∃ T : CylinderSobolev.W1p V q × P → Lp V q stripMeasure, (∀ ξ, T (ξ, p₀) = 0) ∧
      HasStrictFDerivAt T ((0 : CylinderSobolev.W1p V q →L[ℝ] _).coprod (applyToLpL
        (ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun _ _ _ ↦ 0) H w p₀) q stripMeasure)) (0, p₀) ∧
      ∀ x, x.2 ∈ O → T x =ᵐ[stripMeasure] fun z ↦
        (J x.2 z (w z + continuousValue q x.1 z)).toLinearMap.toContinuousLinearMap
            (fderiv ℝ w z (0, 1) + ((x.1 : Lp (V × V × V) q stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H x.2 z) (w z + continuousValue q x.1 z)) -
          (J p₀ z (w z + continuousValue q x.1 z)).toLinearMap.toContinuousLinearMap
            (fderiv ℝ w z (0, 1) + ((x.1 : Lp (V × V × V) q stripMeasure) z).2.2 -
              ω.hamiltonianVectorField (H p₀ z) (w z + continuousValue q x.1 z)) := by
  obtain ⟨T, hT, hTae⟩ :=
    exists_contDiffAt_ae_eq_floer_sub (ω := ω) (q := q) hO hp₀ hcyl hH hJ hw hM
  have hT0 (ξ : CylinderSobolev.W1p V q) : T (ξ, p₀) = 0 := Lp.ext <| by
    filter_upwards [hTae (ξ, p₀) hp₀, Lp.coeFn_zero V q stripMeasure] with z h₁ h₂
    rw [h₁, h₂, sub_self, Pi.zero_apply]
  have hdT := (hT (0, p₀) hp₀).differentiableAt one_ne_zero
  have hdT' := fderiv_eq_coprod_applyToLpL hO hp₀ hcyl hH hJ hw hT0 hdT fun p hp ↦ by
    filter_upwards [hTae (0, p) hp, Lp.coeFn_zero (V × V × V) q stripMeasure] with z h₁ h₂
    rw [h₁, floerOperator_eq_add_floerZerothOrder, floerOperator_eq_add_floerZerothOrder]
    simp only [floerZerothOrder_def, hamiltonianVectorField_const, map_zero, FunLike.coe_zero,
      Pi.zero_apply, add_zero, Submodule.coe_zero, h₂, Prod.snd_zero, map_sub]
    abel
  exact ⟨T, hT0, (hT (0, p₀) hp₀).hasStrictFDerivAt (hdT' ▸ hdT.hasFDerivAt) one_ne_zero, hTae⟩

end TauCeti.SymplecticForm
