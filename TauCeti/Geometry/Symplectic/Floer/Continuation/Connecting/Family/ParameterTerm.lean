/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Parameter
public import TauCeti.MeasureTheory.Function.Lp.ApplyToLp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Sobolev.Cylinder.Superposition
import TauCeti.MeasureTheory.Function.Lp.Deriv
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The part of the Floer equation of a family of continuation data that depends on the parameter

Let `(V, ω)` be a finite-dimensional symplectic vector space and let `(J_p, H_p)` be homotopies of
Floer data on the cylinder, `C¹` and `C²` jointly in the parameter `p` in an open subset `O` of a
normed space `P` and the point, and cylindrical near the ends, with radius and end data independent
of `p`. Fix `p₀ ∈ O` and a `C¹` map `w`. For `2 < q < ∞` identify `ξ ∈ W^{1,q}(ℝ × S¹, V)` with its
continuous representative `TauCeti.CylinderSobolev.continuousValue q ξ`. The Floer equation of
`(J_p, H_p)` for `w + ξ` is the one of `(J_{p₀}, H_{p₀})` plus the further term
`J_p(w + ξ) (∂_t w + ξ_t - X_{H_p}(w + ξ)) - J_{p₀}(w + ξ) (∂_t w + ξ_t - X_{H_{p₀}}(w + ξ))`.

* `TauCeti.SymplecticForm.exists_hasStrictFDerivAt_ae_eq_floer_sub`: this term is a map
  `W^{1,q}(ℝ × S¹, V) × P → L^q(ℝ × S¹, V)`. It vanishes at `p = p₀`, and it is strictly
  differentiable at `(0, p₀)`. The derivative is zero on `W^{1,q}`, and on `P` it is the parameter
  derivative `TauCeti.SymplecticForm.floerParameterDeriv` of the family along `w`.
* `TauCeti.SymplecticForm.floerParameterDeriv_eq_zero_of_notMem_Icc` and
  `TauCeti.SymplecticForm.memLp_floerParameterDeriv_of_isCylindricalNearEnds`: the parameter
  derivative of the family along a map vanishes on the ends, and along a `C¹` map it is in every
  `Lʳ` of the cylinder.

The theorem is stated with `continuousValue q ξ` for every exponent `q ≥ 1`; only for `2 < q < ∞` is
this the continuous representative of `ξ`.

The data depend on the parameter only over a compact part of the cylinder, since they are fixed on
the ends. On the continuous maps on this part the superposition operators with `C¹` coefficients are
`C¹`, so no bound on the data away from a compact subset of `V` is needed
(`TauCeti.CylinderSobolev.exists_contDiffAt_ae_eq_quasilinear_sub`).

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

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {H : P → ℝ × ℝ → V → ℝ}
  {Ks Kt : P → ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B B₀ : Set V}
  {O : Set P} {p₀ : P} {u₀ w : ℝ × ℝ → V} {xm xp : ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **The parameter derivative vanishes on the ends.** For a family of data on an open set of
parameters that is cylindrical near the ends, with radius `R` and end data independent of the
parameter, the parameter derivative along any map is zero at the points `(s, t)` with `|s| > |R|`,
since there the data do not depend on the parameter. -/
theorem floerParameterDeriv_eq_zero_of_notMem_Icc (hO : IsOpen O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀) {p₀ : P}
    (hp₀ : p₀ ∈ O) (u : ℝ × ℝ → V) {z : ℝ × ℝ} (hz : z.1 ∉ Icc (-|R|) |R|) :
    ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) Ks Kt u p₀ z =
      0 :=
  ω.floerParameterDeriv_eq_zero u (Filter.mem_of_superset (hO.mem_nhds hp₀) fun q hq ↦ by
    obtain ⟨hJq, hKsq, hKtq⟩ := (hcyl q hq).eq_of_notMem_Ioo (hcyl p₀ hp₀) fun h ↦
      hz ⟨(neg_le_neg (le_abs_self R)).trans h.1.le, h.2.le.trans (le_abs_self R)⟩
    exact ⟨by simp only [hJq], hKsq, hKtq⟩)

/-- Let the Floer data `(J_p, K_{s,p}, K_{t,p})` be `C¹` (with `C²` Hamiltonians) in `(p, z, x)` for
`p` in an open set `O` of parameters, and cylindrical near the ends, with end data and radius
independent of `p`. Then the parameter derivative of the family at `p₀ ∈ O` along a `C¹` map `v` is
in every `Lʳ` of the cylinder, since the data depend on the parameter over a compact part of the
cylinder only. -/
theorem memLp_floerParameterDeriv_of_isCylindricalNearEnds (hO : IsOpen O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀)
    (hKs : ContDiffOn ℝ 2 (uncurry (uncurry Ks)) ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry (uncurry Kt)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    {p₀ : P} (hp₀ : p₀ ∈ O) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) (r : ℝ≥0∞) :
    MemLp (ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) Ks Kt v
      p₀) r stripMeasure :=
  ω.memLp_floerParameterDeriv (L := Icc (-|R|) |R| ×ˢ Icc 0 1)
    (MeasurableSet.univ.prod measurableSet_Icc) (isCompact_Icc.prod isCompact_Icc)
    (fun z _ ↦ hJ.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ le_rfl)
    (fun z _ ↦ hKs.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ le_rfl)
    (fun z _ ↦ hKt.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ le_rfl)
    (fun _ _ ↦ hv.contDiffAt)
    (fun _ hz hzL ↦ floerParameterDeriv_eq_zero_of_notMem_Icc hO hcyl hp₀ v
      fun h ↦ hzL ⟨h, hz.2⟩) r

/-- **The part of Floer's equation that depends on the parameter.** Let the data `(J_p, H_p)` be
`C¹` and `C²` in `(p, z, x)` for `p` in an open set `O` and cylindrical near the ends, with radius
and end data independent of `p`, and let `w` be a `C¹` map. There is a map `T`, of class `C¹` on
`W^{1,q}(ℝ × S¹, V) × O`, such that `T (ξ, p)` is represented by the difference of
`J_p(w + η) (∂_t w + ξ_t - X_{H_p}(w + η))`, where `η = continuousValue q ξ`, and the same
expression at `p₀`. -/
private theorem exists_contDiffAt_ae_eq_floer_sub (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
    (hH : ContDiffOn ℝ 2 (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hw : ContDiff ℝ 1 w) :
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
  have hA : ContDiffOn ℝ 1 (uncurry (uncurry A)) ((O ×ˢ univ) ×ˢ univ) := hJ
  have hG : ContDiffOn ℝ 1 (uncurry (uncurry G)) ((O ×ˢ univ) ×ˢ univ) :=
    (hA.clm_apply (ω.contDiffOn_hamiltonianVectorField_uncurry (K := uncurry H)
      ((hO.prod isOpen_univ).prod isOpen_univ) hH)).neg
  have hK : IsCompact (Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace (Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    isCompact_iff_compactSpace.1 hK
  have hdw : Continuous fun z ↦ fderiv ℝ w z (0, 1) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hdw.continuousOn
  obtain ⟨T, hT, hTae⟩ := exists_contDiffAt_ae_eq_quasilinear_sub (q := q) 1
    (K := Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1) hO hp₀ hA hG (fun p hp z hz hzK ↦ by
      obtain ⟨h₁, -, h₂⟩ := (hcyl p hp).eq_of_notMem_Ioo (hcyl p₀ hp₀) fun h ↦
        hzK ⟨⟨(neg_le_neg (le_abs_self R)).trans h.1.le, h.2.le.trans (le_abs_self R)⟩, hz.2⟩
      exact ⟨by simp only [A, h₁], by simp only [G, A, h₁, h₂]⟩) hw.continuous.continuousOn
    (memLp_indicator_of_forall_norm_le hdw.aestronglyMeasurable hK.measurableSet
      (hK.measure_lt_top.trans_le' (Measure.restrict_apply_le _ _)).ne hM q)
  refine ⟨T, hT, fun x hx ↦ (hTae x hx).trans (.of_forall fun z ↦ ?_)⟩
  simp only [G, A, sub_apply, map_sub]
  abel

/-- **The derivative of the part that depends on the parameter.** The derivative at `(0, p₀)` of a
map `T` as in `exists_contDiffAt_ae_eq_floer_sub` vanishes on `W^{1,q}`, and on the parameters it is
the parameter derivative of Floer's equation along `w`. -/
private theorem fderiv_eq_coprod_applyToLpL (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
    (hH : ContDiffOn ℝ 2 (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦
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
        (n := 1) le_rfl).comp p₀ (f := fun p ↦ ((p, z), w z)) (by fun_prop)
          |>.differentiableAt one_ne_zero) contDiffAt_const
      ((hH.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) (w z)
        (n := 2) le_rfl).comp (p₀, w z) (f := fun y : P × V ↦ ((y.1, z), y.2)) (by fun_prop))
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
    have hM := memLp_floerParameterDeriv_of_isCylindricalNearEnds (ω := ω) hO hcyl contDiffOn_const
      hH hJ hp₀ hw q
    exact Lp.ext (h.trans (coeFn_applyToLpL hM μ).symm)

/-- **The part of the Floer equation that depends on the parameter.** Let the data `(J_p, H_p)` be
`C¹` and `C²` in `(p, z, x)` for `p` in an open set `O` of parameters, and cylindrical near the
ends, with radius and end data independent of `p`. Let `p₀ ∈ O` and let `w` be a `C¹` map. Write
`η` for `continuousValue q ξ`, which for `2 < q < ∞` is the continuous representative of `ξ`. Then
there is a map `T : W^{1,q}(ℝ × S¹, V) × P → L^q(ℝ × S¹, V)` whose value at `(ξ, p)`, for `p ∈ O`,
is the difference of `J_p(w + η) (∂_t w + ξ_t - X_{H_p}(w + η))` and the same expression at `p₀`.
It vanishes at `p = p₀` and is strictly differentiable at `(0, p₀)`, with
derivative `(ξ, μ) ↦ S μ`, where `S` is the parameter derivative of the family along `w` at `p₀`. -/
theorem exists_hasStrictFDerivAt_ae_eq_floer_sub (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
    (hH : ContDiffOn ℝ 2 (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hw : ContDiff ℝ 1 w) :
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
    exists_contDiffAt_ae_eq_floer_sub (ω := ω) (q := q) hO hp₀ hcyl hH hJ hw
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
