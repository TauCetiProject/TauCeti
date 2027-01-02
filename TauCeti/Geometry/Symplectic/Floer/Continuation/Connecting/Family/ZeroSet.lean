/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Parameter
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.MeasureTheory.Function.Lp.ApplyToLp
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Family
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Sobolev
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ZeroSet
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp.ExtendZero
import TauCeti.MeasureTheory.Function.Lp.Deriv

/-!
# Continuation cylinders of a family of data as the zeros of a section

Let `(V, ω)` be a symplectic vector space and let `(J_p, H_p)` be Floer data on the cylinder that
depend smoothly on a parameter `p` in an open subset `O` of a normed space `P`, cylindrical near the
ends, with ends `(J₋, H₋)` and `(J₊, H₊)` that do not depend on `p`. Let `B` be a compact set on
which `ω` tames the `J_p`, and let `w` be a Floer cylinder for the data at `p₀ ∈ O`, from an orbit
`x₋` of `H₋` to an orbit `x₊` of `H₊`, with values in a compact set of which `B` is a neighbourhood.
For `2 < q < ∞`, for `p` near `p₀` and small `ξ ∈ W^{1,q}(ℝ × S¹, V)`, the map `w + ξ` is a Floer
cylinder in `B` from `x₋` to `x₊` for the data at `p` exactly when `(p, ξ)` is a zero of a section
with values in `L^q(ℝ × S¹, V)` that is strictly differentiable at `(p₀, 0)`. Its derivative is
`(μ, ξ) ↦ S μ + D_w ξ`, where `D_w` is the linearized operator of the data at `p₀` and `S μ` is the
derivative of the Floer operator along `w` in the direction `μ` of the parameter
(`TauCeti.SymplecticForm.`
`exists_hasStrictFDerivAt_eventually_eq_zero_iff_of_mem_connectingCylinderSet_family`).

The section is the sum of the section for the data at `p₀`
(`TauCeti.SymplecticForm.`
`exists_hasStrictFDerivAt_eventually_ae_eq_of_mem_connectingCylinderSet`) and of the difference of
the Floer operators of the data at `p` and at `p₀`. That difference is supported in the compact part
of the cylinder where the data depend on `p`. So it is made of superposition operators on continuous
functions on a compact set, which are `C¹` jointly in `p` and `ξ`, and no bounds on the data that
are uniform in `p` are needed.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on one-parameter families of Floer data.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on the chain homotopy between two continuation maps.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (stripMeasure)

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {H : P → ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B B₀ : Set V}
  {O : Set P} {p₀ : P} {u₀ w : ℝ × ℝ → V} {xm xp : ℝ → V} {q : ℝ≥0∞} [Fact (1 ≤ q)]

variable (hO : IsOpen O) (hp₀ : p₀ ∈ O)
  (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
  (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : (P × (ℝ × ℝ)) × V ↦
    (J r.1.1 r.1.2 r.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))

include hO hp₀ in
/-- For a function `f` smooth over `O × ℝ² × V` and a compact set `K`, the difference of the values
of `f_p` and `f_{p₀}` along the graph of `w + ξ` over `K` is `C¹` in `(p, ξ)`, as a continuous
function on `K`. -/
private theorem contDiffAt_mkD_sub {K : Set (ℝ × ℝ)} [CompactSpace K] (hw : Continuous w)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : P → ℝ × ℝ → V → W}
    (hf : ContDiffOn ℝ 1 (uncurry (uncurry f)) ((O ×ˢ univ) ×ˢ univ))
    (r : P × CylinderSobolev.W1p V q) (hr : r.1 ∈ O) :
    ContDiffAt ℝ 1 (fun r : P × CylinderSobolev.W1p V q ↦ ContinuousMap.mkD (fun t : K ↦
        f r.1 t (w t + continuousValue q r.2 t) - f p₀ t (w t + continuousValue q r.2 t)) 0) r ∧
      Continuous fun t : K ↦
        f r.1 t (w t + continuousValue q r.2 t) - f p₀ t (w t + continuousValue q r.2 t) := by
  have hd : ContDiffOn ℝ (1 : ℕ∞)
      (fun y : (P × (ℝ × ℝ)) × V ↦ f y.1.1 y.1.2 y.2 - f p₀ y.1.2 y.2) ((O ×ˢ univ) ×ˢ univ) := by
    exact_mod_cast hf.sub
      ((hf.comp_prodMap_prodMk_right fun _ hz ↦ ⟨hp₀, hz⟩).comp_prodMap_snd O)
  have hmem (t : K) :
      ((r.1, (t : ℝ × ℝ)), w t + continuousValue q r.2 t) ∈ (O ×ˢ univ) ×ˢ (univ : Set V) :=
    ⟨⟨hr, mem_univ _⟩, mem_univ _⟩
  have hc := ContinuousMap.contDiffAt_mkD_comp_graph 1 ((hO.prod isOpen_univ).prod isOpen_univ) hd
    hw.continuousOn (continuousValue q) (r := r.swap) hmem 0
  have hg : Continuous fun t : K ↦ ((r.1, (t : ℝ × ℝ)), w t + continuousValue q r.2 t) :=
    (continuous_const.prodMk continuous_subtypeVal).prodMk
      ((hw.add (continuousValue q r.2).continuous).comp continuous_subtypeVal)
  refine ⟨?_, hd.continuousOn.comp_continuous hg hmem⟩
  exact (by exact_mod_cast hc : ContDiffAt ℝ 1 _ r.swap).comp r
    (contDiffAt_snd.prodMk contDiffAt_fst)

include hO hH hJ in
/-- The antilinear part of the Floer operator of the data at `p`, `(p, z, y) ↦ J (∂t w - X_H(y))`,
along a smooth map `w` of the cylinder is `C¹` over `O`. -/
private theorem contDiffOn_apply_fderiv_sub_hamiltonianVectorField (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ContDiffOn ℝ 1 (uncurry (uncurry fun (p : P) (z : ℝ × ℝ) (y : V) ↦
      (J p z y).toLinearMap.toContinuousLinearMap
        (fderiv ℝ w z (0, 1) - ω.hamiltonianVectorField (H p z) y))) ((O ×ˢ univ) ×ˢ univ) := by
  have hdw : ContDiff ℝ 1 fun r : (P × (ℝ × ℝ)) × V ↦ fderiv ℝ w r.1.2 (0, 1) :=
    ((hw.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).comp
      (contDiff_snd.comp contDiff_fst)
  refine (hJ.of_le (by simp)).clm_apply (hdw.contDiffOn.sub fun r hr ↦ ?_)
  exact (ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1) (K := uncurry H)
    ((hH.contDiffAt (((hO.prod isOpen_univ).prod isOpen_univ).mem_nhds hr)).of_le
      (by simp))).contDiffWithinAt

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
include hp₀ hcyl in
/-- The data depend on the parameter over the compact set `[-|R|, |R|] × [0, 1]` only. -/
private theorem eq_of_notMem_Icc_prod_Icc {p : P} (hp : p ∈ O) {z : ℝ × ℝ}
    (hz : z.2 ∈ Icc (0 : ℝ) 1) (hzR : z ∉ Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1) :
    J p z = J p₀ z ∧ H p z = H p₀ z := by
  obtain ⟨h₁, -, h₂⟩ := (hcyl p hp).eq_of_notMem_Ioo (hcyl p₀ hp₀) fun h ↦
    hzR ⟨⟨(neg_le_neg (le_abs_self R)).trans h.1.le, h.2.le.trans (le_abs_self R)⟩, hz⟩
  exact ⟨h₁, h₂⟩

include hO hp₀ hcyl hH hJ

/-- **The parameter term of the section.** The difference of the Floer operators of the data at `p`
and at `p₀` along `w + ξ`, with the weak derivatives of `ξ` in place of its classical ones, is a
function of `(p, ξ)` with values in `L^q` that is `C¹` at `(p₀, 0)`. It vanishes for `p = p₀`. -/
private theorem exists_contDiffAt_ae_eq_sub (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    ∃ T : P × CylinderSobolev.W1p V q → Lp V q stripMeasure, ContDiffAt ℝ 1 T (p₀, 0) ∧
      (∀ ξ, T (p₀, ξ) = 0) ∧ ∀ r : P × CylinderSobolev.W1p V q, r.1 ∈ O →
        T r =ᵐ[stripMeasure] fun z ↦
          (J r.1 z (w z + continuousValue q r.2 z)).toLinearMap.toContinuousLinearMap
              (fderiv ℝ w z (0, 1) + ((r.2 : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H r.1 z) (w z + continuousValue q r.2 z)) -
            (J p₀ z (w z + continuousValue q r.2 z)).toLinearMap.toContinuousLinearMap
              (fderiv ℝ w z (0, 1) + ((r.2 : Lp (V × V × V) q stripMeasure) z).2.2 -
                ω.hamiltonianVectorField (H p₀ z) (w z + continuousValue q r.2 z)) := by
  -- The data depend on the parameter over the compact set `K` only.
  let K : Set (ℝ × ℝ) := Icc (-|R|) |R| ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKn : NullMeasurableSet K stripMeasure := hK.measurableSet.nullMeasurableSet
  have hKf : stripMeasure K ≠ ∞ :=
    (hK.measure_lt_top.trans_le' (Measure.restrict_apply_le _ _)).ne
  let A (p : P) (z : ℝ × ℝ) (y : V) : V →L[ℝ] V := (J p z y).toLinearMap.toContinuousLinearMap
  let G (p : P) (z : ℝ × ℝ) (y : V) : V :=
    A p z y (fderiv ℝ w z (0, 1) - ω.hamiltonianVectorField (H p z) y)
  have hA : ContDiffOn ℝ 1 (uncurry (uncurry A)) ((O ×ˢ univ) ×ˢ univ) := hJ.of_le (by simp)
  have hG : ContDiffOn ℝ 1 (uncurry (uncurry G)) ((O ×ˢ univ) ×ˢ univ) :=
    contDiffOn_apply_fderiv_sub_hamiltonianVectorField hO hH hJ hw
  let Q := (ContinuousLinearMap.compL ℝ (V × V × V) V V).flip
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
  let M := Q.extendZeroHolderL hKn q
  let E := ContinuousMap.extendZeroToLpL (F := V) ℝ q hKn hKf
  have hA' := contDiffAt_mkD_sub (K := K) (q := q) hO hp₀ hw.continuous hA
  have hG' := contDiffAt_mkD_sub (K := K) (q := q) hO hp₀ hw.continuous hG
  refine ⟨fun r ↦ M (ContinuousMap.mkD (fun t : K ↦ A r.1 t (w t + continuousValue q r.2 t) -
      A p₀ t (w t + continuousValue q r.2 t)) 0) (r.2 : Lp (V × V × V) q stripMeasure) +
    E (ContinuousMap.mkD (fun t : K ↦ G r.1 t (w t + continuousValue q r.2 t) -
      G p₀ t (w t + continuousValue q r.2 t)) 0), ?_, fun ξ ↦ ?_, fun r hr ↦ ?_⟩
  · exact ((M.contDiff.contDiffAt.comp _ (hA' (p₀, 0) hp₀).1).clm_apply
      ((CylinderSobolev.W1p V q).subtypeL.contDiff.contDiffAt.comp _ contDiffAt_snd)).add
        (E.contDiff.contDiffAt.comp _ (hG' (p₀, 0) hp₀).1)
  · have hV : ContinuousMap.mkD (fun _ : K ↦ (0 : V)) 0 = 0 :=
      ContinuousMap.ext fun t ↦ ContinuousMap.mkD_apply_of_continuous continuous_const
    have hL : ContinuousMap.mkD (fun _ : K ↦ (0 : V →L[ℝ] V)) 0 = 0 :=
      ContinuousMap.ext fun t ↦ ContinuousMap.mkD_apply_of_continuous continuous_const
    simp only [sub_self, hV, hL, map_zero, zero_apply, add_zero]
  · set a := ContinuousMap.mkD (fun t : K ↦ A r.1 t (w t + continuousValue q r.2 t) -
      A p₀ t (w t + continuousValue q r.2 t)) 0 with ha
    set g := ContinuousMap.mkD (fun t : K ↦ G r.1 t (w t + continuousValue q r.2 t) -
      G p₀ t (w t + continuousValue q r.2 t)) 0 with hg
    filter_upwards [Lp.coeFn_add (M a (r.2 : Lp (V × V × V) q stripMeasure)) (E g),
      Q.coeFn_extendZeroHolderL hKn q a (r.2 : Lp (V × V × V) q stripMeasure),
      ContinuousMap.coeFn_extendZeroToLpL ℝ q hKn hKf g,
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z h₁ h₂ h₃ hz
    rw [h₁, Pi.add_apply, h₂, h₃]
    by_cases hzK : z ∈ K
    · rw [a.extendZero_of_mem hzK, g.extendZero_of_mem hzK, ha, hg,
        ContinuousMap.mkD_apply_of_continuous (hA' r hr).2,
        ContinuousMap.mkD_apply_of_continuous (hG' r hr).2]
      simp only [A, G, Q, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_snd', map_add, map_sub]
      abel
    · obtain ⟨e₁, e₂⟩ := eq_of_notMem_Icc_prod_Icc hp₀ hcyl hr hz.2 hzK
      rw [a.extendZero_of_notMem hzK, g.extendZero_of_notMem hzK, e₁, e₂]
      simp

/-- The derivative of the parameter term `T` at `(p₀, 0)` is the derivative of the Floer operator
along `w` in the direction of the parameter: `T` vanishes on `{p₀} × W^{1,q}`, and on `P × {0}` it
is the difference of the Floer operators of `w`. -/
private theorem fderiv_eq_applyToLpL_comp_fst (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    {T : P × CylinderSobolev.W1p V q → Lp V q stripMeasure} (hT : DifferentiableAt ℝ T (p₀, 0))
    (hT0 : ∀ ξ, T (p₀, ξ) = 0)
    (hTp : ∀ p ∈ O, T (p, 0) =ᵐ[stripMeasure] fun z ↦
      ω.floerOperator (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H p)
          w z -
        ω.floerOperator (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (H p₀) w z) :
    fderiv ℝ T (p₀, 0) = (applyToLpL (ω.floerParameterDeriv
      (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0) H w p₀) q
        stripMeasure).comp (ContinuousLinearMap.fst ℝ P (CylinderSobolev.W1p V q)) := by
  have h0 : (fderiv ℝ T (p₀, 0)).comp (ContinuousLinearMap.inr ℝ P (CylinderSobolev.W1p V q)) = 0 :=
    (hT.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right p₀ 0)).unique
      ((hasFDerivAt_const 0 _).congr_of_eventuallyEq (.of_forall hT0))
  refine ContinuousLinearMap.ext fun r ↦ ?_
  obtain ⟨μ, ξ⟩ := r
  have hr : fderiv ℝ T (p₀, 0) (μ, ξ) = fderiv ℝ T (p₀, 0) (μ, 0) := by
    have h : fderiv ℝ T (p₀, 0) (0, ξ) = 0 := DFunLike.congr_fun h0 ξ
    rw [← add_zero μ, ← zero_add ξ, ← Prod.mk_add_mk, map_add, h, add_zero, add_zero]
  rw [hr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
  -- Along a line in the parameter space `T` is represented by the difference of the operators.
  have hl : HasDerivAt (fun s : ℝ ↦ (p₀ + s • μ, (0 : CylinderSobolev.W1p V q))) (μ, 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const μ).const_add p₀).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : CylinderSobolev.W1p V q))
  have hTl : HasDerivAt (fun s : ℝ ↦ T (p₀ + s • μ, 0)) (fderiv ℝ T (p₀, 0) (μ, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hT.hasFDerivAt) hl
  have hlO : ∀ᶠ s : ℝ in 𝓝 0, p₀ + s • μ ∈ O :=
    (by fun_prop : Continuous fun s : ℝ ↦ p₀ + s • μ).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by simpa using hp₀))
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry fun (_ : P) (_ : ℝ × ℝ) (_ : V) ↦ (0 : ℝ)))
      ((O ×ˢ univ) ×ˢ univ) := contDiffOn_const
  refine Lp.ext ((ae_eq_of_hasDerivAt_Lp (f' := fun _ z ↦ ω.floerParameterDeriv
      (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0) H w p₀ z μ) hTl
    (hlO.mono fun s hs ↦ hTp _ hs) (.of_forall fun z ↦ ?_)).trans (coeFn_applyToLpL
      (memLp_floerParameterDeriv_of_isCylindricalNearEnds (ω := ω) hO hcyl hK hH hJ hp₀
        (hw.of_le (by simp)) q) μ).symm)
  have hzn := ((hO.prod isOpen_univ).prod isOpen_univ).mem_nhds
    (⟨⟨hp₀, mem_univ z⟩, mem_univ (w z)⟩ : ((p₀, z), w z) ∈ (O ×ˢ univ) ×ˢ (univ : Set V))
  have hφ : ContDiffAt ℝ 2 (fun r : P × V ↦ ((r.1, z), r.2)) (p₀, w z) := by fun_prop
  have hd := ω.hasFDerivAt_floerOperator_parameter (u := w) (z := z) (p := p₀)
    (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (Ks := fun _ _ _ ↦ 0) (Kt := H)
    (DifferentiableAt.comp (f := fun p : P ↦ ((p, z), w z)) p₀
      ((hJ.contDiffAt hzn).differentiableAt (by simp)) (by fun_prop))
    contDiffAt_const (ContDiffAt.comp (g := uncurry (uncurry H)) (p₀, w z)
      ((hH.contDiffAt hzn).of_le (by simp)) hφ)
  have hline : HasDerivAt (fun s : ℝ ↦ p₀ + s • μ) μ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const μ).const_add p₀
  exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd) hline).sub_const _

/-- **Continuation cylinders of a family of data are the zeros of a section.** Let `(J_p, H_p)` be
Floer data that are smooth in `(p, z, x)` for `p` in the open set `O`, of period one in `t` and
cylindrical near the ends, with end data and radius independent of `p`, and with `J_p` tamed by `ω`
on the compact set `B`. Let `w` be a Floer cylinder for the data at `p₀ ∈ O`, from the orbit `x₋` of
`H₋` to the orbit `x₊` of `H₊`, with values in a compact set `B₀` of which `B` is a neighbourhood,
and let `2 < q < ∞`.

There is a map `Ψ : P × W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` with `Ψ (p₀, 0) = 0`, strictly
differentiable at `(p₀, 0)` with derivative `(μ, ξ) ↦ S μ + D_w ξ`, such that, for `(p, ξ)` near
`(p₀, 0)`, the map `w + ξ` is a Floer cylinder in `B` from `x₋` to `x₊` for the data at `p` exactly
when `Ψ (p, ξ) = 0`. Here `D_w` is the linearized operator of the data at `p₀`, and `S μ` is the
class in `L^q` of the parameter derivative of the Floer operator along `w` in the direction `μ`
(`TauCeti.SymplecticForm.floerParameterDeriv`). -/
theorem exists_hasStrictFDerivAt_eventually_eq_zero_iff_of_mem_connectingCylinderSet_family
    (hq : 2 < q) (hqt : q ≠ ∞) (hHper : ∀ p ∈ O, ∀ s t, H p (s, t + 1) = H p (s, t))
    (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t))
    (hB : IsCompact B) (hJt : ∀ p ∈ O, ∀ z, ∀ x ∈ B, ω.Tames (J p z x))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)
    (hw : w ∈ ω.connectingCylinderSet (J p₀) (fun _ _ ↦ 0) (H p₀) B xm xp) (hwB₀ : ∀ z, w z ∈ B₀) :
    ∃ Ψ : P × CylinderSobolev.W1p V q → Lp V q stripMeasure, Ψ (p₀, 0) = 0 ∧
      HasStrictFDerivAt Ψ ((applyToLpL (ω.floerParameterDeriv
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0) H w p₀) q
            stripMeasure).coprod (ω.floerSobolevOperator q
        (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H p₀) w))
          (p₀, 0) ∧
      ∀ᶠ r in 𝓝 (p₀, 0), Ψ r = 0 ↔ (fun z ↦ w z + continuousValue q r.2 z) ∈
        ω.connectingCylinderSet (J r.1) (fun _ _ ↦ 0) (H r.1) B xm xp := by
  obtain ⟨⟨E, hwE⟩, hwm, hwp⟩ := mem_connectingCylinderSet.1 hw
  have hws := contDiff_of_mem_floerCylinderSet (n := (⊤ : ℕ∞)) hwE
  have hH₀ := hH.contDiff_slice hp₀
  have hJ₀ := hJ.contDiff_slice hp₀
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet (hcyl p₀ hp₀)
    contDiff_const (hH₀.of_le (by simp)) (hJ₀.of_le (by simp)) (fun _ _ ↦ rfl) (hHper p₀ hp₀) hB
    (hJt p₀ hp₀) E
  obtain ⟨Φ, hΦ0, hΦ, hΦξ⟩ :=
    exists_hasStrictFDerivAt_eventually_ae_eq_of_mem_connectingCylinderSet hq hqt (hcyl p₀ hp₀) hH₀
      (hHper p₀ hp₀) hJ₀ (hJper p₀ hp₀) hB (hJt p₀ hp₀) hB₀ hw hwB₀
  obtain ⟨T, hT, hT0, hTr⟩ := exists_contDiffAt_ae_eq_sub (ω := ω) (q := q) hO hp₀ hcyl hH hJ hws
  refine ⟨fun r ↦ Φ r.2 + T r, by simp [hΦ0, hT0], ?_, ?_⟩
  · have h : HasStrictFDerivAt (fun r : P × CylinderSobolev.W1p V q ↦ Φ r.2) _ (p₀, 0) :=
      HasStrictFDerivAt.comp (p₀, (0 : CylinderSobolev.W1p V q)) hΦ hasStrictFDerivAt_snd
    have hTd := fderiv_eq_applyToLpL_comp_fst (ω := ω) hO hp₀ hcyl hH hJ hws
      (hT.differentiableAt one_ne_zero) hT0 fun p hp ↦ by
        filter_upwards [hTr (p, 0) hp, Lp.coeFn_zero (V × V × V) q stripMeasure] with z h₁ h₂
        have h₂' : (((0 : CylinderSobolev.W1p V q) : Lp (V × V × V) q stripMeasure) z) = 0 := h₂
        rw [h₁, floerOperator_zero_left, floerOperator_zero_left, h₂']
        simp
    refine (h.add (hT.hasStrictFDerivAt_fderiv one_ne_zero)).congr_fderiv ?_
    rw [hTd, add_comm]
    exact ContinuousLinearMap.ext fun r ↦ by simp
  · have hsnd : Tendsto (Prod.snd : P × CylinderSobolev.W1p V q → _) (𝓝 (p₀, 0)) (𝓝 0) :=
      continuous_snd.tendsto _
    filter_upwards [(continuous_fst.tendsto (p₀, (0 : CylinderSobolev.W1p V q))).eventually
      (hO.mem_nhds hp₀), hsnd.eventually hΦξ, hsnd.eventually
      (eventually_forall_add_continuousValue_mem hB₀ hwB₀ hB₀B)] with r hr hrΦ hrB
    rw [add_continuousValue_mem_connectingCylinderSet_iff_ae_floer_of_tendstoUniformly (hcyl _ hr)
      (hH.contDiff_slice hr) (hJ.contDiff_slice hr) (hJper _ hr) hB (hJt _ hr) (hHper _ hr) hxm hxp
      hq hqt hws (periodic_of_mem_floerCylinderSet hwE)
      (fun z ↦ (ContinuousLinearMap.unit_le_opNorm _ (1, 0) (by simp)).trans (hM w hwE z)) hwm hwp
      hrB, Lp.eq_zero_iff_ae_eq_zero]
    refine eventually_congr ?_
    filter_upwards [Lp.coeFn_add (Φ r.2) (T r), hrΦ, hTr r hr] with z h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, Pi.zero_apply, add_add_sub_cancel]

end TauCeti.SymplecticForm
