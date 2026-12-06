/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Parametrix

/-!
# The linearized Floer operator of the model data along the interpolating cylinder

Let `F` be a finite-dimensional complex inner product space whose symplectic form `ω` is
`Im ⟪·, ·⟫`. The Fredholm property and the index of the realization
`D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized Floer operator depend on the Floer
data only through the end Hamiltonians
(`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`), and on the map `u`
only through its asymptotic orbits
(`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical`). This file fixes one
representative of each class.

* `TauCeti.loopInterpolation x x'`: the interpolating cylinder `x(t) + β(s) (x'(t) - x(t))` from
  the loop `x` to the loop `x'`, with `β` the smooth transition `Real.smoothTransition` from `0` on
  `s ≤ 0` to `1` on `s ≥ 1`. It is `Cⁿ` when the loops are
  (`TauCeti.contDiff_loopInterpolation`) and has asymptotic orbits `x` and `x'`
  (`TauCeti.tendstoUniformlyOn_loopInterpolation`).
* `TauCeti.Floer.isCylindricalNearEnds_continuationHomotopy_ofComplexModule`: the model data
  `(i, 0, H_{(s, t)})`, with the complex structure `i` and the continuation homotopy
  `TauCeti.Floer.continuationHomotopy` from `H` to `H'`, are cylindrical near the ends.
* `TauCeti.SymplecticForm.index_floerSobolevOperator_eq_loopInterpolation`: the operator of any
  Floer data cylindrical near the ends, with compatible almost complex structures, along a map
  between nondegenerate orbits `x₋` and `x₊`, has the index of the operator of the model data along
  the interpolating cylinder from `x₋` to `x₊`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory of the operators `∂s + J ∂t + S` on the
  cylinder.
-/

public section

open Filter Function Set Topology Real
open scoped NNReal Manifold

namespace TauCeti

section Interpolation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cylinder `x(t) + β(s) (x'(t) - x(t))` from the loop `x` to the loop `x'`, the smooth path
`TauCeti.smoothSegmentPath` from `x(t)` to `x'(t)` in each loop. -/
@[expose] noncomputable def loopInterpolation (x x' : ℝ → V) (z : ℝ × ℝ) : V :=
  smoothSegmentPath (x z.2) (x' z.2) z.1

/-- The interpolating cylinder between `Cⁿ` loops is `Cⁿ`. -/
theorem contDiff_loopInterpolation {n : ℕ∞} {x x' : ℝ → V} (hx : ContDiff ℝ n x)
    (hx' : ContDiff ℝ n x') : ContDiff ℝ n (loopInterpolation x x') := by
  have h : loopInterpolation x x' = fun z ↦ x z.2 + smoothTransition z.1 • (x' z.2 - x z.2) :=
    funext fun z ↦ smoothSegmentPath_def _ _ z.1
  rw [h]
  exact (hx.comp contDiff_snd).add ((smoothTransition.contDiff.comp contDiff_fst).smul
    ((hx'.comp contDiff_snd).sub (hx.comp contDiff_snd)))

/-- Near every point with `s < 0`, the interpolating cylinder from `x` to `x'` is the cylinder
`(s, t) ↦ x(t)`. -/
theorem eventuallyEq_loopInterpolation_of_fst_neg (x x' : ℝ → V) {z : ℝ × ℝ} (hz : z.1 < 0) :
    loopInterpolation x x' =ᶠ[𝓝 z] fun w ↦ x w.2 :=
  eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hz) fun _ hw ↦
    smoothSegmentPath_of_nonpos _ _ (le_of_lt hw)

/-- Near every point with `s > 1`, the interpolating cylinder from `x` to `x'` is the cylinder
`(s, t) ↦ x'(t)`. -/
theorem eventuallyEq_loopInterpolation_of_one_lt_fst (x x' : ℝ → V) {z : ℝ × ℝ} (hz : 1 < z.1) :
    loopInterpolation x x' =ᶠ[𝓝 z] fun w ↦ x' w.2 :=
  eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hz) fun _ hw ↦
    smoothSegmentPath_of_one_le _ _ (le_of_lt hw)

/-- The interpolating cylinder from `x` to `x'` has loops converging uniformly to `x` at `-∞` and
to `x'` at `+∞`, with slice defects for the vector fields of `x` and `x'` tending uniformly to
zero there. -/
theorem tendstoUniformlyOn_loopInterpolation {X X' : ℝ → V → V} {x x' : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t (x t)) t) (hx' : ∀ t, HasDerivAt x' (X' t (x' t)) t) :
    (TendstoUniformlyOn (fun s t ↦ loopInterpolation x x' (s, t)) x atBot (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect X (loopInterpolation x x') (s, t)) 0 atBot
        (Icc 0 1)) ∧
    (TendstoUniformlyOn (fun s t ↦ loopInterpolation x x' (s, t)) x' atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ sliceDefect X' (loopInterpolation x x') (s, t)) 0 atTop
        (Icc 0 1)) :=
  have hbot := tendstoUniformly_and_sliceDefect_of_eventuallyEq (u := loopInterpolation x x') hx
    ((eventually_lt_atBot 0).mono fun s hs t ↦
      eventuallyEq_loopInterpolation_of_fst_neg x x' (z := (s, t)) hs)
  have htop := tendstoUniformly_and_sliceDefect_of_eventuallyEq (u := loopInterpolation x x') hx'
    ((eventually_gt_atTop 1).mono fun s hs t ↦
      eventuallyEq_loopInterpolation_of_one_lt_fst x x' (z := (s, t)) hs)
  ⟨⟨hbot.1.tendstoUniformlyOn, hbot.2.tendstoUniformlyOn⟩,
    ⟨htop.1.tendstoUniformlyOn, htop.2.tendstoUniformlyOn⟩⟩

end Interpolation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The data `(i, 0, H_{(s, t)})` of the continuation homotopy from `H` to `H'` are cylindrical
near the ends with radius `1`, along every map. -/
theorem Floer.isCylindricalNearEnds_continuationHomotopy_ofComplexModule {H H' : ℝ → F → ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) (hH' : ContDiff ℝ 2 (uncurry H')) (u : ℝ × ℝ → F) :
    Floer.IsCylindricalNearEnds (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ 0) (Floer.continuationHomotopy H H')
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) H H' 1 u where
  almostComplex_eq_of_le_neg _ _ := rfl
  almostComplex_eq_of_le _ _ := rfl
  hamiltonianS_eq_zero _ _ := rfl
  hamiltonianT_eq_of_le_neg _ hz :=
    funext (Floer.continuationHomotopy_of_nonpos (hz.trans (by norm_num)))
  hamiltonianT_eq_of_le _ hz := funext (Floer.continuationHomotopy_of_one_le hz)
  contDiffAt_almostComplex _ := contDiffAt_const
  contDiffAt_hamiltonianS _ := contDiffAt_const
  contDiffAt_hamiltonianT _ := (Floer.contDiff_uncurry_continuationHomotopy hH hH').contDiffAt

namespace SymplecticForm

variable (ω : SymplecticForm F)

/-- **Reduction to the model data.** The operator of any Floer data cylindrical near the ends, with
compatible almost complex structures, along a map from `x` to `x'` has the index of the operator of
the data `(i, 0, H_{(s, t)})` of the continuation homotopy along the interpolating cylinder from
`x` to `x'`. -/
theorem index_floerSobolevOperator_eq_loopInterpolation
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {Hm Hp : ℝ → F → ℝ} {Km Kp : ℝ≥0}
    (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1)
    (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index =
      (ω.floerSobolevOperator 2
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (Floer.continuationHomotopy Hm Hp) (loopInterpolation xm xp)).index := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hA : ∀ (_ : ℝ × ℝ) (_ : F), ω.Compatible (AlmostComplexStructure.ofComplexModule F) :=
    fun _ _ ↦ ω.compatible_ofComplexModule_of_forall_eq_im_inner hω
  have hJ₀ : ContDiff ℝ 1 fun _ : (ℝ × ℝ) × F ↦
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap :=
    contDiff_const
  have hHm₂ : ContDiff ℝ 2 (uncurry Hm) := hHm.of_le (by norm_num)
  have hHp₂ : ContDiff ℝ 2 (uncurry Hp) := hHp.of_le (by norm_num)
  have hcylC (v : ℝ × ℝ → F) :=
    Floer.isCylindricalNearEnds_continuationHomotopy_ofComplexModule hHm₂ hHp₂ v
  have hKC := Floer.contDiff_uncurry_continuationHomotopy hHm₂ hHp₂
  obtain ⟨⟨hvxm, hvδm⟩, ⟨hvxp, hvδp⟩⟩ := tendstoUniformlyOn_loopInterpolation hxm hxp
  -- Along `u`, the model data give a Fredholm operator, with the index of the given data.
  have hF := ω.isFredholm_floerSobolevOperator_of_cylindrical hω (hcylC u) hu.continuous hXm hHm
    hHmper hxm hxmper hndm huxm hXp hHp hHpper hxp hxpper hndp huxp le_rfl ENNReal.ofNat_ne_top
  have hdata := index_floerSobolevOperator_eq_of_cylindrical_data ω (hcylC u) hcyl hJ₀
    contDiff_const hKC hJ hKs hKt hA hJc hu hXm hxm hndm huxm hδm hXp hxp hndp huxp hδp hF
  -- The model operator along `u` has the index of the model operator along the interpolating
  -- cylinder.
  have hmap := index_floerSobolevOperator_eq_of_cylindrical ω (hcylC u) hJ₀ contDiff_const hKC hA
    hu (contDiff_loopInterpolation
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHm₂.of_le one_le_two) hxm)
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHp₂.of_le one_le_two) hxp))
    hXm hxm hndm huxm hδm hvxm hvδm hXp hxp hndp huxp hδp hvxp hvδp hF
  exact hdata.trans hmap.symm

end SymplecticForm

end TauCeti
