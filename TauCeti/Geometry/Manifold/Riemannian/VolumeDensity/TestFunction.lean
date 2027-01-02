/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Topology.Algebra.Support

/-!
# Transporting test functions through a partial diffeomorphism

Let `a` be a compactly supported coordinate function, smooth on the source of a partial
diffeomorphism `Φ`, whose topological support lies inside `Φ.source`. Dividing `a` by the
Riemannian Jacobian, transporting it along `Φ` and extending by zero yields a test function on
the manifold. The support condition is what makes the zero extension smooth. The integral of
this test function against any vector-valued function is the integral in the original
coordinates. The integrand may be arbitrary.

This is the local step that turns coordinate kernels in a chart, such as one given by ordered
products of exponentials, into test functions on a Lie group. It is intended for the
Dixmier–Malliavin factorization of smooth vectors, whose operators integrate against such
test functions.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176,
  2018, Chapter 2 (Riemannian volume and integration).
* J. Dixmier, P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330.
* Lecture notes on the Dixmier–Malliavin theorem, Grand Valley State University,
  <https://faculty.gvsu.edu/alayontf/notes/dixmier_malliavin.pdf>, Theorem 3.1, step (1)
  (the local transport of coordinate kernels to test functions on the group).
-/

public section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

universe v

namespace PartialDiffeomorph

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι]

private theorem exists_lieTestFunction_eq_smul_riemannianJacobian [DecidableEq ι]
    (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M ∞) (b : Module.Basis ι ℝ F)
    {a : F → ℂ} (ha : ContDiffOn ℝ ∞ a Φ.source) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ Φ.source) :
    ∃ f : LieTestFunction I M, tsupport f ⊆ Φ '' tsupport a ∧
      ∀ x ∈ Φ.source, riemannianJacobian (I := I) b Φ x • f (Φ x) = a x := by
  classical
  let J := riemannianJacobian (I := I) b Φ
  have hJ x (hx : x ∈ Φ.source) : 0 < J x :=
    riemannianJacobian_pos b ((Φ.isInvertible_mfderiv (by simp) hx).injective)
  have hJs : ContDiffOn ℝ ∞ J Φ.source :=
    contDiffOn_riemannianJacobian b Φ.contMDiffOn (by simp) Φ.open_source
      fun _ hx ↦ (Φ.isInvertible_mfderiv (by simp) hx).injective
  let g (x : F) : ℂ := (J x)⁻¹ • a x
  let ψ : M → ℂ := Φ.target.indicator (g ∘ Φ.symm)
  have hcomp : IsCompact (Φ '' tsupport a) := hc.image_of_continuousOn
    (Φ.contMDiffOn.continuousOn.mono hs)
  have hψsupport : tsupport ψ ⊆ Φ '' tsupport a := by
    refine hcomp.isClosed.tsupport_subset_iff.2 ?_
    intro y hy
    by_cases hyt : y ∈ Φ.target
    · have hzero : a (Φ.symm y) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hy ⟨_, h, Φ.right_inv hyt⟩)
      simp only [ψ, indicator_of_mem hyt, Function.comp_apply, g, hzero, smul_zero]
    · exact indicator_of_notMem hyt _
  have hg : ContDiffOn ℝ ∞ g Φ.source :=
    (hJs.inv fun x hx ↦ (hJ x hx).ne').smul ha
  have hψOn : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ ψ Φ.target :=
    (hg.contMDiffOn.comp Φ.symm.contMDiffOn Φ.symm.mapsTo).congr fun y hy ↦
      indicator_of_mem hy _
  have hψcompact : HasCompactSupport ψ :=
    hcomp.of_isClosed_subset (isClosed_tsupport _) hψsupport
  have hψtarget : tsupport ψ ⊆ Φ.target :=
    hψsupport.trans (image_subset_iff.2 fun _ hx ↦ Φ.map_source (hs hx))
  have hψ : ContMDiff I 𝓘(ℝ, ℂ) ∞ ψ :=
    contMDiff_of_tsupport fun y hy ↦ hψOn.contMDiffAt (Φ.open_target.mem_nhds (hψtarget hy))
  refine ⟨⟨ψ, hψ, hψcompact⟩, ?_, fun x hx ↦ ?_⟩
  · simpa only [LieTestFunction.coe_mk] using hψsupport
  · have hEq : ψ (Φ x) = g x := by
      simp only [ψ, indicator_of_mem (Φ.map_source hx), Function.comp_apply]
      exact congrArg g (Φ.left_inv hx)
    simp only [LieTestFunction.coe_mk, hEq, g, J, smul_smul,
      mul_inv_cancel₀ (hJ x hx).ne', one_smul]

variable [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ E]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A smooth coordinate function `a` with compact support inside `Φ.source` gives a Lie test
function `f` with `tsupport f ⊆ Φ '' tsupport a`. For every vector-valued function `w`, the
Riemannian volume integral of `f • w` equals the integral of `a • (w ∘ Φ)` against `b.addHaar`.
The identity allows arbitrary `w`, and `f` does not depend on `w` or the space `V` of its values. -/
theorem exists_lieTestFunction_integral_eq
    (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F M ∞) (b : Module.Basis ι ℝ F)
    {a : F → ℂ} (ha : ContDiffOn ℝ ∞ a Φ.source) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ Φ.source) :
    ∃ f : LieTestFunction I M, tsupport f ⊆ Φ '' tsupport a ∧
      ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] (w : M → V),
        ∫ y, f y • w y ∂riemannianVolume I M =
          ∫ x, a x • w (Φ x) ∂b.addHaar := by
  classical
  obtain ⟨f, hf, hpoint⟩ := exists_lieTestFunction_eq_smul_riemannianJacobian Φ b ha hc hs
  refine ⟨f, hf, fun {V} _ _ w ↦ ?_⟩
  let J := riemannianJacobian (I := I) b Φ
  have hftarget : tsupport f ⊆ Φ.target :=
    hf.trans (image_subset_iff.2 fun _ hx ↦ Φ.map_source (hs hx))
  have hzeroTarget (y : M) (hy : y ∉ Φ.target) : f y • w y = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (f := (f : M → ℂ)) fun hz ↦
      hy (hftarget hz), zero_smul]
  have hzeroSource (x : F) (hx : x ∉ Φ.source) : a x • w (Φ x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (f := a) (fun h ↦ hx (hs h)), zero_smul]
  calc
    _ = ∫ y in Φ.target, f y • w y ∂riemannianVolume I M :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzeroTarget).symm
    _ = ∫ x in Φ.source, J x • (f (Φ x) • w (Φ x)) ∂b.addHaar :=
      Φ.setIntegral_riemannianVolume_eq (by simp) b _
    _ = ∫ x in Φ.source, a x • w (Φ x) ∂b.addHaar :=
      setIntegral_congr_fun Φ.open_source.measurableSet fun x hx ↦ by
        rw [← smul_assoc, hpoint x hx]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hzeroSource

end PartialDiffeomorph
