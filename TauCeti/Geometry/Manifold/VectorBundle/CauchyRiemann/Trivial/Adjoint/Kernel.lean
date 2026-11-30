/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.HolomorphicOneForm.Closed
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Adjoint.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis

/-!
# The adjoint kernel of the Cauchy–Riemann operator on a trivial line

The Levi-Civita connection on a Hermitian surface preserves its almost complex structure.
Consequently the covariant derivative of a `(0,1)`-form is still complex antilinear in its
form slot. In a basis `(u, iu)` its metric trace is zero exactly when it is symmetric,
which is equivalent to closedness. Thus the adjoint kernel on the trivial complex line
consists of the antiholomorphic `(0,1)`-forms.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti.SmoothAlmostComplexStructure

section Surface

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (j : SmoothAlmostComplexStructure I M)
  (hdim : Module.finrank ℝ E = 2)
  (hJ : ∀ x (u v : TangentSpace I x), ⟪j x u, j x v⟫ = ⟪u, v⟫)
  {η : Π x : M, TangentSpace I x →L[ℝ] ℂ}
  (hη01 : ∀ x, j.IsZeroOneForm (V := Trivial M ℂ) (η x))

include hdim hJ hη01 in
/-- For a flat fibre connection, the covariant derivative of a `(0,1)`-form remains
complex antilinear in the form slot on a Hermitian surface. -/
private theorem hom_trivial_apply_almostComplex {x : M}
    (hη : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℂ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℂ)
        y (η y)) x)
    (u w : TangentSpace I x) :
    let cov := leviCivitaConnection I M
    cov.hom (trivial ℂ) η x u (j x w) = -Complex.I • cov.hom (trivial ℂ) η x u w := by
  let cov := leviCivitaConnection I M
  let s := extend E w
  have hs : MDiffAt (T% s) x := mdifferentiableAt_extend I E w
  have hsx : s x = w := extend_apply_self E w
  have hj := (j.toEndomorphism.contMDiff x).mdifferentiableAt (by simp)
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hparallel := hLC.isMetricCompatible.hom_almostComplexStructure_eq_zero_of_finrank_le_two
    j hdim.le hJ x
  have hJs : cov (fun y ↦ j y (s y)) x u = j x (cov s x u) := by
    have h := DFunLike.congr_fun (DFunLike.congr_fun hparallel u) (s x)
    rw [cov.hom_apply cov hj hs u, zero_apply, zero_apply, sub_eq_zero] at h
    exact h
  have hAnti (y : M) (a : TangentSpace I y) : η y (j y a) = -Complex.I • η y a := by
    simpa only [neg_smul] using (isZeroOneForm_iff.1 (hη01 y) a)
  have hbase := cov.hom_apply (trivial ℂ) hη hs u
  have hcomp := cov.hom_apply (trivial ℂ) hη (hj.clm_bundle_apply hs) u
  simp only [hsx, trivial_apply] at hbase hcomp
  have hF : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ η y (s y)) x :=
    Trivial.mdifferentiableAt_section_iff.1 (hη.clm_bundle_apply hs)
  have hApply (y : M) (v : TangentSpace I y) : j.toEndomorphism y v = j y v := (rfl)
  have hAntiSection : (fun y ↦ η y (j y (s y))) = fun y ↦ -Complex.I • η y (s y) :=
    funext fun y ↦ hAnti y (s y)
  -- Name the statement's local Levi-Civita connection by the proof's `cov`.
  change cov.hom (trivial ℂ) η x u (j x w) = -Complex.I • cov.hom (trivial ℂ) η x u w
  rw [← hApply x w, hcomp, hbase, hJs, hAnti, hAntiSection, mvfderiv_const_smul hF,
    smul_apply, smul_sub]

include hdim hJ hη01 in
/-- A smooth complex-valued `(0,1)`-form on a Hermitian surface lies in the pointwise kernel
of the adjoint of `∂bar` exactly where the form is closed. -/
theorem formalAdjoint_dbarFunction_eq_zero_iff_mextDeriv_eq_zero
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ))
      ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℂ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℂ)
        y (η y))) (x : M) :
    (j.isRealCauchyRiemannOperator_dbarFunction (F := ℂ)).formalAdjoint
        (V := Trivial M ℂ) (trivial ℂ) η x = 0 ↔
      mextDeriv (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℂ
        (0 : Fin 1) (η y)) x = 0 := by
  let cov := leviCivitaConnection I M
  have hLC := isLeviCivitaConnection_leviCivitaConnection I (M := M)
  have hj (u v : TangentSpace I x) :
      ⟪j.almostComplexStructureAt x u, j.almostComplexStructureAt x v⟫ = ⟪u, v⟫ := by
    simpa only [almostComplexStructureAt_apply] using hJ x u v
  obtain ⟨b, hb⟩ := (j.almostComplexStructureAt x).exists_adapted_orthonormalBasis
    (AlmostComplexStructure.norm_apply hj) 1 hdim
  have hb1 : b 1 = j x (b 0) := by
    have hfirst : (⟨2 * (0 : Fin 1).val + 1, by decide⟩ : Fin (2 * 1)) = 1 := by decide
    have hzero : (⟨2 * (0 : Fin 1).val, by decide⟩ : Fin (2 * 1)) = 0 := by decide
    simpa only [almostComplexStructureAt_apply, hfirst, hzero] using hb 0
  let B := cov.hom (trivial ℂ) η x
  have hB := j.hom_trivial_apply_almostComplex hdim hJ hη01 ((hη x).mdifferentiableAt (by simp))
  have hb01 : B (b 0) (b 1) = -Complex.I • B (b 0) (b 0) :=
    (congrArg (B (b 0)) hb1).trans (hB _ _)
  have hb11 : B (b 1) (b 1) = -Complex.I • B (b 1) (b 0) :=
    (congrArg (B (b 1)) hb1).trans (hB _ _)
  have ht : cov.torsion x = 0 := by
    rw [show cov.torsion = 0 from hLC.torsion, Pi.zero_apply]
  rw [j.formalAdjoint_dbarFunction, CovariantDerivative.formalAdjoint_eq_sum _ _ _ _ b,
    Fin.sum_univ_two, neg_eq_zero, cov.mextDeriv_ofSubsingleton_eq_zero_iff ht
      ((hη x).mdifferentiableAt (by simp))]
  -- The trace and closedness formulas now use the same bilinear map, abbreviated by `B`.
  change B (b 0) (b 0) + B (b 1) (b 1) = 0 ↔ ∀ u v, B u v = B v u
  have hcross : B (b 0) (b 0) + B (b 1) (b 1) = 0 ↔ B (b 0) (b 1) = B (b 1) (b 0) := by
    rw [hb01, hb11, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
    constructor
    · intro h
      rw [h, smul_smul]
      simp
    · intro h
      rw [← h, neg_smul, smul_neg, smul_smul]
      simp
  rw [hcross]
  refine ⟨fun h u v ↦ ?_, fun h ↦ h _ _⟩
  have hsymm : B.toLinearMap₁₂ = B.toLinearMap₁₂.flip := by
    apply b.toBasis.ext
    intro i
    apply b.toBasis.ext
    intro k
    fin_cases i <;> fin_cases k <;>
      simp [LinearMap.flip_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, h]
  exact DFunLike.congr_fun (DFunLike.congr_fun hsymm u) v

end Surface

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti.RiemannSurface

open SmoothAlmostComplexStructure

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x)]

/-- For a Hermitian metric on a Riemann surface, the smooth kernel of the formal adjoint of the
Cauchy–Riemann operator on complex functions consists of the antiholomorphic `(0,1)`-forms. -/
theorem kerFormalAdjoint_dbarFunction_eq_antiholomorphicZeroOneForms
    (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
      ⟪ofComplexManifold ℂ X x u, ofComplexManifold ℂ X x v⟫ = ⟪u, v⟫) :
    (ofComplexManifold ℂ X).isRealCauchyRiemannOperator_dbarFunction.kerFormalAdjoint
        (V := Trivial X ℂ) (trivial ℂ) = antiholomorphicZeroOneForms X := by
  let j := ofComplexManifold ℂ X
  ext η
  rw [IsRealCauchyRiemannOperator.mem_kerFormalAdjoint]
  constructor
  · rintro ⟨hs, hη01, hzero⟩
    refine (mem_antiholomorphicZeroOneForms_iff_closed hη01).2
      ⟨isSmoothForm_ofSubsingleton_iff.2 (hs.of_le (by simp)), funext fun x ↦ ?_⟩
    exact (j.formalAdjoint_dbarFunction_eq_zero_iff_mextDeriv_eq_zero
      Complex.finrank_real_complex hJ hη01 hs x).1 (hzero x)
  · intro hη
    have hs := contMDiff_of_mem_antiholomorphicZeroOneForms (n := ∞) hη
    have hη01 := isZeroOneForm_of_mem_antiholomorphicZeroOneForms hη
    have hclosed := ((mem_antiholomorphicZeroOneForms_iff_closed hη01).1 hη).2
    exact ⟨hs, hη01, fun x ↦ (j.formalAdjoint_dbarFunction_eq_zero_iff_mextDeriv_eq_zero
      Complex.finrank_real_complex hJ hη01 hs x).2 (congrFun hclosed x)⟩

end TauCeti.RiemannSurface
