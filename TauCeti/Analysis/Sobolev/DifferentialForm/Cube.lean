/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Cube
public import TauCeti.Analysis.Sobolev.DifferentialForm.Lp
public import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Coordinates
import TauCeti.Analysis.InnerProductSpace.L2.Coordinates

/-!
# Relative Fourier modes for differential forms on the cube

For the coordinate covector `dxᴵ`, take the product of cosines along `I` and sines on its
complement. Both the resulting form and its codifferential vanish on tuples tangent to a face.
These are the classical relative boundary conditions for the Hodge Laplacian. The modes
diagonalize the coefficientwise Laplacian and form a Hilbert basis in the Gram `L²` norm.

`TauCeti.cubeFormHilbertBasis_repr_apply` computes each coordinate directly from the
corresponding scalar coefficient of the form. This is the Fourier expansion used to compare
the energy of the exterior derivative and codifferential to the sum of the gradient energies.
Completeness here is in `L²` alone.

The construction uses `Covector.toExteriorPower` and the coordinate formula
`Orientation.codifferential_eq_neg_sum_curryLeft`. For the vector field case see
Z. Lim, T. Sprekeler and M. Waurick, *Revisiting Picard's proof of the Picard–Weber–Weck
selection theorem*, Theorem 4.10.
-/

public section

noncomputable section

open Module exteriorPower MeasureTheory Set Laplacian
open scoped RealInnerProductSpace symmDiff

namespace TauCeti

section Modes

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

/-- The smooth relative Fourier mode with covector `dxᴵ` and frequencies `m`.
A zero frequency outside `I` gives the zero form. -/
def cubeFormMode (I : powersetCard ι k) (m : ι → ℕ) (x : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  cubeMixedMode I.val m x • alternatingFormEquiv E k
    (ιMulti ℝ k (e ∘ powersetCard.ofFinEmbEquiv.symm I))

/-- The constant covector is the musical image of the ordered coordinate wedge. -/
theorem cubeFormMode_def (I : powersetCard ι k) (m : ι → ℕ) (x : E) :
    cubeFormMode I m x = cubeMixedMode I.val m x • alternatingFormEquiv E k
      (ιMulti ℝ k (e ∘ powersetCard.ofFinEmbEquiv.symm I)) := (rfl)

/-- On an increasing coordinate frame, only the component indexed by `I` can be nonzero. -/
@[simp]
theorem cubeFormMode_apply_basisFun (I : powersetCard ι k) (m : ι → ℕ) (x : E)
    (J : powersetCard ι k) :
    cubeFormMode I m x (e ∘ powersetCard.ofFinEmbEquiv.symm J) =
      if I = J then cubeMixedMode I.val m x else 0 := by
  rw [cubeFormMode_def, smul_apply, smul_eq_mul, alternatingFormEquiv_apply,
    ← (e).exteriorPower_apply, ← (e).exteriorPower_apply, OrthonormalBasis.inner_eq_ite,
    mul_ite, mul_one, mul_zero]

@[fun_prop]
theorem contDiff_cubeFormMode (I : powersetCard ι k) (m : ι → ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (cubeFormMode I m) := by
  unfold cubeFormMode
  fun_prop

/-- A zero frequency in a sine direction makes the entire form vanish. -/
theorem cubeFormMode_eq_zero_of_frequency_eq_zero {I : powersetCard ι k} {m : ι → ℕ} {i : ι}
    (hi : i ∉ I.val) (hm : m i = 0) : cubeFormMode I m = 0 := by
  funext x
  simp [cubeFormMode_def, cubeMixedMode_eq_zero_of_frequency_eq_zero hi hm]

/-- The coordinate derivative switches the scalar factor on one axis and leaves the
coordinate covector unchanged. -/
theorem fderiv_cubeFormMode_apply_basisFun (I : powersetCard ι k) (m : ι → ℕ) (x : E) (i : ι) :
    fderiv ℝ (cubeFormMode I m) x (e i) =
      ((if i ∈ I.val then -(m i * Real.pi) else m i * Real.pi) *
        cubeMixedMode (I.val ∆ {i}) m x) • alternatingFormEquiv E k
          (ιMulti ℝ k (e ∘ powersetCard.ofFinEmbEquiv.symm I)) := by
  have hd := (contDiff_cubeMixedMode I.val m (r := 1)).differentiable one_ne_zero x
  unfold cubeFormMode
  rw [fderiv_smul_const hd (alternatingFormEquiv E k
    (ιMulti ℝ k (e ∘ powersetCard.ofFinEmbEquiv.symm I))),
    ContinuousLinearMap.smulRight_apply, fderiv_cubeMixedMode_apply_basisFun]

/-- The coefficientwise Laplacian on a relative Fourier mode. Thus the Euclidean Hodge
Laplacian, which has the opposite sign, acts by the sum of squared angular frequencies. -/
theorem laplacian_cubeFormMode (I : powersetCard ι k) (m : ι → ℕ) (x : E) :
    Δ (cubeFormMode I m) x = (-(∑ i, (m i * Real.pi) ^ 2)) • cubeFormMode I m x := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (alternatingFormEquiv E k
    (ιMulti ℝ k (e ∘ powersetCard.ofFinEmbEquiv.symm I)))
  have h : cubeFormMode I m = L ∘ cubeMixedMode I.val m := by
    funext y
    simp [cubeFormMode_def, L]
  rw [h, (contDiff_cubeMixedMode _ _ (r := 2)).contDiffAt.laplacian_CLM_comp_left,
    Function.comp_apply, laplacian_cubeMixedMode, ← smul_eq_mul, map_smul, Function.comp_apply]

/-- A relative Fourier mode vanishes on every tuple of vectors tangent to a face. -/
theorem cubeFormMode_apply_eq_zero_of_face (I : powersetCard ι k) (m : ι → ℕ)
    {x : E} {i : ι} (hx : x i = 0 ∨ x i = 1) {v : Fin k → E} (hv : ∀ j, v j i = 0) :
    cubeFormMode I m x v = 0 := by
  rw [cubeFormMode_def, smul_apply, smul_eq_mul]
  by_cases hi : i ∈ I.val
  · rw [alternatingFormEquiv_ιMulti_basisFun_apply_eq_zero_of_mem hi hv, mul_zero]
  · rw [cubeMixedMode_eq_zero_of_face m hi hx, zero_mul]

variable {n l : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = n)]

/-- The codifferential of a relative Fourier mode also has vanishing tangential restriction.
This is the second relative condition at a face of the cube. -/
theorem _root_.Orientation.codifferential_cubeFormMode_apply_eq_zero_of_face
    (o : Orientation ℝ E (Fin n)) (hkl : k + 1 + l = finrank ℝ E)
    (I : powersetCard ι (k + 1)) (m : ι → ℕ) {x : E} {i : ι}
    (hx : x i = 0 ∨ x i = 1) {v : Fin k → E} (hv : ∀ j, v j i = 0) :
    o.codifferential hkl (cubeFormMode I m) x v = 0 := by
  rw [o.codifferential_eq_neg_sum_curryLeft e, neg_apply, sum_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [fderiv_cubeFormMode_apply_basisFun, ContinuousAlternatingMap.curryLeft_apply_apply,
    smul_apply, smul_eq_mul, mul_eq_zero]
  by_cases hj : i ∈ I.val ∆ {j}
  · right
    rcases Finset.mem_symmDiff.mp hj with ⟨hi, hij⟩ | ⟨hij, hi⟩
    · -- The contraction direction and all the arguments are tangent.
      refine alternatingFormEquiv_ιMulti_basisFun_apply_eq_zero_of_mem hi fun r ↦ ?_
      cases r using Fin.cases with
      | zero => simpa [EuclideanSpace.basisFun_apply, PiLp.single_apply] using hij
      | succ r => simp [hv]
    · -- The normal direction is absent from the coordinate wedge.
      obtain rfl := Finset.mem_singleton.mp hij
      apply alternatingFormEquiv_ιMulti_apply_eq_zero_of_forall_inner_eq_zero _ _ (i := 0)
      intro a
      have hne : powersetCard.ofFinEmbEquiv.symm I a ≠ i := fun he ↦
        hi ((powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I i).mp ⟨a, he⟩)
      simpa only [Function.comp_apply, Matrix.cons_val_zero] using (e).inner_eq_zero hne
  · exact Or.inl (by rw [cubeMixedMode_eq_zero_of_face m hj hx, mul_zero])

end Modes

section Basis

open PDE

variable {n k : ℕ}
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

/-- The Hilbert basis of relative Fourier modes in the Gram `L²` space of `k`-forms on
the open unit cube. The frequency vector may have zeros only along the covector axes. -/
def cubeFormHilbertBasis (n k : ℕ) :
    HilbertBasis (Σ I : powersetCard (Fin n) k, CubeFrequency I.val) ℝ
      (LpForm (boxDomain 0 1) 2 k (n := n)) :=
  (((EuclideanSpace.basisFun (Fin n) ℝ).exteriorPower k).map
    (Covector.toExteriorPower _ k).symm).l2HilbertBasis
    (fun I ↦ cubeMixedHilbertBasis I.val)

/-- A basis vector agrees almost everywhere on the cube with its smooth relative mode. -/
theorem coeFn_cubeFormHilbertBasis (I : powersetCard (Fin n) k) (m : CubeFrequency I.val) :
    ⇑(cubeFormHilbertBasis n k ⟨I, m⟩) =ᵐ[volume.restrict (boxDomain (ι := Fin n) 0 1)]
      fun x ↦ Covector.toCovector (cubeFormMode I (fun i ↦ m i) x) := by
  rw [cubeFormHilbertBasis, OrthonormalBasis.l2HilbertBasis_apply]
  refine Filter.EventuallyEq.trans (ContinuousLinearMap.coeFn_compLp _ _) ?_
  filter_upwards [coeFn_cubeMixedHilbertBasis I.val m] with x hx
  simp [hx, OrthonormalBasis.exteriorPower_apply, cubeFormMode_def]

/-- Each Fourier coefficient pairs just the corresponding coordinate of the form with
the scalar mixed mode on the cube. -/
theorem cubeFormHilbertBasis_repr_apply (u : LpForm (boxDomain 0 1) 2 k (n := n))
    (I : powersetCard (Fin n) k) (m : CubeFrequency I.val) :
    (cubeFormHilbertBasis n k).repr u ⟨I, m⟩ =
      ∫ x in boxDomain (ι := Fin n) 0 1, cubeMixedMode I.val (fun i ↦ m i) x *
        (u x).ofCovector (e ∘ powersetCard.ofFinEmbEquiv.symm I) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_cubeFormHilbertBasis I m] with x hx
  rw [hx, Covector.inner_eq_alternatingFormInner, Covector.ofCovector_toCovector,
    cubeFormMode_def, alternatingFormInner_apply, map_smul, real_inner_smul_left]
  rw [LinearEquiv.symm_apply_apply, real_inner_comm,
    inner_alternatingFormEquiv_symm_ιMulti]

end Basis

end TauCeti
