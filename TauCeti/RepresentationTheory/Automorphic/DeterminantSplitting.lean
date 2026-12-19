/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Chamber
public import TauCeti.RepresentationTheory.Automorphic.PartialRegularization
public import TauCeti.RepresentationTheory.Automorphic.VertexSum
import TauCeti.LinearAlgebra.Basis.IndexEquiv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Determinant splitting of Arthur families

Choose a translation putting the two copies of the chamber system in general position.
The vertices of their intersections select pairs of closed faces with complementary
normal spaces. Each vertex contributes the determinant of addition on those spaces
times two reciprocal face denominators. Collecting all presentations of the same
two faces gives a product of partial regularized sums.

The measures on the normal spaces are taken inside the relative height space `V`.
The members keep their full spectral parameter on the imaginary dual of `E`.
The proof combines the vertex formula
`TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_mul_eq_sum_arthurVertexSum` with
`Module.Basis.sum_splittingFaces` and
`Module.Basis.arthurTheta_map_prodEquivOfIsCompl`. Continuity gives
`TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_mul_eq_sum_splittingFaces`
at every parameter, including zero.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.6 and (17.14), pp. 100–101.
-/

public noncomputable section

open Finset MeasureTheory Module Submodule TauCeti
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {V : Submodule ℝ E}

local notation "N" D:max => Submodule.dualCoannihilator (span ℝ D)

namespace Module.Basis

variable {ι κ : Type*}

-- To compare determinants we bring the ambient normal basis back inside V.
private theorem arthurTheta_map_subtype {U : Submodule ℝ V} [Fintype ι]
    (a : Basis ι ℝ (U.map V.subtype)) (ν : Measure U) [ν.IsAddHaarMeasure]
    (x : E →ₗ[ℝ] ℝ) :
    let e := equivMapOfInjective V.subtype V.subtype_injective U
    letI := (a.map e.symm).finiteDimensional_of_finite
    (a.map e.symm).arthurTheta ν ((V.imaginaryRestriction x).comp U.subtype) =
      a.arthurTheta (ν.map e) ((U.map V.subtype).imaginaryRestriction x) := by
  intro e
  have := (a.map e.symm).finiteDimensional_of_finite
  have := a.finiteDimensional_of_finite
  have he (w : U.map V.subtype) : ((e.symm w : V) : E) = w :=
    map_equivMapOfInjective_symm_apply V.subtype V.subtype_injective _ w
  have ha : ((a.map e.symm).addHaar.map e) = a.addHaar := by
    have hab : (a.map e.symm).map e = a := by ext i; simp
    exact ((a.map e.symm).map_addHaar e.toContinuousLinearEquiv).trans
      (congrArg (fun c ↦ c.addHaar) hab)
  have hν : ν.map e = ν.addHaarScalarFactor (a.map e.symm).addHaar • a.addHaar := by
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul ν (a.map e.symm).addHaar]
    have hm : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
    rw [Measure.map_smul _ hm.aemeasurable, ha]
  simp [arthurTheta_def, hν, Measure.addHaarScalarFactor_smul, he]

variable [Finite ι] (a : Basis ι ℝ V) (b : Basis κ ℝ V)
  {δ : Dual ℝ V}

local notation "𝒜" => activeSet (Dual.eval ℝ V ∘ Sum.elim a b) (Sum.elim 0 (δ ∘ b))
local notation "𝒱" => Set.extremePoints ℝ
  (polyhedron (Dual.eval ℝ V ∘ Sum.elim a b) (Sum.elim 0 (δ ∘ b)))

/-- At a simple vertex the reciprocal denominator is the product of the two reciprocal
face denominators times the Haar determinant of addition on the normal spaces. -/
theorem inv_arthurTheta_dualVertexBasis {s : Set ι} {t : Set κ} [Fintype s] [Fintype t]
    {D H : Set (Dual ℝ V)} (hs : a.dualFace s = D) (ht : b.dualFace t = H)
    (hc : IsCompl (N D) (N H)) (y : 𝒱) (hl : y.val ∈ D) (hr : y.val - δ ∈ H)
    (hi : LinearIndepOn ℝ (Sum.elim a b) (𝒜 y)) [Fintype (𝒜 y)]
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure (N D)) [ν.IsAddHaarMeasure]
    (ρ : Measure (N H)) [ρ.IsAddHaarMeasure] (x : E →ₗ[ℝ] ℝ) :
    letI := Finite.of_equiv ι (a.indexEquiv b)
    letI := a.finiteDimensional_of_finite
    let e := equivMapOfInjective V.subtype V.subtype_injective (N D)
    let f := equivMapOfInjective V.subtype V.subtype_injective (N H)
    ((dualVertexBasis y hi).arthurTheta μ (V.imaginaryRestriction x))⁻¹ =
      ((N D).addHaarSplittingCoeff (N H) μ ν ρ : ℝ) *
        (((a.dualFaceNormalBasis hs).arthurTheta (ν.map e)
          (((N D).map V.subtype).imaginaryRestriction x))⁻¹ *
        ((b.dualFaceNormalBasis ht).arthurTheta (ρ.map f)
          (((N H).map V.subtype).imaginaryRestriction x))⁻¹) := by
  intro e f
  have := Finite.of_equiv ι (a.indexEquiv b)
  have := a.finiteDimensional_of_finite
  let A := (a.dualFaceNormalBasis hs).map e.symm
  let B := (b.dualFaceNormalBasis ht).map f.symm
  let C := (A.prod B).map ((N D).prodEquivOfIsCompl (N H) hc)
  rw [← hs, mem_dualFace_iff] at hl
  rw [← ht, mem_dualFace_iff] at hr
  -- Complementarity gives a basis, so this injection exhausts the active constraints.
  let g : s ⊕ t → ↥(𝒜 y) := Sum.elim
    (fun i ↦ ⟨.inl i, mem_activeSet.mpr (hl.1 i i.property)⟩)
    (fun j ↦ ⟨.inr j, mem_activeSet.mpr (sub_eq_zero.mp (hr.1 j j.property))⟩)
  have hg (i) : C i = dualVertexBasis y hi (g i) := by
    apply V.subtype_injective
    cases i <;> simp [C, A, B, prod_apply, g, e, f]
  have hb := C.bijective_of_injective (dualVertexBasis y hi) (f := g) (by
    intro i j hij
    apply C.injective
    rw [hg, hg, hij])
  have heq := C.arthurTheta_eq_of_sameRay μ (V.imaginaryRestriction x)
    (dualVertexBasis y hi) (Equiv.ofBijective g hb) (fun i ↦ by rw [hg]; exact SameRay.refl _)
  rw [← heq, arthurTheta_map_prodEquivOfIsCompl A B hc μ ν ρ,
    arthurTheta_map_subtype, arthurTheta_map_subtype, inv_div, div_eq_mul_inv, mul_inv]
  rfl

end Module.Basis

namespace TauCeti.ArthurFamily.IsCorootFamily

variable {P F : Type*} {ι : P → Type*} [Fintype P] [∀ p, Fintype (ι p)]
  [∀ p, DecidableEq (ι p)] {b : ∀ p, Basis (ι p) ℝ V} {τ : Equiv.Perm (Σ p, ι p)}

section Face

variable [NormedAddCommGroup F] [NormedSpace ℂ F] {c : P → StrongDual ℝ E → F}
  (hc : IsCorootFamily b τ c) (D : Set (Dual ℝ V))
  [FiniteDimensional ℝ (N D)] (ν : Measure (N D)) [ν.IsAddHaarMeasure]

open scoped Classical in
/-- The partial regularized sum along `D`, normalized by a measure on its normal
space in `V`. The parameter still ranges over the full imaginary dual. -/
def faceSum : StrongDual ℝ E → F :=
  (hc.restrict_dualFace D).regularizedSum
    (ν.map (equivMapOfInjective V.subtype V.subtype_injective (N D)))

include hc

open scoped Classical in
/-- Express the partial sum as the regularization of the restricted family, with the
normal measure pushed into the ambient space. -/
theorem faceSum_def :
    hc.faceSum D ν = (hc.restrict_dualFace D).regularizedSum
      (ν.map (equivMapOfInjective V.subtype V.subtype_injective (N D))) := (rfl)

/-- Partial sums along a face are smooth, including on the walls of that face. -/
theorem contDiff_faceSum : ContDiff ℝ ∞ (hc.faceSum D ν) := by
  classical
  exact (hc.restrict_dualFace D).contDiff_regularizedSum _

open scoped Classical in
/-- Off the walls of the normal system, each chamber presenting `D` contributes
its member divided by the denominator for the coroots normal to `D`. -/
theorem faceSum_eq (x : StrongDual ℝ E)
    (hx : ∀ u : Basis.DualFaceFiber b D, ∀ i ∈ u.val.2ᶜ, x (b u.val.1 i) ≠ 0) :
    let W := (N D).map V.subtype
    let e := equivMapOfInjective V.subtype V.subtype_injective (N D)
    hc.faceSum D ν x = ∑ u : Basis.DualFaceFiber b D,
      (((b u.val.1).dualFaceNormalBasis u.property).arthurTheta
        (ν.map e) (W.imaginaryRestriction x))⁻¹ • c u.val.1 x := by
  exact (hc.restrict_dualFace D).regularizedSum_eq _ x fun u i ↦ by
    simpa only [Basis.coe_dualFaceNormalBasis] using hx u i i.property

end Face

variable [FiniteDimensional ℝ V]

/-- **Determinant splitting.** Translate by any `δ` making the chamber intersections simple,
as provided by `TauCeti.exists_dual_forall_linearIndepOn_activeSet`. For pairwise disjoint
open chambers the regularized product splits over the resulting pairs of faces. The
coefficient compares the fixed measure `μ` with the product of the two normal measures
under addition. The identity includes zero and preserves the order of operator products. -/
theorem regularizedSum_mul_eq_sum_splittingFaces [NormedRing F] [NormedAlgebra ℂ F]
    {c d : P → StrongDual ℝ E → F} (hc : IsCorootFamily b τ c) (hd : IsCorootFamily b τ d)
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : ∀ W : Submodule ℝ V, Measure W)
    [∀ W, (ν W).IsAddHaarMeasure]
    (hsep : Pairwise fun p q ↦ Disjoint {y : Dual ℝ V | ∀ i, 0 < y (b p i)}
      {y : Dual ℝ V | ∀ j, 0 < y (b q j)})
    (δ : Dual ℝ V)
    (h : ∀ p q, ∀ y : Set.extremePoints ℝ (polyhedron
      (Dual.eval ℝ V ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q))),
      LinearIndepOn ℝ (Sum.elim (b p) (b q))
        (activeSet (Dual.eval ℝ V ∘ Sum.elim (b p) (b q)) (Sum.elim 0 (δ ∘ b q)) y)) :
    (hc.mul hd).regularizedSum μ = fun x ↦
      ∑ z ∈ Basis.splittingFaces b δ,
        (((N z.1).addHaarSplittingCoeff (N z.2) μ (ν (N z.1)) (ν (N z.2)) : ℝ) : ℂ) •
          (hc.faceSum z.1 (ν (N z.1)) x * hd.faceSum z.2 (ν (N z.2)) x) := by
  classical
  symm
  apply (hc.mul hd).eq_regularizedSum
  · exact continuous_finsetSum _ fun z _ ↦
      ((hc.contDiff_faceSum _ _).continuous.mul (hd.contDiff_faceSum _ _).continuous).const_smul _
  intro x hx
  rw [← (hc.mul hd).regularizedSum_eq μ x hx,
    hc.regularizedSum_mul_eq_sum_arthurVertexSum hd μ hsep δ h x hx]
  let := fun p q ↦ (finite_extremePoints_polyhedron
    (f := Dual.eval ℝ V ∘ Sum.elim (b p) (b q)) (c := Sum.elim 0 (δ ∘ b q))).fintype
  simp only [fun D ↦ hc.faceSum_eq D (ν (N D)) x (fun _ _ _ ↦ hx _ _),
    fun D ↦ hd.faceSum_eq D (ν (N D)) x (fun _ _ _ ↦ hx _ _), sum_mul_sum, smul_sum,
    arthurVertexSum_def, sum_smul]
  refine Basis.sum_splittingFaces b δ h _ _ ?_
  intro D H u v hcomp y hl hr
  rw [smul_mul_smul_comm, smul_smul,
    Basis.inv_arthurTheta_dualVertexBasis _ _ u.property v.property hcomp y hl hr
      (h _ _ y) μ (ν (N D)) (ν (N H)) x]

end TauCeti.ArthurFamily.IsCorootFamily
