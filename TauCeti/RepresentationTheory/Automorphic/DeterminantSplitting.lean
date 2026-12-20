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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {V : Submodule ℝ E}

local notation "N" D:max => Submodule.dualCoannihilator (span ℝ D)

namespace Module.Basis

variable {ι κ K : Type*} [Field K] [Algebra ℝ K]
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
    (ρ : Measure (N H)) [ρ.IsAddHaarMeasure] (ξ : E →ₗ[ℝ] K) :
    letI := Finite.of_equiv ι (a.indexEquiv b)
    letI := a.finiteDimensional_of_finite
    let e := equivMapOfInjective V.subtype V.subtype_injective (N D)
    let f := equivMapOfInjective V.subtype V.subtype_injective (N H)
    ((dualVertexBasis y hi).arthurTheta μ (ξ.comp V.subtype))⁻¹ =
      algebraMap ℝ K ((N D).addHaarSplittingCoeff (N H) μ ν ρ : ℝ) *
        (((a.dualFaceNormalBasis hs).arthurTheta (ν.map e)
          (ξ.comp ((N D).map V.subtype).subtype))⁻¹ *
        ((b.dualFaceNormalBasis ht).arthurTheta (ρ.map f)
          (ξ.comp ((N H).map V.subtype).subtype))⁻¹) := by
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
  have heq := C.arthurTheta_eq_of_sameRay μ (ξ.comp V.subtype)
    (dualVertexBasis y hi) (Equiv.ofBijective g hb) (fun i ↦ by rw [hg]; exact SameRay.refl _)
  rw [← heq, arthurTheta_map_prodEquivOfIsCompl A B hc μ ν ρ,
    arthurTheta_map_subtype, arthurTheta_map_subtype, inv_div, div_eq_mul_inv, mul_inv]

end Module.Basis

namespace TauCeti.ArthurFamily.IsCorootFamily

variable {P F : Type*} {ι : P → Type*} [Fintype P] [∀ p, Fintype (ι p)]
  [∀ p, DecidableEq (ι p)] {b : ∀ p, Basis (ι p) ℝ V} {τ : Equiv.Perm (Σ p, ι p)}

variable [FiniteDimensional ℝ V]

open scoped Classical in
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
  let ξ := Complex.I • (Complex.ofRealAm.toLinearMap.comp x.toLinearMap)
  have hξ (W : Submodule ℝ E) : ξ.comp W.subtype = W.imaginaryRestriction x := by
    apply LinearMap.ext
    intro w
    simp [ξ]
  rw [smul_mul_smul_comm, smul_smul, ← hξ V,
    Basis.inv_arthurTheta_dualVertexBasis _ _ u.property v.property hcomp y hl hr
      (h _ _ y) μ (ν (N D)) (ν (N H)) ξ, hξ, hξ, Complex.coe_algebraMap]

end TauCeti.ArthurFamily.IsCorootFamily
