/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.DegreeTwo
public import TauCeti.Geometry.Manifold.VectorBundle.Section.EulerNumber.Complex
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.Pi
import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.RestrictScalars
import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney.Pi

/-!
# Products of first Chern classes count common zeros

Let `Y` be a compact complex manifold of complex dimension `r + 1`, and `L₀, …, L_r` complex line
bundles over `Y`, possibly different from each other, with sections `σ₀, …, σ_r` that have finitely
many common zeros. Suppose that at each common zero the sections are complex differentiable, and
that a tangent vector killed by the linearizations of all the `σₖ` is zero. Then
`⟨c₁(L₀) ⌣ ⋯ ⌣ c₁(L_r), [Y]⟩` is the number of common zeros
(`TauCeti.evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_ncard`). When each `σₖ`
cuts out a divisor `Dₖ`, this is the count of the points of `D₀ ∩ ⋯ ∩ D_r`, a transverse
intersection of complex submanifolds, each with sign `+1`.

The family `(σₖ)ₖ` is a section of the direct sum `L₀ ⊕ ⋯ ⊕ L_r`, whose Euler class is the product
of the first Chern classes (`TauCeti.complexEulerClass_pi_of_finrank_eq_one`). Its linearization is
the family of linearizations of the `σₖ` (`TauCeti.sectionLinearization_pi_apply`). It is
complex-linear, and injective by hypothesis, hence surjective, the dimensions being equal. So every
common zero counts `+1` in the Euler number
(`TauCeti.evalFundamentalClass_complexEulerClass_eq_card`).

## Main results

* `TauCeti.evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_ncard`: the product of
  the first Chern classes of `r + 1` lines counts the common zeros of sections meeting transversely.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §11 (the Euler number as a count of zeros) and §20 (the Whitney product
  formula).
* P. Griffiths, J. Harris, *Principles of Algebraic Geometry*, Wiley (1978), Chapter 0, §4
  (intersection numbers of complex submanifolds) and Chapter 1, §1 (divisors and line bundles).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold

namespace TauCeti

open scoped ComplexManifold

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace G Y] [T2Space Y] [IsManifold 𝓘(ℂ, G) 1 Y]
  [CompactSpace Y] {r : ℕ} {F : Fin (r + 1) → Type} [∀ k, NormedAddCommGroup (F k)]
  [∀ k, NormedSpace ℂ (F k)] [∀ k, FiniteDimensional ℂ (F k)] {L : Fin (r + 1) → Y → Type}
  [∀ k, TopologicalSpace (TotalSpace (F k) (L k))] [∀ k y, AddCommGroup (L k y)]
  [∀ k y, Module ℂ (L k y)] [∀ k y, TopologicalSpace (L k y)] [∀ k, FiberBundle (F k) (L k)]
  [∀ k, VectorBundle ℂ (F k) (L k)]

/-- **A product of first Chern classes counts common zeros.** Let `L₀, …, L_r` be complex line
bundles over a compact complex manifold `Y` of complex dimension `r + 1`, with its canonical
orientation, and `σ₀, …, σ_r` continuous sections with finitely many common zeros. Suppose that at
each common zero the sections are complex differentiable, and no nonzero tangent vector is killed by
all their linearizations. Then `c₁(L₀) ⌣ ⋯ ⌣ c₁(L_r)`, evaluated on the fundamental class of `Y`, is
the number of common zeros: each counts `+1`. -/
theorem evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_ncard
    (hG : finrank ℂ G = r + 1) (hF : ∀ k, finrank ℂ (F k) = 1) {σ : ∀ k y, L k y}
    (hσ : ∀ k, Continuous fun y ↦ TotalSpace.mk' (F k) y (σ k y))
    (hd : ∀ y, (∀ k, σ k y = 0) → ∀ k, MDifferentiableAt 𝓘(ℂ, G) (𝓘(ℂ, G).prod 𝓘(ℂ, F k))
      (fun y ↦ TotalSpace.mk' (F k) y (σ k y)) y)
    (hinj : ∀ y, (∀ k, σ k y = 0) → ∀ v : TangentSpace 𝓘(ℂ, G) y,
      (∀ k, sectionLinearization (F := F k) 𝓘(ℂ, G) id (σ k) y v = 0) → v = 0)
    (hZ : {y | ∀ k, σ k y = 0}.Finite) :
    ((((complexManifoldOrientation G Y).reindex
        (finCongr (by rw [hG]; ring))).toHomologicalOrientation
          (by rw [finrank_real_of_complex, hG]; ring)).evalFundamentalClass
        (by rw [finrank_real_of_complex, hG]; ring) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id Y) ((TopCat.of Y).degreeTwoCupMultilinear r fun k ↦
          firstChernClass (F k) (L k))).down = {y | ∀ k, σ k y = 0}.ncard := by
  have h : finrank ℂ (∀ k, F k) = r + 1 := by simp [Module.finrank_pi_fintype, hF]
  -- The sections form one section of the direct sum.
  let s : ∀ y, ∀ k, L k y := fun y k ↦ σ k y
  have hs0 (y : Y) : s y = 0 ↔ ∀ k, σ k y = 0 := funext_iff
  have hsd (y : Y) (hy : s y = 0) := mdifferentiableAt_section_pi (hd y ((hs0 y).1 hy))
  let _ : VectorBundle ℝ (∀ k, F k) fun y ↦ ∀ k, L k y := VectorBundle.restrictScalars ℝ ℂ _ _
  -- Its real linearization at a zero is its complex one, which is injective by hypothesis, hence
  -- surjective.
  have hlin (y : Y) (hy : s y = 0) (v : G) :
      sectionLinearization (F := ∀ k, F k) (E := fun y ↦ ∀ k, L k y) 𝓘(ℝ, G) id s y v =
        sectionLinearization (F := ∀ k, F k) (E := fun y ↦ ∀ k, L k y) 𝓘(ℂ, G) id s y v := by
    rw [← modelWithCornersSelf_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ)]
    exact sectionLinearization_restrictScalars_apply ℝ (s := s) (hsd y hy) v
  have hsurj (y : Y) (hy : s y = 0) : Function.Surjective
      (sectionLinearization (F := ∀ k, F k) (E := fun y ↦ ∀ k, L k y) 𝓘(ℂ, G) id s y) := by
    have := VectorBundle.finiteDimensional ℂ (∀ k, F k) (fun y ↦ ∀ k, L k y) y
    have : FiniteDimensional ℂ (TangentSpace 𝓘(ℂ, G) y) := inferInstanceAs (FiniteDimensional ℂ G)
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
      (sectionLinearization (F := ∀ k, F k) (E := fun y ↦ ∀ k, L k y) 𝓘(ℂ, G) id s y).toLinearMap)
      (hG.trans (h.symm.trans
        (VectorBundle.finrank_eq ℂ (∀ k, F k) (fun y ↦ ∀ k, L k y) y).symm))).1
      ((injective_iff_map_eq_zero _).2 fun v hv ↦ hinj y ((hs0 y).1 hy) v fun k ↦ ?_)
    rw [← sectionLinearization_pi_apply (hd y ((hs0 y).1 hy)) v k]
    exact congrFun hv k
  have hZ' : {y | s y = 0}.Finite := hZ.subset fun y hy ↦ (hs0 y).1 hy
  rw [← complexEulerClass_pi_of_finrank_eq_one hF h,
    evalFundamentalClass_complexEulerClass_eq_card hG h (s := s)
      (FiberBundle.Pi.continuous_iff.2 ⟨continuous_id, hσ⟩)
      (fun y hy ↦ by
        simpa only [modelWithCornersSelf_restrictScalars] using
          mdifferentiableAt_section_restrictScalars ℝ (hsd y hy))
      (fun y hy w ↦ ?_) (fun y hy v ↦ ?_) hZ', ← Set.ncard_eq_toFinset_card _ hZ']
  · exact congrArg (fun Z : Set Y ↦ (Z.ncard : ℤ)) (Set.ext hs0)
  · obtain ⟨v, hv⟩ := hsurj y hy w
    exact ⟨v, (hlin y hy v).trans hv⟩
  · exact (hlin y hy _).trans ((map_smul (sectionLinearization (F := ∀ k, F k)
      (E := fun y ↦ ∀ k, L k y) 𝓘(ℂ, G) id s y) Complex.I v).trans
        (congrArg (Complex.I • ·) (hlin y hy v).symm))

end TauCeti
