/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Vertical.Deriv
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure

/-!
# Tubular neighbourhoods parametrized by the complex normal bundle

Let `f : M → N` be a smooth embedding into a manifold with a smooth almost complex structure `J`,
and suppose that the tangent spaces of the embedded submanifold are `J`-invariant. The complex
normal bundle of `f` is its real normal bundle with the complex structure induced by `J`
(`TauCeti.SmoothEmbedding.normalComplexStructure`), and the two have diffeomorphic total spaces. So
the tubular neighbourhood theorem gives a diffeomorphism from the total space of the complex normal
bundle onto an open neighbourhood of the image of `f`. Its derivative in the direction of the
fibres, along the zero section, is a positive multiple of the identity modulo the tangent spaces
of `f`.

## Main results

* `TauCeti.SmoothEmbedding.exists_diffeomorph_complexNormalBundle_subset`: the tubular neighbourhood
  theorem for the complex normal bundle.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 4, §5.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1.
-/

public section

noncomputable section

open Bundle Set Module TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G} [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N]
  [T2Space N] [SecondCountableTopology N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [Fact (finrank ℝ P = 2 * finrank ℂ F)]

/-- **Smooth tubular neighbourhoods parametrized by the complex normal bundle.** Let `f` be a smooth
embedding with `J`-invariant tangent spaces. The total space of its complex normal bundle is
diffeomorphic to an arbitrarily small open neighbourhood of the image of `f`, with the zero section
sent to `f`. The vertical derivative of the diffeomorphism along the zero section, projected to the
complex normal bundle, is multiplication by a positive number `c y` in the fibre over `y`. -/
theorem exists_diffeomorph_complexNormalBundle_subset (f : SmoothEmbedding I I' ∞ M N)
    (J : SmoothAlmostComplexStructure I' N) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ F (f.normalComplexStructure hn J hdim hJ).Fiber
    ∃ W : Opens N, (W : Set N) ⊆ O ∧
      ∃ Φ : TotalSpace F (f.normalComplexStructure hn J hdim hJ).Fiber
          ≃ₘ^∞⟮I.prod 𝓘(ℝ, F), I'⟯ W,
        (∀ y, (Φ (zeroSection F (f.normalComplexStructure hn J hdim hJ).Fiber y) : N) = f y) ∧
        ∃ c : M → ℝ, (∀ y, 0 < c y) ∧ ∀ y v, f.toNormalFiber J hn hdim hJ y
          (verticalDeriv I I' f (fun p ↦ (Φ p : N)) y v) = c y • v := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  set JN := f.normalComplexStructure hn J hdim hJ
  let := VectorBundle.restrictScalars ℝ ℂ F JN.Fiber
  have hm : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := .of_le hm
  have : IsManifold I' ((∞ : ℕ∞ω) + 1) N := .of_le hm
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  obtain ⟨W, hWO, Φ, hΦ, c, hc, hcΦ⟩ := f.exists_diffeomorph_normalBundle_subset hdim hO hfO
  let Ψ := JN.totalSpaceDiffeomorph F (f.contMDiff_normalComplexStructure hn J hm hdim hJ)
  have hΨ (y : M) (v : JN.Fiber y) : Ψ ⟨y, v⟩ = ⟨y, JN.fiberEquiv y v⟩ :=
    JN.totalSpaceDiffeomorph_apply F _ _
  have hΨ₀ (y : M) : Ψ (zeroSection F JN.Fiber y) =
      zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) y :=
    (hΨ y 0).trans (congrArg (TotalSpace.mk' P y) (map_zero (JN.fiberEquiv y)))
  refine ⟨W, hWO, Ψ.trans Φ, fun y ↦ (congrArg (fun p ↦ (Φ p : N)) (hΨ₀ y)).trans (hΦ y), c, hc,
    fun y v ↦ (JN.fiberEquiv y).injective ?_⟩
  have h1 := (contMDiff_subtypeVal.comp Φ.contMDiff : ContMDiff _ I' ∞ fun p ↦ (Φ p : N))
    |>.mdifferentiable (by simp) (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) y)
  have h2 := Ψ.contMDiff.mdifferentiable (by simp) (zeroSection F JN.Fiber y)
  -- Read in the real normal bundle, the vertical derivative is that of `Φ`.
  have h3 := (verticalDeriv_comp f (L := (JN.fiberEquiv y : JN.Fiber y →ₗ[ℝ] _)) (hΨ y) h1 h2
    v).trans (verticalDeriv_apply _ _ _ _)
  exact (f.fiberEquiv_toNormalFiber J hn hdim hJ y _).trans <|
    (congrArg (f.isImmersion.normalClass y hn) h3).trans <|
      (hcΦ y (JN.fiberEquiv y v)).trans (map_smul (JN.fiberEquiv y) (c y) v).symm

end TauCeti.SmoothEmbedding
