/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Multisection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroCount
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.GenusOne
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import TauCeti.Analysis.Complex.RiemannSurface.PullbackDegree

/-!
# Closed curves in the total space of a line bundle over a closed Riemann surface

Let `V` be a line bundle over a closed connected Riemann surface `M`, with a real Cauchy–Riemann
operator `D` and the normal model structure `J_N` of `D` on its total space. A `J_N`-curve
`u : X → V` from a closed connected Riemann surface, with projection `φ : X → M`, is a section `σ`
of `φ*V` in the kernel of the pullback operator `φ*D`
(`TauCeti.FiniteBundleAtlas.exists_contMDiffMap_and_cauchyRiemannOperatorPullback_eq_zero`). The
results about kernels of real Cauchy–Riemann operators on closed Riemann surfaces therefore bound
the intersection of `u` with the zero section, and show that some curves lie on it. The degree of
`φ` is arbitrary, and `φ` may be branched.

* **The zero count.** If `φ` is not constant and `u` does not lie on the zero section, it meets the
  zero section in finitely many points of `X`
  (`TauCeti.FiniteBundleAtlas.finite_setOf_snd_eq_zero`), at most `deg φ · c₁(V)[M]` of them
  (`TauCeti.FiniteBundleAtlas.ncard_setOf_snd_eq_zero_le`). This is the zero count for `φ*D`
  (`TauCeti.IsRealCauchyRiemannOperator.ncard_le_evalFundamentalClass_complexEulerClass`), as
  `c₁(φ*V)[X] = deg φ · c₁(V)[M]`. So a curve with more zeros than this lies on the zero section
  (`TauCeti.FiniteBundleAtlas.snd_eq_zero_of_degree_mul_lt_ncard`).
* **Negative degree.** If `c₁(V)[M] < 0`, every nonconstant closed `J_N`-curve lies on the zero
  section (`TauCeti.FiniteBundleAtlas.snd_eq_zero_of_evalFundamentalClass_neg`). The normal line of
  an exceptional sphere has degree `-1`.
* **Nonpositive degree.** If `c₁(V)[M] ≤ 0`, a closed `J_N`-curve which does not lie on the zero
  section does not meet it
  (`TauCeti.FiniteBundleAtlas.snd_ne_zero_of_evalFundamentalClass_nonpos`).
* **Euler characteristic zero.** If `χ(M) = 0` and `X` has genus at most one, then by
  Riemann–Hurwitz `φ` is an unbranched covering
  (`TauCeti.RiemannSurface.FiniteHolomorphicMap.isCoveringMap_iff_genus_eq_one`). So if `φ*D` has no
  nonzero kernel for the unbranched holomorphic coverings `φ : X → M`, every nonconstant closed
  `J_N`-curve from `X` lies on the zero section
  (`TauCeti.FiniteBundleAtlas.snd_eq_zero_of_genus_le_one`). The bound on the genus holds for a
  curve whose class is a multiple of a square-zero class orthogonal to the canonical class and which
  satisfies the adjunction formula (`TauCeti.FiniteBundleAtlas.snd_eq_zero_of_adjunction`).

For the flat line of a square-zero torus, with lattice-periodic coefficients on `ℂ`, the last result
is `TauCeti.FlatLine.exists_eq_mk_zero_of_genus_le_one`. Here `V` is any line bundle, and no
presentation of `M` as `ℂ / L` or trivialization of `V` over `ℂ` is used.

## Main results

* `TauCeti.FiniteBundleAtlas.finite_setOf_snd_eq_zero`,
  `TauCeti.FiniteBundleAtlas.ncard_setOf_snd_eq_zero_le`: the count of intersections with the zero
  section.
* `TauCeti.FiniteBundleAtlas.snd_eq_zero_of_degree_mul_lt_ncard`,
  `TauCeti.FiniteBundleAtlas.snd_eq_zero_of_evalFundamentalClass_neg`: curves with too many zeros,
  or over a line bundle of negative degree, lie on the zero section.
* `TauCeti.FiniteBundleAtlas.snd_ne_zero_of_evalFundamentalClass_nonpos`: over a line bundle of
  nonpositive degree, curves off the zero section do not meet it.
* `TauCeti.FiniteBundleAtlas.snd_eq_zero_of_genus_le_one`,
  `TauCeti.FiniteBundleAtlas.snd_eq_zero_of_adjunction`: curves covering a nondegenerate torus lie
  on the zero section.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the nondegeneracy of the normal operators of the covers of a torus).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 2.6 (the adjunction formula) and Theorem C.1.10 (the
  zero count).
-/

public section

noncomputable section

open Bundle Module Set Filter Complex ComplexConjugate
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

namespace FiniteBundleAtlas

open SmoothAlmostComplexStructure RiemannSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  [T2Space M]
  {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ν μ : Fin A.n → ℂ → ℂ}

/-- **A closed curve off the zero section meets it finitely often.** Let `D` be a smooth real
Cauchy–Riemann operator on a line bundle `V` over a Riemann surface `M`, with coefficients `ν i`,
`μ i` in the charts of `A` making the bundle charts a normal model atlas, and let
`u : X → TotalSpace ℂ V` be a `C¹` map from a closed connected Riemann surface, pseudoholomorphic
for the normal model structure. If `u` does not lie on the zero section, it meets the zero section
at finitely many points of `X`. -/
theorem finite_setOf_snd_eq_zero
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hne : ∃ x, (u x).snd ≠ 0) : {x | (u x).snd = 0}.Finite := by
  obtain ⟨φ, σ, -, hφ, hσu, hσ, hσ0⟩ :=
    A.exists_contMDiffMap_and_cauchyRiemannOperatorPullback_eq_zero hD h hZ hu hhol
  obtain rfl : u = fun x ↦ TotalSpace.mk' ℂ (φ x) (σ x) := funext hσu
  exact (hD.pullback hφ).finite_setOf_eq_zero
    (hD.contMDiffCovariantDerivativeOn_cauchyRiemannOperatorPullback le_rfl hφ hDs) hσ hσ0 hne

variable [CompactSpace M] [PreconnectedSpace M]

/-- **The count of intersections with the zero section.** Let `u : X → TotalSpace ℂ V` be a closed
`J_N`-curve as in `TauCeti.FiniteBundleAtlas.finite_setOf_snd_eq_zero`, over a closed connected
Riemann surface `M`, whose projection to `M` is not constant. If `u` does not lie on the zero
section, it meets the zero section at at most `deg (proj ∘ u) · c₁(V)[M]` points of `X`. -/
theorem ncard_setOf_snd_eq_zero_le
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hproj : ∃ x x', (u x).proj ≠ (u x').proj) (hne : ∃ x, (u x).snd ≠ 0) :
    ({x | (u x).snd = 0}.ncard : ℤ) ≤ degree (TotalSpace.proj ∘ u) *
      ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ V (r := 0) (finrank_self ℂ))).down := by
  have hfin := A.finite_setOf_snd_eq_zero hD hDs h hZ hu hhol hne
  obtain ⟨φ, σ, -, hφ, hσu, hσ, hσ0⟩ :=
    A.exists_contMDiffMap_and_cauchyRiemannOperatorPullback_eq_zero hD h hZ hu hhol
  obtain rfl : u = fun x ↦ TotalSpace.mk' ℂ (φ x) (σ x) := funext hσu
  have hle := (hD.pullback hφ).ncard_le_evalFundamentalClass_complexEulerClass
    (hD.contMDiffCovariantDerivativeOn_cauchyRiemannOperatorPullback le_rfl hφ hDs) hσ hσ0 hfin
  let P := FiniteHolomorphicMap.ofMDifferentiable
    (isPseudoholomorphic_ofComplexManifold_iff.1 hφ) hproj
  have hP : ⇑P = φ := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  have hdeg := P.evalFundamentalClass_complexEulerClass_pullback V
    (g := ⟨φ, φ.contMDiff.continuous⟩) hP.symm
  rw [hP] at hdeg
  exact hle.trans hdeg.le

/-- **A closed curve with too many zeros lies on the zero section.** Let `u` be a closed `J_N`-curve
in the total space of `V` with nonconstant projection to `M`, as in
`TauCeti.FiniteBundleAtlas.ncard_setOf_snd_eq_zero_le`. If `u` meets the zero section at a finite
set of more than `deg (proj ∘ u) · c₁(V)[M]` points of `X`, it lies on the zero section. The
condition is stated with `S.ncard`, which is `0` for an infinite set `S`. -/
theorem snd_eq_zero_of_degree_mul_lt_ncard
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hproj : ∃ x x', (u x).proj ≠ (u x').proj) {S : Set X} (hS : ∀ x ∈ S, (u x).snd = 0)
    (hlt : degree (TotalSpace.proj ∘ u) *
      ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ V (r := 0) (finrank_self ℂ))).down < S.ncard)
    (x : X) : (u x).snd = 0 := by
  by_contra hx
  have hle := A.ncard_setOf_snd_eq_zero_le hD hDs h hZ hu hhol hproj ⟨x, hx⟩
  have := ncard_le_ncard (show S ⊆ {x | (u x).snd = 0} from hS)
    (A.finite_setOf_snd_eq_zero hD hDs h hZ hu hhol ⟨x, hx⟩)
  omega

/-- **Closed curves over a line bundle of nonpositive degree do not cross the zero section.** Let
`V` be a line bundle with `c₁(V)[M] ≤ 0` over a closed connected Riemann surface, and let `u` be a
closed `J_N`-curve in the total space of `V`, as in
`TauCeti.FiniteBundleAtlas.ncard_setOf_snd_eq_zero_le`. If `u` does not lie on the zero section, it
does not meet the zero section. A curve which both meets and leaves the zero section is
nonconstant, so its projection to `M` is nonconstant (`TauCeti.FiniteBundleAtlas.exists_proj_ne`).
-/
theorem snd_ne_zero_of_evalFundamentalClass_nonpos
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hdeg : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ V (r := 0) (finrank_self ℂ))).down ≤ 0)
    (hne : ∃ x, (u x).snd ≠ 0) (x : X) : (u x).snd ≠ 0 := by
  intro hx
  obtain ⟨x₀, hx₀⟩ := hne
  -- a zero and a nonzero point make `u` nonconstant, so its projection is nonconstant
  have hproj := A.exists_proj_ne h hu hhol ⟨x, x₀, fun he ↦ hx₀ (he ▸ hx)⟩
  have hle := (A.ncard_setOf_snd_eq_zero_le hD hDs h hZ hu hhol hproj ⟨x₀, hx₀⟩).trans
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hdeg)
  have h0 :=
    (ncard_eq_zero (A.finite_setOf_snd_eq_zero hD hDs h hZ hu hhol ⟨x₀, hx₀⟩)).1 (by omega)
  exact (h0 ▸ hx : x ∈ (∅ : Set X))

/-- **Closed curves over a line bundle of negative degree lie on the zero section.** Let `V` be a
line bundle with `c₁(V)[M] < 0` over a closed connected Riemann surface, with a smooth real
Cauchy–Riemann operator `D` whose coefficients in the charts of `A` make the bundle charts a normal
model atlas. Every nonconstant `C¹` curve `u : X → TotalSpace ℂ V` from a closed connected Riemann
surface, pseudoholomorphic for the normal model structure, lies on the zero section, whatever the
degree of its projection to `M`. -/
theorem snd_eq_zero_of_evalFundamentalClass_neg
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hne : ∃ x x', u x ≠ u x')
    (hneg : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ V (r := 0) (finrank_self ℂ))).down < 0)
    (x : X) : (u x).snd = 0 := by
  have hproj := A.exists_proj_ne h hu hhol hne
  have hp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (TotalSpace.proj ∘ u) := by
    obtain ⟨φ, -, hφu, hφ, -⟩ :=
      A.exists_contMDiffMap_and_cauchyRiemannOperatorPullback_eq_zero hD h hZ hu hhol
    exact hφu ▸ isPseudoholomorphic_ofComplexManifold_iff.1 hφ
  have hdeg : 0 < degree (TotalSpace.proj ∘ u) := by
    simpa only [FiniteHolomorphicMap.coe_ofMDifferentiable] using
      RiemannSurface.degree_pos (FiniteHolomorphicMap.ofMDifferentiable hp hproj)
  refine A.snd_eq_zero_of_degree_mul_lt_ncard hD hDs h hZ hu hhol hproj (S := ∅)
    (fun _ hx ↦ hx.elim) ?_ x
  rw [ncard_empty, Nat.cast_zero]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast hdeg) hneg

/-- **Closed curves covering a nondegenerate torus lie on the zero section.** Let `V` be a line
bundle over a closed connected Riemann surface `M` with `χ(M) = 0`, with a real Cauchy–Riemann
operator `D` whose coefficients in the charts of `A` make the bundle charts a normal model atlas,
and let `u : X → TotalSpace ℂ V` be a nonconstant `C¹` curve from a closed connected Riemann surface
of genus at most one, pseudoholomorphic for the normal model structure. Suppose that `D` is
nondegenerate on the unbranched covers of `M` by `X`: for every holomorphic covering map
`φ : X → M`, a `C¹` section `σ` of `φ*V` with `(φ*D) σ = 0` vanishes. Then `u` lies on the zero
section. -/
theorem snd_eq_zero_of_genus_le_one
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hne : ∃ x x', u x ≠ u x') (hM : eulerChar M = 0) (hX : genus X ≤ 1)
    (hgap : ∀ φ : C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ, ℂ), M⟯,
      IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ M) φ → IsCoveringMap φ →
        ∀ σ : Π x, ((φ : X → M) *ᵖ V) x,
          ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
            (fun x ↦ TotalSpace.mk' ℂ (E := (φ : X → M) *ᵖ V) x (σ x)) →
          cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ X) φ D σ = 0 → σ = 0)
    (x : X) : (u x).snd = 0 := by
  have hproj := A.exists_proj_ne h hu hhol hne
  obtain ⟨φ, σ, hφu, hφ, hσu, hσ, hσ0⟩ :=
    A.exists_contMDiffMap_and_cauchyRiemannOperatorPullback_eq_zero hD h hZ hu hhol
  obtain rfl : u = fun x ↦ TotalSpace.mk' ℂ (φ x) (σ x) := funext hσu
  -- Riemann–Hurwitz over a surface of Euler characteristic zero.
  let P := FiniteHolomorphicMap.ofMDifferentiable
    (isPseudoholomorphic_ofComplexManifold_iff.1 hφ) hproj
  have hcov : IsCoveringMap P :=
    (P.isCoveringMap_iff_genus_eq_one hM).2 (le_antisymm hX (P.one_le_genus hM))
  rw [FiniteHolomorphicMap.coe_ofMDifferentiable] at hcov
  exact congrFun (hgap φ hφ hcov σ hσ hσ0) x

/-- **Closed curves near a square-zero torus satisfying the adjunction formula lie on the zero
section.** Let `a` be a class with `B a a = 0` and `κ a = 0`, for an integral bilinear form `B` and
a linear functional `κ`, and let `u` be a nonconstant closed `J_N`-curve in the total space of a
line bundle over `M`, with `χ(M) = 0`, as in
`TauCeti.FiniteBundleAtlas.snd_eq_zero_of_genus_le_one`. Suppose that the adjunction formula
`2 genus X - 2 + 2 δ = B (n • a) (n • a) + κ (n • a)` holds for some singularity number `δ`, as for
a curve in the class `n • a`. If `D` is nondegenerate on the unbranched covers of `M` by `X`, then
`u` lies on the zero section. -/
theorem snd_eq_zero_of_adjunction {H : Type*} [AddCommGroup H]
    {B : LinearMap.BilinForm ℤ H} {κ : H →ₗ[ℤ] ℤ} {a : H} (ha : B a a = 0) (hκa : κ a = 0)
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hne : ∃ x x', u x ≠ u x') (hM : eulerChar M = 0) {n δ : ℕ}
    (hadj : 2 * (genus X : ℤ) - 2 + 2 * δ = B (n • a) (n • a) + κ (n • a))
    (hgap : ∀ φ : C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ, ℂ), M⟯,
      IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ M) φ → IsCoveringMap φ →
        ∀ σ : Π x, ((φ : X → M) *ᵖ V) x,
          ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
            (fun x ↦ TotalSpace.mk' ℂ (E := (φ : X → M) *ᵖ V) x (σ x)) →
          cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ X) φ D σ = 0 → σ = 0)
    (x : X) : (u x).snd = 0 := by
  simp only [map_nsmul, LinearMap.smul_apply, ha, hκa, smul_zero, add_zero] at hadj
  exact A.snd_eq_zero_of_genus_le_one hD h hZ hu hhol hne hM (by omega) hgap x

end FiniteBundleAtlas

end TauCeti
