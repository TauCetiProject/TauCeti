/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Multisection.RootMultigraph
import TauCeti.Algebra.BigOperators.Multiset.Count
import TauCeti.Analysis.Complex.RiemannSurface.Multisection.Unbranched
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Multisection.Difference

/-!
# Normal multisections in nonpositive degree are unbranched

Let `V` be a line bundle with `c₁(V)[M] ≤ 0` over a closed connected Riemann surface `M`, with a
real Cauchy–Riemann operator given in the charts of a finite atlas by
`D v = ∂bar v + ν v + μ conj v`, and let `R` be a normal multisection of `V` of degree `m` for `ν`
and `μ` (`TauCeti.FiniteBundleAtlas.IsNormalMultisection`): a family of multisets of `m` points of
the fibres whose elementary symmetric functions solve the equations implied by `D w = 0` for each
point `w`. This is the limit which a multiply covered curve with normal line `V` produces from
Seiberg–Witten solutions concentrating along it. This file shows that the components of the
normalization of `R` are unbranched coverings of `M`, and deduces that `R` is `m` times the zero
section if `D` has no nonzero kernel on the finite unbranched coverings of `M`.

## The proof

* A component of the normalization of a normal multisection either lies on the zero section or does
  not meet it, by the count of its zeros
  (`TauCeti.FiniteBundleAtlas.snd_ne_zero_of_evalFundamentalClass_nonpos`). So the multiplicity of
  `0` in `R x` does not depend on `x`.
* This applies to the multisection of the `m²` differences of the points of `R x`, which is normal
  for the same operator (`TauCeti.FiniteBundleAtlas.IsNormalMultisection.map_product_sub`). The
  multiplicity of `0` there is the sum of the squares of the multiplicities of the points of `R x`.
* The sum of the squared multiplicities jumps at the branch points of the components and where
  components cross
  (`TauCeti.RiemannSurface.MultisectionNormalization.forall_sum_map_count_eq_iff`). So there are no
  such points.

Over a square-zero torus the branch points of a component can also be excluded by the adjunction
formula and the Riemann–Hurwitz formula, as in
`TauCeti.FiniteBundleAtlas.snd_eq_zero_of_adjunction`. The argument here uses neither, and no
assumption on the genus of `M`.

## Main results

* `TauCeti.FiniteBundleAtlas.IsNormalMultisection.count_zero_eq_of_evalFundamentalClass_nonpos`:
  the multiplicity of the zero section is constant.
* `TauCeti.FiniteBundleAtlas.IsNormalMultisection.isCoveringMap_proj_and_injOn_of_evalFundamentalClass_nonpos`:
  the components are unbranched coverings of the base, with disjoint embedded images.
* `TauCeti.FiniteBundleAtlas.IsNormalMultisection.eq_replicate_zero_of_evalFundamentalClass_nonpos`:
  confinement to the zero section when `D` is nondegenerate on the finite unbranched coverings.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the nondegeneracy of the normal operators of the covers of a torus).
-/

public section

noncomputable section

open Bundle Complex ComplexConjugate Module Set
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.FiniteBundleAtlas.IsNormalMultisection

open RiemannSurface SmoothAlmostComplexStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] {A : FiniteBundleAtlas ℂ M ℂ V}
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {ν μ : Fin A.n → ℂ → ℂ} {m : ℕ} {R : ∀ x, Multiset (V x)}

/-- **The multiplicity of the zero section is constant.** Let `V` be a line bundle with
`c₁(V)[M] ≤ 0` over a closed connected Riemann surface, with a smooth real Cauchy–Riemann operator
`D` whose coefficients `ν` and `μ` in the charts of `A` make the bundle charts a normal model atlas.
For a normal multisection `R` for `ν` and `μ`, the multiplicity of `0` in `R x` does not depend on
the point `x` of the base. -/
theorem count_zero_eq_of_evalFundamentalClass_nonpos [∀ x, DecidableEq (V x)]
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    (hR : A.IsNormalMultisection ν μ m R)
    (hdeg : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ V (r := 0) (finrank_self ℂ))).down ≤ 0)
    (x x' : M) : (R x).count 0 = (R x').count 0 := by
  classical
  have : IsManifold 𝓘(ℂ) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨𝒩, h𝒩⟩ := hR.exists_normalization h
  -- a component contributes its degree if it lies on the zero section, and nothing otherwise
  suffices key : ∀ x, (R x).count 0 = ∑ c, 𝒩.mult c *
      if ∀ s, (𝒩.map c s).snd = 0 then degree (𝒩.proj c) else 0 by rw [key, key]
  intro x
  rw [← Multiset.count_map_eq_count' _ _ (TotalSpace.mk_injective (F := ℂ) x), 𝒩.apply_eq_sum x,
    Multiset.count_sum']
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨hproj, hsmooth, hhol⟩ := h𝒩 c
  rw [Multiset.count_nsmul]
  congr 1
  split_ifs with h0
  · rw [← (𝒩.proj c).card_fiberMultiset x, ← Multiset.card_map (𝒩.map c), Multiset.count_eq_card]
    intro e he
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 he
    obtain ⟨rfl, -⟩ := (mem_fiberMultiset ((𝒩.proj c).finite_fiber x)).1 hs
    rw [hproj s]
    exact TotalSpace.ext rfl (heq_of_eq (h0 s).symm)
  · rw [Multiset.count_eq_zero]
    intro he
    obtain ⟨s, -, hs⟩ := Multiset.mem_map.1 he
    obtain ⟨s₁, s₂, hne⟩ := (𝒩.proj c).nonconstant
    refine A.snd_ne_zero_of_evalFundamentalClass_nonpos hD hDs h hZ hsmooth hhol
      ⟨s₁, s₂, by rwa [← hproj, ← hproj]⟩ hdeg (not_forall.1 h0) s ?_
    rw [hs]

/-- **Normal multisections in nonpositive degree are unbranched.** Let `V` be a line bundle with
`c₁(V)[M] ≤ 0` over a closed connected Riemann surface, with a smooth real Cauchy–Riemann operator
`D` whose coefficients `ν` and `μ` in the charts of `A` make the bundle charts a normal model atlas,
and let `R` be a normal multisection for `ν` and `μ`. Then every component of a normalization of `R`
is a covering of `M`, and distinct points of the components over the same point of `M` have distinct
images in the total space: the components are embedded and pairwise disjoint. -/
theorem isCoveringMap_proj_and_injOn_of_evalFundamentalClass_nonpos
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    (hR : A.IsNormalMultisection ν μ m R)
    (hdeg : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ V (r := 0) (finrank_self ℂ))).down ≤ 0)
    (𝒩 : MultisectionNormalization fun x ↦ (R x).map (TotalSpace.mk' ℂ x)) :
    (∀ c, IsCoveringMap (𝒩.proj c)) ∧
      ∀ x, InjOn (fun s : Σ c, 𝒩.Surface c ↦ 𝒩.map s.1 s.2) {s | 𝒩.proj s.1 s.2 = x} := by
  classical
  have : IsManifold 𝓘(ℂ) 1 M := .of_le (n := ∞) (by simp)
  refine 𝒩.forall_sum_map_count_eq_iff.1 fun x x' ↦ ?_
  have hsum (x : M) : (((R x).map (TotalSpace.mk' ℂ x)).map fun e ↦
      ((R x).map (TotalSpace.mk' ℂ x)).count e).sum =
        ((R x ×ˢ R x).map fun p ↦ p.1 - p.2).count 0 := by
    rw [Multiset.count_zero_map_product_sub_self, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun v _ ↦
      Multiset.count_map_eq_count' _ _ (TotalSpace.mk_injective x) v)
  rw [hsum, hsum]
  exact hR.map_product_sub.count_zero_eq_of_evalFundamentalClass_nonpos hD hDs h hZ hdeg x x'

/-- **Confinement in nonpositive degree.** Let `V` be a line bundle with `c₁(V)[M] ≤ 0` over a
closed connected Riemann surface, such as the normal line of a square-zero torus, with a smooth real
Cauchy–Riemann operator `D` whose coefficients `ν` and `μ` in the charts of `A` make the bundle
charts a normal model atlas. Suppose that `D` is nondegenerate on the finite unbranched coverings of
`M` of degree at most `m`: for every holomorphic covering map `φ : X → M` of degree at most `m` from
a closed connected Riemann surface, a `C¹` section `σ` of `φ*V` with `(φ*D) σ = 0` vanishes. Then
the only normal multisection of degree `m` for `ν` and `μ` is `m` times the zero section. -/
theorem eq_replicate_zero_of_evalFundamentalClass_nonpos
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    (hR : A.IsNormalMultisection ν μ m R)
    (hdeg : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ V (r := 0) (finrank_self ℂ))).down ≤ 0)
    (hgap : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ∞ X]
      [T2Space X] [CompactSpace X] [ConnectedSpace X] (φ : C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ, ℂ), M⟯),
      IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ M) φ → IsCoveringMap φ →
        degree φ ≤ m → ∀ σ : Π x, ((φ : X → M) *ᵖ V) x,
          ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1
            (fun x ↦ TotalSpace.mk' ℂ (E := (φ : X → M) *ᵖ V) x (σ x)) →
          cauchyRiemannOperatorPullback ℂ (ofComplexManifold ℂ X) φ D σ = 0 → σ = 0)
    (x : M) : R x = Multiset.replicate m 0 := by
  have : IsManifold 𝓘(ℂ) 1 M := .of_le (n := ∞) (by simp)
  have : ConnectedSpace M := { toNonempty := ⟨x⟩ }
  obtain ⟨𝒩, h𝒩⟩ := hR.exists_normalization h
  refine Multiset.eq_replicate.2 ⟨hR.card_eq x, fun v hv ↦ ?_⟩
  -- the root `v` lies on a component, an unbranched covering of the base of degree at most `m`
  obtain ⟨c, s, -, hs⟩ := 𝒩.mem_iff.1 (Multiset.mem_map_of_mem (TotalSpace.mk' ℂ x) hv)
  obtain ⟨hproj, hsmooth, hhol⟩ := h𝒩 c
  have hcov := (hR.isCoveringMap_proj_and_injOn_of_evalFundamentalClass_nonpos hD hDs h hZ hdeg
    𝒩).1 c
  have hm : degree (𝒩.proj c) ≤ m := by
    rw [← hR.sum_mult_mul_degree_eq 𝒩]
    exact (Nat.le_mul_of_pos_left _ (𝒩.mult_pos c)).trans (Finset.single_le_sum
      (f := fun c ↦ 𝒩.mult c * degree (𝒩.proj c)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c))
  -- which is given by a section of the pullback bundle in the kernel of the pullback operator
  obtain ⟨φ, σ, hφ, hφhol, hσ, hσs, hσ0⟩ :=
    A.exists_contMDiffMap_and_cauchyRiemannOperatorPullback_eq_zero hD h hZ hsmooth hhol
  have hφp : ⇑φ = 𝒩.proj c := hφ.trans (_root_.funext fun s ↦ (hproj s).symm)
  have h0 : (𝒩.map c s).snd = 0 := by
    rw [hσ s]
    exact congrFun (hgap (𝒩.Surface c) φ hφhol (hφp ▸ hcov) (hφp ▸ hm) σ hσs hσ0) s
  rw [hs] at h0
  exact h0

end TauCeti.FiniteBundleAtlas.IsNormalMultisection
