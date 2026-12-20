/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized
public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.EulerNumber
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Subbundle
public import TauCeti.Topology.VectorBundle.Complex.Orientation
public import TauCeti.Topology.VectorBundle.Complex.Structure.Prod
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.RankOne
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.Topology.VectorBundle.Complex.EulerClass

/-!
# The first Chern class of the generalized normal bundle

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`. Its generalized tangent bundle
`T_u ⊆ u*TN` (`TauCeti.generalizedTangentSpace`) is the `J`-invariant plane bundle which is `im du`
off the critical points of `u`, and its generalized normal bundle is the quotient
`N_u = u*TN ⧸ T_u` with the complex structure `J_N [v] = [J v]`
(`TauCeti.generalizedNormalComplexStructure`). This file shows that the restricted tangent bundle
splits as a sum of complex vector bundles,

`u^* (TN, J) ≃ (T_u, J) ⊕ (N_u, J_N)`,

critical points included, and derives the identity of first Chern classes
`c₁(T_u, J) + c₁(N_u, J_N) = u^* c₁(TN, J)` in `H²(S; ℤ)`
(`TauCeti.firstChernClass_add_firstChernClass_generalizedNormal_eq_singularCohomologyMap`). With
the Euler number `e(T_u)[S] = χ(S) + Z(du)` of the generalized tangent bundle
(`TauCeti.evalFundamentalClass_eulerClass_generalizedTangentOrientation`), where `Z(du)` is the
total order of the critical points of `u`, this is the adjunction identity of a curve with critical
points on a compact surface:

`⟨c₁(TN, J), u_*[S]⟩ = χ(S) + Z(du) + ⟨c₁(N_u, J_N), [S]⟩`

(`TauCeti.`
`evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_normal`).
The first Chern number of `N_u` is therefore `⟨c₁(TN, J), u_*[S]⟩ - χ(S) - Z(du)`. By the
Riemann–Roch formula, which is not used here, it gives the index
`(m - 1) χ(S) + 2 c₁(N_u)[S] = D(u) - 2 Z(du)` of the normal Cauchy–Riemann operator of a curve
with critical points in a manifold of dimension `2m`, the dimension count by which simple curves
with critical points are exceptional for a generic `J`. For an embedding,
`Z(du) = 0` and `N_u` is the normal bundle, as in
`TauCeti.SmoothEmbedding.evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal`.

**The complex line bundle `T_u`.** Since `J` preserves `T_u`, its restrictions form a continuous
complex structure on the subbundle `T_u` (`TauCeti.generalizedTangentComplexStructure`), whose
complex orientation is the orientation of `T_u` in which `e(T_u)[S]` is computed
(`TauCeti.orientation_generalizedTangentComplexStructure`).

**The splitting.** Choose a metric on `TN` for which `J` is orthogonal
(`TauCeti.SmoothAlmostComplexStructure.exists_contMDiffRiemannianMetric_compatible`). The orthogonal
complement of `T_u(x)` is a complement of `T_u(x)` in `T_{u x} N`, so

`(a, [v]) ↦ a + v^⊥`,

with `v^⊥` the orthogonal projection of `v` onto `T_u(x)ᗮ`, is a linear isomorphism
`T_u(x) × N_u(x) ≃ T_{u x} N` (`TauCeti.generalizedTangentProdNormalEquiv`,
`TauCeti.generalizedTangentProdNormalEquiv_apply_mk`). It is complex linear
(`TauCeti.generalizedTangentProdNormalEquiv_apply_complexStructure`): `J` is orthogonal and squares
to `-1`, so it preserves `T_u(x)ᗮ` along with `T_u(x)`, and the orthogonal projection onto `T_u(x)ᗮ`
commutes with it (`Submodule.isReducing_iff_commute_starProjection`). It is continuous on total
spaces (`TauCeti.continuous_generalizedTangentProdNormalEquiv`): near every point, the
Gram–Schmidt orthonormalization of a smooth local frame of `T_u` makes the orthogonal projection
onto `T_u(y)ᗮ` a continuous endomorphism field along `u`
(`TauCeti.contMDiffAt_starProjection_orthogonal_generalizedTangentSpace`), and a class of `N_u` is
locally the class of a smooth lift. By the naturality of the first Chern class under complex linear
bundle maps and the Whitney sum formula (`TauCeti.firstChernClass_prod_eq_add`), the identity of
first Chern classes follows.

## Main definitions

* `TauCeti.generalizedTangentComplexStructure`: the complex structure of `T_u` given by `J`.
* `TauCeti.generalizedTangentProdNormalEquiv`: the splitting `T_u(x) × N_u(x) ≃ T_{u x} N` given
  by a metric on `TN`.

## Main results

* `TauCeti.generalizedTangentProdNormalEquiv_apply_complexStructure`: the splitting is complex
  linear for a metric for which `J` is orthogonal.
* `TauCeti.continuous_generalizedTangentProdNormalEquiv`: the splitting is continuous on total
  spaces.
* `TauCeti.firstChernClass_prod_generalizedNormal_eq_singularCohomologyMap`:
  `c₁((T_u, J) ⊕ (N_u, J_N)) = u^* c₁(TN, J)`.
* `TauCeti.firstChernClass_add_firstChernClass_generalizedNormal_eq_singularCohomologyMap`:
  `c₁(T_u, J) + c₁(N_u, J_N) = u^* c₁(TN, J)`.
* `TauCeti.`
  `evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_normal`:
  `⟨c₁(TN, J), u_*[S]⟩ = χ(S) + Z(du) + ⟨c₁(N_u, J_N), [S]⟩`.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), Section 3.3 (the generalized normal bundle and its first
  Chern number `c₁(N_u) = c₁(u^*TN) - χ(S) - Z(du)`).
* S. Ivashkovich and V. Shevchishin, *Structure of the moduli space in a neighborhood of a cusp
  curve and meromorphic hulls*, Invent. Math. 136 (1999), Section 1.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (naturality and the Whitney sum formula for Chern classes).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

section Splitting

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-! ### The complex structure of the generalized tangent bundle -/

/-- **The complex structure of the generalized tangent bundle.** The almost complex structure `J`
preserves the generalized tangent bundle `T_u`, so its restrictions form a continuous complex
structure on `T_u`, with the topology of a subbundle of `u*TN` and the atlas of its smooth local
frames. Its fibres `(TauCeti.generalizedTangentComplexStructure hJu hne).Fiber x` form the complex
line bundle `(T_u, J)`. -/
def generalizedTangentComplexStructure :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    Bundle.ContinuousComplexStructure (Fin 2 → ℝ) (fun x ↦ generalizedTangentSubbundle I u x) :=
  (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).subbundleComplexStructure
    (J.pullbackComplexStructure u) (J.contMDiff_totalSpace_pullbackComplexStructure u)
    fun _ _ hv ↦ by
      rw [pullbackComplexStructure_apply]
      exact toEndomorphism_apply_mem_generalizedTangentSpace u.contMDiff hJu hne hv

/-- The complex structure of `T_u` acts by `J` on the underlying tangent vectors. -/
@[simp]
theorem coe_generalizedTangentComplexStructure_apply (x : S)
    (v : generalizedTangentSubbundle I u x) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    (generalizedTangentComplexStructure hJu hne x v : ((u : S → N) *ᵖ (TangentSpace I)) x) =
      J.toEndomorphism (u x) (v : ((u : S → N) *ᵖ (TangentSpace I)) x) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  exact (HasLocalContMDiffSubbundleFrames.subbundleComplexStructure_coe_apply _ _ _ _ x v).trans
    -- The two sides apply `J (u x)` to the same vector, read in the pullback fibre and in
    -- `TangentSpace I (u x)`, which is that fibre by the definition of the pullback bundle.
    (by rw [pullbackComplexStructure_apply]; rfl)

/-! ### The orthogonal splitting `u*TN ≃ T_u ⊕ N_u` -/

section Metric

variable [RiemannianBundle (fun y : N ↦ TangentSpace I y)]

/-- The fibrewise splitting `T_u(x) × N_u(x) ≃ T_{u x} N`, `(a, [v]) ↦ a + v^⊥`, where `v^⊥` is
the representative of the class `[v]` orthogonal to `T_u(x)`, as a linear isomorphism. -/
private def generalizedTangentProdNormalLinearEquiv (x : S) :
    (generalizedTangentSubbundle I u x ×
        (((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)) ≃ₗ[ℝ]
      TangentSpace I (u x) :=
  let K : Submodule ℝ (TangentSpace I (u x)) := generalizedTangentSpace I u x
  ((LinearEquiv.refl ℝ K).prodCongr (K.quotientEquivOfIsCompl Kᗮ K.isCompl_orthogonal)).trans
    (K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal)

omit [IsManifold 𝓘(ℂ) ∞ S] [PreconnectedSpace S] [I.Boundaryless] [IsManifold I ∞ N] in
/-- The splitting sends `(a, [v])` to `a + v^⊥`, where `v^⊥` is the orthogonal projection of `v`
onto the orthogonal complement of `T_u(x)`. -/
private theorem generalizedTangentProdNormalLinearEquiv_apply_mk (x : S)
    (a : generalizedTangentSubbundle I u x) (v : TangentSpace I (u x)) :
    generalizedTangentProdNormalLinearEquiv x
        (a, Submodule.Quotient.mk (p := generalizedTangentSpace I u x) v) =
      (generalizedTangentSpace I u x : Submodule ℝ (TangentSpace I (u x))).subtype a +
        (generalizedTangentSpace I u x : Submodule ℝ (TangentSpace I (u x)))ᗮ.starProjection v := by
  set K : Submodule ℝ (TangentSpace I (u x)) := generalizedTangentSpace I u x
  have h := K.isCompl_orthogonal
  -- The components of `v` in `K ⊕ Kᗮ` are its two orthogonal projections.
  have hv : (K.prodEquivOfIsCompl Kᗮ h).symm v =
      (⟨K.starProjection v, K.starProjection_apply_mem v⟩,
        ⟨Kᗮ.starProjection v, Kᗮ.starProjection_apply_mem v⟩) := by
    rw [LinearEquiv.symm_apply_eq, Submodule.coe_prodEquivOfIsCompl',
      K.starProjection_add_starProjection_orthogonal]
  have hq : (K.quotientEquivOfIsCompl Kᗮ h (Submodule.Quotient.mk v) : TangentSpace I (u x)) =
      Kᗮ.starProjection v := by
    rw [Submodule.quotientEquivOfIsCompl_apply_mk]
    have h2 := congrArg (fun p : K × Kᗮ ↦ (p.2 : TangentSpace I (u x))) hv
    rwa [Submodule.prodEquivOfIsCompl_symm_apply] at h2
  rw [← hq]
  -- The splitting is `(a, ν) ↦ a + q(ν)` for the isomorphism `q : u*TN ⧸ K ≃ Kᗮ`, by the
  -- definitions of `LinearEquiv.prodCongr` and `Submodule.prodEquivOfIsCompl`.
  rfl

/-- The fibrewise splitting `T_u(x) × N_u(x) ≃ T_{u x} N`, `(a, [v]) ↦ a + v^⊥`, as a continuous
linear isomorphism, for the fibre topologies of the generalized tangent and normal bundles. -/
def generalizedTangentProdNormalEquiv (x : S) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    (generalizedTangentSubbundle I u x ×
        (((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)) ≃L[ℝ]
      TangentSpace I (u x) :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  haveI : FiniteDimensional ℝ (((u : S → N) *ᵖ (TangentSpace I)) x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  -- The fibres of `N_u` are Hausdorff, being homeomorphic to the model fibre.
  haveI : T2Space (((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) :=
    (VectorBundle.continuousLinearEquivAt ℝ (Fin (finrank ℝ E - 2) → ℝ)
      (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)
        x).toHomeomorph.isEmbedding.t2Space
  (generalizedTangentProdNormalLinearEquiv x).toContinuousLinearEquiv

/-- The continuous splitting sends `(a, [v])` to `a + v^⊥`. -/
@[simp]
theorem generalizedTangentProdNormalEquiv_apply_mk (x : S)
    (a : generalizedTangentSubbundle I u x) (v : TangentSpace I (u x)) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    generalizedTangentProdNormalEquiv hJu hne x
        (a, Submodule.Quotient.mk (p := generalizedTangentSpace I u x) v) =
      (generalizedTangentSpace I u x : Submodule ℝ (TangentSpace I (u x))).subtype a +
        (generalizedTangentSpace I u x : Submodule ℝ (TangentSpace I (u x)))ᗮ.starProjection v :=
  generalizedTangentProdNormalLinearEquiv_apply_mk x a v

/-- **The splitting is complex linear** when `J` is orthogonal: it intertwines the complex
structures of `T_u` and `N_u` with `J (u x)`. -/
theorem generalizedTangentProdNormalEquiv_apply_complexStructure (x : S)
    (hJg : ∀ v w : TangentSpace I (u x),
      inner ℝ (J.toEndomorphism (u x) v) (J.toEndomorphism (u x) w) = inner ℝ v w)
    (a : generalizedTangentSubbundle I u x)
    (ν : ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    generalizedTangentProdNormalEquiv hJu hne x
        (generalizedTangentComplexStructure hJu hne x a,
          generalizedNormalComplexStructure hJu hne x ν) =
      J.toEndomorphism (u x) (generalizedTangentProdNormalEquiv hJu hne x (a, ν)) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (generalizedTangentSpace I u x) ν
  have hJJ (w : TangentSpace I (u x)) : J.toEndomorphism (u x) (J.toEndomorphism (u x) w) = -w :=
    congrArg (fun L : TangentSpace I (u x) →L[ℝ] TangentSpace I (u x) ↦ L w) (J.square_neg (u x))
  set K : Submodule ℝ (TangentSpace I (u x)) := generalizedTangentSpace I u x
  set A : Module.End ℝ (TangentSpace I (u x)) := (J.toEndomorphism (u x)).toLinearMap
  have hK : K ∈ A.invtSubmodule := (Module.End.mem_invtSubmodule A).2 fun w hw ↦
    toEndomorphism_apply_mem_generalizedTangentSpace u.contMDiff hJu hne hw
  -- `A` is orthogonal with `A ∘ A = -1`, so it also preserves `Kᗮ`: for `w ∈ Kᗮ` and `t ∈ K`,
  -- `⟪A w, t⟫ = ⟪A w, A (A (-t))⟫ = ⟪w, A (-t)⟫ = 0`.
  have hKo : Kᗮ ∈ A.invtSubmodule := (Module.End.mem_invtSubmodule A).2 fun w hw ↦ by
    refine (Submodule.mem_orthogonal' _ _).2 fun t ht ↦ ?_
    have ht' : t = A (A (-t)) := by simp [A, hJJ]
    rw [ht']
    exact (hJg w (A (-t))).trans (Submodule.inner_left_of_mem_orthogonal
      (Submodule.mem_comap.1 ((Module.End.mem_invtSubmodule A).1 hK (K.neg_mem ht))) hw)
  -- So `Kᗮ` reduces `A`, and its orthogonal projection commutes with `A`.
  have hred : Kᗮ.IsReducing A := (Kᗮ.isReducing_iff A).2 ⟨hKo, by rwa [K.orthogonal_orthogonal]⟩
  have hP := congr($(((Kᗮ.isReducing_iff_commute_starProjection A).1 hred).eq) v)
  -- `erw`: the classes are formed in the quotient of the pullback fibre at `x`, and the formula of
  -- the splitting reads them in `TangentSpace I (u x)`, which is that fibre by definition.
  erw [generalizedNormalComplexStructure_mk, generalizedTangentProdNormalEquiv_apply_mk,
    generalizedTangentProdNormalEquiv_apply_mk]
  rw [map_add]
  congr 1
  exact coe_generalizedTangentComplexStructure_apply hJu hne x a

section Continuity

variable [IsContMDiffRiemannianBundle I 0 E (fun y : N ↦ TangentSpace I y)]

include hJu hne in
/-- The orthogonal projection of `T_{u y} N` onto the orthogonal complement of the generalized
tangent space `T_u(y)` is a continuous endomorphism field along `u`. -/
theorem contMDiffAt_starProjection_orthogonal_generalizedTangentSpace (y₀ : S) :
    ContMDiffAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) (u y)
        (generalizedTangentSpace I u y : Submodule ℝ (TangentSpace I (u y)))ᗮ.starProjection)
      y₀ := by
  classical
  obtain ⟨U, hU, hy₀, X, hX, hXs⟩ := hasLocalContMDiffSubbundleFrames_iff.1
    (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne) y₀
  let v (i : Fin 2) (y : S) : TangentSpace I (u y) := X i y
  -- The frame of `T_u` is continuous along `u`.
  have hv (i : Fin 2) : ContMDiffAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, E)) 0
      (fun y ↦ TotalSpace.mk' E (u y) (v i y)) y₀ := by
    have h := ((hXs i).contMDiffAt (hU.mem_nhds hy₀))
    rw [Bundle.Pullback.contMDiffAt_iff u (u.contMDiff y₀)] at h
    exact h.2.of_le (by simp)
  have hli : LinearIndependent ℝ (fun i ↦ v i y₀) := hX.linearIndependent hy₀
  let g (i : Fin 2) (y : S) := InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ v i y) i
  -- Pin the metric structure through its regularity witness: `TangentSpace` is reducible to the
  -- model, but its metric norm need not be the model norm.
  have hmetric : IsContMDiffRiemannianBundle I 0 E (fun y : N ↦ TangentSpace I y) :=
    inferInstance
  have hg (i : Fin 2) : ContMDiffAt 𝓘(ℝ, ℂ) (I.prod 𝓘(ℝ, E)) 0
      (fun y ↦ TotalSpace.mk' E (u y) (g i y)) y₀ :=
    ContMDiffAt.gramSchmidtNormed_bundle (hmetric := hmetric) (b := u) (v := v) i
      (fun j _ ↦ hv j) (hli.linearIndepOn _)
  have hs := ContMDiffAt.sum_sectionAlong Finset.univ _ ((u.contMDiff y₀).of_le (by simp))
    (fun i _ ↦ (hg i).rankOne_bundle (hmetric := hmetric) (W := TangentSpace I)
      (targetNorm := inferInstanceAs (∀ y : N, NormedAddCommGroup (TangentSpace I y))) (hg i))
  have hid := (contMDiff_id_endomorphism (I := I) (M := N) (F₁ := E) (V := TangentSpace I)
    (n := 0) (u y₀)).comp y₀ ((u.contMDiff y₀).of_le (by simp))
  refine (hid.sub_sectionAlong hs).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hy₀] with y hy
  apply congrArg (TotalSpace.mk' (E →L[ℝ] E)
    (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) (u y))
  have hspan : Submodule.span ℝ (Set.range (fun i ↦ v i y)) =
      (generalizedTangentSpace I u y : Submodule ℝ (TangentSpace I (u y))) :=
    hX.span_eq hy
  rw [Submodule.starProjection_orthogonal,
    InnerProductSpace.starProjection_eq_sum_rankOne_gramSchmidtNormed (fun i ↦ v i y) hspan]

include hJu hne in
/-- The orthogonal representatives of the classes of the generalized normal bundle depend
continuously on the class: `[v] ↦ v^⊥` is continuous from the total space of `N_u` to `TN`, over
`u`. -/
private theorem continuous_generalizedTangentProdNormalEquiv_zero :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    Continuous fun q : TotalSpace (Fin (finrank ℝ E - 2) → ℝ)
        (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) ↦
      TotalSpace.mk' E (u q.proj)
        (generalizedTangentProdNormalEquiv hJu hne q.proj (0, q.snd)) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  -- Near `q₀`, every class is the class of a lift `σ q`, smooth in `q`.
  obtain ⟨σ, hσ, hσq⟩ := (contMDiffAt_totalSpace_generalizedNormalPrebundle_iff_exists_mk_eq
    hJu hne (f := id) (q := q₀)).1 contMDiffAt_id
  obtain ⟨hproj, hσu⟩ := (Bundle.Pullback.contMDiffAt_iff u (u.contMDiff _)).1 hσ
  -- `Pullback.lift u` reads a vector of the pullback fibre over `q` as a vector over `u q`.
  have hσu' : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E (u q.proj) (σ q)) q₀ := hσu
  have hP := (contMDiffAt_starProjection_orthogonal_generalizedTangentSpace hJu hne q₀.proj).comp
    q₀ (hproj.of_le (by simp))
  -- The representative of the class of `σ q` is the orthogonal projection of `σ q`.
  refine (hP.clm_bundle_apply (hσu'.of_le (by simp))).continuousAt.congr ?_
  filter_upwards [hσq] with q hq
  apply congrArg (TotalSpace.mk' E (u q.proj))
  set K : Submodule ℝ (TangentSpace I (u q.proj)) := generalizedTangentSpace I u q.proj
  calc Kᗮ.starProjection (σ q)
      _ = K.subtype 0 + Kᗮ.starProjection (σ q) := by rw [map_zero, zero_add]
      _ = generalizedTangentProdNormalEquiv hJu hne q.proj (0, Submodule.Quotient.mk (σ q)) :=
          (generalizedTangentProdNormalEquiv_apply_mk hJu hne q.proj 0 (σ q)).symm
      _ = generalizedTangentProdNormalEquiv hJu hne q.proj (0, q.snd) :=
          congrArg (fun ν ↦ generalizedTangentProdNormalEquiv hJu hne q.proj (0, ν)) hq

include hJu hne in
/-- **The splitting `T_u ⊕ N_u ≃ u*TN` is continuous on total spaces**, over `u`, for a continuous
metric on `TN`. -/
theorem continuous_generalizedTangentProdNormalEquiv :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    Continuous fun p : TotalSpace ((Fin 2 → ℝ) × (Fin (finrank ℝ E - 2) → ℝ))
        ((fun x ↦ generalizedTangentSubbundle I u x) ×ᵇ
          (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)) ↦
      TotalSpace.mk' E (u p.proj) (generalizedTangentProdNormalEquiv hJu hne p.proj p.snd) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  have hd := (FiberBundle.Prod.isInducing_diag (Fin 2 → ℝ)
    (fun x ↦ generalizedTangentSubbundle I u x) (Fin (finrank ℝ E - 2) → ℝ)
    (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)).continuous
  -- The `T_u`-component, read in `TN` over `u`.
  have h₁ : Continuous fun p : TotalSpace ((Fin 2 → ℝ) × (Fin (finrank ℝ E - 2) → ℝ))
      ((fun x ↦ generalizedTangentSubbundle I u x) ×ᵇ
        (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)) ↦
      TotalSpace.mk' E (u p.proj)
        ((generalizedTangentSpace I u p.proj : Submodule ℝ (TangentSpace I (u p.proj))).subtype
          p.snd.1) :=
    (Pullback.continuous_lift E (TangentSpace I) u).comp
      ((isEmbedding_totalSpace_subbundle E (Fin 2 → ℝ) (generalizedTangentSubbundle I u)
        ).continuous.comp (continuous_fst.comp hd))
  have h₂ := (continuous_generalizedTangentProdNormalEquiv_zero hJu hne).comp
    (continuous_snd.comp hd)
  refine (h₁.add_totalSpace ℝ h₂).congr fun p ↦ ?_
  apply congrArg (TotalSpace.mk' E (u p.proj))
  -- `e (a, ν) = e (a, 0) + e (0, ν)` and `e (a, 0) = a`.
  have h := map_add (generalizedTangentProdNormalEquiv hJu hne p.proj) (p.snd.1, 0) (0, p.snd.2)
  have ha := generalizedTangentProdNormalEquiv_apply_mk hJu hne p.proj p.snd.1 0
  rw [map_zero, add_zero] at ha
  have hp : ((p.snd.1, 0) + (0, p.snd.2) : generalizedTangentSubbundle I u p.proj ×
      (((u : S → N) *ᵖ (TangentSpace I)) p.proj ⧸ generalizedTangentSpace I u p.proj)) = p.snd :=
    Prod.ext (add_zero _) (zero_add _)
  rw [hp] at h
  rw [h, ← ha]
  rfl

end Continuity

end Metric

end Splitting

/-! ### First Chern classes -/

section FirstChernClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- The generalized tangent bundle is a complex line bundle, read with model fibre `ℂ`. -/
local instance : Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- **The first Chern class of `T_u ⊕ N_u`.** For a nonconstant smooth pseudoholomorphic curve
`u : S → N` on a connected Riemann surface, into a Hausdorff σ-compact almost complex manifold,
the restricted tangent bundle splits as `u^* (TN, J) ≃ (T_u, J) ⊕ (N_u, J_N)`, so
`c₁((T_u, J) ⊕ (N_u, J_N)) = u^* c₁(TN, J)` in `H²(S; ℤ)`, for any complex model fibres. -/
theorem firstChernClass_prod_generalizedNormal_eq_singularCohomologyMap :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    firstChernClass (ℂ × G) ((generalizedTangentComplexStructure hJu hne).Fiber ×ᵇ
        (generalizedNormalComplexStructure hJu hne).Fiber) =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨u, u.contMDiff.continuous⟩) 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  -- An auxiliary metric on `TN` for which `J` is orthogonal gives the complex splitting.
  obtain ⟨g, hg⟩ := J.exists_contMDiffRiemannianMetric_compatible (n := 0)
  let : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have := instIsContMDiffRiemannianBundle g
  exact firstChernClass_eq_singularCohomologyMap_of_fiberwise
    ((generalizedTangentComplexStructure hJu hne).continuous_prodFiberEquivOfIntertwines
      (generalizedNormalComplexStructure hJu hne) (J.toContMDiff ⊤).toContinuousComplexStructure
      (generalizedTangentProdNormalEquiv hJu hne)
      (fun x a ν ↦ (generalizedTangentProdNormalEquiv_apply_complexStructure hJu hne x (hg (u x))
        a ν).trans (by rw [toContMDiff_toContinuousComplexStructure_apply]))
      ℂ G G' (continuous_generalizedTangentProdNormalEquiv hJu hne))

/-- **Tangent and normal first Chern classes of a pseudoholomorphic curve with critical points.**
For a nonconstant smooth pseudoholomorphic curve `u : S → N` on a connected Riemann surface, into a
Hausdorff σ-compact almost complex manifold, `c₁(T_u, J) + c₁(N_u, J_N) = u^* c₁(TN, J)` in
`H²(S; ℤ)`. -/
theorem firstChernClass_add_firstChernClass_generalizedNormal_eq_singularCohomologyMap :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    firstChernClass ℂ (generalizedTangentComplexStructure hJu hne).Fiber +
        firstChernClass G (generalizedNormalComplexStructure hJu hne).Fiber =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨u, u.contMDiff.continuous⟩) 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  rw [← firstChernClass_prod_generalizedNormal_eq_singularCohomologyMap hJu hne G G',
    firstChernClass_prod_eq_add]

omit [T2Space N] [SigmaCompactSpace N] in
/-- The complex orientation of the complex line bundle `(T_u, J)` is the complex orientation of
the generalized tangent bundle. -/
theorem orientation_generalizedTangentComplexStructure :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    (generalizedTangentComplexStructure hJu hne).orientation (by simp) =
      generalizedTangentOrientation hJu hne := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  refine VectorBundleOrientation.ext fun x ↦ ?_
  rw [Bundle.ContinuousComplexStructure.orientation_apply, generalizedTangentOrientation_apply,
    generalizedTangentFiberOrientation_def]
  -- Both are the complex orientations of the restriction of `J (u x)` to `T_u(x)`.
  congr 1
  ext v
  rw [Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply]
  exact (coe_generalizedTangentComplexStructure_apply hJu hne x v).trans
    (coe_generalizedTangentAlmostComplexStructure_apply hJu hne x v).symm

variable [T2Space S] [CompactSpace S]

/-- **The adjunction identity of a pseudoholomorphic curve with critical points.** For a
nonconstant smooth pseudoholomorphic curve `u : S → N` on a compact connected Riemann surface, into
a Hausdorff σ-compact almost complex manifold, the first Chern class of `(TN, J)` evaluates on
`u_*[S]` to the Euler characteristic of `S`, plus the total order `Z(du)` of the critical points of
`u`, plus the first Chern number of the generalized normal bundle:
`⟨c₁(TN, J), u_*[S]⟩ = χ(S) + Z(du) + ⟨c₁(N_u, J_N), [S]⟩`. -/
theorem evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_normal :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down =
      eulerChar S + totalCriticalPointOrder I u +
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass G (generalizedNormalComplexStructure hJu hne).Fiber)).down := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  rw [← HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap,
    ← firstChernClass_add_firstChernClass_generalizedNormal_eq_singularCohomologyMap hJu hne G G',
    map_add, ULift.add_down,
    (generalizedTangentComplexStructure hJu hne).firstChernClass_fiber_eq_eulerClass ℂ (by simp),
    orientation_generalizedTangentComplexStructure hJu hne,
    evalFundamentalClass_eulerClass_generalizedTangentOrientation hJu hne]

end FirstChernClass

end TauCeti
