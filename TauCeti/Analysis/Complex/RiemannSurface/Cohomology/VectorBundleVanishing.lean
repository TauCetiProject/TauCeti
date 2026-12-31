/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.PointTwist
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Divisor
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.TensorProduct
public import TauCeti.Topology.Sheaves.Cech.DisjointUnion
import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Order
import TauCeti.AlgebraicGeometry.WeilDivisor.Sigma
import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.FiniteDimensional
import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.LineBundleVanishing
import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Codiscrete
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
import TauCeti.Topology.VectorBundle.TensorProduct.Line

/-!
# Vanishing of first cohomology for high twists of a vector bundle

Let `V` be a holomorphic vector bundle of finite rank on a compact Riemann surface `X`. This file
shows that twisting `V` by a high multiple of an effective divisor of positive degree kills the
first Čech cohomology of its sheaf of holomorphic sections.

* On a connected surface, `H¹(V((n + 1) p)) = 0` for every point `p` and all large `n`.
* On a connected surface, `H¹(V ⊗ 𝒪(d)) = 0` for every effective divisor `d` in which a fixed point
  `p` has large multiplicity, and so `H¹(V ⊗ 𝒪(nD)) = 0` for every effective `D ≠ 0` and all
  large `n`.
* On a disjoint union of compact connected surfaces, with a bundle whose rank may differ from one
  component to another, `H¹(V ⊗ 𝒪(nD)) = 0` for every effective `D` with positive degree on every
  component and all large `n`.

An effective divisor is given by a list `d` of points, and its line bundle `𝒪(d)` is
`TauCeti.divisorCore` of the points of `d` with positive sign. The bounds do not depend on the order
in which a list presents its divisor. The fibres of `V ⊗ 𝒪(d)` carry their module topology.

The argument does not use Serre duality. The dimensions `h¹(V(n p))` decrease, hence stabilize, and
then the global sections of a twist `W = V(m p)` take every value at `p`. Sections whose values at
`p` form a basis give a holomorphic map from a trivial bundle to `W` which is an isomorphism off
isolated points, and stays one after further twists. Such a map is onto on `H¹`, and `H¹` of a high
twist of a trivial bundle vanishes by the case of line bundles. The comparison of `V((n + 1) p)`
with `V ⊗ 𝒪(d)` is another map of this kind.

## Main results

All names are in the namespace `TauCeti.RiemannSurface`.

* `eventually_subsingleton_holomorphicSectionCechCohomology_one_iteratedPointTwist_of_finite`:
  vanishing for high multiples of a point.
* `eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_of_le_count`: vanishing for
  the effective divisors in which a given point has large multiplicity.
* `eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_divisorCore`: vanishing for
  high multiples of a nonzero effective divisor.
* `eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_divisorCore_sigma` and
  `eventually_isZero_cechCohomology_one_tensor_divisorCore_sigma`: vanishing on a disjoint union of
  surfaces, on each component and for a sheaf on the union.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16 and §29.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Filter Module Opposite TopologicalSpace
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.RiemannSurface

open holomorphicSectionCechCohomology holomorphicSectionSheaf

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {V' : X → Type} [TopologicalSpace (TotalSpace F' V')] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [∀ x, AddCommGroup (V' x)] [∀ x, Module ℂ (V' x)] [VectorBundle ℂ F' V']
  {F'' : Type} [NormedAddCommGroup F''] [NormedSpace ℂ F'']
  {V'' : X → Type} [TopologicalSpace (TotalSpace F'' V'')] [∀ x, TopologicalSpace (V'' x)]
  [FiberBundle F'' V''] [∀ x, AddCommGroup (V'' x)] [∀ x, Module ℂ (V'' x)]
  [VectorBundle ℂ F'' V'']

/-! ### Bundle maps which are isomorphisms off isolated points -/

variable (F V F' V') in
/-- There is a holomorphic bundle map `V → V'` which is an isomorphism on the fibres off a set of
isolated points. -/
private def ExistsCodiscreteIso : Prop :=
  ∃ e : ∀ z, V z →L[ℂ] V' z,
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, F)) (𝓘(ℂ).prod 𝓘(ℂ, F')) ω
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (e p.proj p.snd)) ∧
    {z | (e z).IsInvertible} ∈ codiscrete X

omit [VectorBundle ℂ F V] [VectorBundle ℂ F' V'] in
private theorem existsCodiscreteIso_of_equiv (e : ∀ z, V z ≃L[ℂ] V' z)
    (he : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, F)) (𝓘(ℂ).prod 𝓘(ℂ, F')) ω
      fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (e p.proj p.snd)) :
    ExistsCodiscreteIso F V F' V' :=
  ⟨fun z ↦ e z, he, univ_mem' fun _ ↦ ContinuousLinearMap.isInvertible_equiv⟩

omit [VectorBundle ℂ F V] [VectorBundle ℂ F' V'] [VectorBundle ℂ F'' V''] in
private theorem ExistsCodiscreteIso.trans (h : ExistsCodiscreteIso F V F' V')
    (h' : ExistsCodiscreteIso F' V' F'' V'') : ExistsCodiscreteIso F V F'' V'' := by
  obtain ⟨e, he, hs⟩ := h
  obtain ⟨e', he', hs'⟩ := h'
  exact ⟨fun z ↦ e' z ∘L e z, he'.comp he, by filter_upwards [hs, hs'] with z h h' using h'.comp h⟩

private theorem ExistsCodiscreteIso.pointTwist [FiniteDimensional ℂ F]
    (h : ExistsCodiscreteIso F V F' V') (p : X) :
    ExistsCodiscreteIso F (pointTwistCore F V p).Fiber F' (pointTwistCore F' V' p).Fiber := by
  obtain ⟨e, he, hs⟩ := h
  exact ⟨signedPointTwistHom F F' p true e, contMDiff_signedPointTwistHom p true he,
    by simpa only [isInvertible_signedPointTwistHom_iff] using hs⟩

private theorem ExistsCodiscreteIso.iteratedPointTwist [FiniteDimensional ℂ F]
    (h : ExistsCodiscreteIso F V F' V') (p : X) (n : ℕ) :
    ExistsCodiscreteIso F (iteratedPointTwistCore F V p n).Fiber
      F' (iteratedPointTwistCore F' V' p n).Fiber := by
  induction n with
  | zero =>
    rw [iteratedPointTwistCore_zero, iteratedPointTwistCore_zero]
    exact h.pointTwist p
  | succ n ih =>
    rw [iteratedPointTwistCore_succ, iteratedPointTwistCore_succ]
    exact ih.pointTwist p

private theorem ExistsCodiscreteIso.subsingleton [FiniteDimensional ℂ F]
    (h : ExistsCodiscreteIso F V F' V')
    (hV : Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)) :
    Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) F' V' 1) := by
  obtain ⟨e, he, hs⟩ := h
  exact (map_homOfLinearMap_one_surjective e he hs).subsingleton

private theorem existsCodiscreteIso_pointTwist [IsManifold 𝓘(ℂ) ω X] (p : X) :
    ExistsCodiscreteIso F V F (pointTwistCore F V p).Fiber :=
  have : T1Space X := ChartedSpace.t1Space ℂ X
  ⟨pointTwistMul F V p, contMDiff_pointTwistMul p,
    mem_of_superset (Set.finite_singleton p).compl_mem_codiscrete fun _ hz ↦
      isInvertible_pointTwistMul_of_ne (F := F) hz⟩

/-- If the global holomorphic sections of `V` take every value at one point, those with values in a
basis there form a map from the trivial bundle which is an isomorphism off isolated points. -/
private theorem existsCodiscreteIso_trivial [FiniteDimensional ℂ F] [PreconnectedSpace X]
    {p : X} (h : Function.Surjective (sectionEval 𝓘(ℂ) F V ⊤ p (Opens.mem_top p))) :
    ExistsCodiscreteIso F (Trivial X F) F V := by
  have (z : X) := VectorBundle.isTopologicalAddGroup ℂ F V z
  have (z : X) := VectorBundle.continuousSMul ℂ F V z
  have := FiniteDimensional.completeSpace ℂ F
  let L := (trivializationAt F V p).continuousLinearEquivAt ℂ p
    (mem_baseSet_trivializationAt F V p)
  let b := finBasis ℂ F
  choose s hs using fun i ↦ h (L.symm (b i))
  let e (z : X) : Trivial X F z →L[ℂ] V z := ∑ i,
    (LinearMap.toContinuousLinearMap (b.coord i) : F →L[ℂ] ℂ).smulRight (s i ⟨z, Opens.mem_top z⟩)
  have he : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, F)) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω
      fun v : TotalSpace F (Trivial X F) ↦ TotalSpace.mk' F v.proj (e v.proj v.snd) := by
    refine (contMDiff_hom_bundle_iff e).1 (.sum_section fun i _ z ↦ ?_)
    have hσ : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω
        (fun z ↦ TotalSpace.mk' F z (s i ⟨z, Opens.mem_top z⟩)) z :=
      (contMDiffAt_subtype_iff (U := (⊤ : Opens X)) (x := ⟨z, Opens.mem_top z⟩)).1
        (holomorphicSectionSheaf.contMDiff (s i) _)
    exact (contMDiff_const_trivialHom _ z).clm_bundle_smulRight hσ
  refine ⟨e, he, isInvertible_mem_codiscrete he (x₀ := p) ⟨L.symm, ?_⟩⟩
  refine ContinuousLinearMap.coe_injective (b.ext fun j ↦ ?_)
  have h (i) : s i ⟨p, Opens.mem_top p⟩ = L.symm (b i) :=
    (sectionEval_apply ⊤ p _ _).symm.trans (hs i)
  simp [e, h, Finsupp.single_apply]

/-! ### Twists of the trivial bundle -/

variable (F V F' V') in
/-- The identity of `V` is a sum of holomorphic bundle maps which factor through `V'`. -/
private def IsSummand (ι : Type) [Fintype ι] : Prop :=
  ∃ (a : ι → ∀ z, V z →L[ℂ] V' z) (b : ι → ∀ z, V' z →L[ℂ] V z),
    (∀ i, ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, F)) (𝓘(ℂ).prod 𝓘(ℂ, F')) ω
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (a i p.proj p.snd))) ∧
    (∀ i, ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, F')) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω
      (fun p : TotalSpace F' V' ↦ TotalSpace.mk' F p.proj (b i p.proj p.snd))) ∧
    ∀ z v, ∑ i, b i z (a i z v) = v

variable {ι : Type} [Fintype ι]

private theorem IsSummand.pointTwist [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']
    (h : IsSummand F V F' V' ι) (p : X) :
    IsSummand F (pointTwistCore F V p).Fiber F' (pointTwistCore F' V' p).Fiber ι := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have (z : X) := VectorBundle.isTopologicalAddGroup ℂ F V z
  refine ⟨fun i ↦ signedPointTwistHom F F' p true (a i),
    fun i ↦ signedPointTwistHom F' F p true (b i),
    fun i ↦ contMDiff_signedPointTwistHom p true (ha i),
    fun i ↦ contMDiff_signedPointTwistHom p true (hb i), fun z v ↦ ?_⟩
  have h : (fun z ↦ ∑ i, b i z ∘L a i z) = fun z ↦ ContinuousLinearMap.id ℂ (V z) :=
    funext fun z ↦ ContinuousLinearMap.ext fun v ↦ by simp [_root_.sum_apply, hab]
  have h' := signedPointTwistHom_sum (F := F) (F' := F) p true Finset.univ
    (fun i z ↦ b i z ∘L a i z) z
  rw [h, signedPointTwistHom_id] at h'
  simp only [signedPointTwistHom_comp (F := F) (F' := F') (F'' := F)] at h'
  exact ((congrArg (fun f : _ →L[ℂ] _ ↦ f v) h').trans (_root_.sum_apply _ _ _)).symm

private theorem IsSummand.iteratedPointTwist [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']
    (h : IsSummand F V F' V' ι) (p : X) (n : ℕ) :
    IsSummand F (iteratedPointTwistCore F V p n).Fiber
      F' (iteratedPointTwistCore F' V' p n).Fiber ι := by
  induction n with
  | zero =>
    rw [iteratedPointTwistCore_zero, iteratedPointTwistCore_zero]
    exact h.pointTwist p
  | succ n ih =>
    rw [iteratedPointTwistCore_succ, iteratedPointTwistCore_succ]
    exact ih.pointTwist p

private theorem IsSummand.subsingleton (h : IsSummand F V F' V' ι) {n : ℕ}
    (hV' : Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) F' V' n)) :
    Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) F V n) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have h : ∑ i, homOfLinearMap (I := 𝓘(ℂ)) (fun z ↦ (a i z : V z →ₗ[ℂ] V' z)) (ha i) ≫
      homOfLinearMap (I := 𝓘(ℂ)) (fun z ↦ (b i z : V' z →ₗ[ℂ] V z)) (hb i) =
        𝟙 (holomorphicSectionSheaf 𝓘(ℂ) F V) :=
    hom_ext fun U s x ↦ by simpa [comp_hom_app_apply] using hab x (s x)
  rw [← ModuleCat.isZero_iff_subsingleton] at hV' ⊢
  exact (sheafToPresheaf _ _ ⋙ Topology.cechCohomology (TopCat.of X)
    (ModuleCat.{0} ℂ) n).isZero_obj_of_sum_comp_eq_id h hV'

private theorem isSummand_trivial [FiniteDimensional ℂ F] (b : Basis ι ℂ F) :
    IsSummand F (Trivial X F) ℂ (Trivial X ℂ) ι :=
  ⟨fun i _ ↦ (LinearMap.toContinuousLinearMap (b.coord i) : F →L[ℂ] ℂ),
    fun i _ ↦ (ContinuousLinearMap.toSpanSingleton ℂ (b i) : ℂ →L[ℂ] F),
    fun i ↦ Trivial.contMDiff_totalSpace_map
      (LinearMap.toContinuousLinearMap (b.coord i) : F →L[ℂ] ℂ),
    fun i ↦ Trivial.contMDiff_totalSpace_map
      (ContinuousLinearMap.toSpanSingleton ℂ (b i) : ℂ →L[ℂ] F),
    fun _ v ↦ b.sum_repr v⟩

/-! ### Comparison with the tensor product by the line bundle of a divisor -/

local notation "PF" => ProjectiveTensor ℂ F ℂ
local notation "Tens" => fun (d : List X) (z : X) ↦
  V z ⊗[ℂ] VectorBundleCore.Fiber (divisorCore (d.map fun y ↦ (y, true))) z

section Divisor

variable [FiniteDimensional ℂ F]

private theorem existsCodiscreteIso_tensor_nil [∀ z, TopologicalSpace (Tens [] z)]
    [∀ z, IsModuleTopology ℂ (Tens [] z)] : ExistsCodiscreteIso F V PF (Tens []) := by
  have (z : X) := VectorBundle.isTopologicalAddGroup ℂ F V z
  have (z : X) := VectorBundle.continuousSMul ℂ F V z
  -- the constant section `1` of `𝒪(0)`, whose fibres are `ℂ`
  let σ (z : X) : (divisorCore []).Fiber z := (1 : ℂ)
  have hσ : ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω fun z ↦ TotalSpace.mk' ℂ z (σ z) := fun z ↦
    (Bundle.contMDiffAt_section_iff z).2 <| contMDiffAt_const.congr_of_eventuallyEq <|
      .of_forall fun y ↦ divisorCore_nil_trivializationAt_snd z ⟨y, σ y⟩
  refine existsCodiscreteIso_of_equiv (V' := Tens []) (bundleTensorEquivOfNeZero F
    (L := (divisorCore (([] : List X).map fun y ↦ (y, true))).Fiber) (finrank_self ℂ) (s := σ)
    fun _ ↦ one_ne_zero (α := ℂ)) ?_
  exact (ContMDiff.tmul_section (E₂ := (divisorCore (([] : List X).map fun y ↦ (y, true))).Fiber)
    (b := TotalSpace.proj) (v := TotalSpace.snd) contMDiff_id
    (hσ.comp (contMDiff_proj (F := F) V))).congr fun p ↦
      congrArg (TotalSpace.mk' PF p.proj) (bundleTensorEquivOfNeZero_apply _ _ _ _)

/-- The comparison `(V ⊗ L)(q) ≅ V ⊗ L(q)`. The coordinate core `D` of `L(q)` is a variable, so that
the lemma applies to `𝒪(q :: d)`, which is only propositionally the twist of `𝒪(d)`. -/
private theorem existsCodiscreteIso_tensor_pointTwist {L : X → Type}
    [TopologicalSpace (TotalSpace ℂ L)] [∀ z, TopologicalSpace (L z)] [FiberBundle ℂ L]
    [∀ z, AddCommGroup (L z)] [∀ z, Module ℂ (L z)] [VectorBundle ℂ ℂ L]
    [∀ z, TopologicalSpace (V z ⊗[ℂ] L z)] [∀ z, IsModuleTopology ℂ (V z ⊗[ℂ] L z)]
    {q : X} {D : VectorBundleCore ℂ X ℂ (X × Bool)} (hD : D = pointTwistCore ℂ L q)
    [∀ z, TopologicalSpace (V z ⊗[ℂ] D.Fiber z)]
    [∀ z, IsModuleTopology ℂ (V z ⊗[ℂ] D.Fiber z)] :
    ExistsCodiscreteIso PF (pointTwistCore PF (fun z ↦ V z ⊗[ℂ] L z) q).Fiber
      PF (fun z ↦ V z ⊗[ℂ] D.Fiber z) := by
  subst hD
  -- the fibres of a point twist are the model fibre
  have (z : X) : IsModuleTopology ℂ ((pointTwistCore PF (fun z ↦ V z ⊗[ℂ] L z) q).Fiber z) :=
    isModuleTopologyOfFiniteDimensional (E := PF)
  exact existsCodiscreteIso_of_equiv (fun z ↦
    (tensorSignedPointTwistEquiv F V ℂ L q true z).toContinuousLinearEquivOfIsModuleTopology)
    ((tensorSignedPointTwistDiffeomorph F V ℂ L q true).contMDiff.congr fun p ↦ by simp)

variable [IsManifold 𝓘(ℂ) ω X]

/-- There is a holomorphic bundle map `V → V ⊗ 𝒪(d)`, multiplication by the canonical section of
`𝒪(d)`, which is an isomorphism off isolated points. -/
private theorem existsCodiscreteIso_tensor : ∀ (d : List X) [∀ z, TopologicalSpace (Tens d z)]
    [∀ z, IsModuleTopology ℂ (Tens d z)], ExistsCodiscreteIso F V PF (Tens d)
  | [], _, _ => existsCodiscreteIso_tensor_nil
  | q :: d, _, _ =>
    let (z : X) : TopologicalSpace (Tens d z) := moduleTopology ℂ _
    have (z : X) : IsModuleTopology ℂ (Tens d z) := ⟨rfl⟩
    ((existsCodiscreteIso_tensor d).trans (existsCodiscreteIso_pointTwist q)).trans
      (existsCodiscreteIso_tensor_pointTwist
        (D := divisorCore ((q :: d).map fun y ↦ (y, true))) (divisorCore_cons q true _))

/-- If `p` occurs at least `n + 1` times in `d`, there is a holomorphic bundle map from
`V((n + 1) p)` to `V ⊗ 𝒪(d)` which is an isomorphism off isolated points. -/
private theorem existsCodiscreteIso_iteratedPointTwist_tensor [DecidableEq X] {p : X} :
    ∀ {n : ℕ} (d : List X), n + 1 ≤ d.count p → ∀ [∀ z, TopologicalSpace (Tens d z)]
      [∀ z, IsModuleTopology ℂ (Tens d z)],
      ExistsCodiscreteIso F (iteratedPointTwistCore F V p n).Fiber PF (Tens d)
  | n, [], hn, _, _ => by simp at hn
  | n, q :: d, hn, _, _ => by
    let (z : X) : TopologicalSpace (Tens d z) := moduleTopology ℂ _
    have (z : X) : IsModuleTopology ℂ (Tens d z) := ⟨rfl⟩
    refine .trans ?_ (existsCodiscreteIso_tensor_pointTwist
      (D := divisorCore ((q :: d).map fun y ↦ (y, true))) (divisorCore_cons q true _))
    obtain rfl | hqp := eq_or_ne q p
    · rw [List.count_cons_self] at hn
      cases n with
      | zero =>
        rw [iteratedPointTwistCore_zero]
        exact (existsCodiscreteIso_tensor d).pointTwist q
      | succ n =>
        rw [iteratedPointTwistCore_succ]
        exact (existsCodiscreteIso_iteratedPointTwist_tensor d
          (Nat.le_of_succ_le_succ hn)).pointTwist q
    · rw [List.count_cons_of_ne hqp] at hn
      exact (existsCodiscreteIso_iteratedPointTwist_tensor d hn).trans
        (existsCodiscreteIso_pointTwist q)

end Divisor

/-! ### Vanishing -/

section Vanishing

variable [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [FiniteDimensional ℂ F]
  [ContMDiffVectorBundle ω F V 𝓘(ℂ)]

local instance : IsManifold 𝓘(ℂ) ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance

variable [PreconnectedSpace X]

variable (F V) in
/-- **Vanishing for high multiples of a point.** Let `V` be a holomorphic vector bundle of finite
rank on a compact connected Riemann surface. Then `H¹(V((n + 1) p)) = 0` for all large `n`. -/
theorem eventually_subsingleton_holomorphicSectionCechCohomology_one_iteratedPointTwist_of_finite
    (p : X) : ∀ᶠ n in atTop, Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) F
      (iteratedPointTwistCore F V p n).Fiber 1) := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨m, hm⟩ := (eventually_sectionEval_iteratedPointTwist_surjective F V p).exists
  obtain ⟨k, hk⟩ := eventually_atTop.1
    (eventually_subsingleton_holomorphicSectionCechCohomology_one_iteratedPointTwist (Trivial X ℂ))
  refine eventually_atTop.2 ⟨m + 1 + k + 1, fun n hn ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := ((existsCodiscreteIso_trivial hm).iteratedPointTwist p (k + j)).subsingleton
    (((isSummand_trivial (finBasis ℂ F)).iteratedPointTwist p (k + j)).subsingleton
      (hk (k + j) (k.le_add_right j) p))
  rwa [iteratedPointTwistCore_iteratedPointTwistCore,
    show m + 1 + (k + j) + 1 = m + 1 + k + 1 + j by omega] at h

variable (F V) in
/-- **Vanishing for divisors with a point of high multiplicity.** Let `V` be a holomorphic vector
bundle of finite rank on a compact connected Riemann surface, and `p` a point. For all large `n`,
`H¹(V ⊗ 𝒪(d)) = 0` for every effective divisor `d` in which `p` has multiplicity at least `n`. -/
theorem eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_of_le_count
    [DecidableEq X] (p : X) :
    ∀ᶠ n in atTop, ∀ d : List X, n ≤ d.count p → ∀ [∀ z, TopologicalSpace (Tens d z)]
      [∀ z, IsModuleTopology ℂ (Tens d z)],
      Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) PF (Tens d) 1) := by
  obtain ⟨m, hm⟩ :=
    (eventually_subsingleton_holomorphicSectionCechCohomology_one_iteratedPointTwist_of_finite
      F V p).exists
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn d hd _ _
  exact (existsCodiscreteIso_iteratedPointTwist_tensor d (hn.trans hd)).subsingleton hm

variable (F V) in
/-- **Vanishing for high multiples of an effective divisor.** Let `V` be a holomorphic vector bundle
of finite rank on a compact connected Riemann surface, and `D` a nonzero effective divisor. Then
`H¹(V ⊗ 𝒪(nD)) = 0` for all large `n`, for every list of points presenting `nD`. -/
theorem eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_divisorCore
    {D : Multiset X} (hD : D ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ d : List X, (↑d : Multiset X) = n • D →
      ∀ [∀ z, TopologicalSpace (Tens d z)] [∀ z, IsModuleTopology ℂ (Tens d z)],
      Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) PF (Tens d) 1) := by
  classical
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hD
  filter_upwards
    [eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_of_le_count F V p]
    with n hn d hd
  refine hn d ?_
  rw [← Multiset.coe_count, hd, Multiset.count_nsmul]
  exact Nat.le_mul_of_pos_right n (Multiset.count_pos.2 hp)

end Vanishing

/-! ### Disconnected surfaces -/

section Sigma

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.WeilDivisor TauCeti.Topology
open _root_.Topology (IsOpenEmbedding)

variable {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  [∀ i, IsManifold 𝓘(ℂ) 1 (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, PreconnectedSpace (X i)] [∀ i, DecidableEq (X i)]
  (F : ι → Type) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  [∀ i, FiniteDimensional ℂ (F i)] (E : ∀ i, X i → Type)
  [∀ i, TopologicalSpace (TotalSpace (F i) (E i))] [∀ i z, TopologicalSpace (E i z)]
  [∀ i, FiberBundle (F i) (E i)] [∀ i z, AddCommGroup (E i z)] [∀ i z, Module ℂ (E i z)]
  [∀ i, VectorBundle ℂ (F i) (E i)] [∀ i, ContMDiffVectorBundle ω (F i) (E i) 𝓘(ℂ)]
  {D : WeilDivisor (Σ i, X i)}

/-- **Vanishing of high twists on a disconnected surface.** Let `E i` be a holomorphic vector
bundle of finite rank on a compact connected Riemann surface `X i`, for each `i`, and let `D` be a
divisor on the disjoint union of the `X i` which has positive degree on each of them. The ranks may
vary. Then for all large `n` and every family of lists of points presenting `nD`, the first
cohomology of `E i ⊗ 𝒪(nD)` vanishes on every component. Such lists exist for `n > 0` only if `D` is
effective, and the index type is finite because `D` has finite support. -/
theorem eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_divisorCore_sigma
    (hpos : ∀ i, 0 < WeilDivisor.degree
      (WeilDivisor.pullback (f := Sigma.mk i) sigma_mk_injective D)) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ∀ i, List (X i),
      (∀ i z, ((d i).count z : ℤ) = WeilDivisor.coeff (n • D) ⟨i, z⟩) →
      ∀ [∀ i z, TopologicalSpace (E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, true))).Fiber z)]
        [∀ i z, IsModuleTopology ℂ
          (E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, true))).Fiber z)] (i : ι),
        Subsingleton (holomorphicSectionCechCohomology 𝓘(ℂ) (ProjectiveTensor ℂ (F i) ℂ)
          (fun z ↦ E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, true))).Fiber z) 1) := by
  have hne (i : ι) : pullback (f := Sigma.mk i) sigma_mk_injective D ≠ 0 :=
    ne_zero_of_map (hpos i).ne'
  have : Finite ι := finite_index_of_pullback_sigmaMk_ne_zero (D := D) hne
  have hp (i : ι) : ∃ p : X i, 0 < coeff (pullback (f := Sigma.mk i) sigma_mk_injective D) p := by
    by_contra! h
    exact (hpos i).not_ge ((degree_le_of_le (E := 0) h).trans_eq (map_zero _))
  simp only [coeff_pullback] at hp
  choose p hp using hp
  filter_upwards [eventually_all.2 fun i ↦
    eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_of_le_count
      (F i) (E i) (p i)]
    with n hn d hd _ _ i
  refine hn i (d i) ?_
  rw [← Int.ofNat_le, hd, coeff_nsmul]
  exact le_mul_of_one_le_right (Int.natCast_nonneg n) (hp i)

/-- **Vanishing of high twists for a sheaf on a disconnected surface.** In the situation of
`eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_divisorCore_sigma`, let `𝓕` be
a sheaf on the disjoint union whose restriction to each component `X i` is the sheaf of holomorphic
sections of `E i ⊗ 𝒪(nD)`. Then `H¹(𝓕) = 0`. The sheaf is given through its restrictions because
a vector bundle on the union would have the same model fibre on every component. -/
theorem eventually_isZero_cechCohomology_one_tensor_divisorCore_sigma
    (hpos : ∀ i, 0 < WeilDivisor.degree
      (WeilDivisor.pullback (f := Sigma.mk i) sigma_mk_injective D)) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ∀ i, List (X i),
      (∀ i z, ((d i).count z : ℤ) = WeilDivisor.coeff (n • D) ⟨i, z⟩) →
      ∀ [∀ i z, TopologicalSpace (E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, true))).Fiber z)]
        [∀ i z, IsModuleTopology ℂ
          (E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, true))).Fiber z)]
        (𝓕 : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of (Σ i, X i)))
        (_ : ∀ i, (IsOpenEmbedding.functor (f := TopCat.ofHom
          ⟨(Sigma.mk i : X i → Σ i, X i), continuous_sigmaMk⟩) IsOpenEmbedding.sigmaMk).op ⋙ 𝓕.obj ≅
            (holomorphicSectionSheaf 𝓘(ℂ) (ProjectiveTensor ℂ (F i) ℂ)
              fun z ↦ E i z ⊗[ℂ] (divisorCore ((d i).map fun y ↦ (y, true))).Fiber z).obj),
        IsZero ((cechCohomology (TopCat.of (Σ i, X i)) (ModuleCat.{0} ℂ) 1).obj 𝓕.obj) := by
  filter_upwards
    [eventually_subsingleton_holomorphicSectionCechCohomology_one_tensor_divisorCore_sigma F E hpos]
    with n hn d hd _ _ 𝓕 e
  exact isZero_cechCohomology_one_sigma 𝓕 fun i ↦ (ModuleCat.isZero_iff_subsingleton.2
    (hn d hd i)).of_iso ((cechCohomology (TopCat.of (X i)) (ModuleCat.{0} ℂ) 1).mapIso (e i))

end Sigma

end TauCeti.RiemannSurface
