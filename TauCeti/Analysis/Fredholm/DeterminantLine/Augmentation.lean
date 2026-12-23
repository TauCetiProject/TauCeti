/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.AlmostComplex
public import TauCeti.Analysis.Fredholm.DeterminantLine.Comp.Family
public import TauCeti.Analysis.Fredholm.DeterminantLine.Crossing
public import TauCeti.Analysis.Fredholm.Pi
public import TauCeti.Geometry.Symplectic.AlmostComplex.Pi
public import TauCeti.LinearAlgebra.Determinant.Complex.Augmentation
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
import TauCeti.Analysis.Fredholm.Constraint
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Augmented Fredholm operators along families

Let `T t : E → F` be a path of Fredholm operators and `g : E → V` finitely many continuous linear
conditions, with values in a finite-dimensional space `V`. Where the augmented operator
`(T t).prod g : E → F × V` is bijective, the determinant line of `T t` is identified with the
determinant line of `V` (`LinearMap.detLineEquivOfBijectiveProd`): `T t` is onto, and `g` maps its
kernel isomorphically onto `V`. This file shows that these identifications are compatible with
the transport of orientations along the path (`TauCeti.detLineOrientationTransport`) as long as
every augmented operator of the path is bijective, and that they change by the sign `(-1) ^ k`
across a regular crossing of the augmented operators with a kernel of dimension `k`.

* **Transport.** If `(T t).prod g` is bijective for every `t` between `a` and `b`, then for every
  nonzero `c ∈ det V` the orientation of the element of `det (T a)` corresponding to `c` is
  transported to the orientation of the element of `det (T b)` corresponding to `c`
  (`TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm`).
* **Complex signs.** Consequently, when `V` is complex, orientation transport along such a path
  does not change the complex sign of an orientation relative to the conditions
  (`TauCeti.complexAugmentationSign_detLineOrientationTransport`), the sign with which a point of
  a moduli space cut down by the conditions is counted (`Module.Ray.complexAugmentationSign`).
* **Regular crossings.** If instead the augmented operators are bijective except at one
  parameter `t₀ ∈ (a, b)`, where the augmented path `(T t).prod g` crosses regularly (the map
  `v ↦ [(T' v, 0)]` from the kernel of `(T t₀).prod g` to its cokernel is bijective, `T'` being the
  derivative of `T` at `t₀`), transport carries the element of `det (T a)` corresponding to `c` to
  `(-1) ^ k` times the element of `det (T b)` corresponding to `c`, with `k` the dimension of the
  kernel of `(T t₀).prod g`
(`detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_eq_neg_one_pow_smul`),
  and so multiplies the complex sign by `(-1) ^ k`
  (`TauCeti.complexAugmentationSign_detLineOrientationTransport_eq_neg_one_pow_mul`). The augmented
  operators form a path of Fredholm operators to which the sign law across a regular crossing
  (`TauCeti.detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul`) applies; the composition
  law carries it to the path `T`. For a general `V` the crossing is read in a normed model through
  an isomorphism of targets, which preserves regularity of crossings
  (`ContinuousLinearMap.parameterToCoker_comp_bijective_iff`).

The identification `det (T t) ≃ det V` is the composition law of determinant lines
(`LinearMap.detLineCompEquiv`) for `T t = fst ∘ (T t).prod g`, followed by the trivialization of
the determinant line of the bijective operator `(T t).prod g` and the identification
`det fst ≃ det V` (`LinearMap.detLineFstEquiv`). Orientation transport commutes with the
composition law (`TauCeti.detLineOrientationTransport_clm_comp`), carries the trivialization of a
path of invertible operators to the trivialization at the other end
(`TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijective_symm_one`) and is the
identity along the constant path `fst` (`TauCeti.detLineOrientationTransport_const`). Along such
a path every `T t` is onto and `g` maps its kernel isomorphically onto `V`, so the kernel has
constant dimension `dim V` and the cokernel is zero; the normalization sign of the composition law
is `1` because `(T t).prod g` and `fst` are onto. For a general finite-dimensional Hausdorff
topological vector space `V`, such as a sum of fibres of a vector bundle, the statement is read
in a normed model of `V` through a linear isomorphism, along which
`LinearMap.detLineEquivOfBijectiveProd` is natural
(`LinearMap.detLineEquivOfBijectiveProd_eq_trans_detLineCongr`).

In Taubes's count of pseudoholomorphic curves, this is meant to be applied with `T t` the normal
Cauchy–Riemann operator of a curve along a path of almost complex structures and `g` the
evaluation at the point constraints, once those operators are realized as a continuous Fredholm
path, differentiable at its degenerate parameters; the complex sign is then the sign of the curve
through the points, constant where the incidence operators stay bijective and reversed at a
regular crossing with a one-dimensional kernel.

* **Direct sums.** For Fredholm operators `A` and `A'` intertwining almost complex structures and
  compact perturbations `B` of `A` and `B'` of `A'`, augmented by conditions `g` and `g'` with
  values in complex spaces, the complex sign of the canonical orientation of `B ⊕ B'` relative to
  `g ⊕ g'` is the product of the complex signs of the canonical orientations of `B` and `B'`
  relative to `g` and `g'`
  (`TauCeti.IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_prodMap`). The
  canonical orientation of the direct sum is the direct sum of the canonical orientations up to the
  sign `(-1) ^ (dim coker B * dim coker B')`
  (`TauCeti.IsComplexLinearMap.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap`), which is
  `1` where the augmented operators are bijective since `B` is then onto, and complex signs multiply
  over direct sums (`Module.Ray.complexAugmentationSign_rayOfNeZero_detLineProdMapEquiv_symm_tmul`).
  Once the normal operator of a configuration of two disjoint curves through points is identified
  with the direct sum of those of its components, each augmented by the evaluation at the points
  it carries, this says that the sign of the configuration is the product of the signs of its
  components; that identification is not made here.
* **Finite direct sums.** The same holds for a finite family: the complex sign of the canonical
  orientation of `⨁ᵢ B i`, built from `⨁ᵢ A i` with the coordinatewise almost complex structures
  (`TauCeti.AlmostComplexStructure.pi`), relative to `⨁ᵢ g i`, is the product of the complex signs
  of the canonical orientations of the `B i` relative to the `g i`
  (`TauCeti.IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_piMap`), and
  `1` for the empty family. For `Fin (n + 1)` the splitting `Fin.consEquivL` conjugates the
  direct sum to the binary direct sum of the first factor and the others, along which canonical
  orientations (`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`) and
  complex signs (`Module.Ray.complexAugmentationSign_map_detLineCongr`) are natural; a general
  finite index type is reindexed by `Fin n`. On zero spaces, the case of the empty family, the
  canonical orientation has complex sign `1` (`TauCeti.IsComplexLinearMap.`
  `complexAugmentationSign_canonicalDetLineOrientation_eq_one_of_subsingleton`): its sign `s` is
  `±1` and satisfies `s = s * s`, by the binary formula for `B ⊕ B`. Each of these conjugations
  is an instance of the naturality of the complex sign of the canonical orientation
  (`TauCeti.IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_congr`).

## Main results

* `TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm`: transport
  along a path of bijective augmented operators commutes with the identifications
  `det (T t) ≃ det V`.
* `TauCeti.complexAugmentationSign_detLineOrientationTransport`: transport along such a path keeps
  the complex sign of an orientation relative to the conditions.
* `TauCeti.IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_prodMap`: the
  complex signs of canonical orientations multiply over direct sums.
* `TauCeti.IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_piMap`: the
  complex signs of canonical orientations multiply over finite direct sums.
* `TauCeti.IsComplexLinearMap.`
  `complexAugmentationSign_canonicalDetLineOrientation_eq_one_of_subsingleton`: on zero
  spaces the complex sign of the canonical orientation is `1`.
* `TauCeti.IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_congr`: the
  complex sign of the canonical orientation is invariant under conjugation.
* `detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_eq_neg_one_pow_smul`,
  `TauCeti.complexAugmentationSign_detLineOrientationTransport_eq_neg_one_pow_mul`: across a regular
  crossing of the augmented operators with a kernel of dimension `k`, transport multiplies these
  identifications and the complex sign by `(-1) ^ k`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix A.2 (determinant line bundles).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (curves through fixed points and their signs).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc. 27
  (1995), 1–33, §4 (regular crossings).
-/

public section

noncomputable section

open Module Set TensorProduct ContinuousLinearMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : ℝ → E →L[ℝ] F} {a b : ℝ}

omit [CompleteSpace E] [CompleteSpace F] in
/-- At a bijective augmented operator `T₀.prod g`, the element of `det T₀` corresponding to
`c ∈ det W` is the image, under the normalized composition law for `T₀ = fst ∘ T₀.prod g`, of the
generator of `det (T₀.prod g)` given by bijectivity tensored with the element of `det fst`
corresponding to `c`. The normalization sign is `1`, since `T₀.prod g` and `fst` are onto. Here
`fst ∘ T₀.prod g` is `T₀` by definition (`ContinuousLinearMap.fst_comp_prod` holds by `rfl` on
each vector), so both sides lie in the determinant line of `T₀`. -/
private theorem detLineEquivOfBijectiveProd_symm_eq_neg_one_pow_smul {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {T₀ : E →L[ℝ] F}
    {g : E →L[ℝ] W} [FiniteDimensional ℝ (T₀ : E →ₗ[ℝ] F).ker]
    [FiniteDimensional ℝ (F ⧸ (T₀ : E →ₗ[ℝ] F).range)]
    (h : Function.Bijective ((T₀ : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] W))) (c : detLine ℝ W) :
    ((T₀ : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] W) h).symm c =
      (-1 : ℝ) ^ (finrank ℝ ((F × W) ⧸ ((T₀ : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] W)).range) *
          finrank ℝ (LinearMap.range (((T₀ : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] W)).kerCompToKer
            (LinearMap.fst ℝ F W))) +
        finrank ℝ (LinearMap.range (((T₀ : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] W)).cokerToCokerComp
          (LinearMap.fst ℝ F W))) * finrank ℝ (F ⧸ (LinearMap.fst ℝ F W).range)) •
        (((T₀ : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] W)).detLineCompEquiv (LinearMap.fst ℝ F W)).symm
          ((LinearMap.detLineEquivOfBijective h).symm 1 ⊗ₜ
            (LinearMap.detLineFstEquiv ℝ F W).symm c) := by
  simp only [LinearMap.finrank_quotient_range_eq_zero_of_surjective h.2,
    LinearMap.finrank_quotient_range_eq_zero_of_surjective (f := LinearMap.fst ℝ F W)
      Prod.fst_surjective, zero_mul, mul_zero, add_zero, pow_zero, one_smul]
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.symm ?_)
  rw [LinearMap.detLineEquivOfBijectiveProd_detLineCompEquiv_symm_tmul,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_smul]

/-- Orientation transport along `T` read through the composition law for
`T t = fst ∘ (T t).prod g`, for a normed space of conditions: if transport along the augmented
path carries the generator of `det ((T a).prod g)` given by bijectivity to `u` times that of
`det ((T b).prod g)`, for a unit `u`, then transport along `T` carries the element of `det (T a)`
corresponding to `c ∈ det W` to `u` times the element of `det (T b)` corresponding to `c`. -/
private theorem detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_prod
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {g : E →L[ℝ] W} (hT : ContinuousOn T (uIcc a b)) (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (ha : Function.Bijective ((T a : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] W)))
    (hb : Function.Bijective ((T b : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] W))) (u : ℝˣ)
    (htr : detLineOrientationTransport (T := fun t ↦ (T t).prod g) a b
        ((prodₗᵢ ℝ).continuous.comp_continuousOn (hT.prodMk continuousOn_const))
        (fun t ht ↦ isFredholm_prod_iff.2 (hF t ht))
        (rayOfNeZero ℝ ((LinearMap.detLineEquivOfBijective ha).symm 1)
          ((LinearEquiv.map_ne_zero_iff _).2 one_ne_zero)) =
      u • rayOfNeZero ℝ ((LinearMap.detLineEquivOfBijective hb).symm 1)
        ((LinearEquiv.map_ne_zero_iff _).2 one_ne_zero))
    {c : detLine ℝ W} (hc : c ≠ 0) :
    detLineOrientationTransport a b hT hF (rayOfNeZero ℝ
        (((T a : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] W) ha).symm c)
        ((LinearEquiv.map_ne_zero_iff _).2 hc)) =
      u • rayOfNeZero ℝ (((T b : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] W) hb).symm c)
        ((LinearEquiv.map_ne_zero_iff _).2 hc) := by
  rw [smul_rayOfNeZero] at htr ⊢
  -- The projection `F × W → F` is Fredholm, since `T a = fst ∘ (T a).prod g` and `(T a).prod g`
  -- are, and transport is the identity along the constant path `fst`.
  have hfst : IsFredholm (ContinuousLinearMap.fst ℝ F W) :=
    ((isInvertible_iff_bijective.2 ha : ((T a).prod g).IsInvertible).isFredholm.comp_iff_left).1
      (hF a left_mem_uIcc)
  have hw : (LinearMap.detLineFstEquiv ℝ F W).symm c ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hc
  have htr' : detLineOrientationTransport a b continuousOn_const (fun _ _ ↦ hfst)
      (rayOfNeZero ℝ _ hw) = rayOfNeZero ℝ _ hw := by
    rw [detLineOrientationTransport_const]
    rfl
  -- The kernels and cokernels of all operators at the two ends are finite-dimensional.
  have := (isFredholm_prod_iff (L := g)).2 (hF a left_mem_uIcc) |>.finite_ker
  have := (isFredholm_prod_iff (L := g)).2 (hF a left_mem_uIcc) |>.finite_coker
  have := (isFredholm_prod_iff (L := g)).2 (hF b right_mem_uIcc) |>.finite_ker
  have := (isFredholm_prod_iff (L := g)).2 (hF b right_mem_uIcc) |>.finite_coker
  have := (hF a left_mem_uIcc).finite_ker
  have := (hF a left_mem_uIcc).finite_coker
  have := (hF b right_mem_uIcc).finite_ker
  have := (hF b right_mem_uIcc).finite_coker
  have := hfst.finite_ker
  have := hfst.finite_coker
  -- Transport along `T = fst ∘ (T t).prod g` commutes with the composition law, where
  -- `fun t ↦ fst ∘L (T t).prod g` is the path `T` by definition.
  simp only [detLineEquivOfBijectiveProd_symm_eq_neg_one_pow_smul]
  refine (detLineOrientationTransport_clm_comp (f := fun t ↦ (T t).prod g)
    (g := fun _ ↦ ContinuousLinearMap.fst ℝ F W) _ continuousOn_const _ (fun _ _ ↦ hfst)
    ((LinearEquiv.map_ne_zero_iff _).2 one_ne_zero) hw _ hw htr htr').trans ?_
  -- It remains to move `u` out of the composition law.
  congr 1
  have key (x : ((T b).prod g : E →ₗ[ℝ] F × W).detLine)
      (y : (ContinuousLinearMap.fst ℝ F W : F × W →ₗ[ℝ] F).detLine) (s : ℝ) :
      s • (((T b).prod g : E →ₗ[ℝ] F × W).detLineCompEquiv
          (ContinuousLinearMap.fst ℝ F W : F × W →ₗ[ℝ] F)).symm ((u • x) ⊗ₜ y) =
        u • s • (((T b).prod g : E →ₗ[ℝ] F × W).detLineCompEquiv
          (ContinuousLinearMap.fst ℝ F W : F × W →ₗ[ℝ] F)).symm (x ⊗ₜ y) := by
    rw [Units.smul_def, Units.smul_def, ← smul_tmul', map_smul, smul_comm]
  -- The goal writes `(T b).prod g` once as a continuous and once as a plain linear map, inside
  -- the type `det ((T b).prod g)`, so `ContinuousLinearMap.coe_prod` cannot be rewritten there;
  -- the two `prod`s agree by definition.
  exact key _ _ _

/-- `TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm` for a
normed space of conditions. -/
private theorem detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_normed
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {g : E →L[ℝ] W} (hT : ContinuousOn T (uIcc a b)) (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hb : ∀ t ∈ uIcc a b, Function.Bijective ((T t : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] W)))
    {c : detLine ℝ W} (hc : c ≠ 0) :
    detLineOrientationTransport a b hT hF (rayOfNeZero ℝ
        (((T a : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] W)
          (hb a left_mem_uIcc)).symm c) ((LinearEquiv.map_ne_zero_iff _).2 hc)) =
      rayOfNeZero ℝ (((T b : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] W)
          (hb b right_mem_uIcc)).symm c) ((LinearEquiv.map_ne_zero_iff _).2 hc) := by
  -- The augmented operators form a continuous path of invertible operators, along which
  -- transport carries the generators given by bijectivity to each other.
  have hP : ContinuousOn (fun t ↦ (T t).prod g) (uIcc a b) :=
    (prodₗᵢ ℝ).continuous.comp_continuousOn (hT.prodMk continuousOn_const)
  have htr := detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijective_symm_one hP
    fun t ht ↦ isInvertible_iff_bijective.2 (hb t ht)
  exact (detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_prod hT hF
    (hb a left_mem_uIcc) (hb b right_mem_uIcc) 1 (htr.trans (one_smul ℝˣ _).symm) hc).trans
      (one_smul ℝˣ _)

omit [CompleteSpace E] [CompleteSpace F] in
/-- Following conditions `g : E → V` by an isomorphism `e : V ≃ W`, the element of `det T₀`
corresponding to `c ∈ det V` is the element corresponding to the image of `c` in `det W`. -/
private theorem detLineEquivOfBijectiveProd_symm_eq_comp {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [FiniteDimensional ℝ W] (e : V ≃L[ℝ] W) {T₀ : E →L[ℝ] F}
    {g : E →L[ℝ] V} (h : Function.Bijective ((T₀ : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] V)))
    (c : detLine ℝ V) :
    ((T₀ : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V) h).symm c =
      ((T₀ : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd ((e : V →L[ℝ] W).comp g : E →ₗ[ℝ] W)
        ((LinearMap.bijective_prod_comp_iff _ _ e.toLinearEquiv).2 h)).symm
          (e.toLinearEquiv.detLineCongr c) := by
  rw [LinearMap.detLineEquivOfBijectiveProd_eq_trans_detLineCongr _ _ e.toLinearEquiv
    (g' := ((e : V →L[ℝ] W).comp g : E →ₗ[ℝ] W)) (fun _ ↦ rfl) h
    ((LinearMap.bijective_prod_comp_iff _ _ e.toLinearEquiv).2 h),
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]

omit [CompleteSpace E] [CompleteSpace F] in
/-- For a bijective augmented operator `T₀.prod g`, every orientation of `det T₀` is that of the
element corresponding to some nonzero `c ∈ det V`. -/
private theorem exists_eq_rayOfNeZero_detLineEquivOfBijectiveProd_symm {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [FiniteDimensional ℝ V] {T₀ : E →L[ℝ] F}
    {g : E →L[ℝ] V} (h : Function.Bijective ((T₀ : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] V)))
    (o : Module.Ray ℝ (T₀ : E →ₗ[ℝ] F).detLine) :
    ∃ (c : detLine ℝ V) (hc : c ≠ 0), o = rayOfNeZero ℝ
      (((T₀ : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V) h).symm c)
      ((LinearEquiv.map_ne_zero_iff _).2 hc) := by
  induction o using Module.Ray.ind with | h z hz => ?_
  refine ⟨(T₀ : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V) h z,
    (LinearEquiv.map_ne_zero_iff _).2 hz, ?_⟩
  simp only [LinearEquiv.symm_apply_apply]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- **Transport along bijective augmented operators.** Let `T` be a path of operators which are
continuous and Fredholm between `a` and `b`, and `g : E → V` continuous linear conditions with
values in a finite-dimensional Hausdorff topological vector space, such that the augmented
operator `(T t).prod g` is bijective for every `t` between `a` and `b`. Then for every nonzero
`c ∈ det V`, orientation transport carries the orientation of the element of `det (T a)`
corresponding to `c` under `LinearMap.detLineEquivOfBijectiveProd` to the orientation of the
element of `det (T b)` corresponding to `c`. -/
theorem detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm
    {g : E →L[ℝ] V} (hT : ContinuousOn T (uIcc a b)) (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hb : ∀ t ∈ uIcc a b, Function.Bijective ((T t : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] V)))
    {c : detLine ℝ V} (hc : c ≠ 0) :
    detLineOrientationTransport a b hT hF (rayOfNeZero ℝ
        (((T a : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V)
          (hb a left_mem_uIcc)).symm c) ((LinearEquiv.map_ne_zero_iff _).2 hc)) =
      rayOfNeZero ℝ (((T b : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V)
          (hb b right_mem_uIcc)).symm c) ((LinearEquiv.map_ne_zero_iff _).2 hc) := by
  -- Read the conditions in the normed model `Fin n → ℝ` of `V`.
  let e : V ≃L[ℝ] (Fin (finrank ℝ V) → ℝ) :=
    (LinearEquiv.ofFinrankEq V (Fin (finrank ℝ V) → ℝ) (by simp)).toContinuousLinearEquiv
  simp only [detLineEquivOfBijectiveProd_symm_eq_comp e]
  exact detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_normed hT hF
    (fun t ht ↦ (LinearMap.bijective_prod_comp_iff _ _ e.toLinearEquiv).2 (hb t ht))
    ((LinearEquiv.map_ne_zero_iff _).2 hc)

/-- **Transport along bijective augmented operators keeps complex signs.** Let `T` be a path of
operators which are continuous and Fredholm between `a` and `b`, and `g : E → V` continuous
linear conditions with values in a finite-dimensional Hausdorff topological vector space which is
complex, such that the augmented operator `(T t).prod g` is bijective for every `t` between `a`
and `b`. Then orientation transport from `T a` to `T b` does not change the complex sign of an
orientation relative to the conditions (`Module.Ray.complexAugmentationSign`). For a
Cauchy–Riemann operator augmented by the evaluation at points, this is the sign of a curve
through the points: it does not change along a path whose incidence operators stay bijective. -/
theorem complexAugmentationSign_detLineOrientationTransport [Module ℂ V] {g : E →L[ℝ] V}
    (hT : ContinuousOn T (uIcc a b)) (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hb : ∀ t ∈ uIcc a b, Function.Bijective ((T t : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] V)))
    (o : Module.Ray ℝ (T a : E →ₗ[ℝ] F).detLine) :
    (detLineOrientationTransport a b hT hF o).complexAugmentationSign (g : E →ₗ[ℝ] V) =
      o.complexAugmentationSign (g : E →ₗ[ℝ] V) := by
  -- Write `o` as the orientation of the element corresponding to some `c ∈ det V`.
  obtain ⟨c, hc, rfl⟩ :=
    exists_eq_rayOfNeZero_detLineEquivOfBijectiveProd_symm (hb a left_mem_uIcc) o
  rw [detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm hT hF hb hc]
  -- At both ends the sign is `1` exactly when `c` is complex positive.
  exact Module.Ray.complexAugmentationSign_rayOfNeZero_detLineEquivOfBijectiveProd_symm
    (hb a left_mem_uIcc) (hb b right_mem_uIcc) hc

/-! ### Regular crossings -/

section Crossing

variable {T' : E →L[ℝ] F} {t₀ : ℝ}

/-- **Transport across a regular crossing of augmented operators.** Let `T` be a path of operators
which are continuous and Fredholm between `a < t₀ < b`, with derivative `T'` at `t₀`, and
`g : E → V` continuous linear conditions with values in a finite-dimensional Hausdorff topological
vector space. Suppose the augmented operator `(T t).prod g` is bijective for every `t ≠ t₀` between
`a` and `b`, and that at `t₀` the augmented path crosses regularly: the crossing map
`ker ((T t₀).prod g) → (F × V) ⧸ range ((T t₀).prod g)`, `v ↦ [(T' v, 0)]`, is bijective. Then for
every nonzero `c ∈ det V`, orientation transport carries the orientation of the element of
`det (T a)` corresponding to `c` under `LinearMap.detLineEquivOfBijectiveProd` to `(-1) ^ k` times
the orientation of the element of `det (T b)` corresponding to `c`, where `k` is the dimension of
the kernel of `(T t₀).prod g`. -/
theorem
    detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_eq_neg_one_pow_smul
    {g : E →L[ℝ] V} (hat : a < t₀) (htb : t₀ < b) (hT : ContinuousOn T (uIcc a b))
    (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hb : ∀ t ∈ uIcc a b, t ≠ t₀ → Function.Bijective ((T t : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] V)))
    (hd : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective (parameterToCoker ((T t₀).prod g)
      ((T'.prod 0) ∘L (LinearMap.ker ((T t₀).prod g : E →ₗ[ℝ] F × V)).subtypeL)))
    {c : detLine ℝ V} (hc : c ≠ 0) :
    detLineOrientationTransport a b hT hF (rayOfNeZero ℝ
        (((T a : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V)
          (hb a left_mem_uIcc hat.ne)).symm c) ((LinearEquiv.map_ne_zero_iff _).2 hc)) =
      ((-1 : ℝˣ) ^ finrank ℝ (LinearMap.ker ((T t₀).prod g : E →ₗ[ℝ] F × V))) •
        rayOfNeZero ℝ (((T b : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V)
          (hb b right_mem_uIcc htb.ne')).symm c) ((LinearEquiv.map_ne_zero_iff _).2 hc) := by
  -- Read the conditions in the normed model `Fin n → ℝ` of `V`, through the isomorphism
  -- `Φ = 1 × e` of the targets of the augmented operators.
  let e : V ≃L[ℝ] (Fin (finrank ℝ V) → ℝ) :=
    (LinearEquiv.ofFinrankEq V (Fin (finrank ℝ V) → ℝ) (by simp)).toContinuousLinearEquiv
  let g' : E →L[ℝ] Fin (finrank ℝ V) → ℝ := (e : V →L[ℝ] Fin (finrank ℝ V) → ℝ).comp g
  let Φ : (F × V) ≃L[ℝ] F × (Fin (finrank ℝ V) → ℝ) := (ContinuousLinearEquiv.refl ℝ F).prodCongr e
  have hΦ (t : ℝ) : (T t).prod g' = (Φ : F × V →L[ℝ] F × (Fin (finrank ℝ V) → ℝ)).comp
      ((T t).prod g) := by
    ext x <;> simp [Φ, g', coe_prodMap']
  -- The kernels of the two augmented operators at `t₀` agree, and so do their crossing maps up
  -- to the isomorphism of cokernels induced by `Φ`.
  have hK : LinearMap.ker ((T t₀).prod g' : E →ₗ[ℝ] F × (Fin (finrank ℝ V) → ℝ)) =
      LinearMap.ker ((T t₀).prod g : E →ₗ[ℝ] F × V) := by
    rw [hΦ, toLinearMap_comp]
    exact LinearEquiv.ker_comp Φ.toLinearEquiv _
  have hΓ' : Function.Bijective (parameterToCoker ((T t₀).prod g')
      ((T'.prod 0) ∘L
        (LinearMap.ker ((T t₀).prod g' : E →ₗ[ℝ] F × (Fin (finrank ℝ V) → ℝ))).subtypeL)) := by
    have h0 : (T'.prod 0) ∘L (LinearMap.ker ((T t₀).prod g : E →ₗ[ℝ] F × V)).subtypeL =
        (Φ : F × V →L[ℝ] F × (Fin (finrank ℝ V) → ℝ)).comp
          ((T'.prod 0) ∘L (LinearMap.ker ((T t₀).prod g : E →ₗ[ℝ] F × V)).subtypeL) := by
      ext x
      · simp only [Φ, ContinuousLinearEquiv.coe_prodCongr, comp_apply,
          ContinuousLinearMap.prod_apply, coe_prodMap', Prod.map_fst,
          ContinuousLinearEquiv.coe_refl, coe_id', id_eq]
      · simp only [Φ, ContinuousLinearEquiv.coe_prodCongr, comp_apply,
          ContinuousLinearMap.prod_apply, zero_apply, coe_prodMap', Prod.map_snd, map_zero]
    rw [hK, h0, hΦ, parameterToCoker_comp_bijective_iff]
    exact hΓ
  have hb' : ∀ t ∈ uIcc a b, t ≠ t₀ →
      Function.Bijective ((T t : E →ₗ[ℝ] F).prod (g' : E →ₗ[ℝ] Fin (finrank ℝ V) → ℝ)) :=
    fun t ht hne ↦ (LinearMap.bijective_prod_comp_iff _ _ e.toLinearEquiv).2 (hb t ht hne)
  simp only [detLineEquivOfBijectiveProd_symm_eq_comp e]
  rw [← hK]
  -- The augmented operators `(T t).prod g'` form a continuous path of Fredholm operators, with
  -- derivative `T'.prod 0` at `t₀`, along which transport multiplies the generators given by
  -- bijectivity by `(-1) ^ k` across the regular crossing; read it through the composition law.
  exact detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_prod hT hF
    (hb' a left_mem_uIcc hat.ne) (hb' b right_mem_uIcc htb.ne') _
    (detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul hat htb _
      (fun t ht ↦ isFredholm_prod_iff.2 (hF t ht)) hb' (hd.clm_prod (hasDerivAt_const t₀ g')) hΓ')
    ((LinearEquiv.map_ne_zero_iff _).2 hc)

/-- **Complex signs across a regular crossing of augmented operators.** Under the hypotheses of
`detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_eq_neg_one_pow_smul`,
with `V` complex, orientation transport from `T a` to `T b` multiplies the complex sign of an
orientation relative to the conditions (`Module.Ray.complexAugmentationSign`) by `(-1) ^ k`, where
`k` is the dimension of the kernel of `(T t₀).prod g`. Applied to Cauchy–Riemann operators
augmented by the evaluation at points, this is meant to show that the sign of a curve through the
points flips at a regular crossing with a one-dimensional kernel. -/
theorem complexAugmentationSign_detLineOrientationTransport_eq_neg_one_pow_mul [Module ℂ V]
    [IsScalarTower ℝ ℂ V] {g : E →L[ℝ] V} (hat : a < t₀) (htb : t₀ < b)
    (hT : ContinuousOn T (uIcc a b)) (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hb : ∀ t ∈ uIcc a b, t ≠ t₀ → Function.Bijective ((T t : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] V)))
    (hd : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective (parameterToCoker ((T t₀).prod g)
      ((T'.prod 0) ∘L (LinearMap.ker ((T t₀).prod g : E →ₗ[ℝ] F × V)).subtypeL)))
    (o : Module.Ray ℝ (T a : E →ₗ[ℝ] F).detLine) :
    (detLineOrientationTransport a b hT hF o).complexAugmentationSign (g : E →ₗ[ℝ] V) =
      (-1) ^ finrank ℝ (LinearMap.ker ((T t₀).prod g : E →ₗ[ℝ] F × V)) *
        o.complexAugmentationSign (g : E →ₗ[ℝ] V) := by
  -- Write `o` as the orientation of the element corresponding to some `c ∈ det V`.
  obtain ⟨c, hc, rfl⟩ :=
    exists_eq_rayOfNeZero_detLineEquivOfBijectiveProd_symm (hb a left_mem_uIcc hat.ne) o
  rw [detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_eq_neg_one_pow_smul
    hat htb hT hF hb hd hΓ hc]
  -- At both ends the orientations of the elements corresponding to `c` have the same sign.
  have hs := Module.Ray.complexAugmentationSign_rayOfNeZero_detLineEquivOfBijectiveProd_symm
    (hb a left_mem_uIcc hat.ne) (hb b right_mem_uIcc htb.ne') hc
  rcases Nat.even_or_odd (finrank ℝ (LinearMap.ker ((T t₀).prod g : E →ₗ[ℝ] F × V))) with hk | hk
  · rw [hk.neg_one_pow, hk.neg_one_pow, one_smul, one_mul, hs]
  · rw [hk.neg_one_pow, hk.neg_one_pow,
      Module.Ray.units_smul_of_neg (R := ℝ) (M := (T b : E →ₗ[ℝ] F).detLine) _ (by simp),
      Module.Ray.complexAugmentationSign_neg, hs, neg_one_mul]

end Crossing

/-! ### Direct sums -/

section DirectSum

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F}
  {J₁ : AlmostComplexStructure E'} {J₁' : AlmostComplexStructure F'}
  {A B : E →L[ℝ] F} {A' B' : E' →L[ℝ] F'}
  {W W' : Type*} [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
  [FiniteDimensional ℝ W] [AddCommGroup W'] [Module ℝ W'] [Module ℂ W'] [IsScalarTower ℝ ℂ W']
  [FiniteDimensional ℝ W']

/-- **The complex sign of the canonical orientation is natural.** Let `e₁` and `e₂` be
isomorphisms intertwining the almost complex structures, which conjugate a complex-linear Fredholm
operator `A` to `A'` and its compact perturbation `B` to `B'`, and let `ψ` be a complex-linear
isomorphism of the spaces of values of the conditions with `g' ∘ e₁ = ψ ∘ g`. Then the complex
signs of the canonical orientations of `B` relative to `g` and of `B'` relative to `g'` agree.
The isomorphisms carry one canonical orientation to the other
(`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`), along which complex
signs are natural (`Module.Ray.complexAugmentationSign_map_detLineCongr`), and `ψ` does not change
them (`Module.Ray.complexAugmentationSign_restrictScalars_comp`). -/
theorem IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_congr
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA' : IsComplexLinearMap J₁ J₁' (A' : E' →ₗ[ℝ] F'))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B' - A')) (e₁ : E ≃L[ℝ] E')
    (e₂ : F ≃L[ℝ] F') (he₁ : ∀ x, e₁ (J x) = J₁ (e₁ x)) (he₂ : ∀ y, e₂ (J' y) = J₁' (e₂ y))
    (hAe : A' ∘L (e₁ : E →L[ℝ] E') = (e₂ : F →L[ℝ] F') ∘L A)
    (hBe : B' ∘L (e₁ : E →L[ℝ] E') = (e₂ : F →L[ℝ] F') ∘L B) (ψ : W ≃ₗ[ℂ] W')
    {g : E →ₗ[ℝ] W} {g' : E' →ₗ[ℝ] W'} (hg : ∀ x, g' (e₁ x) = ψ (g x)) :
    (hA'.canonicalDetLineOrientation hA'F hK').complexAugmentationSign g' =
      (hA.canonicalDetLineOrientation hAF hK).complexAugmentationSign g := by
  rw [← hA.map_detLineCongr_canonicalDetLineOrientation hAF hK hA' hA'F hK' e₁ e₂ he₁ he₂ hAe hBe,
    ← Module.Ray.complexAugmentationSign_restrictScalars_comp ψ,
    Module.Ray.complexAugmentationSign_map_detLineCongr _ _ _
      (g := (ψ.toLinearMap.restrictScalars ℝ) ∘ₗ g) hg]

/-- **Complex signs of canonical orientations multiply over direct sums.** Let `A` and `A'` be
Fredholm operators intertwining almost complex structures, `B` and `B'` operators with `B - A`
and `B' - A'` compact, and `g`, `g'` finitely many conditions on their sources with values in
complex spaces. The complex sign (`Module.Ray.complexAugmentationSign`) of the canonical
orientation of `B ⊕ B'`, built from `A ⊕ A'` with the product almost complex structures, relative
to the conditions `g ⊕ g'`, is the product of the complex signs of the canonical orientations of
`B` and `B'` relative to `g` and `g'`. -/
theorem IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_prodMap
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA' : IsComplexLinearMap J₁ J₁' (A' : E' →ₗ[ℝ] F'))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B' - A')) (g : E →ₗ[ℝ] W)
    (g' : E' →ₗ[ℝ] W') :
    ((hA.prodMap hA').canonicalDetLineOrientation (hAF.prodMap hA'F)
        (hK.prodMap_sub_prodMap hK')).complexAugmentationSign (g.prodMap g') =
      (hA.canonicalDetLineOrientation hAF hK).complexAugmentationSign g *
        (hA'.canonicalDetLineOrientation hA'F hK').complexAugmentationSign g' := by
  have hBF : B.IsFredholm := by simpa using hAF.add_of_isCompactOperator hK
  have hB'F : B'.IsFredholm := by simpa using hA'F.add_of_isCompactOperator hK'
  have := hBF.finite_ker
  have := hBF.finite_coker
  have := hB'F.finite_ker
  have := hB'F.finite_coker
  set o := hA.canonicalDetLineOrientation hAF hK
  set o' := hA'.canonicalDetLineOrientation hA'F hK'
  by_cases hb : Function.Bijective ((B : E →ₗ[ℝ] F).prod g) ∧
      Function.Bijective ((B' : E' →ₗ[ℝ] F').prod g')
  · -- Read the canonical orientation of `B ⊕ B'` on the determinant line of `↑B ⊕ ↑B'`, where it
    -- is the normalized direct sum of vectors of `o` and `o'`. Its normalizing sign is `1`, since
    -- `B` is onto.
    have hc : finrank ℝ (F ⧸ LinearMap.range (B : E →ₗ[ℝ] F)) = 0 :=
      LinearMap.finrank_quotient_range_eq_zero_of_surjective (Prod.fst_surjective.comp hb.1.2)
    have hread (o₀ : Module.Ray ℝ (((B.prodMap B' : E × E' →L[ℝ] F × F') :
        E × E' →ₗ[ℝ] F × F')).detLine) :
        (Module.Ray.map (LinearMap.detLineCongrOfEq (ContinuousLinearMap.coe_prodMap B B'))
          o₀).complexAugmentationSign (g.prodMap g') =
          o₀.complexAugmentationSign (g.prodMap g') := by
      rw [LinearMap.detLineCongrOfEq_eq_detLineCongr]
      exact Module.Ray.complexAugmentationSign_map_detLineCongr _ _ _ (fun _ ↦ rfl) o₀
    have hsign : rayOfNeZero ℝ ((-1 : ℝ) ^ (finrank ℝ (F ⧸ LinearMap.range (B : E →ₗ[ℝ] F)) *
          finrank ℝ (F' ⧸ LinearMap.range (B' : E' →ₗ[ℝ] F'))) •
          (LinearMap.detLineProdMapEquiv (B : E →ₗ[ℝ] F) (B' : E' →ₗ[ℝ] F')).symm
            (o.someVector ⊗ₜ o'.someVector))
          (LinearMap.neg_one_pow_smul_detLineProdMapEquiv_symm_tmul_ne_zero _ _ _
            o.someVector_ne_zero o'.someVector_ne_zero) =
        rayOfNeZero ℝ _ (LinearMap.detLineProdMapEquiv_symm_tmul_ne_zero _ _
          o.someVector_ne_zero o'.someVector_ne_zero) := by
      congr 1
      simp only [hc, zero_mul, pow_zero, one_smul]
    rw [← hread, hA.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap hAF hK hA' hA'F hK'
        o.someVector_ne_zero o'.someVector_ne_zero o.someVector_ray o'.someVector_ray, hsign,
      Module.Ray.complexAugmentationSign_rayOfNeZero_detLineProdMapEquiv_symm_tmul
        o.someVector_ne_zero o'.someVector_ne_zero, o.someVector_ray, o'.someVector_ray]
  · -- Some augmented operator is not bijective, so neither is the direct sum, and both sides
    -- vanish.
    rw [Module.Ray.complexAugmentationSign_of_not_bijective
      (mt (LinearMap.bijective_prod_prodMap_iff _ _ g g').1 hb)]
    rcases not_and_or.1 hb with h | h
    · rw [Module.Ray.complexAugmentationSign_of_not_bijective h, zero_mul]
    · rw [Module.Ray.complexAugmentationSign_of_not_bijective h, mul_zero]

end DirectSum

/-! ### Finite direct sums -/

section Pi

/-- **On zero spaces the canonical orientation has complex sign `1`.** If the source and target of
an operator `B`, and the space of values of the conditions `g`, are zero, then the complex sign of
the canonical orientation of `B` relative to `g` is `1`. This is the sign of the direct sum of an
empty family, such as the empty configuration of curves through no points. -/
theorem
    IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_eq_one_of_subsingleton
    {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [AddCommGroup W] [Module ℝ W]
    [Module ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] [Subsingleton E] [Subsingleton F]
    [Subsingleton W] {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F}
    {A B : E →L[ℝ] F} (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (g : E →ₗ[ℝ] W) :
    (hA.canonicalDetLineOrientation hAF hK).complexAugmentationSign g = 1 := by
  have := hAF.finite_ker
  have := hAF.finite_coker
  have : Unique E := uniqueOfSubsingleton 0
  have : Unique F := uniqueOfSubsingleton 0
  -- Every augmented map between zero spaces is bijective, so the sign `s` is `1` or `-1`, and the
  -- binary product formula for `B ⊕ B` gives `s = s * s`.
  set s := (hA.canonicalDetLineOrientation hAF hK).complexAugmentationSign g
  have hbij : Function.Bijective ((B : E →ₗ[ℝ] F).prod g) :=
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  -- The projections conjugate `B ⊕ B` with the conditions `g ⊕ g` to `B` with `g`.
  have hss : s = s * s := by
    rw [← IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_prodMap]
    exact (hA.prodMap hA).complexAugmentationSign_canonicalDetLineOrientation_congr
      (hAF.prodMap hAF) (hK.prodMap_sub_prodMap hK) hA hAF hK
      (ContinuousLinearEquiv.prodUnique ℝ E E) (ContinuousLinearEquiv.prodUnique ℝ F F)
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
      (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      (LinearEquiv.ofSubsingleton (W × W) W) (g := g.prodMap g) (g' := g)
      fun _ ↦ Subsingleton.elim _ _
  rcases (show s = 1 ∨ s = -1 from
      Module.Ray.complexAugmentationSign_eq_one_or_eq_neg_one hbij _) with h | h
  · exact h
  · rw [h] at hss
    exact absurd hss (by decide)

/-- The product formula for families indexed by `Fin n`, by splitting off the first factor. -/
private theorem IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_piMap_fin
    {n : ℕ} {E F W : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    [∀ i, Module ℂ (W i)] [∀ i, IsScalarTower ℝ ℂ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    {J : ∀ i, AlmostComplexStructure (E i)} {J' : ∀ i, AlmostComplexStructure (F i)}
    {A B : ∀ i, E i →L[ℝ] F i} (hA : ∀ i, IsComplexLinearMap (J i) (J' i) (A i : E i →ₗ[ℝ] F i))
    (hAF : ∀ i, (A i).IsFredholm) (hK : ∀ i, IsCompactOperator ⇑(B i - A i))
    (g : ∀ i, E i →ₗ[ℝ] W i) :
    ((AlmostComplexStructure.isComplexLinearMap_piMap hA).canonicalDetLineOrientation
        (A := ContinuousLinearMap.piMap A) (IsFredholm.piMap hAF)
        (IsCompactOperator.piMap_sub_piMap hK)).complexAugmentationSign (LinearMap.piMap g) =
      ∏ i, ((hA i).canonicalDetLineOrientation (hAF i) (hK i)).complexAugmentationSign (g i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact
      IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_eq_one_of_subsingleton
        _ _ _ _
  | succ n ih =>
    -- Split off the first coordinate: `Fin.consEquivL` conjugates the product over `Fin (n + 1)`
    -- to the direct sum of the first factor and the product of the others.
    have hA' := AlmostComplexStructure.isComplexLinearMap_piMap fun i : Fin n ↦ hA i.succ
    rw [← IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_congr
      (AlmostComplexStructure.isComplexLinearMap_piMap hA) (A := ContinuousLinearMap.piMap A)
      (IsFredholm.piMap hAF) (IsCompactOperator.piMap_sub_piMap hK) ((hA 0).prodMap hA')
      (A' := (A 0).prodMap (ContinuousLinearMap.piMap fun i : Fin n ↦ A i.succ))
      ((hAF 0).prodMap (IsFredholm.piMap fun i : Fin n ↦ hAF i.succ))
      ((hK 0).prodMap_sub_prodMap (IsCompactOperator.piMap_sub_piMap fun i : Fin n ↦ hK i.succ))
      (Fin.consEquivL ℝ E).symm (Fin.consEquivL ℝ F).symm
      (AlmostComplexStructure.consEquivL_symm_pi_apply J)
      (AlmostComplexStructure.consEquivL_symm_pi_apply J')
      (ContinuousLinearMap.consEquivL_symm_comp_piMap A).symm
      (ContinuousLinearMap.consEquivL_symm_comp_piMap B).symm (Fin.consLinearEquiv ℂ W).symm
      (g' := (g 0).prodMap (LinearMap.piMap fun i : Fin n ↦ g i.succ))
      (fun _ ↦ by ext <;> simp [Fin.tail]),
      IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_prodMap (hA 0) (hAF 0)
        (hK 0) hA' (IsFredholm.piMap fun i : Fin n ↦ hAF i.succ)
        (IsCompactOperator.piMap_sub_piMap fun i : Fin n ↦ hK i.succ), ih, Fin.prod_univ_succ]

variable {ι : Type*} {E F W : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
  [∀ i, Module ℂ (W i)] [∀ i, IsScalarTower ℝ ℂ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
  {J : ∀ i, AlmostComplexStructure (E i)} {J' : ∀ i, AlmostComplexStructure (F i)}
  {A B : ∀ i, E i →L[ℝ] F i}

/-- **Complex signs of canonical orientations multiply over finite direct sums.** Let `A i` be a
finite family of Fredholm operators intertwining almost complex structures, `B i` operators with
`B i - A i` compact, and `g i` finitely many conditions on their sources with values in complex
spaces. The complex sign (`Module.Ray.complexAugmentationSign`) of the canonical orientation of
the direct sum `⨁ᵢ B i`, built from `⨁ᵢ A i` with the coordinatewise almost complex structures,
relative to the conditions `⨁ᵢ g i`, is the product of the complex signs of the canonical
orientations of the `B i` relative to the `g i`. For the empty family both sides are `1`. -/
theorem IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_piMap [Fintype ι]
    (hA : ∀ i, IsComplexLinearMap (J i) (J' i) (A i : E i →ₗ[ℝ] F i))
    (hAF : ∀ i, (A i).IsFredholm) (hK : ∀ i, IsCompactOperator ⇑(B i - A i))
    (g : ∀ i, E i →ₗ[ℝ] W i) :
    ((AlmostComplexStructure.isComplexLinearMap_piMap hA).canonicalDetLineOrientation
        (A := ContinuousLinearMap.piMap A) (IsFredholm.piMap hAF)
        (IsCompactOperator.piMap_sub_piMap hK)).complexAugmentationSign (LinearMap.piMap g) =
      ∏ i, ((hA i).canonicalDetLineOrientation (hAF i) (hK i)).complexAugmentationSign (g i) := by
  -- Reindex by `Fin n`: `piCongrLeft` conjugates the product over `ι` to the product over `Fin n`.
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_congr
    (AlmostComplexStructure.isComplexLinearMap_piMap hA) (A := ContinuousLinearMap.piMap A)
    (IsFredholm.piMap hAF) (IsCompactOperator.piMap_sub_piMap hK)
    (AlmostComplexStructure.isComplexLinearMap_piMap fun k ↦ hA (e k))
    (A' := ContinuousLinearMap.piMap fun k ↦ A (e k)) (IsFredholm.piMap fun k ↦ hAF (e k))
    (IsCompactOperator.piMap_sub_piMap fun k ↦ hK (e k))
    (ContinuousLinearEquiv.piCongrLeft ℝ E e).symm (ContinuousLinearEquiv.piCongrLeft ℝ F e).symm
    (AlmostComplexStructure.piCongrLeft_symm_pi_apply e J)
    (AlmostComplexStructure.piCongrLeft_symm_pi_apply e J')
    (ContinuousLinearMap.piCongrLeft_symm_comp_piMap e A).symm
    (ContinuousLinearMap.piCongrLeft_symm_comp_piMap e B).symm (LinearEquiv.piCongrLeft ℂ W e).symm
    (g' := LinearMap.piMap fun k ↦ g (e k)) (fun _ ↦ by ext; simp),
    IsComplexLinearMap.complexAugmentationSign_canonicalDetLineOrientation_piMap_fin]
  exact e.prod_comp fun i ↦
    ((hA i).canonicalDetLineOrientation (hAF i) (hK i)).complexAugmentationSign (g i)

end Pi

end TauCeti
