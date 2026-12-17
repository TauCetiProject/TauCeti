/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Comp.Family
public import TauCeti.Analysis.Fredholm.DeterminantLine.Crossing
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
every augmented operator of the path is bijective.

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
  (`TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_crossing`),
  and so multiplies the complex sign by `(-1) ^ k`
  (`TauCeti.complexAugmentationSign_detLineOrientationTransport_of_crossing`). The augmented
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
path; the complex sign is then the sign of the curve through the points, constant where the
incidence operators stay bijective and reversed at a regular crossing with a one-dimensional
kernel.

## Main results

* `TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm`: transport
  along a path of bijective augmented operators commutes with the identifications
  `det (T t) ≃ det V`.
* `TauCeti.complexAugmentationSign_detLineOrientationTransport`: transport along such a path keeps
  the complex sign of an orientation relative to the conditions.
* `TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_crossing`,
  `TauCeti.complexAugmentationSign_detLineOrientationTransport_of_crossing`: across a regular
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
/-- Following conditions `g : E → V` by an isomorphism `e : V ≃ W` keeps the augmented operator
`T₀.prod g` bijective. -/
private theorem bijective_prod_comp_of_bijective_prod {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (e : V ≃L[ℝ] W)
    {T₀ : E →L[ℝ] F} {g : E →L[ℝ] V}
    (h : Function.Bijective ((T₀ : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] V))) :
    Function.Bijective ((T₀ : E →ₗ[ℝ] F).prod ((e : V →L[ℝ] W).comp g : E →ₗ[ℝ] W)) := by
  have : (T₀ : E →ₗ[ℝ] F).prod ((e : V →L[ℝ] W).comp g : E →ₗ[ℝ] W) =
      ((LinearEquiv.refl ℝ F).prodCongr e.toLinearEquiv).toLinearMap ∘ₗ
        (T₀ : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] V) := by
    ext x <;> simp
  rw [this, LinearMap.coe_comp]
  exact ((LinearEquiv.refl ℝ F).prodCongr e.toLinearEquiv).bijective.comp h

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
        (bijective_prod_comp_of_bijective_prod e h)).symm (e.toLinearEquiv.detLineCongr c) := by
  rw [LinearMap.detLineEquivOfBijectiveProd_eq_trans_detLineCongr _ _ e.toLinearEquiv
    (fun _ ↦ rfl) h (bijective_prod_comp_of_bijective_prod e h), LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_apply_apply]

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
    (fun t ht ↦ bijective_prod_comp_of_bijective_prod e (hb t ht))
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

/-- `TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_crossing`
for a normed space of conditions: the augmented operators `(T t).prod g` form a path with a regular
crossing at `t₀`, and orientation transport along `T = fst ∘ (T t).prod g` commutes with the
composition law. -/
private theorem
    detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_crossing_of_normed
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {g : E →L[ℝ] W} (hat : a < t₀) (htb : t₀ < b) (hT : ContinuousOn T (uIcc a b))
    (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hb : ∀ t ∈ uIcc a b, t ≠ t₀ → Function.Bijective ((T t : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] W)))
    (hd : HasDerivAt T T' t₀)
    (hΓ : Function.Bijective (parameterToCoker ((T t₀).prod g)
      ((T'.prod 0) ∘L (LinearMap.ker ((T t₀).prod g : E →ₗ[ℝ] F × W)).subtypeL)))
    {c : detLine ℝ W} (hc : c ≠ 0) :
    detLineOrientationTransport a b hT hF (rayOfNeZero ℝ
        (((T a : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] W)
          (hb a left_mem_uIcc hat.ne)).symm c) ((LinearEquiv.map_ne_zero_iff _).2 hc)) =
      ((-1 : ℝˣ) ^ finrank ℝ (LinearMap.ker ((T t₀).prod g : E →ₗ[ℝ] F × W))) •
        rayOfNeZero ℝ (((T b : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] W)
          (hb b right_mem_uIcc htb.ne')).symm c) ((LinearEquiv.map_ne_zero_iff _).2 hc) := by
  -- The augmented operators form a continuous path of Fredholm operators, with derivative
  -- `T'.prod 0` at `t₀`, along which transport multiplies the generators given by bijectivity by
  -- `(-1) ^ k` across the regular crossing.
  exact detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_prod hT hF
    (hb a left_mem_uIcc hat.ne) (hb b right_mem_uIcc htb.ne') _
    (detLineOrientationTransport_rayOfNeZero_eq_neg_one_pow_smul hat htb _
      (fun t ht ↦ isFredholm_prod_iff.2 (hF t ht)) hb (hd.clm_prod (hasDerivAt_const t₀ g)) hΓ)
    hc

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
theorem detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_crossing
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
    ext x <;> rfl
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
      · rfl
      · simp only [Φ, ContinuousLinearEquiv.coe_prodCongr, comp_apply,
          ContinuousLinearMap.prod_apply, zero_apply, coe_prodMap', Prod.map_snd, map_zero]
    rw [hK, h0, hΦ, parameterToCoker_comp_bijective_iff]
    exact hΓ
  simp only [detLineEquivOfBijectiveProd_symm_eq_comp e]
  rw [← hK]
  exact
    detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_crossing_of_normed
      hat htb hT hF (fun t ht hne ↦ bijective_prod_comp_of_bijective_prod e (hb t ht hne)) hd hΓ'
      ((LinearEquiv.map_ne_zero_iff _).2 hc)

/-- **Complex signs across a regular crossing of augmented operators.** Under the hypotheses of
`TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_crossing`,
with `V` complex, orientation transport from `T a` to `T b` multiplies the complex sign of an
orientation relative to the conditions (`Module.Ray.complexAugmentationSign`) by `(-1) ^ k`, where
`k` is the dimension of the kernel of `(T t₀).prod g`. For a Cauchy–Riemann operator augmented by
the evaluation at points, the sign of a curve through the points changes at a crossing with a
one-dimensional kernel. -/
theorem complexAugmentationSign_detLineOrientationTransport_of_crossing [Module ℂ V]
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
  rw [detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_crossing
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

end TauCeti
