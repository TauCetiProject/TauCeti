/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Comp.Family
public import TauCeti.LinearAlgebra.Determinant.Complex.Augmentation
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
path; the complex sign is then the sign of the curve through the points.

## Main results

* `TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm`: transport
  along a path of bijective augmented operators commutes with the identifications
  `det (T t) ≃ det V`.
* `TauCeti.complexAugmentationSign_detLineOrientationTransport`: transport along such a path keeps
  the complex sign of an orientation relative to the conditions.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix A.2 (determinant line bundles).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (curves through fixed points and their signs).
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

/-- `TauCeti.detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm` for a
normed space of conditions, read through the composition law for `T t = fst ∘ (T t).prod g`. -/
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
  -- The augmented operators form a continuous path of invertible operators.
  let P : ℝ → E →L[ℝ] F × W := fun t ↦ (T t).prod g
  have hP : ContinuousOn P (uIcc a b) :=
    (prodₗᵢ ℝ).continuous.comp_continuousOn (hT.prodMk continuousOn_const)
  have hinv (t : ℝ) (ht : t ∈ uIcc a b) : (P t).IsInvertible :=
    isInvertible_iff_bijective.2 (hb t ht)
  -- The projection `F × W → F` is Fredholm, since `T a = fst ∘ P a` and `P a` are.
  have hfst : IsFredholm (ContinuousLinearMap.fst ℝ F W) :=
    ((hinv a left_mem_uIcc).isFredholm.comp_iff_left).1 (hF a left_mem_uIcc)
  have hw : (LinearMap.detLineFstEquiv ℝ F W).symm c ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hc
  -- Transport carries the generators of `det (P t)` given by bijectivity to each other, and is
  -- the identity along the constant path `fst`.
  have htr := detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijective_symm_one hP hinv
  have htr' : detLineOrientationTransport a b continuousOn_const (fun _ _ ↦ hfst)
      (rayOfNeZero ℝ _ hw) = rayOfNeZero ℝ _ hw := by
    rw [detLineOrientationTransport_const]
    rfl
  have := (hinv a left_mem_uIcc).isFredholm.finite_ker
  have := (hinv a left_mem_uIcc).isFredholm.finite_coker
  have := (hinv b right_mem_uIcc).isFredholm.finite_ker
  have := (hinv b right_mem_uIcc).isFredholm.finite_coker
  have := hfst.finite_ker
  have := hfst.finite_coker
  -- Transport along `T = fst ∘ P` commutes with the composition law; `fun t ↦ fst ∘L P t` is the
  -- path `T` by definition.
  have := (hF a left_mem_uIcc).finite_ker
  have := (hF a left_mem_uIcc).finite_coker
  have := (hF b right_mem_uIcc).finite_ker
  have := (hF b right_mem_uIcc).finite_coker
  simp only [detLineEquivOfBijectiveProd_symm_eq_neg_one_pow_smul]
  exact detLineOrientationTransport_clm_comp (f := P) (g := fun _ ↦ ContinuousLinearMap.fst ℝ F W)
    hP continuousOn_const (fun t ht ↦ (hinv t ht).isFredholm) (fun _ _ ↦ hfst)
    ((LinearEquiv.map_ne_zero_iff _).2 one_ne_zero) hw
    ((LinearEquiv.map_ne_zero_iff _).2 one_ne_zero) hw htr htr'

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
  let e : V ≃ₗ[ℝ] (Fin (finrank ℝ V) → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let g' : E →L[ℝ] Fin (finrank ℝ V) → ℝ :=
    (LinearMap.toContinuousLinearMap (e : V →ₗ[ℝ] Fin (finrank ℝ V) → ℝ)).comp g
  have hg' (x : E) : g' x = e (g x) := rfl
  have hb' (t : ℝ) (ht : t ∈ uIcc a b) :
      Function.Bijective ((T t : E →ₗ[ℝ] F).prod (g' : E →ₗ[ℝ] Fin (finrank ℝ V) → ℝ)) := by
    have : (T t : E →ₗ[ℝ] F).prod (g' : E →ₗ[ℝ] Fin (finrank ℝ V) → ℝ) =
        ((LinearEquiv.refl ℝ F).prodCongr e).toLinearMap ∘ₗ
          (T t : E →ₗ[ℝ] F).prod (g : E →ₗ[ℝ] V) := by
      ext x <;> simp [hg']
    rw [this, LinearMap.coe_comp]
    exact ((LinearEquiv.refl ℝ F).prodCongr e).bijective.comp (hb t ht)
  have hE (t : ℝ) (ht : t ∈ uIcc a b) :
      ((T t : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V) (hb t ht)).symm c =
        ((T t : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g' : E →ₗ[ℝ] Fin (finrank ℝ V) → ℝ)
          (hb' t ht)).symm (e.detLineCongr c) := by
    rw [LinearMap.detLineEquivOfBijectiveProd_eq_trans_detLineCongr _ _ e hg' (hb t ht) (hb' t ht),
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
  have hc' : e.detLineCongr c ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hc
  simp only [hE a left_mem_uIcc, hE b right_mem_uIcc]
  exact detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm_of_normed hT hF
    hb' hc'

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
  induction o using Module.Ray.ind with | h z hz => ?_
  -- Write `z` as the element corresponding to `c ∈ det V`.
  set c := (T a : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V) (hb a left_mem_uIcc) z
  have hc : c ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hz
  have hray : rayOfNeZero ℝ z hz = rayOfNeZero ℝ (((T a : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd
      (g : E →ₗ[ℝ] V) (hb a left_mem_uIcc)).symm c) ((LinearEquiv.map_ne_zero_iff _).2 hc) := by
    simp only [c, LinearEquiv.symm_apply_apply]
  rw [hray, detLineOrientationTransport_rayOfNeZero_detLineEquivOfBijectiveProd_symm hT hF hb hc]
  -- At both ends the sign is `1` exactly when `c` is complex positive.
  set Ea := (T a : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V) (hb a left_mem_uIcc)
  set Eb := (T b : E →ₗ[ℝ] F).detLineEquivOfBijectiveProd (g : E →ₗ[ℝ] V) (hb b right_mem_uIcc)
  have hza : Ea.symm c ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hc
  have hzb : Eb.symm c ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hc
  have ha := Module.Ray.complexAugmentationSign_rayOfNeZero_eq_one_iff (hb a left_mem_uIcc) hza
  have hb' := Module.Ray.complexAugmentationSign_rayOfNeZero_eq_one_iff (hb b right_mem_uIcc) hzb
  rw [LinearEquiv.apply_symm_apply] at ha hb'
  exact Module.Ray.complexAugmentationSign_eq_of_eq_one_iff (hb a left_mem_uIcc)
    (hb b right_mem_uIcc) (hb'.trans ha.symm)

end TauCeti
