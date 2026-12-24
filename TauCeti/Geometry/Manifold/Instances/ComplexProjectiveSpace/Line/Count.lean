/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Submanifold
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.HyperplaneClass
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Evaluation
import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Linearization

/-!
# Counting the lines through two points that meet a hyperplane

Through two distinct points `p` and `q` of `CPⁿ⁺¹` there is one line, and it meets a hyperplane `H`
not containing them in one point. This file gives the count as a value of cohomology classes on a
fundamental class. The compact complex manifold of dimension `2 n + 3` on which it takes place is
the pointed line incidence correspondence `TauCeti.ComplexProjectiveSpace.pointedLineIncidence`, of
the planes `W` of `ℂⁿ⁺²` with three points of the line `ℙ(W)`. With `ev₀`, `ev₁`, `ev₂` the
evaluations at the three points, `x` the hyperplane class of `ℙⁿ⁺¹`
(`Projectivization.hyperplaneClass`) and the complex orientation,
`⟨ev₀^* x ⌣ (ev₁^* xⁿ⁺¹ ⌣ ev₂^* xⁿ⁺¹), [M]⟩ = 1`
(`TauCeti.ComplexProjectiveSpace.evalFundamentalClass_pointedLineIncidence_hyperplaneClass`). The
class `x` is dual to a hyperplane and `xⁿ⁺¹` to a point.

The class is a product of `2 n + 3` first Chern classes of pull-backs of `𝒪(1)`, so it counts the
common zeros of sections of these line bundles, provided that they are transverse
(`TauCeti.evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_ncard`). The sections used
are linear forms at one of the three points: `u₀ + u₁` at the first, the coordinates other than `u₀`
at the second and the coordinates other than `u₁` at the third. Their common zeros are the pointed
lines with first point on `H = {u₀ + u₁ = 0}`, second point `[e₀]` and third point `[e₁]`. There is
one of these (`TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`), and the
sections are transverse there because the evaluation is transverse to `H × {[e₀]} × {[e₁]}`
(`TauCeti.ComplexProjectiveSpace.comap_mfderiv_pointedLineEval_eq_bot`).

The manifold is not the space of three-pointed stable maps of degree one, which is its blow-up along
the locus where the three points coincide; the comparison of the two is not made here.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.pointedLineEvalAt`: the evaluation of the pointed line incidence
  correspondence at one of its points, with values in `ℙⁿ⁺¹`.

## Main results

* `TauCeti.ComplexProjectiveSpace.contMDiff_pointedLineEvalAt`: it is analytic.
* `TauCeti.ComplexProjectiveSpace.evalFundamentalClass_pointedLineIncidence_hyperplaneClass`: the
  count of the lines through two points marked on a hyperplane is `1`.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the count of
  lines through two points meeting a hyperplane).
-/

public section

noncomputable section

open Bundle Function Module MvPolynomial Projectivization Manifold CategoryTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {n : ℕ} {L : Type*}

/-! ### The evaluation at a marked point -/

/-- **The evaluation at the point labelled `l`** of the pointed line incidence correspondence of
`CPⁿ⁺¹`, read in `ℙⁿ⁺¹ = ℙ ℂ (Fin (n + 2) → ℂ)` through
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. -/
def pointedLineEvalAt (l : L) : C(pointedLineIncidence n L, ℙ ℂ (Fin (n + 1 + 1) → ℂ)) where
  toFun y := homeomorphProjectivization (n + 1) (y.val.2 l)
  continuous_toFun := (homeomorphProjectivization (n + 1)).continuous.comp
    ((continuous_apply l).comp (continuous_snd.comp continuous_subtypeVal))

/-- The evaluation at `l` sends `(W, x)` to the point `x l`. -/
@[simp]
theorem pointedLineEvalAt_apply (l : L) (y : pointedLineIncidence n L) :
    pointedLineEvalAt l y = homeomorphProjectivization (n + 1) (y.val.2 l) :=
  (rfl)

/-- The evaluation at a marked point is analytic on the incidence manifold. -/
theorem contMDiff_pointedLineEvalAt [Fintype L] (l : L) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin (2 * n + Fintype.card L) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) r
      (pointedLineEvalAt (n := n) l) :=
  (contMDiff_homeomorphProjectivization (n := n + 1) r).comp (contMDiff_apply.comp
    (contMDiff_snd.comp (isSmoothEmbedding_subtypeVal_pointedLineIncidence n L r).contMDiff))

/-! ### The configuration -/

/-- The linear form `u₀ + u₁` on `ℂⁿ⁺²`. -/
private def hyperplaneForm (n : ℕ) : Dual ℂ (Fin (n + 1 + 1) → ℂ) :=
  (LinearMap.proj 0 : (Fin (n + 1 + 1) → ℂ) →ₗ[ℂ] ℂ) + LinearMap.proj 1

private theorem hyperplaneForm_apply (u : Fin (n + 1 + 1) → ℂ) :
    hyperplaneForm n u = u 0 + u 1 :=
  rfl

/-- The marked point carrying the `k`-th condition: the first condition is on the first point, the
next `n + 1` on the second and the last `n + 1` on the third. -/
private def conditionLabel (n : ℕ) : Fin (n + 1 + n + 1 + 1) → Fin 3 :=
  Fin.cons 0 (Fin.append (fun _ : Fin (n + 1) ↦ 1) (fun _ : Fin (n + 1) ↦ 2) :
    Fin (n + 1 + (n + 1)) → Fin 3)

/-- The linear form of the `k`-th condition: `u₀ + u₁` for the first point, the coordinates other
than `u₀` for the second, and those other than `u₁` for the third. -/
private def conditionForm (n : ℕ) : Fin (n + 1 + n + 1 + 1) → MvPolynomial (Fin (n + 1 + 1)) ℂ :=
  Fin.cons (X 0 + X 1) (Fin.append (fun i : Fin (n + 1) ↦ X ((0 : Fin (n + 2)).succAbove i))
    (fun i : Fin (n + 1) ↦ X ((1 : Fin (n + 2)).succAbove i)) :
      Fin (n + 1 + (n + 1)) → MvPolynomial (Fin (n + 1 + 1)) ℂ)

/-- A property of all conditions is a property of those on each of the three points. -/
private theorem forall_condition_iff {p : Fin 3 → MvPolynomial (Fin (n + 1 + 1)) ℂ → Prop} :
    (∀ k, p (conditionLabel n k) (conditionForm n k)) ↔ p 0 (X 0 + X 1) ∧
      (∀ i : Fin (n + 1), p 1 (X ((0 : Fin (n + 2)).succAbove i))) ∧
        ∀ i : Fin (n + 1), p 2 (X ((1 : Fin (n + 2)).succAbove i)) := by
  rw [Fin.forall_fin_succ]
  refine and_congr Iff.rfl ?_
  refine (Fin.forall_fin_add (m := n + 1) (n := n + 1)
    (P := fun k ↦ p (conditionLabel n (Fin.succ k)) (conditionForm n (Fin.succ k)))).trans ?_
  simp only [conditionLabel, conditionForm, Fin.cons_succ, Fin.append_left, Fin.append_right]

private theorem isHomogeneous_conditionForm (k : Fin (n + 1 + n + 1 + 1)) :
    (conditionForm n k).IsHomogeneous 1 :=
  forall_condition_iff (p := fun _ P ↦ P.IsHomogeneous 1) |>.2
    ⟨(isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _), fun _ ↦ isHomogeneous_X ℂ _,
      fun _ ↦ isHomogeneous_X ℂ _⟩ k

/-- The section of `𝒪(1)` on `ℙⁿ⁺¹` defined by the linear form of the `k`-th condition. -/
private def formSection (k : Fin (n + 1 + n + 1 + 1)) :
    Cₛ^1⟮𝓘(ℂ, Fin (n + 1) → ℂ); ℂ, (twistCore (𝕜 := ℂ) (n := n + 1) ((1 : ℕ) : ℤ)).Fiber⟯ :=
  ⟨homogeneousSection 1 (conditionForm n k),
    contMDiff_homogeneousSection (isHomogeneous_conditionForm k) 1⟩

/-- The evaluation at a marked point as a `C¹` map of complex manifolds. -/
private def evalAt (l : Fin 3) :
    C^1⟮𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ), pointedLineIncidence n (Fin 3);
      𝓘(ℂ, Fin (n + 1) → ℂ), ℙ ℂ (Fin (n + 1 + 1) → ℂ)⟯ :=
  ⟨pointedLineEvalAt l, contMDiff_pointedLineEvalAt l 1⟩

/-- The section of the pull-back of `𝒪(1)` along the evaluation at the point of the `k`-th
condition, whose zeros are the pointed lines satisfying it. -/
private def conditionSection (k : Fin (n + 1 + n + 1 + 1)) :=
  (formSection (n := n) k).pullback (evalAt (conditionLabel n k))

private theorem conditionSection_apply (k : Fin (n + 1 + n + 1 + 1))
    (y : pointedLineIncidence n (Fin 3)) :
    conditionSection k y =
      homogeneousSection 1 (conditionForm n k) (pointedLineEvalAt (conditionLabel n k) y) :=
  (formSection k).pullback_apply (evalAt (conditionLabel n k)) y

/-- The common zeros of the sections are the lines whose first point lies on the hyperplane
`u₀ + u₁ = 0`, and whose second and third points are `[e₀]` and `[e₁]`. -/
private theorem conditionSection_eq_zero_iff (y : pointedLineIncidence n (Fin 3)) :
    (∀ k, conditionSection k y = 0) ↔
      homogeneousSection 1 (X 0 + X 1) (pointedLineEvalAt 0 y) = 0 ∧
      pointedLineEvalAt 1 y = Projectivization.mk ℂ (Pi.single 0 1) (by simp) ∧
      pointedLineEvalAt 2 y = Projectivization.mk ℂ (Pi.single 1 1) (by simp) := by
  refine (forall_congr' fun k ↦ Eq.congr_left (conditionSection_apply k y)).trans
    ((forall_condition_iff
      (p := fun l P ↦ homogeneousSection 1 P (pointedLineEvalAt l y) = 0)).trans ?_)
  rw [forall_homogeneousSection_X_eq_zero_iff, forall_homogeneousSection_X_eq_zero_iff]

/-- The linearization of a condition is that of the form, at the image of the tangent vector under
the evaluation. -/
private theorem sectionLinearization_conditionSection (k : Fin (n + 1 + n + 1 + 1))
    (y : pointedLineIncidence n (Fin 3))
    (v : TangentSpace 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) y) :
    sectionLinearization (F := ℂ) 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) id
        (conditionSection (n := n) k) y v =
      sectionLinearization (F := ℂ) (E := (twistCore (𝕜 := ℂ) (n := n + 1) ((1 : ℕ) : ℤ)).Fiber)
        𝓘(ℂ, Fin (n + 1) → ℂ) id (homogeneousSection 1 (conditionForm n k))
        (pointedLineEvalAt (conditionLabel n k) y)
        (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
          (pointedLineEvalAt (conditionLabel n k)) y v) := by
  have h₁ := sectionLinearization_pullback (formSection k) (evalAt (conditionLabel n k)) y
  have h₂ := sectionLinearization_comp (F := ℂ) (b := id) (s := formSection (n := n) k)
    (g := evalAt (conditionLabel n k)) (y := y)
    ((contMDiff_pointedLineEvalAt (n := n) (conditionLabel n k) 1 y).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_totalSpace_iff.mp
      ((formSection k).contMDiff _)).2.mdifferentiableAt one_ne_zero)
  exact DFunLike.congr_fun (h₁.trans h₂) v

/-- A tangent vector of `ℙⁿ⁺¹` at a point of the hyperplane `u₀ + u₁ = 0` killed by the
linearization of its section is the image of a vector of the hyperplane of `ℂⁿ⁺²`. -/
private theorem mem_map_mfderivMk_ker_hyperplaneForm {x : ℙ ℂ (Fin (n + 1 + 1) → ℂ)}
    {u : Fin (n + 1 + 1) → ℂ} (hu : u ≠ 0) (hx : x = Projectivization.mk ℂ u hu)
    (h₀ : homogeneousSection 1 (X 0 + X 1) x = 0) {ξ : TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ) x}
    (hξ : sectionLinearization (F := ℂ)
      (E := (twistCore (𝕜 := ℂ) (n := n + 1) ((1 : ℕ) : ℤ)).Fiber) 𝓘(ℂ, Fin (n + 1) → ℂ) id
      (homogeneousSection 1 (X 0 + X 1)) x ξ = 0) :
    ξ ∈ (LinearMap.ker (hyperplaneForm n)).map (mfderivMk u).toLinearMap := by
  subst hx
  have hP : (X 0 + X 1 : MvPolynomial (Fin (n + 1 + 1)) ℂ).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)
  obtain ⟨w, rfl⟩ := surjective_mfderivMk hu ξ
  have h := (sectionLinearization_homogeneousSection_mfderivMk_eq_zero_iff hP hu
    ((homogeneousSection_mk_eq_zero_iff hP u hu).1 h₀) w).1 hξ
  refine ⟨w, LinearMap.mem_ker.2 ?_, rfl⟩
  rw [hyperplaneForm_apply]
  simpa [fderiv_fun_add, fderiv_apply, differentiableAt_apply] using h

/-- The evaluation at the three points is the family of evaluations at each of them, so its
derivative is the family of their derivatives. -/
private theorem mfderiv_pointedLineEval_apply (y : pointedLineIncidence n (Fin 3))
    (v : TangentSpace 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) y) :
    mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineEval (n := n)) y v =
      (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
          (pointedLineEvalAt 0) y v,
        mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
          (pointedLineEvalAt 1) y v,
        mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
          (pointedLineEvalAt 2) y v) := by
  have hd (l : Fin 3) :=
    (contMDiff_pointedLineEvalAt (n := n) l 1 y).mdifferentiableAt one_ne_zero
  have h : pointedLineEval (n := n) =
      fun y ↦ (pointedLineEvalAt 0 y, pointedLineEvalAt 1 y, pointedLineEvalAt 2 y) :=
    funext pointedLineEval_apply
  rw [h, mfderiv_prodMk (hd 0) ((hd 1).prodMk (hd 2)), mfderiv_prodMk (hd 1) (hd 2)]
  rfl

private theorem mk_single_ne :
    Projectivization.mk ℂ (Pi.single 0 1 : Fin (n + 1 + 1) → ℂ) (by simp) ≠
      Projectivization.mk ℂ (Pi.single 1 1) (by simp) := by
  rw [Ne, mk_eq_mk_iff']
  rintro ⟨a, ha⟩
  simpa using congrFun ha 0

private theorem mk_single_notMem_projectivization {i : Fin (n + 1 + 1)} (hi : i = 0 ∨ i = 1) :
    Projectivization.mk ℂ (Pi.single i 1 : Fin (n + 1 + 1) → ℂ) (by simp) ∉
      (LinearMap.ker (hyperplaneForm n)).projectivization := by
  rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker, hyperplaneForm_apply]
  rcases hi with rfl | rfl <;> simp

private theorem mem_projectivization_ker_hyperplaneForm_iff {x : ℙ ℂ (Fin (n + 1 + 1) → ℂ)} :
    x ∈ (LinearMap.ker (hyperplaneForm n)).projectivization ↔
      homogeneousSection 1 (X 0 + X 1) x = 0 := by
  induction x using Projectivization.ind with | h v hv =>
  rw [Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker, hyperplaneForm_apply,
    homogeneousSection_mk_eq_zero_iff ((isHomogeneous_X ℂ _).add (isHomogeneous_X ℂ _)) v hv]
  simp

/-- The conditions are transverse: at their common zero only the zero tangent vector is killed by
all their linearizations. -/
private theorem eq_zero_of_forall_sectionLinearization_conditionSection
    {y : pointedLineIncidence n (Fin 3)} (hy : ∀ k, conditionSection k y = 0)
    {v : TangentSpace 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) y}
    (hv : ∀ k, sectionLinearization (F := ℂ) 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) id
      (conditionSection (n := n) k) y v = 0) : v = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := (conditionSection_eq_zero_iff y).1 hy
  -- The linearizations vanish on the images of the tangent vector under the three evaluations.
  obtain ⟨hv₀, hv₁, hv₂⟩ := (forall_condition_iff (p := fun l P ↦
    sectionLinearization (F := ℂ) (E := (twistCore (𝕜 := ℂ) (n := n + 1) ((1 : ℕ) : ℤ)).Fiber)
      𝓘(ℂ, Fin (n + 1) → ℂ) id (homogeneousSection 1 P) (pointedLineEvalAt l y)
      (mfderiv 𝓘(ℂ, Fin (2 * n + Fintype.card (Fin 3)) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
        (pointedLineEvalAt l) y v) = 0)).1 fun k ↦
      (sectionLinearization_conditionSection k y v).symm.trans (hv k)
  have hw₁ := eq_zero_of_forall_sectionLinearization_homogeneousSection_X
    (forall_homogeneousSection_X_eq_zero_iff.2 h₁) hv₁
  have hw₂ := eq_zero_of_forall_sectionLinearization_homogeneousSection_X
    (forall_homogeneousSection_X_eq_zero_iff.2 h₂) hv₂
  -- The point is the marked line through `[e₀]` and `[e₁]`.
  have hp := mk_single_notMem_projectivization (n := n) (.inl rfl)
  have hq := mk_single_notMem_projectivization (n := n) (.inr rfl)
  obtain ⟨y, hyI⟩ := y
  obtain ⟨v₀, hv₀', hA, hx₀, rfl⟩ := exists_eq_markedLinePoint_of_mem_pointedLineIncidence
    mk_single_ne hp hq hyI (mem_projectivization_ker_hyperplaneForm_iff.2 h₀) h₁ h₂
  have hind := linearIndependent_pair_iff_ne.2 (mk_single_ne (n := n))
  rw [Submodule.mem_projectivization_iff_rep_mem, LinearMap.mem_ker] at hp hq
  have hinj := (mk_mem_markedLineSpace_iff hv₀').1 hx₀
  have hu := markedLine_ne_zero hind hp hq (t := Pi.single 1 1) (by simp)
  have hx : pointedLineEvalAt 0 ⟨markedLinePoint ⟨_, hx₀⟩, hyI⟩ = Projectivization.mk ℂ _ hu := by
    rw [pointedLineEvalAt_apply, homeomorphProjectivization_markedLinePoint_snd_zero,
      markedLineEval_mk hv₀' hinj, Projectivization.map_mk]
    simp only [hA]
  -- So the derivative of the evaluation at three points sends the vector into the tangent space of
  -- `H × {[e₀]} × {[e₁]}`, to which it is transverse.
  have hbot := comap_mfderiv_pointedLineEval_eq_bot (n := n) (by simp)
    (isSmoothEmbedding_subtypeVal_pointedLineIncidence n (Fin 3) 1) one_ne_zero hind hp hq hv₀' hA
  refine (Submodule.eq_bot_iff _).1 hbot v (Submodule.mem_comap.2 ?_)
  rw [ContinuousLinearMap.coe_coe, mfderiv_pointedLineEval_apply]
  exact ⟨mem_map_mfderivMk_ker_hyperplaneForm hu hx h₀ hv₀, Prod.ext hw₁ hw₂⟩

/-- Exactly one pointed line satisfies the conditions. -/
private theorem exists_setOf_conditionSection_eq_singleton :
    ∃ y, {y : pointedLineIncidence n (Fin 3) | ∀ k, conditionSection k y = 0} = {y} := by
  obtain ⟨y, ⟨hy, h₀, h₁, h₂⟩, huniq⟩ := existsUnique_mem_pointedLineIncidence (n := n)
    mk_single_ne (mk_single_notMem_projectivization (.inl rfl))
      (mk_single_notMem_projectivization (.inr rfl))
  refine ⟨⟨y, hy⟩, Set.ext fun z ↦ (conditionSection_eq_zero_iff z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hz₀, hz₁, hz₂⟩
    exact Subtype.ext (huniq z.val
      ⟨z.property, mem_projectivization_ker_hyperplaneForm_iff.2 hz₀, hz₁, hz₂⟩)
  · rintro rfl
    exact ⟨mem_projectivization_ker_hyperplaneForm_iff.1 h₀, h₁, h₂⟩

/-! ### The count -/

/-- The classes of the conditions multiply to `ev₀^* x ⌣ (ev₁^* xⁿ⁺¹ ⌣ ev₂^* xⁿ⁺¹)`. -/
private theorem degreeTwoCupMultilinear_firstChernClass_condition :
    ((TopCat.of (pointedLineIncidence n (Fin 3))).degreeTwoCupMultilinear (n + 1 + n + 1)
      fun k ↦ firstChernClass ℂ (⇑(ContinuousMap.ofClass (evalAt (conditionLabel n k))) *ᵖ
        (twistCore (𝕜 := ℂ) (n := n + 1) ((1 : ℕ) : ℤ)).Fiber)) =
      (TopCat.of (pointedLineIncidence n (Fin 3))).singularCup ℤ
        (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
        2 (2 * (n + 1 + n) + 2) (2 * (n + 1 + n + 1) + 2) (by ring)
        (TopCat.singularCohomologyMap (TopCat.ofHom (pointedLineEvalAt 0)) 2
          (hyperplaneClass (n + 1)))
        ((TopCat.of (pointedLineIncidence n (Fin 3))).singularCup ℤ
          (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
          (2 * n + 2) (2 * n + 2) (2 * (n + 1 + n) + 2) (by ring)
          (TopCat.singularCohomologyMap (TopCat.ofHom (pointedLineEvalAt 1)) (2 * n + 2)
            ((TopCat.of (ℙ ℂ (Fin (n + 1 + 1) → ℂ))).degreeTwoCupMultilinear n
              fun _ ↦ hyperplaneClass (n + 1)))
          (TopCat.singularCohomologyMap (TopCat.ofHom (pointedLineEvalAt 2)) (2 * n + 2)
            ((TopCat.of (ℙ ℂ (Fin (n + 1 + 1) → ℂ))).degreeTwoCupMultilinear n
              fun _ ↦ hyperplaneClass (n + 1)))) := by
  have hc : (fun k ↦ firstChernClass ℂ (⇑(ContinuousMap.ofClass (evalAt (conditionLabel n k))) *ᵖ
        (twistCore (𝕜 := ℂ) (n := n + 1) ((1 : ℕ) : ℤ)).Fiber)) =
      fun k ↦ TopCat.singularCohomologyMap (TopCat.ofHom (pointedLineEvalAt (conditionLabel n k)))
        2 (hyperplaneClass (n + 1)) :=
    funext fun k ↦ (firstChernClass_pullback _).trans
      (congrArg _ (hyperplaneClass_def (n + 1)).symm)
  rw [hc, TopCat.degreeTwoCupMultilinear_succ_apply,
    TopCat.singularCohomologyMap_degreeTwoCupMultilinear,
    TopCat.singularCohomologyMap_degreeTwoCupMultilinear, ← TopCat.degreeTwoCupMultilinear_append]
  congr 2
  funext k
  refine Fin.addCases (m := n + 1) (n := n + 1) (fun i ↦ ?_) (fun i ↦ ?_) k
  · simp only [Fin.tail, conditionLabel, Fin.cons_succ, Fin.append_left]
  · simp only [Fin.tail, conditionLabel, Fin.cons_succ, Fin.append_right]

/-- **There is one line through two points, marked at its point on a hyperplane.** On the compact
complex manifold of planes of `ℂⁿ⁺²` with three points of their line in `ℙⁿ⁺¹`, with its complex
orientation, the class `ev₀^* x ⌣ (ev₁^* xⁿ⁺¹ ⌣ ev₂^* xⁿ⁺¹)` takes the value `1` on the fundamental
class. Here `x` is the hyperplane class, dual to a hyperplane, and `xⁿ⁺¹` is dual to a point. -/
theorem evalFundamentalClass_pointedLineIncidence_hyperplaneClass (n : ℕ) :
    ((((complexManifoldOrientation (Fin (2 * n + Fintype.card (Fin 3)) → ℂ)
        (pointedLineIncidence n (Fin 3))).reindex (finCongr (by
          rw [finrank_fin_fun, Fintype.card_fin]; ring))).toHomologicalOrientation
            (n := 2 * (n + 1 + n + 1) + 1) (by
              rw [finrank_real_of_complex, finrank_fin_fun, Fintype.card_fin]; ring)
        ).evalFundamentalClass
        (by rw [finrank_real_of_complex, finrank_fin_fun, Fintype.card_fin]; ring)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
        ((TopCat.of (pointedLineIncidence n (Fin 3))).singularCup ℤ
          (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
          2 (2 * (n + 1 + n) + 2) (2 * (n + 1 + n + 1) + 2) (by ring)
          (TopCat.singularCohomologyMap (TopCat.ofHom (pointedLineEvalAt 0)) 2
            (hyperplaneClass (n + 1)))
          ((TopCat.of (pointedLineIncidence n (Fin 3))).singularCup ℤ
            (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
            (2 * n + 2) (2 * n + 2) (2 * (n + 1 + n) + 2) (by ring)
            (TopCat.singularCohomologyMap (TopCat.ofHom (pointedLineEvalAt 1)) (2 * n + 2)
              ((TopCat.of (ℙ ℂ (Fin (n + 1 + 1) → ℂ))).degreeTwoCupMultilinear n
                fun _ ↦ hyperplaneClass (n + 1)))
            (TopCat.singularCohomologyMap (TopCat.ofHom (pointedLineEvalAt 2)) (2 * n + 2)
              ((TopCat.of (ℙ ℂ (Fin (n + 1 + 1) → ℂ))).degreeTwoCupMultilinear n
                fun _ ↦ hyperplaneClass (n + 1)))))).down = 1 := by
  obtain ⟨y, hZ⟩ := exists_setOf_conditionSection_eq_singleton (n := n)
  have h := evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_ncard
    (r := n + 1 + n + 1) (F := fun _ ↦ ℂ)
    (L := fun k ↦ ⇑(ContinuousMap.ofClass (evalAt (conditionLabel n k))) *ᵖ
        (twistCore (𝕜 := ℂ) (n := n + 1) ((1 : ℕ) : ℤ)).Fiber)
    (σ := fun k ↦ conditionSection k)
    (by rw [finrank_fin_fun, Fintype.card_fin]; ring) (fun _ ↦ finrank_self ℂ)
    (fun k ↦ (conditionSection k).contMDiff.continuous)
    (fun y _ k ↦ ((conditionSection k).contMDiff y).mdifferentiableAt one_ne_zero)
    (fun y hy v hv ↦ eq_zero_of_forall_sectionLinearization_conditionSection hy hv)
    (hZ ▸ Set.finite_singleton y)
  have hncard := h.trans
    (congrArg (fun Z : Set (pointedLineIncidence n (Fin 3)) ↦ (Z.ncard : ℤ)) hZ)
  rw [degreeTwoCupMultilinear_firstChernClass_condition, Set.ncard_singleton, Nat.cast_one]
    at hncard
  exact hncard

end TauCeti.ComplexProjectiveSpace
