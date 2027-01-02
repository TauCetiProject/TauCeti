/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.OrientationCharacter
public import TauCeti.AlgebraicTopology.Singular.HomeomorphAction
public import TauCeti.Geometry.Manifold.IntersectionNumber.Diagonal.Pairing
public import TauCeti.Topology.Algebra.ConstMulAction.HomeomorphHom
import TauCeti.AlgebraicTopology.Singular.CompactSupport

/-!
# The equivariant intersection pairing

Let a group `π` act properly discontinuously on a connected orientable smooth `n`-manifold `X`,
`n ≠ 0`, which need not be compact, and let `p + q = n`. The **equivariant intersection pairing** of
`a ∈ Hₚ(X; ℤ)` and `b ∈ H_q(X; ℤ)` is the element

  `λ(a, b) = ∑_{h ∈ π} (a · h_* b) h`

of the group ring `ℤ[π]`, where `·` is the intersection pairing
(`TauCeti.HomologicalOrientation.diagonalPairing`) and `h_*` is the action of `h` on homology
(`Homeomorph.singularHomologyAction`). For `n = 2p` it is Wall's pairing on the middle homology of
the universal cover of a manifold with fundamental group `π`, applied to the images of immersed
spheres with a path to the base point.

The group ring carries the involution `h⋆ = w(h) h⁻¹` of an orientation character
`w : π →* ℤˣ` (`TauCeti.TwistedGroupRing`), where `h` multiplies the orientation of `X` by `w h`.
The pairing is `ℤ`-bilinear, and with `b · h = h⁻¹_* b` it satisfies
`λ(a, b · h) = λ(a, b) h`, `λ(a · h, b) = h⋆ λ(a, b)` and `λ(b, a) = (-1) ^ (p * q) λ(a, b)⋆`. When
`a` and `b` are images of fundamental classes under maps with finitely many coincidences, the
coefficients of `λ(a, b)` count the coincidences with their local intersection indices; for compact
`X` and `p = q` the coefficients are intersection numbers.

## Main definitions

* `TauCeti.HomologicalOrientation.equivariantIntersectionPairing`: the pairing `λ(a, b)`.

## Main results

* `TauCeti.HomologicalOrientation.equivariantIntersectionPairing_smul_right` and
  `equivariantIntersectionPairing_smul_left`: the translation laws.
* `TauCeti.HomologicalOrientation.equivariantIntersectionPairing_comm`: the graded hermitian law.
* `TauCeti.HomologicalOrientation.equivariantIntersectionPairing_neg`: reversing the orientation
  negates the pairing.
* `TauCeti.HomologicalOrientation.coeff_equivariantIntersectionPairing_map_intFundamentalClass`:
  the coefficients count coincidences.
* `TauCeti.HomologicalOrientation.`
  `coeff_equivariantIntersectionPairing_map_intFundamentalClass_of_homotopic`: the same count for a
  perturbation of the pair of maps.
* `TauCeti.HomologicalOrientation.coeff_equivariantIntersectionPairing_eq_intersectionPairing`: the
  coefficients for compact `X`.

## Provenance

`coeff_equivariantIntersectionPairing_map_intFundamentalClass`,
`equivariantIntersectionPairing_comm` and `equivariantIntersectionPairing_smul_right` correspond to
`intersectionSum`, `intersectionSum_swap` and `intersectionSum_translate_right` in
`Novikov/WallSurgery/Even/Defs.lean` and `Novikov/WallSurgery/Even/Intersections.lean` of
`novikov-conjecture` (https://github.com/FireflySentinel/novikov-conjecture), with different
statements and proofs.

## References

* C. T. C. Wall, *Surgery on compact manifolds*, second edition (1999), §5, Theorem 5.2.
* A. Ranicki, *Algebraic and geometric surgery* (2002), §11.1.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module MonoidalCategory Set Topology

namespace TauCeti

namespace HomologicalOrientation

open scoped _root_.Manifold ContDiff

variable {π : Type*} {X : Type} [TopologicalSpace X] [Group π] [MulAction π X]
  [ContinuousConstSMul π X]

variable {EX H : Type} [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace H]
  (I : ModelWithCorners ℝ EX H) [I.Boundaryless] [ChartedSpace H X] [IsManifold I ∞ X]
  [Orientable I X] [ChartedSpace EX X] (w : π →* ℤˣ) [ProperlyDiscontinuousSMul π X]

section Pairing

variable {n p q : ℕ} (oX : HomologicalOrientation X EX n) (hn : finrank ℝ EX = n) (hn0 : n ≠ 0)

/-- Only finitely many translates of a homology class meet another one. -/
private theorem finite_support_diagonalPairing_smul (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    (Function.support fun g : π ↦ oX.diagonalPairing I hn hn0 h a
      (Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
        (MulAction.toHomeomorphHom π X g) b)).Finite := by
  obtain ⟨K, hK, a', rfl⟩ := exists_isCompact_singularHomologyMap_subtypeVal_eq
    (𝟙_ (ModuleCat.{0} ℤ)) p a
  obtain ⟨L, hL, b', rfl⟩ := exists_isCompact_singularHomologyMap_subtypeVal_eq
    (𝟙_ (ModuleCat.{0} ℤ)) q b
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := π) hL hK).subset
    fun g hg ↦ by_contra fun hempty ↦ hg ?_
  dsimp only
  rw [Homeomorph.singularHomologyAction_smul_map]
  refine oX.diagonalPairing_eq_zero_of_disjoint I hn hn0 h
    (disjoint_left.2 fun x hx hx' ↦ hempty ?_) a' b'
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨z, hz⟩ := hx'
  exact ⟨y, ⟨z, z.property, hz⟩, y.property⟩

/-- The element `∑_g (a · g_* b) g` of the group ring. -/
private def equivariantElement (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) : TwistedGroupRing π w :=
  (TwistedGroupRing.toMonoidAlgebra w).symm <| MonoidAlgebra.ofCoeff <|
    Finsupp.ofSupportFinite _ (finite_support_diagonalPairing_smul I oX hn hn0 h a b)

private theorem coeff_equivariantElement (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) (g : π) :
    (TwistedGroupRing.toMonoidAlgebra w (equivariantElement I w oX hn hn0 h a b)).coeff g =
      oX.diagonalPairing I hn hn0 h a
        (Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
        (MulAction.toHomeomorphHom π X g) b) := by
  rw [equivariantElement, RingEquiv.apply_symm_apply, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.ofSupportFinite_coe]

/-- **The equivariant intersection pairing** `λ(a, b) = ∑_{g ∈ π} (a · g_* b) g ∈ ℤ[π]` of
`Hₚ(X; ℤ)` and `H_q(X; ℤ)`, for an oriented `n`-manifold `X` with `p + q = n` on which `π` acts
properly discontinuously. It takes values in the group ring with the involution of the orientation
character `w`. -/
def equivariantIntersectionPairing (h : p + q = n) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)
      →ₗ[ℤ] ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X) →ₗ[ℤ] TwistedGroupRing π w :=
  LinearMap.mk₂ ℤ (equivariantElement I w oX hn hn0 h)
    (fun a a' b ↦ (TwistedGroupRing.toMonoidAlgebra w).injective <| MonoidAlgebra.ext <|
      Finsupp.ext fun g ↦ by
        simp [coeff_equivariantElement, map_add, LinearMap.add_apply, MonoidAlgebra.coeff_add])
    (fun k a b ↦ (TwistedGroupRing.toMonoidAlgebra w).injective <| MonoidAlgebra.ext <|
      Finsupp.ext fun g ↦ by
        rw [map_zsmul, MonoidAlgebra.coeff_smul, smul_apply, coeff_equivariantElement,
          coeff_equivariantElement]
        exact (oX.diagonalPairing I hn hn0 h).map_smul₂ k a _)
    (fun a b b' ↦ (TwistedGroupRing.toMonoidAlgebra w).injective <| MonoidAlgebra.ext <|
      Finsupp.ext fun g ↦ by
        simp [coeff_equivariantElement, map_add, MonoidAlgebra.coeff_add])
    (fun k a b ↦ (TwistedGroupRing.toMonoidAlgebra w).injective <| MonoidAlgebra.ext <|
      Finsupp.ext fun g ↦ by
        rw [map_zsmul, MonoidAlgebra.coeff_smul, smul_apply, coeff_equivariantElement,
          coeff_equivariantElement]
        exact (congrArg (oX.diagonalPairing I hn hn0 h a)
          ((Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
            (MulAction.toHomeomorphHom π X g)).map_smul k b)).trans
              ((oX.diagonalPairing I hn hn0 h a).map_smul k _))

/-- The coefficient of `λ(a, b)` at `g` is the intersection number `a · g_* b`. -/
@[simp]
theorem coeff_equivariantIntersectionPairing (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) (g : π) :
    (TwistedGroupRing.toMonoidAlgebra w
        (equivariantIntersectionPairing I w oX hn hn0 h a b)).coeff g =
      oX.diagonalPairing I hn hn0 h a
        (Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
        (MulAction.toHomeomorphHom π X g) b) :=
  coeff_equivariantElement I w oX hn hn0 h a b g

/-- **Reversing the orientation** negates the equivariant intersection pairing. -/
@[simp]
theorem equivariantIntersectionPairing_neg (h : p + q = n) :
    equivariantIntersectionPairing I w (-oX) hn hn0 h =
      -equivariantIntersectionPairing I w oX hn hn0 h := by
  refine LinearMap.ext₂ fun a b ↦ (TwistedGroupRing.toMonoidAlgebra w).injective
    (MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_))
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, MonoidAlgebra.coeff_neg,
    _root_.neg_apply, coeff_equivariantIntersectionPairing,
    coeff_equivariantIntersectionPairing, diagonalPairing_neg, LinearMap.neg_apply,
    LinearMap.neg_apply]

/-- **Translating the second class**: `λ(a, b · g) = λ(a, b) g`, where `b · g = g⁻¹_* b`. -/
theorem equivariantIntersectionPairing_smul_right (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) (g : π) :
    equivariantIntersectionPairing I w oX hn hn0 h a
      (Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
        (MulAction.toHomeomorphHom π X g⁻¹) b) =
      equivariantIntersectionPairing I w oX hn hn0 h a b *
        (TwistedGroupRing.toMonoidAlgebra w).symm (MonoidAlgebra.single g 1) := by
  refine (TwistedGroupRing.toMonoidAlgebra w).injective ?_
  rw [map_mul, RingEquiv.apply_symm_apply]
  refine MonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, coeff_equivariantIntersectionPairing,
    coeff_equivariantIntersectionPairing, ← mul_apply_eq_comp, ← map_mul, ← map_mul]

variable (hw : ∀ (g : π) (x : X),
  oX.localIndex oX ⟨fun y ↦ g • y, continuous_const_smul g⟩ x = w g)

omit [ProperlyDiscontinuousSMul π X] in
include hw in
/-- Translating both classes by `g` multiplies their intersection number by `w g`. -/
private theorem diagonalPairing_smul_smul (h : p + q = n) (g : π)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    oX.diagonalPairing I hn hn0 h
        (Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) p
        (MulAction.toHomeomorphHom π X g) a)
        (Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
        (MulAction.toHomeomorphHom π X g) b) =
      w g * oX.diagonalPairing I hn hn0 h a b := by
  have ht : (MulAction.toHomeomorphHom π X g).toContinuousMap =
      ⟨fun y ↦ g • y, continuous_const_smul g⟩ :=
    ContinuousMap.ext fun x ↦ MulAction.toHomeomorphHom_apply g x
  rw [Homeomorph.singularHomologyAction_apply, Homeomorph.singularHomologyAction_apply]
  exact oX.diagonalPairing_map_map I hn hn0 I oX hn h (t := _)
    (MulAction.toHomeomorphHom π X g).injective (u := w g) (fun x ↦ by rw [ht]; exact hw g x) a b

include hw in
/-- **Translating the first class**: `λ(a · g, b) = g⋆ λ(a, b)`, where `a · g = g⁻¹_* a` and
`g⋆ = w(g) g⁻¹`. -/
theorem equivariantIntersectionPairing_smul_left (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) (g : π) :
    equivariantIntersectionPairing I w oX hn hn0 h
      (Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) p
        (MulAction.toHomeomorphHom π X g⁻¹) a) b =
      star ((TwistedGroupRing.toMonoidAlgebra w).symm (MonoidAlgebra.single g 1)) *
        equivariantIntersectionPairing I w oX hn hn0 h a b := by
  refine (TwistedGroupRing.toMonoidAlgebra w).injective ?_
  rw [TwistedGroupRing.star_toMonoidAlgebra_symm_single, map_mul, RingEquiv.apply_symm_apply,
    mul_one]
  refine MonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [MonoidAlgebra.coeff_single_mul_apply, inv_inv,
    coeff_equivariantIntersectionPairing, coeff_equivariantIntersectionPairing]
  have hb : Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
        (MulAction.toHomeomorphHom π X k) b =
      Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
        (MulAction.toHomeomorphHom π X g⁻¹)
          (Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
            (MulAction.toHomeomorphHom π X (g * k)) b) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel_left]
  rw [hb, diagonalPairing_smul_smul I w oX hn hn0 hw, map_inv, Int.units_inv_eq_self]

include hw in
/-- **The equivariant intersection pairing is graded hermitian**:
`λ(b, a) = (-1) ^ (p * q) λ(a, b)⋆`. -/
theorem equivariantIntersectionPairing_comm (h : p + q = n) (h' : q + p = n)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) :
    equivariantIntersectionPairing I w oX hn hn0 h' b a =
      (-1 : ℤ) ^ (p * q) • star (equivariantIntersectionPairing I w oX hn hn0 h a b) := by
  refine (TwistedGroupRing.toMonoidAlgebra w).injective
    (MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_))
  rw [map_zsmul, MonoidAlgebra.coeff_smul, smul_apply, TwistedGroupRing.toMonoidAlgebra_star,
    MonoidAlgebra.coeff_charTwist, MonoidAlgebra.coeff_star, star_trivial,
    coeff_equivariantIntersectionPairing, coeff_equivariantIntersectionPairing, smul_eq_mul]
  have hb : b = Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
        (MulAction.toHomeomorphHom π X g)
          (Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) q
            (MulAction.toHomeomorphHom π X g⁻¹) b) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
      FunLike.coe_one_eq_id, id_eq]
  conv_lhs => rw [hb]
  rw [diagonalPairing_smul_smul I w oX hn hn0 hw, oX.diagonalPairing_comm I hn hn0 h h' a]
  ring

/-- **The coefficients for compact `X`**: in the middle dimension the coefficient of `λ(a, b)` at
`g` is the intersection number `a · g_* b` defined through Poincaré duality. -/
theorem coeff_equivariantIntersectionPairing_eq_intersectionPairing [CompactSpace X]
    (h : p + p = n)
    (a b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).obj
      (TopCat.of X)) (g : π) :
    (TwistedGroupRing.toMonoidAlgebra w
        (equivariantIntersectionPairing I w oX hn hn0 h a b)).coeff g =
      oX.intersectionPairing hn h a
        (Homeomorph.singularHomologyAction (X := X) (𝟙_ (ModuleCat.{0} ℤ)) p
        (MulAction.toHomeomorphHom π X g) b) := by
  rw [coeff_equivariantIntersectionPairing, oX.diagonalPairing_eq_intersectionPairing I hn hn0 h]

end Pairing

section FundamentalClass

variable {p q : ℕ} (oX : HomologicalOrientation X EX (p + q)) (hn : finrank ℝ EX = p + q)
  (hn0 : p + q ≠ 0) {M N EM EN : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [FiniteDimensional ℝ EN] [ChartedSpace EN N] [ChartedSpace (EM × EN) (M × N)]
  (oM : HomologicalOrientation M EM p) (oN : HomologicalOrientation N EN q)
  (hM : finrank ℝ EM = p) (hN : finrank ℝ EN = q)

/-- **The coefficients count the coincidences of any perturbation**: for maps `f : M → X` and
`g : N → X` of closed oriented manifolds, the coefficient of `λ(f_*[M], g_*[N])` at `h` is
`(-1) ^ q` times the sum of the local intersection indices of `a` and `b`, when `(a, b)` is
homotopic to `f × h • g` and `a` and `b` have finitely many coincidences. -/
theorem coeff_equivariantIntersectionPairing_map_intFundamentalClass_of_homotopic (f : C(M, X))
    (g : C(N, X)) (h : π) {a b : C(M × N, X)} (hab : (f.prodMap (h • g)).Homotopic (a.prodMk b))
    (hfin : {x | a x = b x}.Finite) :
    (TwistedGroupRing.toMonoidAlgebra w (equivariantIntersectionPairing I w oX hn hn0 rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (oN.intFundamentalClass hN)))).coeff h =
      (-1) ^ q * ∑ᶠ x, (oM.prod hM oN).intersectionIndex oX a b x := by
  rw [coeff_equivariantIntersectionPairing, Homeomorph.singularHomologyAction_smul_map]
  exact oX.diagonalPairing_map_intFundamentalClass_of_homotopic I hn hn0 oM oN hM hN f (h • g) hab
    hfin

/-- **The coefficients count coincidences**: for maps `f : M → X` and `g : N → X` of closed oriented
manifolds such that `f` and `h • g` have finitely many coincidences, the coefficient of
`λ(f_*[M], g_*[N])` at `h` is `(-1) ^ q` times the sum of their local intersection indices. -/
theorem coeff_equivariantIntersectionPairing_map_intFundamentalClass (f : C(M, X)) (g : C(N, X))
    (h : π) (hfin : {x : M × N | f x.1 = h • g x.2}.Finite) :
    (TwistedGroupRing.toMonoidAlgebra w (equivariantIntersectionPairing I w oX hn hn0 rfl
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom f)).hom (oM.intFundamentalClass hM))
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom g)).hom (oN.intFundamentalClass hN)))).coeff h =
      (-1) ^ q *
        ∑ᶠ x, (oM.prod hM oN).intersectionIndex oX (f.comp .fst) ((h • g).comp .snd) x :=
  oX.coeff_equivariantIntersectionPairing_map_intFundamentalClass_of_homotopic I w hn hn0 oM oN hM
    hN f g h (a := f.comp .fst) (b := (h • g).comp .snd) (.refl _) hfin

end FundamentalClass

end HomologicalOrientation

end TauCeti
