/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.HopfLine
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.FirstChernClass
import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.FirstChernClass

/-!
# The transition class of a circle bundle is its first Chern class up to one universal sign

A smooth principal circle bundle `P` over a compact manifold `M` has two integral classes of degree
two: the transition class `τ(P)` (`TauCeti.circleBundleTransitionClass`), the image of its
transition cocycle under the connecting map of the exponential sequence, and the first Chern class
`c₁(P)` (`TauCeti.lineFirstChernClass`) of its line `P ×_{U(1)} ℂ`, the Euler class of the
underlying oriented plane bundle. This file shows that they agree up to one sign
`ε = TauCeti.circleBundleTransitionSign`, the same for all bundles over all compact manifolds:

`τ(P) = ε c₁(P)`

(`TauCeti.uliftIntCohomologyIso_inv_circleBundleTransitionClass`), torsion classes included.

**The proof.** For large `n`, the bundle `P` is the pullback of the Hopf bundle along a smooth map
`f : M → CPⁿ⁺¹`, and both classes are natural, so it suffices to compare them for the Hopf bundle.
There `c = c₁` generates the infinite cyclic group `H²(CPⁿ⁺¹; ℤ)`, so `τ = k c` for an integer `k`.
Every class of `H²(CP¹; ℤ)` is a transition class. Applied to `c₁` of the Hopf line over `CP¹`, a
generator of infinite order, this shows that `k` divides `1`. Pulling back to `CP¹` shows that `k`
does not depend on `n`.

**The sign.** The value of `ε` depends on the sign conventions in the connecting map, in the
comparison of Čech and singular cohomology and in the Thom class. It is defined here by the
comparison for the Hopf bundle over `CP¹`, and its value is not computed. Any single circle bundle
whose first Chern class has infinite order determines it (`TauCeti.eq_circleBundleTransitionSign`).

Since every class of `H²(M; ℤ)` is a transition class, every class is also the first Chern class of
the line of a smooth principal circle bundle (`TauCeti.exists_lineFirstChernClass_eq`).

The transition class has coefficients `ℤ` and the first Chern class has coefficients `ULift ℤ`; they
are compared through `TopCat.uliftIntCohomologyIso`.

## Main definitions

* `TauCeti.circleBundleTransitionSign`: the sign relating the transition class and the first Chern
  class of a circle bundle.

## Main results

* `TauCeti.uliftIntCohomologyIso_inv_circleBundleTransitionClass`: over a compact manifold, the
  transition class is the first Chern class up to the universal sign.
* `TauCeti.eq_circleBundleTransitionSign`: one bundle with first Chern class of infinite order
  determines the sign.
* `TauCeti.exists_lineFirstChernClass_eq`: over a compact manifold, every integral class of degree
  two is the first Chern class of the line of a smooth principal circle bundle.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §6 and §11 (the Euler class and transition functions), §23 (the universal
  bundle).
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3 (the first Chern class classifies complex line bundles).
-/

public section

noncomputable section

open Bundle CategoryTheory Module
open scoped ContDiff Manifold

namespace TauCeti

open ComplexProjectiveSpace

section Compact

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  (P : M → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless] [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)]

/-- The transition class with coefficients `ULift ℤ`, in which first Chern classes take values. -/
private def uliftTransitionClass :
    (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  ((TopCat.of M).uliftIntCohomologyIso 2).inv (circleBundleTransitionClass P IM)

/-- A principal circle bundle over a compact manifold is classified by a map to `CPⁿ⁺¹` pulling
both classes of the Hopf bundle back to those of the bundle. -/
private theorem eventually_exists_singularCohomologyMap_hopf_eq [CompactSpace M] :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ f : C(M, ComplexProjectiveSpace (n + 1)),
        lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) =
            TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (hopfLineFirstChernClass (n + 1)) ∧
          uliftTransitionClass P IM = TopCat.singularCohomologyMap (TopCat.ofHom f) 2
            (uliftTransitionClass (MapFiber (mk (n + 1))) 𝓘(ℝ, Fin (n + 1) → ℂ)) := by
  filter_upwards [eventually_exists_lineFirstChernClass_eq_singularCohomologyMap_hopf IM P]
    with n ⟨f, hc⟩
  let (b : ComplexProjectiveSpace (n + 1)) :=
    nonempty_fiber_of_nonempty Circle (MapFiber (mk (n + 1))) b
  refine ⟨⟨f, f.contMDiff.continuous⟩, hc, ?_⟩
  -- `P` and the pullback of the Hopf bundle have the same first Chern class, hence the same
  -- transition class.
  rw [hopfLineFirstChernClass_def, ← PrincipalBundle.lineFirstChernClass_pullback] at hc
  have ht := (circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq P IM
    ((f : M → ComplexProjectiveSpace (n + 1)) *ᵖ (MapFiber (mk (n + 1))))).2 hc
  rw [circleBundleTransitionClass_pullback] at ht
  exact (congrArg ((TopCat.of M).uliftIntCohomologyIso 2).inv ht).trans
    (ConcreteCategory.congr_hom (TopCat.uliftIntCohomologyIso_inv_naturality _
      (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2) _)

end Compact

/-- For large `n`, the two classes of the Hopf bundle over `CPⁿ⁺¹` agree up to a sign. -/
private theorem eventually_exists_units_uliftTransitionClass_hopf_eq :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ ε : ℤˣ,
      uliftTransitionClass (MapFiber (mk (n + 1))) 𝓘(ℝ, Fin (n + 1) → ℂ) =
        (ε : ℤ) • hopfLineFirstChernClass (n + 1) := by
  -- Some circle bundle `Q` over `CP¹` has transition class `c`, a generator of infinite order.
  obtain ⟨Q, _, _, _, _, _, _, hQ⟩ := exists_circleBundleTransitionClass_eq 𝓘(ℝ, Fin 1 → ℂ)
    (((TopCat.of (ComplexProjectiveSpace 1)).uliftIntCohomologyIso 2).hom
      (hopfLineFirstChernClass 1))
  have hQ' : uliftTransitionClass Q 𝓘(ℝ, Fin 1 → ℂ) = hopfLineFirstChernClass 1 :=
    (congrArg ((TopCat.of _).uliftIntCohomologyIso 2).inv hQ).trans (Iso.hom_inv_id_apply _ _)
  filter_upwards [eventually_exists_singularCohomologyMap_hopf_eq Q 𝓘(ℝ, Fin 1 → ℂ)]
    with n ⟨f, _, hf⟩
  obtain ⟨k, hk⟩ := exists_eq_zsmul_hopfLineFirstChernClass
    (uliftTransitionClass (MapFiber (mk (n + 1))) 𝓘(ℝ, Fin (n + 1) → ℂ))
  obtain ⟨j, hj⟩ := exists_eq_zsmul_hopfLineFirstChernClass
    (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (hopfLineFirstChernClass (n + 1)))
  have hkj : k * j = 1 := zsmul_hopfLineFirstChernClass_injective le_rfl <| by
    simp only [mul_zsmul, one_zsmul]
    rw [← hj, ← map_zsmul, ← hk, ← hf, hQ']
  exact ⟨Units.mkOfMulEqOne k j hkj, hk⟩

/-- There is a sign relating the two classes of the Hopf bundle over `CP¹`. -/
private theorem exists_units_uliftTransitionClass_hopf_one_eq :
    ∃ ε : ℤˣ, uliftTransitionClass (MapFiber (mk 1)) 𝓘(ℝ, Fin 1 → ℂ) =
      (ε : ℤ) • hopfLineFirstChernClass 1 := by
  obtain ⟨n, ⟨ε, hε⟩, f, hf, hf'⟩ := (eventually_exists_units_uliftTransitionClass_hopf_eq.and
    (eventually_exists_singularCohomologyMap_hopf_eq (MapFiber (mk 1)) 𝓘(ℝ, Fin 1 → ℂ))).exists
  exact ⟨ε, by rw [hf', hε, map_zsmul, ← hf, hopfLineFirstChernClass_def]⟩

/-- **The sign relating transition classes and first Chern classes of circle bundles.** It is the
sign `ε` such that the transition class of the Hopf bundle over `CP¹` is `ε` times the first Chern
class of its line. The same sign relates the two classes of every smooth principal circle bundle
over a compact manifold (`TauCeti.uliftIntCohomologyIso_inv_circleBundleTransitionClass`). -/
def circleBundleTransitionSign : ℤˣ :=
  exists_units_uliftTransitionClass_hopf_one_eq.choose

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  (P : M → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless]

/-- **The transition class of a circle bundle is its first Chern class up to a universal sign.**
For a smooth principal circle bundle `P` over a compact manifold `M`, the transition class of `P` in
`H²(M; ℤ)`, read with coefficients `ULift ℤ`, is `ε` times the first Chern class of the line
`P ×_{U(1)} ℂ`, for the sign `ε = TauCeti.circleBundleTransitionSign`, which depends neither on `P`
nor on `M`. Torsion classes are included. -/
theorem uliftIntCohomologyIso_inv_circleBundleTransitionClass
    [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)] [CompactSpace M] :
    ((TopCat.of M).uliftIntCohomologyIso 2).inv (circleBundleTransitionClass P IM) =
      (circleBundleTransitionSign : ℤ) •
        lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) := by
  obtain ⟨n, ⟨ε, hε⟩, ⟨g, hg, hg'⟩, f, hf, hf'⟩ :=
    (eventually_exists_units_uliftTransitionClass_hopf_eq.and
      ((eventually_exists_singularCohomologyMap_hopf_eq (MapFiber (mk 1)) 𝓘(ℝ, Fin 1 → ℂ)).and
        (eventually_exists_singularCohomologyMap_hopf_eq P IM))).exists
  -- The sign over `CPⁿ⁺¹` is the one over `CP¹`, where the class of the Hopf line has infinite
  -- order.
  have h : (circleBundleTransitionSign : ℤ) = ε := by
    refine zsmul_hopfLineFirstChernClass_injective le_rfl ?_
    refine exists_units_uliftTransitionClass_hopf_one_eq.choose_spec.symm.trans ?_
    rw [hg', hε, map_zsmul, ← hg, hopfLineFirstChernClass_def]
  rw [h, hf, ← map_zsmul, ← hε]
  exact hf'

/-- The first Chern class of the line of a smooth principal circle bundle over a compact manifold is
the transition class of the bundle up to the universal sign. -/
theorem lineFirstChernClass_eq_circleBundleTransitionSign_zsmul
    [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)] [CompactSpace M] :
    lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) =
      (circleBundleTransitionSign : ℤ) •
        ((TopCat.of M).uliftIntCohomologyIso 2).inv (circleBundleTransitionClass P IM) := by
  rw [uliftIntCohomologyIso_inv_circleBundleTransitionClass, smul_smul, Int.units_coe_mul_self,
    one_smul]

/-- **One circle bundle determines the universal sign.** If the transition class of a smooth
principal circle bundle over a compact manifold is `ε` times the first Chern class of its line, and
the latter has infinite order, then `ε` is `TauCeti.circleBundleTransitionSign`. -/
theorem eq_circleBundleTransitionSign [ContMDiffFiberBundle ∞ Circle P IM (𝓡 1)] [CompactSpace M]
    {ε : ℤˣ} (hP : ¬ IsOfFinAddOrder
      (lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ)))
    (h : ((TopCat.of M).uliftIntCohomologyIso 2).inv (circleBundleTransitionClass P IM) =
      (ε : ℤ) • lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ)) :
    ε = circleBundleTransitionSign :=
  Units.ext <| injective_zsmul_iff_not_isOfFinAddOrder.2 hP <|
    h.symm.trans (uliftIntCohomologyIso_inv_circleBundleTransitionClass P IM)

/-- **Every integral class of degree two on a compact manifold is a first Chern class.** For every
`u ∈ H²(M; ℤ)` there is a smooth principal circle bundle over the compact manifold `M` whose line
has first Chern class `u`. Torsion classes are included. -/
theorem exists_lineFirstChernClass_eq [CompactSpace M]
    (u : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    ∃ (Q : M → Type) (_ : TopologicalSpace (TotalSpace Circle Q)) (_ : ∀ x, TopologicalSpace (Q x))
      (_ : FiberBundle Circle Q) (_ : ∀ x, MulAction Circleᵐᵒᵖ (Q x)) (_ : PrincipalBundle Circle Q)
      (_ : ContMDiffFiberBundle ∞ Circle Q IM (𝓡 1)),
        lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) = u := by
  obtain ⟨Q, i₁, i₂, i₃, i₄, i₅, i₆, hQ⟩ := exists_circleBundleTransitionClass_eq IM
    (((TopCat.of M).uliftIntCohomologyIso 2).hom ((circleBundleTransitionSign : ℤ) • u))
  refine ⟨Q, i₁, i₂, i₃, i₄, i₅, i₆, ?_⟩
  rw [lineFirstChernClass_eq_circleBundleTransitionSign_zsmul Q IM, hQ]
  refine (congrArg _ (Iso.hom_inv_id_apply _ _)).trans ?_
  rw [smul_smul, Int.units_coe_mul_self, one_smul]

end TauCeti
