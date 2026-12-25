/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Classifying
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Basic
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.HopfLine
import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.FirstChernClass

/-!
# Integral classes of degree two are pulled back from complex projective space

Let `c = c₁(S²ⁿ⁺¹ ×_{U(1)} ℂ) ∈ H²(CPⁿ; ℤ)` be the first Chern class of the Hopf line
(`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`). This file proves that every class
`u ∈ H²(M; ℤ)` of a compact smooth manifold `M` is `f^* c` for a smooth map `f : M → CPⁿ`, for every
sufficiently large `n`
(`TauCeti.ComplexProjectiveSpace.`
`eventually_exists_singularCohomologyMap_hopfLineFirstChernClass_eq`).
Torsion classes are included. Since `n` may be any large number, finitely many classes, on different
compact manifolds, are pulled back from the class `c` of a single projective space.

**The proof.** Every class `u` of `H²(M; ℤ)` is the transition class of a smooth principal circle
bundle `P` over `M` (`TauCeti.exists_circleBundleTransitionClass_eq`), and `P` is the pullback of a
Hopf bundle along a smooth map `f`
(`TauCeti.ComplexProjectiveSpace.eventually_exists_contMDiff_equivariant_hopf`). So `u = f^* τ` for
the transition class `τ` of the Hopf bundle over `CPⁿ`. As `c` generates `H²(CPⁿ; ℤ)`, `τ = k c` for
an integer `k`. Applied to the class `c` of `CP¹`, which has infinite order, this shows that `k`
divides `1`. So `τ = ± c`, and `f^* c = u` for a classifying map `f` of the bundle with transition
class `± u`.

## Main results

* `TauCeti.ComplexProjectiveSpace.`
  `eventually_exists_singularCohomologyMap_hopfLineFirstChernClass_eq`: every integral class of
  degree two on a compact manifold is a smooth pullback of the first Chern class of the Hopf line.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17 (the first Chern class classifies complex line bundles).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §23 (the universal bundle).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module
open scoped ContDiff Manifold

namespace TauCeti.ComplexProjectiveSpace

/-- `Hⁿ(X; ℤ)` with coefficients `ℤ`, in which the transition classes of circle bundles live, is
`Hⁿ(X; ℤ)` with coefficients `ULift ℤ`, in which first Chern classes live. -/
private def cohomologyIso (X : TopCat.{0}) (n : ℕ) :
    X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n ≅
      X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n :=
  X.singularCohomologyChainCoefficientIso ℤ _ integralCoeffIso n ≪≫
    X.singularCohomologyValueIso ℤ integralCoeffIso.symm n

private theorem cohomologyIso_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    TopCat.singularCohomologyMap f n ≫ (cohomologyIso X n).hom =
      (cohomologyIso Y n).hom ≫ TopCat.singularCohomologyMap f n := by
  simp only [cohomologyIso, Iso.trans_hom, TopCat.singularCohomologyChainCoefficientIso_hom,
    TopCat.singularCohomologyValueIso_hom, Category.assoc]
  rw [TopCat.singularCohomologyChainCoefficientMap_naturality_assoc,
    TopCat.singularCohomologyValueMap_naturality]

/-- The transition class of the Hopf bundle over `CPⁿ`, with coefficients `ULift ℤ`. -/
private def hopfTransitionClass (n : ℕ) :
    (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  (cohomologyIso _ 2).hom (circleBundleTransitionClass (MapFiber (mk n)) 𝓘(ℝ, Fin n → ℂ))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

variable (I) in
/-- Every class of `H²(M; ℤ)` is a pullback of the transition class of a Hopf bundle. -/
private theorem eventually_exists_singularCohomologyMap_hopfTransitionClass_eq
    (u : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ f : C^∞⟮I, M; 𝓘(ℝ, Fin (n + 1) → ℂ), ComplexProjectiveSpace (n + 1)⟯,
        TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2
          (hopfTransitionClass (n + 1)) = u := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨P, _, _, _, _, _, _, hP⟩ :=
    exists_circleBundleTransitionClass_eq I ((cohomologyIso (TopCat.of M) 2).inv u)
  filter_upwards [eventually_exists_contMDiff_equivariant_hopf I P] with n ⟨f, Φ, hΦ, hΦG, hΦf⟩
  refine ⟨f, ?_⟩
  let (b : ComplexProjectiveSpace (n + 1)) :=
    nonempty_fiber_of_nonempty Circle (MapFiber (mk (n + 1))) b
  -- `P` and the pullback of the Hopf bundle along `f` have the same first Chern class, hence the
  -- same transition class.
  have hc := PrincipalBundle.characterFirstChernClass_eq_singularCohomologyMap_of_equivariant P
    (MapFiber (mk (n + 1))) (ContinuousMonoidHom.id Circle) ⟨f, f.contMDiff.continuous⟩
    (Φ := (ManifoldTotalSpace.homeomorph _ _).symm ∘ Φ ∘ ManifoldTotalSpace.homeomorph _ _)
    ((Homeomorph.continuous _).comp (hΦ.continuous.comp (Homeomorph.continuous _)))
    (fun u x ↦ by
      simp only [Function.comp_apply]
      rw [← ManifoldTotalSpace.smul_homeomorph_eq, hΦG,
        ManifoldTotalSpace.homeomorph_symm_smul_eq])
    (fun x ↦ (hΦf _).trans (congrArg f (ManifoldTotalSpace.proj_homeomorph _ x.proj x.snd)))
  rw [PrincipalBundle.characterFirstChernClass_id, PrincipalBundle.characterFirstChernClass_id,
    ← PrincipalBundle.lineFirstChernClass_pullback] at hc
  have ht := (circleBundleTransitionClass_eq_iff_lineFirstChernClass_eq P I
    ((f : M → ComplexProjectiveSpace (n + 1)) *ᵖ (MapFiber (mk (n + 1))))).2 hc
  rw [hP, circleBundleTransitionClass_pullback] at ht
  have hn := ConcreteCategory.congr_hom (cohomologyIso_naturality
    (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2)
      (circleBundleTransitionClass (MapFiber (mk (n + 1))) 𝓘(ℝ, Fin (n + 1) → ℂ))
  refine hn.symm.trans ((congrArg (cohomologyIso (TopCat.of M) 2).hom ht.symm).trans ?_)
  exact Iso.inv_hom_id_apply (cohomologyIso (TopCat.of M) 2) u

/-- `H²(CPⁿ; ℤ)` is generated by the first Chern class of the Hopf line. -/
private theorem exists_eq_zsmul_hopfLineFirstChernClass {n : ℕ}
    (u : (TopCat.of (ComplexProjectiveSpace n)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    ∃ k : ℤ, u = k • hopfLineFirstChernClass n := by
  let e := (TopCat.of (ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1
    ((span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top (n := n)).ge
      (Submodule.mem_top (x := e u)))
  exact ⟨k, e.injective (by rw [map_zsmul, ← hk]; exact int_smul_eq_zsmul _ k _)⟩

/-- The first Chern class of the Hopf line over `CP¹` has infinite order. -/
private theorem zsmul_hopfLineFirstChernClass_one_injective :
    Function.Injective fun k : ℤ ↦ k • hopfLineFirstChernClass 1 := by
  -- `H²(CP¹; ℤ)` is infinite cyclic, and generated by the class.
  let e := (TopCat.of (ComplexProjectiveSpace 1)).uliftIntegralCohomologyEquiv 2 ≪≫ₗ
    singularCohomologyEquivSelf ℤ (𝟙_ (ModuleCat.{0} ℤ)) (n := 1) (i := 1) le_rfl
  obtain ⟨k, hk⟩ := exists_eq_zsmul_hopfLineFirstChernClass (e.symm (1 : ℤ))
  have h0 : (e (hopfLineFirstChernClass 1) : ℤ) ≠ 0 := fun h ↦ by
    have h1 := (e.apply_symm_apply (1 : ℤ)).symm.trans (congrArg e hk)
    rw [map_zsmul, h, smul_zero] at h1
    exact one_ne_zero (α := ℤ) h1
  intro a b hab
  have h := congrArg e hab
  simp only [map_zsmul] at h
  exact mul_right_cancel₀ h0 h

variable (I) in
/-- **Every integral class of degree two on a compact manifold is pulled back from `CPⁿ`.** Let `M`
be a compact smooth manifold and `u ∈ H²(M; ℤ)`. For every sufficiently large `n` there is a smooth
map `f : M → CPⁿ⁺¹` with `f^* c = u`, where `c` is the first Chern class of the Hopf line. Torsion
classes are included. -/
theorem eventually_exists_singularCohomologyMap_hopfLineFirstChernClass_eq
    (u : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ f : C^∞⟮I, M; 𝓘(ℝ, Fin (n + 1) → ℂ), ComplexProjectiveSpace (n + 1)⟯,
        TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2
          (hopfLineFirstChernClass (n + 1)) = u := by
  filter_upwards [eventually_exists_singularCohomologyMap_hopfTransitionClass_eq I u,
    eventually_exists_singularCohomologyMap_hopfTransitionClass_eq I (-u),
    eventually_exists_singularCohomologyMap_hopfTransitionClass_eq (M := ComplexProjectiveSpace 1)
      𝓘(ℝ, Fin 1 → ℂ) (hopfLineFirstChernClass 1)] with n ⟨f, hf⟩ ⟨f', hf'⟩ ⟨g, hg⟩
  obtain ⟨k, hk⟩ := exists_eq_zsmul_hopfLineFirstChernClass (hopfTransitionClass (n + 1))
  -- On `CP¹` the class `c` is `k` times a class, and it generates a group isomorphic to `ℤ`.
  obtain ⟨j, hj⟩ := exists_eq_zsmul_hopfLineFirstChernClass
    (TopCat.singularCohomologyMap (TopCat.ofHom ⟨g, g.contMDiff.continuous⟩) 2
      (hopfLineFirstChernClass (n + 1)))
  rw [hk, map_zsmul] at hf hf' hg
  have hkj : k * j = 1 := zsmul_hopfLineFirstChernClass_one_injective <| by
    simp only [mul_zsmul, one_zsmul]
    rw [← hj, hg]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkj with rfl | rfl
  · exact ⟨f, by rwa [one_zsmul] at hf⟩
  · exact ⟨f', by rwa [neg_one_zsmul, neg_inj] at hf'⟩

end TauCeti.ComplexProjectiveSpace
