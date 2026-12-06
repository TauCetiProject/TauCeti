/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
public import TauCeti.Geometry.Symplectic.Manifold.ComassBound
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods

/-!
# Gromov's finiteness for configurations of embedded pseudoholomorphic curves

Let `X` be a compact boundaryless manifold with a smooth almost complex structure `J`, tamed by a
closed two-form `σ`. Taubes's count of embedded `J`-holomorphic curves runs over the
configurations `TauCeti.embeddedCurveConfigurations J A`: finite families of pairwise disjoint
embedded pseudoholomorphic images `S` with positive multiplicities `l S` and
`∑ l S • [S] = A` in `H₂(X; ℤ)`. Before the count in a class `A` is a finite sum, one needs the
bounded-window compactness of these configurations at the level of classes: Gromov's finiteness.
This file proves it for the actual embedded curves of `X`, with every torsion class kept.

The area of an embedded image is `|⟨[σ], [S]⟩|`, the class read with integer chain coefficients
through `TauCeti.uliftIntHomologyIso`. The periods on the classes of embedded curves are
`ε ∫_Σ u^* β` for one sign `ε = ±1` independent of the curve
(`TauCeti.EmbeddedPseudoholomorphicCurve.`
`exists_forall_closedFormHomologyPeriod_homologyClass_eq_mul_integralTopForm`),
and `σ` restricts to a positive area form on each complex tangent line. So:

* **Comass bound.** For every closed two-form `θ` there is a constant `K`, independent of the
  curve, with `|⟨[θ], [S]⟩| ≤ K |⟨[σ], [S]⟩|` for every embedded image `S`
  (`TauCeti.SmoothTwoForm.Tames.exists_abs_closedFormHomologyPeriod_embeddedCurveClass_le_mul`),
  because `|θ(v, J v)| ≤ K σ(v, J v)` on the compact `X`
  (`TauCeti.SmoothTwoForm.Tames.exists_abs_eval₂_le_mul_eval₂`). The classes `ε [S]` therefore form
  a comass bounded set (`TauCeti.IsComassBounded`), for the area `ε ⟨[σ], ·⟩` and finitely many
  closed forms whose periods have injective real extension, which exist by de Rham's theorem on
  periods because `H₂(X; ℤ)` is finitely generated.

The finiteness statements of `TauCeti.IsComassBounded` then give, on the compact boundaryless `X`:

* only finitely many classes of embedded images have area at most `R`
  (`TauCeti.SmoothTwoForm.Tames.finite_setOf_embeddedCurveClass_abs_closedFormHomologyPeriod_le`);
* the areas of the embedded images are bounded below by a positive constant
  (`TauCeti.SmoothTwoForm.Tames.`
  `exists_pos_forall_le_abs_closedFormHomologyPeriod_embeddedCurveClass`);
* the total multiplicity `∑ l S` of a positive cycle of embedded images in class `A`, disjoint or
  not, is bounded in terms of `A`
  (`TauCeti.SmoothTwoForm.Tames.exists_forall_sum_le_of_linearCombination_embeddedCurveClass_eq`),
  so the number of components and the multiplicities of the configurations in class `A` are
  bounded (`TauCeti.SmoothTwoForm.Tames.exists_forall_sum_le_of_mem_embeddedCurveConfigurations`);
* the class profiles `∑ l S • δ_[S]` of these cycles, which record the component classes with
  their multiplicities and forget the images, form a finite set
  (`TauCeti.SmoothTwoForm.Tames.finite_image_mapDomain_embeddedCurveClass`).

Finiteness of the configurations themselves needs a further input, because a class can contain
infinitely many embedded images, for instance a family of square-zero tori. For a set `s` of
candidate images with finitely many members in each class, such as the images through generic
point constraints for a count-admissible `J`:

* only finitely many candidates have area at most `R`
  (`TauCeti.SmoothTwoForm.Tames.finite_sep_abs_closedFormHomologyPeriod_embeddedCurveClass_le`);
* in each class there are only finitely many compatible configurations of candidates from `s`
  (`TauCeti.SmoothTwoForm.Tames.finite_compatibleConfigurations_embeddedCurveClass`), so the
  weighted count `TauCeti.configurationCount` in each class is a finite sum, and in particular
  there are only finitely many configurations of embedded curves in each class when every class
  contains finitely many embedded images
  (`TauCeti.SmoothTwoForm.Tames.finite_embeddedCurveConfigurations`).

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347, §1.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893, §2.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2.
-/

public section

noncomputable section

open Set Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [CompactSpace X]
  {J : SmoothAlmostComplexStructure I X} {σ : closedForms I X 2}

namespace SmoothTwoForm.Tames

open EmbeddedPseudoholomorphicCurve in
/-- The universal sign `ε` of the classes of embedded curves turns the periods of `σ` into the
positive areas `ε ⟨[σ], [S]⟩ = |⟨[σ], [S]⟩|`, which bound the periods of every closed two-form. -/
private theorem exists_sign_forall_abs_le_mul (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ ε : ℤ, (∀ S, IsEmbeddedPseudoholomorphicImage J S →
        0 < ε * closedFormHomologyPeriod σ
          ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))) ∧
      (∀ S, IsEmbeddedPseudoholomorphicImage J S →
        ε * closedFormHomologyPeriod σ
            ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S)) =
          |closedFormHomologyPeriod σ
            ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))|) ∧
      ∀ θ : closedForms I X 2, ∃ K, 0 ≤ K ∧ ∀ S, IsEmbeddedPseudoholomorphicImage J S →
        |closedFormHomologyPeriod θ
            ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| ≤
          K * |closedFormHomologyPeriod σ
            ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| := by
  obtain ⟨ε, hε, hper⟩ :=
    exists_forall_closedFormHomologyPeriod_homologyClass_eq_mul_integralTopForm (J := J)
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have habs : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
  -- On the image of `C`, the period of `β` times `ε` is the integral of `u^* β`.
  have hσper (C : EmbeddedPseudoholomorphicCurve J) :
      ε * closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom
          (embeddedCurveClass J (range C.toFun))) =
        integralTopForm ((complexManifoldOrientation ℂ C.carrier).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
          (mpullback 𝓘(ℝ, ℂ) I C.toFun σ.val.val) := by
    rw [embeddedCurveClass_range, hper C σ, ← mul_assoc, hεε, one_mul]
  have hpos (S : Set X) (hS : IsEmbeddedPseudoholomorphicImage J S) :
      0 < ε * closedFormHomologyPeriod σ
        ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S)) := by
    obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    rw [hσper]
    exact C.integralTopForm_mpullback_pos hσ
  -- The positive number `ε ⟨[σ], [S]⟩` is the absolute value of `⟨[σ], [S]⟩`, as `|ε| = 1`.
  have heq (S : Set X) (hS : IsEmbeddedPseudoholomorphicImage J S) :
      ε * closedFormHomologyPeriod σ
          ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S)) =
        |closedFormHomologyPeriod σ
          ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| := by
    rw [← abs_of_pos (hpos S hS), abs_mul, habs, one_mul]
  refine ⟨ε, hpos, heq, fun θ ↦ ?_⟩
  obtain ⟨K, hK, hθ⟩ := hσ.exists_abs_eval₂_le_mul_eval₂ θ.val
  refine ⟨K, hK, fun S hS ↦ ?_⟩
  rw [← heq S hS]
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  rw [hσper, embeddedCurveClass_range, hper C θ, abs_mul, habs, one_mul,
    ← SmoothForm.coe_mpullback C.toFun C.contMDiff, ← SmoothForm.coe_mpullback C.toFun C.contMDiff]
  exact abs_integralTopForm_mpullback_le C.contMDiff
    (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold (N := C.carrier)
      ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))
    (isPseudoholomorphic_iff.1 C.isPseudoholomorphic) fun c v ↦ hθ (C.toFun c) v

/-- **Periods of embedded curves are bounded by their area.** On a compact manifold, let the closed
two-form `σ` tame `J`. For every closed two-form `θ` there is a constant `K ≥ 0`, independent of
the curve, such that `|⟨[θ], [S]⟩| ≤ K |⟨[σ], [S]⟩|` for every embedded pseudoholomorphic image
`S`, the classes read with integer chain coefficients. -/
theorem exists_abs_closedFormHomologyPeriod_embeddedCurveClass_le_mul
    (hσ : SmoothTwoForm.Tames σ.val J) (θ : closedForms I X 2) :
    ∃ K, 0 ≤ K ∧ ∀ S, IsEmbeddedPseudoholomorphicImage J S →
      |closedFormHomologyPeriod θ
          ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| ≤
        K * |closedFormHomologyPeriod σ
          ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| :=
  (exists_sign_forall_abs_le_mul hσ).choose_spec.2.2 θ

/-- The comass bound of the classes of embedded images, read with integer chain coefficients, for
the area `ε ⟨[σ], ·⟩` with the universal sign `ε`, and its consequences: on these classes the area
is `|⟨[σ], ·⟩|`, only finitely many classes have area at most `R`, the areas are bounded below by a
positive constant, and the cycles of these classes in a class `A` have bounded total multiplicity
and are finitely many. -/
private theorem exists_area_consequences (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ area : ((singularChains ℤ).obj (TopCat.of X)).homology 2 →+ ℝ,
      (∀ S, IsEmbeddedPseudoholomorphicImage J S →
        area ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S)) =
          |closedFormHomologyPeriod σ
            ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))|) ∧
      (∀ R, {A | (∃ S, IsEmbeddedPseudoholomorphicImage J S ∧
          (uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S) = A) ∧
          area A ≤ R}.Finite) ∧
      (∃ δ > 0, ∀ S, IsEmbeddedPseudoholomorphicImage J S →
        δ ≤ area ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))) ∧
      (∀ A : ((singularChains ℤ).obj (TopCat.of X)).homology 2,
        ∃ N : ℕ, ∀ m : ((singularChains ℤ).obj (TopCat.of X)).homology 2 →₀ ℕ,
          ↑m.support ⊆ {B : ((singularChains ℤ).obj (TopCat.of X)).homology 2 |
            ∃ S, IsEmbeddedPseudoholomorphicImage J S ∧
            (uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S) = B} →
          (m.sum fun B k ↦ k • B) = A → (m.sum fun _ k ↦ k) ≤ N) ∧
      ∀ A : ((singularChains ℤ).obj (TopCat.of X)).homology 2,
        {m : ((singularChains ℤ).obj (TopCat.of X)).homology 2 →₀ ℕ |
          ↑m.support ⊆ {B : ((singularChains ℤ).obj (TopCat.of X)).homology 2 |
            ∃ S, IsEmbeddedPseudoholomorphicImage J S ∧
            (uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S) = B} ∧
          (m.sum fun B k ↦ k • B) = A}.Finite := by
  have : AddGroup.FG (((singularChains ℤ).obj (TopCat.of X)).homology 2) :=
    addGroup_fg_singularHomology_of_isManifold I 2
  obtain ⟨s, hs⟩ := exists_finset_liftBaseChange_pi_injective
    (fun θ : closedForms I X 2 ↦ closedFormHomologyPeriod θ) span_range_closedFormHomologyPeriod
  obtain ⟨ε, hpos, heq, hle⟩ := exists_sign_forall_abs_le_mul hσ
  choose K hK hθ using hle
  set area := (ε : ℝ) • closedFormHomologyPeriod σ
  have harea (A : ((singularChains ℤ).obj (TopCat.of X)).homology 2) :
      area A = ε * closedFormHomologyPeriod σ A := by
    simp only [area, AddMonoidHom.smul_apply, smul_eq_mul]
  -- The classes of embedded images are comass bounded for the forms of `s`.
  have hcomass : IsComassBounded (AddMonoidHom.pi fun θ : s ↦
      closedFormHomologyPeriod (θ : closedForms I X 2)).toIntLinearMap area (∑ θ ∈ s, K θ)
      {A | ∃ S, IsEmbeddedPseudoholomorphicImage J S ∧
        (uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S) = A} := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩
      exact (hpos S hS).trans_eq (harea _).symm
    · rintro _ ⟨S, hS, rfl⟩
      have hnn := (abs_nonneg (closedFormHomologyPeriod σ
        ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))))
      refine le_of_le_of_eq (b := (∑ θ ∈ s, K θ) * |closedFormHomologyPeriod σ
        ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))|) ?_
        (congrArg _ ((harea _).trans (heq S hS)).symm)
      refine (pi_norm_le_iff_of_nonneg
        (mul_nonneg (Finset.sum_nonneg fun θ _ ↦ hK θ) hnn)).2 fun θ ↦ ?_
      have hKθ : K θ ≤ ∑ θ ∈ s, K θ := Finset.single_le_sum (fun θ _ ↦ hK θ) θ.property
      -- The `θ`-component of the period map is the period of `θ`, by definition of the product.
      exact (Real.norm_eq_abs _).trans_le
        ((hθ θ S hS).trans (mul_le_mul_of_nonneg_right hKθ hnn))
  obtain ⟨δ, hδ, hδS⟩ := hcomass.exists_pos_forall_le_area hs
  exact ⟨area, fun S hS ↦ (harea _).trans (heq S hS), hcomass.finite_setOf_area_le hs,
    ⟨δ, hδ, fun S hS ↦ hδS _ ⟨S, hS, rfl⟩⟩, hcomass.exists_forall_sum_le hs,
    hcomass.finite_setOf_sum_smul_eq hs⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [CompactSpace X] in
/-- The class profile of a positive cycle `∑ l S • [S] = A` of embedded images, with the classes
read with integer chain coefficients, is a positive cycle of classes of embedded images in the
class of `A`. -/
private theorem mapDomain_mem_setOf_sum_smul_eq {A : secondHomology X} {l : Set X →₀ ℕ}
    (hl : ↑l.support ⊆ {S | IsEmbeddedPseudoholomorphicImage J S})
    (hlA : Finsupp.linearCombination ℕ (embeddedCurveClass J) l = A) :
    ↑(Finsupp.mapDomain (β := ((singularChains ℤ).obj (TopCat.of X)).homology 2)
        (fun S ↦ (uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))
        l).support ⊆
        {B : ((singularChains ℤ).obj (TopCat.of X)).homology 2 |
          ∃ S, IsEmbeddedPseudoholomorphicImage J S ∧
          (uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S) = B} ∧
      ((Finsupp.mapDomain (β := ((singularChains ℤ).obj (TopCat.of X)).homology 2)
          (fun S ↦ (uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S)) l).sum
        fun B k ↦ k • B) = (uliftIntHomologyIso (TopCat.of X) 2).hom.hom A := by
  classical
  refine ⟨fun B hB ↦ ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hB)
    exact ⟨S, hl hS, rfl⟩
  · refine (Finsupp.sum_mapDomain_index
      (h := fun (B : ((singularChains ℤ).obj (TopCat.of X)).homology 2) (k : ℕ) ↦ k • B)
      (fun _ ↦ zero_smul _ _) fun _ _ _ ↦ add_smul _ _ _).trans ?_
    let φ : secondHomology X →+ ((singularChains ℤ).obj (TopCat.of X)).homology 2 :=
      (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom
    rw [← hlA, Finsupp.linearCombination_apply]
    exact (Finsupp.sum_congr fun _ _ ↦ (map_nsmul φ _ _).symm).trans (map_finsuppSum φ l _).symm

/-- An additive area on `H₂(X; ℤ)` whose value on the class of every embedded image `S` is
`|⟨[σ], [S]⟩|`, which is bounded below by a positive constant. -/
private theorem exists_addMonoidHom_eq_abs (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ area : secondHomology X →+ ℝ, ∀ S, IsEmbeddedPseudoholomorphicImage J S →
      area (embeddedCurveClass J S) = |closedFormHomologyPeriod σ
        ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| ∧
      0 < area (embeddedCurveClass J S) := by
  obtain ⟨area, habs, -, ⟨δ, hδ, hδS⟩, -⟩ := exists_area_consequences hσ
  let area' : secondHomology X →+ ℝ :=
    area.comp (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom
  -- The codomain of `uliftIntHomologyIso` is `((singularChains ℤ).obj X).homology 2` only up to
  -- unfolding, so `AddMonoidHom.comp_apply` does not fire; the value of `area'` is unfolded here,
  -- once, by definition of the composite.
  have harea' (B : secondHomology X) :
      area' B = area ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom B) := rfl
  refine ⟨area', fun S hS ↦ ⟨?_, ?_⟩⟩
  · rw [harea', habs S hS]
  · rw [harea']
    exact hδ.trans_le (hδS S hS)

/-- **Gromov's finiteness of the classes of embedded curves.** On a compact boundaryless manifold,
let the closed two-form `σ` tame `J`. Only finitely many classes of embedded pseudoholomorphic
images `S` have area `|⟨[σ], [S]⟩| ≤ R`, torsion classes included. -/
theorem finite_setOf_embeddedCurveClass_abs_closedFormHomologyPeriod_le
    (hσ : SmoothTwoForm.Tames σ.val J) (R : ℝ) :
    {B | ∃ S, IsEmbeddedPseudoholomorphicImage J S ∧ embeddedCurveClass J S = B ∧
      |closedFormHomologyPeriod σ ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom B)| ≤
        R}.Finite := by
  obtain ⟨area, habs, hfin, -⟩ := exists_area_consequences hσ
  refine ((hfin R).preimage
    (uliftIntHomologyIso (TopCat.of X) 2).toLinearEquiv.injective.injOn).subset ?_
  rintro _ ⟨S, hS, rfl, hR⟩
  exact ⟨⟨S, hS, rfl⟩, (habs S hS).trans_le hR⟩

/-- **Uniform positive area of embedded curves.** On a compact boundaryless manifold, let the
closed two-form `σ` tame `J`. The areas `|⟨[σ], [S]⟩|` of the embedded pseudoholomorphic images
are bounded below by a positive constant. -/
theorem exists_pos_forall_le_abs_closedFormHomologyPeriod_embeddedCurveClass
    (hσ : SmoothTwoForm.Tames σ.val J) :
    ∃ δ > 0, ∀ S, IsEmbeddedPseudoholomorphicImage J S →
      δ ≤ |closedFormHomologyPeriod σ
        ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| := by
  obtain ⟨area, habs, -, ⟨δ, hδ, hδS⟩, -⟩ := exists_area_consequences hσ
  exact ⟨δ, hδ, fun S hS ↦ (hδS S hS).trans_eq (habs S hS)⟩

/-- **Bounded multiplicity of cycles of embedded curves.** On a compact boundaryless manifold, let
the closed two-form `σ` tame `J`. The total multiplicity `∑ l S` of a positive cycle
`∑ l S • [S] = A` of embedded pseudoholomorphic images, disjoint or not, is bounded in terms of the
class `A`. -/
theorem exists_forall_sum_le_of_linearCombination_embeddedCurveClass_eq
    (hσ : SmoothTwoForm.Tames σ.val J) (A : secondHomology X) :
    ∃ N : ℕ, ∀ l : Set X →₀ ℕ, ↑l.support ⊆ {S | IsEmbeddedPseudoholomorphicImage J S} →
      Finsupp.linearCombination ℕ (embeddedCurveClass J) l = A → (l.sum fun _ k ↦ k) ≤ N := by
  obtain ⟨-, -, -, -, hsum, -⟩ := exists_area_consequences hσ
  obtain ⟨N, hN⟩ := hsum ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom A)
  refine ⟨N, fun l hl hlA ↦ ?_⟩
  obtain ⟨hsupp, hclass⟩ := mapDomain_mem_setOf_sum_smul_eq hl hlA
  -- The total multiplicity of `l` is that of its class profile, which `mapDomain` preserves.
  exact ((Finsupp.sum_mapDomain_index (fun _ ↦ rfl) fun _ _ _ ↦ rfl).symm).trans_le
    (hN _ hsupp hclass)

/-- **Bounded multiplicity of configurations of embedded curves.** On a compact boundaryless
manifold, let the closed two-form `σ` tame `J`. The total multiplicity of the configurations of
embedded pseudoholomorphic curves in a class `A` is bounded: so are their numbers of components
and their multiplicities. -/
theorem exists_forall_sum_le_of_mem_embeddedCurveConfigurations
    (hσ : SmoothTwoForm.Tames σ.val J) (A : secondHomology X) :
    ∃ N : ℕ, ∀ l ∈ embeddedCurveConfigurations J A, (l.sum fun _ k ↦ k) ≤ N := by
  obtain ⟨N, hN⟩ := exists_forall_sum_le_of_linearCombination_embeddedCurveClass_eq hσ A
  refine ⟨N, fun l hl ↦ ?_⟩
  rw [embeddedCurveConfigurations_def, mem_compatibleConfigurations] at hl
  exact hN l hl.1 hl.2.2

/-- **Finitely many class profiles of cycles of embedded curves.** On a compact boundaryless
manifold, let the closed two-form `σ` tame `J`. The positive cycles `∑ l S • [S] = A` of embedded
pseudoholomorphic images have only finitely many class profiles `∑ l S • δ_[S]`: the lists of
component classes with their multiplicities, the images forgotten. -/
theorem finite_image_mapDomain_embeddedCurveClass (hσ : SmoothTwoForm.Tames σ.val J)
    (A : secondHomology X) :
    (Finsupp.mapDomain (embeddedCurveClass J) ''
      {l : Set X →₀ ℕ | ↑l.support ⊆ {S | IsEmbeddedPseudoholomorphicImage J S} ∧
        Finsupp.linearCombination ℕ (embeddedCurveClass J) l = A}).Finite := by
  obtain ⟨-, -, -, -, -, hfin⟩ := exists_area_consequences hσ
  -- The class profiles, read with integer chain coefficients, are among the finitely many cycles
  -- of classes of embedded images in the class of `A`, and this reading is injective.
  let φ : secondHomology X →+ ((singularChains ℤ).obj (TopCat.of X)).homology 2 :=
    (uliftIntHomologyIso (TopCat.of X) 2).hom.hom.toAddMonoidHom
  have hφ : Function.Injective φ := (uliftIntHomologyIso (TopCat.of X) 2).toLinearEquiv.injective
  refine ((hfin (φ A)).preimage (Finsupp.mapDomain_injective hφ).injOn).subset ?_
  rintro _ ⟨l, ⟨hl, hlA⟩, rfl⟩
  rw [Set.mem_preimage, ← Finsupp.mapDomain_comp]
  exact mapDomain_mem_setOf_sum_smul_eq hl hlA

/-- **Finitely many candidates below an area bound.** On a compact boundaryless manifold, let the
closed two-form `σ` tame `J`. If a set `s` of embedded pseudoholomorphic images has only finitely
many members in each class, then only finitely many of them have area `|⟨[σ], [S]⟩| ≤ R`. -/
theorem finite_sep_abs_closedFormHomologyPeriod_embeddedCurveClass_le
    (hσ : SmoothTwoForm.Tames σ.val J) {s : Set (Set X)}
    (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    (hfin : ∀ B, {S ∈ s | embeddedCurveClass J S = B}.Finite) (R : ℝ) :
    {S ∈ s | |closedFormHomologyPeriod σ
      ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| ≤ R}.Finite := by
  refine ((finite_setOf_embeddedCurveClass_abs_closedFormHomologyPeriod_le hσ R).biUnion
    fun B _ ↦ hfin B).subset fun S ⟨hS, hR⟩ ↦ ?_
  exact Set.mem_iUnion₂.2 ⟨embeddedCurveClass J S, ⟨S, hs S hS, rfl, hR⟩, hS, rfl⟩

/-- **Finitely many configurations of candidate embedded curves.** On a compact boundaryless
manifold, let the closed two-form `σ` tame `J`. If a set `s` of embedded pseudoholomorphic images
has only finitely many members in each class, then for every compatibility relation there are only
finitely many compatible configurations of candidates from `s` in each class `A`, so the weighted
count `TauCeti.configurationCount` in class `A` is a finite sum. -/
theorem finite_compatibleConfigurations_embeddedCurveClass (hσ : SmoothTwoForm.Tames σ.val J)
    {r : Set X → Set X → Prop} {s : Set (Set X)}
    (hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    (hfin : ∀ B, {S ∈ s | embeddedCurveClass J S = B}.Finite) (A : secondHomology X) :
    (compatibleConfigurations r (embeddedCurveClass J) s A).Finite := by
  obtain ⟨area, harea⟩ := exists_addMonoidHom_eq_abs hσ
  refine finite_compatibleConfigurations (fun S hS ↦ (harea S (hs S hS)).2) ?_
  refine (finite_sep_abs_closedFormHomologyPeriod_embeddedCurveClass_le hσ hs hfin
    (area A)).subset fun S ⟨hS, hSA⟩ ↦ ⟨hS, ?_⟩
  rwa [← (harea S (hs S hS)).1]

/-- **Finitely many configurations of embedded curves.** On a compact boundaryless manifold, let
the closed two-form `σ` tame `J`. If every class contains only finitely many embedded
pseudoholomorphic images, then there are only finitely many configurations of embedded
pseudoholomorphic curves in each class `A`. -/
theorem finite_embeddedCurveConfigurations (hσ : SmoothTwoForm.Tames σ.val J)
    (hfin : ∀ B, {S | IsEmbeddedPseudoholomorphicImage J S ∧ embeddedCurveClass J S = B}.Finite)
    (A : secondHomology X) : (embeddedCurveConfigurations J A).Finite := by
  rw [embeddedCurveConfigurations_def]
  exact finite_compatibleConfigurations_embeddedCurveClass hσ (fun _ hS ↦ hS)
    (s := {S | IsEmbeddedPseudoholomorphicImage J S}) hfin A

end SmoothTwoForm.Tames

end TauCeti
