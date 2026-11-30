/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology.Action
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Extend

/-!
# Scalarwise smoothness of lifted orbit maps

Every continuous real linear functional on the word-seminorm space tests the smoothness
of a lifted orbit map. Such a functional extends from the image of a finite word jet
by Hahn–Banach. Adjoint covariance expresses the coordinates of the lifted orbit jet
as finite sums of ordinary smooth orbit maps with smooth scalar coefficients.

For a Fréchet target, the scalarwise criterion gives convenient smoothness by testing
smooth curves. See Kriegl and Michor, *The Convenient Setting of Global Analysis*,
§§2.14 and 3.11.
-/

open scoped ContDiff Manifold

namespace ContRepresentation.LieSmoothSpace

open TauCeti TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι : Type*} [Fintype ι]
  {X : ι → LeftInvariantDerivation I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

omit [IsScalarTower ℝ 𝕜 V] [Fintype ι] in
private noncomputable def wordJet (k : ℕ) : LieSmoothSpace I π X →ₗ[𝕜] (BoundedWord ι k → V) :=
  LinearMap.pi fun w ↦ (lieSmoothVectors I π).subtype ∘ₗ wordAction I π X (List.ofFn w.2)
    ∘ₗ (linearEquiv I π X).toLinearMap

omit [IsScalarTower ℝ 𝕜 V] [Fintype ι] in
private theorem wordJet_apply (k : ℕ) (v : LieSmoothSpace I π X) (w : BoundedWord ι k) :
    wordJet k v w = (wordAction I π X (List.ofFn w.2) v.toSmooth : V) := by
  simp [wordJet]

omit [IsScalarTower ℝ 𝕜 V] [Fintype ι] in
private theorem wordJet_injective (k : ℕ) :
    Function.Injective (wordJet (I := I) (π := π) (X := X) k) := by
  intro v z h
  apply LieSmoothSpace.ext
  apply Subtype.ext
  simpa only [wordJet_apply, BoundedWord.ofFn_nil, wordAction_nil, one_apply_eq_self]
    using congrFun h (BoundedWord.nil : BoundedWord ι k)

omit [IsScalarTower ℝ 𝕜 V] in
private theorem exists_wordJet_extension (ℓ : LieSmoothSpace I π X →L[𝕜] 𝕜) :
    ∃ k : ℕ, ∃ L : (BoundedWord ι k → V) →L[𝕜] 𝕜, ∀ z, L (wordJet k z) = ℓ z := by
  classical
  let p := (normSeminorm 𝕜 𝕜).comp ℓ.toLinearMap
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (withSeminorms I π X) p ℓ.continuous.norm
  let k := s.sup id
  let J := wordJet (I := I) (π := π) (X := X) k
  let e := LinearEquiv.ofInjective J (wordJet_injective k)
  let L := ℓ.toLinearMap.comp e.symm.toLinearMap
  have hsup (z : LieSmoothSpace I π X) : (s.sup (seminormFamily I π X)) z ≤
      seminormFamily I π X k z := by
    refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi ↦ ?_
    simp only [seminormFamily_apply]
    exact wordSeminorm_mono X (Finset.le_sup (f := id) hi) _
  have hj (z : LieSmoothSpace I π X) : seminormFamily I π X k z ≤
      (Fintype.card (BoundedWord ι k) : ℝ) * ‖J z‖ := by
    simpa only [J, seminormFamily_apply, wordSeminorm_apply, wordJet_apply, nsmul_eq_mul]
      using Pi.sum_norm_apply_le_norm (J z)
  have hL (a : LinearMap.range J) : ‖L a‖ ≤
      (C : ℝ) * (Fintype.card (BoundedWord ι k) : ℝ) * ‖a‖ := by
    let z := e.symm a
    have hJa : J z = (a : BoundedWord ι k → V) := LinearEquiv.ofInjective_symm_apply J a
    have hc : ‖ℓ z‖ ≤ (C : ℝ) * (s.sup (seminormFamily I π X)) z := hC z
    change ‖ℓ z‖ ≤ (C : ℝ) * (Fintype.card (BoundedWord ι k) : ℝ) *
      ‖(a : BoundedWord ι k → V)‖
    rw [mul_assoc, ← hJa]
    exact hc.trans (mul_le_mul_of_nonneg_left ((hsup z).trans (hj z)) C.coe_nonneg)
  let T : LinearMap.range J →L[𝕜] 𝕜 := L.mkContinuous _ hL
  obtain ⟨T', hT', -⟩ := exists_extension_norm_eq (LinearMap.range J) T
  refine ⟨k, T', fun z ↦ ?_⟩
  rw [← LinearEquiv.ofInjective_apply (f := J) (h := wordJet_injective k) z, hT']
  change ℓ (e.symm (e z)) = ℓ z
  rw [LinearEquiv.symm_apply_apply]

omit [Fintype ι] in
private theorem contMDiff_translate_varyingWord
    {Y : G → ι → LeftInvariantDerivation I G}
    (hY : ∀ j, ContMDiff I 𝓘(ℝ, LeftInvariantDerivation I G) ∞ fun g ↦ Y g j)
    (v : lieSmoothVectors I π) (w : List ι)
    (L : Module.End 𝕜 (lieSmoothVectors I π)) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ π g (L (wordAction I π (Y g) w v) : V) := by
  classical
  induction w generalizing L with
  | nil =>
    simp only [wordAction_nil, one_apply_eq_self]
    exact (isLieSmoothVector_iff I π).1 ((mem_lieSmoothVectors I π).1 (L v).property)
  | cons j w ih =>
    let : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let b := Module.finBasis ℝ (LeftInvariantDerivation I G)
    have h (i : _) : ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦
        (b.repr (Y g j) i) • π g
          (L (lieSmoothVectorsDerivative I π (b i) (wordAction I π (Y g) w v)) : V) :=
      ((b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp (hY j)).smul
        (ih (L ∘ₗ lieSmoothVectorsDerivative I π (b i)))
    refine (ContMDiff.sum (t := Finset.univ) fun i _ ↦ h i).congr fun g ↦ ?_
    rw [wordAction_cons, mul_apply_eq_comp]
    conv_lhs => rw [← b.sum_repr (Y g j), lieSmoothVectorsDerivative_sum_smul]
    simp

/-- Every coordinate of the lifted orbit jet is smooth as a map into the original normed space. -/
public theorem contMDiff_wordAction_contRepresentation_apply
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (v : LieSmoothSpace I π X) (w : List ι) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦
      (wordAction I π X w (contRepresentation I π X hX g v).toSmooth : V) := by
  have hAd (j : ι) : ContMDiff I 𝓘(ℝ, LeftInvariantDerivation I G) ∞ fun g ↦
      Ad (I := I) g⁻¹ (X j) :=
    (contMDiff_Ad_apply (I := I) (G := G)).comp
      ((contMDiff_inv (I := I) (n := ∞)).prodMk contMDiff_const)
  refine (contMDiff_translate_varyingWord hAd v.toSmooth w 1).congr fun g ↦ ?_
  rw [one_apply_eq_self, toSmooth_contRepresentation_apply, ← mul_apply_eq_comp,
    wordAction_mul_lieSmoothVectorsAction, mul_apply_eq_comp, coe_lieSmoothVectorsAction_apply]

/-- The lifted orbit map is scalarwise smooth for the word-seminorm topology. In particular,
on the smooth Fréchet space of a strongly continuous Banach representation, every lifted orbit
has the scalarwise criterion for convenient smoothness. -/
public theorem contMDiff_realDual_contRepresentation_apply
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (v : LieSmoothSpace I π X)
    (ℓ : LieSmoothSpace I π X →L[ℝ] ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun g ↦ ℓ (contRepresentation I π X hX g v) := by
  obtain ⟨k, T, hT⟩ := exists_wordJet_extension (StrongDual.extendRCLike (𝕜 := 𝕜) ℓ)
  have hj : ContMDiff I 𝓘(ℝ, BoundedWord ι k → V) ∞ fun g ↦
      wordJet k (contRepresentation I π X hX g v) := by
    refine contMDiff_pi_module_iff.2 fun w ↦ ?_
    simpa only [wordJet_apply] using
      contMDiff_wordAction_contRepresentation_apply hX v (List.ofFn w.2)
  refine ((RCLike.reCLM (K := 𝕜)).contDiff.contMDiff.comp
    ((T.restrictScalars ℝ).contDiff.contMDiff.comp hj)).congr fun g ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', RCLike.reCLM_apply,
    hT, StrongDual.re_extendRCLike_apply]

end ContRepresentation.LieSmoothSpace
