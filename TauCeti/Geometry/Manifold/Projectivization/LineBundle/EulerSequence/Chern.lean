/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.EulerSequence.Smooth
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.HyperplaneClass
public import TauCeti.LinearAlgebra.Projectivization.EnriquesCover
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
import TauCeti.Topology.VectorBundle.ConstantRank
import TauCeti.Topology.VectorBundle.TrivialEmbedding
import TauCeti.Topology.VectorBundle.Projectivization.Chern.Subbundle
import TauCeti.Topology.VectorBundle.Projectivization.Chern.FirstChernClass
import TauCeti.Topology.VectorBundle.Projectivization.Splitting.Chern
import Mathlib.Tactic.NoncommRing

/-!
# Integral Chern classes of the projective tangent bundle

The Euler middle bundle is an ordered sum of positive twist lines. Embedding the common line
in a trivial Hermitian bundle realizes both the coordinate splitting and the splitting into the
original radial line and tangent lift. Whitney's formula and normalization give the total tangent
class as a power of one plus the positive hyperplane class.

For complex projective five-space we compute the two lowest positive-degree classes and pull
them back along the inclusion of the common zero locus of the Enriques quadrics.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, §15.A, (15.3), (15.7).
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, §14, Theorem 14.10.
-/

noncomputable section

open Bundle CategoryTheory DirectSum Function Module MonoidalCategory TauCeti
open scoped Manifold LinearAlgebra.Projectivization InnerProductSpace Topology

section
open GradedMonoid
variable {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)] [GSemiring A]

private def homogeneousPower (h : A 1) : (k : ℕ) → A k
  | 0 => GOne.one
  | k + 1 => GMul.mul (homogeneousPower h k) h

private theorem of_homogeneousPower (h : A 1) (k : ℕ) :
    of A k (homogeneousPower h k) = of A 1 h ^ k := by
  induction k with
  | zero => exact (one_def A).symm
  | succ k ih =>
    calc
      _ = of A k (homogeneousPower h k) * of A 1 h :=
        (of_mul_of (homogeneousPower h k) h).symm
      _ = _ := by rw [ih, pow_succ]

private theorem homogeneousPower_one (h : A 1) : homogeneousPower h 1 = h := by
  have hh : of A 1 (homogeneousPower h 1) = of A 1 h :=
    (of_homogeneousPower h 1).trans (pow_one _)
  simpa only [of_eq_same] using congrArg (fun x : ⨁ i, A i ↦ x 1) hh

private theorem homogeneousPower_two (h : A 1) : homogeneousPower h 2 = GMul.mul h h := by
  change GMul.mul (homogeneousPower h 1) h = _
  rw [homogeneousPower_one]

private theorem eulerPowerSixExpansion {R : Type*} [Semiring R] (a : R) :
    (1 + a) ^ 6 = 1 + 6 • a + 15 • a ^ 2 + 20 • a ^ 3 + 15 • a ^ 4 + 6 • a ^ 5 + a ^ 6 := by
  noncomm_ring

private theorem eulerGradedExpansion (h : A 1) :
    (1 + of A 1 h) ^ 6 =
      of A 0 GOne.one + of A 1 (6 • h) + of A 2 (15 • homogeneousPower h 2) +
        of A 3 (20 • homogeneousPower h 3) + of A 4 (15 • homogeneousPower h 4) +
          of A 5 (6 • homogeneousPower h 5) + of A 6 (homogeneousPower h 6) := by
  simp only [map_nsmul, of_homogeneousPower, ← one_def]
  exact eulerPowerSixExpansion (of A 1 h)

private theorem eulerPowerSixCoefficients (h : A 1) :
    ((1 + of A 1 h) ^ 6 : ⨁ i, A i) 1 = 6 • h ∧
      ((1 + of A 1 h) ^ 6 : ⨁ i, A i) 2 = 15 • GMul.mul h h := by
  constructor
  · have h₁ := congrArg (fun x : ⨁ i, A i ↦ x 1) (eulerGradedExpansion h)
    simpa only [DirectSum.add_apply, of_eq_same,
      of_eq_of_ne 0 1 _ (by decide), of_eq_of_ne 2 1 _ (by decide),
      of_eq_of_ne 3 1 _ (by decide), of_eq_of_ne 4 1 _ (by decide),
      of_eq_of_ne 5 1 _ (by decide), of_eq_of_ne 6 1 _ (by decide),
      zero_add, add_zero] using h₁
  · have h₂ := congrArg (fun x : ⨁ i, A i ↦ x 2) (eulerGradedExpansion h)
    simpa only [DirectSum.add_apply, of_eq_same,
      of_eq_of_ne 0 2 _ (by decide), of_eq_of_ne 1 2 _ (by decide),
      of_eq_of_ne 3 2 _ (by decide), of_eq_of_ne 4 2 _ (by decide),
      of_eq_of_ne 5 2 _ (by decide), of_eq_of_ne 6 2 _ (by decide),
      zero_add, add_zero, homogeneousPower_two] using h₂

end

attribute [local instance 1100] ModuleCat.instLinear

local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

private theorem eulerPowerSixIntegralCup (X : TopCat.{0}) (h : evenH(X) 1) :
    let c := (1 + DirectSum.of evenH(X) 1 h) ^ 6
    c 1 = 6 • h ∧ c 2 = 15 • X.singularCup ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl h h := by
  have hcoeff := eulerPowerSixCoefficients (A := evenH(X)) h
  refine ⟨hcoeff.1, hcoeff.2.trans ?_⟩
  have hcup : GradedMonoid.GMul.mul (A := evenH(X)) h h =
      X.singularCup ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl h h :=
    X.evenSingularCohomologyGCommRing_gMul (i := 1) (j := 1) h h
  exact congrArg (fun c : evenH(X) 2 ↦ 15 • c) hcup

private theorem eulerIntegralCupPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (h : evenH(Y) 1)
    (c : ⨁ i, evenH(Y) i)
    (h₁ : c 1 = 6 • h)
    (h₂ : c 2 = 15 • Y.singularCup ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl h h) :
    let h' : evenH(X) 1 := TopCat.singularCohomologyMap f 2 h
    let c' := TopCat.evenSingularCohomologyAlgHom (k := ℤ) f c
    c' 1 = 6 • h' ∧ c' 2 = 15 • X.singularCup ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl h' h' := by
  dsimp only
  constructor
  · rw [TopCat.evenSingularCohomologyAlgHom_apply, h₁, map_nsmul]
  · rw [TopCat.evenSingularCohomologyAlgHom_apply, h₂, map_nsmul]
    exact congrArg (fun a : evenH(X) 2 ↦ 15 • a)
      (TopCat.singularCup_naturality f ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl h h).symm

private def eulerChernCoefficients {X : TopCat.{0}} (c : ⨁ i, evenH(X) i) (h : evenH(X) 1) : Prop :=
  c 1 = 6 • h ∧ c 2 = 15 • X.singularCup ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl h h

private theorem eulerChernCoefficients_power (X : TopCat.{0}) (h : evenH(X) 1) :
    eulerChernCoefficients ((1 + DirectSum.of evenH(X) 1 h) ^ 6) h :=
  eulerPowerSixIntegralCup X h

private theorem eulerChernCoefficients_congr {X : TopCat.{0}} (h : evenH(X) 1)
    {c c' : ⨁ i, evenH(X) i} (hc : c = c') (hclasses : eulerChernCoefficients c' h) :
    eulerChernCoefficients c h :=
  (congrArg (fun t ↦ eulerChernCoefficients t h) hc).mpr hclasses

private theorem subbundleFirstChernClass_eq_of_range {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
    [ContinuousFiberNorm F E]
    {L : B → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [∀ x, T2Space (L x)] [∀ x, IsTopologicalAddGroup (L x)]
    [∀ x, ContinuousSMul ℂ (L x)] [∀ x, FiniteDimensional ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (φ : ∀ x, L x →L[ℂ] E x) (hφ : ∀ x, Injective (φ x))
    (hc : Continuous fun p : TotalSpace ℂ L ↦ TotalSpace.mk' F p.proj (φ p.proj p.snd))
    (hW : HasLocalSubbundleFrames F (Fin 1) fun x ↦ (φ x).toLinearMap.range) :
    hW.totalChernClass 1 = (TopCat.of B).uliftIntegralCohomologyEquiv 2 (firstChernClass ℂ L) := by
  let W := fun x ↦ (φ x).toLinearMap.range
  let := subbundleTopology F (F' := Fin 1 → ℂ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin 1 → ℂ) W
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 1)) = finrank ℂ (Fin 1 → ℂ)) := ⟨by simp⟩
  let Φ (x : B) : L x ≃L[ℂ] W x :=
    (LinearEquiv.ofInjective (φ x).toLinearMap (hφ x)).toContinuousLinearEquiv
  have hΦ : Continuous (fun p : TotalSpace ℂ L ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := fun x ↦ ↥(W x)) p.proj (Φ p.proj p.snd)) :=
    (isEmbedding_totalSpace_subbundle F (Fin 1 → ℂ) W).continuous_iff.2 (by
      change Continuous (fun p : TotalSpace ℂ L ↦ TotalSpace.mk' F p.proj (φ p.proj p.snd))
      exact hc)
  have hfirst := firstChernClass_eq_of_fiberwise hΦ
  calc
    hW.totalChernClass 1 =
        TauCeti.totalChernClass (Fin 1 → ℂ) (fun x ↦ ↥(W x)) (EuclideanSpace ℂ (Fin 1)) 1 :=
      congrArg (fun (c : ⨁ k, evenH(TopCat.of B) k) ↦ c 1) hW.totalChernClass_def
    _ = chernClass (Fin 1 → ℂ) (fun x ↦ ↥(W x)) (EuclideanSpace ℂ (Fin 1)) 1 := totalChernClass_apply 1
    _ = _ := by rw [chernClass_one_eq_uliftIntegralCohomologyEquiv_firstChernClass, ← hfirst]

namespace Projectivization

private abbrev Base (n : ℕ) := ℙ ℂ (Fin (n + 1) → ℂ)
private abbrev Line (n : ℕ) := (twistCore (𝕜 := ℂ) (n := n) 1).Fiber

variable {n N : ℕ}

/-- Apply the same embedding to every ordered coordinate of the Euler middle bundle. -/
def eulerMiddleEmbedding
    (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (x : Base n) :
    (eulerMiddle n).Fiber x →L[ℂ] EuclideanSpace ℂ (Fin (n + 1) × Fin N) :=
  let e := (WithLp.linearEquiv 2 ℂ ((Fin (n + 1) × Fin N) → ℂ)).symm.toContinuousLinearEquiv
  e.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun p : Fin (n + 1) × Fin N ↦
        (ContinuousLinearMap.proj p.2).comp ((j x).comp (ContinuousLinearMap.proj p.1)))

theorem eulerMiddleEmbedding_apply
    (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (x : Base n)
    (a : (eulerMiddle n).Fiber x) (p : Fin (n + 1) × Fin N) :
    (eulerMiddleEmbedding j x a) p = j x (a p.1) p.2 := by
  rfl

theorem continuous_eulerMiddleEmbedding
    (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ))
    (hj : Continuous fun p : TotalSpace ℂ (Line n) ↦ j p.proj p.snd) :
    Continuous fun p : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber ↦
      eulerMiddleEmbedding j p.proj p.snd := by
  let e := (WithLp.linearEquiv 2 ℂ ((Fin (n + 1) × Fin N) → ℂ)).symm.toContinuousLinearEquiv
  refine e.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  change Continuous fun p : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber ↦
    j p.proj (p.snd i.1) i.2
  have hi := (contMDiff_twistSumCore_apply (n := n) (𝕜 := ℂ) (fun _ : Fin (n + 1) ↦ (1 : ℤ))
    i.1 (r := 1)).continuous
  exact (continuous_apply i.2).comp (hj.comp hi)

theorem injective_eulerMiddleEmbedding
    (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (hj : ∀ x, Injective (j x)) (x : Base n) :
    Injective (eulerMiddleEmbedding j x) := by
  intro a b hab
  funext i
  apply hj x
  funext k
  simpa only [eulerMiddleEmbedding_apply] using
    congrArg (fun q : EuclideanSpace ℂ (Fin (n + 1) × Fin N) ↦ q (i, k)) hab

/-- The tangent injection determined by the Hermitian splitting is continuous on total spaces. -/
public theorem continuous_eulerTangentLift :
    Continuous (fun p : TangentBundle 𝓘(ℂ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) ↦
      TotalSpace.mk' (Fin (n + 1) → ℂ) (E := (eulerMiddle n).Fiber) p.proj
        ((eulerSplitting p.proj).symm (0, p.snd))) :=
  contMDiff_eulerSplittingInverse.continuous.comp (continuous_const.prodMk continuous_id)

/-- The two injections of the Euler splitting have complementary images in the middle fibre. -/
theorem isCompl_eulerRadial_eulerTangent (x : Base n) :
    IsCompl (eulerRadial x).toLinearMap.range
      (((eulerSplitting x).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℂ ℂ (TangentSpace 𝓘(ℂ, Fin n → ℂ) x))).toLinearMap.range) := by
  let T := TangentSpace 𝓘(ℂ, Fin n → ℂ) x
  let e := (eulerSplitting x).symm.toLinearEquiv
  have hr : (eulerRadial x).toLinearMap = (e : ℂ × T →ₗ[ℂ] (eulerMiddle n).Fiber x).comp
      (LinearMap.inl ℂ ℂ T) := by
    apply LinearMap.ext
    intro c
    exact (eulerSplitting_symm_radial x c).symm
  rw [hr]
  change IsCompl ((e.toLinearMap.comp (LinearMap.inl ℂ ℂ T)).range)
    ((e.toLinearMap.comp (LinearMap.inr ℂ ℂ T)).range)
  rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_inl, LinearMap.range_inr]
  exact Submodule.isCompl_map e (Submodule.isCompl_fst_snd ℂ ℂ T)

abbrev eulerMiddleImage
    (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (x : Base n) :=
  (eulerMiddleEmbedding j x).toLinearMap.range

def eulerMiddleImageEquiv
    (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (hj : ∀ x, Injective (j x)) (x : Base n) :
    (eulerMiddle n).Fiber x ≃L[ℂ] eulerMiddleImage j x :=
  (LinearEquiv.ofInjective (eulerMiddleEmbedding j x).toLinearMap
    (injective_eulerMiddleEmbedding j hj x)).toContinuousLinearEquiv

def eulerCoordinateInjection
    (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (hj : ∀ x, Injective (j x))
    (i : Fin (n + 1)) (x : Base n) : Line n x →L[ℂ] eulerMiddleImage j x :=
  (eulerMiddleImageEquiv j hj x).toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : Fin (n + 1) ↦ ℂ) i)

theorem eulerCoordinateInjection_apply
    (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (hj : ∀ x, Injective (j x))
    (i : Fin (n + 1)) (x : Base n) (c : Line n x) (p : Fin (n + 1) × Fin N) :
    ((eulerCoordinateInjection j hj i x c).val) p = j x (Pi.single (M := fun _ ↦ ℂ) i c p.1) p.2 := by
  rfl

theorem isOrtho_eulerCoordinateRanges
    (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (hj : ∀ x, Injective (j x))
    (x : Base n) {i l : Fin (n + 1)} (hil : i ≠ l) :
    Submodule.IsOrtho (𝕜 := ℂ) (E := eulerMiddleImage j x)
      (eulerCoordinateInjection j hj i x).toLinearMap.range
      (eulerCoordinateInjection j hj l x).toLinearMap.range := by
  intro u hu w hw
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hw
  change inner ℂ (eulerCoordinateInjection j hj l x b).val
    (eulerCoordinateInjection j hj i x c).val = 0
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [eulerCoordinateInjection_apply, eulerCoordinateInjection_apply]
  by_cases hp : p.1 = i
  · have hzero : (Pi.single (M := fun _ : Fin (n + 1) ↦ ℂ) l b p.1 : Line n x) =
        (0 : Line n x) := Pi.single_eq_of_ne (hp.trans_ne hil) _
    have hjzero := (congrArg (j x) hzero).trans (map_zero (j x))
    rw [congrFun hjzero p.2]
    exact inner_zero_left _
  · have hzero : (Pi.single (M := fun _ : Fin (n + 1) ↦ ℂ) i c p.1 : Line n x) =
        (0 : Line n x) := Pi.single_eq_of_ne hp _
    have hjzero := (congrArg (j x) hzero).trans (map_zero (j x))
    rw [congrFun hjzero p.2]
    exact inner_zero_right _

theorem iSup_eulerCoordinateRanges
    (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (hj : ∀ x, Injective (j x)) (x : Base n) :
    (⨆ i : Fin (n + 1), (eulerCoordinateInjection j hj i x).toLinearMap.range) = ⊤ := by
  apply top_unique
  intro u _
  let e := eulerMiddleImageEquiv j hj x
  let a : Fin (n + 1) → ℂ := e.symm u
  have ha : (∑ i : Fin (n + 1), Pi.single i (a i)) = a := by
    funext i
    simpa only [Finset.sum_apply, Finset.mem_univ, ite_true] using Finset.sum_pi_single i a Finset.univ
  have hu : (∑ i : Fin (n + 1), eulerCoordinateInjection j hj i x (a i)) = u := by
    change (∑ i : Fin (n + 1), e (Pi.single i (a i))) = u
    calc
      _ = e (∑ i : Fin (n + 1), Pi.single i (a i)) :=
        (map_sum e (fun i : Fin (n + 1) ↦ Pi.single i (a i)) Finset.univ).symm
      _ = e a := congrArg e ha
      _ = u := e.apply_symm_apply u
  rw [← hu]
  exact Submodule.sum_mem _ fun i _ ↦
    le_iSup (fun i ↦ (eulerCoordinateInjection j hj i x).toLinearMap.range) i ⟨a i, rfl⟩

section

private abbrev Tangent {n : ℕ} (x : Base n) := TangentSpace 𝓘(ℂ, Fin n → ℂ) x

variable (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (hj : ∀ x, Injective (j x))

def eulerRadialInImage (x : Base n) : ℂ →L[ℂ] eulerMiddleImage j x :=
  (eulerMiddleImageEquiv j hj x).toContinuousLinearMap.comp (eulerRadial x)

def eulerTangentInImage (x : Base n) : Tangent x →L[ℂ] eulerMiddleImage j x :=
  (eulerMiddleImageEquiv j hj x).toContinuousLinearMap.comp
    ((eulerSplitting x).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℂ ℂ (Tangent x)))

theorem injective_eulerRadialInImage (x : Base n) :
    Injective (eulerRadialInImage j hj x) :=
  (eulerMiddleImageEquiv j hj x).injective.comp (injective_eulerRadial x)

theorem injective_eulerTangentInImage (x : Base n) :
    Injective (eulerTangentInImage j hj x) := by
  intro v w h
  have h' := (eulerMiddleImageEquiv j hj x).injective h
  exact congrArg Prod.snd ((eulerSplitting x).symm.injective h')

theorem isCompl_eulerImageRadialTangent (x : Base n) :
    IsCompl (eulerRadialInImage j hj x).toLinearMap.range
      (eulerTangentInImage j hj x).toLinearMap.range := by
  let e := (eulerMiddleImageEquiv j hj x).toLinearEquiv
  change IsCompl
    ((e.toLinearMap.comp (eulerRadial x).toLinearMap).range)
    ((e.toLinearMap.comp ((eulerSplitting x).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℂ ℂ (Tangent x))).toLinearMap).range)
  rw [LinearMap.range_comp, LinearMap.range_comp]
  exact Submodule.isCompl_map e (isCompl_eulerRadial_eulerTangent x)

private theorem radialInAmbient_apply (x : Base n) (a : ℂ) :
    (eulerRadialInImage j hj x a).val = eulerMiddleEmbedding j x (eulerRadial x a) := rfl

private theorem tangentInAmbient_apply (x : Base n) (v : Tangent x) :
    (eulerTangentInImage j hj x v).val =
      eulerMiddleEmbedding j x ((eulerSplitting x).symm (0, v)) := rfl

private theorem coordinateInAmbient_apply (i : Fin (n + 1)) (x : Base n) (a : Line n x) :
    (eulerCoordinateInjection j hj i x a).val =
      eulerMiddleEmbedding j x (Pi.single (M := fun _ ↦ ℂ) i a) := rfl

theorem continuous_eulerRadialInAmbient
    (hc : Continuous fun p : TotalSpace ℂ (Line n) ↦ j p.proj p.snd) :
    Continuous fun p : Base n × ℂ ↦ (eulerRadialInImage j hj p.1 p.2).val := by
  simp only [radialInAmbient_apply]
  let f (p : Base n × ℂ) : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber :=
    ⟨p.1, eulerRadial p.1 p.2⟩
  let g (p : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber) :=
    eulerMiddleEmbedding j p.proj p.snd
  change Continuous (g ∘ f)
  have hf : Continuous f := (contMDiff_eulerRadial (n := n)).continuous
  have hg : Continuous g := continuous_eulerMiddleEmbedding j hc
  exact hg.comp hf

theorem continuous_eulerTangentInAmbient
    (hc : Continuous fun p : TotalSpace ℂ (Line n) ↦ j p.proj p.snd) :
    Continuous fun p : TotalSpace (Fin n → ℂ) Tangent ↦ (eulerTangentInImage j hj p.proj p.snd).val := by
  simp only [tangentInAmbient_apply]
  let f (p : TotalSpace (Fin n → ℂ) Tangent) :
      TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber :=
    ⟨p.proj, (eulerSplitting p.proj).symm (0, p.snd)⟩
  let g (p : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber) :=
    eulerMiddleEmbedding j p.proj p.snd
  change Continuous (g ∘ f)
  have hf : Continuous f := continuous_eulerTangentLift (n := n)
  have hg : Continuous g := continuous_eulerMiddleEmbedding j hc
  exact hg.comp hf

theorem continuous_eulerCoordinateInAmbient
    (hc : Continuous fun p : TotalSpace ℂ (Line n) ↦ j p.proj p.snd) (i : Fin (n + 1)) :
    Continuous fun p : TotalSpace ℂ (Line n) ↦ (eulerCoordinateInjection j hj i p.proj p.snd).val := by
  simp only [coordinateInAmbient_apply]
  let f (p : TotalSpace ℂ (Line n)) :
      TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber :=
    ⟨p.proj, Pi.single (M := fun _ ↦ ℂ) i p.snd⟩
  let g (p : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber) :=
    eulerMiddleEmbedding j p.proj p.snd
  change Continuous (g ∘ f)
  have hf : Continuous f := (contMDiff_twistSumCore_single (n := n) (𝕜 := ℂ)
    (fun _ : Fin (n + 1) ↦ (1 : ℤ)) i (r := 1)).continuous
  have hg : Continuous g := continuous_eulerMiddleEmbedding j hc
  exact hg.comp hf

end

section Frames

private abbrev Ambient (n N : ℕ) := EuclideanSpace ℂ (Fin (n + 1) × Fin N)

variable {n N : ℕ}
  (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)) (hj : ∀ x, Injective (j x))
  (hc : Continuous fun p : TotalSpace ℂ (Line n) ↦ j p.proj p.snd)

include hj hc in
/-- The coordinate embedding of the native Euler middle bundle has continuous local frames. -/
theorem eulerMiddleImageFrames :
    HasLocalSubbundleFrames (Ambient n N) (Fin (n + 1)) (eulerMiddleImage j) := by
  let φ (x : Base n) : (eulerMiddle n).Fiber x →L[ℂ] Trivial (Base n) (Ambient n N) x :=
    eulerMiddleEmbedding j x
  have hφ : Continuous (fun p : TotalSpace (Fin (n + 1) → ℂ) (eulerMiddle n).Fiber ↦
      TotalSpace.mk' (Ambient n N) (E := Trivial (Base n) (Ambient n N)) p.proj (φ p.proj p.snd)) :=
    (Trivial.isInducing_toProd (Base n) (Ambient n N)).continuous_iff.2
      ((FiberBundle.continuous_proj _ _).prodMk (continuous_eulerMiddleEmbedding j hc))
  simpa only [finrank_fin_fun] using
    hasLocalSubbundleFrames_range_of_injective ((continuous_hom_bundle_iff φ).2 hφ)
      (injective_eulerMiddleEmbedding j hj)

private abbrev MiddleImage (x : Base n) := ↥(eulerMiddleImage j x)

variable [hM : Fact (HasLocalSubbundleFrames (Ambient n N) (Fin (n + 1)) (eulerMiddleImage j))]

local instance : TopologicalSpace (TotalSpace (Fin (n + 1) → ℂ) (MiddleImage j)) :=
  subbundleTopology (Ambient n N) (F' := Fin (n + 1) → ℂ) (eulerMiddleImage j)
local instance : FiberBundle (Fin (n + 1) → ℂ) (MiddleImage j) := hM.out.fiberBundle
local instance : VectorBundle ℂ (Fin (n + 1) → ℂ) (MiddleImage j) := hM.out.vectorBundle
local instance : ContinuousFiberNorm (Fin (n + 1) → ℂ) (MiddleImage j) :=
  continuousFiberNorm_subbundle (Ambient n N) (Fin (n + 1) → ℂ) (eulerMiddleImage j)

omit hM in
private theorem continuous_image_totalSpace {X : Type*} [TopologicalSpace X] {b : X → Base n}
    {v : ∀ x, eulerMiddleImage j (b x)} (hb : Continuous b)
    (hv : Continuous fun x ↦ (v x).val) :
    Continuous (fun x ↦ TotalSpace.mk' (Fin (n + 1) → ℂ) (E := MiddleImage j) (b x) (v x)) :=
  (isEmbedding_totalSpace_subbundle (Ambient n N) (Fin (n + 1) → ℂ)
    (eulerMiddleImage j)).continuous_iff.2
    ((Trivial.isInducing_toProd (Base n) (Ambient n N)).continuous_iff.2 (hb.prodMk hv))

omit hM in
include hc in
theorem continuous_eulerCoordinateInImage (i : Fin (n + 1)) :
    Continuous (fun p : TotalSpace ℂ (Line n) ↦ TotalSpace.mk' (Fin (n + 1) → ℂ)
      (E := MiddleImage j) p.proj (eulerCoordinateInjection j hj i p.proj p.snd)) :=
  continuous_image_totalSpace j (FiberBundle.continuous_proj _ _) (continuous_eulerCoordinateInAmbient j hj hc i)

omit hM in
include hc in
theorem continuous_eulerRadialInImage :
    Continuous (fun p : TotalSpace ℂ (Trivial (Base n) ℂ) ↦ TotalSpace.mk' (Fin (n + 1) → ℂ)
      (E := MiddleImage j) p.proj (eulerRadialInImage j hj p.proj p.snd)) := by
  let f := Trivial.homeomorphProd (Base n) ℂ
  let g (p : Base n × ℂ) := (eulerRadialInImage j hj p.1 p.2).val
  have hg : Continuous g := continuous_eulerRadialInAmbient j hj hc
  let v (p : TotalSpace ℂ (Trivial (Base n) ℂ)) := eulerRadialInImage j hj p.proj p.snd
  have hv : Continuous (fun p ↦ (v p).val) := by
    change Continuous (g ∘ f)
    exact hg.comp f.continuous
  exact continuous_image_totalSpace j (v := v) (FiberBundle.continuous_proj _ _) hv

omit hM in
include hc in
theorem continuous_eulerTangentInImage :
    Continuous (fun p : TotalSpace (Fin n → ℂ) Tangent ↦ TotalSpace.mk' (Fin (n + 1) → ℂ)
      (E := MiddleImage j) p.proj (eulerTangentInImage j hj p.proj p.snd)) :=
  continuous_image_totalSpace j (FiberBundle.continuous_proj _ _) (continuous_eulerTangentInAmbient j hj hc)

omit hM in
private theorem injective_eulerCoordinate (i : Fin (n + 1)) (x : Base n) :
    Injective (eulerCoordinateInjection j hj i x) := by
  intro c b h
  have h' : Pi.single (M := fun _ ↦ ℂ) i c = Pi.single (M := fun _ ↦ ℂ) i b :=
    (eulerMiddleImageEquiv j hj x).injective h
  exact Pi.single_injective (M := fun _ ↦ ℂ) i h'

include hc in
theorem eulerCoordinateFrames (i : Fin (n + 1)) :
    HasLocalSubbundleFrames (Fin (n + 1) → ℂ) (Fin 1)
      (fun x ↦ (eulerCoordinateInjection j hj i x).toLinearMap.range) := by
  simpa only [finrank_self] using hasLocalSubbundleFrames_range_of_injective
    ((continuous_hom_bundle_iff (eulerCoordinateInjection j hj i)).2
      (continuous_eulerCoordinateInImage j hj hc i)) (injective_eulerCoordinate j hj i)

include hc in
theorem eulerRadialFrames :
    HasLocalSubbundleFrames (Fin (n + 1) → ℂ) (Fin 1)
      (fun x ↦ (eulerRadialInImage j hj x).toLinearMap.range) := by
  simpa only [finrank_self] using hasLocalSubbundleFrames_range_of_injective
    ((continuous_hom_bundle_iff (eulerRadialInImage j hj)).2
      (continuous_eulerRadialInImage j hj hc)) (injective_eulerRadialInImage j hj)

include hc in
theorem eulerTangentFrames :
    HasLocalSubbundleFrames (Fin (n + 1) → ℂ) (Fin n)
      (fun x ↦ (eulerTangentInImage j hj x).toLinearMap.range) := by
  simpa only [finrank_fin_fun] using hasLocalSubbundleFrames_range_of_injective
    ((continuous_hom_bundle_iff (eulerTangentInImage j hj)).2
      (continuous_eulerTangentInImage j hj hc)) (injective_eulerTangentInImage j hj)

/-- The positive hyperplane class expressed in degree one of even integral cohomology. -/
public abbrev integralHyperplaneClass (n : ℕ) : evenH(TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) 1 :=
  (TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))).uliftIntegralCohomologyEquiv 2 (hyperplaneClass n)

private theorem eulerCoordinateFirstChern (i : Fin (n + 1)) :
    (eulerCoordinateFrames j hj hc i).totalChernClass (E := MiddleImage j) 1 = integralHyperplaneClass n := by
  have (x : Base n) : T2Space (Line n x) := inferInstanceAs (T2Space ℂ)
  have (x : Base n) : IsTopologicalAddGroup (Line n x) := inferInstanceAs (IsTopologicalAddGroup ℂ)
  have (x : Base n) : ContinuousSMul ℂ (Line n x) := inferInstanceAs (ContinuousSMul ℂ ℂ)
  have (x : Base n) : FiniteDimensional ℂ (Line n x) := inferInstanceAs (FiniteDimensional ℂ ℂ)
  let φ (x : Base n) : Line n x →L[ℂ] MiddleImage j x := eulerCoordinateInjection j hj i x
  have hφ (x : Base n) : Injective (φ x) := injective_eulerCoordinate j hj i x
  have hcφ : Continuous (fun p : TotalSpace ℂ (Line n) ↦
      TotalSpace.mk' (Fin (n + 1) → ℂ) (E := MiddleImage j) p.proj (φ p.proj p.snd)) :=
    continuous_eulerCoordinateInImage j hj hc i
  let hW : HasLocalSubbundleFrames (Fin (n + 1) → ℂ) (Fin 1)
      (fun x ↦ (φ x).toLinearMap.range) := eulerCoordinateFrames j hj hc i
  have hfirst := subbundleFirstChernClass_eq_of_range
    (B := Base n) (F := Fin (n + 1) → ℂ) (E := MiddleImage j) (L := Line n) φ hφ hcφ hW
  unfold integralHyperplaneClass
  rw [hyperplaneClass_def]
  exact hfirst

private theorem eulerRadialTotalChern :
    (eulerRadialFrames j hj hc).totalChernClass (E := MiddleImage j) = 1 := by
  have : Fact (finrank ℂ ℂ = finrank ℂ ℂ) := ⟨rfl⟩
  have hrank : finrank ℂ ℂ = 1 := finrank_self ℂ
  rw [(eulerRadialFrames j hj hc).totalChernClass_eq_of_range_eq (E := MiddleImage j)
    (φ := fun x ↦ (eulerRadialInImage j hj x).toLinearMap) (V' := ℂ)
    (injective_eulerRadialInImage j hj) (fun _ ↦ rfl) (continuous_eulerRadialInImage j hj hc),
    totalChernClass_eq_one_add_of_finrank_eq_one hrank, chernClass_trivial_eq_zero _ _ one_ne_zero,
    map_zero, add_zero]

/-- The total Chern class of the native tangent bundle, represented by the image of its
Hermitian lift, is a power of the positive hyperplane class. -/
theorem eulerTangentTotalChern_eq_pow :
    (eulerTangentFrames j hj hc).totalChernClass (E := MiddleImage j) =
      (1 + DirectSum.of evenH(TopCat.of (Base n)) 1 (integralHyperplaneClass n)) ^ (n + 1) := by
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = finrank ℂ (Fin (n + 1) → ℂ)) :=
    ⟨by simp⟩
  let W (i : Fin (n + 1)) (x : Base n) := (eulerCoordinateInjection j hj i x).toLinearMap.range
  have hs : IsOrthogonalLineSplitting (𝕜 := ℂ) (Fin (n + 1) → ℂ) (E := MiddleImage j) W := by
    constructor
    · exact eulerCoordinateFrames j hj hc
    · intro x i l hil
      exact isOrtho_eulerCoordinateRanges j hj x hil
    · intro x
      exact iSup_eulerCoordinateRanges j hj x
  have hcomp := (eulerRadialFrames j hj hc).totalChernClass_eq_mul_of_isCompl (E := MiddleImage j)
    (eulerTangentFrames j hj hc) (V := EuclideanSpace ℂ (Fin (n + 1)))
    (isCompl_eulerImageRadialTangent j hj)
  rw [eulerRadialTotalChern j hj hc, one_mul] at hcomp
  rw [← hcomp, hs.totalChernClass_eq_prod (E := MiddleImage j)]
  let t := 1 + DirectSum.of evenH(TopCat.of (Base n)) 1 (integralHyperplaneClass n)
  calc
    _ = ∏ _ : Fin (n + 1), t := by
      apply Finset.prod_congr rfl
      intro i _
      change 1 + DirectSum.of evenH(TopCat.of (Base n)) 1
        ((eulerCoordinateFrames j hj hc i).totalChernClass (E := MiddleImage j) 1) = t
      exact congrArg (fun a ↦ 1 + DirectSum.of evenH(TopCat.of (Base n)) 1 a)
        (eulerCoordinateFirstChern j hj hc i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

include hc in
/-- The total class computed from a fixed embedding of the positive twist line. -/
def eulerTangentTotalChernForEmbedding : ⨁ i, evenH(TopCat.of (Base n)) i :=
  (eulerTangentFrames j hj hc).totalChernClass (E := MiddleImage j)

/-- The embedding in the Whitney formula exists for the actual positive twist line. -/
theorem exists_eulerLineEmbedding (n : ℕ) :
    ∃ (N : ℕ) (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)),
      Continuous (fun p : TotalSpace ℂ (Line n) ↦ j p.proj p.snd) ∧ ∀ x, Injective (j x) :=
  exists_continuous_injective_fin_of_compactSpace (𝕜 := ℂ) (F := ℂ) (E := Line n)

/-- The actual inclusion of the common zero locus of the three Enriques quadrics. -/
public def enriquesEulerInclusion : C(enriquesZeroSet, ℙ ℂ (Fin 6 → ℂ)) := ⟨Subtype.val, continuous_subtypeVal⟩

local instance : CompactSpace enriquesZeroSet := by
  apply isCompact_iff_compactSpace.mp
  rw [enriquesZeroSet_eq]
  exact isCompact_complexProjectiveZeroLocus enriquesQuadric

section Enriques

variable (j₅ : ∀ x : Base 5, Line 5 x →L[ℂ] (Fin N → ℂ))
  (hj₅ : ∀ x, Injective (j₅ x)) (hc₅ : Continuous fun p : TotalSpace ℂ (Line 5) ↦ j₅ p.proj p.snd)
  [Fact (HasLocalSubbundleFrames (Ambient 5 N) (Fin 6) (eulerMiddleImage j₅))]

/-- The first two integral Chern classes of the native tangent bundle of the projective
five-space. -/
theorem eulerTangentChernClasses_five :
    eulerChernCoefficients ((eulerTangentFrames j₅ hj₅ hc₅).totalChernClass (E := MiddleImage j₅))
      (integralHyperplaneClass 5) :=
  eulerChernCoefficients_congr (integralHyperplaneClass 5) (eulerTangentTotalChern_eq_pow j₅ hj₅ hc₅)
    (eulerChernCoefficients_power (TopCat.of (Base 5)) (integralHyperplaneClass 5))

/-- The pullback of the positive hyperplane class along the actual Enriques inclusion. -/
public abbrev enriquesEulerHyperplaneClass : evenH(TopCat.of enriquesZeroSet) 1 :=
  TopCat.singularCohomologyMap (TopCat.ofHom enriquesEulerInclusion) 2 (integralHyperplaneClass 5)

/-- The first two integral Chern classes of the ambient tangent restricted to the Enriques K3
cover. The restriction is along the subtype inclusion of the actual common zero locus. -/
theorem eulerTangentChernClasses_enriques :
    ((eulerTangentFrames j₅ hj₅ hc₅).pullback enriquesEulerInclusion).totalChernClass
      (E := (enriquesEulerInclusion : enriquesZeroSet → Base 5) *ᵖ (MiddleImage j₅)) 1 =
      6 • enriquesEulerHyperplaneClass ∧
    ((eulerTangentFrames j₅ hj₅ hc₅).pullback enriquesEulerInclusion).totalChernClass
      (E := (enriquesEulerInclusion : enriquesZeroSet → Base 5) *ᵖ (MiddleImage j₅)) 2 =
      15 • (TopCat.of enriquesZeroSet).singularCup ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl
        enriquesEulerHyperplaneClass enriquesEulerHyperplaneClass := by
  let hT := eulerTangentFrames j₅ hj₅ hc₅
  have hp := hT.totalChernClass_pullback (E := MiddleImage j₅) enriquesEulerInclusion
  obtain ⟨h₁, h₂⟩ := eulerTangentChernClasses_five j₅ hj₅ hc₅
  have h := eulerIntegralCupPullback (TopCat.ofHom enriquesEulerInclusion) (integralHyperplaneClass 5)
    (hT.totalChernClass (E := MiddleImage j₅)) h₁ h₂
  let X := TopCat.of enriquesZeroSet
  exact ⟨(congrArg (fun (c : ⨁ k, evenH(X) k) ↦ c 1) hp).trans h.1,
    (congrArg (fun (c : ⨁ k, evenH(X) k) ↦ c 2) hp).trans h.2⟩

include hc₅ in
/-- The total class of the pullback tangent realization for a fixed line embedding. -/
def eulerTangentRestrictedChernForEmbedding : ⨁ i, evenH(TopCat.of enriquesZeroSet) i :=
  ((eulerTangentFrames j₅ hj₅ hc₅).pullback enriquesEulerInclusion).totalChernClass
    (E := (enriquesEulerInclusion : enriquesZeroSet → Base 5) *ᵖ (MiddleImage j₅))

end Enriques

end Frames

private def eulerLineEmbeddingRank (n : ℕ) : ℕ := (exists_eulerLineEmbedding n).choose

private def eulerLineEmbedding (n : ℕ) (x : Base n) :
    Line n x →L[ℂ] (Fin (eulerLineEmbeddingRank n) → ℂ) :=
  (exists_eulerLineEmbedding n).choose_spec.choose x

private theorem eulerLineEmbedding_continuous (n : ℕ) :
    Continuous (fun p : TotalSpace ℂ (Line n) ↦ eulerLineEmbedding n p.proj p.snd) :=
  (exists_eulerLineEmbedding n).choose_spec.choose_spec.1

private theorem eulerLineEmbedding_injective (n : ℕ) (x : Base n) :
    Injective (eulerLineEmbedding n x) :=
  (exists_eulerLineEmbedding n).choose_spec.choose_spec.2 x

/-- The total integral Chern class of the native projective tangent bundle, computed in the
Hermitian model given by the image of the Euler lift. -/
public def eulerTangentTotalChernClass (n : ℕ) : ⨁ i, evenH(TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) i :=
  let j := eulerLineEmbedding n
  let hj := eulerLineEmbedding_injective n
  let hc := eulerLineEmbedding_continuous n
  letI := Fact.mk (eulerMiddleImageFrames j hj hc)
  eulerTangentTotalChernForEmbedding j hj hc

/-- The total Chern class of the native projective tangent is the power of
one plus the positive hyperplane class determined by the Euler sequence. -/
public theorem eulerTangentTotalChernClass_eq_pow (n : ℕ) :
    eulerTangentTotalChernClass n =
      (1 + DirectSum.of evenH(TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) 1 (integralHyperplaneClass n)) ^ (n + 1) := by
  let j := eulerLineEmbedding n
  let hj := eulerLineEmbedding_injective n
  let hc := eulerLineEmbedding_continuous n
  let := Fact.mk (eulerMiddleImageFrames j hj hc)
  exact eulerTangentTotalChern_eq_pow j hj hc

/-- The degree-two and degree-four integral Chern classes of the native tangent of complex
projective five-space. -/
public theorem eulerTangentChernClasses_projectiveFive :
    eulerTangentTotalChernClass 5 1 = 6 • integralHyperplaneClass 5 ∧
    eulerTangentTotalChernClass 5 2 =
      15 • (TopCat.of (ℙ ℂ (Fin 6 → ℂ))).singularCup ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl
        (integralHyperplaneClass 5) (integralHyperplaneClass 5) := by
  let j := eulerLineEmbedding 5
  let hj := eulerLineEmbedding_injective 5
  let hc := eulerLineEmbedding_continuous 5
  let := Fact.mk (eulerMiddleImageFrames j hj hc)
  exact eulerTangentChernClasses_five j hj hc

/-- The total class of the actual Enriques pullback of the native projective tangent. -/
public def enriquesAmbientTangentTotalChernClass : ⨁ i, evenH(TopCat.of enriquesZeroSet) i :=
  let j := eulerLineEmbedding 5
  let hj := eulerLineEmbedding_injective 5
  let hc := eulerLineEmbedding_continuous 5
  letI := Fact.mk (eulerMiddleImageFrames j hj hc)
  eulerTangentRestrictedChernForEmbedding j hj hc

/-- The degree-two and degree-four integral Chern classes of the ambient tangent after
restriction along the subtype inclusion of the Enriques zero locus. -/
public theorem enriquesAmbientTangentChernClasses :
    enriquesAmbientTangentTotalChernClass 1 = 6 • enriquesEulerHyperplaneClass ∧
    enriquesAmbientTangentTotalChernClass 2 =
      15 • (TopCat.of enriquesZeroSet).singularCup ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl
        enriquesEulerHyperplaneClass enriquesEulerHyperplaneClass := by
  let j := eulerLineEmbedding 5
  let hj := eulerLineEmbedding_injective 5
  let hc := eulerLineEmbedding_continuous 5
  let := Fact.mk (eulerMiddleImageFrames j hj hc)
  exact eulerTangentChernClasses_enriques j hj hc

end Projectivization
