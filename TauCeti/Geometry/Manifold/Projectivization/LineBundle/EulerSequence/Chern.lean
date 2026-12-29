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
public import TauCeti.Topology.VectorBundle.Projectivization.Chern.Basic
import TauCeti.Algebra.DirectSum.Pow
import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
import TauCeti.Topology.VectorBundle.ConstantRank
import TauCeti.Topology.VectorBundle.TrivialEmbedding
import TauCeti.Topology.VectorBundle.Projectivization.Chern.Subbundle
import TauCeti.Topology.VectorBundle.Projectivization.Chern.FirstChernClass
import TauCeti.Topology.VectorBundle.Projectivization.Splitting.Chern

/-!
# Integral Chern classes of the projective tangent bundle

The Euler middle bundle is an ordered sum of positive twist lines. Embedding the common line
in a trivial Hermitian bundle realizes both the coordinate splitting and the splitting into the
original radial line and tangent lift. Whitney's formula and normalization give the total tangent
class as a power of one plus the positive hyperplane class.

The class so computed is the total Chern class of every Hermitian bundle isomorphic to the native
tangent bundle (`Projectivization.totalChernClass_eq_eulerTangentTotalChernClass`), so it does not
depend on the chosen embedding.

For complex projective five-space we compute the two lowest positive-degree classes and pull
them back along the inclusion of the common zero locus of the Enriques quadrics. The pulled-back
class is the pullback of the class on projective five-space
(`Projectivization.enriquesAmbientTangentTotalChernClass_eq_pullback`) and the total Chern class of
every Hermitian bundle isomorphic to the restricted tangent bundle
(`Projectivization.totalChernClass_eq_enriquesAmbientTangentTotalChernClass`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, §15.A, (15.3), (15.7).
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, §14, Theorem 14.10.
-/

noncomputable section

open Bundle CategoryTheory DirectSum Function Module MonoidalCategory TauCeti
open scoped Manifold LinearAlgebra.Projectivization InnerProductSpace Topology

attribute [local instance 1100] ModuleCat.instLinear

local macro "evenH(" X:term ")" : term => `(fun i : ℕ ↦
  (TopCat.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) $X (2 * i) : Type))

private theorem eulerPowerSixIntegralCup (X : TopCat.{0}) (h : evenH(X) 1) :
    let c := (1 + DirectSum.of evenH(X) 1 h) ^ 6
    c 1 = 6 • h ∧ c 2 = 15 • X.singularCup ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl h h := by
  -- The component of degree `d` of `(1 + h) ^ 6` is `(6 choose d) • hᵈ`.
  have hc (d : ℕ) := DirectSum.aeval_of_one_apply (R := ℤ) (A := evenH(X)) h
    ((1 + Polynomial.X) ^ 6) d
  simp only [map_pow, map_add, map_one, Polynomial.aeval_X, Polynomial.coeff_one_add_X_pow,
    Nat.cast_smul_eq_nsmul] at hc
  refine ⟨(hc 1).trans ?_, (hc 2).trans ?_⟩
  · rw [pow_one, DirectSum.of_eq_same, Nat.choose_one_right]
  · rw [pow_two, X.of_mul_of_evenSingularCohomology]
    rfl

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

private theorem subbundleFirstChernClass_eq_of_range {B F : Type} [TopologicalSpace B]
    [CompactSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E]
    [ContinuousFiberNorm F E]
    {L : B → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, TopologicalSpace (L x)]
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
  have (x : B) : T2Space (L x) :=
    (VectorBundle.continuousLinearEquivAt ℂ ℂ L x).symm.toHomeomorph.t2Space
  have (x : B) : IsTopologicalAddGroup (L x) := VectorBundle.isTopologicalAddGroup ℂ ℂ L x
  have (x : B) : ContinuousSMul ℂ (L x) := VectorBundle.continuousSMul ℂ ℂ L x
  have (x : B) : FiniteDimensional ℂ (L x) := VectorBundle.finiteDimensional ℂ ℂ L x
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
    _ = chernClass (Fin 1 → ℂ) (fun x ↦ ↥(W x)) (EuclideanSpace ℂ (Fin 1)) 1 :=
      totalChernClass_apply 1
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
    ((eulerCoordinateInjection j hj i x c).val) p =
      j x (Pi.single (M := fun _ ↦ ℂ) i c p.1) p.2 := by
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
  have hu : (∑ i : Fin (n + 1), eulerCoordinateInjection j hj i x (a i)) = u := by
    change (∑ i : Fin (n + 1), e (Pi.single i (a i))) = u
    calc
      _ = e (∑ i : Fin (n + 1), Pi.single i (a i)) :=
        (map_sum e (fun i : Fin (n + 1) ↦ Pi.single i (a i)) Finset.univ).symm
      _ = e a := congrArg e (Finset.univ_sum_single a)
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
    Continuous fun p : TotalSpace (Fin n → ℂ) Tangent ↦
      (eulerTangentInImage j hj p.proj p.snd).val := by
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
    Continuous fun p : TotalSpace ℂ (Line n) ↦
      (eulerCoordinateInjection j hj i p.proj p.snd).val := by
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
  continuous_image_totalSpace j (FiberBundle.continuous_proj _ _)
    (continuous_eulerCoordinateInAmbient j hj hc i)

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
  continuous_image_totalSpace j (FiberBundle.continuous_proj _ _)
    (continuous_eulerTangentInAmbient j hj hc)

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
    (eulerCoordinateFrames j hj hc i).totalChernClass (E := MiddleImage j) 1 =
      integralHyperplaneClass n := by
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

include hc in
/-- Any bundle isomorphic to the native tangent bundle has the class of its Hermitian lift. -/
theorem totalChernClass_eq_eulerTangentTotalChernForEmbedding
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {E' : Base n → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [ContinuousFiberNorm F' E'] {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] [FiniteDimensional ℂ V'] [Fact (finrank ℂ V' = finrank ℂ F')]
    (Φ : ∀ x, E' x ≃L[ℂ] Tangent x)
    (hΦ : Continuous fun p : TotalSpace F' E' ↦
      TotalSpace.mk' (Fin n → ℂ) (E := Tangent) p.proj (Φ p.proj p.snd)) :
    TauCeti.totalChernClass F' E' V' = eulerTangentTotalChernForEmbedding j hj hc :=
  ((eulerTangentFrames j hj hc).totalChernClass_eq_of_range_eq (E := MiddleImage j)
    (φ := fun x ↦ (eulerTangentInImage j hj x).toLinearMap ∘ₗ (Φ x).toLinearMap)
    (fun x ↦ (injective_eulerTangentInImage j hj x).comp (Φ x).injective)
    (fun x ↦ LinearMap.range_comp_of_range_eq_top _ (Φ x).toLinearEquiv.range)
    ((continuous_eulerTangentInImage j hj hc).comp hΦ)).symm

/-- The embedding in the Whitney formula exists for the actual positive twist line. -/
theorem exists_eulerLineEmbedding (n : ℕ) :
    ∃ (N : ℕ) (j : ∀ x : Base n, Line n x →L[ℂ] (Fin N → ℂ)),
      Continuous (fun p : TotalSpace ℂ (Line n) ↦ j p.proj p.snd) ∧ ∀ x, Injective (j x) :=
  exists_continuous_injective_fin_of_compactSpace (𝕜 := ℂ) (F := ℂ) (E := Line n)

/-- The common zero locus of the Enriques quadrics is compact, as a closed subset of complex
projective space. -/
public instance compactSpace_enriquesZeroSet : CompactSpace enriquesZeroSet := by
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
  eulerChernCoefficients_congr (integralHyperplaneClass 5)
    (eulerTangentTotalChern_eq_pow j₅ hj₅ hc₅)
    (eulerChernCoefficients_power (TopCat.of (Base 5)) (integralHyperplaneClass 5))

/-- The pullback of the positive hyperplane class along the actual Enriques inclusion. -/
public abbrev enriquesEulerHyperplaneClass : evenH(TopCat.of enriquesZeroSet) 1 :=
  TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal enriquesZeroSet)) 2
    (integralHyperplaneClass 5)

/-- The first two integral Chern classes of the ambient tangent restricted to the Enriques K3
cover. The restriction is along the subtype inclusion of the actual common zero locus. -/
theorem eulerTangentChernClasses_enriques :
    ((eulerTangentFrames j₅ hj₅ hc₅).pullback
      (ContinuousMap.subtypeVal enriquesZeroSet)).totalChernClass
      (E := (ContinuousMap.subtypeVal enriquesZeroSet : enriquesZeroSet → Base 5) *ᵖ
        (MiddleImage j₅)) 1 =
      6 • enriquesEulerHyperplaneClass ∧
    ((eulerTangentFrames j₅ hj₅ hc₅).pullback
      (ContinuousMap.subtypeVal enriquesZeroSet)).totalChernClass
      (E := (ContinuousMap.subtypeVal enriquesZeroSet : enriquesZeroSet → Base 5) *ᵖ
        (MiddleImage j₅)) 2 =
      15 • (TopCat.of enriquesZeroSet).singularCup ℤ (λ_ _).inv (λ_ _).hom 2 2 4 rfl
        enriquesEulerHyperplaneClass enriquesEulerHyperplaneClass := by
  let hT := eulerTangentFrames j₅ hj₅ hc₅
  have hp := hT.totalChernClass_pullback (E := MiddleImage j₅)
    (ContinuousMap.subtypeVal enriquesZeroSet)
  obtain ⟨h₁, h₂⟩ := eulerTangentChernClasses_five j₅ hj₅ hc₅
  have h := eulerIntegralCupPullback (TopCat.ofHom (ContinuousMap.subtypeVal enriquesZeroSet))
    (integralHyperplaneClass 5) (hT.totalChernClass (E := MiddleImage j₅)) h₁ h₂
  let X := TopCat.of enriquesZeroSet
  exact ⟨(congrArg (fun (c : ⨁ k, evenH(X) k) ↦ c 1) hp).trans h.1,
    (congrArg (fun (c : ⨁ k, evenH(X) k) ↦ c 2) hp).trans h.2⟩

include hc₅ in
/-- The total class of the pullback tangent realization for a fixed line embedding. -/
def eulerTangentRestrictedChernForEmbedding : ⨁ i, evenH(TopCat.of enriquesZeroSet) i :=
  ((eulerTangentFrames j₅ hj₅ hc₅).pullback
      (ContinuousMap.subtypeVal enriquesZeroSet)).totalChernClass
    (E := (ContinuousMap.subtypeVal enriquesZeroSet : enriquesZeroSet → Base 5) *ᵖ
        (MiddleImage j₅))

/-- The restricted class for a fixed embedding is the pullback of the class on projective
five-space. -/
theorem eulerTangentRestrictedChernForEmbedding_eq :
    eulerTangentRestrictedChernForEmbedding j₅ hj₅ hc₅ =
      TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom (ContinuousMap.subtypeVal enriquesZeroSet))
        (eulerTangentTotalChernForEmbedding j₅ hj₅ hc₅) := by
  unfold eulerTangentRestrictedChernForEmbedding eulerTangentTotalChernForEmbedding
  exact (eulerTangentFrames j₅ hj₅ hc₅).totalChernClass_pullback (E := MiddleImage j₅)
    (ContinuousMap.subtypeVal enriquesZeroSet)

/-- Any bundle on the Enriques zero locus isomorphic to the restricted tangent bundle of
projective five-space has the class of the restricted Hermitian lift. -/
theorem totalChernClass_eq_eulerTangentRestrictedChernForEmbedding
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {E' : enriquesZeroSet → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [ContinuousFiberNorm F' E'] {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] [FiniteDimensional ℂ V'] [Fact (finrank ℂ V' = finrank ℂ F')]
    (Φ : ∀ y : enriquesZeroSet, E' y ≃L[ℂ] Tangent (y : Base 5))
    (hΦ : Continuous fun p : TotalSpace F' E' ↦
      TotalSpace.mk' (Fin 5 → ℂ) (E := Tangent) (p.proj : Base 5) (Φ p.proj p.snd)) :
    TauCeti.totalChernClass F' E' V' = eulerTangentRestrictedChernForEmbedding j₅ hj₅ hc₅ :=
  (((eulerTangentFrames j₅ hj₅ hc₅).pullback (ContinuousMap.subtypeVal enriquesZeroSet)
    ).totalChernClass_eq_of_range_eq
    (E := (ContinuousMap.subtypeVal enriquesZeroSet : enriquesZeroSet → Base 5) *ᵖ
        (MiddleImage j₅))
    (φ := fun y ↦ (eulerTangentInImage j₅ hj₅ y).toLinearMap ∘ₗ (Φ y).toLinearMap)
    (fun y ↦ (injective_eulerTangentInImage j₅ hj₅ y).comp (Φ y).injective)
    (fun y ↦ LinearMap.range_comp_of_range_eq_top _ (Φ y).toLinearEquiv.range)
    (Pullback.continuous_iff.2 ⟨FiberBundle.continuous_proj F' E',
      by exact (continuous_eulerTangentInImage j₅ hj₅ hc₅).comp hΦ⟩)).symm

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
Hermitian model given by the image of the Euler lift. It is the total Chern class of every
Hermitian bundle isomorphic to the tangent bundle
(`Projectivization.totalChernClass_eq_eulerTangentTotalChernClass`). -/
public def eulerTangentTotalChernClass (n : ℕ) : ⨁ i, evenH(TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) i :=
  let j := eulerLineEmbedding n
  let hj := eulerLineEmbedding_injective n
  let hc := eulerLineEmbedding_continuous n
  letI := Fact.mk (eulerMiddleImageFrames j hj hc)
  eulerTangentTotalChernForEmbedding j hj hc

/-- **The class `eulerTangentTotalChernClass n` is the total Chern class of the tangent bundle of
`ℙⁿ`.** A complex vector bundle `E'` over `ℙⁿ` with fibre inner products, isomorphic to the native
tangent bundle by fibrewise complex-linear equivalences `Φ` that are continuous on total spaces, has
total Chern class `eulerTangentTotalChernClass n`. In particular the class does not depend on the
embedding chosen in its definition. -/
public theorem totalChernClass_eq_eulerTangentTotalChernClass {n : ℕ}
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {E' : ℙ ℂ (Fin (n + 1) → ℂ) → Type} [∀ x, NormedAddCommGroup (E' x)]
    [∀ x, InnerProductSpace ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [ContinuousFiberNorm F' E'] {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] [FiniteDimensional ℂ V'] [Fact (finrank ℂ V' = finrank ℂ F')]
    (Φ : ∀ x, E' x ≃L[ℂ] TangentSpace 𝓘(ℂ, Fin n → ℂ) x)
    (hΦ : Continuous fun p : TotalSpace F' E' ↦
      TotalSpace.mk' (Fin n → ℂ) (E := TangentSpace 𝓘(ℂ, Fin n → ℂ)) p.proj (Φ p.proj p.snd)) :
    TauCeti.totalChernClass F' E' V' = eulerTangentTotalChernClass n := by
  let j := eulerLineEmbedding n
  let hj := eulerLineEmbedding_injective n
  let hc := eulerLineEmbedding_continuous n
  let := Fact.mk (eulerMiddleImageFrames j hj hc)
  exact totalChernClass_eq_eulerTangentTotalChernForEmbedding j hj hc Φ hΦ

/-- The total Chern class of the native projective tangent is the power of
one plus the positive hyperplane class determined by the Euler sequence. -/
public theorem eulerTangentTotalChernClass_eq_pow (n : ℕ) :
    eulerTangentTotalChernClass n =
      (1 + DirectSum.of evenH(TopCat.of (ℙ ℂ (Fin (n + 1) → ℂ))) 1
        (integralHyperplaneClass n)) ^ (n + 1) := by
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

/-- The total class of the actual Enriques pullback of the native projective tangent. It is the
pullback of `eulerTangentTotalChernClass 5` along the inclusion
(`Projectivization.enriquesAmbientTangentTotalChernClass_eq_pullback`) and the total Chern class of
every Hermitian bundle isomorphic to the restricted tangent bundle
(`Projectivization.totalChernClass_eq_enriquesAmbientTangentTotalChernClass`). -/
public def enriquesAmbientTangentTotalChernClass : ⨁ i, evenH(TopCat.of enriquesZeroSet) i :=
  let j := eulerLineEmbedding 5
  let hj := eulerLineEmbedding_injective 5
  let hc := eulerLineEmbedding_continuous 5
  letI := Fact.mk (eulerMiddleImageFrames j hj hc)
  eulerTangentRestrictedChernForEmbedding j hj hc

/-- **Naturality**: the class of the restricted tangent is the pullback of the class of the tangent
bundle of `ℙ⁵` along the inclusion of the Enriques zero locus. -/
public theorem enriquesAmbientTangentTotalChernClass_eq_pullback :
    enriquesAmbientTangentTotalChernClass =
      TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom (ContinuousMap.subtypeVal enriquesZeroSet))
        (eulerTangentTotalChernClass 5) := by
  let j := eulerLineEmbedding 5
  let hj := eulerLineEmbedding_injective 5
  let hc := eulerLineEmbedding_continuous 5
  let := Fact.mk (eulerMiddleImageFrames j hj hc)
  exact eulerTangentRestrictedChernForEmbedding_eq j hj hc

/-- **The class `enriquesAmbientTangentTotalChernClass` is the total Chern class of the restricted
tangent bundle.** A complex vector bundle `E'` over the Enriques zero locus with fibre inner
products, isomorphic to the restriction of the native tangent bundle of `ℙ⁵` by fibrewise
complex-linear equivalences `Φ` that are continuous on total spaces, has total Chern class
`enriquesAmbientTangentTotalChernClass`. -/
public theorem totalChernClass_eq_enriquesAmbientTangentTotalChernClass
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
    {E' : enriquesZeroSet → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℂ F' E']
    [ContinuousFiberNorm F' E'] {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] [FiniteDimensional ℂ V'] [Fact (finrank ℂ V' = finrank ℂ F')]
    (Φ : ∀ y : enriquesZeroSet, E' y ≃L[ℂ] TangentSpace 𝓘(ℂ, Fin 5 → ℂ) (y : ℙ ℂ (Fin 6 → ℂ)))
    (hΦ : Continuous fun p : TotalSpace F' E' ↦
      TotalSpace.mk' (Fin 5 → ℂ) (E := TangentSpace 𝓘(ℂ, Fin 5 → ℂ)) (p.proj : ℙ ℂ (Fin 6 → ℂ))
        (Φ p.proj p.snd)) :
    TauCeti.totalChernClass F' E' V' = enriquesAmbientTangentTotalChernClass := by
  let j := eulerLineEmbedding 5
  let hj := eulerLineEmbedding_injective 5
  let hc := eulerLineEmbedding_continuous 5
  let := Fact.mk (eulerMiddleImageFrames j hj hc)
  exact totalChernClass_eq_eulerTangentRestrictedChernForEmbedding j hj hc Φ hΦ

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
