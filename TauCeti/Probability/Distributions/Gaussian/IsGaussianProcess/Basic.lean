/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.HasLaw

/-!
# Joint Gaussianity of independent Gaussian processes

Complements `Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence`:
independent Gaussian processes are jointly Gaussian (on sigma, product, and `Sum` index types), as
are independent Gaussian random variables indexed by any type
(`ProbabilityTheory.iIndepFun.isGaussianProcess_of_hasGaussianLaw`);
`IsGaussianProcess` is preserved by finite continuous linear combinations, by taking differences
`X (f s) - X (g s)` of its values (`ProbabilityTheory.IsGaussianProcess.sub_comp`), by
subtracting a deterministic function (`ProbabilityTheory.IsGaussianProcess.sub_const`), and by
measure completion,
and independence of jointly Gaussian processes is equivalent to vanishing cross-covariances. The
values of one real Gaussian process are independent exactly when they are pairwise uncorrelated
(`ProbabilityTheory.IsGaussianProcess.iIndepFun_iff_pairwise_covariance_eq_zero`).
`IsGaussianProcess.comp_left_of_measurable` also handles fibrewise measurable continuous linear
maps without requiring the source measurable space to be Borel.
The images of one Gaussian random vector under a family of continuous linear maps form a Gaussian
process (`ProbabilityTheory.HasGaussianLaw.isGaussianProcess_apply`).
A Gaussian process indexed by a finite type has a Gaussian law as a random vector
(`ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_pi`).
The finite-dimensional laws of a real Gaussian process are the multivariate Gaussian laws with the
means and covariances of the process
(`ProbabilityTheory.IsGaussianProcess.map_toLp_eq_multivariateGaussian`). For an almost everywhere
measurable path map, its law is the projective limit of these finite-dimensional laws
(`ProbabilityTheory.IsGaussianProcess.isProjectiveLimit_map_multivariateGaussian`).

## References

* S. Janson, *Gaussian Hilbert Spaces*, Cambridge University Press, 1997, Chapter 1.
* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1991, §2.1.
-/

public section

open MeasureTheory Finset InnerProductSpace
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-- Applying a measurable continuous linear map at each index preserves Gaussianity of a process.
The target is second-countable with measurable opens; the source need not be Borel. -/
theorem IsGaussianProcess.comp_left_of_measurable {T Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] [MeasurableSpace F]
    [OpensMeasurableSpace F] [SecondCountableTopology F] {X : T → Ω → E} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (L : T → E →L[ℝ] F) (hL : ∀ t, Measurable (L t)) :
    IsGaussianProcess (fun t ω ↦ L t (X t ω)) P where
  hasGaussianLaw I := by
    let K : (I → E) →L[ℝ] (I → F) :=
      ContinuousLinearMap.pi fun i ↦ (L i).comp (ContinuousLinearMap.proj i)
    have hK : Measurable K := Measurable.of_eval fun i ↦ (hL i).comp (measurable_pi_apply i)
    have heq : K ∘ (fun ω ↦ I.restrict (X · ω)) =
        (fun ω ↦ I.restrict (fun t ↦ L t (X t ω))) := by
      funext ω i
      simp only [Function.comp_apply, K, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Finset.restrict_def]
    rw [← heq]
    exact (hX.hasGaussianLaw I).map_of_measurable K hK

/-- The images `L t (X ω)` of one Gaussian random vector `X` under a family of continuous linear
maps `L t` form a Gaussian process. The target need not be second countable. -/
theorem HasGaussianLaw.isGaussianProcess_apply {T Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] [MeasurableSpace F] [BorelSpace F]
    {X : Ω → E} {P : Measure Ω} (hX : HasGaussianLaw X P) (L : T → E →L[ℝ] F) :
    IsGaussianProcess (fun t ω ↦ L t (X ω)) P where
  hasGaussianLaw I := by
    classical
    let M : E →L[ℝ] (I → F) := ContinuousLinearMap.pi fun t ↦ L t
    have hMX : AEMeasurable (fun ω ↦ M (X ω)) P :=
      (measurable_pi_iff.2 fun t : I ↦ (L t).continuous.measurable).comp_aemeasurable
        hX.aemeasurable
    -- The product σ-algebra on `I → F` may be smaller than the Borel one, but a continuous linear
    -- functional is a sum of functionals of the coordinates, so it is measurable.
    have hmeas (L' : StrongDual ℝ (I → F)) : Measurable L' := by
      rw [← funext (ContinuousLinearMap.sum_comp_single ℝ (fun _ : I ↦ F) L')]
      exact Finset.measurable_sum _ fun i _ ↦
        (L' ∘L .single ℝ (fun _ : I ↦ F) i).continuous.measurable.comp (measurable_pi_apply i)
    have h : HasGaussianLaw (fun ω ↦ M (X ω)) P := ⟨hMX, ⟨fun L' ↦ by
      rw [AEMeasurable.map_map_of_aemeasurable (hmeas L').aemeasurable hMX,
        integral_map hMX (hmeas L').aestronglyMeasurable,
        variance_map (hmeas L').aemeasurable hMX]
      exact (hX.map_of_measurable (L' ∘L M) (L' ∘L M).continuous.measurable).map_eq_gaussianReal⟩⟩
    -- The restriction to `I` of the process at `ω` unfolds to `M (X ω)`.
    exact h

/-- Completing the ambient measure preserves `IsGaussianProcess`. -/
theorem IsGaussianProcess.completion {T Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E] {X : T → Ω → E}
    (hX : IsGaussianProcess X P) :
    IsGaussianProcess (fun t (ω : NullMeasurableSpace Ω P) ↦ X t ω) P.completion :=
  ⟨fun I ↦ have := (hX.hasGaussianLaw I).isGaussian_map
    (hasLaw_map (hX.hasGaussianLaw I).aemeasurable).completion.hasGaussianLaw⟩

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

section Independence

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Mutually independent random variables with Gaussian laws, indexed by an arbitrary type, form a
Gaussian process. -/
theorem iIndepFun.isGaussianProcess_of_hasGaussianLaw {X : T → Ω → E}
    (hX : ∀ t, HasGaussianLaw (X t) P) (hindep : iIndepFun X P) : IsGaussianProcess X P where
  hasGaussianLaw _ := (hindep.precomp Subtype.val_injective).hasGaussianLaw fun i ↦ hX i

/-- Mutually independent Gaussian processes `X t : S t → Ω → E` are jointly Gaussian. -/
theorem iIndepFun.isGaussianProcess {S : T → Type*} {X : (t : T) → S t → Ω → E}
    (hX : ∀ t, IsGaussianProcess (X t) P) (hindep : iIndepFun (fun t ω s ↦ X t s ω) P) :
    IsGaussianProcess (fun (p : (t : T) × S t) ω ↦ X p.1 p.2 ω) P where
  hasGaussianLaw I := by
    classical
    let A : Finset T := I.image Sigma.fst
    let B (t : T) : Finset (S t) := I.preimage (Sigma.mk t) sigma_mk_injective.injOn
    have hY := ((hindep.precomp Subtype.val_injective).comp (fun a : A ↦ (B a.val).restrict)
      fun _ ↦ measurable_restrict _).hasGaussianLaw fun a ↦ (hX a.val).hasGaussianLaw (B a.val)
    exact hY.map ({
      toFun z p := z ⟨p.val.1, mem_image_of_mem _ p.property⟩ ⟨p.val.2, mem_preimage.mpr p.property⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl, cont := by fun_prop } :
      ((a : A) → B a.val → E) →L[ℝ] (I → E))

/-- Mutually independent Gaussian processes `X i : T → Ω → E` form a Gaussian process on `ι × T`. -/
theorem iIndepFun.isGaussianProcess_prod {ι : Type*} {X : ι → T → Ω → E}
    (hX : ∀ i, IsGaussianProcess (X i) P) (hindep : iIndepFun (fun i ω t ↦ X i t ω) P) :
    IsGaussianProcess (fun (p : ι × T) ω ↦ X p.1 p.2 ω) P :=
  (hindep.isGaussianProcess hX).comp_right fun (p : ι × T) ↦ ⟨p.1, p.2⟩

/-- Two independent Gaussian processes `X` and `Y` make `Sum.elim X Y` a Gaussian process. -/
theorem IndepFun.isGaussianProcess {S : Type*} {X : S → Ω → E} {Y : T → Ω → E}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P)
    (hindep : IndepFun (fun ω s ↦ X s ω) (fun ω t ↦ Y t ω) P) :
    IsGaussianProcess (Sum.elim X Y) P where
  hasGaussianLaw I := by
    classical
    let A : Finset S := I.preimage Sum.inl Sum.inl_injective.injOn
    let B : Finset T := I.preimage Sum.inr Sum.inr_injective.injOn
    have hAB := (hindep.comp (measurable_restrict A) (measurable_restrict B)).hasGaussianLaw
      (hX.hasGaussianLaw A) (hY.hasGaussianLaw B)
    let L : (A → E) × (B → E) →L[ℝ] (I → E) :=
      { toFun := fun | z, ⟨.inl s, h⟩ => z.1 ⟨s, mem_preimage.mpr h⟩
                     | z, ⟨.inr t, h⟩ => z.2 ⟨t, mem_preimage.mpr h⟩
        map_add' _ _ := by ext ⟨p, _⟩; cases p <;> rfl
        map_smul' _ _ := by ext ⟨p, _⟩; cases p <;> rfl
        cont := continuous_pi fun ⟨p, _⟩ ↦ by cases p <;> fun_prop }
    have hL : (fun ω ↦ I.restrict (Sum.elim X Y · ω)) =
        L ∘ fun ω ↦ (A.restrict (X · ω), B.restrict (Y · ω)) := by ext ω ⟨p, _⟩; cases p <;> rfl
    exact hL ▸ hAB.map L

end Independence

namespace IsGaussianProcess

/-- A Gaussian process indexed by a finite type has a Gaussian law as a random vector. -/
theorem hasGaussianLaw_pi [NormedSpace ℝ E] [Finite T] {X : T → Ω → E}
    (hX : IsGaussianProcess X P) : HasGaussianLaw (fun ω t ↦ X t ω) P := by
  have := Fintype.ofFinite T
  let L : (↥(univ : Finset T) → E) →L[ℝ] (T → E) :=
    { toFun y t := y ⟨t, mem_univ t⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := by fun_prop }
  exact (hX.hasGaussianLaw univ).map L

/-- The finite-dimensional laws of a real Gaussian process: the values at finitely many times
`s i`, collected into a Euclidean vector, have the multivariate Gaussian law whose mean and
covariance matrix are those of the process. The times need not be distinct. -/
theorem map_toLp_eq_multivariateGaussian {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → T) :
    P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X (s i) ω) =
      multivariateGaussian (WithLp.toLp 2 fun i ↦ P[X (s i)])
        (Matrix.of fun i j ↦ cov[X (s i), X (s j); P]) := by
  classical
  have := hX.isProbabilityMeasure
  let L : (↥(univ.image s) → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap ∘L
      { toFun x i := x ⟨s i, mem_image_of_mem s (mem_univ i)⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := by fun_prop }
  have hG : HasGaussianLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X (s i) ω) P :=
    (hX.hasGaussianLaw _).map L
  have := hG.isGaussian_map
  have hV := hG.aemeasurable
  rw [TauCeti.Probability.eq_multivariateGaussian_covMatrix (P.map _)]
  congr 1
  · ext i
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (IsGaussian.integrable_id (μ := P.map fun ω ↦ WithLp.toLp 2 fun i ↦ X (s i) ω))
    simp only [EuclideanSpace.coe_proj, id_eq] at h
    rw [← h, integral_map hV (by fun_prop)]
  · ext i j
    rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hV]
    simp [Function.comp_def]

/-- The law on `T → ℝ` of a real Gaussian process with almost everywhere measurable paths is the
projective limit of the multivariate Gaussian laws whose means and covariance matrices are those
of the process. -/
theorem isProjectiveLimit_map_multivariateGaussian [DecidableEq T] {Z : T → Ω → ℝ}
    (hZm : AEMeasurable (fun ω t ↦ Z t ω) P) (hZ : IsGaussianProcess Z P) :
    IsProjectiveLimit (P.map fun ω t ↦ Z t ω)
      (TauCeti.Probability.gaussianProjectiveFamily (fun t ↦ P[Z t])
        (fun s t ↦ cov[Z s, Z t; P])) := by
  intro I
  rw [TauCeti.Probability.gaussianProjectiveFamily_def]
  conv_rhs => simp only [Finset.restrict_def, Matrix.submatrix, Matrix.of_apply]
  have hR : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : I ↦ Z i ω) P :=
    (EuclideanSpace.equiv I ℝ).symm.continuous.measurable.comp_aemeasurable
      (hZ.hasGaussianLaw I).aemeasurable
  rw [← hZ.map_toLp_eq_multivariateGaussian (fun i : I ↦ (i : T)),
    AEMeasurable.map_map_of_aemeasurable (EuclideanSpace.equiv I ℝ).continuous.aemeasurable hR,
    AEMeasurable.map_map_of_aemeasurable I.measurable_restrict.aemeasurable hZm]
  -- Both compositions evaluate the path at the coordinates in I; the equivalence removes toLp.
  rfl

/-- Finite sums of pointwise continuous linear images preserve `IsGaussianProcess`. -/
theorem sum_comp_left [NormedSpace ℝ E] {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {X : ι → T → Ω → E}
    (hX : IsGaussianProcess (fun (p : ι × T) ω ↦ X p.1 p.2 ω) P)
    (s : Finset ι) (L : ι → T → E →L[ℝ] F) :
    IsGaussianProcess (fun t ω ↦ ∑ i ∈ s, L i t (X i t ω)) P := by
  classical
  refine hX.of_isGaussianProcess fun t ↦ ⟨s ×ˢ {t},
    { toFun z := ∑ i ∈ s.attach,
        L i.val t (z ⟨(i.val, t), mem_product.mpr ⟨i.property, mem_singleton_self t⟩⟩)
      map_add' _ _ := by simp [sum_add_distrib], map_smul' _ _ := by simp [smul_sum]
      cont := by fun_prop }, fun ω ↦ by
    simpa [restrict_def] using (sum_attach s fun i ↦ L i t (X i t ω)).symm⟩

/-- Differences `X (f s) - X (g s)` of values of a Gaussian process, such as its increments, form a
Gaussian process. -/
theorem sub_comp [NormedSpace ℝ E] {S : Type*} {X : T → Ω → E} (hX : IsGaussianProcess X P)
    (f g : S → T) : IsGaussianProcess (fun s ω ↦ X (f s) ω - X (g s) ω) P := by
  classical
  exact hX.of_isGaussianProcess fun s ↦ ⟨{f s, g s},
    { toFun x := x ⟨f s, by simp⟩ - x ⟨g s, by simp⟩
      map_add' x y := by simp only [Pi.add_apply]; abel
      map_smul' a x := by simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]
      cont := by fun_prop }, by simp⟩

/-- Subtracting a deterministic function `c` from a Gaussian process gives a Gaussian process. -/
theorem sub_const [NormedSpace ℝ E] {X : T → Ω → E} (hX : IsGaussianProcess X P) (c : T → E) :
    IsGaussianProcess (fun t ω ↦ X t ω - c t) P :=
  ⟨fun I ↦ by
    simpa [Finset.restrict_def, Pi.add_def, sub_eq_add_neg] using
      (hX.hasGaussianLaw I).add_const fun t ↦ -c t⟩

/-- Finite pointwise linear combinations of jointly Gaussian scalar processes are Gaussian. -/
theorem sum_smul {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {X : ι → T → Ω → ℝ}
    (hX : IsGaussianProcess (fun (p : ι × T) ω ↦ X p.1 p.2 ω) P) (s : Finset ι) (v : T → ι → F) :
    IsGaussianProcess (fun t ω ↦ ∑ i ∈ s, X i t ω • v t i) P :=
  hX.sum_comp_left s fun i t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (v t i)

/-- Jointly Gaussian processes are independent iff their dual functionals are uncorrelated. -/
theorem iIndepFun_iff_covariance_strongDual [NormedSpace ℝ E] [CompleteSpace E] {S : T → Type*}
    {X : (t : T) → S t → Ω → E} (hX : IsGaussianProcess (fun (p : (t : T) × S t) ↦ X p.1 p.2) P) :
    iIndepFun (fun t ω s ↦ X t s ω) P ↔ ∀ t₁ t₂, t₁ ≠ t₂ →
      ∀ (s₁ : S t₁) (s₂ : S t₂) (L₁ L₂ : StrongDual ℝ E), cov[L₁ ∘ X t₁ s₁, L₂ ∘ X t₂ s₂; P] = 0 :=
  have := hX.isProbabilityMeasure
  ⟨fun h t₁ t₂ ht s₁ s₂ L₁ L₂ ↦
      ((h.indepFun ht).comp (L₁.continuous.measurable.comp (measurable_pi_apply s₁))
        (L₂.continuous.measurable.comp (measurable_pi_apply s₂))).covariance_eq_zero
        ((hX.hasGaussianLaw_eval ⟨t₁, s₁⟩).map L₁).memLp_two
        ((hX.hasGaussianLaw_eval ⟨t₂, s₂⟩).map L₂).memLp_two,
    hX.iIndepFun_of_covariance_strongDual fun t s ↦ hX.aemeasurable ⟨t, s⟩⟩

/-- Jointly Gaussian processes are independent iff their inner products are uncorrelated. -/
theorem iIndepFun_iff_covariance_inner [InnerProductSpace ℝ E] [CompleteSpace E] {S : T → Type*}
    {X : (t : T) → S t → Ω → E} (hX : IsGaussianProcess (fun (p : (t : T) × S t) ↦ X p.1 p.2) P) :
    iIndepFun (fun t ω s ↦ X t s ω) P ↔ ∀ t₁ t₂, t₁ ≠ t₂ → ∀ (s₁ : S t₁) (s₂ : S t₂) (x y : E),
      cov[fun ω ↦ ⟪x, X t₁ s₁ ω⟫, fun ω ↦ ⟪y, X t₂ s₂ ω⟫; P] = 0 := by
  rw [hX.iIndepFun_iff_covariance_strongDual]
  exact ⟨fun h t₁ t₂ ht s₁ s₂ x y ↦ h t₁ t₂ ht s₁ s₂ (innerSL ℝ x) (innerSL ℝ y),
    fun h t₁ t₂ ht s₁ s₂ L₁ L₂ ↦ by
      simpa using! h t₁ t₂ ht s₁ s₂ ((toDual ℝ E).symm L₁) ((toDual ℝ E).symm L₂)⟩

/-- Jointly Gaussian scalar processes are independent iff cross-covariances vanish. -/
theorem iIndepFun_iff_covariance_eq_zero {S : T → Type*} {X : (t : T) → S t → Ω → ℝ}
    (hX : IsGaussianProcess (fun (p : (t : T) × S t) ω ↦ X p.1 p.2 ω) P) :
    iIndepFun (fun t ω s ↦ X t s ω) P ↔
      ∀ t₁ t₂, t₁ ≠ t₂ → ∀ (s₁ : S t₁) (s₂ : S t₂), cov[X t₁ s₁, X t₂ s₂; P] = 0 := by
  have := hX.isProbabilityMeasure; rw [hX.iIndepFun_iff_covariance_inner]
  exact ⟨fun h t₁ t₂ ht s₁ s₂ ↦ by simpa using h t₁ t₂ ht s₁ s₂ 1 1, fun h t₁ t₂ ht s₁ s₂ _ _ ↦ by
    simp [covariance_mul_const_left, covariance_mul_const_right, h t₁ t₂ ht s₁ s₂]⟩

/-- The values of a real Gaussian process are independent iff they are pairwise uncorrelated. -/
theorem iIndepFun_iff_pairwise_covariance_eq_zero {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) :
    iIndepFun X P ↔ Pairwise fun s t ↦ cov[X s, X t; P] = 0 := by
  have := hX.isProbabilityMeasure
  refine ⟨fun h s t hst ↦ (h.indepFun hst).covariance_eq_zero (hX.hasGaussianLaw_eval s).memLp_two
    (hX.hasGaussianLaw_eval t).memLp_two, fun h ↦ iIndepFun_iff_finset.2 fun I ↦ ?_⟩
  exact (hX.hasGaussianLaw I).iIndepFun_of_covariance_eq_zero fun s t hst ↦
    h (Subtype.coe_ne_coe.2 hst)

/-- Two jointly Gaussian processes are independent iff their dual functionals are uncorrelated. -/
theorem indepFun_iff_covariance_strongDual [NormedSpace ℝ E] [CompleteSpace E] {S : Type*}
    {X : S → Ω → E} {Y : T → Ω → E} (hXY : IsGaussianProcess (Sum.elim X Y) P) :
    IndepFun (fun ω s ↦ X s ω) (fun ω t ↦ Y t ω) P ↔
      ∀ s t (L₁ L₂ : StrongDual ℝ E), cov[L₁ ∘ X s, L₂ ∘ Y t; P] = 0 :=
  have := hXY.isProbabilityMeasure
  ⟨fun h s t L₁ L₂ ↦
      (h.comp (L₁.continuous.measurable.comp (measurable_pi_apply s))
        (L₂.continuous.measurable.comp (measurable_pi_apply t))).covariance_eq_zero
        ((hXY.hasGaussianLaw_eval (.inl s)).map L₁).memLp_two
        ((hXY.hasGaussianLaw_eval (.inr t)).map L₂).memLp_two,
    hXY.indepFun_of_covariance_strongDual (fun s ↦ hXY.aemeasurable (.inl s))
      fun t ↦ hXY.aemeasurable (.inr t)⟩

/-- Two jointly Gaussian processes are independent iff inner products are uncorrelated. -/
theorem indepFun_iff_covariance_inner [InnerProductSpace ℝ E] [CompleteSpace E] {S : Type*}
    {X : S → Ω → E} {Y : T → Ω → E} (hXY : IsGaussianProcess (Sum.elim X Y) P) :
    IndepFun (fun ω s ↦ X s ω) (fun ω t ↦ Y t ω) P ↔
      ∀ s t (x y : E), cov[fun ω ↦ ⟪x, X s ω⟫, fun ω ↦ ⟪y, Y t ω⟫; P] = 0 := by
  rw [hXY.indepFun_iff_covariance_strongDual]
  exact ⟨fun h s t x y ↦ h s t (innerSL ℝ x) (innerSL ℝ y), fun h s t L₁ L₂ ↦ by
    simpa using! h s t ((toDual ℝ E).symm L₁) ((toDual ℝ E).symm L₂)⟩

/-- Two jointly Gaussian scalar processes are independent iff they have zero cross-covariance. -/
theorem indepFun_iff_covariance_eq_zero {S : Type*} {X : S → Ω → ℝ} {Y : T → Ω → ℝ}
    (hXY : IsGaussianProcess (Sum.elim X Y) P) :
    IndepFun (fun ω s ↦ X s ω) (fun ω t ↦ Y t ω) P ↔ ∀ s t, cov[X s, Y t; P] = 0 := by
  have := hXY.isProbabilityMeasure; rw [hXY.indepFun_iff_covariance_inner]
  exact ⟨fun h s t ↦ by simpa using h s t 1 1, fun h s t _ _ ↦ by
    simp [covariance_mul_const_left, covariance_mul_const_right, h s t]⟩

/-- The value of a Gaussian field at `x₀` and its values at the sites are jointly Gaussian. -/
theorem hasGaussianLaw_eval_prodMk {ι : Type*} [Finite ι] [NormedSpace ℝ E] {Z : T → Ω → E}
    (hZ : IsGaussianProcess Z P) (x : ι → T) (x₀ : T) :
    HasGaussianLaw (fun ω ↦ (Z x₀ ω, fun i ↦ Z (x i) ω)) P := by
  have := Fintype.ofFinite ι
  let L : (Unit ⊕ ι → E) →L[ℝ] E × (ι → E) :=
    (ContinuousLinearMap.proj (Sum.inl ())).prod
      (ContinuousLinearMap.pi fun i ↦ .proj (Sum.inr i))
  exact (hZ.comp_right (Sum.elim (fun _ : Unit ↦ x₀) x)).hasGaussianLaw_pi.map_fun L

/-- A Gaussian process plus an independent Gaussian linear trend `f(t) ⬝ β` is a Gaussian
process. -/
theorem dotProduct_add {κ : Type*} [Fintype κ] {ε : T → Ω → ℝ}
    {β : Ω → EuclideanSpace ℝ κ}
    (hε : IsGaussianProcess ε P) (hβ : HasGaussianLaw β P)
    (hind : IndepFun β (fun ω t ↦ ε t ω) P) (f : T → κ → ℝ) :
    IsGaussianProcess (fun t ω ↦ f t ⬝ᵥ WithLp.ofLp (β ω) + ε t ω) P where
  hasGaussianLaw I := by
    have hI : IndepFun β (fun ω (i : I) ↦ ε i ω) P :=
      hind.comp (φ := id) (ψ := fun (e : T → ℝ) (i : I) ↦ e i) measurable_id (by fun_prop)
    have h : HasGaussianLaw (fun ω ↦ (β ω, fun i : I ↦ ε i ω)) P :=
      hI.hasGaussianLaw hβ (hε.hasGaussianLaw I)
    refine (h.map_fun (ContinuousLinearMap.pi fun i : I ↦
      (innerSL ℝ (WithLp.toLp 2 (f i))).comp (.fst ℝ _ _) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) i).comp
          (.snd ℝ _ _))).congr (.of_forall fun ω ↦ ?_)
    ext i
    simp [PiLp.inner_apply, dotProduct, mul_comm, Finset.restrict]

end IsGaussianProcess

end ProbabilityTheory
