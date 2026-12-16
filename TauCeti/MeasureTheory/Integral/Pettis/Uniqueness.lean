/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.PiSystem
public import TauCeti.MeasureTheory.Integral.Pettis.VectorMeasure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Uniqueness of weak set integrals

Suppose two functions into a real or complex normed space are Pettis integrable on each
member of a generating π-system containing a countable cover. Equality of their set integrals
on this system is equivalent to almost everywhere equality after applying each continuous
linear functional
(`TauCeti.PettisIntegrable.forall_pettisIntegral_restrict_eq_iff_of_isPiSystem`).
For globally Pettis integrable functions this also characterizes equality of the induced
vector measures
(`TauCeti.PettisIntegrable.pettisVectorMeasure_eq_iff`). The measure is arbitrary.

The exceptional null set may depend on the functional. If the difference of the functions
is essentially separably valued, countably many tests suffice and the functions agree off
a single null set by Mathlib's `MeasureTheory.ae_eq_zero_of_forall_dual_of_isSeparable`.
For two a.e. strongly measurable functions with proofs `hfm` and `hgm`, the hypothesis on
the difference follows from `(hfm.sub hgm).isSeparable_ae_range`.

The scalar result already holds for weak set integrals. It uses
`TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem` on the difference of the scalar
evaluations.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Propositions 1.2.42–1.2.45, and Proposition 1.2.14 for the Bochner integral.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {𝕜 α X κ : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {μ : Measure α} {f g : α → X} {𝒞 : Set (Set α)}

/-- Weak set integrals on a generating π-system containing a countable cover determine each
scalar evaluation up to a null set that can depend on the functional. -/
theorem WeaklyIntegrable.forall_setIntegral_apply_eq_iff_of_isPiSystem [Countable κ]
    (hf : ∀ t ∈ 𝒞, WeaklyIntegrable 𝕜 f (μ.restrict t))
    (hg : ∀ t ∈ 𝒞, WeaklyIntegrable 𝕜 g (μ.restrict t))
    (hgen : mα = MeasurableSpace.generateFrom 𝒞) (hpi : IsPiSystem 𝒞)
    (s : κ → Set α) (hs : ∀ i, s i ∈ 𝒞) (hcover : ⋃ i, s i = univ) :
    (∀ t ∈ 𝒞, ∀ ℓ : StrongDual 𝕜 X, ∫ a in t, ℓ (f a) ∂μ = ∫ a in t, ℓ (g a) ∂μ) ↔
      ∀ ℓ : StrongDual 𝕜 X, (fun a ↦ ℓ (f a)) =ᵐ[μ] fun a ↦ ℓ (g a) := by
  refine ⟨fun heq ℓ ↦ ?_, fun heq _ _ ℓ ↦ integral_congr_ae (ae_restrict_of_ae (heq ℓ))⟩
  have hfℓ (t) (ht : t ∈ 𝒞) := (hf t ht).integrable_apply ℓ
  have hgℓ (t) (ht : t ∈ 𝒞) := (hg t ht).integrable_apply ℓ
  refine (sub_ae_eq_zero _ _).1 (ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem
    hgen hpi s hs hcover (fun i ↦ (hfℓ _ (hs i)).sub (hgℓ _ (hs i))) fun t ht ↦ ?_)
  rw [Pi.sub_def, integral_sub (hfℓ t ht) (hgℓ t ht), heq t ht ℓ, sub_self]

/-- Two functions weakly integrable on each member of a generating π-system containing a
countable cover agree a.e. if their weak set integrals agree on the system and their
difference is essentially separably valued. -/
theorem WeaklyIntegrable.ae_eq_of_forall_setIntegral_apply_eq_of_isPiSystem [Countable κ]
    (hf : ∀ t ∈ 𝒞, WeaklyIntegrable 𝕜 f (μ.restrict t))
    (hg : ∀ t ∈ 𝒞, WeaklyIntegrable 𝕜 g (μ.restrict t))
    (hsep : ∃ t : Set X, IsSeparable t ∧ ∀ᵐ a ∂μ, (f - g) a ∈ t)
    (hgen : mα = MeasurableSpace.generateFrom 𝒞) (hpi : IsPiSystem 𝒞)
    (s : κ → Set α) (hs : ∀ i, s i ∈ 𝒞) (hcover : ⋃ i, s i = univ)
    (heq : ∀ t ∈ 𝒞, ∀ ℓ : StrongDual 𝕜 X, ∫ a in t, ℓ (f a) ∂μ = ∫ a in t, ℓ (g a) ∂μ) :
    f =ᵐ[μ] g := by
  obtain ⟨t, ht, hft⟩ := hsep
  have htest := (WeaklyIntegrable.forall_setIntegral_apply_eq_iff_of_isPiSystem
    hf hg hgen hpi s hs hcover).1 heq
  refine (sub_ae_eq_zero _ _).1 (ae_eq_zero_of_forall_dual_of_isSeparable 𝕜 ht (fun ℓ ↦ ?_) hft)
  filter_upwards [htest ℓ] with a ha
  simp [ha]

/-- **Scalar uniqueness of Pettis integrals.** Equality of Pettis integrals on a generating
π-system containing a countable cover is equivalent to scalar a.e. equality. Neither function
needs to be strongly measurable or essentially separably valued. -/
theorem PettisIntegrable.forall_pettisIntegral_restrict_eq_iff_of_isPiSystem [Countable κ]
    (hf : ∀ t ∈ 𝒞, PettisIntegrable 𝕜 f (μ.restrict t))
    (hg : ∀ t ∈ 𝒞, PettisIntegrable 𝕜 g (μ.restrict t))
    (hgen : mα = MeasurableSpace.generateFrom 𝒞) (hpi : IsPiSystem 𝒞)
    (s : κ → Set α) (hs : ∀ i, s i ∈ 𝒞) (hcover : ⋃ i, s i = univ) :
    (∀ t ∈ 𝒞, pettisIntegral 𝕜 (μ.restrict t) f = pettisIntegral 𝕜 (μ.restrict t) g) ↔
      ∀ ℓ : StrongDual 𝕜 X, (fun a ↦ ℓ (f a)) =ᵐ[μ] fun a ↦ ℓ (g a) := by
  rw [← WeaklyIntegrable.forall_setIntegral_apply_eq_iff_of_isPiSystem
    (fun t ht ↦ (hf t ht).weaklyIntegrable) (fun t ht ↦ (hg t ht).weaklyIntegrable)
    hgen hpi s hs hcover]
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  rw [(hf t ht).pettisIntegral_eq_iff]
  simp only [(hg t ht).strongDual_apply_pettisIntegral, eq_comm]

/-- **Vector uniqueness of Pettis integrals.** For functions whose difference is essentially
separably valued, equality of Pettis integrals on a generating π-system containing a countable
cover implies a.e. equality with a common exceptional set. -/
theorem PettisIntegrable.ae_eq_of_forall_pettisIntegral_restrict_eq_of_isPiSystem [Countable κ]
    (hf : ∀ t ∈ 𝒞, PettisIntegrable 𝕜 f (μ.restrict t))
    (hg : ∀ t ∈ 𝒞, PettisIntegrable 𝕜 g (μ.restrict t))
    (hsep : ∃ t : Set X, IsSeparable t ∧ ∀ᵐ a ∂μ, (f - g) a ∈ t)
    (hgen : mα = MeasurableSpace.generateFrom 𝒞) (hpi : IsPiSystem 𝒞)
    (s : κ → Set α) (hs : ∀ i, s i ∈ 𝒞) (hcover : ⋃ i, s i = univ)
    (heq : ∀ t ∈ 𝒞, pettisIntegral 𝕜 (μ.restrict t) f = pettisIntegral 𝕜 (μ.restrict t) g) :
    f =ᵐ[μ] g := by
  refine WeaklyIntegrable.ae_eq_of_forall_setIntegral_apply_eq_of_isPiSystem
    (fun t ht ↦ (hf t ht).weaklyIntegrable) (fun t ht ↦ (hg t ht).weaklyIntegrable)
    hsep hgen hpi s hs hcover fun t ht ℓ ↦ ?_
  simpa only [(hf t ht).strongDual_apply_pettisIntegral,
    (hg t ht).strongDual_apply_pettisIntegral] using congrArg ℓ (heq t ht)

/-- Two Pettis integrable functions induce the same vector measure exactly when each of their
scalar evaluations agrees almost everywhere. -/
theorem PettisIntegrable.pettisVectorMeasure_eq_iff
    (hf : PettisIntegrable 𝕜 f μ) (hg : PettisIntegrable 𝕜 g μ) :
    pettisVectorMeasure f μ hf = pettisVectorMeasure g μ hg ↔
      ∀ ℓ : StrongDual 𝕜 X, (fun a ↦ ℓ (f a)) =ᵐ[μ] fun a ↦ ℓ (g a) := by
  rw [VectorMeasure.ext_iff, ← PettisIntegrable.forall_pettisIntegral_restrict_eq_iff_of_isPiSystem
    (fun t (ht : MeasurableSet t) ↦ hf.restrict ht.nullMeasurableSet)
    (fun t (ht : MeasurableSet t) ↦ hg.restrict ht.nullMeasurableSet)
    MeasurableSpace.generateFrom_measurableSet.symm MeasurableSpace.isPiSystem_measurableSet
    (fun _ : Unit ↦ univ) (fun _ ↦ MeasurableSet.univ) (iUnion_const univ)]
  refine forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  rw [ht.pettisVectorMeasure_apply, ht.pettisVectorMeasure_apply]

/-- Two Pettis integrable functions with essentially separably valued difference and the
same Pettis integral over every measurable set are equal almost everywhere. -/
theorem PettisIntegrable.ae_eq_of_forall_pettisIntegral_restrict_eq
    (hf : PettisIntegrable 𝕜 f μ) (hg : PettisIntegrable 𝕜 g μ)
    (hsep : ∃ t : Set X, IsSeparable t ∧ ∀ᵐ a ∂μ, (f - g) a ∈ t)
    (heq : ∀ t, MeasurableSet t →
      pettisIntegral 𝕜 (μ.restrict t) f = pettisIntegral 𝕜 (μ.restrict t) g) :
    f =ᵐ[μ] g :=
  PettisIntegrable.ae_eq_of_forall_pettisIntegral_restrict_eq_of_isPiSystem
    (fun t (ht : MeasurableSet t) ↦ hf.restrict ht.nullMeasurableSet)
    (fun t (ht : MeasurableSet t) ↦ hg.restrict ht.nullMeasurableSet) hsep
    MeasurableSpace.generateFrom_measurableSet.symm MeasurableSpace.isPiSystem_measurableSet
    (fun _ : Unit ↦ univ) (fun _ ↦ MeasurableSet.univ) (iUnion_const univ) heq

end TauCeti
