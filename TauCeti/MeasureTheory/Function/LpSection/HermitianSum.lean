/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.MeasureTheory.Function.LpSection.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum

/-!
# `L²` sections of an orthogonal direct sum of Hermitian bundles

Let `E₁`, `E₂` be vector bundles over a second-countable base `B` whose fibres are inner product
spaces over `𝕜 = ℝ` or `ℂ`, with continuous fibre norms, and let
`TauCeti.HermitianSum 𝕜 E₁ E₂` be their direct sum with the orthogonal sum
`⟪(v₁, v₂), (w₁, w₂)⟫ = ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` of their metrics. This file identifies the space of
`L²` sections of the sum with the orthogonal direct sum of the spaces of `L²` sections of the
summands:

`L²(E₁ ⊕ E₂, μ) ≃ₗᵢ L²(E₁, μ) ⊕₂ L²(E₂, μ)`,

where `⊕₂` is the `L²` product `WithLp 2 (L²(E₁, μ) × L²(E₂, μ))`
(`TauCeti.LpSection.hermitianSumEquiv`). A section is sent to the pair of its components, and a
pair of sections to the section they form together.

Operators acting between orthogonal direct sums of bundles, such as the folded operator `d + d*`
of an elliptic complex or the block `[[P ⊗ 1, -(1 ⊗ Q*)], [1 ⊗ Q, P* ⊗ 1]]` of the external
product of two elliptic operators, are classical pseudodifferential operators between the sums,
while the Hilbert-space constructions of their realizations, such as Hermitian dilations and
graded tensor sums, act on the `L²` products of the spaces of sections of the summands. This unitary
moves operators between the two descriptions.

The components of a section are measurable exactly when the section is
(`TauCeti.aestronglyMeasurableSection_hermitianSum_iff`): the trivializations of the bundle atlas
of the sum are the products of trivializations of the summands, in which the coordinates of a
section are the pairs of the coordinates of its components.

## Main definitions

* `TauCeti.LpSection.hermitianSumEquiv`: the unitary `L²(E₁ ⊕ E₂, μ) ≃ₗᵢ L²(E₁, μ) ⊕₂ L²(E₂, μ)`.

## Main results

* `TauCeti.aestronglyMeasurableSection_hermitianSum_iff`: a section of the sum is a.e.-strongly
  measurable exactly when both of its components are.
* `TauCeti.LpSection.hermitianSumEquiv_mk`, `TauCeti.LpSection.hermitianSumEquiv_symm_toLp_mk`:
  the unitary on classes of sections, in both directions.
* `TauCeti.LpSection.coeFn_hermitianSumEquiv_fst`, `TauCeti.LpSection.coeFn_hermitianSumEquiv_snd`,
  `TauCeti.LpSection.coeFn_hermitianSumEquiv_symm`: its representatives, almost everywhere.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 B : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B] {μ : Measure B}
  {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace 𝕜 V₁] [NormedAddCommGroup V₂]
  [NormedSpace 𝕜 V₂] {E₁ E₂ : B → Type*} [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace 𝕜 (E₁ x)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace 𝕜 (E₂ x)] [TopologicalSpace (TotalSpace V₁ E₁)]
  [TopologicalSpace (TotalSpace V₂ E₂)] [FiberBundle V₁ E₁] [FiberBundle V₂ E₂]
  [VectorBundle 𝕜 V₁ E₁] [VectorBundle 𝕜 V₂ E₂]

/-- **Measurability of sections of an orthogonal direct sum.** A section of
`HermitianSum 𝕜 E₁ E₂` is a.e.-strongly measurable exactly when both of its components are. -/
theorem aestronglyMeasurableSection_hermitianSum_iff {s : ∀ x, HermitianSum 𝕜 E₁ E₂ x} :
    AEStronglyMeasurableSection 𝕜 (V₁ × V₂) μ s ↔
      AEStronglyMeasurableSection 𝕜 V₁ μ (fun x ↦ (HermitianSum.toProd x (s x)).1) ∧
        AEStronglyMeasurableSection 𝕜 V₂ μ (fun x ↦ (HermitianSum.toProd x (s x)).2) := by
  -- The bundle structure of `HermitianSum 𝕜 E₁ E₂` is that of `E₁ ×ᵇ E₂`, whose atlas consists of
  -- the products `e₁.prod e₂` of atlas trivializations, with base set `e₁.baseSet ∩ e₂.baseSet`;
  -- the coordinates of `s` in `e₁.prod e₂` are the pairs of the coordinates of its components.
  refine ⟨fun hs ↦ ?_, fun ⟨h₁, h₂⟩ ↦ .of_coord fun e he ↦ ?_⟩
  · cases isEmpty_or_nonempty B
    · exact ⟨.of_isEmpty _, .of_isEmpty _⟩
    obtain ⟨p, hp⟩ :=
      FiberBundle.exists_iUnion_baseSet_trivializationAt_eq_univ (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂)
    have hA (n : ℕ) : MeasurableSet
        (trivializationAt (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) (p n)).baseSet :=
      (trivializationAt _ _ (p n)).open_baseSet.measurableSet
    rw [← Measure.restrict_univ (μ := μ), ← hp]
    exact ⟨(aestronglyMeasurableSection_restrict_iUnion_iff hA
        (fun n ↦ trivializationAt V₁ E₁ (p n)) fun _ ↦ inter_subset_left).2 fun n ↦
          (hs.aestronglyMeasurable_coord (trivializationAt _ _ (p n))).fst,
      (aestronglyMeasurableSection_restrict_iUnion_iff hA
        (fun n ↦ trivializationAt V₂ E₂ (p n)) fun _ ↦ inter_subset_right).2 fun n ↦
          (hs.aestronglyMeasurable_coord (trivializationAt _ _ (p n))).snd⟩
  · obtain ⟨e₁, e₂, he₁, he₂, rfl⟩ := he.out
    exact ((h₁.aestronglyMeasurable_coord e₁).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)).prodMk
        ((h₂.aestronglyMeasurable_coord e₂).mono_measure
          (Measure.restrict_mono inter_subset_right le_rfl))

variable [ContinuousFiberNorm V₁ E₁] [ContinuousFiberNorm V₂ E₂]

/-- The section of `HermitianSum 𝕜 E₁ E₂` formed by a pair of measurable sections of `E₁` and `E₂`
with `p`-integrable fibre norms has `p`-integrable fibre norm. -/
theorem memLp_norm_hermitianSum_toProd_symm {p : ENNReal} {s₁ : ∀ x, E₁ x} {s₂ : ∀ x, E₂ x}
    (h₁ : AEStronglyMeasurableSection 𝕜 V₁ μ s₁) (h₁p : MemLp (fun x ↦ ‖s₁ x‖) p μ)
    (h₂ : AEStronglyMeasurableSection 𝕜 V₂ μ s₂) (h₂p : MemLp (fun x ↦ ‖s₂ x‖) p μ) :
    MemLp (fun x ↦ ‖(HermitianSum.toProd (𝕜 := 𝕜) x).symm (s₁ x, s₂ x)‖) p μ := by
  have hs : AEStronglyMeasurableSection 𝕜 (V₁ × V₂) μ
      (fun x ↦ (HermitianSum.toProd (𝕜 := 𝕜) x).symm (s₁ x, s₂ x)) :=
    aestronglyMeasurableSection_hermitianSum_iff.2 ⟨h₁, h₂⟩
  refine (h₁p.add h₂p).of_le hs.aestronglyMeasurable_norm (.of_forall fun x ↦ ?_)
  rw [norm_norm, Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  simpa only [LinearEquiv.apply_symm_apply] using
    HermitianSum.norm_le_norm_toProd_fst_add_norm_toProd_snd (𝕜 := 𝕜) x
      ((HermitianSum.toProd x).symm (s₁ x, s₂ x))

namespace LpSection

/-- The first component of an `L²` section of the sum, as an `L²` section of `E₁`. -/
private def fstAux (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    LpSection 𝕜 V₁ E₁ 2 μ :=
  mk (fun x ↦ (HermitianSum.toProd x (f x)).1)
    (aestronglyMeasurableSection_hermitianSum_iff.1 f.aestronglyMeasurableSection).1
    (f.memLp_norm.of_le
      (aestronglyMeasurableSection_hermitianSum_iff.1
        f.aestronglyMeasurableSection).1.aestronglyMeasurable_norm
      (.of_forall fun x ↦ by
        simpa only [norm_norm] using HermitianSum.norm_toProd_fst_le x (f x)))

/-- The second component of an `L²` section of the sum, as an `L²` section of `E₂`. -/
private def sndAux (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    LpSection 𝕜 V₂ E₂ 2 μ :=
  mk (fun x ↦ (HermitianSum.toProd x (f x)).2)
    (aestronglyMeasurableSection_hermitianSum_iff.1 f.aestronglyMeasurableSection).2
    (f.memLp_norm.of_le
      (aestronglyMeasurableSection_hermitianSum_iff.1
        f.aestronglyMeasurableSection).2.aestronglyMeasurable_norm
      (.of_forall fun x ↦ by
        simpa only [norm_norm] using HermitianSum.norm_toProd_snd_le x (f x)))

private theorem coeFn_fstAux (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    ∀ᵐ x ∂μ, fstAux f x = (HermitianSum.toProd x (f x)).1 :=
  coeFn_mk _ _

private theorem coeFn_sndAux (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    ∀ᵐ x ∂μ, sndAux f x = (HermitianSum.toProd x (f x)).2 :=
  coeFn_mk _ _

/-- The section of the sum formed by a pair of `L²` sections of `E₁` and `E₂`. -/
private def pairAux (g : WithLp 2 (LpSection 𝕜 V₁ E₁ 2 μ × LpSection 𝕜 V₂ E₂ 2 μ)) :
    LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ :=
  mk (fun x ↦ (HermitianSum.toProd x).symm (g.fst x, g.snd x))
    (aestronglyMeasurableSection_hermitianSum_iff.2
      ⟨g.fst.aestronglyMeasurableSection, g.snd.aestronglyMeasurableSection⟩)
    (memLp_norm_hermitianSum_toProd_symm g.fst.aestronglyMeasurableSection g.fst.memLp_norm
      g.snd.aestronglyMeasurableSection g.snd.memLp_norm)

private theorem coeFn_pairAux (g : WithLp 2 (LpSection 𝕜 V₁ E₁ 2 μ × LpSection 𝕜 V₂ E₂ 2 μ)) :
    ∀ᵐ x ∂μ, pairAux g x = (HermitianSum.toProd x).symm (g.fst x, g.snd x) :=
  coeFn_mk _ _

/-- **`L²` sections of an orthogonal direct sum.** The space of `L²` sections of
`HermitianSum 𝕜 E₁ E₂`, the direct sum of `E₁` and `E₂` with the orthogonal sum of their metrics,
is the orthogonal direct sum `WithLp 2 (L²(E₁, μ) × L²(E₂, μ))` of the spaces of `L²` sections of
`E₁` and `E₂`: a section is sent to the pair of its components. -/
def hermitianSumEquiv :
    LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ ≃ₗᵢ[𝕜]
      WithLp 2 (LpSection 𝕜 V₁ E₁ 2 μ × LpSection 𝕜 V₂ E₂ 2 μ) where
  toFun f := WithLp.toLp 2 (fstAux f, sndAux f)
  invFun := pairAux
  map_add' f g := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk]
    congr 2 <;> refine ext _ _ ?_
    · filter_upwards [coeFn_fstAux (f + g), coeFn_add f g, coeFn_add (fstAux f) (fstAux g),
        coeFn_fstAux f, coeFn_fstAux g] with x h h₁ h₂ h₃ h₄
      rw [h, h₁, h₂, h₃, h₄, map_add, Prod.fst_add]
    · filter_upwards [coeFn_sndAux (f + g), coeFn_add f g, coeFn_add (sndAux f) (sndAux g),
        coeFn_sndAux f, coeFn_sndAux g] with x h h₁ h₂ h₃ h₄
      rw [h, h₁, h₂, h₃, h₄, map_add, Prod.snd_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk]
    congr 2 <;> refine ext _ _ ?_
    · filter_upwards [coeFn_fstAux (c • f), coeFn_smul f c, coeFn_smul (fstAux f) c,
        coeFn_fstAux f] with x h h₁ h₂ h₃
      rw [h, h₁, h₂, h₃, map_smul, Prod.smul_fst]
    · filter_upwards [coeFn_sndAux (c • f), coeFn_smul f c, coeFn_smul (sndAux f) c,
        coeFn_sndAux f] with x h h₁ h₂ h₃
      rw [h, h₁, h₂, h₃, map_smul, Prod.smul_snd]
  left_inv f := by
    refine ext _ _ ?_
    filter_upwards [coeFn_pairAux (WithLp.toLp 2 (fstAux f, sndAux f)), coeFn_fstAux f,
      coeFn_sndAux f] with x h h₁ h₂
    rw [h, WithLp.toLp_fst, WithLp.toLp_snd, h₁, h₂, Prod.mk.eta, LinearEquiv.symm_apply_apply]
  right_inv g := by
    refine (WithLp.ofLp_injective 2) (Prod.ext (ext _ _ ?_) (ext _ _ ?_))
    · filter_upwards [coeFn_fstAux (pairAux g), coeFn_pairAux g] with x h h₁
      simp only [WithLp.ofLp_fst, h, h₁, LinearEquiv.apply_symm_apply]
    · filter_upwards [coeFn_sndAux (pairAux g), coeFn_pairAux g] with x h h₁
      simp only [WithLp.ofLp_snd, h, h₁, LinearEquiv.apply_symm_apply]
  norm_map' f := by
    -- Both squared norms are `∫ ‖(f x).1‖² + ∫ ‖(f x).2‖²`, by the orthogonality of the sum.
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h₁ := (memLp_norm (fstAux f)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have h₂ := (memLp_norm (sndAux f)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_norm] at h₁ h₂
    rw [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.toLp_fst, WithLp.toLp_snd, norm_sq_eq_integral, norm_sq_eq_integral,
      norm_sq_eq_integral, ← integral_add h₁ h₂]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fstAux f, coeFn_sndAux f] with x hx₁ hx₂
    rw [hx₁, hx₂, HermitianSum.norm_sq_apply]

/-- The first component of the image under `TauCeti.LpSection.hermitianSumEquiv` of an `L²`
section of the sum is its first component, almost everywhere. -/
theorem coeFn_hermitianSumEquiv_fst (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    ∀ᵐ x ∂μ, (hermitianSumEquiv f).fst x = (HermitianSum.toProd x (f x)).1 :=
  coeFn_fstAux f

/-- The second component of the image under `TauCeti.LpSection.hermitianSumEquiv` of an `L²`
section of the sum is its second component, almost everywhere. -/
theorem coeFn_hermitianSumEquiv_snd (f : LpSection 𝕜 (V₁ × V₂) (HermitianSum 𝕜 E₁ E₂) 2 μ) :
    ∀ᵐ x ∂μ, (hermitianSumEquiv f).snd x = (HermitianSum.toProd x (f x)).2 :=
  coeFn_sndAux f

/-- The inverse of `TauCeti.LpSection.hermitianSumEquiv` sends a pair of `L²` sections to the
section of the sum they form, almost everywhere. -/
theorem coeFn_hermitianSumEquiv_symm
    (g : WithLp 2 (LpSection 𝕜 V₁ E₁ 2 μ × LpSection 𝕜 V₂ E₂ 2 μ)) :
    ∀ᵐ x ∂μ, hermitianSumEquiv.symm g x = (HermitianSum.toProd x).symm (g.fst x, g.snd x) :=
  coeFn_pairAux g

/-- The inverse of `TauCeti.LpSection.hermitianSumEquiv` sends a pair of classes of sections of
`E₁` and `E₂` to the class of the section of the sum they form. -/
@[simp]
theorem hermitianSumEquiv_symm_toLp_mk {s₁ : ∀ x, E₁ x} {s₂ : ∀ x, E₂ x}
    (h₁ : AEStronglyMeasurableSection 𝕜 V₁ μ s₁) (h₁p : MemLp (fun x ↦ ‖s₁ x‖) 2 μ)
    (h₂ : AEStronglyMeasurableSection 𝕜 V₂ μ s₂) (h₂p : MemLp (fun x ↦ ‖s₂ x‖) 2 μ) :
    hermitianSumEquiv.symm (WithLp.toLp 2 (mk s₁ h₁ h₁p, mk s₂ h₂ h₂p)) =
      mk (fun x ↦ (HermitianSum.toProd (𝕜 := 𝕜) x).symm (s₁ x, s₂ x))
        (aestronglyMeasurableSection_hermitianSum_iff.2 ⟨h₁, h₂⟩)
        (memLp_norm_hermitianSum_toProd_symm h₁ h₁p h₂ h₂p) := by
  refine ext _ _ ?_
  filter_upwards [coeFn_hermitianSumEquiv_symm (WithLp.toLp 2 (mk s₁ h₁ h₁p, mk s₂ h₂ h₂p)),
    coeFn_mk h₁ h₁p, coeFn_mk h₂ h₂p,
    coeFn_mk (aestronglyMeasurableSection_hermitianSum_iff.2 ⟨h₁, h₂⟩)
      (memLp_norm_hermitianSum_toProd_symm h₁ h₁p h₂ h₂p)] with x h hx₁ hx₂ h'
  rw [h, WithLp.toLp_fst, WithLp.toLp_snd, hx₁, hx₂, h']

/-- `TauCeti.LpSection.hermitianSumEquiv` sends the class of a section of the sum to the pair of
the classes of its components. -/
@[simp]
theorem hermitianSumEquiv_mk {s : ∀ x, HermitianSum 𝕜 E₁ E₂ x}
    (hs : AEStronglyMeasurableSection 𝕜 (V₁ × V₂) μ s) (hsp : MemLp (fun x ↦ ‖s x‖) 2 μ) :
    hermitianSumEquiv (mk s hs hsp) =
      WithLp.toLp 2
        (mk (fun x ↦ (HermitianSum.toProd x (s x)).1)
          (aestronglyMeasurableSection_hermitianSum_iff.1 hs).1
          (hsp.of_le (aestronglyMeasurableSection_hermitianSum_iff.1 hs).1.aestronglyMeasurable_norm
            (.of_forall fun x ↦ by
              simpa only [norm_norm] using HermitianSum.norm_toProd_fst_le x (s x))),
        mk (fun x ↦ (HermitianSum.toProd x (s x)).2)
          (aestronglyMeasurableSection_hermitianSum_iff.1 hs).2
          (hsp.of_le (aestronglyMeasurableSection_hermitianSum_iff.1 hs).2.aestronglyMeasurable_norm
            (.of_forall fun x ↦ by
              simpa only [norm_norm] using HermitianSum.norm_toProd_snd_le x (s x)))) := by
  rw [← LinearIsometryEquiv.eq_symm_apply, hermitianSumEquiv_symm_toLp_mk]
  exact mk_eq_mk_iff.2 (.of_forall fun x ↦ by simp)

end LpSection

end TauCeti
