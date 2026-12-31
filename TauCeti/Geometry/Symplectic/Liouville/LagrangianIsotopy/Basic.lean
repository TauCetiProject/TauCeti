/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.PositiveIsotopy
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Cylindrical
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Instances.Icc.Curve.Basic
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Isotopies of cylindrical Lagrangians and positivity at infinity

Let `α` be a Liouville form on `M` with Liouville field `Z`. An isotopy `F` of Lagrangian
submanifolds `L_t` of `M` is *cylindrical* when it is proper and, outside one compact subset of `M`
which works for all times, the forward Liouville flow preserves and reflects membership in every
`L_t` (`TauCeti.SmoothIsotopy.IsCylindricalLagrangian`).

Such an isotopy is *positive at infinity* when `α(∂ₜF) > 0` outside a compact subset of
`[0, 1] × L`, and similarly for nonnegative, negative and nonpositive isotopies
(`TauCeti.SmoothIsotopy.IsPositiveAtInfinity` and its variants). It *avoids* a subset `𝔣` of the
ideal contact boundary when the boundary at infinity of every `L_t` is disjoint from `𝔣`
(`TauCeti.SmoothIsotopy.AvoidsAtInfinity`).

Positivity is usually stated for the isotopy of boundaries at infinity: `L_t` is positive when
`∂∞L_t` is a positive Legendrian isotopy. The definition here does not mention a parametrization of
these boundaries. The two agree whenever `∂∞L_t` is parametrized by a smooth isotopy whose source
has the dimension of a Legendrian submanifold, by
`TauCeti.IsLiouvilleSection.isPositiveAtInfinity_iff_isPositiveLegendrian`.

An isotopy of a compact manifold satisfies all four sign conditions, since the complement of a
compact set may then be empty. Reversing time exchanges positive with negative and nonnegative with
nonpositive isotopies. Monotone changes of time and concatenation preserve nonnegative and
nonpositive isotopies.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Definition 3.22.
* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), Section 2.1.
-/

public section

open Filter Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {K : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

namespace SmoothIsotopy

/-! ### Isotopies of cylindrical Lagrangians -/

section Cylindrical

variable [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {Z : (x : M) → TangentSpace I x}
  {f g : C^∞⟮K, N; I, M⟯}

/-- An **isotopy of cylindrical Lagrangians**: a proper smooth isotopy whose time slices `L_t` are
Lagrangian and, outside a compact set not depending on `t`, invariant under the forward flow of
`Z`. -/
structure IsCylindricalLagrangian (F : SmoothIsotopy f g) (hσ : σ.IsNondegenerate)
    (Z : (x : M) → TangentSpace I x) : Prop where
  /-- Every time slice is Lagrangian. -/
  isLagrangianMap (t : unitInterval) : hσ.IsLagrangianMap K fun x ↦ F (t, x)
  /-- The motion is a proper map. -/
  isProperMap : IsProperMap F
  /-- Outside a compact set, the forward flow preserves and reflects membership in all slices. -/
  eventually_flowOf_mem_iff : ∀ᶠ x in cocompact M, ∀ t : unitInterval, ∀ s : ℝ, 0 ≤ s →
    (flowOf Z s x ∈ range (fun y ↦ F (t, y)) ↔ x ∈ range (fun y ↦ F (t, y)))

namespace IsCylindricalLagrangian

variable {F : SmoothIsotopy f g} {hσ : σ.IsNondegenerate}

/-- The time slices of an isotopy of cylindrical Lagrangians are Lagrangian embeddings. -/
theorem isLagrangianEmbedding (h : F.IsCylindricalLagrangian hσ Z) (t : unitInterval) :
    hσ.IsLagrangianEmbedding K fun x ↦ F (t, x) :=
  (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding
    (F.isSmoothEmbedding t)).2 (h.isLagrangianMap t)

/-- The time slices of an isotopy of cylindrical Lagrangians are closed embeddings. -/
theorem isClosedEmbedding (h : F.IsCylindricalLagrangian hσ Z) (t : unitInterval) :
    Topology.IsClosedEmbedding fun x ↦ F (t, x) :=
  ⟨(F.isSmoothEmbedding t).isEmbedding,
    (h.isProperMap.comp isClosed_singleton.isProperMap_prodMk_left).isClosed_range⟩

/-- The time slices of an isotopy of cylindrical Lagrangians are cylindrical at infinity. -/
theorem isCylindricalAtInfinity (h : F.IsCylindricalLagrangian hσ Z) (t : unitInterval) :
    IsCylindricalAtInfinity Z (range fun x ↦ F (t, x)) :=
  isCylindricalAtInfinity_def.2 (h.eventually_flowOf_mem_iff.mono fun _ hx ↦ hx t)

/-- Every point outside a compact set has a neighbourhood on which the forward Liouville flow
preserves and reflects membership in all slices. -/
theorem eventually_nhds_flowOf_mem_iff [T2Space M] (h : F.IsCylindricalLagrangian hσ Z) :
    ∀ᶠ x in cocompact M, ∀ᶠ y in 𝓝 x, ∀ t : unitInterval, ∀ s : ℝ, 0 ≤ s →
      (flowOf Z s y ∈ range (fun z ↦ F (t, z)) ↔ y ∈ range (fun z ↦ F (t, z))) := by
  obtain ⟨C, hC, hF⟩ := hasBasis_cocompact.eventually_iff.1 h.eventually_flowOf_mem_iff
  exact hasBasis_cocompact.eventually_iff.2 ⟨C, hC, fun x hx ↦
    (hC.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy ↦ hF hy⟩

/-- A change of time preserves isotopies of cylindrical Lagrangians. -/
theorem reparam (h : F.IsCylindricalLagrangian hσ Z)
    (ρ : C^∞⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) :
    (F.reparam ρ h₀ h₁).IsCylindricalLagrangian hσ Z where
  isLagrangianMap t := by simpa only [reparam_apply] using h.isLagrangianMap (ρ t)
  isProperMap := by
    have he : ⇑(F.reparam ρ h₀ h₁) = F ∘ Prod.map ρ id :=
      funext fun p ↦ by simp only [reparam_apply, Function.comp_apply, Prod.map_apply', id_eq]
    rw [he]
    exact h.isProperMap.comp (ρ.contMDiff.continuous.isProperMap.prodMap isProperMap_id)
  eventually_flowOf_mem_iff := h.eventually_flowOf_mem_iff.mono fun x hx t ↦ by
    simpa only [reparam_apply] using hx (ρ t)

/-- Concatenation preserves isotopies of cylindrical Lagrangians. -/
theorem trans {k : C^∞⟮K, N; I, M⟯} {G : SmoothIsotopy g k}
    (hF : F.IsCylindricalLagrangian hσ Z) (hG : G.IsCylindricalLagrangian hσ Z) :
    (F.trans G le_rfl).IsCylindricalLagrangian hσ Z where
  isLagrangianMap t := by
    simp only [trans_apply]
    split_ifs
    exacts [hF.isLagrangianMap _, hG.isLagrangianMap _]
  isProperMap := by
    -- On each of the closed halves `t ≤ 1/2` and `1/2 ≤ t` the motion is that of `F` or `G`, up to
    -- a change of time.
    have key {A : Set (unitInterval × N)} (hA : IsClosed A) {f' g' : C^∞⟮K, N; I, M⟯}
        {F' : SmoothIsotopy f' g'} (hF' : IsProperMap F') {ρ : unitInterval → unitInterval}
        (hρ : Continuous ρ) (h : ∀ p ∈ A, F.trans G le_rfl p = F' (ρ p.1, p.2)) :
        IsProperMap (A.domRestrict (F.trans G le_rfl)) := by
      have he : A.domRestrict (F.trans G le_rfl) =
          (F' ∘ Prod.map ρ id) ∘ (Subtype.val : A → unitInterval × N) :=
        funext fun p ↦ by
          simp only [domRestrict_apply, Function.comp_apply, h p p.property, Prod.map_apply', id_eq]
      rw [he]
      exact (hF'.comp (hρ.isProperMap.prodMap isProperMap_id)).comp hA.isProperMap_subtypeVal
    have hl : IsClosed {p : unitInterval × N | (p.1 : ℝ) ≤ 1 / 2} :=
      isClosed_le (by fun_prop) continuous_const
    have hr : IsClosed {p : unitInterval × N | 1 / 2 ≤ (p.1 : ℝ)} :=
      isClosed_le continuous_const (by fun_prop)
    refine (hl.isProperMap_iff_domRestrict_of_union_eq_univ hr
      (eq_univ_of_forall fun p ↦ le_total (p.1 : ℝ) (1 / 2))).2
      ⟨key hl hF.isProperMap (ρ := fun t ↦ unitInterval.smoothTransition (4 * t)) (by fun_prop)
        fun p hp ↦ (F.trans_apply G le_rfl p).trans (ite_eq_left hp),
      key hr hG.isProperMap (ρ := fun t ↦ unitInterval.smoothTransition (4 * t - 3)) (by fun_prop)
        fun p hp ↦ ?_⟩
    rcases (show 1 / 2 ≤ (p.1 : ℝ) from hp).eq_or_lt with h | h
    · refine (F.trans_apply_of_mem_Icc G le_rfl (by constructor <;> linarith) p.2).trans ?_
      simp only [unitInterval.smoothTransition_eq_zero_iff.2 (by linarith : 4 * (p.1 : ℝ) - 3 ≤ 0),
        apply_zero]
    · exact (F.trans_apply G le_rfl p).trans (ite_eq_right h.not_ge)
  eventually_flowOf_mem_iff := by
    filter_upwards [hF.eventually_flowOf_mem_iff, hG.eventually_flowOf_mem_iff] with x hx hy t
    simp only [trans_apply]
    split_ifs
    exacts [hx _, hy _]

end IsCylindricalLagrangian

/-- Reversing time preserves isotopies of cylindrical Lagrangians. -/
@[simp]
theorem isCylindricalLagrangian_symm_iff {F : SmoothIsotopy f g} {hσ : σ.IsNondegenerate} :
    F.symm.IsCylindricalLagrangian hσ Z ↔ F.IsCylindricalLagrangian hσ Z := by
  have key {f g : C^∞⟮K, N; I, M⟯} {F : SmoothIsotopy f g}
      (h : F.IsCylindricalLagrangian hσ Z) : F.symm.IsCylindricalLagrangian hσ Z :=
    { isLagrangianMap := fun t ↦ by
        simpa only [symm_apply] using h.isLagrangianMap (unitInterval.symm t)
      isProperMap := by
        have he : ⇑F.symm = F ∘ Prod.map unitInterval.symm id :=
          funext fun p ↦ by simp only [symm_apply, Function.comp_apply, Prod.map_apply', id_eq]
        rw [he]
        exact h.isProperMap.comp (unitInterval.continuous_symm.isProperMap.prodMap isProperMap_id)
      eventually_flowOf_mem_iff := h.eventually_flowOf_mem_iff.mono fun x hx t ↦ by
        simpa only [symm_apply] using hx (unitInterval.symm t) }
  exact ⟨fun h ↦ F.symm_symm ▸ key h, key⟩

/-- A constant isotopy is an isotopy of cylindrical Lagrangians exactly when it is constant at a
proper Lagrangian embedding with image cylindrical at infinity. -/
@[simp]
theorem _root_.ContMDiffMap.isCylindricalLagrangian_smoothIsotopyRefl_iff
    (hf : Manifold.IsSmoothEmbedding K I ∞ f) {hσ : σ.IsNondegenerate} :
    (f.smoothIsotopyRefl hf).IsCylindricalLagrangian hσ Z ↔
      hσ.IsLagrangianMap K f ∧ IsProperMap f ∧ IsCylindricalAtInfinity Z (range f) := by
  refine ⟨fun h ↦ ?_, fun ⟨hL, hp, hc⟩ ↦ ⟨fun t ↦ ?_, ?_, ?_⟩⟩
  · have h₀ : (fun x ↦ f.smoothIsotopyRefl hf (0, x)) = f :=
      funext fun x ↦ f.smoothIsotopyRefl_apply hf (0, x)
    exact ⟨h₀ ▸ h.isLagrangianMap 0, h₀ ▸ (h.isClosedEmbedding 0).isProperMap,
      h₀ ▸ h.isCylindricalAtInfinity 0⟩
  · simpa only [ContMDiffMap.smoothIsotopyRefl_apply] using hL
  · rw [funext (f.smoothIsotopyRefl_apply hf)]
    exact hp.comp isProperMap_snd_of_compactSpace
  · simpa only [ContMDiffMap.smoothIsotopyRefl_apply, forall_const] using
      isCylindricalAtInfinity_def.1 hc

end Cylindrical

/-! ### Signs at infinity -/

section Sign

variable [IsManifold I 1 M] {n : ℕ∞ω} {f g : C^n⟮K, N; I, M⟯} (F : SmoothIsotopy f g)
  (α : SmoothForm I M ℝ 1)

/-- An isotopy `F` of submanifolds is **positive at infinity** for the one-form `α` when
`α(∂ₜF) > 0` outside a compact subset of `[0, 1] × N`. -/
def IsPositiveAtInfinity : Prop :=
  ∀ᶠ p in cocompact (unitInterval × N), 0 < F.contactVelocity α p.1 p.2

/-- An isotopy `F` of submanifolds is **nonnegative at infinity** for the one-form `α` when
`α(∂ₜF) ≥ 0` outside a compact subset of `[0, 1] × N`. -/
def IsNonnegativeAtInfinity : Prop :=
  ∀ᶠ p in cocompact (unitInterval × N), 0 ≤ F.contactVelocity α p.1 p.2

/-- An isotopy `F` of submanifolds is **negative at infinity** for the one-form `α` when
`α(∂ₜF) < 0` outside a compact subset of `[0, 1] × N`. -/
def IsNegativeAtInfinity : Prop :=
  ∀ᶠ p in cocompact (unitInterval × N), F.contactVelocity α p.1 p.2 < 0

/-- An isotopy `F` of submanifolds is **nonpositive at infinity** for the one-form `α` when
`α(∂ₜF) ≤ 0` outside a compact subset of `[0, 1] × N`. -/
def IsNonpositiveAtInfinity : Prop :=
  ∀ᶠ p in cocompact (unitInterval × N), F.contactVelocity α p.1 p.2 ≤ 0

theorem isPositiveAtInfinity_iff : F.IsPositiveAtInfinity α ↔
    ∀ᶠ p in cocompact (unitInterval × N), 0 < F.contactVelocity α p.1 p.2 :=
  Iff.rfl

theorem isNonnegativeAtInfinity_iff : F.IsNonnegativeAtInfinity α ↔
    ∀ᶠ p in cocompact (unitInterval × N), 0 ≤ F.contactVelocity α p.1 p.2 :=
  Iff.rfl

theorem isNegativeAtInfinity_iff : F.IsNegativeAtInfinity α ↔
    ∀ᶠ p in cocompact (unitInterval × N), F.contactVelocity α p.1 p.2 < 0 :=
  Iff.rfl

theorem isNonpositiveAtInfinity_iff : F.IsNonpositiveAtInfinity α ↔
    ∀ᶠ p in cocompact (unitInterval × N), F.contactVelocity α p.1 p.2 ≤ 0 :=
  Iff.rfl

variable {F α}

/-- An isotopy positive at infinity is nonnegative at infinity. -/
theorem IsPositiveAtInfinity.isNonnegativeAtInfinity (h : F.IsPositiveAtInfinity α) :
    F.IsNonnegativeAtInfinity α :=
  (F.isNonnegativeAtInfinity_iff α).2 (((F.isPositiveAtInfinity_iff α).1 h).mono fun _ ↦ le_of_lt)

/-- An isotopy negative at infinity is nonpositive at infinity. -/
theorem IsNegativeAtInfinity.isNonpositiveAtInfinity (h : F.IsNegativeAtInfinity α) :
    F.IsNonpositiveAtInfinity α :=
  (F.isNonpositiveAtInfinity_iff α).2 (((F.isNegativeAtInfinity_iff α).1 h).mono fun _ ↦ le_of_lt)

variable (F α)

/-- Every isotopy of a compact manifold is positive at infinity. -/
@[simp]
theorem isPositiveAtInfinity_of_compactSpace [CompactSpace N] : F.IsPositiveAtInfinity α := by
  simp [isPositiveAtInfinity_iff]

/-- Every isotopy of a compact manifold is negative at infinity. -/
@[simp]
theorem isNegativeAtInfinity_of_compactSpace [CompactSpace N] : F.IsNegativeAtInfinity α := by
  simp [isNegativeAtInfinity_iff]

/-- The constant isotopy is nonnegative at infinity. -/
@[simp]
theorem _root_.ContMDiffMap.isNonnegativeAtInfinity_smoothIsotopyRefl
    (hf : Manifold.IsSmoothEmbedding K I n f) :
    (f.smoothIsotopyRefl hf).IsNonnegativeAtInfinity α := by
  simp [isNonnegativeAtInfinity_iff]

/-- The constant isotopy is nonpositive at infinity. -/
@[simp]
theorem _root_.ContMDiffMap.isNonpositiveAtInfinity_smoothIsotopyRefl
    (hf : Manifold.IsSmoothEmbedding K I n f) :
    (f.smoothIsotopyRefl hf).IsNonpositiveAtInfinity α := by
  simp [isNonpositiveAtInfinity_iff]

/-- A condition on the contact velocity holds at infinity for the time reversal of an isotopy when
the condition on the negated contact velocity holds at infinity for the isotopy. -/
private theorem eventually_contactVelocity_symm {P : ℝ → Prop}
    (h : ∀ᶠ p in cocompact (unitInterval × N), P (-F.contactVelocity α p.1 p.2)) :
    ∀ᶠ p in cocompact (unitInterval × N), P (F.symm.contactVelocity α p.1 p.2) := by
  simpa only [contactVelocity_symm, Prod.map_fst, Prod.map_snd, id_eq] using
    (unitInterval.continuous_symm.isProperMap.prodMap isProperMap_id).tendsto_cocompact.eventually h

/-- The time reversal of an isotopy is positive at infinity exactly when the isotopy is negative at
infinity. -/
@[simp]
theorem isPositiveAtInfinity_symm_iff :
    F.symm.IsPositiveAtInfinity α ↔ F.IsNegativeAtInfinity α := by
  rw [isPositiveAtInfinity_iff, isNegativeAtInfinity_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ F.eventually_contactVelocity_symm α (P := (0 < ·))
    (h.mono fun _ ↦ neg_pos.2)⟩
  simpa only [symm_symm] using F.symm.eventually_contactVelocity_symm α (P := (· < 0))
    (h.mono fun _ ↦ neg_neg_iff_pos.2)

/-- The time reversal of an isotopy is nonnegative at infinity exactly when the isotopy is
nonpositive at infinity. -/
@[simp]
theorem isNonnegativeAtInfinity_symm_iff :
    F.symm.IsNonnegativeAtInfinity α ↔ F.IsNonpositiveAtInfinity α := by
  rw [isNonnegativeAtInfinity_iff, isNonpositiveAtInfinity_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ F.eventually_contactVelocity_symm α (P := (0 ≤ ·))
    (h.mono fun _ ↦ neg_nonneg.2)⟩
  simpa only [symm_symm] using F.symm.eventually_contactVelocity_symm α (P := (· ≤ 0))
    (h.mono fun _ ↦ neg_nonpos.2)

/-- The time reversal of an isotopy is negative at infinity exactly when the isotopy is positive at
infinity. -/
@[simp]
theorem isNegativeAtInfinity_symm_iff :
    F.symm.IsNegativeAtInfinity α ↔ F.IsPositiveAtInfinity α := by
  rw [← isPositiveAtInfinity_symm_iff, symm_symm]

/-- The time reversal of an isotopy is nonpositive at infinity exactly when the isotopy is
nonnegative at infinity. -/
@[simp]
theorem isNonpositiveAtInfinity_symm_iff :
    F.symm.IsNonpositiveAtInfinity α ↔ F.IsNonnegativeAtInfinity α := by
  rw [← isNonnegativeAtInfinity_symm_iff, symm_symm]

variable {F α}

/-- A condition preserved by multiplication by nonnegative numbers, if it holds at infinity for the
contact velocity of an isotopy, does so after a monotone change of time. -/
private theorem eventually_contactVelocity_reparam {P : ℝ → Prop}
    (hP : ∀ a v : ℝ, 0 ≤ a → P v → P (a * v))
    (h : ∀ᶠ p in cocompact (unitInterval × N), P (F.contactVelocity α p.1 p.2)) (hn : 1 ≤ n)
    (ρ : C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)
    (hρ : Monotone ρ) :
    ∀ᶠ p in cocompact (unitInterval × N), P ((F.reparam ρ h₀ h₁).contactVelocity α p.1 p.2) := by
  filter_upwards [(ρ.contMDiff.continuous.isProperMap.prodMap
    isProperMap_id).tendsto_cocompact.eventually h] with p hp
  rw [Prod.map_fst, Prod.map_snd, id_eq] at hp
  rw [F.contactVelocity_reparam α hn]
  exact hP _ _ (hρ.derivWithin_projIcc_nonneg p.1) hp

/-- A monotone change of time preserves isotopies nonnegative at infinity. -/
theorem IsNonnegativeAtInfinity.reparam (h : F.IsNonnegativeAtInfinity α) (hn : 1 ≤ n)
    (ρ : C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)
    (hρ : Monotone ρ) : (F.reparam ρ h₀ h₁).IsNonnegativeAtInfinity α :=
  (isNonnegativeAtInfinity_iff _ α).2 <| eventually_contactVelocity_reparam (P := (0 ≤ ·))
    (fun _ _ ↦ mul_nonneg) ((F.isNonnegativeAtInfinity_iff α).1 h) hn ρ h₀ h₁ hρ

/-- A monotone change of time preserves isotopies nonpositive at infinity. -/
theorem IsNonpositiveAtInfinity.reparam (h : F.IsNonpositiveAtInfinity α) (hn : 1 ≤ n)
    (ρ : C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)
    (hρ : Monotone ρ) : (F.reparam ρ h₀ h₁).IsNonpositiveAtInfinity α :=
  (isNonpositiveAtInfinity_iff _ α).2 <| eventually_contactVelocity_reparam (P := (· ≤ 0))
    (fun _ _ ↦ mul_nonpos_of_nonneg_of_nonpos) ((F.isNonpositiveAtInfinity_iff α).1 h) hn ρ h₀ h₁ hρ

/-- A condition preserved by linear combinations with nonnegative coefficients, if it holds at
infinity for the contact velocities of two isotopies, does so for their concatenation. -/
private theorem eventually_contactVelocity_trans {k : C^n⟮K, N; I, M⟯} {G : SmoothIsotopy g k}
    {P : ℝ → Prop} (hP : ∀ a b v w : ℝ, 0 ≤ a → 0 ≤ b → P v → P w → P (a * v + b * w))
    (hF : ∀ᶠ p in cocompact (unitInterval × N), P (F.contactVelocity α p.1 p.2))
    (hG : ∀ᶠ p in cocompact (unitInterval × N), P (G.contactVelocity α p.1 p.2)) (hn : 1 ≤ n)
    (hn' : n ≤ ∞) :
    ∀ᶠ p in cocompact (unitInterval × N), P ((F.trans G hn').contactVelocity α p.1 p.2) := by
  have hl : Continuous fun t : unitInterval ↦ unitInterval.smoothTransition (4 * t) := by fun_prop
  have hr : Continuous fun t : unitInterval ↦ unitInterval.smoothTransition (4 * t - 3) := by
    fun_prop
  filter_upwards [(hl.isProperMap.prodMap isProperMap_id).tendsto_cocompact.eventually hF,
    (hr.isProperMap.prodMap isProperMap_id).tendsto_cocompact.eventually hG] with p hp hq
  rw [Prod.map_fst, Prod.map_snd, id_eq] at hp hq
  rw [F.contactVelocity_trans α G hn]
  have hd (r : ℝ) : 0 ≤ 4 * deriv Real.smoothTransition r :=
    mul_nonneg zero_le_four (Real.smoothTransition.deriv_nonneg r)
  exact hP _ _ _ _ (hd _) (hd _) hp hq

/-- Concatenation preserves isotopies nonnegative at infinity. It does not preserve positivity,
since the concatenation is stationary around the join. -/
theorem IsNonnegativeAtInfinity.trans {k : C^n⟮K, N; I, M⟯} {G : SmoothIsotopy g k}
    (hF : F.IsNonnegativeAtInfinity α) (hG : G.IsNonnegativeAtInfinity α) (hn : 1 ≤ n)
    (hn' : n ≤ ∞) : (F.trans G hn').IsNonnegativeAtInfinity α :=
  (isNonnegativeAtInfinity_iff _ α).2 <| eventually_contactVelocity_trans (P := (0 ≤ ·))
    (fun _ _ _ _ ha hb hv hw ↦ add_nonneg (mul_nonneg ha hv) (mul_nonneg hb hw))
    ((F.isNonnegativeAtInfinity_iff α).1 hF) ((G.isNonnegativeAtInfinity_iff α).1 hG) hn hn'

/-- Concatenation preserves isotopies nonpositive at infinity. It does not preserve negativity,
since the concatenation is stationary around the join. -/
theorem IsNonpositiveAtInfinity.trans {k : C^n⟮K, N; I, M⟯} {G : SmoothIsotopy g k}
    (hF : F.IsNonpositiveAtInfinity α) (hG : G.IsNonpositiveAtInfinity α) (hn : 1 ≤ n)
    (hn' : n ≤ ∞) : (F.trans G hn').IsNonpositiveAtInfinity α :=
  (isNonpositiveAtInfinity_iff _ α).2 <| eventually_contactVelocity_trans (P := (· ≤ 0))
    (fun _ _ _ _ ha hb hv hw ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hv)
      (mul_nonpos_of_nonneg_of_nonpos hb hw))
    ((F.isNonpositiveAtInfinity_iff α).1 hF) ((G.isNonpositiveAtInfinity_iff α).1 hG) hn hn'

end Sign

/-! ### Avoiding a subset of the ideal contact boundary -/

section Avoids

variable {n : ℕ∞ω} {f g : C^n⟮K, N; I, M⟯} {F : SmoothIsotopy f g}
  {Z : (x : M) → TangentSpace I x} {𝔣 𝔣' : Set (IdealContactBoundary Z)}

/-- An isotopy of submanifolds `L_t` **avoids** a subset `𝔣` of the ideal contact boundary, such as
a stop, when the boundary at infinity of `L_t` is disjoint from `𝔣` for every time `t`. -/
def AvoidsAtInfinity (F : SmoothIsotopy f g) (𝔣 : Set (IdealContactBoundary Z)) : Prop :=
  ∀ t : unitInterval, Disjoint (liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) 𝔣

theorem avoidsAtInfinity_iff : F.AvoidsAtInfinity 𝔣 ↔
    ∀ t : unitInterval, Disjoint (liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) 𝔣 :=
  Iff.rfl

/-- If a family `G` of maps parametrizes the boundaries at infinity of an isotopy, then the isotopy
avoids `𝔣` exactly when `G` takes no value in `𝔣`. -/
theorem avoidsAtInfinity_iff_forall_notMem {Λ : Type*}
    {G : unitInterval × Λ → IdealContactBoundary Z}
    (hG : ∀ t : unitInterval, range (fun y ↦ G (t, y)) =
      liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) :
    F.AvoidsAtInfinity 𝔣 ↔ ∀ p, G p ∉ 𝔣 := by
  simp only [avoidsAtInfinity_iff, ← hG, disjoint_left, forall_mem_range, Prod.forall]

/-- An isotopy avoiding a set avoids its subsets. -/
theorem AvoidsAtInfinity.mono (h : F.AvoidsAtInfinity 𝔣) (h𝔣 : 𝔣' ⊆ 𝔣) :
    F.AvoidsAtInfinity 𝔣' :=
  avoidsAtInfinity_iff.2 fun t ↦ (avoidsAtInfinity_iff.1 h t).mono_right h𝔣

/-- Every isotopy avoids the empty set. -/
@[simp]
theorem avoidsAtInfinity_empty : F.AvoidsAtInfinity (∅ : Set (IdealContactBoundary Z)) :=
  avoidsAtInfinity_iff.2 fun _ ↦ disjoint_empty _

/-- An isotopy avoids a union exactly when it avoids both sets. -/
@[simp]
theorem avoidsAtInfinity_union :
    F.AvoidsAtInfinity (𝔣 ∪ 𝔣') ↔ F.AvoidsAtInfinity 𝔣 ∧ F.AvoidsAtInfinity 𝔣' := by
  simp only [avoidsAtInfinity_iff, disjoint_union_right, forall_and]

/-- A constant isotopy avoids a set exactly when the boundary at infinity of its image does. -/
@[simp]
theorem _root_.ContMDiffMap.avoidsAtInfinity_smoothIsotopyRefl_iff
    (hf : Manifold.IsSmoothEmbedding K I n f) :
    (f.smoothIsotopyRefl hf).AvoidsAtInfinity 𝔣 ↔
      Disjoint (liouvilleBoundaryAtInfinity Z (range f)) 𝔣 := by
  simp only [avoidsAtInfinity_iff, ContMDiffMap.smoothIsotopyRefl_apply, forall_const]

/-- Reversing time preserves the boundaries at infinity which an isotopy passes through. -/
@[simp]
theorem avoidsAtInfinity_symm_iff : F.symm.AvoidsAtInfinity 𝔣 ↔ F.AvoidsAtInfinity 𝔣 := by
  simp only [avoidsAtInfinity_iff, symm_apply]
  exact (unitInterval.symm_bijective.surjective.forall (p := fun t ↦
    Disjoint (liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) 𝔣)).symm

/-- A change of time preserves isotopies avoiding a set. -/
theorem AvoidsAtInfinity.reparam (h : F.AvoidsAtInfinity 𝔣)
    (ρ : C^n⟮𝓡∂ 1, unitInterval; 𝓡∂ 1, unitInterval⟯) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) :
    (F.reparam ρ h₀ h₁).AvoidsAtInfinity 𝔣 := by
  simp only [avoidsAtInfinity_iff, reparam_apply]
  exact fun t ↦ avoidsAtInfinity_iff.1 h (ρ t)

/-- Concatenation preserves isotopies avoiding a set. -/
theorem AvoidsAtInfinity.trans {k : C^n⟮K, N; I, M⟯} {G : SmoothIsotopy g k}
    (hF : F.AvoidsAtInfinity 𝔣) (hG : G.AvoidsAtInfinity 𝔣) (hn : n ≤ ∞) :
    (F.trans G hn).AvoidsAtInfinity 𝔣 := by
  rw [avoidsAtInfinity_iff]
  intro t
  simp only [trans_apply]
  split_ifs
  exacts [avoidsAtInfinity_iff.1 hF _, avoidsAtInfinity_iff.1 hG _]

end Avoids

end SmoothIsotopy

end TauCeti
