/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Bundle.Gauge
public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.Equivalence
public import TauCeti.Analysis.Sobolev.VectorD1p.Norm
import TauCeti.Analysis.PDE.YangMills.Rough.GaugeAction.Bounds
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.ChangeOfVariables
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Potentials of rough connections over open subsets

Let `D` be a rough connection on a rough bundle `P` on `X`, with local potentials `A i` on the
members `U i` of the cover. In a gauge `T` of `P` over an open set `W ⊆ X`, the connection has the
potential `A` on `W` with

`A = T i · A i` on every `U i ∩ W`.

Over `U a` this is the potential `A a`, in the gauge `T i = O a i`. Over `X` it is a global
potential. In dimension `d ≥ 3`, the potentials over `W` in two gauges differ by the gauge
transformation between them.

Two potentials `A₁` over `W₁` and `A₂` over `W₂` are patched as follows. On `W₁ ∩ W₂` we have
`A₁ = g · A₂`. Let `Φ` be a `C²` map of `W₂` into `W₁ ∩ W₂` with invertible derivative, which is the
identity on `V ∩ W₂` for an open `V ⊆ W₁`. Then `A₁` on `V` and `A₂' = (g ∘ Φ) · A₂` on `W₂` define
a potential over `V ∪ W₂`. As `Φ^*A₁ = (g ∘ Φ) · Φ^*A₂`, the critical norm
`‖A‖_{L^d} + ‖DA‖_{L^{d/2}}` (`TauCeti.eLpNormD1p`) of `A₂'` is bounded by those of `A₂`, `Φ^*A₂`
and `Φ^*A₁` (`TauCeti.CompactMatrixStructureGroup.IsGaugeTransformOn.eLpNormD1p_le`). No bound on
`g` is needed. This gives a bound for the patched potential.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsPotentialOn`: potentials over an open set,
  with `isPotentialOn_transition` for the members of the cover, the sheaf property
  `isPotentialOn_iSup_iff`, and the potentials of a restriction, `isPotentialOn_restrict_iff`.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.exists_isPotentialOn`: the potential in a given
  gauge exists; it is unique by
  `TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsPotentialOn.ae_eq`.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsPotentialOn.exists_ae_eq_mul`: two
  potentials over `W` differ by a gauge transformation.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.exists_isPotentialOn_iSup`: gluing.
* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsPotentialOn.exists_sup`: patching, with a
  bound.
* `TauCeti.CompactMatrixStructureGroup.RoughConnection.isEquivalent_ofPotential_iff_isPotentialOn`:
  the potentials over `X` are the global potentials.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3. There the gauge
  transformation is extended by smoothing it, not by a change of variables.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace ClosedSubgroup
open scoped ENNReal

namespace TauCeti.CompactMatrixStructureGroup

universe w w₁

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {X V W W₁ W₂ : Opens E}
  {μ : Measure E}

namespace ConnectionOn

variable {P : RoughBundle.{w} S.group X μ} {D : S.ConnectionOn P}
  {T T' T₁ T₂ : P.ι → E → Matrix n n ℂ} {A A' A₁ A₂ : E → E →L[ℝ] S.NormedLieAlgebra}

/-- `D.IsPotentialOn W T A` says that `A` is the **potential of the connection `D` over the open set
`W` in the gauge `T`**: `T` is a gauge of the bundle over `W`, and `A = T i · A i` on `U i ∩ W` for
every member `U i` of the cover, with the local potential `A i`. -/
structure IsPotentialOn (D : S.ConnectionOn P) (W : Opens E) (T : P.ι → E → Matrix n n ℂ)
    (A : E → E →L[ℝ] S.NormedLieAlgebra) : Prop where
  /-- `T` is a gauge over `W`. -/
  isGaugeOn : P.IsGaugeOn W T
  /-- `A = T i · A i` on `U i ∩ W`. -/
  isGaugeTransformOn (i : P.ι) :
    S.IsGaugeTransformOn (P.cover i ⊓ W) (T i) (D.potential i) A μ

/-- A potential over `W` restricts to every smaller open set. -/
theorem IsPotentialOn.mono (h : D.IsPotentialOn W T A) (hV : V ≤ W) : D.IsPotentialOn V T A :=
  ⟨h.isGaugeOn.mono hV, fun i => (h.isGaugeTransformOn i).mono (inf_le_inf_left _ hV)⟩

/-- **The local potentials are potentials over the members of the cover**, in the gauges given by
the transition maps. -/
theorem isPotentialOn_transition (D : S.ConnectionOn P) (a : P.ι) :
    D.IsPotentialOn (P.cover a) (P.transition a) (D.potential a) :=
  ⟨P.isGaugeOn_transition a, fun i =>
    inf_comm (P.cover a) (P.cover i) ▸ D.isGaugeTransformOn a i⟩

/-- **Potentials of a restriction.** The potentials over `W` of the restriction of `D` to `Y ⊆ X`
are the potentials of `D` over `Y ∩ W`. -/
theorem isPotentialOn_restrict_iff {Y : Opens E} (hY : Y ≤ X) :
    (D.restrict hY).IsPotentialOn W T A ↔ D.IsPotentialOn (Y ⊓ W) T A :=
  ⟨fun h => ⟨(RoughBundle.isGaugeOn_restrict_iff hY).1 h.isGaugeOn, fun i =>
      inf_assoc (P.cover i) Y W ▸ h.isGaugeTransformOn i⟩,
    fun h => ⟨(RoughBundle.isGaugeOn_restrict_iff hY).2 h.isGaugeOn, fun i =>
      (inf_assoc (P.cover i) Y W).symm ▸ h.isGaugeTransformOn i⟩⟩

/-- Being a potential over `W` only depends on the almost-everywhere classes of the gauge and of the
potential. -/
theorem IsPotentialOn.congr_ae [OpensMeasurableSpace E] (h : D.IsPotentialOn W T A)
    (hT : ∀ i, ∀ᵐ x ∂μ, x ∈ W → x ∈ P.cover i → T i x = T' i x)
    (hA : ∀ᵐ x ∂μ, x ∈ W → A x = A' x) : D.IsPotentialOn W T' A' := by
  refine ⟨h.isGaugeOn.congr_ae hT, fun i => (h.isGaugeTransformOn i).congr_ae ?_ .rfl ?_⟩
  · exact (ae_restrict_iff' (Opens.isOpen _).measurableSet).2
      ((hT i).mono fun x hx hxi => hx hxi.2 hxi.1)
  · exact (ae_restrict_iff' (Opens.isOpen _).measurableSet).2 (hA.mono fun x hx hxi => hx hxi.2)

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- **The sheaf property of potentials.** `A` is a potential in the gauge `T` over the union of a
family of open sets exactly when it is one over each of them. -/
theorem isPotentialOn_iSup_iff {κ : Type*} (V : κ → Opens E) :
    D.IsPotentialOn (⨆ k, V k) T A ↔ ∀ k, D.IsPotentialOn (V k) T A := by
  refine ⟨fun h k => h.mono (le_iSup V k), fun h =>
    ⟨(RoughBundle.isGaugeOn_iSup_iff V).2 fun k => (h k).isGaugeOn, fun i => ?_⟩⟩
  rw [inf_iSup_eq, isGaugeTransformOn_iSup_iff]
  exact fun k => (h k).isGaugeTransformOn i

/-- Every connection has a potential over the empty set. -/
@[simp]
theorem isPotentialOn_bot (D : S.ConnectionOn P) (T : P.ι → E → Matrix n n ℂ)
    (A : E → E →L[ℝ] S.NormedLieAlgebra) : D.IsPotentialOn ⊥ T A := by
  rw [← iSup_of_empty (fun k : Empty => (k.elim : Opens E)), isPotentialOn_iSup_iff]
  exact fun k => k.elim

/-- **The gauge determines the potential**, almost everywhere on `W ⊆ X`. -/
theorem IsPotentialOn.ae_eq (h : D.IsPotentialOn W T A) (h' : D.IsPotentialOn W T' A')
    (hW : W ≤ X) (hT : ∀ i, ∀ᵐ x ∂μ, x ∈ W → x ∈ P.cover i → T i x = T' i x) :
    ∀ᵐ x ∂μ, x ∈ W → A x = A' x := by
  rw [← P.iSup_cover] at hW
  have key : ∀ᵐ x ∂μ, x ∈ ⨆ i, P.cover i → x ∈ W → A x = A' x := by
    refine ae_mem_iSup_iff.2 fun i => ?_
    have := ((h.congr_ae hT (.of_forall fun _ _ => rfl)).isGaugeTransformOn i).ae_eq
      (h'.isGaugeTransformOn i)
    exact ((ae_restrict_iff' (Opens.isOpen _).measurableSet).1 this).mono
      fun x hx hi hW => hx ⟨hi, hW⟩
  exact key.mono fun x hx hxW => hx (hW hxW) hxW

/-- **Gluing of potentials.** Potentials over open subsets `V k` of `X`, in gauges which agree
almost everywhere on the overlaps, glue to a potential over the union of the `V k`. -/
theorem exists_isPotentialOn_iSup {κ : Type*} (V : κ → Opens E) (hV : ∀ k, V k ≤ X)
    {T : κ → P.ι → E → Matrix n n ℂ} {A : κ → E → E →L[ℝ] S.NormedLieAlgebra}
    (hT : ∀ k, D.IsPotentialOn (V k) (T k) (A k))
    (h : ∀ k l i, ∀ᵐ x ∂μ, x ∈ V k → x ∈ V l → x ∈ P.cover i → T k i x = T l i x) :
    ∃ T' A', D.IsPotentialOn (⨆ k, V k) T' A' ∧
      (∀ k i, ∀ᵐ x ∂μ, x ∈ V k → x ∈ P.cover i → T' i x = T k i x) ∧
      ∀ k, ∀ᵐ x ∂μ, x ∈ V k → A' x = A k x := by
  obtain ⟨T', -, hT'⟩ := RoughBundle.exists_isGaugeOn_iSup V (fun k => (hT k).isGaugeOn) h
  obtain ⟨A', hA'⟩ := exists_forall_ae_mem_eq (μ := μ) V A fun k l =>
    (((hT k).mono inf_le_left).ae_eq ((hT l).mono inf_le_right) (inf_le_left.trans (hV k))
      fun i => (h k l i).mono fun x hx hkl => hx hkl.1 hkl.2).mono fun x hx hk hl => hx ⟨hk, hl⟩
  exact ⟨T', A', (isPotentialOn_iSup_iff V).2 fun k => (hT k).congr_ae
    (fun i => (hT' k i).mono fun x hx hk hi => (hx hk hi).symm)
    ((hA' k).mono fun x hx hk => (hx hk).symm), hT', hA'⟩

/-- The case of two open subsets of `X` of
`TauCeti.CompactMatrixStructureGroup.ConnectionOn.exists_isPotentialOn_iSup`. -/
theorem exists_isPotentialOn_sup (h₁ : D.IsPotentialOn W₁ T₁ A₁) (h₂ : D.IsPotentialOn W₂ T₂ A₂)
    (hW₁ : W₁ ≤ X) (hW₂ : W₂ ≤ X)
    (h : ∀ i, ∀ᵐ x ∂μ, x ∈ W₁ → x ∈ W₂ → x ∈ P.cover i → T₁ i x = T₂ i x) :
    ∃ T A, D.IsPotentialOn (W₁ ⊔ W₂) T A ∧
      (∀ i, ∀ᵐ x ∂μ, x ∈ W₁ → x ∈ P.cover i → T i x = T₁ i x) ∧
      (∀ i, ∀ᵐ x ∂μ, x ∈ W₂ → x ∈ P.cover i → T i x = T₂ i x) ∧
      (∀ᵐ x ∂μ, x ∈ W₁ → A x = A₁ x) ∧ ∀ᵐ x ∂μ, x ∈ W₂ → A x = A₂ x := by
  obtain ⟨T, A, hT, hT₁, hA⟩ := exists_isPotentialOn_iSup (D := D) (fun b : Bool => cond b W₁ W₂)
    (Bool.forall_bool.2 ⟨hW₂, hW₁⟩) (T := fun b => cond b T₁ T₂) (A := fun b => cond b A₁ A₂)
    (Bool.forall_bool.2 ⟨h₂, h₁⟩) fun k l i => by
      cases k <;> cases l
      · exact .of_forall fun _ _ _ _ => rfl
      · exact (h i).mono fun x hx h₂ h₁ hi => (hx h₁ h₂ hi).symm
      · exact h i
      · exact .of_forall fun _ _ _ _ => rfl
  exact ⟨T, A, sup_eq_iSup W₁ W₂ ▸ hT, hT₁ true, hT₁ false, hA true, hA false⟩

/-! ### Gauge transformations -/

variable [μ.IsAddHaarMeasure]

/-- In dimension `d ≥ 3`, a potential over `W ⊆ X` is of class `W^{1,d/2}_loc(W)`. -/
theorem IsPotentialOn.isRoughPotential (h : D.IsPotentialOn W T A) (hd : 3 ≤ finrank ℝ E)
    (hW : W ≤ X) : S.IsRoughPotential W A μ := by
  -- By `RoughBundle.restrict_cover`, the cover of `P.restrict hW` consists of the `P.cover i ⊓ W`.
  have hcover : ⨆ i, P.cover i ⊓ W = W := (P.restrict hW).iSup_cover
  rw [← hcover, isRoughPotential_iff, memW1pLoc_iSup_iff]
  exact fun i => isRoughPotential_iff.1 <| (h.isGaugeTransformOn i).isRoughPotential
    (h.isGaugeOn.memWkpLoc i) hd ((D.isRoughPotential i).mono inf_le_left)

/-- **Every gauge has a potential**: in dimension `d ≥ 3`, a connection has a potential over `W ⊆ X`
in every gauge of its bundle over `W`. By `IsPotentialOn.ae_eq` it is unique almost everywhere. -/
theorem exists_isPotentialOn (D : S.ConnectionOn P) (hT : P.IsGaugeOn W T) (hW : W ≤ X)
    (hd : 3 ≤ finrank ℝ E) : ∃ A, D.IsPotentialOn W T A := by
  -- Over `W` the gauge is an isomorphism to the trivial bundle. Transport the connection along it.
  have hT' : (P.restrict hW).IsGaugeOn W T :=
    (RoughBundle.isGaugeOn_restrict_iff hW).2 (hT.mono inf_le_left)
  have hT₁ := RoughBundle.isIntertwiner_trivial_iff.{w, 0}.2 hT'
  obtain ⟨D', hD'⟩ := (D.restrict hW).exists_isTransport hT₁.toIsomorphism hd
  exact ⟨D'.potential PUnit.unit, hT, fun i =>
    (isTransport_toIsomorphism_iff.1 hD' i PUnit.unit).mono (le_inf le_rfl inf_le_right)⟩

/-- **Gauge transformations act on potentials.** In dimension `d ≥ 3`, if `A` is the potential over
`W` in the gauge `T`, and `g ∈ G^{2,d/2}_loc(X ∩ W)`, then `g · A` is the one in the gauge
`g * T i`. -/
theorem IsPotentialOn.mul_left (h : D.IsPotentialOn W T A) (hd : 3 ≤ finrank ℝ E)
    {g : E → Matrix n n ℂ} (hg : S.group.MemWkpLoc 2 (finrank ℝ E / 2) (X ⊓ W) g μ)
    (hA : S.IsGaugeTransformOn (X ⊓ W) g A A' μ) : D.IsPotentialOn W (fun i => g * T i) A' :=
  ⟨h.isGaugeOn.mul_left hd hg, fun i =>
    have hi : P.cover i ⊓ W ≤ X ⊓ W := inf_le_inf_right _ (P.cover_le i)
    (hA.mono hi).mul_of_finrank (h.isGaugeTransformOn i) (hg.mono hi) (h.isGaugeOn.memWkpLoc i) hd⟩

/-- **Two potentials over `W ⊆ X` differ by a gauge transformation**, in dimension `d ≥ 3`: there is
one `g ∈ G^{2,d/2}_loc(W)` with `T' i = g * T i` and `A' = g · A`. -/
theorem IsPotentialOn.exists_ae_eq_mul (h : D.IsPotentialOn W T A) (h' : D.IsPotentialOn W T' A')
    (hd : 3 ≤ finrank ℝ E) (hW : W ≤ X) :
    ∃ g, S.group.MemWkpLoc 2 (finrank ℝ E / 2) W g μ ∧ S.IsGaugeTransformOn W g A A' μ ∧
      ∀ i, ∀ᵐ x ∂μ, x ∈ W → x ∈ P.cover i → T' i x = g x * T i x := by
  obtain ⟨g, hg, hgT⟩ := h.isGaugeOn.exists_ae_eq_mul h'.isGaugeOn hd
  rw [inf_eq_right.2 hW] at hg
  refine ⟨g, hg, ?_, hgT⟩
  -- The potential `g · A` in the gauge `g * T i = T' i` is `A'`.
  obtain ⟨B, hB⟩ := exists_isGaugeTransformOn (MemWkpLoc.memWkpLoc_one_finrank one_le_two
    (by omega) hg) le_rfl A
  refine hB.congr_ae .rfl .rfl ((ae_restrict_iff' W.isOpen.measurableSet).2 ?_)
  exact (h.mul_left hd (hg.mono inf_le_right) (hB.mono inf_le_right)).ae_eq h' hW fun i =>
    (hgT i).mono fun x hx hxW hi =>
    (hx hxW hi).symm

/-! ### Patching -/

/-- **Patching two potentials, with a bound.** In dimension `d ≥ 3`, let `A₁` and `A₂` be potentials
of a rough connection over `W₁ ⊆ X` and `W₂ ⊆ X`, and let `V ⊆ W₁`. Suppose that some `C²` map `Φ`
of `W₂` into `W₁ ∩ W₂` with invertible derivative is the identity on `V ∩ W₂`. Then there is a
potential over `V ∪ W₂` which equals `A₁` on `V`. If the critical norms of `A₁` on `V`, and of `A₂`,
`Φ^*A₁` and `Φ^*A₂` on `W₂`, are at most `M`, then its critical norm is at most
`4 M + 4 κ M ^ 2`, where `κ` is the norm of the bracket of the Lie algebra. -/
theorem IsPotentialOn.exists_sup (h₁ : D.IsPotentialOn W₁ T₁ A₁) (h₂ : D.IsPotentialOn W₂ T₂ A₂)
    (hd : 3 ≤ finrank ℝ E) (hV : V ≤ W₁) (hW₁ : W₁ ≤ X) (hW₂ : W₂ ≤ X) {Φ : E → E}
    (hΦ : ContDiffOn ℝ 2 Φ W₂) (hdet : ∀ x ∈ W₂, (fderiv ℝ Φ x).det ≠ 0)
    (hmaps : MapsTo Φ W₂ (W₁ ⊓ W₂ : Opens E)) (hid : ∀ x ∈ V, x ∈ W₂ → Φ x = x) {M : ℝ≥0∞}
    (hA₁ : eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) V A₁ μ ≤ M)
    (hA₂ : eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) W₂ A₂ μ ≤ M)
    (hΦA₁ : eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) W₂
      (fun x => A₁ (Φ x) ∘L fderiv ℝ Φ x) μ ≤ M)
    (hΦA₂ : eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) W₂
      (fun x => A₂ (Φ x) ∘L fderiv ℝ Φ x) μ ≤ M) :
    ∃ T A, D.IsPotentialOn (V ⊔ W₂) T A ∧
      (∀ i, ∀ᵐ x ∂μ, x ∈ V → x ∈ P.cover i → T i x = T₁ i x) ∧
      (∀ᵐ x ∂μ, x ∈ V → A x = A₁ x) ∧
      eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) (V ⊔ W₂) A μ ≤
        4 * M + 4 * ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ * M ^ 2 := by
  have hp : (1 : ℝ≥0∞) ≤ finrank ℝ E / 2 := (ENNReal.one_lt_natCast_div_two_iff.2 hd).le
  have hq : (1 : ℝ≥0∞) ≤ finrank ℝ E := Nat.one_le_cast.2 (by omega)
  -- The gauge transformation `g` from `A₂` to `A₁` extends to `W₂` as `g ∘ Φ`.
  obtain ⟨g, hg, hgA, hgT⟩ := (h₂.mono inf_le_right).exists_ae_eq_mul (h₁.mono inf_le_left) hd
    (inf_le_left.trans hW₁)
  have hgΦ : S.group.MemWkpLoc 2 (finrank ℝ E / 2) W₂ (fun x => g (Φ x)) μ :=
    hg.comp_contDiffOn_diffeo (hΦ.of_le one_le_two) hΦ hdet hmaps
  obtain ⟨A₂', hA₂'⟩ := exists_isGaugeTransformOn (MemWkpLoc.memWkpLoc_one_finrank one_le_two
    (by omega) hgΦ) le_rfl A₂
  have hgΦA := hgA.comp_contDiffOn_diffeo (hΦ.of_le one_le_two) hdet hmaps
  -- The bound for `A₂' = (g ∘ Φ) · A₂`, by comparison with `Φ^*A₁ = (g ∘ Φ) · Φ^*A₂`.
  have hA₂'M : eLpNormD1p (finrank ℝ E) (finrank ℝ E / 2) W₂ A₂' μ ≤
      3 * M + 4 * ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ * M ^ 2 :=
    hA₂'.eLpNormD1p_le hgΦA hgΦ hd hA₂ hΦA₂ hΦA₁
  obtain ⟨T, A, hA, hT₁, -, hAA₁, hAA₂⟩ := exists_isPotentialOn_sup (h₁.mono hV)
    (h₂.mul_left hd (hgΦ.mono inf_le_right) (hA₂'.mono inf_le_right)) (hV.trans hW₁) hW₂ fun i => by
      filter_upwards [hgT i] with x hx hxV hxW hi
      rw [Pi.mul_apply, hid x hxV hxW]
      exact hx ⟨hV hxV, hxW⟩ hi
  refine ⟨T, A, hA, hT₁, hAA₁, (eLpNormD1p_sup_le hq hp).trans ?_⟩
  rw [eLpNormD1p_congr_ae ((ae_restrict_iff' V.isOpen.measurableSet).2 hAA₁),
    eLpNormD1p_congr_ae ((ae_restrict_iff' W₂.isOpen.measurableSet).2 hAA₂)]
  refine (add_le_add hA₁ hA₂'M).trans_eq ?_
  ring

end ConnectionOn

section Global

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] {D : RoughConnection.{w} S X μ}
  {A : E → E →L[ℝ] S.NormedLieAlgebra}

/-- A potential over `X` is a global potential: the connection is equivalent to the one it defines.
The converse, in dimension `d ≥ 3`, is part of
`TauCeti.CompactMatrixStructureGroup.RoughConnection.isEquivalent_ofPotential_iff_isPotentialOn`. -/
theorem ConnectionOn.IsPotentialOn.isEquivalent_ofPotential {T : D.bundle.ι → E → Matrix n n ℂ}
    (h : D.connection.IsPotentialOn X T A) (hA : S.IsRoughPotential X A μ) :
    D.IsEquivalent (RoughConnection.ofPotential.{w₁} hA) :=
  RoughConnection.isEquivalent_iff.2
    ⟨(RoughBundle.isIntertwiner_trivial_iff.2 h.isGaugeOn).toIsomorphism,
      ConnectionOn.isTransport_toIsomorphism_iff.2 fun i _ => h.isGaugeTransformOn i⟩

/-- **The potentials over `X` are the global potentials.** In dimension `d ≥ 3`, a rough connection
on `X` is equivalent to the one of the global potential `A` exactly when `A` is its potential over
`X` in some gauge. -/
theorem RoughConnection.isEquivalent_ofPotential_iff_isPotentialOn (hA : S.IsRoughPotential X A μ)
    (hd : 3 ≤ finrank ℝ E) :
    D.IsEquivalent (ofPotential.{w₁} hA) ↔ ∃ T, D.connection.IsPotentialOn X T A := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.isEquivalent_ofPotential hA⟩
  obtain ⟨T, hT, h⟩ := (isEquivalent_ofPotential_iff_exists hA hd).1 h
  exact ⟨T, hT, fun i => (h i).mono inf_le_left⟩

/-- If a member of the cover is all of `X`, its local potential is a global potential of the
connection. -/
theorem RoughConnection.isEquivalent_ofPotential_of_cover_eq (D : RoughConnection.{w} S X μ)
    {i : D.bundle.ι} (hi : D.bundle.cover i = X) :
    D.IsEquivalent (ofPotential.{w₁} (hi ▸ D.connection.isRoughPotential i)) :=
  (show D.connection.IsPotentialOn X _ _ from
    hi ▸ D.connection.isPotentialOn_transition i).isEquivalent_ofPotential _

end Global

end TauCeti.CompactMatrixStructureGroup
