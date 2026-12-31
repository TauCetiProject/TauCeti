/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Topology.Order.Interval.Basic

/-!
# Locally absolutely continuous functions of a real variable

A function `f` from `ℝ` to a metric space is *locally absolutely continuous* on a set `s` when it is
absolutely continuous on every compact interval contained in `s`. The set `s` is usually an
interval, of any kind; on a compact interval this is absolute continuity
(`TauCeti.locallyAbsolutelyContinuousOn_uIcc_iff`), and on an interval it is a local condition
(`TauCeti.LocallyAbsolutelyContinuousOn.of_forall_exists_mem_nhdsWithin`).

## Main definitions

* `TauCeti.LocallyAbsolutelyContinuousOn f s`: `f` is absolutely continuous on every compact
  interval contained in `s`.

## Main results

* `TauCeti.LocallyAbsolutelyContinuousOn.of_forall_exists_mem_nhdsWithin`: localization.
* `TauCeti.LocallyAbsolutelyContinuousOn.of_inter_Iic_of_inter_Ici`: concatenation.
* `TauCeti.LocallyAbsolutelyContinuousOn.ae_differentiableAt_of_mem`: a locally absolutely
  continuous curve in finite dimension is differentiable almost everywhere on an open set.
* `TauCeti.LocallyAbsolutelyContinuousOn.comp_monotoneOn`: composition with an increasing locally
  absolutely continuous function.
* `TauCeti.LocallyAbsolutelyContinuousOn.add`, `TauCeti.LocallyAbsolutelyContinuousOn.smul`,
  `TauCeti.LocallyAbsolutelyContinuousOn.const_smul`: sums and products.
* `ContDiffOn.locallyAbsolutelyContinuousOn_iteratedDeriv`: if `f` is `C^n` on an open set and its
  derivative of order `n` is locally absolutely continuous, then so are those of lower order.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {f g : ℝ → X} {φ : ℝ → ℝ} {s t : Set ℝ} {a b : ℝ}

/-- A function of a real variable is *locally absolutely continuous* on `s` if it is absolutely
continuous on every compact interval contained in `s`. -/
def LocallyAbsolutelyContinuousOn (f : ℝ → X) (s : Set ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, uIcc a b ⊆ s → AbsolutelyContinuousOnInterval f a b

/-- Unfolding of the definition of local absolute continuity. -/
theorem locallyAbsolutelyContinuousOn_iff :
    LocallyAbsolutelyContinuousOn f s ↔
      ∀ ⦃a b : ℝ⦄, uIcc a b ⊆ s → AbsolutelyContinuousOnInterval f a b :=
  Iff.rfl

/-- On a compact interval, local absolute continuity is absolute continuity. -/
@[simp]
theorem locallyAbsolutelyContinuousOn_uIcc_iff :
    LocallyAbsolutelyContinuousOn f (uIcc a b) ↔ AbsolutelyContinuousOnInterval f a b :=
  ⟨fun h ↦ h Subset.rfl, fun h _ _ hab ↦ h.mono hab⟩

/-- A function that is Lipschitz near every point of an interval is locally absolutely
continuous. -/
theorem _root_.LocallyLipschitzOn.locallyAbsolutelyContinuousOn (h : LocallyLipschitzOn s f) :
    LocallyAbsolutelyContinuousOn f s := fun a b hab ↦ by
  obtain ⟨K, hK⟩ := (h.mono hab).exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

namespace LocallyAbsolutelyContinuousOn

/-- Local absolute continuity passes to subsets. -/
theorem mono (h : LocallyAbsolutelyContinuousOn f s) (hts : t ⊆ s) :
    LocallyAbsolutelyContinuousOn f t := fun _ _ hab ↦ h (hab.trans hts)

/-- Local absolute continuity on `s` only depends on the values on `s`. -/
theorem congr (h : LocallyAbsolutelyContinuousOn f s) (hfg : EqOn f g s) :
    LocallyAbsolutelyContinuousOn g s := fun _ _ hab ↦ (h hab).congr (hfg.mono hab)

/-- A locally absolutely continuous function on `s` is absolutely continuous on every compact
interval contained in `s`. -/
theorem on_uIcc (h : LocallyAbsolutelyContinuousOn f s) (hab : uIcc a b ⊆ s) :
    AbsolutelyContinuousOnInterval f a b := h hab

/-- A locally absolutely continuous function on an interval is absolutely continuous between any two
points of it. -/
theorem absolutelyContinuousOnInterval (h : LocallyAbsolutelyContinuousOn f s)
    (hs : s.OrdConnected) (ha : a ∈ s) (hb : b ∈ s) : AbsolutelyContinuousOnInterval f a b :=
  h (hs.uIcc_subset ha hb)

/-- On an order-connected set it suffices to check pairs of endpoints in increasing order. -/
theorem _root_.Set.OrdConnected.locallyAbsolutelyContinuousOn_iff (hs : s.OrdConnected) :
    LocallyAbsolutelyContinuousOn f s ↔
      ∀ a ∈ s, ∀ b ∈ s, a ≤ b → AbsolutelyContinuousOnInterval f a b := by
  refine ⟨fun h _ ha _ hb _ ↦ h.absolutelyContinuousOnInterval hs ha hb, ?_⟩
  intro h a b hab
  have ha := hab left_mem_uIcc
  have hb := hab right_mem_uIcc
  rcases le_total a b with hle | hle
  · exact h a ha b hb hle
  · exact (h b hb a ha hle).symm

/-- On a right half-line it suffices to check that the smaller endpoint belongs to it. -/
theorem _root_.TauCeti.locallyAbsolutelyContinuousOn_Ioi_iff {c : ℝ} :
    LocallyAbsolutelyContinuousOn f (Ioi c) ↔
      ∀ a b : ℝ, c < a → a ≤ b → AbsolutelyContinuousOnInterval f a b := by
  rw [ordConnected_Ioi.locallyAbsolutelyContinuousOn_iff]
  exact ⟨fun h a b ha hab ↦ h a ha b (ha.trans_le hab) hab, fun h a ha b _ ↦ h a b ha⟩

/-- **Localization.** A function that is locally absolutely continuous on a neighbourhood within `s`
of every point of `s` is locally absolutely continuous on `s`. -/
theorem of_forall_exists_mem_nhdsWithin
    (h : ∀ x ∈ s, ∃ u ∈ 𝓝[s] x, LocallyAbsolutelyContinuousOn f u) :
    LocallyAbsolutelyContinuousOn f s := by
  intro a b hs
  wlog hab : a ≤ b generalizing a b
  · exact (this (uIcc_comm a b ▸ hs) (le_of_not_ge hab)).symm
  rw [uIcc_of_le hab] at hs
  -- Choose for each point of `[a, b]` an open set whose trace on `s` is a good neighbourhood.
  have h' : ∀ x : Icc a b, ∃ o : Set ℝ, IsOpen o ∧ x.val ∈ o ∧
      LocallyAbsolutelyContinuousOn f (o ∩ s) := fun x ↦ by
    obtain ⟨u, hu, hfu⟩ := h x (hs x.property)
    obtain ⟨o, ho, hxo, hou⟩ := mem_nhdsWithin.1 hu
    exact ⟨o, ho, hxo, hfu.mono hou⟩
  choose o ho hxo hfo using h'
  obtain ⟨p, hp0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun x ↦ Subtype.val ⁻¹' o x) (fun x ↦ (ho x).preimage continuous_subtypeVal)
    fun x _ ↦ mem_iUnion.2 ⟨x, hxo x⟩
  have key : ∀ n, AbsolutelyContinuousOnInterval f a (p n) := fun n ↦ by
    induction n with
    | zero => rw [hp0]
    | succ n ih =>
      refine ih.trans ?_
      obtain ⟨x, hx⟩ := hsub n
      refine hfo x fun r hr ↦ ?_
      rw [uIcc_of_le (Subtype.coe_le_coe.2 (hmono n.le_succ))] at hr
      have hrab : r ∈ Icc a b := ⟨(p n).property.1.trans hr.1, hr.2.trans (p (n + 1)).property.2⟩
      have hmem : (⟨r, hrab⟩ : Icc a b) ∈ Icc (p n) (p (n + 1)) :=
        ⟨Subtype.coe_le_coe.1 hr.1, Subtype.coe_le_coe.1 hr.2⟩
      exact ⟨hx hmem, hs hrab⟩
  exact hm m le_rfl ▸ key m

/-- **Concatenation.** A function that is locally absolutely continuous on the parts of `s` on
either side of a point `b` is locally absolutely continuous on `s`. -/
theorem of_inter_Iic_of_inter_Ici (hl : LocallyAbsolutelyContinuousOn f (s ∩ Iic b))
    (hr : LocallyAbsolutelyContinuousOn f (s ∩ Ici b)) : LocallyAbsolutelyContinuousOn f s := by
  intro p q hs
  wlog hpq : p ≤ q generalizing p q
  · exact (this (uIcc_comm p q ▸ hs) (le_of_not_ge hpq)).symm
  rw [uIcc_of_le hpq] at hs
  rcases le_total q b with hqb | hbq
  · refine hl ?_
    rw [uIcc_of_le hpq]
    exact fun x hx ↦ ⟨hs hx, hx.2.trans hqb⟩
  rcases le_total b p with hbp | hpb
  · refine hr ?_
    rw [uIcc_of_le hpq]
    exact fun x hx ↦ ⟨hs hx, hbp.trans hx.1⟩
  refine AbsolutelyContinuousOnInterval.trans (hl (a := p) (b := b) ?_) (hr ?_)
  · rw [uIcc_of_le hpb]
    exact fun x hx ↦ ⟨hs ⟨hx.1, hx.2.trans hbq⟩, hx.2⟩
  · rw [uIcc_of_le hbq]
    exact fun x hx ↦ ⟨hs ⟨hpb.trans hx.1, hx.2⟩, hx.1⟩

/-- A locally absolutely continuous function on an interval is continuous. -/
theorem continuousOn (h : LocallyAbsolutelyContinuousOn f s) (hs : s.OrdConnected) :
    ContinuousOn f s := by
  intro x hx
  -- A compact interval of `s` containing `x` is a neighbourhood of `x` within `s`.
  obtain ⟨c, d, hsub, -, hxcd, hnhds⟩ := hs.exists_Icc_mem_nhdsWithin hx hx
  have hcd : c ≤ d := hxcd.1.trans hxcd.2
  rw [← uIcc_of_le hcd] at hsub hxcd hnhds
  exact ((h hsub).continuousOn' x hxcd).mono_of_mem_nhdsWithin hnhds

/-- The composition of a locally absolutely continuous function with an increasing locally
absolutely continuous function is locally absolutely continuous. -/
theorem comp_monotoneOn (h : LocallyAbsolutelyContinuousOn f t)
    (hφ : LocallyAbsolutelyContinuousOn φ s) (hmono : MonotoneOn φ s) (hmaps : MapsTo φ s t) :
    LocallyAbsolutelyContinuousOn (f ∘ φ) s := fun a b hab ↦ by
  have hsub : uIcc (φ a) (φ b) ⊆ t :=
    (intermediate_value_uIcc (hφ hab).continuousOn).trans
      ((image_mono hab).trans hmaps.image_subset)
  exact (h hsub).comp_monotoneOn (hφ hab) (hmono.mono hab) (hmono.mono hab).mapsTo_uIcc

open MeasureTheory in
/-- A locally absolutely continuous curve in finite dimension is differentiable at almost
every point of its open domain. -/
theorem ae_differentiableAt_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {f : ℝ → E} {s : Set ℝ} (hac : LocallyAbsolutelyContinuousOn f s) (hs : IsOpen s) :
    ∀ᵐ x, x ∈ s → DifferentiableAt ℝ f x := by
  choose a b hx hsub using fun x : s =>
    mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds x.property)
  rw [← ae_restrict_iff' hs.measurableSet]
  refine ae_restrict_of_subset_iUnion_isOpen (t := fun x : s => Ioo (a x) (b x))
    (fun _ => isOpen_Ioo) (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, hx _⟩) ?_
  intro x
  have hbv : LocallyBoundedVariationOn f (Ioo (a x) (b x)) := by
    intro u v hu hv
    have huv := (hac.mono (hsub x)).absolutelyContinuousOnInterval ordConnected_Ioo hu hv
    exact huv.boundedVariationOn.mono (inter_subset_right.trans Icc_subset_uIcc)
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (hbv.ae_differentiableAt_of_mem isOpen_Ioo)

section Algebra

variable {F : Type*} [SeminormedAddCommGroup F] {u v : ℝ → F}

/-- The sum of two locally absolutely continuous functions is locally absolutely continuous. -/
theorem add (hu : LocallyAbsolutelyContinuousOn u s) (hv : LocallyAbsolutelyContinuousOn v s) :
    LocallyAbsolutelyContinuousOn (u + v) s := fun _ _ hab ↦ (hu hab).add (hv hab)

variable {M : Type*} [SeminormedRing M] [Module M F] [NormSMulClass M F]

/-- The product of a locally absolutely continuous scalar function and a locally absolutely
continuous function is locally absolutely continuous. -/
theorem smul {w : ℝ → M} (hw : LocallyAbsolutelyContinuousOn w s)
    (hu : LocallyAbsolutelyContinuousOn u s) : LocallyAbsolutelyContinuousOn (w • u) s :=
  fun _ _ hab ↦ (hw hab).smul (hu hab)

/-- A constant multiple of a locally absolutely continuous function is locally absolutely
continuous. -/
theorem const_smul (c : M) (hu : LocallyAbsolutelyContinuousOn u s) :
    LocallyAbsolutelyContinuousOn (c • u) s := fun _ _ hab ↦ (hu hab).const_smul c

end Algebra

end LocallyAbsolutelyContinuousOn

section ContDiffOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {s : Set ℝ}

/-- A `C¹` function on a set is locally absolutely continuous on it. -/
theorem _root_.ContDiffOn.locallyAbsolutelyContinuousOn (hf : ContDiffOn ℝ 1 f s) :
    LocallyAbsolutelyContinuousOn f s :=
  fun _ _ hab ↦ (hf.mono hab).absolutelyContinuousOnInterval

/-- If `f` is `C^n` on an open set and its derivative of order `n` is locally absolutely continuous
there, then so are its derivatives of lower order. -/
theorem _root_.ContDiffOn.locallyAbsolutelyContinuousOn_iteratedDeriv {n k : ℕ}
    (hf : ContDiffOn ℝ n f s) (hs : IsOpen s)
    (hac : LocallyAbsolutelyContinuousOn (iteratedDeriv n f) s) (hk : k ≤ n) :
    LocallyAbsolutelyContinuousOn (iteratedDeriv k f) s := by
  obtain rfl | hk := hk.eq_or_lt
  · exact hac
  · have hk' : ((1 + k : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast (by omega : 1 + k ≤ n)
    exact ((hf.of_le hk').iteratedDeriv_of_isOpen (m := 1) hs).locallyAbsolutelyContinuousOn

end ContDiffOn

end TauCeti
