/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
import TauCeti.Topology.KrullDimension.Basic

/-!
# Strata of maximal codimension in a strict normal crossings divisor

At a point where the codimension of a transverse stratum reaches the dimension of
the ambient local ring, the stratum cuts out the residue field; when it reaches the
dimension of the ambient scheme, every point of the stratum is closed. In particular any
two distinct components of a strict normal crossings divisor on a surface meet
with local intersection multiplicity one at closed points.
-/

public section

open IsLocalRing

namespace AlgebraicGeometry.Scheme.SNCData

universe u

variable {X : Scheme.{u}} {C : X.SNCData}

/-- Where a transverse stratum has codimension at least the dimension of the ambient
local ring, its ideal is the maximal ideal. -/
theorem IsTransverse.stalkIdeal_stratum_eq_maximalIdeal (hC : C.IsTransverse)
    {J : Finset C.ι} (hJ : J.Nonempty) {x : X} (hx : x ∈ (C.stratum J).support)
    (hdim : ringKrullDim (X.presheaf.stalk x) ≤ J.card) :
    (C.stratum J).stalkIdeal x = maximalIdeal (X.presheaf.stalk x) := by
  let I := (C.stratum J).stalkIdeal x
  have := hC.isRegularLocalRing_quotient hJ hx
  have hle : ringKrullDim (X.presheaf.stalk x ⧸ I) + J.card ≤ 0 + J.card := by
    rw [← hC.ringKrullDim_stalk hJ hx, zero_add]
    exact hdim
  have hd : ringKrullDim (X.presheaf.stalk x ⧸ I) = 0 :=
    le_antisymm (ENat.WithBot.add_le_add_natCast_right_iff.mp hle) ringKrullDim_nonneg_of_nontrivial
  have hm : maximalIdeal (X.presheaf.stalk x ⧸ I) = ⊥ :=
    (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal _).fg_of_isNoetherianRing).mp
      (by exact_mod_cast IsRegularLocalRing.spanFinrank_maximalIdeal.trans hd)
  exact eq_maximalIdeal (Ideal.Quotient.maximal_of_isField I (isField_iff_maximalIdeal_eq.mpr hm))

/-- Two distinct components of a transverse datum on a scheme of dimension at most two
cut out the residue field at each point where they meet. -/
theorem IsTransverse.stalkIdeal_sup_eq_maximalIdeal (hC : C.IsTransverse)
    (hdim : topologicalKrullDim X ≤ 2) {i j : C.ι} (hij : i ≠ j) {x : X}
    (hx : x ∈ (C.comp i ⊔ C.comp j).support) :
    (C.comp i).stalkIdeal x ⊔ (C.comp j).stalkIdeal x = maximalIdeal (X.presheaf.stalk x) := by
  classical
  have hpair : C.stratum {i, j} = C.comp i ⊔ C.comp j := by
    rw [stratum_def, Finset.iSup_insert, Finset.iSup_singleton]
  rw [← IdealSheafData.stalkIdeal_sup, ← hpair]
  apply hC.stalkIdeal_stratum_eq_maximalIdeal (Finset.insert_nonempty _ _) (hpair ▸ hx)
  rw [Finset.card_pair hij, Nat.cast_ofNat, ringKrullDim_stalk_eq_coheight]
  exact (TauCeti.coheight_le_topologicalKrullDim x).trans hdim

attribute [local instance] specializationOrder in
/-- A point of a transverse stratum whose codimension reaches the Krull dimension of the
ambient scheme is a closed point. -/
theorem IsTransverse.isClosed_singleton_of_mem_support_stratum (hC : C.IsTransverse)
    {J : Finset C.ι} (hdim : topologicalKrullDim X ≤ J.card) {x : X}
    (hx : x ∈ (C.stratum J).support) : IsClosed ({x} : Set X) := by
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure
  rcases eq_or_ne y x with rfl | hne
  · exact Set.mem_singleton _
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · have h1 := Specializes.one_le_topologicalKrullDim_of_ne
      (specializes_iff_mem_closure.mpr hy) hne.symm
    exact absurd (h1.trans hdim) (by simp)
  · have := hC.isRegularLocalRing_quotient hJ hx
    have hco : (J.card : WithBot ℕ∞) ≤ (Order.coheight x : WithBot ℕ∞) := by
      rw [← ringKrullDim_stalk_eq_coheight, hC.ringKrullDim_stalk hJ hx]
      exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial
    have hxt : Order.coheight x < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ J.card :=
        htop ▸ (TauCeti.coheight_le_topologicalKrullDim x).trans hdim
      exact absurd this (not_le.mpr (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)))
    have hlt : (Order.coheight x : WithBot ℕ∞) < (Order.coheight y : WithBot ℕ∞) :=
      WithBot.coe_lt_coe.mpr
        (Order.coheight_strictAnti (lt_of_le_of_ne (specializes_iff_mem_closure.mpr hy) hne) hxt)
    exact absurd
      ((hco.trans_lt hlt).trans_le ((TauCeti.coheight_le_topologicalKrullDim y).trans hdim))
      (lt_irrefl _)

/-- Every point where two distinct components of a transverse datum on a scheme of dimension at
most two meet is a closed point. -/
theorem IsTransverse.isClosed_singleton_of_mem_support_sup (hC : C.IsTransverse)
    (hdim : topologicalKrullDim X ≤ 2) {i j : C.ι} (hij : i ≠ j) {x : X}
    (hx : x ∈ (C.comp i ⊔ C.comp j).support) : IsClosed ({x} : Set X) := by
  classical
  have hpair : C.stratum {i, j} = C.comp i ⊔ C.comp j := by
    rw [stratum_def, Finset.iSup_insert, Finset.iSup_singleton]
  exact hC.isClosed_singleton_of_mem_support_stratum (by simpa [Finset.card_pair hij] using hdim)
    (hpair ▸ hx)

end AlgebraicGeometry.Scheme.SNCData
