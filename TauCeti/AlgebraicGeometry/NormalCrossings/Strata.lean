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
the ambient local ring, the stratum cuts out the residue field. In particular any
two distinct components of a strict normal crossings divisor on a surface meet
with local intersection multiplicity one.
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

end AlgebraicGeometry.Scheme.SNCData
