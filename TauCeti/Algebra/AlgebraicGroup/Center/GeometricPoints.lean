/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.FiniteStability
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Vanishing
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Detecting centrality on geometric points

For a morphism from a finite-type affine scheme to a finite-type affine group, suppose
the target becomes reduced over an algebraically closed extension. If every point of the
source over this field maps into the abstract center, then each equation defining the
group-scheme center pulls back to a nilpotent function on the source.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w z

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

/-- Let a finite-type affine scheme map to a finite-type affine group. If the group is
reduced over an algebraically closed extension and all points of the source over that field
map into the abstract center, each function defining the center pulls back to a nilpotent. -/
theorem _root_.AlgHom.isNilpotent_map_of_mem_centerDefiningIdeal_of_forall_mem_center
    [IsAlgClosed K]
    {P : _root_.CommHopfAlgCat.{z} k} {Q : Type w} [CommRing Q] [Algebra k Q]
    [Algebra.FiniteType k P] [Algebra.FiniteType k Q] [IsReduced (K ⊗[k] P)]
    (f : P →ₐ[k] Q) (hc : ∀ p : Q →ₐ[k] K, toConv (p.comp f) ∈ Subgroup.center _)
    {x : P} (hx : x ∈ centerDefiningIdeal P) : IsNilpotent (f x) := by
  apply (forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := K) _).mp
  intro p
  let g := toConv (p.comp f)
  let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := P) (R := K)
  let PK := baseChange (K := K) P
  -- The carrier of the base-changed coordinate algebra is the tensor product over k.
  have : Algebra.FiniteType K PK := inferInstanceAs (Algebra.FiniteType K (K ⊗[k] P))
  let S := Subgroup.center (WithConv (PK →ₐ[K] K))
  have hg : g ∈ Subgroup.center _ := hc p
  have hge : e g ∈ S := MulEquivClass.apply_mem_center e hg
  -- The closure of the abstract center lies in the represented center of the reduced target.
  have hcentral := (HopfIdeal.isCentral_vanishingIdeal_iff S).mpr le_rfl
  have hJ := (centerDefiningIdeal_le_iff PK _).mpr hcentral
  have hxK : (1 ⊗ₜ[k] x) ∈ centerDefiningIdeal PK := by
    rw [← baseChangeHopfIdeal_centerDefiningIdeal]
    exact one_tmul_mem_baseChangeHopfIdeal hx
  have hz : (e g).ofConv (1 ⊗ₜ[k] x) = 0 :=
    (HopfIdeal.mem_vanishingIdeal S _).mp (hJ hxK) ⟨e g, hge⟩
  rw [AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul] at hz
  simpa only [g, WithConv.ofConv_toConv, _root_.AlgHom.comp_apply] using hz

end TauCeti.CommHopfAlgCat
