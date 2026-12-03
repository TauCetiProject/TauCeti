/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Leaf

/-!
# Leafwise paths of a foliation

A leafwise path of a foliation `F` is a single curve `γ : ℝ → M`, `C¹` on `[0, 1]`, whose velocity
within `[0, 1]` lies in the tangent space of `F` at every parameter of `[0, 1]`. These are the
curves of `TauCeti.Foliation.JoinedByTangentCurve`, which only records that such a curve exists
between two points. Holonomy is a property of the path itself, not of its ends: the holonomy germ
of a leafwise path is read off from the family of leafwise paths that slide it along the leaves
from one transversal to another, so leafwise paths are named here as a predicate on curves.

A leafwise path stays in one leaf. Constant paths are leafwise, the reverse `t ↦ γ (1 - t)` of a
leafwise path is leafwise, and in the foliation of a normed space by the translates of a subspace
`S`, the straight line `t ↦ x + t • v` is leafwise exactly when its direction `v` lies in `S`.

## Main definitions

* `TauCeti.Foliation.IsLeafwisePath F γ`: the curve `γ` is `C¹` on `[0, 1]` and tangent to `F`
  there.

## Main results

* `TauCeti.Foliation.joinedByTangentCurve_iff_exists_isLeafwisePath`: two points are joined by a
  tangent curve exactly when a leafwise path runs from one to the other.
* `TauCeti.Foliation.IsLeafwisePath.sameLeaf`: the points of a leafwise path on `[0, 1]` lie on one
  leaf.
* `TauCeti.Foliation.isLeafwisePath_const` and `TauCeti.Foliation.IsLeafwisePath.reverse`: constant
  paths and reversed leafwise paths are leafwise.
* `TauCeti.Foliation.isLeafwisePath_ofSubmodule_add_smul_iff`: a straight line is leafwise for the
  foliation by the translates of `S` exactly when its direction lies in `S`.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter II, §8.α, p. 123.
* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2;
  arXiv:math/0504095v2, p. 8.
-/

public section

noncomputable section

open Set
open TauCeti.Manifold
open scoped Manifold ContDiff

namespace TauCeti

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  (F : Foliation I n M k)

/-- A leafwise path of the foliation `F`: a curve `γ`, `C¹` on `[0, 1]`, whose velocity within
`[0, 1]` lies in the tangent space of `F` at every parameter of `[0, 1]`. Its values outside
`[0, 1]` play no role. -/
def IsLeafwisePath (γ : ℝ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin I γ (Icc 0 1) t ∈ F.distribution (γ t)

variable {F} {γ : ℝ → M} {x y : M}

/-- A curve is a leafwise path of `F` exactly when it is `C¹` on `[0, 1]` with velocity within
`[0, 1]` in the tangent space of `F` throughout. -/
theorem isLeafwisePath_iff : F.IsLeafwisePath γ ↔
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin I γ (Icc 0 1) t ∈ F.distribution (γ t) :=
  Iff.rfl

/-- A leafwise path is `C¹` on `[0, 1]`. -/
theorem IsLeafwisePath.contMDiffOn (hγ : F.IsLeafwisePath γ) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
  hγ.1

/-- A leafwise path is continuous on `[0, 1]`. -/
theorem IsLeafwisePath.continuousOn (hγ : F.IsLeafwisePath γ) : ContinuousOn γ (Icc 0 1) :=
  hγ.1.continuousOn

/-- The velocity of a leafwise path within `[0, 1]` is tangent to `F`. -/
theorem IsLeafwisePath.curveVelocityWithin_mem (hγ : F.IsLeafwisePath γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : curveVelocityWithin I γ (Icc 0 1) t ∈ F.distribution (γ t) :=
  hγ.2 t ht

/-- Two points are joined by a curve tangent to `F` exactly when a leafwise path of `F` runs from
one to the other. -/
theorem joinedByTangentCurve_iff_exists_isLeafwisePath :
    F.JoinedByTangentCurve x y ↔ ∃ γ : ℝ → M, F.IsLeafwisePath γ ∧ γ 0 = x ∧ γ 1 = y := by
  rw [joinedByTangentCurve_iff]
  exact ⟨fun ⟨γ, h₁, h₂, h₀, h₁'⟩ ↦ ⟨γ, ⟨h₁, h₂⟩, h₀, h₁'⟩,
    fun ⟨γ, ⟨h₁, h₂⟩, h₀, h₁'⟩ ↦ ⟨γ, h₁, h₂, h₀, h₁'⟩⟩

/-- A leafwise path joins its ends by a curve tangent to `F`. -/
theorem IsLeafwisePath.joinedByTangentCurve (hγ : F.IsLeafwisePath γ) :
    F.JoinedByTangentCurve (γ 0) (γ 1) :=
  joinedByTangentCurve_iff_exists_isLeafwisePath.2 ⟨γ, hγ, rfl, rfl⟩

/-- Any two points of a leafwise path on `[0, 1]` lie on the same leaf. -/
theorem IsLeafwisePath.sameLeaf (hγ : F.IsLeafwisePath γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : F.SameLeaf (γ s) (γ t) :=
  sameLeaf_of_contMDiffOn_of_tangent hγ.1 hγ.2 hs ht

/-- A leafwise path on `[0, 1]` lies in the leaf through its starting point. -/
theorem IsLeafwisePath.mapsTo_leaf (hγ : F.IsLeafwisePath γ) :
    MapsTo γ (Icc 0 1) (F.leaf (γ 0)) :=
  fun _ ht ↦ mem_leaf.2 (hγ.sameLeaf (left_mem_Icc.2 zero_le_one) ht)

/-- Leafwise paths depend only on their values on `[0, 1]`. -/
theorem IsLeafwisePath.congr (hγ : F.IsLeafwisePath γ) {γ' : ℝ → M}
    (hγγ' : EqOn γ' γ (Icc 0 1)) : F.IsLeafwisePath γ' := by
  refine ⟨hγ.1.congr hγγ', fun t ht ↦ ?_⟩
  have hv : curveVelocityWithin I γ' (Icc 0 1) t = curveVelocityWithin I γ (Icc 0 1) t := by
    rw [curveVelocityWithin_apply, curveVelocityWithin_apply,
      mfderivWithin_congr hγγ' (hγγ' ht)]
    -- Both velocities live in the tangent space at `γ' t = γ t`.
    rfl
  rw [hv, hγγ' ht]
  exact hγ.2 t ht

variable (F) in
/-- A constant path is leafwise. -/
theorem isLeafwisePath_const (x : M) : F.IsLeafwisePath fun _ : ℝ ↦ x := by
  refine ⟨contMDiffOn_const, fun t _ ↦ ?_⟩
  rw [curveVelocityWithin_apply, mfderivWithin_const]
  exact zero_mem _

/-- The reverse `t ↦ γ (1 - t)` of a leafwise path is leafwise. -/
theorem IsLeafwisePath.reverse (hγ : F.IsLeafwisePath γ) :
    F.IsLeafwisePath fun t ↦ γ (1 - t) := by
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht ↦
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  refine ⟨hγ.1.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmaps,
    fun t ht ↦ ?_⟩
  have hderiv : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Icc 0 1) t :=
    ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
  have hv := curveVelocityWithin_comp (γ := γ) hderiv hmaps
    ((hγ.1.mdifferentiableOn one_ne_zero) _ (hmaps ht)) (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [Function.comp_def] at hv
  rw [hv]
  exact Submodule.smul_mem _ _ (hγ.2 _ (hmaps ht))

/-- Reversing a leafwise path twice gives back the path. -/
theorem isLeafwisePath_reverse_iff : F.IsLeafwisePath (fun t ↦ γ (1 - t)) ↔ F.IsLeafwisePath γ :=
  ⟨fun h ↦ by simpa using h.reverse, IsLeafwisePath.reverse⟩

section ofSubmodule

variable (S : Submodule ℝ E) [FiniteDimensional ℝ S] (hn : 1 ≤ n)

/-- For the foliation of `E` by the translates of `S`, the straight line `t ↦ x + t • v` is a
leafwise path exactly when its direction `v` lies in `S`. -/
@[simp]
theorem isLeafwisePath_ofSubmodule_add_smul_iff (x v : E) :
    (ofSubmodule S hn).IsLeafwisePath (fun t : ℝ ↦ x + t • v) ↔ v ∈ S := by
  have hv : ∀ t ∈ Icc (0 : ℝ) 1,
      curveVelocityWithin 𝓘(ℝ, E) (fun t : ℝ ↦ x + t • v) (Icc 0 1) t = v := fun t ht ↦ by
    rw [curveVelocityWithin_eq_derivWithin]
    exact (((hasDerivAt_id t).smul_const v).const_add x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht) |>.trans (one_smul ℝ v)
  constructor
  · intro h
    have h0 := h.curveVelocityWithin_mem (left_mem_Icc.2 zero_le_one)
    rw [hv 0 (left_mem_Icc.2 zero_le_one), ofSubmodule_distribution] at h0
    -- The tangent space of the model `𝓘(ℝ, E)` is `E` by definition.
    exact h0
  · intro h
    refine ⟨(contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn,
      fun t ht ↦ ?_⟩
    rw [hv t ht, ofSubmodule_distribution]
    -- The tangent space of the model `𝓘(ℝ, E)` is `E` by definition.
    exact h

end ofSubmodule

end Foliation

end TauCeti
