/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Topology.Algebra.Group.Generation.CompactSubgroups
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.Order.Archimedean.Subgroup
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.PointTopology.Bounded
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean

/-!
# Compact elements of groups of multiplicative type over local fields

Let `E` be a nonarchimedean local field, `k` a commutative ring with a homomorphism to `E`, and
`T = Spec H` an affine group over `k` which becomes diagonalizable over a domain `L` over `k`. Let
`A` be a ring over `E` and `L` with a valuation `v` of rank at most one which extends the valuation
of `E`, for instance an algebraic closure of `E` or a completion of an extension of `E`. This file
shows that a point `t` of `T(E)` lies in a compact subgroup exactly when `v(χ(t)) = 1` for every
character `χ` of `T` over `L`, and that the group of all these points is compact. So `T(E)` has a
greatest compact subgroup. The extension may be ramified, and `T` need not be connected or smooth.

## Main results

* `TauCeti.MultiplicativeType.mem_generatedByCompactSubgroups_iff_forall_valuation_eq_one`: the
  criterion by the values of the characters.
* `TauCeti.MultiplicativeType.isCompact_generatedByCompactSubgroups`: the compact elements form a
  compact subgroup.
* `TauCeti.MultiplicativeType.isOpen_generatedByCompactSubgroups_of_splitsOver`: this subgroup is
  open if `L` is faithfully flat over `k` and the characters are finitely generated.
* `TauCeti.multiplicativeTypeCommHopfAlgProperty.isGreatest_generatedByCompactSubgroups`: for a
  group of multiplicative type over a subfield of `E`, this is the greatest compact subgroup.

## References

* J. Tits, *Reductive groups over local fields*, in: Automorphic forms, representations and
  `L`-functions, Proc. Sympos. Pure Math. 33 (1979), Part 1, §1.2.
-/

public section

open TensorProduct WithConv
open scoped TauCeti.PointTopology

namespace TauCeti

namespace MultiplicativeType

variable {k L H E A Γ₀ : Type*} [CommRing k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
  [CommRing H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra k E]
  [CommRing A] [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Algebra E A] [IsScalarTower k E A]
  [LinearOrderedCommGroupWithZero Γ₀]
  (hsplit : SplitsOver k L H) (v : Valuation A Γ₀)

/-- The valuation of the value of a character at a point of `T(E)`, as a homomorphism. -/
private noncomputable def valuationHom (χ : CharacterGroup k L H) :
    WithConv (H →ₐ[k] E) →* Γ₀ˣ :=
  (Units.map (v : A →* Γ₀)).comp <| (MonoidHom.eval (N := Aˣ) χ).comp <|
    (splitPointsMulEquiv A hsplit).toMonoidHom.comp <|
      AlgHom.mapValue (IsScalarTower.toAlgHom k E A)

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
private theorem val_valuationHom_apply (χ : CharacterGroup k L H) (t : WithConv (H →ₐ[k] E)) :
    (valuationHom hsplit v χ t : Γ₀) = v (splitPointsMulEquiv A hsplit
      (AlgHom.mapValue (IsScalarTower.toAlgHom k E A) t) χ) := by
  simp [valuationHom]

/-- The set of points at which all characters have values of valuation `1`, as a subgroup of
`T(E)`. -/
private noncomputable def valuationOneSubgroup : Subgroup (WithConv (H →ₐ[k] E)) :=
  ⨅ χ : CharacterGroup k L H, (valuationHom hsplit v χ).ker

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
private theorem mem_valuationOneSubgroup {t : WithConv (H →ₐ[k] E)} :
    t ∈ valuationOneSubgroup hsplit v ↔ ∀ χ : CharacterGroup k L H,
      v (splitPointsMulEquiv A hsplit
        (AlgHom.mapValue (IsScalarTower.toAlgHom k E A) t) χ) = 1 := by
  simp only [valuationOneSubgroup, Subgroup.mem_iInf, MonoidHom.mem_ker, Units.ext_iff,
    val_valuationHom_apply, Units.val_one]

variable [(ValuativeRel.valuation E).HasExtension v]

omit [NoZeroDivisors L] [Module.IsTorsionFree L (L ⊗[k] H)] in
/-- On a compact set of points of an affine group over `E`, the valuation of every function with
coefficients in `L` is bounded. -/
private theorem exists_forall_valuation_liftEquiv_le {C : Set (WithConv (H →ₐ[k] E))}
    (hC : IsCompact C) (z : L ⊗[k] H) :
    ∃ γ : Γ₀, ∀ t ∈ C, v (AlgHom.liftEquiv k L H A
      (AlgHom.mapValue (IsScalarTower.toAlgHom k E A) t).ofConv z) ≤ γ := by
  induction z with
  | tmul l f =>
    obtain ⟨d, -, hd⟩ := (hC.image
      (PointTopology.continuous_eval_ofConv (k := k) (R := E) f)).exists_ne_zero_forall_valuation_le
    refine ⟨v (algebraMap L A l) * v (algebraMap E A d), fun t ht ↦ ?_⟩
    have hle := (Valuation.HasExtension.val_map_le_iff (ValuativeRel.valuation E) v _ _).mpr
      (hd _ ⟨t, ht, rfl⟩)
    simpa [Algebra.smul_def] using mul_le_mul_right hle (v (algebraMap L A l))
  | add x y hx hy =>
    obtain ⟨γ, hγ⟩ := hx
    obtain ⟨δ, hδ⟩ := hy
    refine ⟨max γ δ, fun t ht ↦ ?_⟩
    rw [map_add]
    exact (v.map_add _ _).trans (max_le_max (hγ t ht) (hδ t ht))

variable [MulArchimedean Γ₀]

/-- Every compact subgroup of `T(E)` lies in the set of points at which all characters have values
of valuation `1`. -/
private theorem valuation_splitPointsMulEquiv_eq_one {C : Subgroup (WithConv (H →ₐ[k] E))}
    (hC : IsCompact (C : Set (WithConv (H →ₐ[k] E)))) {t : WithConv (H →ₐ[k] E)} (ht : t ∈ C)
    (χ : CharacterGroup k L H) :
    v (splitPointsMulEquiv A hsplit
      (AlgHom.mapValue (IsScalarTower.toAlgHom k E A) t) χ) = 1 := by
  obtain ⟨γ, hγ⟩ := exists_forall_valuation_liftEquiv_le (A := A) v hC χ.val
  have hle (s) (hs : s ∈ C) : (valuationHom hsplit v χ s : Γ₀) ≤ γ := by
    rw [val_valuationHom_apply, val_splitPointsMulEquiv_apply]
    exact hγ s hs
  have hγ0 : γ ≠ 0 := ((Units.zero_lt _).trans_le (hle 1 C.one_mem)).ne'
  -- The values of `χ` on `C` form a bounded subgroup of `Γ₀ˣ`.
  have hbot : C.map (valuationHom hsplit v χ) = ⊥ :=
    Subgroup.eq_bot_of_bddAbove ⟨Units.mk0 γ hγ0, by
      rintro _ ⟨s, hs, rfl⟩
      rw [← Units.val_le_val, Units.val_mk0]
      exact hle s hs⟩
  rw [← val_valuationHom_apply, (Subgroup.map_eq_bot_iff _).mp hbot ht, Units.val_one]

include hsplit in
/-- The points at which all characters have values of valuation at most `1` lie in a compact
subset of `T(E)`. -/
private theorem exists_isCompact_forall_mem :
    ∃ B : Set (WithConv (H →ₐ[k] E)), IsCompact B ∧ ∀ t, (∀ χ : CharacterGroup k L H,
      v (splitPointsMulEquiv A hsplit
        (AlgHom.mapValue (IsScalarTower.toAlgHom k E A) t) χ) ≤ 1) → t ∈ B := by
  obtain ⟨c, hc⟩ := Valuation.IsNontrivial.exists_one_lt (v := ValuativeRel.valuation E)
  have hvc : 1 < v (algebraMap E A c) := by
    simpa using (Valuation.HasExtension.val_map_lt_iff (ValuativeRel.valuation E) v 1 c).mpr
      (by simpa using hc)
  -- The values of every function are bounded, first in `A`, then in `E` by a power of `c`.
  have hbound (f : H) : ∃ n : ℕ, ∀ t : WithConv (H →ₐ[k] E), (∀ χ : CharacterGroup k L H,
      v (splitPointsMulEquiv A hsplit
        (AlgHom.mapValue (IsScalarTower.toAlgHom k E A) t) χ) ≤ 1) →
      ValuativeRel.valuation E (t.ofConv f) ≤ ValuativeRel.valuation E (c ^ n) := by
    obtain ⟨δ, hδ⟩ := exists_forall_valuation_apply_le hsplit v f
    obtain ⟨n, hn⟩ := MulArchimedean.arch δ hvc
    refine ⟨n, fun t ht ↦ ?_⟩
    rw [← Valuation.HasExtension.val_map_le_iff (ValuativeRel.valuation E) v, map_pow, map_pow]
    simpa using (hδ _ ht).trans hn
  choose n hn using hbound
  refine ⟨⋂ f : H, {t | ValuativeRel.valuation E (t.ofConv f) ≤ ValuativeRel.valuation E (c ^ n f)},
    ?_, fun t ht ↦ Set.mem_iInter.mpr fun f ↦ hn f t ht⟩
  refine (isClosed_iInter fun f ↦ (IsNonarchimedeanLocalField.isCompact_closedBall E
    (ValuativeRel.valuation E (c ^ n f))).isClosed.preimage
      (PointTopology.continuous_eval_ofConv f)).isCompact_withConv_of_forall_apply_mem (a := id)
    (by simp) (fun f ↦ IsNonarchimedeanLocalField.isCompact_closedBall E
      (ValuativeRel.valuation E (c ^ n f))) fun t ht f ↦ Set.mem_iInter.mp ht f

private theorem isCompact_valuationOneSubgroup :
    IsCompact ((valuationOneSubgroup hsplit v : Subgroup (WithConv (H →ₐ[k] E))) :
      Set (WithConv (H →ₐ[k] E))) := by
  obtain ⟨B, hB, hmem⟩ := exists_isCompact_forall_mem (E := E) hsplit v
  -- The closure is a compact subgroup, so all characters have values of valuation `1` on it.
  have hc : IsCompact ((valuationOneSubgroup (E := E) hsplit v).topologicalClosure :
      Set (WithConv (H →ₐ[k] E))) :=
    hB.closure_of_subset fun t ht ↦
      hmem t fun χ ↦ ((mem_valuationOneSubgroup hsplit v).mp ht χ).le
  convert hc using 2
  exact le_antisymm (Subgroup.le_topologicalClosure _) fun t ht ↦
    (mem_valuationOneSubgroup hsplit v).mpr (valuation_splitPointsMulEquiv_eq_one hsplit v hc ht)

/-- **Compact elements and characters.** A point `t` of `T(E)` belongs to a compact subgroup exactly
when every character of `T` over `L` takes a value of valuation `1` at `t`. -/
theorem mem_generatedByCompactSubgroups_iff_forall_valuation_eq_one {t : WithConv (H →ₐ[k] E)} :
    t ∈ generatedByCompactSubgroups (WithConv (H →ₐ[k] E)) ↔ ∀ χ : CharacterGroup k L H,
      v (splitPointsMulEquiv A hsplit
        (AlgHom.mapValue (IsScalarTower.toAlgHom k E A) t) χ) = 1 := by
  rw [← mem_valuationOneSubgroup]
  refine ⟨fun ht ↦ generatedByCompactSubgroups_le_iff.mpr (fun C hC s hs ↦ ?_) ht, fun ht ↦
    Subgroup.le_generatedByCompactSubgroups _ (isCompact_valuationOneSubgroup hsplit v) ht⟩
  exact (mem_valuationOneSubgroup hsplit v).mpr
    (valuation_splitPointsMulEquiv_eq_one hsplit v hC hs)

include hsplit v in
/-- **The compact elements of `T(E)` form a compact subgroup.** -/
theorem isCompact_generatedByCompactSubgroups :
    IsCompact (generatedByCompactSubgroups (WithConv (H →ₐ[k] E)) :
      Set (WithConv (H →ₐ[k] E))) := by
  convert isCompact_valuationOneSubgroup (E := E) hsplit v using 2
  ext t
  rw [mem_generatedByCompactSubgroups_iff_forall_valuation_eq_one hsplit v,
    mem_valuationOneSubgroup]

/-- **The compact elements of `T(E)` form an open subgroup** if `T` becomes diagonalizable over a
faithfully flat algebra `L` over `k` and its characters over `L` are finitely generated. -/
theorem isOpen_generatedByCompactSubgroups_of_splitsOver {k L H E : Type*} [CommRing k]
    [CommRing L] [Algebra k L] [Module.FaithfullyFlat k L] [CommRing H] [HopfAlgebra k H]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra k E]
    (hsplit : SplitsOver k L H) [Group.FG (CharacterGroup k L H)] :
    IsOpen (generatedByCompactSubgroups (WithConv (H →ₐ[k] E)) : Set (WithConv (H →ₐ[k] E))) :=
  have := hsplit.finiteType
  isOpen_generatedByCompactSubgroups

end MultiplicativeType

section Field

universe u

variable {k : Type u} [Field k] {T : FiniteTypeCommHopfAlgCat.{u, u} k} {E : Type*} [Field E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra k E]

/-- **The greatest compact subgroup.** If `T` is a group of multiplicative type over a subfield `k`
of a nonarchimedean local field `E`, for instance a torus, then `T(E)` has a greatest compact
subgroup, which consists of the elements of all compact subgroups. -/
theorem multiplicativeTypeCommHopfAlgProperty.isGreatest_generatedByCompactSubgroups
    (hT : multiplicativeTypeCommHopfAlgProperty k T) :
    IsGreatest {C : Subgroup (WithConv (T →ₐ[k] E)) | IsCompact (C : Set (WithConv (T →ₐ[k] E)))}
      (generatedByCompactSubgroups (WithConv (T →ₐ[k] E))) := by
  refine ⟨?_, fun C hC ↦ C.le_generatedByCompactSubgroups hC⟩
  let _ := algebraicExtensionNormedField E (AlgebraicClosure E)
  have := algebraicExtensionNormedField_isUltrametricDist E (AlgebraicClosure E)
  let _ := algebraicExtensionValuativeRel E (AlgebraicClosure E)
  have := algebraicExtension_valuativeExtension E (AlgebraicClosure E)
  -- The norm defines the valuative relation of `AlgebraicClosure E`, which extends that of `E`.
  have := Valuation.Compatible.ofValuation (NormedField.valuation (K := AlgebraicClosure E))
  have : (ValuativeRel.valuation E).HasExtension
      (NormedField.valuation (K := AlgebraicClosure E)) := ⟨ValuativeRel.isEquiv _ _⟩
  exact MultiplicativeType.isCompact_generatedByCompactSubgroups
    (hT.span_groupLike_eq_top_of_isSepClosed (AlgebraicClosure E))
    (NormedField.valuation (K := AlgebraicClosure E))

end Field

end TauCeti
