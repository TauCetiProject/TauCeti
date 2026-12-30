/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.ShortStrings
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Simple
import TauCeti.Algebra.DirectSum.Component
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.DividedPower

/-!
# Weight spaces of a simple module from the raising and lowering operators

Let `U_k` be the specialized integral form over a field `k`, at an arbitrary `q ∈ kˣ`, and let `M`
be a `U_k`-module with subspaces `M_μ` that satisfy the weight laws `SatisfiesWeightLaws`. For a
weight `μ` the lowering operators give a map `⊕ⱼ M_(μ+αⱼ) → M_μ`, `(xⱼ) ↦ ∑ⱼ Fⱼ xⱼ`, and the raising
operators a map `M_μ → ∏ᵢ M_(μ+αᵢ)`, `x ↦ (Eᵢ x)ᵢ`. The entries of the composite `C_μ` are
`Eᵢ Fⱼ = Fⱼ Eᵢ + δᵢⱼ [⟨μ + αⱼ, hᵢ⟩]_(qᵢ)` on `M_(μ+αⱼ)`.

Let `M` be a simple type-1 module, the direct sum of the `M_μ`, with a highest-weight vector of
weight `λ`, for instance `M = L(λ)`, and suppose that `M` has short strings (`HasShortStrings`). For
`μ ≠ λ` the first map is surjective and the second is injective. So `M_μ` is isomorphic to the image
of `C_μ`, and `dim M_μ = rank C_μ`. Neither `M` nor the set of simple roots needs to be finite.

Without short strings this fails: for `SL₂` and `q² = -1` the weight space of weight `-2` of
`L(2)` is a line, while the space of weight `0` is zero.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.loweringMap`: `(xⱼ) ↦ ∑ⱼ Fⱼ xⱼ`.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.raisingMap`: `x ↦ (Eᵢ x)ᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.raisingLoweringMap`: the composite `C_μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsHighestWeightVector.pieceEquivRange`: the isomorphism of
  `M_μ` with the image of `C_μ`.

## Main results

In the namespace `TauCeti.QuantizedEnvelopingAlgebra`:

* `SatisfiesWeightLaws.coe_raisingLoweringMap_lof_apply`: the entries of `C_μ`.
* `IsHighestWeightVector.loweringMap_surjective`: `(xⱼ) ↦ ∑ⱼ Fⱼ xⱼ` is surjective onto `M_μ` for
  `μ ≠ λ`, if a highest-weight vector of weight `λ` generates `M` and `Fᵢ^(n) = 0` on `M` for all
  `i` and all `n ≥ rᵢ`. Here `M` need not be simple.
* `IsHighestWeightVector.raisingMap_injective`: `x ↦ (Eᵢ x)ᵢ` is injective on `M_μ` for `μ ≠ λ`, if
  `M` is simple and `Eᵢ^(n) = 0` on `M_μ` for all `i` and all `n ≥ rᵢ`.
* `IsHighestWeightVector.finrank_piece`: `dim M_μ = rank C_μ` for `μ ≠ λ`, if `M` is simple and has
  short strings.
* `finrank_simpleModuleGrading_piece`: `dim L(λ)_μ = rank C_μ` for `μ ≠ λ`, if `L(λ)` has short
  strings.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial
open scoped DirectSum

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]

section Maps

variable {w : X → Submodule k M}

/-- The map `M_μ → ∏ᵢ M_(μ+αᵢ)`, `x ↦ (Eᵢ x)ᵢ`. -/
noncomputable def SatisfiesWeightLaws.raisingMap (h : SatisfiesWeightLaws D M w) (μ : X) :
    w μ →ₗ[k] Π i, w (μ + D.root i) :=
  LinearMap.pi fun i => (Algebra.lsmul k k M (specializedDividedE D k i 1)).restrict
    fun x hx => by simpa using h.dividedE_smul_mem hx i 1

/-- The component `i` of `raisingMap` is the action of `Eᵢ`. -/
@[simp]
theorem SatisfiesWeightLaws.coe_raisingMap_apply (h : SatisfiesWeightLaws D M w) {μ : X} (x : w μ)
    (i : ι) : (h.raisingMap μ x i : M) = specializedDividedE D k i 1 • (x : M) :=
  (rfl)

/-- The map `⊕ⱼ M_(μ+αⱼ) → M_μ`, `(xⱼ) ↦ ∑ⱼ Fⱼ xⱼ`. -/
noncomputable def SatisfiesWeightLaws.loweringMap (h : SatisfiesWeightLaws D M w) (μ : X) :
    (⨁ j, w (μ + D.root j)) →ₗ[k] w μ :=
  DirectSum.toModule k ι _ fun j =>
    (Algebra.lsmul k k M (specializedDividedF D k j 1)).restrict
      fun x hx => by simpa using h.dividedF_smul_mem hx j 1

/-- On the summand `j`, `loweringMap` is the action of `Fⱼ`. -/
@[simp]
theorem SatisfiesWeightLaws.coe_loweringMap_lof (h : SatisfiesWeightLaws D M w) {μ : X} (j : ι)
    (x : w (μ + D.root j)) :
    (h.loweringMap μ (DirectSum.lof k ι (fun j => w (μ + D.root j)) j x) : M) =
      specializedDividedF D k j 1 • (x : M) := by
  rw [loweringMap, DirectSum.toModule_lof]
  rfl

/-- The composite `C_μ : ⊕ⱼ M_(μ+αⱼ) → ∏ᵢ M_(μ+αᵢ)` of `loweringMap` and `raisingMap`. -/
noncomputable def SatisfiesWeightLaws.raisingLoweringMap (h : SatisfiesWeightLaws D M w) (μ : X) :
    (⨁ j, w (μ + D.root j)) →ₗ[k] Π i, w (μ + D.root i) :=
  h.raisingMap μ ∘ₗ h.loweringMap μ

/-- `C_μ` is `raisingMap` after `loweringMap`. -/
theorem SatisfiesWeightLaws.raisingLoweringMap_def (h : SatisfiesWeightLaws D M w) (μ : X) :
    h.raisingLoweringMap μ = h.raisingMap μ ∘ₗ h.loweringMap μ :=
  (rfl)

/-- `C_μ x` is the image under `raisingMap` of the image of `x` under `loweringMap`. -/
@[simp]
theorem SatisfiesWeightLaws.raisingLoweringMap_apply (h : SatisfiesWeightLaws D M w) {μ : X}
    (x : ⨁ j, w (μ + D.root j)) :
    h.raisingLoweringMap μ x = h.raisingMap μ (h.loweringMap μ x) :=
  (rfl)

/-- **The entries of `C_μ`**: on `M_(μ+αⱼ)`,
`Eᵢ Fⱼ = Fⱼ Eᵢ + δᵢⱼ [⟨μ + αⱼ, hᵢ⟩]_(qᵢ)`. -/
theorem SatisfiesWeightLaws.coe_raisingLoweringMap_lof_apply (h : SatisfiesWeightLaws D M w)
    {μ : X} (i j : ι) (x : w (μ + D.root j)) :
    (h.raisingLoweringMap μ (DirectSum.lof k ι (fun j => w (μ + D.root j)) j x) i : M) =
      specializedDividedF D k j 1 • specializedDividedE D k i 1 • (x : M) +
        if i = j then laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
          (laurentQuantumInteger (D.pairing (μ + D.root j) (D.coroot i))) • (x : M) else 0 := by
  rw [h.raisingLoweringMap_apply, h.coe_raisingMap_apply, h.coe_loweringMap_lof]
  split_ifs with hij
  · subst hij
    rw [h.dividedE_smul_dividedF_smul x.property]
    simp [Finset.sum_range_succ]
  · rw [add_zero, ← mul_smul, (commute_specializedDividedE_specializedDividedF hij 1 1).eq,
      mul_smul]

end Maps

variable [DecidableEq X] {G : InternalGrading k M X} {lam μ : X} {m : M}

/-- **The lowering operators reach every weight other than `λ`**: if a highest-weight vector of
weight `λ` generates `M` and the `Fᵢ^(n)` with `n ≥ rᵢ` act on `M` by `0`, then
`⊕ⱼ M_(μ+αⱼ) → M_μ` is surjective for `μ ≠ λ`. -/
theorem IsHighestWeightVector.loweringMap_surjective (hm : IsHighestWeightVector D G.piece lam m)
    (h : SatisfiesWeightLaws D M G.piece)
    (hgen : Submodule.span (IntegralFormBaseChange D k) {m} = ⊤)
    (hF : ∀ i (n : ℕ), stringBound D k i ≤ n → ∀ x : M, specializedDividedF D k i n • x = 0)
    (hμ : μ ≠ lam) : Function.Surjective (h.loweringMap μ) := by
  -- `M` is spanned by `m` and the images of the `Fⱼ`.
  let S : Submodule k M := k ∙ m ⊔
    ⨆ j, LinearMap.range (Algebra.lsmul k k M (specializedDividedF D k j 1))
  have hFS (j : ι) (x : M) : specializedDividedF D k j 1 • x ∈ S :=
    Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j ⟨x, rfl⟩)
  have hS (x : M) : x ∈ S := by
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp (hgen ▸ Submodule.mem_top : x ∈ _)
    refine hm.smul_mem_of_dividedF_smul_mem h
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self m)) (fun i r s hs => ?_) u
    rcases lt_or_ge ((r + 1 : ℕ) : ℕ∞) (stringBound D k i) with hr | hr
    · exact specializedDividedF_smul_mem_of_lt (fun s _ => hFS i s) hr hs
    · exact hF i _ hr s ▸ S.zero_mem
  -- The component of weight `μ` of each spanning vector is in the image.
  suffices hle : S ≤ ((LinearMap.range (h.loweringMap μ)).map (G.piece μ).subtype).comap
      (homogeneousComponent G.piece μ) by
    intro x
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hle (hS x)
    exact ⟨y, Subtype.ext (hy.trans (homogeneousComponent_apply_of_mem _ x.property))⟩
  refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_) (iSup_le fun j => ?_)
  · rw [Submodule.mem_comap, homogeneousComponent_apply_of_mem_ne _ hm.mem hμ.symm]
    exact zero_mem _
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_comap, Algebra.lsmul_apply]
  induction x using DirectSum.Decomposition.inductionOn G.piece with
  | zero => simp
  | @homogeneous ν x =>
    have hx : specializedDividedF D k j 1 • (x : M) ∈ G.piece (ν - D.root j) := by
      simpa using h.dividedF_smul_mem x.property j 1
    by_cases hν : ν - D.root j = μ
    · obtain rfl : ν = μ + D.root j := by rw [← hν, sub_add_cancel]
      rw [hν] at hx
      rw [homogeneousComponent_apply_of_mem _ hx]
      exact ⟨_, ⟨DirectSum.lof k ι (fun j => G.piece (μ + D.root j)) j x, rfl⟩,
        h.coe_loweringMap_lof j x⟩
    · rw [homogeneousComponent_apply_of_mem_ne _ hx hν]
      exact zero_mem _
  | add x y hx hy =>
    rw [smul_add, map_add]
    exact add_mem hx hy

variable [IsSimpleModule (IntegralFormBaseChange D k) M]

/-- **The raising operators separate the vectors of weight other than `λ`**: if `M` is simple with a
highest-weight vector of weight `λ`, `μ ≠ λ`, and the `Eᵢ^(n)` with `n ≥ rᵢ` act on `M_μ` by `0`,
then `M_μ → ∏ᵢ M_(μ+αᵢ)` is injective. -/
theorem IsHighestWeightVector.raisingMap_injective (hm : IsHighestWeightVector D G.piece lam m)
    (h : SatisfiesWeightLaws D M G.piece)
    (hE : ∀ i (n : ℕ), stringBound D k i ≤ n → ∀ x ∈ G.piece μ,
      specializedDividedE D k i n • x = 0)
    (hμ : μ ≠ lam) : Function.Injective (h.raisingMap μ) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => by_contra fun hx₀ => hμ ?_
  have hx₁ (i : ι) : specializedDividedE D k i 1 • (x : M) = 0 := by
    rw [← h.coe_raisingMap_apply, hx, Pi.zero_apply, ZeroMemClass.coe_zero]
  have hv : IsHighestWeightVector D G.piece μ (x : M) :=
    ⟨x.property, fun i r => (lt_or_ge _ _).elim
      (specializedDividedE_smul_eq_zero_of_lt (hx₁ i) r.succ_ne_zero) (hE i _ · x x.property),
      by simpa using hx₀⟩
  exact hv.weight_unique hm h hv.span_eq_top hm.span_eq_top

/-- **`M_μ` is the image of `C_μ`** for `μ ≠ λ`, if `M` is simple with a highest-weight vector of
weight `λ` and has short strings. The isomorphism is `x ↦ (Eᵢ x)ᵢ`. -/
noncomputable def IsHighestWeightVector.pieceEquivRange
    (hm : IsHighestWeightVector D G.piece lam m) (h : SatisfiesWeightLaws D M G.piece)
    (hM : HasShortStrings D k M) (hμ : μ ≠ lam) :
    G.piece μ ≃ₗ[k] LinearMap.range (h.raisingLoweringMap μ) :=
  (LinearEquiv.ofInjective _
    (hm.raisingMap_injective h (fun i _ hn x _ => hM.dividedE_smul i hn x) hμ)).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (hm.loweringMap_surjective h hm.span_eq_top (fun i _ => hM.dividedF_smul i) hμ))).symm)

/-- The isomorphism of `M_μ` with the image of `C_μ` is `raisingMap`. -/
@[simp]
theorem IsHighestWeightVector.coe_pieceEquivRange_apply
    (hm : IsHighestWeightVector D G.piece lam m) (h : SatisfiesWeightLaws D M G.piece)
    (hM : HasShortStrings D k M) (hμ : μ ≠ lam) (x : G.piece μ) :
    (hm.pieceEquivRange h hM hμ x : Π i, G.piece (μ + D.root i)) = h.raisingMap μ x :=
  (rfl)

/-- **`dim M_μ = rank C_μ`** for `μ ≠ λ`, if `M` is simple with a highest-weight vector of weight
`λ` and has short strings. -/
theorem IsHighestWeightVector.finrank_piece (hm : IsHighestWeightVector D G.piece lam m)
    (h : SatisfiesWeightLaws D M G.piece) (hM : HasShortStrings D k M) (hμ : μ ≠ lam) :
    Module.finrank k (G.piece μ) =
      Module.finrank k (LinearMap.range (h.raisingLoweringMap μ)) :=
  (hm.pieceEquivRange h hM hμ).finrank_eq

omit [IsSimpleModule (IntegralFormBaseChange D k) M] in
/-- **`dim L(λ)_μ = rank C_μ`** for `μ ≠ λ`, if `L(λ)` has short strings. For `λ` not dominant both
sides are zero. -/
theorem finrank_simpleModuleGrading_piece (hL : HasShortStrings D k (simpleModule D k lam))
    (hμ : μ ≠ lam) : Module.finrank k ((simpleModuleGrading D k lam).piece μ) =
      Module.finrank k (LinearMap.range
        ((satisfiesWeightLaws_simpleModule (D := D) (k := k)
          (lam := lam)).raisingLoweringMap μ)) := by
  by_cases hlam : D.IsDominant lam
  · have := isSimpleModule_simpleModule k hlam
    exact (isHighestWeightVector_simpleModuleHighestVector k hlam).finrank_piece
      satisfiesWeightLaws_simpleModule hL hμ
  · have := subsingleton_simpleModule_of_not_isDominant (k := k) hlam
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

end QuantizedEnvelopingAlgebra

end TauCeti
