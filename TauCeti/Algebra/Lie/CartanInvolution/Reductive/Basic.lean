/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.Reductive.Decomposition
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Logic.Equiv.Basic

/-!
# Reductive Cartan involutions

On a reductive Lie algebra `L = Z(L) ⊕ [L, L]`, the Killing form vanishes on the centre `Z(L)`, so
the Cartan-involution condition is imposed on the derived algebra `[L, L]`: a Lie algebra
automorphism `θ : L ≃ₗ⁅R⁆ L` is a **reductive Cartan involution**
(`LieEquiv.IsReductiveCartanInvolution`) when `θ` is involutive and its restriction
`θ.derivedSeriesCongr 1` to `[L, L]` is a Cartan involution.

Over any ordered field `K`, with no finite-dimensionality assumption on `L` itself, a
reductive Cartan involution forces `[L, L]` to be Killing, finite-dimensional, and semisimple,
forces `L` to be reductive (`HasCentralRadical K L`), and splits `L = Z(L) ⊕ [L, L]` (every
derivation of the finite-dimensional Killing algebra `[L, L]` is inner). Conversely, whenever
`L = Z(L) ⊕ [L, L]`, any involutive automorphism of `Z(L)` and any Cartan involution of `[L, L]`
extend uniquely via `LieEquiv.ofIsCompl` to a reductive Cartan involution of `L`.

## Main definitions

* `LieEquiv.IsReductiveCartanInvolution`: predicate stating that `θ` is involutive and its
  restriction to `derivedSeries K L 1` is a Cartan involution.

## Main results

* `LieEquiv.isReductiveCartanInvolution_ofIsCompl_iff`: an automorphism built from `(θZ, θD)` on
  `Z(L) ⊕ [L, L]` is a reductive Cartan involution iff `θZ` is involutive and `θD` is a Cartan
  involution.
* `LieEquiv.IsReductiveCartanInvolution.hasCentralRadical`,
  `LieEquiv.IsReductiveCartanInvolution.isCompl_center_derivedSeries`, and
  `LieEquiv.IsReductiveCartanInvolution.exists_center_add_derived_of_apply_eq_neg`: a reductive
  Cartan involution over an ordered field forces `L` to be reductive, splits `L = Z(L) ⊕ [L, L]`,
  and splits `-1`-eigenvectors as `z + d` with `z ∈ Z(L)` a `-1`-eigenvector and `d ∈ [L, L]`.
* `LieEquiv.IsCartanInvolution.isReductiveCartanInvolution` and
  `LieEquiv.IsReductiveCartanInvolution.isCartanInvolution_iff_center_eq_bot`: comparison with
  semisimple Cartan involutions.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VI, §2 and Chapter VII, §2.
-/

public section

open LieAlgebra

namespace LieEquiv

variable {K L L' : Type*} [Field K] [LinearOrder K]
  [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']

/-- A **reductive Cartan involution** of a Lie algebra `L`: an involutive Lie algebra automorphism
whose restriction to the derived ideal `[L, L]` is a Cartan involution. -/
def IsReductiveCartanInvolution (θ : L ≃ₗ⁅K⁆ L) : Prop :=
  Function.Involutive θ ∧ (θ.derivedSeriesCongr 1).IsCartanInvolution

/-- Unfolded characterization of a reductive Cartan involution. -/
theorem isReductiveCartanInvolution_iff (θ : L ≃ₗ⁅K⁆ L) :
    θ.IsReductiveCartanInvolution ↔
      Function.Involutive θ ∧ (θ.derivedSeriesCongr 1).IsCartanInvolution :=
  Iff.rfl

/-- Transport of `IsReductiveCartanInvolution` along an intertwining Lie equivalence. -/
theorem isReductiveCartanInvolution_iff_of_intertwine (e : L ≃ₗ⁅K⁆ L')
    {θ : L ≃ₗ⁅K⁆ L} {θ' : L' ≃ₗ⁅K⁆ L'} (h : ∀ x, θ' (e x) = e (θ x)) :
    θ'.IsReductiveCartanInvolution ↔ θ.IsReductiveCartanInvolution := by
  have hint : ∀ x : derivedSeries K L 1,
      θ'.derivedSeriesCongr 1 (e.derivedSeriesCongr 1 x) =
        e.derivedSeriesCongr 1 (θ.derivedSeriesCongr 1 x) :=
    fun x ↦ Subtype.ext (by simp [h])
  exact and_congr (e.toLinearEquiv.toEquiv.involutive_iff_of_intertwine h)
    (isCartanInvolution_iff_of_intertwine (e.derivedSeriesCongr 1) hint)

/-- Conjugating a Lie automorphism preserves the reductive Cartan-involution property. -/
theorem isReductiveCartanInvolution_conj (e : L ≃ₗ⁅K⁆ L') (θ : L ≃ₗ⁅K⁆ L) :
    (e.conj θ).IsReductiveCartanInvolution ↔ θ.IsReductiveCartanInvolution :=
  isReductiveCartanInvolution_iff_of_intertwine e fun x ↦ by simp

/-- On `L = Z(L) ⊕ [L, L]`, an automorphism built from `(θZ, θD)` is a reductive Cartan involution
if and only if `θZ` is involutive and `θD` is a Cartan involution. -/
theorem isReductiveCartanInvolution_ofIsCompl_iff (h : IsCompl (center K L) (derivedSeries K L 1))
    (θZ : center K L ≃ₗ⁅K⁆ center K L) (θD : derivedSeries K L 1 ≃ₗ⁅K⁆ derivedSeries K L 1) :
    (ofIsCompl h θZ θD).IsReductiveCartanInvolution ↔
      Function.Involutive θZ ∧ θD.IsCartanInvolution := by
  rw [IsReductiveCartanInvolution, involutive_ofIsCompl_iff, derivedSeriesCongr_ofIsCompl]
  exact ⟨fun ⟨⟨hZ, _⟩, hD⟩ ↦ ⟨hZ, hD⟩, fun ⟨hZ, hD⟩ ↦ ⟨⟨hZ, hD.involutive⟩, hD⟩⟩

namespace IsReductiveCartanInvolution

variable {θ : L ≃ₗ⁅K⁆ L}

/-- A reductive Cartan involution is involutive. -/
theorem involutive (hθ : θ.IsReductiveCartanInvolution) : Function.Involutive θ :=
  hθ.1

/-- The restriction of a reductive Cartan involution to `[L, L]` is a Cartan involution. -/
theorem isCartanInvolution_derivedSeries (hθ : θ.IsReductiveCartanInvolution) :
    (θ.derivedSeriesCongr 1).IsCartanInvolution :=
  hθ.2

/-- The derived algebra `[L, L]` has nondegenerate Killing form. -/
theorem isKilling_derivedSeries (hθ : θ.IsReductiveCartanInvolution) :
    LieAlgebra.IsKilling K (derivedSeries K L 1) :=
  hθ.2.isKilling

/-- The derived algebra `[L, L]` is finite-dimensional over `K`. -/
theorem finite_derivedSeries (hθ : θ.IsReductiveCartanInvolution) :
    Module.Finite K (derivedSeries K L 1) :=
  hθ.2.finiteDimensional

/-- The derived algebra `[L, L]` of a Lie algebra with a reductive Cartan involution is
semisimple. -/
theorem isSemisimple_derivedSeries (hθ : θ.IsReductiveCartanInvolution) :
    LieAlgebra.IsSemisimple K (derivedSeries K L 1) :=
  hθ.2.isSemisimple

/-- **Reductivity from a reductive Cartan involution.** A Lie algebra over an ordered field
admitting a reductive Cartan involution has central radical, with no finite-dimensionality
assumption on `L`. -/
theorem hasCentralRadical (hθ : θ.IsReductiveCartanInvolution) :
    LieAlgebra.HasCentralRadical K L := by
  have : LieAlgebra.IsSemisimple K (derivedSeries K L 1) := hθ.isSemisimple_derivedSeries
  exact TauCeti.hasCentralRadical_of_hasTrivialRadical_derivedSeries K L

/-- **Centre/derived splitting from a reductive Cartan involution.** A Lie algebra over an ordered
field admitting a reductive Cartan involution splits as `L = Z(L) ⊕ [L, L]`. -/
theorem isCompl_center_derivedSeries (hθ : θ.IsReductiveCartanInvolution) :
    IsCompl (center K L) (derivedSeries K L 1) :=
  have := hθ.isKilling_derivedSeries
  TauCeti.isCompl_center_derivedSeries_of_isKilling_derivedSeries K L

/-- An element `X` in the `-1`-eigenspace of a reductive Cartan involution `θ` splits as `z + d`
with `z ∈ Z(L)`, `d ∈ [L, L]`, and `θ z = -z`. -/
theorem exists_center_add_derived_of_apply_eq_neg (hθ : θ.IsReductiveCartanInvolution) {X : L}
    (hX : θ X = -X) :
    ∃ z ∈ center K L, ∃ d ∈ derivedSeries K L 1, X = z + d ∧ θ z = -z := by
  have hcompl := hθ.isCompl_center_derivedSeries
  have hmemSup : X ∈ (center K L).toSubmodule ⊔ (derivedSeries K L 1).toSubmodule := by
    rw [(LieSubmodule.isCompl_toSubmodule.mpr hcompl).sup_eq_top]
    trivial
  obtain ⟨z, hz, d, hd, hzd⟩ := Submodule.mem_sup.1 hmemSup
  have hθz_mem : θ z ∈ center K L := θ.apply_mem_center_iff.2 hz
  have hθd_mem : θ d ∈ derivedSeries K L 1 := (θ.apply_mem_derivedSeries_iff 1).2 hd
  have hθsum : θ z + θ d = -z + -d := by
    rw [← map_add, hzd, hX, ← hzd, neg_add]
  have hdiff : θ z - -z = -d - θ d :=
    eq_sub_of_add_eq (by rw [sub_neg_eq_add, add_right_comm, hθsum]; abel)
  have hmemZ : θ z - -z ∈ center K L := (center K L).sub_mem hθz_mem (neg_mem hz)
  have hmemD : θ z - -z ∈ derivedSeries K L 1 := by
    rw [hdiff]
    exact (derivedSeries K L 1).sub_mem (neg_mem hd) hθd_mem
  have hz_eq_neg : θ z = -z :=
    sub_eq_zero.1
      ((Submodule.disjoint_def.1 (LieSubmodule.disjoint_toSubmodule.mpr hcompl.disjoint))
        _ hmemZ hmemD)
  exact ⟨z, hz, d, hd, hzd.symm, hz_eq_neg⟩

end IsReductiveCartanInvolution

private theorem isCartanInvolution_derivedSeriesCongr_iff {θ : L ≃ₗ⁅K⁆ L}
    (htop : derivedSeries K L 1 = ⊤) :
    (θ.derivedSeriesCongr 1).IsCartanInvolution ↔ θ.IsCartanInvolution := by
  refine (isCartanInvolution_iff_of_intertwine (derivedSeriesTopEquiv htop) fun x ↦ ?_).symm
  rw [coe_derivedSeriesTopEquiv, coe_derivedSeriesTopEquiv, coe_derivedSeriesCongr]

/-- Every semisimple Cartan involution is in particular a reductive Cartan involution, since a
Killing Lie algebra over a field is perfect. -/
theorem IsCartanInvolution.isReductiveCartanInvolution {θ : L ≃ₗ⁅K⁆ L}
    (hθ : θ.IsCartanInvolution) : θ.IsReductiveCartanInvolution :=
  have : LieAlgebra.IsKilling K L := hθ.isKilling
  ⟨hθ.involutive,
    (isCartanInvolution_derivedSeriesCongr_iff
      (TauCeti.derivedSeries_one_eq_top_of_isKilling K L)).mpr hθ⟩

/-- A reductive Cartan involution is a (semisimple) Cartan involution if and only if the centre
vanishes. -/
theorem IsReductiveCartanInvolution.isCartanInvolution_iff_center_eq_bot {θ : L ≃ₗ⁅K⁆ L}
    (hθ : θ.IsReductiveCartanInvolution) :
    θ.IsCartanInvolution ↔ center K L = ⊥ := by
  constructor
  · intro h
    have := h.isSemisimple
    exact LieAlgebra.center_eq_bot K L
  · intro hZ
    have htop : derivedSeries K L 1 = ⊤ := by
      have hc := hθ.isCompl_center_derivedSeries
      rw [← hc.sup_eq_top, hZ, bot_sup_eq]
    exact (isCartanInvolution_derivedSeriesCongr_iff htop).mp hθ.2

end LieEquiv
