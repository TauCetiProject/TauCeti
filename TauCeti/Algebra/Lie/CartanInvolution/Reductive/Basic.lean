/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.Reductive.Decomposition
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.CenterProjection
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

* `LieEquiv.cartanP_derivedSeriesCongr`: the `-1`-eigenspace of the restriction of `θ` to a
  term of the derived series is the preimage of `𝔭`.
* `LieEquiv.cartanP_inf_center_sup_cartanP_inf_derivedSeries`: if `L = Z(L) ⊕ [L, L]`, then
  `𝔭 = (𝔭 ∩ Z(L)) + (𝔭 ∩ [L, L])` for every automorphism `θ` with `-1`-eigenspace `𝔭`.
* `LieEquiv.isReductiveCartanInvolution_ofIsCompl_iff`: an automorphism built from `(θZ, θD)` on
  `Z(L) ⊕ [L, L]` is a reductive Cartan involution iff `θZ` is involutive and `θD` is a Cartan
  involution.
* `LieEquiv.IsReductiveCartanInvolution.hasCentralRadical` and
  `LieEquiv.IsReductiveCartanInvolution.isCompl_center_derivedSeries`: a reductive Cartan
  involution over an ordered field forces `L` to be reductive and split as `Z(L) ⊕ [L, L]`.
* `LieEquiv.IsReductiveCartanInvolution.twistedKillingForm_apply_self_pos`: if `L` is
  finite-dimensional, the twisted Killing form is positive off the centre.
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

section CommRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L}

/-- The `-1`-eigenspace of the restriction of `θ` to the `k`-th term of the derived series is the
preimage of the `-1`-eigenspace `𝔭` of `θ`. -/
@[simp]
theorem cartanP_derivedSeriesCongr (θ : L ≃ₗ⁅R⁆ L) (k : ℕ) :
    (θ.derivedSeriesCongr k).cartanP =
      θ.cartanP.comap (derivedSeries R L k).toSubmodule.subtype := by
  ext y
  rw [Submodule.mem_comap, Submodule.subtype_apply]
  simp [mem_cartanP, Subtype.ext_iff]

/-- **`𝔭 = (𝔭 ∩ 𝔷(L)) + (𝔭 ∩ [L, L])`** when `L = 𝔷(L) ⊕ [L, L]`: the components of `x ∈ 𝔭` in
the centre and in the derived algebra are again in `𝔭`, since `θ` preserves both. -/
theorem cartanP_inf_center_sup_cartanP_inf_derivedSeries
    (hc : IsCompl (center R L) (derivedSeries R L 1)) :
    θ.cartanP ⊓ (center R L).toSubmodule ⊔ θ.cartanP ⊓ (derivedSeries R L 1).toSubmodule =
      θ.cartanP := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_
  -- Split `x` along the eigenspace decomposition `𝔭 ≃ 𝔭_{Z(L)} × 𝔭_{[L, L]}`.
  obtain ⟨⟨⟨z, hz⟩, ⟨d, hd⟩⟩, hp⟩ :=
    (θ.eigenspaceCenterDerivedEquiv hc (-1)).surjective ⟨x, θ.cartanP_eq_eigenspace ▸ hx⟩
  simp only [Subtype.ext_iff, coe_eigenspaceCenterDerivedEquiv_apply] at hp
  subst hp
  rw [Module.End.mem_eigenspace_iff] at hz hd
  exact Submodule.add_mem_sup
    ⟨mem_cartanP.mpr (by simpa [Subtype.ext_iff] using hz), z.property⟩
    ⟨mem_cartanP.mpr (by simpa [Subtype.ext_iff] using hd), d.property⟩

end CommRing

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

/-- **The twisted Killing form of a reductive Cartan involution is positive off the centre.** -/
theorem twistedKillingForm_apply_self_pos [IsStrictOrderedRing K] [FiniteDimensional K L]
    (hθ : θ.IsReductiveCartanInvolution) {x : L} (hx : x ∉ center K L) :
    0 < θ.twistedKillingForm x x := by
  have hc := hθ.isCompl_center_derivedSeries
  -- only the component `x - z` of `x` in `[L, L]` contributes to the Killing form
  set z := centerProjection hc x
  have hz : z ∈ center K L := centerProjection_apply_mem_center hc x
  let d : derivedSeries K L 1 := ⟨x - z, (centerProjection_apply_eq_zero_iff hc).1 (by simp [z])⟩
  have hd : d ≠ 0 := fun h ↦ hx (sub_eq_zero.1 (congrArg Subtype.val h) ▸ hz)
  have hzy (y : L) : killingForm K L z y = 0 := by
    rw [killingForm_apply_apply, TauCeti.LieAlgebra.ad_eq_zero_iff.2 hz, LinearMap.zero_comp,
      map_zero]
  have hκ : killingForm K L x (θ x) =
      killingForm K (derivedSeries K L 1) d (θ.derivedSeriesCongr 1 d) := by
    have h1 : killingForm K L x (θ z) = 0 := by
      rw [LieModule.traceForm_comm, ← killingForm_of_equiv_apply θ, hθ.involutive, hzy]
    -- a restricted bilinear form is evaluated in `L`, by definition
    have h2 (y : derivedSeries K L 1) : killingForm K (derivedSeries K L 1) d y =
        killingForm K L (x - z) y := by
      rw [LieIdeal.killingForm_eq]
      rfl
    simp only [h2, coe_derivedSeriesCongr, d, map_sub, LinearMap.sub_apply, h1, hzy, sub_zero]
  rw [twistedKillingForm_apply, hκ]
  exact neg_pos.2 (hθ.isCartanInvolution_derivedSeries.killingForm_apply_apply_neg hd)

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
