/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Split
import Mathlib.Algebra.Lie.Weights.Killing
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.Algebra.Module.Submodule.AddSubMem

/-!
# The maximally split Cartan subalgebra `𝔞 ⊕ 𝔱`

Let `θ` be a Cartan involution of a real Lie algebra `L` over an ordered field, with fixed
subalgebra `𝔨` and `-1`-eigenspace `𝔭`, and let `𝔞` be a maximal abelian subspace of `𝔭`
(`LieEquiv.IsMaximalAbelianInP`), with centralizer `𝔤_0 = 𝔪 ⊕ 𝔞`, where `𝔪 = 𝔤_0 ∩ 𝔨`. Let `𝔱` be
a maximal abelian subspace of `𝔪` (`LieEquiv.IsMaximalAbelianInM`, the case `S = 𝔪` of
`Submodule.IsMaximalAbelianIn`). This file proves that
`𝔥 = 𝔞 ⊕ 𝔱` is a `θ`-stable Cartan subalgebra of `L`, the *maximally split* Cartan subalgebra
attached to `𝔞` (Knapp, Ch. VI §§5–6), with `𝔥 ∩ 𝔭 = 𝔞`, `𝔥 ∩ 𝔨 = 𝔱` and
`dim 𝔥 = dim 𝔞 + dim 𝔱`.

The proof shows that `𝔥` is its own zero root space
(`LieAlgebra.zeroRootSubalgebra_eq_iff_is_cartan`).
Every `ad H`, `H ∈ 𝔞`, is self-adjoint and every `ad T`, `T ∈ 𝔱`, is skew-adjoint for the inner
product `B_θ`, so a vector killed by a power of such an operator is killed by it
(`LieEquiv.IsCartanInvolution.lie_eq_zero_of_pow_of_mem_cartanP`,
`LieEquiv.IsCartanInvolution.lie_eq_zero_of_pow_of_mem_fixedSubalgebra`). Hence a vector `x` in
the zero root space of `𝔥` commutes with `𝔞` and with `𝔱`. Writing `x = m + a` with `m ∈ 𝔪`,
`a ∈ 𝔞`, the component `m` commutes with `𝔱`, so `m ∈ 𝔱` by maximality, and `x ∈ 𝔥`.

In particular `𝔥 = 𝔞` exactly when `𝔪 = 0`, which together with
`LieEquiv.IsMaximalAbelianInP.isCartanSubalgebra_iff` describes the split case.

Conversely, every Cartan subalgebra `𝔥` containing `𝔞` is of this form, with `𝔱 = 𝔥 ∩ 𝔨`. The same
self-adjointness shows that `𝔥` lies in `𝔤_0 = 𝔪 ⊕ 𝔞`, so it is `θ`-stable. It is abelian, as a
Cartan subalgebra of a Lie algebra with nondegenerate Killing form
(`LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra`); and an element of `𝔪` commuting
with `𝔥 ∩ 𝔨` normalizes `𝔥`, hence lies in `𝔥`.

## Main definitions

* `LieEquiv.IsMaximalAbelianInM`: `𝔱` is maximal among the abelian submodules of `𝔪 = 𝔤_0 ∩ 𝔨`.
* `LieEquiv.IsMaximalAbelianInM.cartanSubalgebra`: the Lie subalgebra `𝔞 ⊕ 𝔱`.

## Main results

* `LieEquiv.exists_isMaximalAbelianInM`: `𝔪` has a maximal abelian subspace.
* `LieEquiv.IsMaximalAbelianInM.mem_of_forall_lie_eq_zero`: `𝔱` is its own centralizer in `𝔪`.
* `LieEquiv.IsMaximalAbelianInM.eq_bot_iff`: `𝔱 = 0` exactly when `𝔪 = 0`.
* `LieEquiv.IsMaximalAbelianInM.isCartanSubalgebra_cartanSubalgebra`: `𝔞 ⊕ 𝔱` is a Cartan
  subalgebra.
* `LieEquiv.IsMaximalAbelianInM.apply_mem_cartanSubalgebra`: `𝔞 ⊕ 𝔱` is `θ`-stable.
* `LieEquiv.IsMaximalAbelianInM.cartanSubalgebra_inf_cartanP`,
  `LieEquiv.IsMaximalAbelianInM.cartanSubalgebra_inf_fixedSubalgebra`: `𝔥 ∩ 𝔭 = 𝔞` and
  `𝔥 ∩ 𝔨 = 𝔱`.
* `LieEquiv.IsMaximalAbelianInM.finrank_cartanSubalgebra`: `dim 𝔥 = dim 𝔞 + dim 𝔱`.
* `LieEquiv.IsMaximalAbelianInM.cartanSubalgebra_eq_iff`: `𝔥 = 𝔞` exactly when `𝔪 = 0`.
* `LieEquiv.IsCartanInvolution.toSubmodule_le_restrictedRootSpace_zero`: every nilpotent Lie
  subalgebra `𝔥` containing a subspace `𝔞` of `𝔭` lies in `𝔤_0`.
* `LieEquiv.IsMaximalAbelianInP.toSubmodule_inf_cartanP_of_le`,
  `LieEquiv.IsMaximalAbelianInP.apply_mem_of_le`: `𝔥 ∩ 𝔭 = 𝔞` for every nilpotent Lie subalgebra
  `𝔥 ⊇ 𝔞`, and `𝔥` is `θ`-stable.
* `LieEquiv.IsMaximalAbelianInP.isMaximalAbelianInM_inf_fixedSubalgebra`,
  `LieEquiv.IsMaximalAbelianInP.toSubmodule_eq_sup_of_isCartanSubalgebra`,
  `LieEquiv.IsMaximalAbelianInP.eq_cartanSubalgebra_of_isCartanSubalgebra`: every Cartan
  subalgebra `𝔥 ⊇ 𝔞` is `𝔞 ⊕ 𝔱` with `𝔱 = 𝔥 ∩ 𝔨` maximal abelian in `𝔪`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §§5–6.
-/

public section

open LieAlgebra LieModule Module Submodule

namespace LieEquiv

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L}
  {𝔞 𝔱 : Submodule R L} {x y : L}

/-! ### Maximal abelian subspaces of `𝔪` -/

variable (θ 𝔞) in
/-- A maximal abelian subspace of `𝔪 = 𝔤_0 ∩ 𝔨`: a submodule `𝔱` of the intersection of the
centralizer `𝔤_0` of `𝔞` with the fixed subalgebra `𝔨` of `θ` on which the bracket vanishes,
maximal under inclusion among such submodules (`Submodule.IsMaximalAbelianIn` for `S = 𝔪`). -/
def IsMaximalAbelianInM (𝔱 : Submodule R L) : Prop :=
  𝔱.IsMaximalAbelianIn (𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule)

/-- `IsMaximalAbelianInM` is `Submodule.IsMaximalAbelianIn` for `S = 𝔪`. -/
theorem isMaximalAbelianInM_iff_isMaximalAbelianIn :
    θ.IsMaximalAbelianInM 𝔞 𝔱 ↔
      𝔱.IsMaximalAbelianIn (𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule) :=
  Iff.rfl

namespace IsMaximalAbelianInM

theorem le_restrictedRootSpace_zero_inf (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) :
    𝔱 ≤ 𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule :=
  (isMaximalAbelianInM_iff_isMaximalAbelianIn.mp h𝔱).le

theorem le_restrictedRootSpace_zero (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) :
    𝔱 ≤ 𝔞.restrictedRootSpace 0 :=
  h𝔱.le_restrictedRootSpace_zero_inf.trans inf_le_left

theorem le_fixedSubalgebra (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) :
    𝔱 ≤ θ.toLieHom.fixedSubalgebra.toSubmodule :=
  h𝔱.le_restrictedRootSpace_zero_inf.trans inf_le_right

theorem lie_eq_zero (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) (hx : x ∈ 𝔱) (hy : y ∈ 𝔱) : ⁅x, y⁆ = 0 :=
  (isMaximalAbelianInM_iff_isMaximalAbelianIn.mp h𝔱).lie_eq_zero hx hy

/-- **`𝔱` is its own centralizer in `𝔪`**: an element of `𝔪 = 𝔤_0 ∩ 𝔨` commuting with every
element of a maximal abelian subspace `𝔱` of `𝔪` lies in `𝔱`. -/
theorem mem_of_forall_lie_eq_zero (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱)
    (hx : x ∈ 𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule)
    (hcomm : ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) : x ∈ 𝔱 :=
  (isMaximalAbelianInM_iff_isMaximalAbelianIn.mp h𝔱).mem_of_forall_lie_eq_zero hx hcomm

/-- A maximal abelian subspace of `𝔪` is zero exactly when `𝔪` is. -/
theorem eq_bot_iff (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) :
    𝔱 = ⊥ ↔ 𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥ :=
  (isMaximalAbelianInM_iff_isMaximalAbelianIn.mp h𝔱).eq_bot_iff

/-- The sum `𝔞 + 𝔱` of a maximal abelian subspace `𝔞` of `𝔭` and a maximal abelian subspace `𝔱`
of `𝔪 ⊆ 𝔤_0` is abelian. -/
theorem lie_eq_zero_of_mem_sup (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱)
    (hx : x ∈ 𝔞 ⊔ 𝔱) (hy : y ∈ 𝔞 ⊔ 𝔱) : ⁅x, y⁆ = 0 := by
  obtain ⟨a, ha, t, ht, rfl⟩ := mem_sup.mp hx
  obtain ⟨b, hb, s, hs, rfl⟩ := mem_sup.mp hy
  have h0 {c u : L} (hc : c ∈ 𝔞) (hu : u ∈ 𝔱) : ⁅c, u⁆ = 0 :=
    mem_restrictedRootSpace_zero.mp (h𝔱.le_restrictedRootSpace_zero hu) ⟨c, hc⟩
  simp only [add_lie, lie_add, h𝔞.lie_eq_zero ha hb, h𝔱.lie_eq_zero ht hs, h0 ha hs,
    ← lie_skew t b, h0 hb ht, neg_zero, add_zero]

/-- The Lie subalgebra `𝔞 ⊕ 𝔱` spanned by a maximal abelian subspace `𝔞` of `𝔭` and a maximal
abelian subspace `𝔱` of `𝔪`. For a Cartan involution it is a Cartan subalgebra
(`LieEquiv.IsMaximalAbelianInM.isCartanSubalgebra_cartanSubalgebra`). -/
def cartanSubalgebra (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    LieSubalgebra R L where
  toSubmodule := 𝔞 ⊔ 𝔱
  lie_mem' hx hy := by
    rw [h𝔱.lie_eq_zero_of_mem_sup h𝔞 hx hy]
    exact (𝔞 ⊔ 𝔱).zero_mem

@[simp]
theorem toSubmodule_cartanSubalgebra (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) : (h𝔱.cartanSubalgebra h𝔞).toSubmodule = 𝔞 ⊔ 𝔱 :=
  (rfl)

@[simp]
theorem mem_cartanSubalgebra (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    x ∈ h𝔱.cartanSubalgebra h𝔞 ↔ x ∈ 𝔞 ⊔ 𝔱 := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_cartanSubalgebra]

/-- `𝔞 ⊕ 𝔱` is abelian. -/
theorem isLieAbelian_cartanSubalgebra (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) : IsLieAbelian (h𝔱.cartanSubalgebra h𝔞) :=
  ⟨fun x y ↦ Subtype.ext (h𝔱.lie_eq_zero_of_mem_sup h𝔞 x.property y.property)⟩

/-- **`𝔞 ⊕ 𝔱` is `θ`-stable**: `θ` acts by `-1` on `𝔞` and by `1` on `𝔱`. -/
theorem apply_mem_cartanSubalgebra (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hx : x ∈ h𝔱.cartanSubalgebra h𝔞) :
    θ x ∈ h𝔱.cartanSubalgebra h𝔞 := by
  rw [mem_cartanSubalgebra h𝔱 h𝔞] at hx ⊢
  obtain ⟨a, ha, t, ht, rfl⟩ := mem_sup.mp hx
  have hθt : θ t = t := by simpa using h𝔱.le_fixedSubalgebra ht
  rw [map_add, mem_cartanP.mp (h𝔞.le_cartanP ha), hθt]
  exact add_mem (mem_sup_left (neg_mem ha)) (mem_sup_right ht)

variable (h2 : IsUnit (2 : R))
include h2

/-- `𝔞` and `𝔱` are independent: `𝔞 ⊆ 𝔭`, `𝔱 ⊆ 𝔨` and `𝔨 ∩ 𝔭 = 0`. -/
theorem disjoint (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    Disjoint 𝔞 𝔱 :=
  (θ.disjoint_fixedSubalgebra_cartanP h2).symm.mono h𝔞.le_cartanP h𝔱.le_fixedSubalgebra

/-- **`𝔥 ∩ 𝔭 = 𝔞`** for `𝔥 = 𝔞 ⊕ 𝔱`. -/
theorem cartanSubalgebra_inf_cartanP (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    (h𝔱.cartanSubalgebra h𝔞).toSubmodule ⊓ θ.cartanP = 𝔞 := by
  -- By the modular law, `(𝔞 ⊔ 𝔱) ⊓ 𝔭 = 𝔞 ⊔ (𝔱 ⊓ 𝔭)`, and `𝔱 ⊓ 𝔭 ⊆ 𝔨 ⊓ 𝔭 = 0`.
  rw [toSubmodule_cartanSubalgebra, sup_inf_assoc_of_le _ h𝔞.le_cartanP,
    ((θ.disjoint_fixedSubalgebra_cartanP h2).mono_left h𝔱.le_fixedSubalgebra).eq_bot, sup_bot_eq]

/-- **`𝔥 ∩ 𝔨 = 𝔱`** for `𝔥 = 𝔞 ⊕ 𝔱`. -/
theorem cartanSubalgebra_inf_fixedSubalgebra (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    (h𝔱.cartanSubalgebra h𝔞).toSubmodule ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = 𝔱 := by
  -- By the modular law, `(𝔱 ⊔ 𝔞) ⊓ 𝔨 = 𝔱 ⊔ (𝔞 ⊓ 𝔨)`, and `𝔞 ⊓ 𝔨 ⊆ 𝔭 ⊓ 𝔨 = 0`.
  rw [toSubmodule_cartanSubalgebra, sup_comm, sup_inf_assoc_of_le _ h𝔱.le_fixedSubalgebra,
    ((θ.disjoint_fixedSubalgebra_cartanP h2).symm.mono_left h𝔞.le_cartanP).eq_bot, sup_bot_eq]

/-- **`𝔥 = 𝔞` exactly when `𝔪 = 0`** for `𝔥 = 𝔞 ⊕ 𝔱`. -/
theorem cartanSubalgebra_eq_iff (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    (h𝔱.cartanSubalgebra h𝔞).toSubmodule = 𝔞 ↔
      𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥ := by
  rw [← h𝔱.eq_bot_iff, toSubmodule_cartanSubalgebra, sup_eq_left]
  refine ⟨fun h ↦ le_bot_iff.mp ?_, fun h ↦ h ▸ bot_le⟩
  rw [← (h𝔱.disjoint h2 h𝔞).eq_bot]
  exact le_inf h le_rfl

end IsMaximalAbelianInM

variable (θ 𝔞) in
/-- **`𝔪` has a maximal abelian subspace**, by Zorn's lemma. -/
theorem exists_isMaximalAbelianInM : ∃ 𝔱, θ.IsMaximalAbelianInM 𝔞 𝔱 :=
  (exists_isMaximalAbelianIn_ge bot_le (by simp)).imp
    fun _ h ↦ isMaximalAbelianInM_iff_isMaximalAbelianIn.mpr h.2

/-! ### `𝔞 ⊕ 𝔱` is a Cartan subalgebra -/

section CartanSubalgebra

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L} {𝔞 𝔱 : Submodule K L}

namespace IsMaximalAbelianInM

/-- **The maximally split Cartan subalgebra.** For a Cartan involution `θ`, a maximal abelian
subspace `𝔞` of `𝔭` and a maximal abelian subspace `𝔱` of `𝔪 = 𝔤_0 ∩ 𝔨`, the abelian Lie
subalgebra `𝔞 ⊕ 𝔱` is a Cartan subalgebra of `L`. -/
theorem isCartanSubalgebra_cartanSubalgebra (hθ : θ.IsCartanInvolution)
    (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    (h𝔱.cartanSubalgebra h𝔞).IsCartanSubalgebra := by
  have : FiniteDimensional K L := hθ.finiteDimensional
  have := h𝔱.isLieAbelian_cartanSubalgebra h𝔞
  set 𝔥 := h𝔱.cartanSubalgebra h𝔞
  rw [← zeroRootSubalgebra_eq_iff_is_cartan]
  refine le_antisymm (fun x hx ↦ ?_) (le_zeroRootSubalgebra K L 𝔥)
  rw [mem_zeroRootSubalgebra] at hx
  -- `x` commutes with `𝔞`, since `ad H` is `B_θ`-self-adjoint for `H ∈ 𝔞 ⊆ 𝔭`.
  have hx𝔞 (a : L) (ha : a ∈ 𝔞) : ⁅a, x⁆ = 0 :=
    have ⟨k, hk⟩ := hx ⟨a, mem_sup_left ha⟩
    hθ.lie_eq_zero_of_pow_of_mem_cartanP (h𝔞.le_cartanP ha) hk
  -- `x` commutes with `𝔱`, since `ad T` is `B_θ`-skew-adjoint for `T ∈ 𝔱 ⊆ 𝔨`.
  have hx𝔱 (t : L) (ht : t ∈ 𝔱) : ⁅t, x⁆ = 0 :=
    have ⟨k, hk⟩ := hx ⟨t, mem_sup_right ht⟩
    hθ.lie_eq_zero_of_pow_of_mem_fixedSubalgebra (h𝔱.le_fixedSubalgebra ht) hk
  -- Write `x = m + a` with `m ∈ 𝔪`, `a ∈ 𝔞`; then `m` commutes with `𝔱`, so `m ∈ 𝔱`.
  have hx0 : x ∈ 𝔞.restrictedRootSpace 0 :=
    mem_restrictedRootSpace_zero.mpr fun H ↦ hx𝔞 H H.property
  rw [h𝔞.restrictedRootSpace_zero_eq_sup (IsUnit.mk0 _ two_ne_zero) hθ.involutive] at hx0
  obtain ⟨m, hm, a, ha, rfl⟩ := mem_sup.mp hx0
  have hm𝔱 : m ∈ 𝔱 := h𝔱.mem_of_forall_lie_eq_zero hm fun t ht ↦ by
    have hta : ⁅t, a⁆ = 0 := by
      rw [← lie_skew, mem_restrictedRootSpace_zero.mp (h𝔱.le_restrictedRootSpace_zero ht)
        ⟨a, ha⟩, neg_zero]
    simpa [lie_add, hta] using hx𝔱 t ht
  exact add_mem (mem_sup_right hm𝔱) (mem_sup_left ha)

end IsMaximalAbelianInM

omit [IsStrictOrderedRing K] in
/-- A nilpotent Lie subalgebra `𝔥` containing a subspace `𝔞` of `𝔭` centralizes `𝔞`, so it lies in
`𝔤_0`: each `ad H`, `H ∈ 𝔞`, is nilpotent on `𝔥` and `B_θ`-self-adjoint. -/
theorem IsCartanInvolution.toSubmodule_le_restrictedRootSpace_zero (hθ : θ.IsCartanInvolution)
    (h𝔞 : 𝔞 ≤ θ.cartanP) (𝔥 : LieSubalgebra K L) [LieRing.IsNilpotent 𝔥]
    (h𝔞𝔥 : 𝔞 ≤ 𝔥.toSubmodule) : 𝔥.toSubmodule ≤ 𝔞.restrictedRootSpace 0 := fun x hx ↦
  mem_restrictedRootSpace_zero.mpr fun H ↦
    have ⟨_, hk⟩ := (mem_zeroRootSubalgebra K L 𝔥 x).mp (le_zeroRootSubalgebra K L 𝔥 hx)
      ⟨H, h𝔞𝔥 H.property⟩
    hθ.lie_eq_zero_of_pow_of_mem_cartanP (h𝔞 H.property) hk

namespace IsMaximalAbelianInP

omit [IsStrictOrderedRing K] in
/-- **`𝔥 ∩ 𝔭 = 𝔞`** for a nilpotent Lie subalgebra `𝔥` containing a maximal abelian subspace `𝔞`
of `𝔭`: `𝔥` lies in the centralizer `𝔤_0`, and `𝔤_0 ∩ 𝔭 = 𝔞`. -/
theorem toSubmodule_inf_cartanP_of_le (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (𝔥 : LieSubalgebra K L) [LieRing.IsNilpotent 𝔥] (h𝔞𝔥 : 𝔞 ≤ 𝔥.toSubmodule) :
    𝔥.toSubmodule ⊓ θ.cartanP = 𝔞 :=
  le_antisymm (h𝔞.restrictedRootSpace_zero_inf_cartanP ▸
      inf_le_inf_right _ (hθ.toSubmodule_le_restrictedRootSpace_zero h𝔞.le_cartanP 𝔥 h𝔞𝔥))
    (le_inf h𝔞𝔥 h𝔞.le_cartanP)

/-- A nilpotent Lie subalgebra `𝔥` containing a maximal abelian subspace `𝔞` of `𝔭` is `θ`-stable:
`𝔥 ⊆ 𝔤_0 = 𝔪 ⊕ 𝔞`, and `θ (m + a) = (m + a) - 2 a`. -/
theorem apply_mem_of_le (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (𝔥 : LieSubalgebra K L) [LieRing.IsNilpotent 𝔥] (h𝔞𝔥 : 𝔞 ≤ 𝔥.toSubmodule) {x : L}
    (hx : x ∈ 𝔥) : θ x ∈ 𝔥 := by
  have hx0 := hθ.toSubmodule_le_restrictedRootSpace_zero h𝔞.le_cartanP 𝔥 h𝔞𝔥 hx
  rw [h𝔞.restrictedRootSpace_zero_eq_sup (IsUnit.mk0 _ two_ne_zero) hθ.involutive] at hx0
  obtain ⟨m, hm, a, ha, rfl⟩ := mem_sup.mp hx0
  have hθm : θ m = m := by simpa using hm.2
  have hθx : θ (m + a) = (m + a) - (2 : K) • a := by
    rw [map_add, hθm, mem_cartanP.mp (h𝔞.le_cartanP ha), two_smul]
    abel
  rw [hθx]
  exact sub_mem hx (smul_mem _ _ (h𝔞𝔥 ha))

/-- **`𝔥 ∩ 𝔨` is a maximal abelian subspace of `𝔪`** for a Cartan subalgebra `𝔥` containing `𝔞`.
For a Cartan involution `θ`, a maximal abelian subspace `𝔞` of `𝔭` and a Cartan subalgebra `𝔥`
containing `𝔞`, the intersection `𝔥 ∩ 𝔨` is a maximal abelian subspace of `𝔪 = 𝔤_0 ∩ 𝔨`. That `𝔥`
is then `𝔞 ⊕ (𝔥 ∩ 𝔨)` is `LieEquiv.IsMaximalAbelianInP.toSubmodule_eq_sup_of_isCartanSubalgebra`. -/
theorem isMaximalAbelianInM_inf_fixedSubalgebra (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (𝔥 : LieSubalgebra K L) [𝔥.IsCartanSubalgebra]
    (h𝔞𝔥 : 𝔞 ≤ 𝔥.toSubmodule) :
    θ.IsMaximalAbelianInM 𝔞 (𝔥.toSubmodule ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule) := by
  have h𝔥 (x : L) (hx : x ∈ 𝔥) : θ x ∈ 𝔥 := h𝔞.apply_mem_of_le hθ 𝔥 h𝔞𝔥 hx
  have := hθ.isKilling
  have := hθ.finiteDimensional
  have hlie {x y : L} (hx : x ∈ 𝔥) (hy : y ∈ 𝔥) : ⁅x, y⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero 𝔥 𝔥 ⟨x, hx⟩ ⟨y, hy⟩)
  have h𝔥0 := hθ.toSubmodule_le_restrictedRootSpace_zero h𝔞.le_cartanP 𝔥 h𝔞𝔥
  refine isMaximalAbelianInM_iff_isMaximalAbelianIn.mpr <|
    .mk (inf_le_inf_right _ h𝔥0) (fun x hx y hy ↦ hlie hx.1 hy.1)
      fun 𝔟 h𝔟 h𝔟ab hle x hx ↦ ⟨?_, (h𝔟 hx).2⟩
  -- `x ∈ 𝔟` commutes with `𝔥`: with `h + θ h ∈ 𝔥 ∩ 𝔨 ⊆ 𝔟` and with `h - θ h ∈ 𝔥 ∩ 𝔭 ⊆ 𝔞`.
  -- So `x` normalizes `𝔥`, and lies in `𝔥` since `𝔥` is self-normalizing.
  rw [SetLike.mem_coe, LieSubalgebra.mem_toSubmodule,
    ← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := 𝔥),
    LieSubalgebra.mem_normalizer_iff']
  intro h hh
  have hk : h + θ h ∈ 𝔟 :=
    hle ⟨add_mem hh (h𝔥 h hh), add_apply_mem_fixedSubalgebra hθ.involutive h⟩
  have hp : h - θ h ∈ 𝔞 := toSubmodule_inf_cartanP_of_le hθ h𝔞 𝔥 h𝔞𝔥 ▸
    ⟨sub_mem hh (h𝔥 h hh), sub_apply_mem_cartanP hθ.involutive h⟩
  have hx0 := mem_restrictedRootSpace_zero.mp (h𝔟 hx).1 ⟨_, hp⟩
  -- `⁅h, x⁆ = 0`, as `h` lies in the annihilator of `x` with `h + θ h` and `h - θ h`.
  rw [(TauCeti.mem_lieAnnihilator K L).mp (Submodule.mem_of_add_mem_of_sub_mem
    (N := (TauCeti.lieAnnihilator K L x).toSubmodule) (IsUnit.mk0 _ two_ne_zero)
    ((TauCeti.mem_lieAnnihilator K L).mpr (h𝔟ab _ hk _ hx))
    ((TauCeti.mem_lieAnnihilator K L).mpr hx0))]
  exact zero_mem _

/-- **A Cartan subalgebra containing `𝔞` is `𝔞 ⊕ (𝔥 ∩ 𝔨)`**, the maximally split
Cartan subalgebra `LieEquiv.IsMaximalAbelianInM.cartanSubalgebra` of `𝔞` and `𝔥 ∩ 𝔨`. -/
theorem toSubmodule_eq_sup_of_isCartanSubalgebra (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (𝔥 : LieSubalgebra K L) [𝔥.IsCartanSubalgebra]
    (h𝔞𝔥 : 𝔞 ≤ 𝔥.toSubmodule) :
    𝔥.toSubmodule = 𝔞 ⊔ (𝔥.toSubmodule ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule) := by
  have h𝔥 (x : L) (hx : x ∈ 𝔥) : θ x ∈ 𝔥 := h𝔞.apply_mem_of_le hθ 𝔥 h𝔞𝔥 hx
  refine le_antisymm (fun x hx ↦ ?_) (sup_le h𝔞𝔥 inf_le_left)
  have hp : x - θ x ∈ 𝔞 := toSubmodule_inf_cartanP_of_le hθ h𝔞 𝔥 h𝔞𝔥 ▸
    ⟨sub_mem hx (h𝔥 x hx), sub_apply_mem_cartanP hθ.involutive x⟩
  have hk : x + θ x ∈ 𝔥.toSubmodule ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule :=
    ⟨add_mem hx (h𝔥 x hx), add_apply_mem_fixedSubalgebra hθ.involutive x⟩
  exact Submodule.mem_of_add_mem_of_sub_mem (IsUnit.mk0 _ two_ne_zero) (mem_sup_right hk)
    (mem_sup_left hp)

/-- **Every Cartan subalgebra containing `𝔞` is maximally split**: it is the Lie subalgebra
`LieEquiv.IsMaximalAbelianInM.cartanSubalgebra` attached to `𝔞` and to the maximal abelian
subspace `𝔥 ∩ 𝔨` of `𝔪`. -/
theorem eq_cartanSubalgebra_of_isCartanSubalgebra (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (𝔥 : LieSubalgebra K L) [𝔥.IsCartanSubalgebra]
    (h𝔞𝔥 : 𝔞 ≤ 𝔥.toSubmodule) :
    𝔥 = (h𝔞.isMaximalAbelianInM_inf_fixedSubalgebra hθ 𝔥 h𝔞𝔥).cartanSubalgebra h𝔞 :=
  LieSubalgebra.toSubmodule_injective (h𝔞.toSubmodule_eq_sup_of_isCartanSubalgebra hθ 𝔥 h𝔞𝔥)

end IsMaximalAbelianInP

end CartanSubalgebra

namespace IsMaximalAbelianInM

/-- **`dim 𝔥 = dim 𝔞 + dim 𝔱`** for `𝔥 = 𝔞 ⊕ 𝔱`, over a field. -/
theorem finrank_cartanSubalgebra {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] {θ : L ≃ₗ⁅K⁆ L} {𝔞 𝔱 : Submodule K L}
    (h2 : (2 : K) ≠ 0) (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    finrank K (h𝔱.cartanSubalgebra h𝔞) = finrank K 𝔞 + finrank K 𝔱 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq 𝔞 𝔱
  rw [(h𝔱.disjoint (IsUnit.mk0 _ h2) h𝔞).eq_bot, finrank_bot, add_zero] at h
  rw [← LieSubalgebra.finrank_toSubmodule, toSubmodule_cartanSubalgebra, ← h]

end IsMaximalAbelianInM

end LieEquiv
