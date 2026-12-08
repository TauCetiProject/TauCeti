/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Center

/-!
# Maximal abelian subspaces of `𝔭` for a reductive Lie algebra

Let `θ` be an automorphism of a Lie algebra `𝔤₀ = 𝔷(𝔤₀) ⊕ [𝔤₀, 𝔤₀]`, for instance a reductive
Cartan involution of a reductive Lie algebra, with `-1`-eigenspace `𝔭`. Every automorphism
preserves the centre and the derived algebra, so `θ` restricts to an automorphism
`θ_D = θ.derivedSeriesCongr 1` of `[𝔤₀, 𝔤₀]`, and `𝔭` splits as `(𝔭 ∩ 𝔷(𝔤₀)) ⊕ (𝔭 ∩ [𝔤₀, 𝔤₀])`,
the second summand being the `-1`-eigenspace of `θ_D`.

The maximal abelian subspaces of `𝔭` split in the same way. A maximal abelian subspace `𝔞` of `𝔭`
contains `𝔭 ∩ 𝔷(𝔤₀)`, which is central, so `𝔞 = (𝔭 ∩ 𝔷(𝔤₀)) ⊕ (𝔞 ∩ [𝔤₀, 𝔤₀])`, and
`𝔞 ∩ [𝔤₀, 𝔤₀]` is a maximal abelian subspace of the `-1`-eigenspace of `θ_D`. Conversely, for
every maximal abelian subspace `𝔞'` of the `-1`-eigenspace of `θ_D`, `(𝔭 ∩ 𝔷(𝔤₀)) ⊕ 𝔞'` is a
maximal abelian subspace of `𝔭`. Hence `dim 𝔞 = dim (𝔭 ∩ 𝔷(𝔤₀)) + dim 𝔞'`.

For a reductive Cartan involution `θ` of a real Lie algebra, `θ_D` is a Cartan involution of the
semisimple algebra `[𝔤₀, 𝔤₀]`, so `dim 𝔞' ≤ realRank [𝔤₀, 𝔤₀]`, and the split centre `𝔭 ∩ 𝔷(𝔤₀)`
is counted on top of it. The second summand depends on `θ`: on the abelian Lie algebra `ℝ`, the
identity gives `𝔭 = 0` and `-1` gives `𝔭 = ℝ`. This is why the real rank is defined through
Cartan involutions of semisimple algebras only.

## Main results

* `LieEquiv.cartanP_derivedSeriesCongr`: the `-1`-eigenspace of the restriction of `θ` to a
  term of the derived series is the preimage of `𝔭`.
* `LieEquiv.cartanP_inf_center_sup_cartanP_inf_derivedSeries`:
  `𝔭 = (𝔭 ∩ 𝔷(𝔤₀)) + (𝔭 ∩ [𝔤₀, 𝔤₀])`.
* `LieEquiv.IsMaximalAbelianInP.cartanP_inf_center_sup_inf_derivedSeries`:
  `𝔞 = (𝔭 ∩ 𝔷(𝔤₀)) + (𝔞 ∩ [𝔤₀, 𝔤₀])` for a maximal abelian subspace `𝔞` of `𝔭`.
* `LieEquiv.IsMaximalAbelianInP.comap_incl_derivedSeries`: `𝔞 ∩ [𝔤₀, 𝔤₀]` is a maximal abelian
  subspace of the `-1`-eigenspace of `θ_D`.
* `LieEquiv.isMaximalAbelianInP_cartanP_inf_center_sup_map`: conversely `(𝔭 ∩ 𝔷(𝔤₀)) + 𝔞'` is
  a maximal abelian subspace of `𝔭` for every maximal abelian subspace `𝔞'` of the
  `-1`-eigenspace of `θ_D`.
* `LieEquiv.comap_incl_cartanP_inf_center_sup_map`: the part of `(𝔭 ∩ 𝔷(𝔤₀)) + 𝔞'` in
  `[𝔤₀, 𝔤₀]` is `𝔞'`.
* `LieEquiv.isMaximalAbelianInP_iff_existsUnique_eq_cartanP_inf_center_sup_map`: the maximal
  abelian subspaces of `𝔭` are exactly the subspaces `(𝔭 ∩ 𝔷(𝔤₀)) + 𝔞'`, each for a unique `𝔞'`.
* `LieEquiv.IsMaximalAbelianInP.finrank_eq_add`: `dim 𝔞 = dim (𝔭 ∩ 𝔷(𝔤₀)) + dim (𝔞 ∩ [𝔤₀, 𝔤₀])`.
* `LieEquiv.IsMaximalAbelianInP.finrank_le_realRank_add`: for a reductive Cartan involution of
  a finite-dimensional real Lie algebra, `dim 𝔞 ≤ realRank [𝔤₀, 𝔤₀] + dim (𝔭 ∩ 𝔷(𝔤₀))`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VI, §4 and Chapter VII, §2.
-/

public section

open LieAlgebra Module Submodule

namespace LieEquiv

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L}

/-- The `-1`-eigenspace of the restriction of `θ` to the `k`-th term of the derived series is the
preimage of the `-1`-eigenspace `𝔭` of `θ`. -/
@[simp]
theorem cartanP_derivedSeriesCongr (θ : L ≃ₗ⁅R⁆ L) (k : ℕ) :
    (θ.derivedSeriesCongr k).cartanP = θ.cartanP.comap (derivedSeries R L k).incl.toLinearMap := by
  ext y
  rw [mem_cartanP, mem_comap, mem_cartanP, Subtype.ext_iff, coe_derivedSeriesCongr,
    NegMemClass.coe_neg, LieHom.coe_toLinearMap, LieIdeal.incl_apply]

variable (hc : IsCompl (center R L) (derivedSeries R L 1))

include hc in
/-- **`𝔭 = (𝔭 ∩ 𝔷(𝔤₀)) + (𝔭 ∩ [𝔤₀, 𝔤₀])`** when `𝔤₀ = 𝔷(𝔤₀) ⊕ [𝔤₀, 𝔤₀]`: the components of
`x ∈ 𝔭` in the centre and in the derived algebra are again in `𝔭`, since `θ` preserves both. -/
theorem cartanP_inf_center_sup_cartanP_inf_derivedSeries :
    θ.cartanP ⊓ (center R L).toSubmodule ⊔ θ.cartanP ⊓ (derivedSeries R L 1).toSubmodule =
      θ.cartanP := by
  have hcs := LieSubmodule.isCompl_toSubmodule.mpr hc
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_
  obtain ⟨z, hz, d, hd, rfl⟩ := mem_sup.mp (hcs.sup_eq_top ▸ mem_top : x ∈ _ ⊔ _)
  have hθz : θ z ∈ center R L := θ.apply_mem_center_iff.mpr hz
  have hθd : θ d ∈ derivedSeries R L 1 := (θ.apply_mem_derivedSeries_iff 1).mpr hd
  -- `θ z + z = -(θ d + d)` lies in both summands, hence vanishes.
  have hsum : θ z + z = -(θ d + d) := by
    have := mem_cartanP.mp hx
    rw [map_add] at this
    refine eq_neg_of_add_eq_zero_left ?_
    rw [add_add_add_comm, this, neg_add_cancel]
  have h0 : θ z + z ∈ (center R L).toSubmodule ⊓ (derivedSeries R L 1).toSubmodule :=
    ⟨add_mem hθz hz, hsum ▸ neg_mem (add_mem hθd hd)⟩
  rw [hcs.inf_eq_bot, mem_bot] at h0
  rw [h0, eq_comm, neg_eq_zero] at hsum
  exact mem_sup.mpr ⟨z, ⟨mem_cartanP.mpr (eq_neg_of_add_eq_zero_left h0), hz⟩, d,
    ⟨mem_cartanP.mpr (eq_neg_of_add_eq_zero_left hsum), hd⟩, rfl⟩

include hc in
/-- A submodule `𝔟` of `𝔭` containing `𝔭 ∩ 𝔷(𝔤₀)` is `(𝔭 ∩ 𝔷(𝔤₀)) + (𝔟 ∩ [𝔤₀, 𝔤₀])`, by the
modular law. -/
private theorem cartanP_inf_center_sup_inf_derivedSeries_of_le {𝔟 : Submodule R L}
    (h𝔟 : 𝔟 ≤ θ.cartanP) (hZ : θ.cartanP ⊓ (center R L).toSubmodule ≤ 𝔟) :
    θ.cartanP ⊓ (center R L).toSubmodule ⊔ 𝔟 ⊓ (derivedSeries R L 1).toSubmodule = 𝔟 := by
  conv_rhs => rw [← inf_eq_left.mpr h𝔟, ← cartanP_inf_center_sup_cartanP_inf_derivedSeries hc,
    sup_comm, ← inf_sup_assoc_of_le _ hZ, ← inf_assoc, inf_eq_left.mpr h𝔟, sup_comm]

/-- The derived part `𝔟 ∩ [𝔤₀, 𝔤₀]` of a submodule `𝔟`, as the image of its preimage in
`[𝔤₀, 𝔤₀]`. -/
private theorem map_comap_incl_derivedSeries (𝔟 : Submodule R L) :
    (𝔟.comap (derivedSeries R L 1).incl.toLinearMap).map (derivedSeries R L 1).incl.toLinearMap =
      𝔟 ⊓ (derivedSeries R L 1).toSubmodule := by
  exact (map_comap_subtype _ _).trans (inf_comm _ _)

/-- The sum of a central subspace `S` and the image of an abelian subspace of `[𝔤₀, 𝔤₀]` is
abelian. -/
private theorem lie_eq_zero_of_mem_sup_map {S : Submodule R L}
    (hS : S ≤ (center R L).toSubmodule) {𝔟 : Submodule R (derivedSeries R L 1)}
    (hab : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, ⁅x, y⁆ = 0) {x y : L}
    (hx : x ∈ S ⊔ 𝔟.map (derivedSeries R L 1).incl.toLinearMap)
    (hy : y ∈ S ⊔ 𝔟.map (derivedSeries R L 1).incl.toLinearMap) :
    ⁅x, y⁆ = 0 := by
  obtain ⟨z, hz, -, ⟨b, hb, rfl⟩, rfl⟩ := mem_sup.mp hx
  obtain ⟨z', hz', -, ⟨b', hb', rfl⟩, rfl⟩ := mem_sup.mp hy
  have hcz : ∀ w : L, ⁅z, w⁆ = 0 := fun w ↦ by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L z).mp (hS hz) w, neg_zero]
  have hcz' : ∀ w : L, ⁅w, z'⁆ = 0 := (LieModule.mem_maxTrivSubmodule R L L z').mp (hS hz')
  simp only [add_lie, lie_add, hcz, hcz', zero_add]
  exact ((derivedSeries R L 1).incl.map_lie b b').symm.trans (by rw [hab b hb b' hb', map_zero])

namespace IsMaximalAbelianInP

variable {𝔞 : Submodule R L}

include hc in
/-- **`𝔞 = (𝔭 ∩ 𝔷(𝔤₀)) + (𝔞 ∩ [𝔤₀, 𝔤₀])`** for a maximal abelian subspace `𝔞` of `𝔭`, when
`𝔤₀ = 𝔷(𝔤₀) ⊕ [𝔤₀, 𝔤₀]`. The two summands meet trivially. -/
theorem cartanP_inf_center_sup_inf_derivedSeries (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    θ.cartanP ⊓ (center R L).toSubmodule ⊔ 𝔞 ⊓ (derivedSeries R L 1).toSubmodule = 𝔞 :=
  cartanP_inf_center_sup_inf_derivedSeries_of_le hc h𝔞.le_cartanP h𝔞.cartanP_inf_center_le

include hc in
/-- **The derived part of a maximal abelian subspace of `𝔭` is maximal abelian.** For a maximal
abelian subspace `𝔞` of `𝔭`, when `𝔤₀ = 𝔷(𝔤₀) ⊕ [𝔤₀, 𝔤₀]`, the subspace `𝔞 ∩ [𝔤₀, 𝔤₀]` of
`[𝔤₀, 𝔤₀]` is a maximal abelian subspace of the `-1`-eigenspace of the restriction of `θ`. -/
theorem comap_incl_derivedSeries (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    (θ.derivedSeriesCongr 1).IsMaximalAbelianInP
      (𝔞.comap (derivedSeries R L 1).incl.toLinearMap) := by
  rw [isMaximalAbelianInP_iff_isMaximalAbelianIn, cartanP_derivedSeriesCongr]
  refine IsMaximalAbelianIn.mk (comap_mono h𝔞.le_cartanP)
    (fun x hx y hy ↦ (derivedSeries R L 1).incl_injective ?_) fun 𝔟 h𝔟 hab hle ↦ ?_
  · rw [map_zero]
    exact ((derivedSeries R L 1).incl.map_lie x y).trans (h𝔞.lie_eq_zero hx hy)
  -- `(𝔭 ∩ 𝔷(𝔤₀)) + 𝔟` is abelian, lies in `𝔭` and contains `𝔞`, so it lies in `𝔞`.
  have hb : θ.cartanP ⊓ (center R L).toSubmodule ⊔
      𝔟.map (derivedSeries R L 1).incl.toLinearMap ≤ 𝔞 := by
    refine (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞).le_of_ge
      (sup_le inf_le_left (map_le_iff_le_comap.mpr h𝔟))
      (fun x hx y hy ↦ lie_eq_zero_of_mem_sup_map inf_le_right hab hx hy) ?_
    rw [← h𝔞.cartanP_inf_center_sup_inf_derivedSeries hc]
    exact sup_le_sup_left (fun x ⟨hx𝔞, hxD⟩ ↦ ⟨⟨x, hxD⟩, hle hx𝔞, rfl⟩) _
  exact fun x hx ↦ hb (mem_sup_right ⟨x, hx, rfl⟩)

end IsMaximalAbelianInP

include hc in
/-- **Maximal abelian subspaces of `𝔭` from those of the derived algebra.** When
`𝔤₀ = 𝔷(𝔤₀) ⊕ [𝔤₀, 𝔤₀]` and `𝔞'` is a maximal abelian subspace of the `-1`-eigenspace of the
restriction of `θ` to `[𝔤₀, 𝔤₀]`, the subspace `(𝔭 ∩ 𝔷(𝔤₀)) + 𝔞'` is a maximal abelian subspace
of `𝔭`. -/
theorem isMaximalAbelianInP_cartanP_inf_center_sup_map {𝔞' : Submodule R (derivedSeries R L 1)}
    (h𝔞' : (θ.derivedSeriesCongr 1).IsMaximalAbelianInP 𝔞') :
    θ.IsMaximalAbelianInP
      (θ.cartanP ⊓ (center R L).toSubmodule ⊔ 𝔞'.map (derivedSeries R L 1).incl.toLinearMap) := by
  have h𝔞'p := h𝔞'.le_cartanP
  rw [cartanP_derivedSeriesCongr] at h𝔞'p
  refine isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr <|
    IsMaximalAbelianIn.mk (sup_le inf_le_left (map_le_iff_le_comap.mpr h𝔞'p))
      (fun x hx y hy ↦ lie_eq_zero_of_mem_sup_map inf_le_right
        (fun _ ha _ hb ↦ h𝔞'.lie_eq_zero ha hb) hx hy)
      fun 𝔟 h𝔟 hab hle ↦ ?_
  -- The derived part of `𝔟` is abelian, lies in `𝔭` and contains `𝔞'`, so it lies in `𝔞'`.
  have h𝔟D : 𝔟.comap (derivedSeries R L 1).incl.toLinearMap ≤ 𝔞' := by
    refine (isMaximalAbelianInP_iff_isMaximalAbelianIn.mp h𝔞').le_of_ge ?_
      (fun x hx y hy ↦ (derivedSeries R L 1).incl_injective ?_)
      (map_le_iff_le_comap.mp (le_sup_right.trans hle))
    · rw [cartanP_derivedSeriesCongr]
      exact comap_mono h𝔟
    · rw [map_zero]
      exact ((derivedSeries R L 1).incl.map_lie x y).trans (hab _ hx _ hy)
  rw [← cartanP_inf_center_sup_inf_derivedSeries_of_le hc h𝔟 (le_sup_left.trans hle)]
  exact sup_le_sup_left (fun x ⟨hx𝔟, hxD⟩ ↦ ⟨⟨x, hxD⟩, h𝔟D hx𝔟, rfl⟩) _

include hc in
/-- The derived part of `(𝔭 ∩ 𝔷(𝔤₀)) + 𝔞'` is `𝔞'`, for a subspace `𝔞'` of `[𝔤₀, 𝔤₀]`, when
`𝔤₀ = 𝔷(𝔤₀) ⊕ [𝔤₀, 𝔤₀]`. -/
theorem comap_incl_cartanP_inf_center_sup_map (𝔞' : Submodule R (derivedSeries R L 1)) :
    (θ.cartanP ⊓ (center R L).toSubmodule ⊔ 𝔞'.map (derivedSeries R L 1).incl.toLinearMap).comap
      (derivedSeries R L 1).incl.toLinearMap = 𝔞' := by
  have hcs := LieSubmodule.isCompl_toSubmodule.mpr hc
  refine le_antisymm (fun y hy ↦ ?_) ((le_comap_map _ _).trans (comap_mono le_sup_right))
  obtain ⟨z, hz, -, ⟨a, ha, rfl⟩, hza⟩ := mem_sup.mp (mem_comap.mp hy)
  -- `z = y - a` is central and lies in the derived algebra, hence vanishes.
  have hz0 : z ∈ (center R L).toSubmodule ⊓ (derivedSeries R L 1).toSubmodule := by
    refine ⟨hz.2, ?_⟩
    rw [← eq_sub_iff_add_eq] at hza
    rw [hza]
    exact sub_mem y.property a.property
  rw [hcs.inf_eq_bot, mem_bot] at hz0
  rw [hz0, zero_add] at hza
  rwa [(derivedSeries R L 1).incl_injective hza] at ha

include hc in
/-- **The maximal abelian subspaces of `𝔭` for `𝔤₀ = 𝔷(𝔤₀) ⊕ [𝔤₀, 𝔤₀]`.** A subspace `𝔞` is a
maximal abelian subspace of `𝔭` exactly when `𝔞 = (𝔭 ∩ 𝔷(𝔤₀)) + 𝔞'` for a maximal abelian
subspace `𝔞'` of the `-1`-eigenspace of the restriction of `θ` to `[𝔤₀, 𝔤₀]`; this `𝔞'` is
unique, namely `𝔞 ∩ [𝔤₀, 𝔤₀]`. -/
theorem isMaximalAbelianInP_iff_existsUnique_eq_cartanP_inf_center_sup_map
    {𝔞 : Submodule R L} :
    θ.IsMaximalAbelianInP 𝔞 ↔ ∃! 𝔞' : Submodule R (derivedSeries R L 1),
      (θ.derivedSeriesCongr 1).IsMaximalAbelianInP 𝔞' ∧
        θ.cartanP ⊓ (center R L).toSubmodule ⊔ 𝔞'.map (derivedSeries R L 1).incl.toLinearMap =
          𝔞 := by
  refine ⟨fun h𝔞 ↦ ⟨_, ⟨h𝔞.comap_incl_derivedSeries hc, ?_⟩, fun 𝔞' ⟨_, h⟩ ↦ ?_⟩,
    fun ⟨𝔞', ⟨h𝔞', h⟩, _⟩ ↦ h ▸ isMaximalAbelianInP_cartanP_inf_center_sup_map hc h𝔞'⟩
  · rw [map_comap_incl_derivedSeries]
    exact h𝔞.cartanP_inf_center_sup_inf_derivedSeries hc
  · rw [← h, comap_incl_cartanP_inf_center_sup_map hc]

namespace IsMaximalAbelianInP

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L} {𝔞 : Submodule K L}

/-- **`dim 𝔞 = dim (𝔭 ∩ 𝔷(𝔤₀)) + dim (𝔞 ∩ [𝔤₀, 𝔤₀])`** for a finite-dimensional maximal abelian
subspace `𝔞` of `𝔭`, when `𝔤₀ = 𝔷(𝔤₀) ⊕ [𝔤₀, 𝔤₀]`; the second summand is the dimension of a
maximal abelian subspace of the `-1`-eigenspace of the restriction of `θ` to `[𝔤₀, 𝔤₀]`
(`LieEquiv.IsMaximalAbelianInP.comap_incl_derivedSeries`). -/
theorem finrank_eq_add (hc : IsCompl (center K L) (derivedSeries K L 1))
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) [FiniteDimensional K 𝔞] :
    finrank K 𝔞 = finrank K ↥(θ.cartanP ⊓ (center K L).toSubmodule) +
      finrank K ↥(𝔞.comap (derivedSeries K L 1).incl.toLinearMap) := by
  have hcs := LieSubmodule.isCompl_toSubmodule.mpr hc
  have : FiniteDimensional K ↥(θ.cartanP ⊓ (center K L).toSubmodule) :=
    Submodule.finiteDimensional_of_le h𝔞.cartanP_inf_center_le
  have : FiniteDimensional K ↥(𝔞 ⊓ (derivedSeries K L 1).toSubmodule) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have h := finrank_sup_add_finrank_inf_eq (θ.cartanP ⊓ (center K L).toSubmodule)
    (𝔞 ⊓ (derivedSeries K L 1).toSubmodule)
  rw [h𝔞.cartanP_inf_center_sup_inf_derivedSeries hc,
    eq_bot_iff.mpr ((inf_le_inf inf_le_right inf_le_right).trans hcs.inf_eq_bot.le), finrank_bot,
    add_zero] at h
  rw [h, ← map_comap_incl_derivedSeries, ← (equivMapOfInjective _
    (derivedSeries K L 1).incl_injective _).finrank_eq]

/-- **The dimension of a maximal abelian subspace of `𝔭` for a reductive Cartan involution.** If
`θ` is a reductive Cartan involution of a real Lie algebra `𝔤₀`, then every maximal abelian
subspace `𝔞` of `𝔭` has `dim 𝔞 ≤ realRank [𝔤₀, 𝔤₀] + dim (𝔭 ∩ 𝔷(𝔤₀))`: the part of `𝔞` in
`[𝔤₀, 𝔤₀]` is a maximal abelian subspace for the Cartan involution that `θ` restricts to. -/
theorem finrank_le_realRank_add {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}
    {𝔞 : Submodule ℝ L} (hθ : θ.IsReductiveCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    finrank ℝ 𝔞 ≤
      realRank (derivedSeries ℝ L 1) + finrank ℝ ↥(θ.cartanP ⊓ (center ℝ L).toSubmodule) := by
  by_cases h : FiniteDimensional ℝ 𝔞
  · rw [h𝔞.finrank_eq_add hθ.isCompl_center_derivedSeries, add_comm]
    exact Nat.add_le_add_right (finrank_le_realRank hθ.isCartanInvolution_derivedSeries
      (h𝔞.comap_incl_derivedSeries hθ.isCompl_center_derivedSeries)) _
  · rw [finrank_of_not_finite h]
    exact Nat.zero_le _

end IsMaximalAbelianInP

end LieEquiv
