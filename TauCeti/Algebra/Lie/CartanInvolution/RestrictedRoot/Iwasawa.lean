/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive

/-!
# The triangular and Iwasawa decompositions of a real Lie algebra

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, with fixed subalgebra `𝔨` and
`-1`-eigenspace `𝔭`, let `𝔞` be an abelian subspace of `𝔭` and `H₀ ∈ 𝔞` a regular element, one on
which no restricted root vanishes. With `𝔫 = positiveRestrictedRootSpace 𝔞 H₀` the sum of the
restricted root spaces of the roots positive at `H₀` and `𝔫⁻ = θ 𝔫` that of the negative ones,
the restricted root space decomposition gives the *triangular decomposition*

`𝔤₀ = 𝔫⁻ ⊕ 𝔤_0 ⊕ 𝔫`,

where `𝔤_0 ⊕ 𝔫` is the minimal parabolic subalgebra. When `𝔞` is maximal abelian in `𝔭`, so that
`𝔤_0 = 𝔪 ⊕ 𝔞` with `𝔪 ⊆ 𝔨`, this yields the *Iwasawa decomposition* of the Lie algebra

`𝔤₀ = 𝔨 ⊕ 𝔞 ⊕ 𝔫`:

every `X ∈ 𝔫⁻` is `(X + θ X) - θ X` with `X + θ X ∈ 𝔨` and `θ X ∈ 𝔫`, and if `k = a + n` with
`k ∈ 𝔨`, `a ∈ 𝔞`, `n ∈ 𝔫`, applying `θ` gives `θ n = 2a + n ∈ 𝔫⁻ ∩ (𝔤_0 ⊕ 𝔫) = 0`. This is the Lie
algebra form of the decomposition `G = KAN` of a real semisimple Lie group.

The independence statements need neither regularity nor a Cartan involution, and hold for any
torsion-free Lie algebra over a linearly ordered commutative ring.

## Main results

* `LieEquiv.disjoint_fixedSubalgebra_sup_positiveRestrictedRootSpace`: `𝔨 ∩ (𝔞 + 𝔫) = 0` for an
  automorphism `θ` and an abelian `𝔞 ⊆ 𝔭`.
* `isCompl_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace`, in the namespace
  `LieEquiv.IsReductiveCartanInvolution`: the triangular decomposition `𝔤₀ = (𝔤_0 ⊕ 𝔫) ⊕ 𝔫⁻`.
* `LieEquiv.IsReductiveCartanInvolution.isCompl_fixedSubalgebra_sup_positiveRestrictedRootSpace`:
  the Iwasawa decomposition `𝔤₀ = 𝔨 ⊕ (𝔞 ⊕ 𝔫)`; the sum `𝔞 + 𝔫` is direct by
  `Submodule.disjoint_positiveRestrictedRootSpace`.
* `isCompl_fixedSubalgebra_sup_positiveRestrictedRootSubalgebra`, in the namespace
  `LieEquiv.IsReductiveCartanInvolution`: the same decomposition as `𝔤₀ = (𝔨 ⊕ 𝔞) ⊕ 𝔫`.
* `LieEquiv.IsMaximalAbelianInP.apply_ne_zero_of_codisjoint_positiveRestrictedRootSpace`:
  conversely, if `𝔨 + 𝔞 + 𝔫 = 𝔤₀` then `H₀` is regular.

Both decompositions are stated for reductive Cartan involutions. They apply to a Cartan involution
`hθ : θ.IsCartanInvolution` through `hθ.isReductiveCartanInvolution`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, Proposition 6.43.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter VI, §3,
  Theorem 3.4.
-/

public section

open LieAlgebra Module

namespace LieEquiv

open Submodule

variable {K L : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] [IsTorsionFree K L] {θ : L ≃ₗ⁅K⁆ L} {𝔞 : Submodule K L}

/-- **`𝔨 ∩ (𝔞 + 𝔫) = 0`.** For an automorphism `θ`, an abelian subspace `𝔞` of its
`-1`-eigenspace `𝔭` and any `H₀ ∈ 𝔞`, the fixed subalgebra `𝔨` of `θ` meets `𝔞 + 𝔫` trivially. -/
theorem disjoint_fixedSubalgebra_sup_positiveRestrictedRootSpace (h𝔞 : 𝔞 ≤ θ.cartanP)
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) (H₀ : 𝔞) :
    Disjoint θ.toLieHom.fixedSubalgebra.toSubmodule (𝔞 ⊔ 𝔞.positiveRestrictedRootSpace H₀) := by
  refine disjoint_def.mpr fun k hk hk' ↦ ?_
  obtain ⟨a, ha, n, hn, rfl⟩ := mem_sup.mp hk'
  have hθk : θ (a + n) = a + n := by
    rwa [LieSubalgebra.mem_toSubmodule, LieHom.mem_fixedSubalgebra, coe_toLieHom] at hk
  rw [map_add, mem_cartanP.mp (h𝔞 ha)] at hθk
  have hθn : θ n ∈ 𝔞.positiveRestrictedRootSpace (-H₀) := by
    rw [← map_positiveRestrictedRootSpace h𝔞]
    exact mem_map_of_mem hn
  -- `θ n = 2a + n` lies both in `𝔫⁻` and in `𝔤_0 + 𝔫`, so it vanishes.
  have heq : θ n = (a + a) + n := by
    rw [add_assoc, ← hθk]
    abel
  have ha0' : a + a ∈ 𝔞.restrictedRootSpace 0 :=
    add_mem (le_restrictedRootSpace_zero hab ha) (le_restrictedRootSpace_zero hab ha)
  have h0 : θ n = 0 := disjoint_def.mp
    disjoint_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace _
    (heq ▸ add_mem_sup ha0' hn) hθn
  have hn0 : n = 0 := θ.injective (h0.trans (map_zero θ).symm)
  have ha0 : a = 0 := by
    rw [h0, hn0, add_zero, ← two_smul K a] at heq
    exact (smul_eq_zero.mp heq.symm).resolve_left two_ne_zero
  rw [ha0, hn0, add_zero]

namespace IsReductiveCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}
  {𝔞 : Submodule ℝ L} {H₀ : 𝔞}

/-- **The triangular decomposition `𝔤₀ = 𝔫⁻ ⊕ 𝔤_0 ⊕ 𝔫`.** For a reductive Cartan involution
`θ` of a finite-dimensional real Lie algebra, an abelian subspace `𝔞` of `𝔭` and `H₀ ∈ 𝔞` on which
no restricted root vanishes, the sum `𝔤_0 ⊕ 𝔫` of the centralizer of `𝔞` and the positive restricted
root space is a complement of the negative restricted root space
`𝔫⁻ = positiveRestrictedRootSpace 𝔞 (-H₀)`. -/
theorem isCompl_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace
    (hθ : θ.IsReductiveCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP) (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0)
    (hH₀ : ∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) :
    IsCompl (𝔞.restrictedRootSpace 0 ⊔ 𝔞.positiveRestrictedRootSpace H₀)
      (𝔞.positiveRestrictedRootSpace (-H₀)) := by
  refine ⟨disjoint_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace,
    codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  refine (hθ.restrictedRootSpace_zero_sup_iSup_restrictedRoots_eq_top h𝔞 hab).symm.le.trans
    (sup_le (le_sup_left.trans le_sup_left) (iSup₂_le fun μ hμ ↦ ?_))
  rcases (hH₀ μ hμ).lt_or_gt with h | h
  · exact le_sup_of_le_right (positiveRestrictedRootSpace_neg_le_iff.mp le_rfl μ h)
  · exact le_sup_of_le_left
      (le_sup_of_le_right (restrictedRootSpace_le_positiveRestrictedRootSpace h))

/-- **The Iwasawa decomposition `𝔤₀ = 𝔨 ⊕ 𝔞 ⊕ 𝔫`.** For a reductive Cartan involution `θ`
of a finite-dimensional real Lie algebra, a maximal abelian subspace `𝔞` of `𝔭` and `H₀ ∈ 𝔞` on
which no restricted root vanishes, the fixed subalgebra `𝔨` of `θ` is a complement of `𝔞 ⊕ 𝔫`,
with `𝔫` the positive restricted root space of `H₀`. The sum `𝔞 + 𝔫` is direct by
`Submodule.disjoint_positiveRestrictedRootSpace`. -/
theorem isCompl_fixedSubalgebra_sup_positiveRestrictedRootSpace
    (hθ : θ.IsReductiveCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hH₀ : ∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) :
    IsCompl θ.toLieHom.fixedSubalgebra.toSubmodule (𝔞 ⊔ 𝔞.positiveRestrictedRootSpace H₀) := by
  have hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0 := fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy
  refine ⟨disjoint_fixedSubalgebra_sup_positiveRestrictedRootSpace h𝔞.le_cartanP hab H₀,
    codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  rw [← (hθ.isCompl_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace h𝔞.le_cartanP hab
    hH₀).sup_eq_top]
  refine sup_le (sup_le ?_ (le_sup_of_le_right le_sup_right)) fun y hy ↦ ?_
  · -- `𝔤_0 = 𝔪 + 𝔞` with `𝔪 ⊆ 𝔨`.
    rw [h𝔞.restrictedRootSpace_zero_eq_sup (by norm_num) hθ.involutive]
    exact sup_le (le_sup_of_le_left inf_le_right) (le_sup_of_le_right le_sup_left)
  · -- `y = (y + θ y) - θ y` with `y + θ y ∈ 𝔨` and `θ y ∈ 𝔫`.
    have hθy : θ y ∈ 𝔞.positiveRestrictedRootSpace H₀ := by
      rw [← neg_neg H₀, ← map_positiveRestrictedRootSpace h𝔞.le_cartanP]
      exact mem_map_of_mem hy
    have hk : y + θ y ∈ θ.toLieHom.fixedSubalgebra.toSubmodule :=
      add_apply_mem_fixedSubalgebra hθ.involutive y
    exact mem_sup.mpr ⟨y + θ y, hk, -θ y, mem_sup_right (neg_mem hθy), by abel⟩

/-- **The Iwasawa decomposition `𝔤₀ = (𝔨 ⊕ 𝔞) ⊕ 𝔫`**, in which `𝔫` is the Lie subalgebra
`𝔞.positiveRestrictedRootSubalgebra H₀`: the form of
`LieEquiv.IsReductiveCartanInvolution.isCompl_fixedSubalgebra_sup_positiveRestrictedRootSpace` that
says that `𝔫` is a complement of `𝔨 + 𝔞`. -/
theorem isCompl_fixedSubalgebra_sup_positiveRestrictedRootSubalgebra
    (hθ : θ.IsReductiveCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hH₀ : ∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) :
    IsCompl (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞)
      (𝔞.positiveRestrictedRootSubalgebra H₀).toSubmodule := by
  have h := hθ.isCompl_fixedSubalgebra_sup_positiveRestrictedRootSpace h𝔞 hH₀
  rw [toSubmodule_positiveRestrictedRootSubalgebra]
  exact ⟨(disjoint_positiveRestrictedRootSpace
      fun _ hX _ hY ↦ h𝔞.lie_eq_zero hX hY).disjoint_sup_left_of_disjoint_sup_right h.disjoint,
    codisjoint_iff.2 (by rw [sup_assoc]; exact h.sup_eq_top)⟩

end IsReductiveCartanInvolution

namespace IsMaximalAbelianInP

/-- **`𝔤₀ = 𝔨 + 𝔞 + 𝔫₊` only for regular elements**: if the sum `𝔫₊` of the restricted root spaces
positive at `H₀ ∈ 𝔞` spans the Lie algebra together with `𝔨 + 𝔞`, no restricted root vanishes at
`H₀`. This holds for any automorphism `θ`; the converse for a reductive Cartan involution is
`LieEquiv.IsReductiveCartanInvolution.isCompl_fixedSubalgebra_sup_positiveRestrictedRootSubalgebra`.
-/
theorem apply_ne_zero_of_codisjoint_positiveRestrictedRootSpace
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) {H₀ : 𝔞}
    (hc : Codisjoint (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞)
      (𝔞.positiveRestrictedRootSpace H₀)) {μ : Dual K 𝔞} (hμ : μ ∈ 𝔞.restrictedRoots) :
    μ H₀ ≠ 0 := by
  intro h0
  have hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0 := fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy
  obtain ⟨hμ0, hbot⟩ := mem_restrictedRoots.1 hμ
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hbot
  have hθx := apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hx
  rw [mem_restrictedRootSpace] at hx hθx
  -- write `x = k + a + n`, so that `x - θ x = 2 a + n - θ n`
  obtain ⟨_, hka, n, hn, hsum⟩ := mem_sup.1 (hc.eq_top ▸ mem_top (x := x))
  obtain ⟨k, hk, a, ha, rfl⟩ := mem_sup.1 hka
  have hθk : θ k = k := LieHom.mem_fixedSubalgebra.1 hk
  have hsub : x - θ x = (2 : K) • a + (n - θ n) := by
    rw [← hsum, map_add, map_add, hθk,
      mem_cartanP.1 (h𝔞.le_cartanP ha), two_smul]
    abel
  have hθn : θ n ∈ 𝔞.positiveRestrictedRootSpace (-H₀) := by
    rw [← map_positiveRestrictedRootSpace h𝔞.le_cartanP]
    exact mem_map_of_mem hn
  -- `ad H₀` kills `x - θ x` and `a`, hence `n` and `θ n`, so `n = 0`
  have hbr : ⁅(H₀ : L), n⁆ = ⁅(H₀ : L), θ n⁆ := by
    have h1 := congrArg (⁅(H₀ : L), ·⁆) hsub
    simp only [lie_sub, lie_add, lie_smul, hx H₀, hθx H₀, h0, LinearMap.neg_apply, neg_zero,
      zero_smul, sub_zero, hab _ H₀.property a ha, smul_zero, zero_add] at h1
    exact sub_eq_zero.1 h1.symm
  have hbr0 : ⁅(H₀ : L), n⁆ = 0 := disjoint_def.1
    (disjoint_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace.mono_left
      le_sup_right) _ (lie_mem_positiveRestrictedRootSpace_of_mem H₀.property hn)
    (hbr ▸ lie_mem_positiveRestrictedRootSpace_of_mem (H₀ := -H₀) H₀.property hθn)
  have hn0 : n = 0 := eq_zero_of_mem_positiveRestrictedRootSpace_of_lie_eq_zero hn hbr0
  rw [hn0, map_zero, sub_zero, add_zero] at hsub
  -- now `x - θ x = 2 a`, and `ad H` maps it to `μ H • (x + θ x)`
  obtain ⟨H, hH⟩ := not_forall.1 fun h ↦ hμ0 (LinearMap.ext h)
  have hadd : x + θ x = 0 := by
    have h1 := congrArg (⁅(H : L), ·⁆) hsub
    simp only [lie_sub, lie_smul, hx H, hθx H, LinearMap.neg_apply, neg_smul, sub_neg_eq_add,
      hab _ H.property a ha, smul_zero, ← smul_add] at h1
    exact (smul_eq_zero.1 h1).resolve_left hH
  have hxa : x = a := by
    rw [← neg_eq_of_add_eq_zero_right hadd, sub_neg_eq_add, ← two_smul K x] at hsub
    exact smul_right_injective L two_ne_zero hsub
  have h1 := hx H
  rw [hxa, hab _ H.property a ha, ← hxa] at h1
  exact hx0 ((smul_eq_zero.1 h1.symm).resolve_left hH)

end IsMaximalAbelianInP

end LieEquiv
