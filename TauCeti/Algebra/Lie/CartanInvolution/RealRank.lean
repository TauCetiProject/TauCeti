/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
import Mathlib.LinearAlgebra.Prod
import TauCeti.Algebra.Lie.CartanInvolution.Prod
import TauCeti.Algebra.Lie.CompactRealForm.Commute
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# The real rank of a real Lie algebra

For a Cartan involution `θ` of a real Lie algebra `L` and a maximal abelian subspace `𝔞` of the
`-1`-eigenspace `𝔭` of `θ`, the dimension of `𝔞` does not depend on the choices; the common value
is the *real rank* of `L`. This file defines the real rank without making a choice, as the
supremum of `finrank ℝ 𝔞` over all Cartan involutions `θ` and all maximal abelian subspaces `𝔞` of
their `𝔭`. A real Lie algebra with no Cartan involution, for instance one that is not semisimple,
has real rank `0` because the supremum is empty.

Transporting a Cartan involution `θ` of `L` along a Lie algebra isomorphism `e : L ≃ L'` to
`e ∘ θ ∘ e⁻¹` gives a Cartan involution of `L'` (`LieEquiv.IsCartanInvolution.conj`), with
`-1`-eigenspace the image of that of `θ` and the images of maximal abelian subspaces maximal
abelian (`LieEquiv.IsMaximalAbelianInP.map`), so the real rank is invariant under
isomorphism. A Cartan involution shows that the real rank vanishes exactly when the Killing form
is negative definite.

The real rank is additive over products of real Lie algebras with nondegenerate Killing form. A
Cartan involution of `L × L'` is a product `θ × θ'` of Cartan involutions of the factors
(`LieEquiv.IsCartanInvolution.exists_eq_prodCongr`), with `𝔭 = 𝔭_θ × 𝔭_θ'`; the projections of an
abelian subspace of `𝔭` to the factors are abelian, which bounds the real rank of the product by
the sum. Conversely the product of maximal abelian subspaces of `𝔭_θ` and `𝔭_θ'` is an abelian
subspace of `𝔭`. Without nondegeneracy the sum can be larger: `𝔰𝔩₂(ℝ) × ℝ` is not semisimple, so
it has real rank `0`.

That every choice attains the supremum (conjugacy of the maximal abelian subspaces and of the
Cartan involutions) is `LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank`, in
`TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank`.

## Main definitions

* `LieAlgebra.realRankSet`: the dimensions of the maximal abelian subspaces of the `𝔭` of the
  Cartan involutions, whose supremum is the real rank.
* `LieAlgebra.realRank`: the real rank of a real Lie algebra.

## Main results

* `LieAlgebra.finrank_le_realRank`: every maximal abelian subspace of `𝔭` has dimension at most
  the real rank.
* `LieAlgebra.realRank_le_iff`: the real rank is at most `n` exactly when every such maximal
  abelian subspace has dimension at most `n`.
* `LieAlgebra.exists_finrank_eq_realRank`: given a Cartan involution, the supremum defining the
  real rank is attained.
* `LieAlgebra.realRank_eq_zero_of_forall_not_isCartanInvolution`: without a Cartan involution the
  real rank is `0`.
* `LieAlgebra.realRank_eq_zero_of_isLieAbelian`: an abelian Lie algebra has real rank `0`.
* `LieAlgebra.realRank_congr`: the real rank is invariant under isomorphism.
* `LieAlgebra.realRank_eq_zero_of_killingForm_neg`: a real Lie algebra with negative definite
  Killing form (a compact one) has real rank `0`.
* `LieAlgebra.realRank_eq_zero_iff_of_isCartanInvolution`: given a Cartan involution, the real
  rank is `0` exactly when the Killing form is negative definite.
* `LieAlgebra.realRank_eq_zero_iff`: a real Lie algebra with nondegenerate Killing form has real
  rank `0` exactly when the Killing form is negative definite.
* `LieAlgebra.realRank_prod_le`: the real rank of a product is at most the sum of the real ranks.
* `LieAlgebra.realRank_prod`: the real rank is additive over products of real Lie algebras with
  nondegenerate Killing form.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra Module Submodule

namespace LieAlgebra

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

/-- The dimensions `finrank ℝ 𝔞` of the maximal abelian subspaces `𝔞` of the `-1`-eigenspaces `𝔭`
of the Cartan involutions `θ` of `L`; the real rank is their supremum. -/
def realRankSet : Set ℕ :=
  {n | ∃ θ : L ≃ₗ⁅ℝ⁆ L, θ.IsCartanInvolution ∧
    ∃ 𝔞 : Submodule ℝ L, θ.IsMaximalAbelianInP 𝔞 ∧ finrank ℝ 𝔞 = n}

variable {L} in
/-- Unfolds membership in `realRankSet`. -/
theorem mem_realRankSet {n : ℕ} : n ∈ realRankSet L ↔ ∃ θ : L ≃ₗ⁅ℝ⁆ L, θ.IsCartanInvolution ∧
    ∃ 𝔞 : Submodule ℝ L, θ.IsMaximalAbelianInP 𝔞 ∧ finrank ℝ 𝔞 = n :=
  Iff.rfl

/-- The **real rank** of a real Lie algebra: the supremum of `finrank ℝ 𝔞` over the Cartan
involutions `θ` of `L` and the maximal abelian subspaces `𝔞` of their `-1`-eigenspaces `𝔭`.
Written as a supremum so that it makes no choice. A real Lie algebra with no Cartan involution,
for instance one that is not semisimple, has real rank `0`. -/
noncomputable def realRank : ℕ :=
  sSup (realRankSet L)

theorem realRank_def : realRank L = sSup (realRankSet L) :=
  (rfl)

variable {L}

/-- Every value in the supremum defining the real rank is at most `finrank ℝ L`. -/
private theorem le_finrank_of_mem {n : ℕ} (hn : n ∈ realRankSet L) : n ≤ finrank ℝ L := by
  obtain ⟨θ, hθ, 𝔞, -, rfl⟩ := hn
  have := hθ.finiteDimensional
  exact Submodule.finrank_le 𝔞

private theorem bddAbove_realRankSet : BddAbove (realRankSet L) :=
  ⟨finrank ℝ L, fun _ ↦ le_finrank_of_mem⟩

/-- The real rank is at most the dimension. -/
theorem realRank_le_finrank : realRank L ≤ finrank ℝ L :=
  csSup_le' fun _ ↦ le_finrank_of_mem

/-- Every maximal abelian subspace of the `-1`-eigenspace of a Cartan involution has dimension
at most the real rank. -/
theorem finrank_le_realRank {θ : L ≃ₗ⁅ℝ⁆ L} (hθ : θ.IsCartanInvolution) {𝔞 : Submodule ℝ L}
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) : finrank ℝ 𝔞 ≤ realRank L :=
  le_csSup bddAbove_realRankSet ⟨θ, hθ, 𝔞, h𝔞, rfl⟩

/-- The real rank is at most `n` exactly when every maximal abelian subspace of the
`-1`-eigenspace of every Cartan involution has dimension at most `n`. -/
theorem realRank_le_iff {n : ℕ} : realRank L ≤ n ↔ ∀ θ : L ≃ₗ⁅ℝ⁆ L, θ.IsCartanInvolution →
    ∀ 𝔞 : Submodule ℝ L, θ.IsMaximalAbelianInP 𝔞 → finrank ℝ 𝔞 ≤ n := by
  refine ⟨fun h θ hθ 𝔞 h𝔞 ↦ (finrank_le_realRank hθ h𝔞).trans h, fun h ↦ csSup_le' ?_⟩
  rintro _ ⟨θ, hθ, 𝔞, h𝔞, rfl⟩
  exact h θ hθ 𝔞 h𝔞

/-- Given a Cartan involution, the supremum defining the real rank is attained: some Cartan
involution has a maximal abelian subspace of its `-1`-eigenspace of dimension the real rank. -/
theorem exists_finrank_eq_realRank {θ : L ≃ₗ⁅ℝ⁆ L} (hθ : θ.IsCartanInvolution) :
    ∃ θ' : L ≃ₗ⁅ℝ⁆ L, θ'.IsCartanInvolution ∧
      ∃ 𝔞 : Submodule ℝ L, θ'.IsMaximalAbelianInP 𝔞 ∧ finrank ℝ 𝔞 = realRank L := by
  obtain ⟨𝔞, h𝔞⟩ := θ.exists_isMaximalAbelianInP
  exact Nat.sSup_mem (s := realRankSet L) ⟨_, θ, hθ, 𝔞, h𝔞, rfl⟩ bddAbove_realRankSet

/-- A real Lie algebra with no Cartan involution has real rank `0`. -/
theorem realRank_eq_zero_of_forall_not_isCartanInvolution
    (h : ∀ θ : L ≃ₗ⁅ℝ⁆ L, ¬ θ.IsCartanInvolution) : realRank L = 0 :=
  Nat.eq_zero_of_le_zero (realRank_le_iff.mpr fun θ hθ ↦ absurd hθ (h θ))

/-- A real Lie algebra that is not semisimple has real rank `0`. -/
theorem realRank_eq_zero_of_not_isSemisimple (h : ¬ IsSemisimple ℝ L) : realRank L = 0 :=
  realRank_eq_zero_of_forall_not_isCartanInvolution fun _ hθ ↦ h hθ.isSemisimple

/-- An abelian real Lie algebra has real rank `0`: if it is nonzero, it is not semisimple. -/
theorem realRank_eq_zero_of_isLieAbelian [IsLieAbelian L] : realRank L = 0 := by
  cases subsingleton_or_nontrivial L
  · exact Nat.eq_zero_of_le_zero (realRank_le_finrank.trans finrank_zero_of_subsingleton.le)
  · exact realRank_eq_zero_of_forall_not_isCartanInvolution fun _ hθ ↦ hθ.not_isLieAbelian ‹_›

/-- The values in the supremum defining the real rank only grow under an isomorphism. -/
private theorem subset_of_equiv {L' : Type*} [LieRing L'] [LieAlgebra ℝ L'] (e : L ≃ₗ⁅ℝ⁆ L') :
    realRankSet L ⊆ realRankSet L' := by
  rintro _ ⟨θ, hθ, 𝔞, h𝔞, rfl⟩
  exact ⟨e.conj θ, hθ.conj e, 𝔞.map (e.toLinearEquiv : L →ₗ[ℝ] L'), h𝔞.map e,
    LinearEquiv.finrank_map_eq e.toLinearEquiv 𝔞⟩

/-- The real rank is invariant under isomorphism of real Lie algebras. -/
theorem realRank_congr {L' : Type*} [LieRing L'] [LieAlgebra ℝ L'] (e : L ≃ₗ⁅ℝ⁆ L') :
    realRank L = realRank L' := by
  rw [realRank_def, realRank_def, (subset_of_equiv e).antisymm (subset_of_equiv e.symm)]

/-- A real Lie algebra with negative definite Killing form, a compact one, has real rank `0`:
for every Cartan involution `𝔭 = 0`. -/
theorem realRank_eq_zero_of_killingForm_neg (h : ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0) :
    realRank L = 0 := by
  refine Nat.eq_zero_of_le_zero (realRank_le_iff.mpr fun θ hθ 𝔞 h𝔞 ↦ ?_)
  have h𝔞0 : 𝔞 = ⊥ := eq_bot_iff.mpr (h𝔞.le_cartanP.trans (hθ.cartanP_eq_bot_iff.mpr h).le)
  rw [h𝔞0, finrank_bot]

/-- Given a Cartan involution, a real Lie algebra has real rank `0` exactly when its Killing form
is negative definite, that is, when it is compact. -/
theorem realRank_eq_zero_iff_of_isCartanInvolution {θ : L ≃ₗ⁅ℝ⁆ L} (hθ : θ.IsCartanInvolution) :
    realRank L = 0 ↔ ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0 := by
  refine ⟨fun h ↦ hθ.cartanP_eq_bot_iff.mp (eq_bot_iff.mpr fun x hx ↦ ?_),
    realRank_eq_zero_of_killingForm_neg⟩
  -- `x` lies in a maximal abelian subspace `𝔞`, of dimension at most the real rank `0`.
  have := hθ.finiteDimensional
  obtain ⟨𝔞, h𝔞, hx𝔞⟩ := LieEquiv.exists_isMaximalAbelianInP_mem hx
  have h𝔞0 : finrank ℝ 𝔞 = 0 := Nat.eq_zero_of_le_zero (h ▸ finrank_le_realRank hθ h𝔞)
  rw [Submodule.finrank_eq_zero] at h𝔞0
  rw [h𝔞0] at hx𝔞
  exact hx𝔞

/-- **Real rank zero is compactness.** A real Lie algebra with nondegenerate Killing form has real
rank `0` exactly when its Killing form is negative definite. -/
theorem realRank_eq_zero_iff [IsKilling ℝ L] :
    realRank L = 0 ↔ ∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0 :=
  let ⟨_, hθ⟩ := TauCeti.exists_isCartanInvolution L
  realRank_eq_zero_iff_of_isCartanInvolution hθ

/-! ### Products -/

section Prod

variable {L' : Type*} [LieRing L'] [LieAlgebra ℝ L']

/-- The real rank of a product of real Lie algebras is at most the sum of the real ranks of the
factors. -/
theorem realRank_prod_le : realRank (L × L') ≤ realRank L + realRank L' := by
  refine realRank_le_iff.mpr fun Θ hΘ 𝔄 h𝔄 ↦ ?_
  obtain ⟨θ, θ', hθ, hθ', rfl⟩ := hΘ.exists_eq_prodCongr
  have := hθ.finiteDimensional
  have := hθ'.finiteDimensional
  have h𝔭 {p : L × L'} (hp : p ∈ 𝔄) := LieEquiv.mem_cartanP_prodCongr.mp (h𝔄.le_cartanP hp)
  -- The projections of `𝔄` to the factors are abelian subspaces of `𝔭_θ` and `𝔭_θ'`, so they lie
  -- in maximal ones `𝔞` and `𝔞'`, and `𝔄 ≤ 𝔞 × 𝔞'`.
  obtain ⟨𝔞, h𝔄𝔞, h𝔞⟩ := θ.exists_isMaximalAbelianInP_ge (𝔟 := 𝔄.map (LinearMap.fst ℝ L L'))
    (by rintro _ ⟨p, hp, rfl⟩; exact (h𝔭 hp).1)
    (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact congrArg Prod.fst (h𝔄.lie_eq_zero hp hq))
  obtain ⟨𝔞', h𝔄𝔞', h𝔞'⟩ := θ'.exists_isMaximalAbelianInP_ge (𝔟 := 𝔄.map (LinearMap.snd ℝ L L'))
    (by rintro _ ⟨p, hp, rfl⟩; exact (h𝔭 hp).2)
    (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact congrArg Prod.snd (h𝔄.lie_eq_zero hp hq))
  calc finrank ℝ 𝔄 ≤ finrank ℝ (𝔞.prod 𝔞') :=
        Submodule.finrank_mono ((Submodule.le_prod_iff ℝ L L').mpr ⟨h𝔄𝔞, h𝔄𝔞'⟩)
    _ = finrank ℝ 𝔞 + finrank ℝ 𝔞' := Submodule.finrank_prod 𝔞 𝔞'
    _ ≤ realRank L + realRank L' :=
        add_le_add (finrank_le_realRank hθ h𝔞) (finrank_le_realRank hθ' h𝔞')

/-- Given Cartan involutions of both factors, the real rank of a product of real Lie algebras is
at least the sum of the real ranks of the factors. -/
private theorem add_realRank_le_realRank_prod {θ : L ≃ₗ⁅ℝ⁆ L} (hθ : θ.IsCartanInvolution)
    {θ' : L' ≃ₗ⁅ℝ⁆ L'} (hθ' : θ'.IsCartanInvolution) :
    realRank L + realRank L' ≤ realRank (L × L') := by
  obtain ⟨θ₁, hθ₁, 𝔞, h𝔞, h𝔞r⟩ := exists_finrank_eq_realRank hθ
  obtain ⟨θ₂, hθ₂, 𝔞', h𝔞', h𝔞'r⟩ := exists_finrank_eq_realRank hθ'
  have := hθ.finiteDimensional
  have := hθ'.finiteDimensional
  -- `𝔞 × 𝔞'` is an abelian subspace of the `𝔭` of `θ₁ × θ₂`, so it lies in a maximal one.
  obtain ⟨𝔄, hle, h𝔄⟩ := (θ₁.prodCongr θ₂).exists_isMaximalAbelianInP_ge (𝔟 := 𝔞.prod 𝔞')
    (fun p hp ↦ LieEquiv.mem_cartanP_prodCongr.mpr ⟨h𝔞.le_cartanP hp.1, h𝔞'.le_cartanP hp.2⟩)
    (fun p hp q hq ↦ Prod.ext (h𝔞.lie_eq_zero hp.1 hq.1) (h𝔞'.lie_eq_zero hp.2 hq.2))
  calc realRank L + realRank L' = finrank ℝ (𝔞.prod 𝔞') := by
        rw [Submodule.finrank_prod, h𝔞r, h𝔞'r]
    _ ≤ finrank ℝ 𝔄 := Submodule.finrank_mono hle
    _ ≤ realRank (L × L') := finrank_le_realRank (hθ₁.prodCongr hθ₂) h𝔄

/-- **The real rank is additive over products** of real Lie algebras with nondegenerate Killing
form. -/
theorem realRank_prod [IsKilling ℝ L] [IsKilling ℝ L'] :
    realRank (L × L') = realRank L + realRank L' :=
  let ⟨_, hθ⟩ := TauCeti.exists_isCartanInvolution L
  let ⟨_, hθ'⟩ := TauCeti.exists_isCartanInvolution L'
  realRank_prod_le.antisymm (add_realRank_le_realRank_prod hθ hθ')

end Prod

end LieAlgebra
