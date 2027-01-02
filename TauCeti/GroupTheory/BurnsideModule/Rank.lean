/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.GroupTheory.BurnsideModule.OrbitBasis
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# The Burnside module in small cases

The index set of the orbit basis of the Burnside module `A(G, H)` is described when `G` or `H` is
trivial and when both are commutative, and the rank is computed when both have the same prime order.

* `TauCeti.BurnsideModule.augmentationEquiv`: if `G` is trivial, the augmentation is an isomorphism
  `A(1, H) ≃+ ℤ`.
* `TauCeti.BurnsideModule.OrbitIndex.mk_eq_mk_iff_of_subsingleton`: if `H` is trivial, the basis is
  indexed by the conjugacy classes of subgroups of finite index in `G`, as for the Burnside ring
  of `G`.
* `TauCeti.BurnsideModule.OrbitIndex.equivSigma`: if `G` and `H` are commutative, the basis is
  indexed by the homomorphisms `K →* H` on subgroups `K` of finite index in `G`.
* `TauCeti.BurnsideModule.finrank_of_prime_card`: if `G` and `H` have the same prime order `p`, then
  `A(G, H)` has rank `p + 1`.
-/

public section

namespace TauCeti

namespace BurnsideModule

variable (G H : Type*) [Group G] [Group H]

namespace OrbitIndex

variable {G H} in
/-- For trivial `H`, two indices agree exactly when the subgroups are conjugate. -/
theorem mk_eq_mk_iff_of_subsingleton [Subsingleton H] {K L : Subgroup G} [K.FiniteIndex]
    [L.FiniteIndex] {φ : K →* H} {ψ : L →* H} :
    mk φ = mk ψ ↔ ∃ g : G, ∀ x : G, g * x * g⁻¹ ∈ K ↔ x ∈ L := by
  rw [mk_eq_mk_iff]
  exact ⟨fun ⟨g, _, hg, _⟩ ↦ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, 1, hg, fun _ ↦ Subsingleton.elim _ _⟩⟩

/-- For commutative groups the orbit basis is indexed by the homomorphisms on subgroups of
finite index. -/
noncomputable def equivSigma [IsMulCommutative G] [IsMulCommutative H] :
    OrbitIndex G H ≃ Σ K : {K : Subgroup G // K.FiniteIndex}, K.val →* H :=
  .symm <| .ofBijective (fun p ↦ have := p.fst.property; mk p.snd) <| by
    refine ⟨?_, fun c ↦ ?_⟩
    · rintro ⟨⟨K, hK⟩, φ⟩ ⟨⟨L, hL⟩, ψ⟩ h
      obtain ⟨g, k, hg, hφ⟩ := mk_eq_mk_iff.mp h
      have hc (x : G) : g * x * g⁻¹ = x := by rw [mul_comm' g, mul_inv_cancel_right]
      obtain rfl : K = L := Subgroup.ext fun x ↦ by rw [← hg, hc]
      congr 1
      ext x
      have := hφ x
      simp only [hc] at this
      rw [this, mul_comm' k, mul_inv_cancel_right]
    · induction c using OrbitIndex.ind with
      | h K φ => exact ⟨⟨⟨K, ‹_›⟩, φ⟩, rfl⟩

@[simp]
theorem equivSigma_symm_apply [IsMulCommutative G] [IsMulCommutative H] (K : Subgroup G)
    [hK : K.FiniteIndex] (φ : K →* H) : (equivSigma G H).symm ⟨⟨K, hK⟩, φ⟩ = mk φ :=
  (rfl)

@[simp]
theorem equivSigma_mk [IsMulCommutative G] [IsMulCommutative H] (K : Subgroup G)
    [hK : K.FiniteIndex] (φ : K →* H) : equivSigma G H (mk φ) = ⟨⟨K, hK⟩, φ⟩ := by
  rw [← equivSigma_symm_apply, Equiv.apply_symm_apply]

end OrbitIndex

section Subsingleton

variable [Subsingleton G]

/-- For trivial `G` every transitive right-free biset is isomorphic to the group `H` itself. -/
instance OrbitIndex.subsingleton : Subsingleton (OrbitIndex G H) where
  allEq c d := by
    induction c using OrbitIndex.ind with | h K φ => ?_
    induction d using OrbitIndex.ind with | h L ψ => ?_
    obtain rfl := Subsingleton.elim K L
    exact congrArg (fun χ : K →* H ↦ OrbitIndex.mk χ) (Subsingleton.elim φ ψ)

/-- For trivial `G` the augmentation identifies the Burnside module with `ℤ`. -/
noncomputable def augmentationEquiv : BurnsideModule G H ≃+ ℤ :=
  (augmentation G H).toAddEquiv
    (zmultiplesHom _ (orbitBasis G H (.mk (1 : (⊤ : Subgroup G) →* H))))
    (AddMonoidHom.toIntLinearMap_injective <| (orbitBasis G H).ext fun c ↦ by
      rw [Subsingleton.elim c (.mk (1 : (⊤ : Subgroup G) →* H))]
      simp)
    (AddMonoidHom.ext_int <| by simp)

@[simp]
theorem augmentationEquiv_apply (a : BurnsideModule G H) :
    augmentationEquiv G H a = augmentation G H a :=
  (rfl)

/-- The integer `n` corresponds to `n` times the class of the transitive biset of the trivial
homomorphism `⊤ →* H`. -/
@[simp]
theorem augmentationEquiv_symm_apply (n : ℤ) :
    (augmentationEquiv G H).symm n =
      n • mk G H ((G × H) ⧸ (1 : (⊤ : Subgroup G) →* H).partialGraph) := by
  rw [AddEquiv.symm_apply_eq]
  simp

end Subsingleton

/-- **The rank for groups of prime order.** If `G` and `H` both have prime order `p`, the
Burnside module has rank `p + 1`: the basis consists of the free biset `G × H` and one biset for
each homomorphism `G →* H`. -/
theorem finrank_of_prime_card {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p)
    (hH : Nat.card H = p) : Module.finrank ℤ (BurnsideModule G H) = p + 1 := by
  classical
  have := isCyclic_of_prime_card hG
  have := isCyclic_of_prime_card hH
  have hpG : Fact (Nat.card G).Prime := ⟨hG ▸ Fact.out⟩
  have : Finite G := Nat.finite_of_card_ne_zero hpG.out.ne_zero
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hpG.out.one_lt
  have hfin (K : Subgroup G) : Finite (K →* H) :=
    have : Finite H := Nat.finite_of_card_ne_zero (hH ▸ (Fact.out : p.Prime).ne_zero)
    .of_injective _ DFunLike.coe_injective
  have htop : Nat.card ((⊤ : Subgroup G) →* H) = p := by
    rw [Nat.card_congr (Subgroup.topEquiv.trans
        (zmodCyclicMulEquiv ‹IsCyclic G›).symm).monoidHomCongrLeftEquiv,
      Nat.card_congr (zmodMonoidHomEquiv (Nat.card G) H),
      Nat.card_congr (.subtypeUnivEquiv fun h ↦ by rw [hG, ← hH, pow_card_eq_one']), hH]
  let := Fintype.ofFinite {K : Subgroup G // K.FiniteIndex}
  rw [Module.finrank_eq_nat_card_basis (orbitBasis G H),
    Nat.card_congr (OrbitIndex.equivSigma G H), Nat.card_sigma,
    Fintype.sum_eq_add ⟨⊤, inferInstance⟩ ⟨⊥, inferInstance⟩ (by simp)
      fun K hK ↦ (K.val.eq_bot_or_eq_top_of_prime_card.elim (fun h ↦ hK.2 (Subtype.ext h))
        fun h ↦ hK.1 (Subtype.ext h)).elim,
    htop, Nat.card_unique]

end BurnsideModule

end TauCeti
