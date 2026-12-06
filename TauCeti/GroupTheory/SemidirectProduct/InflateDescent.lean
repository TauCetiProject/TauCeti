/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm
public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot

/-!
# Inflation and twisted-norm descent from semidirect-product class functions

Let `K ≤ G` be a subgroup stable under an endomorphism `σ : G →* G`, let `Q` act on `N` via
`φ : Q →* MulAut N`, and let `red : K →* N` intertwine `σ` with `φ τ` for a fixed `τ : Q`.
Inflating a function `F : N → α` along `red` and extending by `0` outside `K` produces a
`red.ker`-bi-invariant function `TauCeti.inflateSubgroup K red F : G → α` supported on `K`.

On elements of `K`, the `m`-th power of `inl (red a) * inr τ` in `N ⋊[φ] Q` computes the reduction
of the `m`-th twisted norm `σ.twistedNorm m a`. Consequently, when `S : N ⋊[φ] Q → α` is
conjugation-invariant, inflating `x ↦ S (inl x * inr τ)` is invariant under twisted conjugation
`δ ↦ k⁻¹ * δ * σ k` by `k ∈ K`; when `S` descends over the coset of `τ` to `X` on `N^τ`
(`MonoidHom.DescendsOnCoset`), the inflated function matches the inflated descent on elements
whose `orderOf τ`-th twisted norm agrees with the base-changed element.

## Main definitions and results

* `TauCeti.inflateSubgroup`: inflation of `F : N → α` along `red : K →* N`, zero outside `K`.
* `TauCeti.inflateSubgroup_of_mem`, `TauCeti.inflateSubgroup_of_notMem`,
  `TauCeti.support_inflateSubgroup_subset`, `TauCeti.inflateSubgroup_mul_left_of_mem_ker`,
  `TauCeti.inflateSubgroup_mul_right_of_mem_ker`: evaluation, support, and `red.ker`-bi-invariance.
* `TauCeti.inl_red_mul_inr_pow_eq_twistedNorm`, `TauCeti.inl_red_mul_inr_pow_orderOf`: powers in
  `N ⋊[φ] Q` compute reductions of twisted norms.
* `TauCeti.inflateSubgroup_twistedConj`: twisted-conjugation invariance for class functions on
  `N ⋊[φ] Q`.
* `TauCeti.inflateSubgroup_eq_of_descendsOnCoset`,
  `TauCeti.inflateSubgroup_eq_inflateSubgroup_of_descendsOnCoset`: pointwise matching of inflated
  functions under coset descent.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/GaloisRep/BaseChange/ShintaniLift.lean` (`New.inflateConj`,
`New.exists_mk_reduceGL_pow_eq_mk_reduceGL_twistedNorm`, `New.isMatchingPairAbove_inflateConj`),
generalized from `GL_n` over local fields to arbitrary groups and equivariant reductions.
-/

public section

open SemidirectProduct

namespace TauCeti

section Inflate

variable {G N α : Type*} [Group G] [Group N] [Zero α] (K : Subgroup G) (red : K →* N) (F : N → α)

/-- Inflate a function `F : N → α` along `red : K →* N` to `G`, extending by `0` outside `K`. -/
noncomputable def inflateSubgroup (g : G) : α := by
  classical exact if hg : g ∈ K then F (red ⟨g, hg⟩) else 0

variable {K red F}

/-- On `g ∈ K`, `inflateSubgroup K red F g = F (red ⟨g, hg⟩)`. -/
@[simp]
theorem inflateSubgroup_of_mem {g : G} (hg : g ∈ K) :
    inflateSubgroup K red F g = F (red ⟨g, hg⟩) := by
  classical simp [inflateSubgroup, hg]

/-- Outside `K`, `inflateSubgroup K red F g = 0`. -/
@[simp]
theorem inflateSubgroup_of_notMem {g : G} (hg : g ∉ K) : inflateSubgroup K red F g = 0 := by
  classical simp [inflateSubgroup, hg]

/-- The support of `inflateSubgroup K red F` is contained in `K`. -/
theorem support_inflateSubgroup_subset : Function.support (inflateSubgroup K red F) ⊆ (K : Set G) :=
  fun _ hg ↦ by_contra fun hnot ↦ hg (inflateSubgroup_of_notMem hnot)

/-- Left multiplication by `k ∈ red.ker` leaves `inflateSubgroup K red F` unchanged. -/
theorem inflateSubgroup_mul_left_of_mem_ker {k : K} (hk : k ∈ red.ker) (g : G) :
    inflateSubgroup K red F (k * g) = inflateSubgroup K red F g := by
  by_cases hg : g ∈ K
  · have hkg : (k : G) * g ∈ K := mul_mem k.property hg
    rw [inflateSubgroup_of_mem hkg, inflateSubgroup_of_mem hg]
    have hmul : (⟨(k : G) * g, hkg⟩ : K) = k * ⟨g, hg⟩ := rfl
    rw [hmul, map_mul, MonoidHom.mem_ker.mp hk, one_mul]
  · rw [inflateSubgroup_of_notMem (fun h ↦ hg ((mul_mem_cancel_left k.property).mp h)),
      inflateSubgroup_of_notMem hg]

/-- Right multiplication by `k ∈ red.ker` leaves `inflateSubgroup K red F` unchanged. -/
theorem inflateSubgroup_mul_right_of_mem_ker {k : K} (hk : k ∈ red.ker) (g : G) :
    inflateSubgroup K red F (g * k) = inflateSubgroup K red F g := by
  by_cases hg : g ∈ K
  · have hgk : g * (k : G) ∈ K := mul_mem hg k.property
    rw [inflateSubgroup_of_mem hgk, inflateSubgroup_of_mem hg]
    have hmul : (⟨g * (k : G), hgk⟩ : K) = ⟨g, hg⟩ * k := rfl
    rw [hmul, map_mul, MonoidHom.mem_ker.mp hk, mul_one]
  · rw [inflateSubgroup_of_notMem (fun h ↦ hg ((mul_mem_cancel_right k.property).mp h)),
      inflateSubgroup_of_notMem hg]

end Inflate

section Descent

variable {G N Q α : Type*} [Group G] [Group N] [Group Q] {σ : G →* G} {K : Subgroup G}
  {φ : Q →* MulAut N} {τ : Q} {red : K →* N}
  (hK : ∀ g ∈ K, σ g ∈ K) (hred : ∀ k : K, red ⟨σ k, hK k k.property⟩ = φ τ (red k))

include hred in
/-- In `N ⋊[φ] Q`, the `m`-th power of `inl (red ⟨a, ha⟩) * inr τ` computes the reduction of
`σ.twistedNorm m a` over `τ ^ m`. -/
theorem inl_red_mul_inr_pow_eq_twistedNorm {a : G} (ha : a ∈ K) (m : ℕ) :
    (inl (red ⟨a, ha⟩) * inr τ : N ⋊[φ] Q) ^ m =
      inl (red ⟨σ.twistedNorm m a, σ.twistedNorm_mem hK ha m⟩) * inr (τ ^ m) := by
  rw [inl_mul_inr_pow]
  congr 2
  induction m with
  | zero =>
    have h0 : (⟨σ.twistedNorm 0 a, σ.twistedNorm_mem hK ha 0⟩ : K) = 1 :=
      Subtype.ext (MonoidHom.twistedNorm_zero σ a)
    rw [MonoidHom.twistedNorm_zero, h0, map_one]
  | succ m ih =>
    have hmul : (⟨σ.twistedNorm (m + 1) a, σ.twistedNorm_mem hK ha (m + 1)⟩ : K) =
        ⟨a, ha⟩ * ⟨σ (σ.twistedNorm m a), hK _ (σ.twistedNorm_mem hK ha m)⟩ :=
      Subtype.ext (MonoidHom.twistedNorm_succ σ m a)
    rw [hmul, map_mul, hred ⟨σ.twistedNorm m a, σ.twistedNorm_mem hK ha m⟩, ← ih,
      MonoidHom.twistedNorm_succ, MulEquiv.coe_toMonoidHom]

include hred in
/-- At exponent `orderOf τ`, `(inl (red ⟨a, ha⟩) * inr τ) ^ orderOf τ` equals
`inl (red ⟨σ.twistedNorm (orderOf τ) a, _⟩)`. -/
theorem inl_red_mul_inr_pow_orderOf {a : G} (ha : a ∈ K) :
    (inl (red ⟨a, ha⟩) * inr τ : N ⋊[φ] Q) ^ orderOf τ =
      inl (red ⟨σ.twistedNorm (orderOf τ) a, σ.twistedNorm_mem hK ha (orderOf τ)⟩) := by
  rw [inl_red_mul_inr_pow_eq_twistedNorm hK hred ha, pow_orderOf_eq_one, map_one, mul_one]

include hred in
/-- Inflating the `τ`-coset restriction of a conjugation-invariant function `S : N ⋊[φ] Q → α`
yields a function invariant under twisted conjugation `δ ↦ k⁻¹ * δ * σ k` by `k ∈ K`. -/
theorem inflateSubgroup_twistedConj [Zero α] {S : N ⋊[φ] Q → α}
    (hS : ∀ x y : N ⋊[φ] Q, S (y⁻¹ * x * y) = S x) {k : G} (hk : k ∈ K) (δ : G) :
    inflateSubgroup K red (fun x ↦ S (inl x * inr τ)) (k⁻¹ * δ * σ k) =
      inflateSubgroup K red (fun x ↦ S (inl x * inr τ)) δ := by
  have hσk : σ k ∈ K := hK k hk
  by_cases hδ : δ ∈ K
  · have hconj : k⁻¹ * δ * σ k ∈ K := mul_mem (mul_mem (inv_mem hk) hδ) hσk
    rw [inflateSubgroup_of_mem hconj, inflateSubgroup_of_mem hδ]
    have hmul : (⟨k⁻¹ * δ * σ k, hconj⟩ : K) =
        (⟨k, hk⟩ : K)⁻¹ * ⟨δ, hδ⟩ * ⟨σ k, hσk⟩ := rfl
    rw [hmul, red.map_mul, red.map_mul, red.map_inv, hred ⟨k, hk⟩]
    have hsem : ((inl (red ⟨k, hk⟩))⁻¹ * (inl (red ⟨δ, hδ⟩) * inr τ) * inl (red ⟨k, hk⟩) :
        N ⋊[φ] Q) = inl ((red ⟨k, hk⟩)⁻¹ * red ⟨δ, hδ⟩ * φ τ (red ⟨k, hk⟩)) * inr τ := by
      have h1 := inl_mul_inl_mul_inr_mul_inv (φ := φ) (red ⟨k, hk⟩)⁻¹ (red ⟨δ, hδ⟩) τ
      simpa [inv_inv, map_inv] using h1
    rw [← hsem]
    exact hS (inl (red ⟨δ, hδ⟩) * inr τ) (inl (red ⟨k, hk⟩))
  · have hnot : k⁻¹ * δ * σ k ∉ K := fun h ↦
      hδ ((mul_mem_cancel_left (inv_mem hk)).mp ((mul_mem_cancel_right hσk).mp h))
    rw [inflateSubgroup_of_notMem hnot, inflateSubgroup_of_notMem hδ]

include hred in
/-- If `S : N ⋊[φ] Q → α` descends to `X` on `N^τ`, then on `a ∈ K` whose `orderOf τ`-th twisted
norm equals `g` with `red g ∈ N^τ`, the inflated function agrees with `X (red g)`. -/
theorem inflateSubgroup_eq_of_descendsOnCoset [Zero α] {S : N ⋊[φ] Q → α}
    {X : fixedSubgroup (φ τ).toMonoidHom → α} (hdesc : φ.DescendsOnCoset τ S X)
    {a g : G} (ha : a ∈ K) (hnorm : σ.twistedNorm (orderOf τ) a = g)
    (hfix : red ⟨g, hnorm ▸ σ.twistedNorm_mem hK ha (orderOf τ)⟩ ∈
      fixedSubgroup (φ τ).toMonoidHom) :
    inflateSubgroup K red (fun x ↦ S (inl x * inr τ)) a =
      X ⟨red ⟨g, hnorm ▸ σ.twistedNorm_mem hK ha (orderOf τ)⟩, hfix⟩ := by
  rw [inflateSubgroup_of_mem ha]
  refine (MonoidHom.descendsOnCoset_iff_forall.mp hdesc) (inl (red ⟨a, ha⟩) * inr τ) _ (by simp) ?_
  simpa [hnorm] using inl_red_mul_inr_pow_orderOf hK hred ha

include hred in
/-- Pointwise matching of inflated functions across a homomorphism `bc : G' →* G` compatible with
reductions `red' : H →* N₀` and `emb : N₀ →* N^τ` when `a ∈ K ↔ g ∈ H` and
`σ.twistedNorm (orderOf τ) a = bc g`. -/
theorem inflateSubgroup_eq_inflateSubgroup_of_descendsOnCoset [Zero α] {G' N₀ : Type*} [Group G']
    [Group N₀] {H : Subgroup G'} {bc : G' →* G} {red' : H →* N₀}
    {emb : N₀ →* fixedSubgroup (φ τ).toMonoidHom}
    (hbc : ∀ h : H, bc h ∈ K)
    (hemb : ∀ h : H, red ⟨bc h, hbc h⟩ = (emb (red' h) : N))
    {S : N ⋊[φ] Q → α} {X : fixedSubgroup (φ τ).toMonoidHom → α}
    (hdesc : φ.DescendsOnCoset τ S X) {g : G'} {a : G}
    (hmem : a ∈ K ↔ g ∈ H) (hnorm : σ.twistedNorm (orderOf τ) a = bc g) :
    inflateSubgroup K red (fun x ↦ S (inl x * inr τ)) a =
      inflateSubgroup H red' (fun y ↦ X (emb y)) g := by
  by_cases ha : a ∈ K
  · have hg : g ∈ H := hmem.mp ha
    have hfix : red ⟨bc g, hnorm ▸ σ.twistedNorm_mem hK ha (orderOf τ)⟩ ∈
        fixedSubgroup (φ τ).toMonoidHom := by
      rw [hemb ⟨g, hg⟩]; exact (emb (red' ⟨g, hg⟩)).property
    rw [inflateSubgroup_eq_of_descendsOnCoset hK hred hdesc ha hnorm hfix,
      inflateSubgroup_of_mem hg]
    exact congrArg X (Subtype.ext (hemb ⟨g, hg⟩))
  · rw [inflateSubgroup_of_notMem ha, inflateSubgroup_of_notMem (hmem.not.mp ha)]

end Descent

end TauCeti
