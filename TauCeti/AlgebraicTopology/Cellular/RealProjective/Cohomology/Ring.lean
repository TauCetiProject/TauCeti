/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Pow
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Inclusion
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Orientation
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Dimension.FinrankOne

/-!
# The mod `2` cohomology ring of real projective space

Let `a` be a class spanning `H¹(RPᴺ; 𝔽₂)`: for `N ≥ 1` this group is `𝔽₂` and `a` is its nonzero
class (`TauCeti.RealProjectiveSpace.span_singleton_eq_top_iff`), while for `N = 0` it vanishes and
`a = 0`. This file proves that the powers `aᵈ` are nonzero for every `d ≤ N`
(`TauCeti.RealProjectiveSpace.of_one_pow_ne_zero`), so that they span the one-dimensional groups
`Hᵈ(RPᴺ; 𝔽₂)`, while `aᵈ = 0` for `d > N` because the cohomology of `RPᴺ` vanishes above its
dimension. Equivalently, the cohomology ring is a truncated polynomial ring
(Hatcher, Theorem 3.12):

`H*(RPᴺ; 𝔽₂) ≅ 𝔽₂[a] / (a ^ (N + 1))`

(`TauCeti.RealProjectiveSpace.singularCohomologyAlgEquiv`). The ring is the direct sum
`⨁ d, Hᵈ(RPᴺ; 𝔽₂)` with the cup product (`TopCat.singularCohomologyGRing`), and the cohomology is
that of singular chains with coefficients in `𝔽₂`
(`TauCeti.RealProjectiveSpace.ModTwoCohomology`).

## The argument

The additive structure is known: `Hᵈ(RPᴺ; 𝔽₂)` is one-dimensional for `d ≤ N` and vanishes above
(`TauCeti.RealProjectiveSpace.finrank_singularCohomology_of_two_eq_zero`), and for `N ≥ 2` the
square `a ⌣ a` is nonzero (`TauCeti.RealProjectiveSpace.singularCup_self_eq_zero_iff`). Three
inputs determine the products.

* **Restriction.** The inclusion `RPⁿ → RPⁿ⁺¹` is injective on `Hᵐ` for `m ≤ n`
  (`TauCeti.RealProjectiveSpace.mono_singularCohomologyMap_inclusion`). In degree one it carries
  the nonzero class to the nonzero class, so a nonzero power of the class of `RPⁿ` makes the same
  power of the class of `RPⁿ⁺¹` nonzero, and conversely in degrees at most `n`.
* **Poincaré duality for odd `N`.** For odd `N` the manifold `RPᴺ` is orientable
  (`TauCeti.RealProjectiveSpace.nonempty_homologicalOrientation_projectivization_iff`), so the cup
  pairing `Hᵖ(RPᴺ; 𝔽₂) × H^q(RPᴺ; 𝔽₂) → 𝔽₂` against its fundamental class is nondegenerate for
  `p + q = N`
  (`TauCeti.HomologicalOrientation.nondegenerate_singularCupPairing_fundamentalClassOver`): a
  nonzero class of degree `N - 2` has a nonzero cup product with some class of degree two, which
  is a multiple of `a²`.
* **Induction over odd `N`.** If `a^(N - 2) ≠ 0` on `RPᴺ⁻²`, restriction gives `a^(N - 2) ≠ 0` on
  `RPᴺ`, and duality gives `a^(N - 2) ⌣ a² = aᴺ ≠ 0`. For even `N`, the top power `aᴺ` is nonzero on
  `RPᴺ⁺¹`, and restriction to `RPᴺ` is injective in degree `N`.

Duality is used only for odd `N`, where the integral orientation provides the fundamental class.
For even `N` the manifold `RPᴺ` is not orientable and its top power is detected from `RPᴺ⁺¹`.
For `N = 0` the only power is `a⁰ = 1`, which is nonzero because pulling back along a constant map
`RP¹ → RP⁰` is a ring map to the nonzero cohomology ring of `RP¹`.

## Main results

* `TauCeti.RealProjectiveSpace.span_singleton_eq_top_iff`: for `N ≥ 1`, `a` spans `H¹(RPᴺ; 𝔽₂)`
  exactly when `a ≠ 0`.
* `TauCeti.RealProjectiveSpace.of_one_pow_ne_zero`: `aᵈ ≠ 0` for `d ≤ N`.
* `TauCeti.RealProjectiveSpace.of_one_pow_eq_zero_iff`: `aᵈ = 0` exactly when `N < d`.
* `TauCeti.RealProjectiveSpace.span_singularCohomologyOnePow_eq_top`: the cup power `aᵈ`
  (`TopCat.singularCohomologyOnePow`) spans `Hᵈ(RPᴺ; 𝔽₂)` for `d ≤ N`.
* `TauCeti.RealProjectiveSpace.singularCohomologyAlgEquiv`:
  `𝔽₂[X] / (X ^ (N + 1)) ≃ₐ[𝔽₂] H*(RPᴺ; 𝔽₂)`, sending `X` to `a`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Theorem 3.12, and Section 3.3, Proposition 3.38 (the nondegeneracy of the cup
  pairing of a closed manifold over a field).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Polynomial Module
open scoped LinearAlgebra.Projectivization

namespace TauCeti.RealProjectiveSpace

variable {N : ℕ}

/-- The cohomology `Hᵈ(RPᴺ; 𝔽₂)` of `RPᴺ` with coefficients in `𝔽₂`, as a type: the graded piece of
degree `d` of the mod `2` cohomology ring `⨁ d, Hᵈ(RPᴺ; 𝔽₂)` (`TopCat.singularCohomologyGRing`). -/
abbrev ModTwoCohomology (N d : ℕ) : Type :=
  (TopCat.of (RealProjectiveSpace N)).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) d

/-! ### Preliminaries -/

/-- The power `aᵈ` of a class of degree one is its own component of degree `d`: the case of
`DirectSum.of_pow_eq_of_apply` for `RPᴺ`, with the degree `d • 1` of the power rewritten to `d`. -/
private theorem of_one_pow_eq_of (a : ModTwoCohomology N 1) (d : ℕ) :
    DirectSum.of (ModTwoCohomology N) 1 a ^ d =
      DirectSum.of (ModTwoCohomology N) d ((DirectSum.of (ModTwoCohomology N) 1 a ^ d) d) := by
  have := DirectSum.of_pow_eq_of_apply a d
  rwa [smul_eq_mul, mul_one] at this

/-- A nonzero power `aᵈ` of a class of degree one has a nonzero component of degree `d`. -/
private theorem of_one_pow_apply_ne_zero {a : ModTwoCohomology N 1} {d : ℕ}
    (h : DirectSum.of (ModTwoCohomology N) 1 a ^ d ≠ 0) :
    (DirectSum.of (ModTwoCohomology N) 1 a ^ d) d ≠ 0 := fun h0 ↦
  h (by rw [of_one_pow_eq_of, h0, map_zero])

/-- The cohomology `Hᵈ(RPᴺ; 𝔽₂)` vanishes above the dimension `N`. The unit `𝟙_` of
`ModuleCat (ZMod 2)` is by definition `ModuleCat.of (ZMod 2) (ZMod 2)`, the coefficient ring of
`TauCeti.RealProjectiveSpace.subsingleton_singularCohomology_of_lt`. -/
private theorem ModTwoCohomology.eq_zero_of_lt {d : ℕ} (hd : N < d) (x : ModTwoCohomology N d) :
    x = 0 :=
  (subsingleton_singularCohomology_of_lt (k := ZMod 2) (.inl (by decide)) _ hd).elim x 0

/-- The cohomology of `RPᴺ` with coefficients in `𝔽₂` is one-dimensional in every degree `d ≤ N`. -/
private theorem finrank_singularCohomology {d : ℕ} (hd : d ≤ N) :
    finrank (ZMod 2) (ModTwoCohomology N d) = 1 := by
  have := finrank_singularCohomology_of_two_eq_zero (N := N) (k := ZMod 2) (by decide) d
  rwa [ite_eq_left_iff.2 (fun h ↦ absurd hd h)] at this

/-- For `N ≥ 1`, the group `H¹(RPᴺ; 𝔽₂)` has a nonzero class. -/
private theorem exists_ne_zero (hN : 1 ≤ N) :
    ∃ a : ModTwoCohomology N 1, a ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (R := ZMod 2)
    ((finrank_singularCohomology (N := N) hN).symm ▸ Nat.one_pos)
  exact exists_ne 0

/-- For `N ≥ 1`, a class `a ∈ H¹(RPᴺ; 𝔽₂)` spans this one-dimensional group exactly when it is
nonzero. -/
theorem span_singleton_eq_top_iff (hN : 1 ≤ N) {a : ModTwoCohomology N 1} :
    Submodule.span (ZMod 2) {a} = ⊤ ↔ a ≠ 0 :=
  span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one (finrank_singularCohomology hN) a

/-! ### Restriction along `RPⁿ ⊆ RPⁿ⁺¹` -/

/-- Restricting along the inclusion `RPⁿ → RPⁿ⁺¹` carries the `d`-th power of a degree-one class
to the `d`-th power of its restriction. -/
private theorem singularCohomologyAlgHom_inclusion_of_one_pow (n : ℕ)
    (a : ModTwoCohomology (n + 1) 1) (d : ℕ) :
    TopCat.singularCohomologyAlgHom (TopCat.ofHom (inclusion n))
        (DirectSum.of (ModTwoCohomology (n + 1)) 1 a ^ d) =
      DirectSum.of (ModTwoCohomology n) 1
        (TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) 1 a) ^ d := by
  rw [map_pow, TopCat.singularCohomologyAlgHom_of]

/-- Restriction along the inclusion `RPⁿ → RPⁿ⁺¹` is injective on `Hᵐ(-; 𝔽₂)` for `m ≤ n`. -/
private theorem injective_singularCohomologyMap_inclusion (n : ℕ) {m : ℕ} (hm : m ≤ n) :
    Function.Injective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (TopCat.ofHom (inclusion n)) m) :=
  (ModuleCat.mono_iff_injective _).1
    (mono_singularCohomologyMap_inclusion n (ZMod 2) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) hm)

/-- Restriction along `RPⁿ → RPⁿ⁺¹` keeps a nonzero class of degree `m ≤ n` nonzero. -/
private theorem singularCohomologyMap_inclusion_ne_zero {n m : ℕ} (hm : m ≤ n)
    {a : ModTwoCohomology (n + 1) m} (ha : a ≠ 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) m a ≠ 0 :=
  fun h ↦ ha (injective_singularCohomologyMap_inclusion n hm (h.trans (map_zero _).symm))

/-- A nonzero power of the restriction of a class to `RPⁿ` is the restriction of a nonzero power. -/
private theorem of_one_pow_ne_zero_of_inclusion (n : ℕ)
    {a : ModTwoCohomology (n + 1) 1} {d : ℕ}
    (h : DirectSum.of (ModTwoCohomology n) 1
      (TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) 1 a) ^ d ≠ 0) :
    DirectSum.of (ModTwoCohomology (n + 1)) 1 a ^ d ≠ 0 := fun ha ↦ h <| by
  rw [← singularCohomologyAlgHom_inclusion_of_one_pow, ha, map_zero]

/-- Conversely, in degrees `d ≤ n` a nonzero power on `RPⁿ⁺¹` restricts to a nonzero power on
`RPⁿ`, since restriction is injective in these degrees. -/
private theorem of_one_pow_inclusion_ne_zero (n : ℕ)
    {a : ModTwoCohomology (n + 1) 1} {d : ℕ}
    (hd : d ≤ n) (h : DirectSum.of (ModTwoCohomology (n + 1)) 1 a ^ d ≠ 0) :
    DirectSum.of (ModTwoCohomology n) 1
      (TopCat.singularCohomologyMap (TopCat.ofHom (inclusion n)) 1 a) ^ d ≠ 0 := by
  rw [← singularCohomologyAlgHom_inclusion_of_one_pow, of_one_pow_eq_of,
    TopCat.singularCohomologyAlgHom_of]
  rw [of_one_pow_eq_of] at h
  refine fun h' ↦ h ?_
  rw [injective_singularCohomologyMap_inclusion n hd
    ((DirectSum.of_injective d).eq_iff.1 (h'.trans (map_zero _).symm) |>.trans (map_zero _).symm),
    map_zero]

/-! ### Poincaré duality on `RPᴺ` for odd `N` -/

/-- **The cup pairing of `RPᴺ` is nondegenerate for odd `N`**: a nonzero class `y ∈ Hᵖ(RPᴺ; 𝔽₂)`
has a nonzero cup product with some class of degree `q = N - p`. The integral orientation of
`ℝℙᴺ = ℙ ℝ (Fin (N + 1) → ℝ)` gives a fundamental class over `𝔽₂`, against which the cup pairing
is nondegenerate, and the homeomorphism of `RPᴺ` with `ℝℙᴺ` transports it. -/
private theorem exists_singularCup_ne_zero_of_odd (hN : Odd N) {p q : ℕ} (h : p + q = N)
    {y : ModTwoCohomology N p} (hy : y ≠ 0) :
    ∃ z : ModTwoCohomology N q,
      (TopCat.of (RealProjectiveSpace N)).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom p q N h y z ≠
        0 := by
  obtain ⟨o⟩ := nonempty_homologicalOrientation_projectivization_iff.2 (Or.inr hN)
  have := (homeomorphProjectivization N).compactSpace
  -- Pullback along the homeomorphism `e : RPᴺ ≃ ℝℙᴺ` is an isomorphism `φ m` in every degree.
  let e := (homeomorphProjectivization N).toHomotopyEquiv
  let φ (m : ℕ) := e.singularCohomologyIso (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
    (𝟙_ (ModuleCat.{0} (ZMod 2))) m
  have hy' : (φ p).inv y ≠ 0 := fun h0 ↦ hy (by rw [← Iso.inv_hom_id_apply (φ p) y, h0, map_zero])
  obtain ⟨z', hz'⟩ : ∃ z', (TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ))).singularCupPairing (ZMod 2) h
      (o.fundamentalClassOver (Module.finrank_fin_fun ℝ) (ZMod 2)) ((φ p).inv y) z' ≠ 0 := by
    by_contra! H
    exact hy' ((o.nondegenerate_singularCupPairing_fundamentalClassOver
      (Module.finrank_fin_fun ℝ) h).1 _ H)
  refine ⟨(φ q).hom z', fun hc ↦ hz' ?_⟩
  have hc' : (φ N).hom ((TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ))).singularCup (ZMod 2) (λ_ _).inv
      (λ_ _).hom p q N h ((φ p).inv y) z') = 0 := by
    rw [← Iso.inv_hom_id_apply (φ p) y] at hc
    simp only [φ, ContinuousMap.HomotopyEquiv.singularCohomologyIso_hom] at hc ⊢
    rwa [← TopCat.singularCup_naturality]
  rw [TopCat.singularCupPairing_apply, ← Iso.hom_inv_id_apply (φ N) (TopCat.singularCup _ _ _ _ _ _
    _ _ ((φ p).inv y) z'), hc', map_zero, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-! ### The powers of the degree-one class -/

/-- For odd `N`, the top power `aᴺ` of a nonzero class `a ∈ H¹(RPᴺ; 𝔽₂)` is nonzero. -/
private theorem of_one_pow_self_ne_zero_of_odd :
    ∀ {N : ℕ}, Odd N → ∀ {a : ModTwoCohomology N 1}, a ≠ 0 →
      DirectSum.of (ModTwoCohomology N) 1 a ^ N ≠ 0
  | 0, hN, _, _ => absurd hN (by decide)
  | 1, _, a, ha => by
    rw [pow_one]
    exact fun h ↦ ha ((DirectSum.of_injective 1).eq_iff.1 (h.trans (map_zero _).symm))
  | M + 2, hN, a, ha => by
    have hM : Odd M := by simpa [Nat.odd_add] using hN
    -- Restrict `a` along `RPᴹ → RPᴹ⁺¹ → RPᴹ⁺²`; both restrictions are nonzero in degree one.
    have ha₀ := singularCohomologyMap_inclusion_ne_zero hM.pos
      (singularCohomologyMap_inclusion_ne_zero (n := M + 1) (by omega) ha)
    -- By induction `aᴹ ≠ 0` on `RPᴹ`, hence on `RPᴹ⁺²`.
    have hpow : DirectSum.of (ModTwoCohomology (M + 2)) 1 a ^ M ≠ 0 :=
      of_one_pow_ne_zero_of_inclusion (M + 1) (of_one_pow_ne_zero_of_inclusion M
        (of_one_pow_self_ne_zero_of_odd hM ha₀))
    -- Duality pairs the nonzero class `aᴹ` with a class of degree two, a multiple of `a²`.
    obtain ⟨z, hz⟩ := exists_singularCup_ne_zero_of_odd hN rfl (of_one_pow_apply_ne_zero hpow)
    have hsq : (TopCat.of (RealProjectiveSpace (M + 2))).singularCup (ZMod 2) (λ_ _).inv
        (λ_ _).hom 1 1 2 rfl a a ≠ 0 :=
      fun h0 ↦ ha ((singularCup_self_eq_zero_iff (by omega)).1 h0)
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ZMod 2) _ hsq).1
      (finrank_singularCohomology (N := M + 2) (by omega)) z
    have hx2 : DirectSum.of (ModTwoCohomology (M + 2)) 2
        ((TopCat.of (RealProjectiveSpace (M + 2))).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom
          1 1 2 rfl a a) = DirectSum.of (ModTwoCohomology (M + 2)) 1 a ^ 2 :=
      (TopCat.of_mul_of_singularCohomology _ a a).symm.trans (pow_two _).symm
    -- So `aᴹ ⌣ (c • a²) = c • a^(M + 2)` is nonzero.
    have hprod : DirectSum.of (ModTwoCohomology (M + 2)) (M + 2)
        ((TopCat.of (RealProjectiveSpace (M + 2))).singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom
          M 2 (M + 2) rfl ((DirectSum.of (ModTwoCohomology (M + 2)) 1 a ^ M) M)
          (c • (TopCat.of (RealProjectiveSpace (M + 2))).singularCup (ZMod 2) (λ_ _).inv
            (λ_ _).hom 1 1 2 rfl a a)) =
        c • DirectSum.of (ModTwoCohomology (M + 2)) 1 a ^ (M + 2) := by
      rw [← TopCat.of_mul_of_singularCohomology, ← of_one_pow_eq_of, DirectSum.of_smul, hx2,
        mul_smul_comm, ← pow_add]
    intro h0
    rw [h0, smul_zero] at hprod
    exact hz ((DirectSum.of_injective (M + 2)).eq_iff.1 (hprod.trans (map_zero _).symm))

/-- **The powers of the generator of `H¹(RPᴺ; 𝔽₂)` are nonzero up to the dimension.** For a class
`a` spanning `H¹(RPᴺ; 𝔽₂)` (for `N ≥ 1`, the nonzero class:
`TauCeti.RealProjectiveSpace.span_singleton_eq_top_iff`) and every `d ≤ N`, the power `aᵈ` in the
mod `2` cohomology ring of `RPᴺ` is nonzero. -/
theorem of_one_pow_ne_zero
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) {d : ℕ} (hd : d ≤ N) :
    DirectSum.of (ModTwoCohomology N) 1 a ^ d ≠ 0 := by
  rcases N with _ | N
  · -- On `RP⁰` only `d = 0` occurs. A ring map from the cohomology ring of `RP⁰` to the nontrivial
    -- one of `RP¹`, pulling back along a constant map, shows `1 ≠ 0`.
    obtain rfl : d = 0 := by omega
    obtain ⟨b, hb⟩ := exists_ne_zero (N := 1) le_rfl
    rw [pow_zero]
    intro h1
    have h1' := congrArg (TopCat.singularCohomologyAlgHom
      (TopCat.ofHom (ContinuousMap.const (RealProjectiveSpace 1) default))) h1
    rw [map_one, map_zero] at h1'
    apply of_one_pow_self_ne_zero_of_odd odd_one hb
    rw [← one_mul (_ ^ 1), h1', zero_mul]
  have ha' : a ≠ 0 := (span_singleton_eq_top_iff (by omega)).1 ha
  -- It suffices to show that the top power `aᴺ` is nonzero.
  suffices h : DirectSum.of (ModTwoCohomology (N + 1)) 1 a ^ (N + 1) ≠ 0 by
    have hsplit : DirectSum.of (ModTwoCohomology (N + 1)) 1 a ^ (N + 1) =
        DirectSum.of (ModTwoCohomology (N + 1)) 1 a ^ d *
          DirectSum.of (ModTwoCohomology (N + 1)) 1 a ^ (N + 1 - d) :=
      by rw [← pow_add, Nat.add_sub_cancel' hd]
    rw [hsplit] at h
    exact left_ne_zero_of_mul h
  rcases Nat.even_or_odd (N + 1) with hN | hN
  · -- `aᴺ⁺¹` is nonzero on `RPᴺ⁺²`, and restriction to `RPᴺ⁺¹` is injective in degree `N + 1`.
    obtain ⟨b, hb⟩ := exists_ne_zero (N := N + 1 + 1) (by omega)
    have htop := of_one_pow_self_ne_zero_of_odd (N := N + 1 + 1) hN.add_one hb
    rw [pow_succ] at htop
    have hb' := of_one_pow_inclusion_ne_zero (N + 1) le_rfl (left_ne_zero_of_mul htop)
    -- The restriction of `b` is a multiple `c • a` of the spanning class `a`.
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (ha ▸ Submodule.mem_top :
      TopCat.singularCohomologyMap (TopCat.ofHom (inclusion (N + 1))) 1 b ∈
        Submodule.span (ZMod 2) {a})
    rw [← hc, DirectSum.of_smul, smul_pow] at hb'
    exact fun h0 ↦ hb' (by rw [h0, smul_zero])
  · exact of_one_pow_self_ne_zero_of_odd hN ha'

/-- The powers of any class of `H¹(RPᴺ; 𝔽₂)` vanish above the dimension `N`, since the cohomology
of `RPᴺ` does. -/
theorem of_one_pow_eq_zero
    (a : ModTwoCohomology N 1) {d : ℕ} (hd : N < d) :
    DirectSum.of (ModTwoCohomology N) 1 a ^ d = 0 := by
  rw [of_one_pow_eq_of, ModTwoCohomology.eq_zero_of_lt hd ((DirectSum.of _ 1 a ^ d) d), map_zero]

/-- For a class `a` spanning `H¹(RPᴺ; 𝔽₂)`, the power `aᵈ` vanishes exactly when `d > N`. -/
theorem of_one_pow_eq_zero_iff
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) {d : ℕ} :
    DirectSum.of (ModTwoCohomology N) 1 a ^ d = 0 ↔ N < d :=
  ⟨fun h ↦ not_le.1 fun hd ↦ of_one_pow_ne_zero ha hd h, of_one_pow_eq_zero a⟩

/-! ### The cohomology ring -/

/-- The polynomials in a class `a` spanning `H¹(RPᴺ; 𝔽₂)` exhaust the cohomology ring: every class
of degree `d ≤ N` is a multiple of `aᵈ`, and there are no classes above degree `N`. -/
theorem surjective_aeval_of_one
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    Function.Surjective (aeval (R := ZMod 2) (DirectSum.of (ModTwoCohomology N) 1 a)) := by
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of d g =>
    by_cases hd : d ≤ N
    · obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ZMod 2) _
        (of_one_pow_apply_ne_zero (of_one_pow_ne_zero ha hd))).1 (finrank_singularCohomology hd) g
      exact ⟨c • X ^ d, by rw [map_smul, aeval_X_pow, DirectSum.of_smul, ← of_one_pow_eq_of]⟩
    · rw [ModTwoCohomology.eq_zero_of_lt (not_le.1 hd) g, map_zero]
      exact ⟨0, map_zero _⟩
  | add y z hy hz =>
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, map_add _ _ _⟩

/-- The relations among the powers of a class `a` spanning `H¹(RPᴺ; 𝔽₂)` are the multiples of
`a ^ (N + 1) = 0`: the kernel of evaluation at `a` is generated by `X ^ (N + 1)`. -/
theorem ker_aeval_of_one
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    RingHom.ker (aeval (R := ZMod 2) (DirectSum.of (ModTwoCohomology N) 1 a)) =
      Ideal.span {X ^ (N + 1)} := by
  have hmon : (X ^ (N + 1) : (ZMod 2)[X]).Monic := monic_X_pow _
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hp
    rw [← modByMonic_eq_zero_iff_dvd hmon]
    have hdeg : (p %ₘ X ^ (N + 1)).natDegree < N + 1 := by
      simpa using natDegree_modByMonic_lt p hmon fun h ↦ by
        simpa using congrArg natDegree h
    have hr : aeval (DirectSum.of (ModTwoCohomology N) 1 a) (p %ₘ X ^ (N + 1)) = 0 := by
      rw [modByMonic_eq_sub_mul_div p (X ^ (N + 1)), map_sub, map_mul, hp, aeval_X_pow,
        of_one_pow_eq_zero a (Nat.lt_succ_self N), zero_mul, sub_zero]
    -- Reading off the component of degree `d ≤ N` of `∑ i, rᵢ • aⁱ` gives `r_d • aᵈ = 0`.
    ext d
    rw [coeff_zero]
    by_cases hd : d ≤ N
    · have hc := congrArg (fun x ↦ x d) hr
      simp only [aeval_eq_sum_range' hdeg, DirectSum.sum_apply, DirectSum.smul_apply,
        DirectSum.zero_apply] at hc
      rw [Finset.sum_eq_single d (fun i _ hi ↦ by
          rw [of_one_pow_eq_of a i, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi), smul_zero])
        (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hd)) h)] at hc
      exact (smul_eq_zero.1 hc).resolve_right (of_one_pow_apply_ne_zero (of_one_pow_ne_zero ha hd))
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨q, rfl⟩
    rw [map_mul, aeval_X_pow, of_one_pow_eq_zero a (Nat.lt_succ_self N), zero_mul]

/-- **The mod `2` cohomology ring of `RPᴺ` is a truncated polynomial ring** (Hatcher, Theorem 3.12):
for a class `a` spanning `H¹(RPᴺ; 𝔽₂)` (for `N ≥ 1`, the nonzero class), evaluating polynomials at
`a` is an isomorphism of `𝔽₂`-algebras `𝔽₂[X] / (X ^ (N + 1)) ≃ H*(RPᴺ; 𝔽₂)`. -/
def singularCohomologyAlgEquiv
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) :
    ((ZMod 2)[X] ⧸ Ideal.span {(X : (ZMod 2)[X]) ^ (N + 1)}) ≃ₐ[ZMod 2]
      ⨁ d, ModTwoCohomology N d :=
  (Ideal.quotientEquivAlgOfEq (ZMod 2) (ker_aeval_of_one ha).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_aeval_of_one ha))

/-- The isomorphism `𝔽₂[X] / (X ^ (N + 1)) ≃ H*(RPᴺ; 𝔽₂)` evaluates a polynomial at `a`. -/
@[simp]
theorem singularCohomologyAlgEquiv_mk
    {a : ModTwoCohomology N 1} (ha : Submodule.span (ZMod 2) {a} = ⊤) (p : (ZMod 2)[X]) :
    singularCohomologyAlgEquiv ha (Ideal.Quotient.mk _ p) =
      aeval (DirectSum.of (ModTwoCohomology N) 1 a) p := by
  rw [singularCohomologyAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

/-! ### Cup powers -/

/-- On `RPᴺ`, the cup powers `aᵈ` of a class `a` spanning `H¹(RPᴺ; 𝔽₂)` are nonzero for `d ≤ N`. -/
theorem singularCohomologyOnePow_ne_zero {a : ModTwoCohomology N 1}
    (ha : Submodule.span (ZMod 2) {a} = ⊤) {d : ℕ} (hd : d ≤ N) :
    TopCat.singularCohomologyOnePow a d ≠ 0 := fun h ↦
  of_one_pow_ne_zero ha hd (by rw [← TopCat.of_singularCohomologyOnePow, h, map_zero])

/-- On `RPᴺ`, the cup power `aᵈ` of a class `a` spanning `H¹(RPᴺ; 𝔽₂)` spans `Hᵈ(RPᴺ; 𝔽₂)` for
`d ≤ N`. -/
theorem span_singularCohomologyOnePow_eq_top {a : ModTwoCohomology N 1}
    (ha : Submodule.span (ZMod 2) {a} = ⊤) {d : ℕ} (hd : d ≤ N) :
    Submodule.span (ZMod 2) {TopCat.singularCohomologyOnePow a d} = ⊤ :=
  (span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one (finrank_singularCohomology hd) _).2
    (singularCohomologyOnePow_ne_zero ha hd)

end TauCeti.RealProjectiveSpace
