/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Bockstein.Basic
public import TauCeti.RingTheory.Regular.Tor

/-!
# The `Tor₁` term of the Bockstein triangle

Let `π` reduce a differential module `(M, d)` over a commutative ring `S` modulo an element `r`
acting injectively on `M`, onto `(P, q)`, as in
`TauCeti.Algebra.Homology.SquareZero.Bockstein.Basic`.
The Bockstein map `LinearMap.bockstein : H(q) → H(d)` takes its values in the `r`-torsion `H(d)[r]`
(`LinearMap.exact_bockstein_smul`). When `r` is moreover regular on `S`, that torsion is
`Tor₁^S(H(d), S ⧸ (r))` (`ModuleCat.torOneQuotientSpanSingletonIso`). This gives a map
`H(q) → Tor₁^S(H(d), S ⧸ (r))` (`LinearMap.bocksteinTorOneMap`), which is onto
(`LinearMap.bocksteinTorOneMap_surjective`) and whose kernel is the image of `H(d)`
(`LinearMap.exact_homologyMap_bocksteinTorOneMap`). Together with
`LinearMap.exact_smul_homologyMap` this is the universal coefficient sequence

`0 → H(d) ⧸ r H(d) → H(q) → Tor₁^S(H(d), S ⧸ (r)) → 0`.

Mathlib's `Tor` is defined for modules in the universe of the ring, so `S` and `M` live in one
universe here.

## Main definitions

* `LinearMap.bocksteinTorOneMap`: the map `H(q) → Tor₁^S(H(d), S ⧸ (r))`.

## Main results

* `LinearMap.coe_torOneQuotientSpanSingletonIso_bocksteinTorOneMap`: under the identification of
  `Tor₁` with `r`-torsion, it is the Bockstein map.
* `LinearMap.bocksteinTorOneMap_surjective`: it is onto.
* `LinearMap.exact_homologyMap_bocksteinTorOneMap`: a class of `H(q)` comes from `H(d)` exactly
  when its `Tor₁` class vanishes.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced Mathematics
  38, Cambridge University Press, 1994, Theorem 3.6.2 (the universal coefficient theorem).
-/

public section

open CategoryTheory Function

universe u

namespace LinearMap

variable {S M : Type u} {T P : Type*} [CommRing S] [Ring T] [AddCommGroup M] [Module S M]
  [AddCommGroup P] [Module T P] {σ : S →+* T} {d : M →ₗ[S] M} {q : P →ₗ[T] P}
  (hd : d ∘ₗ d = 0) (hq : q ∘ₗ q = 0) {r : S} (hrS : IsSMulRegular S r) (hr : IsSMulRegular M r)
  {π : M →ₛₗ[σ] P} (hπ : Surjective π) (hexact : Exact (r • · : M → M) π)
  (hπd : π ∘ₛₗ d = q ∘ₛₗ π)

/-- **The derived reduction modulo `r`.** The map `H(q) → Tor₁^S(H(d), S ⧸ (r))`: the Bockstein map
`LinearMap.bockstein`, whose values are the `r`-torsion of `H(d)`, followed by the identification
of that torsion with `Tor₁` (`ModuleCat.torOneQuotientSpanSingletonIso`). It is onto
(`LinearMap.bocksteinTorOneMap_surjective`), and its kernel is the image of `H(d)`
(`LinearMap.exact_homologyMap_bocksteinTorOneMap`). -/
noncomputable def bocksteinTorOneMap :
    q.homology hq →+
      ((Tor (ModuleCat.{u} S) 1).obj (ModuleCat.of S (d.homology hd))).obj
        (ModuleCat.of S (S ⧸ Ideal.span {r})) :=
  (ModuleCat.torOneQuotientSpanSingletonIso hrS
      (ModuleCat.of S (d.homology hd))).toLinearEquiv.symm.toAddMonoidHom.comp
    ((bockstein hd hq hr hπ hexact hπd).codRestrict (Submodule.torsionBy S _ r) fun x ↦
      (Submodule.mem_torsionBy_iff _ _).mpr <|
        (exact_bockstein_smul hd hq hr hπ hexact hπd _).mpr ⟨x, rfl⟩)

/-- The identification of `Tor₁` with the `r`-torsion of `H(d)`
(`ModuleCat.torOneQuotientSpanSingletonIso`) sends the `Tor₁` class of a class of `H(q)` to its
Bockstein. -/
@[simp]
theorem coe_torOneQuotientSpanSingletonIso_bocksteinTorOneMap (x : q.homology hq) :
    ((ModuleCat.torOneQuotientSpanSingletonIso hrS (ModuleCat.of S (d.homology hd))).toLinearEquiv
        (bocksteinTorOneMap hd hq hrS hr hπ hexact hπd x) : d.homology hd) =
      bockstein hd hq hr hπ hexact hπd x := by
  simp [bocksteinTorOneMap]

/-- The map `H(q) → Tor₁^S(H(d), S ⧸ (r))` is onto. -/
theorem bocksteinTorOneMap_surjective :
    Surjective (bocksteinTorOneMap hd hq hrS hr hπ hexact hπd) := by
  intro y
  set e :=
    (ModuleCat.torOneQuotientSpanSingletonIso hrS (ModuleCat.of S (d.homology hd))).toLinearEquiv
  obtain ⟨x, hx⟩ := (exact_bockstein_smul hd hq hr hπ hexact hπd _).mp
    ((Submodule.mem_torsionBy_iff _ _).mp (e y).property)
  exact ⟨x, e.injective <| Subtype.ext <|
    (coe_torOneQuotientSpanSingletonIso_bocksteinTorOneMap hd hq hrS hr hπ hexact hπd x).trans hx⟩

/-- **Exactness at `H(q)`, through `Tor₁`.** A class of `H(q)` comes from `H(d)` exactly when its
`Tor₁` class vanishes. -/
theorem exact_homologyMap_bocksteinTorOneMap :
    Exact (homologyMap π hd hq hπd) (bocksteinTorOneMap hd hq hrS hr hπ hexact hπd) := by
  intro x
  rw [← exact_homologyMap_bockstein hd hq hr hπ hexact hπd x,
    ← coe_torOneQuotientSpanSingletonIso_bocksteinTorOneMap hd hq hrS, ZeroMemClass.coe_eq_zero,
    LinearEquiv.map_eq_zero_iff]

end LinearMap
