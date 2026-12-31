/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Topology
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Uniqueness
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter

/-!
# Twisting a pinned action by a cocharacter

Let `Q` act on a reductive group `G` over `k` by automorphisms that preserve a pinning, and let `y`
be a cocharacter of the torus that is fixed by `Q`. For a character `κ : Q → kˣ`, the map
`q ↦ y(κ q)` is a crossed cocycle with values in `G(k)`. The corresponding twist of the action, in
which `q` acts by `Ad(y(κ q)) ∘ q`, agrees with the given action on the torus, preserves the Borel
subgroup, and sends the simple root vector `X_i` to `κ(q) ^ ⟨α_i, y⟩ • X_{q i}`. Over a domain of
characteristic zero these properties characterize the twist.

The main case is the sum `y = 2ρ^∨` of the positive coroots, which is fixed by every automorphism
that preserves the base. Here all pairings `⟨α_i, 2ρ^∨⟩` are `2`, so the twisted action sends `X_i`
to `κ(q) ^ 2 • X_{q i}`. In geometric Satake `G` is the dual group and `Q` is the Weil group. The
action on `G` that comes from the cohomology of the affine Grassmannian agrees with the pinned
action on the torus and scales the simple root vectors by the cyclotomic character. Over a domain of
characteristic zero, a square root `κ` of the cyclotomic character therefore writes it as a twist of
the pinned action, also when `ρ^∨` is not a cocharacter of `G`. Over a domain, the twist does not
depend on the choice of the square root: two square roots differ by a character `ε` with values
`±1`, and the points `2ρ^∨(ε)` are central.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.cocharacterCocycle`: the crossed cocycle
  `q ↦ y(κ q)`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.cocharacterTwist`: the twist of the action by
  this cocycle.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.twoWeylTwist`: the twist for `y = 2ρ^∨`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.pointsAction_cocharacterTwist_torusPoints`,
  `cocharacterTwist_mem_borel_iff` and `dualCotangentMap_cocharacterTwist_simpleRootVector`:
  the twisted action on the torus, on the Borel subgroup and on the simple root vectors.
* `cocharacterTwist_eq_cocharacterTwist_iff_isCentralPoint`, in the same namespace: two twists agree
  exactly when the quotients of the values of their cocycles are central.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.eq_twoWeylTwist`: an action that agrees with the
  pinned action on the torus and sends `X_i` to `κ(q) ^ 2 • X_{q i}` is the twist by `2ρ^∨(κ)`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.twoWeylTwist_eq_of_sq_eq`: the twist by
  `2ρ^∨(κ)` depends only on `κ ^ 2`.
* `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_cocharacterPoints_twoWeylVector`: the point
  `2ρ^∨(ε)` is central if `ε ^ 2 = 1`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Theorem VI.11.1.
* T. Richarz, *A new approach to the geometric Satake equivalence*, Doc. Math. 19 (2014),
  209–246, Proposition 5.6 and Corollary 5.8.
-/

public section

noncomputable section

open CategoryTheory WithConv TauCeti.CommHopfAlgCat RootPairing

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

namespace PinnedAction

section Connected

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} {M : p.torus.RootModel p.borel b}
  {Q : Type*} [Monoid Q] {a : Q →* b.basedAut} (L : M.PinnedAction a)

/-! ### The twist by an invariant cocharacter -/

section Cocharacter

variable {y : Y} (hy : ∀ q x, P.toLinearMap ((a q : P.Aut) • x) y = P.toLinearMap x y)

include hy in
/-- The points of a cocharacter fixed by the based action are fixed by the pinned action. -/
theorem pointsAction_cocharacterPoints_eq_self {R : Type*} [CommRing R] [Algebra k R] (q : Q)
    (u : Rˣ) :
    pointsAction L.coordinate R q (M.cocharacterPoints y u) = M.cocharacterPoints y u := by
  have h : (a q : P.Aut).coweightEquiv.symm y = y :=
    (LinearEquiv.symm_apply_eq _).mpr <| P.flip.toPerfPair.injective <| LinearMap.ext fun x ↦ by
      have h := hy q x
      rw [← RootPairing.Equiv.weightHom_apply_eq_smul, RootPairing.Equiv.weightHom_apply,
        RootPairing.Equiv.toLinearMap_weightEquiv] at h
      simpa using h.symm
  rw [L.pointsAction_cocharacterPoints_eq_coweightEquiv_symm, h]

/-- **The crossed cocycle `q ↦ y(κ q)`** of a cocharacter `y` fixed by the based action and a
character `κ` of `Q`. -/
def cocharacterCocycle (κ : Q →* kˣ) : CrossedCocycle (pointsAction L.coordinate k) :=
  .ofMonoidHom ((M.cocharacterPoints y).comp κ) fun q _ ↦
    L.pointsAction_cocharacterPoints_eq_self hy q _

/-- The value of the cocycle at `q` is `y(κ q)`. -/
@[simp]
theorem cocharacterCocycle_apply (κ : Q →* kˣ) (q : Q) :
    L.cocharacterCocycle hy κ q = M.cocharacterPoints y (κ q) :=
  CrossedCocycle.ofMonoidHom_apply ..

/-- The cocycle `q ↦ y(κ q)` is continuous if `κ` is. -/
theorem continuous_cocharacterCocycle [TopologicalSpace Q] [TopologicalSpace k]
    [IsTopologicalSemiring k] {κ : Q →* kˣ} (hκ : Continuous κ) :
    Continuous (L.cocharacterCocycle hy κ) :=
  ((M.continuous_cocharacterPoints y).comp hκ).congr fun q ↦
    (L.cocharacterCocycle_apply hy κ q).symm

/-- **The twist of a pinned action by a cocharacter**: `q` acts by `Ad(y(κ q)) ∘ q`. -/
def cocharacterTwist (κ : Q →* kˣ) : Q →* Aut H :=
  cocycleTwist L.coordinate (L.cocharacterCocycle hy κ)

/-- The twist by a cocharacter is the twist by the crossed cocycle `q ↦ y(κ q)`. -/
theorem cocharacterTwist_def (κ : Q →* kˣ) :
    L.cocharacterTwist hy κ = cocycleTwist L.coordinate (L.cocharacterCocycle hy κ) :=
  (rfl)

/-- On the coordinate ring, `q` acts by the product of an inner automorphism and the pinned
automorphism of `q`. -/
theorem cocharacterTwist_apply (κ : Q →* kˣ) (q : Q) :
    L.cocharacterTwist hy κ q = H.innerAut (M.cocharacterPoints y (κ q)) * L.coordinate q := by
  rw [cocharacterTwist_def, cocycleTwist_apply, cocharacterCocycle_apply]

/-- On points, `q` acts by the pinned action followed by conjugation by `y(κ q)`. -/
theorem pointsAction_cocharacterTwist_apply (κ : Q →* kˣ) (R : Type*) [CommRing R] [Algebra k R]
    (q : Q) (g : WithConv (H →ₐ[k] R)) :
    pointsAction (L.cocharacterTwist hy κ) R q g =
      M.cocharacterPoints y (Units.map (algebraMap k R).toMonoidHom (κ q)) *
        pointsAction L.coordinate R q g *
          (M.cocharacterPoints y (Units.map (algebraMap k R).toMonoidHom (κ q)))⁻¹ := by
  rw [cocharacterTwist_def, pointsAction_cocycleTwist, CrossedCocycle.twistAction_apply,
    mapCocycle_apply, cocharacterCocycle_apply, M.mapValue_cocharacterPoints]
  -- The structure map of `R` as a homomorphism of `k`-algebras is `algebraMap` by definition.
  rfl

/-- The twisted action agrees with the pinned action on the points of the torus. -/
@[simp]
theorem pointsAction_cocharacterTwist_torusPoints (κ : Q →* kˣ) (R : Type*) [CommRing R]
    [Algebra k R] (q : Q) (t : Multiplicative X →* Rˣ) :
    pointsAction (L.cocharacterTwist hy κ) R q (M.torusPoints t) =
      pointsAction L.coordinate R q (M.torusPoints t) := by
  rw [pointsAction_cocharacterTwist_apply, L.pointsAction_torusPoints, M.cocharacterPoints_apply,
    mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul]
  exact congrArg M.torusPoints (mul_comm (G := Multiplicative X →* Rˣ) _ _)

/-- The twisted action preserves the Borel subgroup. -/
@[simp]
theorem cocharacterTwist_mem_borel_iff (κ : Q →* kˣ) (q : Q) (f : H) :
    (L.cocharacterTwist hy κ q).asIso.hom.hom f ∈ p.borel ↔ f ∈ p.borel := by
  rw [cocharacterTwist_apply, Aut.mul_asIso, Iso.trans_hom, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, _root_.CommHopfAlgCat.innerAut_asIso, M.cocharacterPoints_apply, ← map_inv,
    M.innerConjugationIso_torusPoints_mem_borel_iff, L.coordinate_mem_borel_iff]

/-- **The twisted action sends the simple root vector `X_i` to `κ(q) ^ ⟨α_i, y⟩ • X_{q i}`.** -/
@[simp]
theorem dualCotangentMap_cocharacterTwist_simpleRootVector (κ : Q →* kˣ) (q : Q)
    (i : b.support) :
    Derivation.dualCotangentMap (L.cocharacterTwist hy κ q).asIso.inv.hom (M.simpleRootVector i) =
      (κ q ^ P.toLinearMap (P.root i) y) • M.simpleRootVector (b.basedAutSupportPerm (a q) i) := by
  rw [cocharacterTwist_apply, Aut.mul_asIso, Iso.trans_inv, _root_.CommHopfAlgCat.hom_comp,
    Derivation.dualCotangentMap_comp, LinearMap.comp_apply, L.dualCotangentMap_simpleRootVector,
    _root_.CommHopfAlgCat.innerAut_asIso, _root_.CommHopfAlgCat.innerConjugationIso_inv_point,
    Iso.symm_inv, M.dualCotangentMap_innerConjugationIso_cocharacterPoints_simpleRootVector]
  -- The simple roots `α_i` and `q α_i` have the same pairing with `y`.
  rw [← hy q (P.root i), Base.coe_basedAutSupportPerm_apply, Equiv.root_indexEquiv_eq_smul]

/-- The twist by the trivial character is the pinned action. -/
@[simp]
theorem cocharacterTwist_one : L.cocharacterTwist hy 1 = L.coordinate := by
  ext1 q
  rw [cocharacterTwist_apply, one_apply, map_one, map_one, one_mul]

/-- The twist by the trivial cocharacter is the pinned action. -/
theorem cocharacterTwist_of_eq_zero (hy₀ : y = 0) (κ : Q →* kˣ) :
    L.cocharacterTwist hy κ = L.coordinate := by
  subst hy₀
  ext1 q
  rw [cocharacterTwist_apply, M.cocharacterPoints_apply, cocharacterHom_zero, one_apply,
    map_one, map_one, one_mul]

/-- The twists by `y(κ)` and `y'(κ')` agree exactly when the points `y(κ q) / y'(κ' q)` are central
in the group. -/
theorem cocharacterTwist_eq_cocharacterTwist_iff_isCentralPoint {y' : Y}
    (hy' : ∀ q x, P.toLinearMap ((a q : P.Aut) • x) y' = P.toLinearMap x y') (κ κ' : Q →* kˣ) :
    L.cocharacterTwist hy κ = L.cocharacterTwist hy' κ' ↔
      ∀ q, HopfAlgebra.IsCentralPoint
        (M.cocharacterPoints y (κ q) / M.cocharacterPoints y' (κ' q)) := by
  simp only [cocharacterTwist_def, cocycleTwist_eq_cocycleTwist_iff, cocharacterCocycle_apply]

end Cocharacter

/-! ### The twist by the sum of the positive coroots -/

section TwoWeyl

variable [Finite ι]

/-- **The twist of a pinned action by `2ρ^∨(κ)`**, where `2ρ^∨` is the sum of the positive coroots:
`q` acts by `Ad(2ρ^∨(κ q)) ∘ q`. This is an abbreviation, so that the lemmas about
`cocharacterTwist` apply to it. By `cocharacterTwist_def` it is the twist by the crossed cocycle
`q ↦ 2ρ^∨(κ q)`. -/
abbrev twoWeylTwist (κ : Q →* kˣ) : Q →* Aut H :=
  L.cocharacterTwist (y := twoWeylVector P.flip b.flip)
    (fun q x ↦ by simpa only [pairing_ofAdd_twoWeylCocharacter] using
      pairing_ofAdd_smul_twoWeylCocharacter_of_mem_basedAut P b (a q).property x) κ

/-- **The twist by `2ρ^∨(κ)` sends the simple root vector `X_i` to `κ(q) ^ 2 • X_{q i}`.** -/
theorem dualCotangentMap_twoWeylTwist_simpleRootVector (κ : Q →* kˣ) (q : Q) (i : b.support) :
    Derivation.dualCotangentMap (L.twoWeylTwist κ q).asIso.inv.hom (M.simpleRootVector i) =
      κ q ^ 2 • M.simpleRootVector (b.basedAutSupportPerm (a q) i) := by
  rw [dualCotangentMap_cocharacterTwist_simpleRootVector,
    toLinearMap_root_twoWeylVector_flip P b i.property, zpow_ofNat]

/-- For a torus the twist by `2ρ^∨(κ)` is trivial. -/
theorem twoWeylTwist_of_isEmpty [IsEmpty ι] (κ : Q →* kˣ) :
    L.twoWeylTwist κ = L.coordinate :=
  L.cocharacterTwist_of_eq_zero _ (twoWeylVector_of_isEmpty P.flip b.flip) κ

end TwoWeyl

end Connected

/-! ### Equality of twists over a domain -/

section IsDomain

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [IsDomain k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} {M : p.torus.RootModel p.borel b}
  {Q : Type*} [Monoid Q] {a : Q →* b.basedAut} (L : M.PinnedAction a)

/-- The twists by `y(κ)` and `y'(κ')` agree exactly when `κ(q) ^ ⟨α_i, y⟩ = κ'(q) ^ ⟨α_i, y'⟩` for
every `q` and every simple root `α_i`. -/
theorem cocharacterTwist_eq_cocharacterTwist_iff {y y' : Y}
    (hy : ∀ q x, P.toLinearMap ((a q : P.Aut) • x) y = P.toLinearMap x y)
    (hy' : ∀ q x, P.toLinearMap ((a q : P.Aut) • x) y' = P.toLinearMap x y') (κ κ' : Q →* kˣ) :
    L.cocharacterTwist hy κ = L.cocharacterTwist hy' κ' ↔
      ∀ q, ∀ i ∈ b.support,
        κ q ^ P.toLinearMap (P.root i) y = κ' q ^ P.toLinearMap (P.root i) y' := by
  rw [cocharacterTwist_eq_cocharacterTwist_iff_isCentralPoint]
  refine forall_congr' fun q ↦ ?_
  rw [M.cocharacterPoints_apply, M.cocharacterPoints_apply, ← map_div,
    M.isCentralPoint_torusPoints_iff_forall_mem_support]
  refine forall₂_congr fun i _ ↦ ?_
  rw [div_apply, cocharacterHom_apply, cocharacterHom_apply, toAdd_ofAdd, div_eq_one]

/-- **The twist by `2ρ^∨(κ)` depends only on `κ ^ 2`.** -/
theorem twoWeylTwist_eq_of_sq_eq [Finite ι] {κ κ' : Q →* kˣ} (h : ∀ q, κ q ^ 2 = κ' q ^ 2) :
    L.twoWeylTwist κ = L.twoWeylTwist κ' :=
  (L.cocharacterTwist_eq_cocharacterTwist_iff _ _ κ κ').mpr fun q i hi ↦ by
    rw [toLinearMap_root_twoWeylVector_flip P b hi, zpow_ofNat, zpow_ofNat, h]

end IsDomain

/-! ### Uniqueness in characteristic zero -/

section CharZero

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [IsDomain k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} {M : p.torus.RootModel p.borel b}
  {Q : Type*} [Monoid Q] {a : Q →* b.basedAut} (L : M.PinnedAction a)

section Cocharacter

variable {y : Y} (hy : ∀ q x, P.toLinearMap ((a q : P.Aut) • x) y = P.toLinearMap x y)

/-- **Characterization of the twist.** An action that agrees with the pinned action on the universal
point of the torus and sends `X_i` to `κ(q) ^ ⟨α_i, y⟩ • X_{q i}` is the twist by `y(κ)`. -/
theorem eq_cocharacterTwist {ρ : Q →* Aut H} {κ : Q →* kˣ}
    (htorus : ∀ q, pointsAction ρ _ q
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits) =
      pointsAction L.coordinate _ q
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits))
    (hroot : ∀ q i, Derivation.dualCotangentMap (ρ q).asIso.inv.hom (M.simpleRootVector i) =
      (κ q ^ P.toLinearMap (P.root i) y) • M.simpleRootVector (b.basedAutSupportPerm (a q) i)) :
    ρ = L.cocharacterTwist hy κ :=
  M.action_ext (fun q ↦ by rw [htorus, L.pointsAction_cocharacterTwist_torusPoints]) fun q i ↦ by
    rw [hroot, L.dualCotangentMap_cocharacterTwist_simpleRootVector]

end Cocharacter

section TwoWeyl

variable [Finite ι]

/-- **An action that agrees with the pinned action on the universal point of the torus and sends
`X_i` to `κ(q) ^ 2 • X_{q i}` is the twist by `2ρ^∨(κ)`.** -/
theorem eq_twoWeylTwist {ρ : Q →* Aut H} {κ : Q →* kˣ}
    (htorus : ∀ q, pointsAction ρ _ q
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits) =
      pointsAction L.coordinate _ q
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits))
    (hroot : ∀ q i, Derivation.dualCotangentMap (ρ q).asIso.inv.hom (M.simpleRootVector i) =
      κ q ^ 2 • M.simpleRootVector (b.basedAutSupportPerm (a q) i)) :
    ρ = L.twoWeylTwist κ :=
  L.eq_cocharacterTwist _ htorus fun q i ↦ by
    rw [hroot, toLinearMap_root_twoWeylVector_flip P b i.property, zpow_ofNat]

end TwoWeyl

end CharZero

end PinnedAction

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {k : Type u} [CommRing k] [IsDomain k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r}

/-- **The point `2ρ^∨(ε)` is central if `ε ^ 2 = 1`.** For `GL_2` and `ε = -1` it is `-1`. -/
theorem isCentralPoint_cocharacterPoints_twoWeylVector
    (M : p.torus.RootModel p.borel b) {ε : kˣ} (hε : ε ^ 2 = 1) :
    HopfAlgebra.IsCentralPoint (M.cocharacterPoints (twoWeylVector P.flip b.flip) ε) := by
  rw [M.cocharacterPoints_apply, M.isCentralPoint_torusPoints_iff_forall_mem_support]
  intro i hi
  rw [cocharacterHom_apply, toAdd_ofAdd, toLinearMap_root_twoWeylVector_flip P b hi, zpow_ofNat, hε]

end TauCeti.SplitMaximalTorus.RootModel
