/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Homology
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.PowerTorsion
public import TauCeti.AlgebraicTopology.Homotopy.ModTwoVanishing
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Homotopy.Relative.CellDimension

/-!
# Homotopy groups of `Sⁿ⁺¹ ∪_f Dⁿ⁺²` (Moore spaces)

Attaching an `(n + 2)`-cell to the sphere `Sⁿ⁺¹` along a map `f : Sⁿ⁺¹ → Sⁿ⁺¹` gives the space
`X = Sⁿ⁺¹ ∪_f Dⁿ⁺²` (`TauCeti.sphereMappingCone f`), a CW complex with one cell in each of the
dimensions `0`, `n + 1` and `n + 2`. When `f` has degree `m ≠ 0` it is the Moore space
`M(ℤ/m, n + 1)`, whose homology is computed in
`TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Homology`. This file computes its homotopy
groups up to degree `n + 1`, and bounds the torsion of the higher ones.

* **Connectivity.** The `n`-skeleton of `X` is the point of its single `0`-cell, so by cellular
  approximation (Hatcher, Corollary 4.12) every homotopy group `πₖ(X, x)` with `k ≤ n` is trivial,
  at every base point (`TauCeti.subsingleton_homotopyGroup_sphereMappingCone`). In particular `X`
  is path connected (`TauCeti.pathConnectedSpace_sphereMappingCone`), and simply connected for
  `n ≥ 1` (`TauCeti.simplyConnectedSpace_sphereMappingCone`).
* **The homotopy group in degree `n + 1`.** For `n ≥ 1` the Hurewicz theorem identifies
  `π_{n+1}(X)` with `H_{n+1}(X; ℤ) ≅ ℤ/m`. Writing the sphere as `Sⁿ⁺²`, for `f : Sⁿ⁺² → Sⁿ⁺²` of
  integral degree `m`, this is `π_{n+2}(Sⁿ⁺² ∪_f Dⁿ⁺³) ≅ ℤ/m`
  (`TauCeti.sphereMappingConeHomotopyGroupAddEquiv`).
* **Power torsion.** For `n ≥ 1`, `X` is simply connected and its positive-degree integral homology
  is killed by `m`, so by Serre's Hurewicz theorem modulo a class every homotopy group of `X` is
  annihilated by a power of `m`
  (`TauCeti.isKilledBySomePower_homotopyGroup_sphereMappingCone`). For `m ≠ 0` these are torsion
  groups (`TauCeti.isMulTorsion_homotopyGroup_sphereMappingCone`).
* **Mod-two vanishing.** If the degree of `f` with coefficients in `𝔽₂` is odd, then `X` has the
  mod-two homology of a point, and for `n ≥ 1` it is simply connected, so Serre's mod-two vanishing
  theorem (`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology`) makes
  every higher homotopy group of `X` uniquely two-divisible
  (`TauCeti.isUniquelyTwoDivisible_homotopyGroup_sphereMappingCone`).

For the Moore space `M(ℤ/3, 2) = S² ∪_f D³`, with `f` of degree `3`, this says that `M(ℤ/3, 2)` is
simply connected, that `π₂(M(ℤ/3, 2)) ≅ ℤ/3`, and that every `πᵢ(M(ℤ/3, 2))`, `i ≥ 2`, is
uniquely two-divisible, although `M(ℤ/3, 2)` does not have the integral homology of a point. The
sphere `S²` itself, with `π₂(S²) ≅ ℤ`, shows that the hypothesis on mod-two homology cannot be
dropped (`TauCeti.not_isUniquelyTwoDivisible_homotopyGroup_sphere`).

## Main results

* `TauCeti.subsingleton_homotopyGroup_sphereMappingCone`: `πₖ(Sⁿ⁺¹ ∪_f Dⁿ⁺², x)` is trivial for
  `k ≤ n`.
* `TauCeti.pathConnectedSpace_sphereMappingCone`, `TauCeti.simplyConnectedSpace_sphereMappingCone`:
  the space is path connected, and simply connected for `n ≥ 1`.
* `TauCeti.sphereMappingConeHomotopyGroupAddEquiv`: `π_{n+2}(Sⁿ⁺² ∪_f Dⁿ⁺³) ≅ ℤ/m` for `f` of
  degree `m`.
* `TauCeti.isKilledBySomePower_homotopyGroup_sphereMappingCone`,
  `TauCeti.isMulTorsion_homotopyGroup_sphereMappingCone`: for `f` of degree `m`, the higher
  homotopy groups of `Sⁿ⁺² ∪_f Dⁿ⁺³` are annihilated by powers of `m`, so they are torsion groups
  for `m ≠ 0`.
* `TauCeti.isUniquelyTwoDivisible_homotopyGroup_sphereMappingCone`: for `f` of odd degree mod two,
  the higher homotopy groups of `Sⁿ⁺² ∪_f Dⁿ⁺³` are uniquely two-divisible.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Corollary 4.12, and Section 4.2, Theorem 4.32 (the Hurewicz theorem).
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294, Chapter III, Theorem 1.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

open scoped Topology.Homotopy

universe u

namespace TauCeti

/-! ### Connectivity -/

section Connectivity

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))

include h in
/-- **The mapping cone `Sⁿ⁺¹ ∪_f Dⁿ⁺²` is `n`-connected.** For every map `f : Sⁿ⁺¹ → Sⁿ⁺¹`, the
homotopy group `πₖ(Sⁿ⁺¹ ∪_f Dⁿ⁺², x)` is trivial for `k ≤ n`, at every base point `x`: the CW
complex `Sⁿ⁺¹ ∪_f Dⁿ⁺²` has a single `0`-cell and no cells in the dimensions `1, …, n`
(`TauCeti.subsingleton_homotopyGroup_of_isEmpty_cell`). -/
theorem subsingleton_homotopyGroup_sphereMappingCone {k : ℕ} (hk : k ≤ n)
    (x : sphereMappingCone f) : Subsingleton (π_ k (sphereMappingCone f) x) :=
  letI := sphereMappingConeCWComplex h f
  letI := uniqueCellZeroSphereMappingConeCWComplex h f n.succ_ne_zero
  subsingleton_homotopyGroup_of_isEmpty_cell (n := n)
    (fun _ hm hmn ↦ isEmpty_cell_sphereMappingConeCWComplex h f (by omega) (by omega) (by omega))
    (by simpa using hk) x

include h in
/-- **The mapping cone `Sⁿ⁺¹ ∪_f Dⁿ⁺²` is path connected**, for every `n` and every map `f`: it has
a single `0`-cell. -/
theorem pathConnectedSpace_sphereMappingCone : PathConnectedSpace (sphereMappingCone f) :=
  letI := sphereMappingConeCWComplex h f
  letI := uniqueCellZeroSphereMappingConeCWComplex h f n.succ_ne_zero
  pathConnectedSpace_of_unique_cell_zero _

include h in
/-- **The mapping cone `Sⁿ⁺¹ ∪_f Dⁿ⁺²` is simply connected for `n ≥ 1`**, for every map `f`. -/
theorem simplyConnectedSpace_sphereMappingCone (hn : n ≠ 0) :
    SimplyConnectedSpace (sphereMappingCone f) := by
  have := pathConnectedSpace_sphereMappingCone h f
  let x : sphereMappingCone f := Classical.arbitrary _
  have := subsingleton_homotopyGroup_sphereMappingCone h f (Nat.one_le_iff_ne_zero.2 hn) x
  have : Subsingleton (FundamentalGroup (sphereMappingCone f) x) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toEquiv.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup x

end Connectivity

/-! ### The homotopy group `π_{n+2}(Sⁿ⁺² ∪_f Dⁿ⁺³)` -/

section Hurewicz

variable {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1 + 1))) 1,
    sphere (0 : EuclideanSpace ℝ ι) 1))
  (b : OrthonormalBasis (Fin (n + 1 + 1 + 1)) ℝ (EuclideanSpace ℝ ι)) {m : ℤ}
  (hf : (reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1 + 1)).inv ≫
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (n + 1 + 1)).map
        (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
    m • (reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) b).inv)

include h in
/-- **`π_{n+2}(Sⁿ⁺² ∪_f Dⁿ⁺³) ≅ ℤ/m`.** For `f : Sⁿ⁺² → Sⁿ⁺²` of degree `m`, in the sense that
`f` sends the standard generator of `H_redₙ₊₂(Sⁿ⁺²; ℤ)` to `m` times the generator determined by
the orthonormal basis `b`, `π_{n+2}(Sⁿ⁺² ∪_f Dⁿ⁺³, x) ≅ ℤ/m` at every base point `x`. It is the
Hurewicz isomorphism (`HomotopyGroup.hurewiczAddEquiv`) of the `(n + 1)`-connected space
`Sⁿ⁺² ∪_f Dⁿ⁺³`, followed by `H_{n+2}(Sⁿ⁺² ∪_f Dⁿ⁺³; ℤ) ≅ ℤ/m`
(`TauCeti.sphereMappingConeSingularHomologyIntLinearEquiv`). For `|m| ≥ 2` this is the first
nontrivial homotopy group of the Moore space `M(ℤ/m, n + 2)`. -/
def sphereMappingConeHomotopyGroupAddEquiv (x : sphereMappingCone f) :
    Additive (π_ (n + 2) (sphereMappingCone f) x) ≃+ ZMod m.natAbs :=
  (HomotopyGroup.hurewiczAddEquiv fun _ hk ↦
    subsingleton_homotopyGroup_sphereMappingCone h f (by omega) x).trans
    (sphereMappingConeSingularHomologyIntLinearEquiv h f b hf).toAddEquiv

/-- The isomorphism `π_{n+2}(Sⁿ⁺² ∪_f Dⁿ⁺³) ≅ ℤ/m` reads the image of a homotopy class under the
integral Hurewicz homomorphism in `H_{n+2}(Sⁿ⁺² ∪_f Dⁿ⁺³; ℤ) ≅ ℤ/m`. -/
@[simp]
theorem sphereMappingConeHomotopyGroupAddEquiv_apply (x : sphereMappingCone f)
    (a : Additive (π_ (n + 2) (sphereMappingCone f) x)) :
    sphereMappingConeHomotopyGroupAddEquiv h f b hf x a =
      sphereMappingConeSingularHomologyIntLinearEquiv h f b hf
        ((HomotopyGroup.hurewiczHom (ModuleCat.of ℤ ℤ) (n + 1) a).hom 1) := by
  rw [sphereMappingConeHomotopyGroupAddEquiv, AddEquiv.trans_apply,
    HomotopyGroup.hurewiczAddEquiv_apply]
  rfl

include h hf in
/-- **The homotopy groups of `Sⁿ⁺² ∪_f Dⁿ⁺³` are annihilated by powers of the degree.** For
`f : Sⁿ⁺² → Sⁿ⁺²` of degree `m`, every homotopy group `π_{j+2}(Sⁿ⁺² ∪_f Dⁿ⁺³, x)` is annihilated
by some power of `m`. The space is simply connected and its positive-degree integral homology is
killed by `m` (`TauCeti.zsmul_eq_zero_sphereMappingCone_singularHomology`), so this is Serre's
Hurewicz theorem modulo the groups annihilated by a power of `m`
(`TauCeti.isKilledBySomePower_homotopyGroup_of_isKilledBySomePower_singularHomology`). -/
theorem isKilledBySomePower_homotopyGroup_sphereMappingCone (x : sphereMappingCone f) (j : ℕ) :
    AddCommGrpCat.isKilledBySomePower m.natAbs
      (AddCommGrpCat.of (Additive (π_ (j + 2) (sphereMappingCone f) x))) := by
  have := simplyConnectedSpace_sphereMappingCone h f n.succ_ne_zero
  refine isKilledBySomePower_homotopyGroup_of_isKilledBySomePower_singularHomology (k := j + 2)
    (fun i hi _ ↦ (AddCommGrpCat.prop_isKilledBySomePower_iff _ _).2 ⟨1, fun z ↦ ?_⟩) x le_rfl
  -- `|m|` is a multiple of `m`, which kills `z`.
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (dvd_refl m)
  -- The action of `ℤ` on the homology module is the `zsmul` of its additive group.
  have hz : m • z = 0 := zsmul_eq_zero_sphereMappingCone_singularHomology h ℤ f b hf hi z
  rw [pow_one, hc, mul_comm, mul_smul, hz]
  exact zsmul_zero c

include h hf in
/-- **The homotopy groups of the Moore space `M(ℤ/m, n + 2)` are torsion groups.** For
`f : Sⁿ⁺² → Sⁿ⁺²` of degree `m ≠ 0`, every homotopy group `π_{j+2}(Sⁿ⁺² ∪_f Dⁿ⁺³, x)` is a torsion
group, annihilated by a power of `m`
(`TauCeti.isKilledBySomePower_homotopyGroup_sphereMappingCone`). For `m = 0` the space has the
homology of `Sⁿ⁺² ∨ Sⁿ⁺³`, and `π_{n+2} ≅ ℤ` is not torsion. -/
theorem isMulTorsion_homotopyGroup_sphereMappingCone (hm : m ≠ 0) (x : sphereMappingCone f)
    (j : ℕ) : IsMulTorsion (π_ (j + 2) (sphereMappingCone f) x) := by
  obtain ⟨N, hN⟩ := (AddCommGrpCat.prop_isKilledBySomePower_iff _ _).1
    (isKilledBySomePower_homotopyGroup_sphereMappingCone h f b hf x j)
  refine fun a ↦ isOfFinOrder_iff_zpow_eq_one.2
    ⟨(m.natAbs : ℤ) ^ N, pow_ne_zero _ (by simpa using hm), Additive.ofMul.injective ?_⟩
  rw [ofMul_zpow, ofMul_one]
  exact hN (Additive.ofMul a)

end Hurewicz

/-! ### Mod-two vanishing -/

section ModTwo

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1 + 1)
  {k : Type u} [CommRing k] (e : k ≃+* ZMod 2)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1 + 1))) 1,
    sphere (0 : EuclideanSpace ℝ ι) 1))
  (b : OrthonormalBasis (Fin (n + 1 + 1 + 1)) ℝ (EuclideanSpace ℝ ι)) {m : ℤ}
  (hf : (reducedSingularHomologyTopCatSphereIso (ModuleCat.of k k) (n + 1 + 1)).inv ≫
      (reducedSingularHomologyFunctor (ModuleCat.of k k) (n + 1 + 1)).map
        (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
    m • (reducedSingularHomologySphereIso (ModuleCat.of k k) b).inv)

include h e hf in
/-- **The higher homotopy groups of `Sⁿ⁺² ∪_f Dⁿ⁺³` are uniquely two-divisible for `f` of odd
degree.** Let `f : Sⁿ⁺² → Sⁿ⁺²` have odd degree `m` with coefficients in a ring
`k ≃+* ZMod 2`. Then `Sⁿ⁺² ∪_f Dⁿ⁺³` is simply connected and has the mod-two homology of a point,
so by Serre's mod-two vanishing theorem every homotopy group `π_{j+2}(Sⁿ⁺² ∪_f Dⁿ⁺³, x)` is
uniquely two-divisible. For `n = 0` and `f` of degree `3` this is the Moore space `M(ℤ/3, 2)`. -/
theorem isUniquelyTwoDivisible_homotopyGroup_sphereMappingCone (hm : Odd m)
    (x : sphereMappingCone f) (j : ℕ) :
    IsUniquelyTwoDivisible (Additive (π_ (j + 2) (sphereMappingCone f) x)) := by
  have := simplyConnectedSpace_sphereMappingCone h f n.succ_ne_zero
  -- The degree is `1` in `k`, a unit, so the mod-two homology vanishes in positive degrees.
  have hunit : IsUnit (m : k) := by
    rw [← map_intCast e.symm, hm.intCast_zmod_two, map_one]
    exact isUnit_one
  exact isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology e
    (fun i ↦ ModuleCat.isZero_iff_subsingleton.1
      (isZero_sphereMappingCone_singularHomology_of_isUnit h k f b hf hunit i.succ_ne_zero))
    x j

end ModTwo

end TauCeti
