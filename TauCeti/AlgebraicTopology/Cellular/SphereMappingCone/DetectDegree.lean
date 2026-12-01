/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.HomotopyGroup
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.NonTorsionKernel

/-!
# The degrees detected by the homotopy groups of a Moore space

Barraud, Damian, Humilière and Oancea find closed characteristics on the cotangent bundle of a
closed manifold `Q` around the image of a map `S → T*Q` of degree `d` when the homotopy groups of
`Q` *detect* `d` (`TauCeti.HomotopyGroupsDetectDegree`): `π₂(Q)` is nontrivial, or the first
nontrivial group `π_{k+3}(Q)` above `π₂` has an element `a` with `a ^ d ≠ 1`, or some
`π_{ℓ+3}(Q)` is annihilated by no power of `d`. This file decides the condition on the Moore
spaces `X = Sⁿ⁺³ ∪_f Dⁿ⁺⁴`, `f` of degree `m`, whose first nontrivial homotopy group is
`π_{n+3}(X) ≅ ℤ/m` (`TauCeti.sphereMappingConeHomotopyGroupAddEquiv`):

`X` detects `d` exactly when `m` does not divide `d`

(`TauCeti.homotopyGroupsDetectDegree_sphereMappingCone_iff`).

If `m ∤ d`, the generator `a` of `π_{n+3}(X) ≅ ℤ/m` has `a ^ d ≠ 1`, and the groups below it are
trivial. Conversely, let `m ∣ d`. Then `π₂(X)` is trivial and every element of `π_{n+3}(X)` has
`a ^ d = 1`. Every higher homotopy group of `X` is annihilated by a power of `m`, by Serre's
Hurewicz theorem modulo a class (`TauCeti.isKilledBySomePower_homotopyGroup_sphereMappingCone`),
hence by a power of `d`, which excludes the third alternative. The second alternative at a group
above `π_{n+3}(X)` would need `π_{n+3}(X) ≅ ℤ/m` to be trivial, so `m = ±1`, and then every
homotopy group of `X` is trivial.

For `d = 2`, the Moore space `M(ℤ/3, 3)` detects `d` although each of its homotopy groups is a
torsion group (`TauCeti.isMulTorsion_homotopyGroup_sphereMappingCone`), while `M(ℤ/2, 3)` does not
detect `d`.

## Main results

* `TauCeti.homotopyGroupsDetectDegree_sphereMappingCone_iff`: the Moore space `Sⁿ⁺³ ∪_f Dⁿ⁺⁴`,
  `f` of degree `m`, detects `d` exactly when `m ∤ d`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and Theorem 5.10.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294, Chapter III.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Metric

open scoped Topology

namespace TauCeti

variable {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1 + 1 + 1 + 1)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1 + 1 + 1))) 1,
    sphere (0 : EuclideanSpace ℝ ι) 1))
  (b : OrthonormalBasis (Fin (n + 1 + 1 + 1 + 1)) ℝ (EuclideanSpace ℝ ι)) {m : ℤ}
  (hf : (reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (n + 1 + 1 + 1)).inv ≫
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (n + 1 + 1 + 1)).map
        (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) =
    m • (reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ) b).inv)

include h hf in
/-- In `π_{n+3}(Sⁿ⁺³ ∪_f Dⁿ⁺⁴) ≅ ℤ/m`, every element satisfies `a ^ d = 1` exactly when `m ∣ d`. -/
private theorem forall_zpow_eq_one_iff_dvd (x : sphereMappingCone f) {d : ℤ} :
    (∀ a : π_ (n + 3) (sphereMappingCone f) x, a ^ d = 1) ↔ m ∣ d := by
  let e := sphereMappingConeHomotopyGroupAddEquiv (n := n + 1) h f b hf x
  -- Through `e`, the `d`-th power is multiplication by `d` in `ℤ/m`.
  have key (a : π_ (n + 3) (sphereMappingCone f) x) :
      a ^ d = 1 ↔ (d : ZMod m.natAbs) * e (Additive.ofMul a) = 0 := by
    rw [← zsmul_eq_mul, ← map_zsmul, ← ofMul_zpow, AddEquivClass.map_eq_zero_iff, ofMul_eq_zero]
  refine ⟨fun H ↦ ?_, fun hmd a ↦ ?_⟩
  · have := (key (Additive.toMul (e.symm 1))).1 (H _)
    rw [ofMul_toMul, AddEquiv.apply_symm_apply, mul_one] at this
    exact Int.natAbs_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd d m.natAbs).1 this)
  · rw [key, (ZMod.intCast_zmod_eq_zero_iff_dvd d m.natAbs).2 (Int.natAbs_dvd.2 hmd), zero_mul]

include h hf in
/-- Every homotopy group `π_{j+2}(Sⁿ⁺³ ∪_f Dⁿ⁺⁴)` is annihilated by a power of `|m|`, in
multiplicative form. -/
private theorem exists_forall_zpow_natAbs_pow_eq_one (x : sphereMappingCone f) (j : ℕ) :
    ∃ N : ℕ, ∀ a : π_ (j + 2) (sphereMappingCone f) x, a ^ ((m.natAbs : ℤ) ^ N) = 1 := by
  obtain ⟨N, hN⟩ := (AddCommGrpCat.prop_isKilledBySomePower_iff _ _).1
    (isKilledBySomePower_homotopyGroup_sphereMappingCone (n := n + 1) h f b hf x j)
  exact ⟨N, fun a ↦ Additive.ofMul.injective (by rw [ofMul_zpow, ofMul_one]; exact hN _)⟩

include h hf in
/-- **The degrees detected by a Moore space.** Let `f : Sⁿ⁺³ → Sⁿ⁺³` have degree `m`, so that
`Sⁿ⁺³ ∪_f Dⁿ⁺⁴` is the Moore space `M(ℤ/m, n + 3)` for `m ≠ 0`. Its homotopy groups detect the
integer `d`, in the sense of the alternatives of Proposition 5.11 of
Barraud–Damian–Humilière–Oancea, exactly when `m` does not divide `d`. -/
theorem homotopyGroupsDetectDegree_sphereMappingCone_iff (x : sphereMappingCone f) {d : ℤ} :
    HomotopyGroupsDetectDegree (sphereMappingCone f) x d ↔ ¬ m ∣ d := by
  have hconn (j : ℕ) (hj : j ≤ n + 2) : Subsingleton (π_ j (sphereMappingCone f) x) :=
    subsingleton_homotopyGroup_sphereMappingCone (n := n + 1 + 1) h f hj x
  refine ⟨fun hX hmd ↦ ?_, fun hmd ↦ ?_⟩
  · rcases homotopyGroupsDetectDegree_iff.1 hX with ⟨-, h2⟩ | ⟨k, hk, a, ha⟩ | ⟨ℓ, hℓ⟩
    · -- `π₂` is trivial.
      have := hconn 2 (by omega)
      exact false_of_nontrivial_of_subsingleton (π_ 2 (sphereMappingCone f) x)
    · rcases lt_trichotomy k n with hkn | rfl | hkn
      · -- Below `π_{n+3}` the homotopy groups are trivial.
        have := hconn (k + 3) (by omega)
        exact ha (Subsingleton.elim _ _)
      · exact ha ((forall_zpow_eq_one_iff_dvd h f b hf x).2 hmd a)
      · -- If `π_{n+3} ≅ ℤ/m` is trivial, then `m = ±1` and every homotopy group is trivial.
        have := hk n hkn
        have hm : m.natAbs = 1 := Int.isUnit_iff_natAbs_eq.1
          (isUnit_of_dvd_one ((forall_zpow_eq_one_iff_dvd h f b hf x (d := 1)).1
            fun _ ↦ Subsingleton.elim _ _))
        obtain ⟨N, hN⟩ := exists_forall_zpow_natAbs_pow_eq_one h f b hf x (k + 1)
        refine ha ?_
        rw [show a = 1 by simpa [hm] using hN a, one_zpow]
    · -- A power of `|m|` annihilates `π_{ℓ+3}`, and divides a power of `d`.
      obtain ⟨N, hN⟩ := exists_forall_zpow_natAbs_pow_eq_one h f b hf x (ℓ + 1)
      obtain ⟨a, ha⟩ := hℓ (N + 1) (by omega)
      obtain ⟨c, hc⟩ : (m.natAbs : ℤ) ^ N ∣ d ^ (N + 1) :=
        (pow_dvd_pow_of_dvd (Int.natAbs_dvd.2 hmd) N).trans (pow_dvd_pow d N.le_succ)
      exact ha (by rw [hc, zpow_mul, hN a, one_zpow])
  · -- The first nontrivial group `π_{n+3} ≅ ℤ/m` has an element with `a ^ d ≠ 1`.
    obtain ⟨a, ha⟩ := not_forall.1 ((forall_zpow_eq_one_iff_dvd h f b hf x).not.2 hmd)
    exact .of_zpow_ne_one (k := n) (fun j hj ↦ hconn (j + 3) (by omega)) a ha

end TauCeti
