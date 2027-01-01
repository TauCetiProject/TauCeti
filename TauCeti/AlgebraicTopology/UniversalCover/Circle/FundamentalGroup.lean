/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.CategoryTheory.SingleObj
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.AddCircle
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.Topology.Homotopy.Monodromy.BasepointChange
public import TauCeti.Topology.Circle.AddCircle
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop

/-!
# Fundamental groups of additive and complex circles

The covering `(↑) : ℝ → AddCircle p` is the universal cover of the circle: its total space
`ℝ` is contractible, hence simply connected, and the cover is regular with deck group
`Multiplicative ℤ` (the translations by the period subgroup, computed in
`TauCeti.Deck.addCircleMulEquivInt`). The regular-cover comparison
`TauCeti.Deck.IsRegular.fundamentalGroupDeckEquiv` then identifies the fundamental group of
the base with the deck group itself (the opposite drops out because the deck group is
commutative), giving

  `FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ`

for any nonzero real period `p`. Specialising to the unit circle `UnitAddCircle = ℝ ⧸ ℤ`
yields the classical `π₁(S¹) ≅ ℤ`. For positive periods this equivalence agrees with
Mathlib's `AddCircle.windingNumberIso`, as shown using its lift-endpoint formula. The unit-circle
monodromy characterizations use that canonical isomorphism directly.

For a nonzero real period `T`, `AddCircle.homeomorphCircle` identifies `AddCircle T` with
Mathlib's complex unit circle `Circle`. Transporting the additive-circle computation across this
homeomorphism gives `FundamentalGroup Circle x ≃* Multiplicative ℤ` at every basepoint,
using Mathlib's winding-number isomorphism at the positive period `2 * π`.

The regularity input is elementary and holds for an arbitrary topological additive group:
two points of `𝕜` with the same image under `(↑) : 𝕜 → AddCircle p` differ by an element of
the period subgroup `zmultiples p`, and translation by that element is a deck
transformation, so `deck ((↑) : 𝕜 → AddCircle p)` acts transitively on every fibre.

## Main declarations

* `AddCircle.fundamentalGroupMulEquivZMultiples`: for a covering projection from a simply
  connected additive group, the fundamental group of `AddCircle p` is the period subgroup.
* `AddCircle.fundamentalGroupMulEquivInt`: for a covering projection from a simply connected
  additive group with non-torsion period, the fundamental group of `AddCircle p` is
  `Multiplicative ℤ`.
* `AddCircle.fundamentalGroupMulEquiv`: for a nonzero real period, the fundamental group of
  `AddCircle p` (based at any point with a chosen lift) is `Multiplicative ℤ`.
* `AddCircle.fundamentalGroupMulEquivZero`: the basepoint-`0` specialisation, using the lift
  `0 : ℝ`.
* `AddCircle.fundamentalGroupMulEquiv_fromPath_zsmulLoop`: for `p ≠ 0` Mathlib's loop
  `AddCircle.zsmulLoop p x n`, `t ↦ n • t p + x`, is sent to `ofAdd n` with the lift `x`; for
  `n = 1` this is the generator. `AddCircle.fundamentalGroupMulEquivZero_fromPath_zsmulLoop` is
  its basepoint-`0` specialisation.
* `AddCircle.fundamentalGroupMulEquiv_eq_windingNumberIso`: for positive periods the
  chosen-lift computation agrees with Mathlib, including the sign of the generator.
* `AddCircle.zpowers_eq_top_iff_isUnit_windingNumber`,
  `AddCircle.isOfFinOrder_iff_windingNumber_eq_zero`: for a positive period, a loop class generates
  `π₁(AddCircle p, x)` iff its winding number is `±1`, and has finite order iff it is `0`.
* `AddCircle.windingNumber_mapOfEq_homeomorphAddCircle`: rescaling the period preserves winding
  numbers.
* `AddCircle.windingNumberIso_fundamentalGroupMulEquivOfPath`: changing the basepoint along a
  path preserves Mathlib's winding number. This is the circle case of
  `IsAddQuotientCoveringMap.fundamentalGroupEquiv_fundamentalGroupMulEquivOfPath`.
* `Circle.fundamentalGroupMulEquiv`: `π₁(Circle, x) ≃* Multiplicative ℤ`.
* `Circle.fundamentalGroupMulEquiv_expLoop`: the loop `Circle.expLoop`, `t ↦ exp(2πit)`, going
  once counterclockwise around the circle, is sent to the generator `ofAdd 1`.
* `Circle.zpowers_fromPath_eq_top_iff`, `Circle.isOfFinOrder_fromPath_iff`: a loop generates
  `π₁(Circle, x)` iff its degree is `±1`, and has finite order there iff its degree is `0`.
* `Circle.zpowers_fromPath_expLoop`, `Circle.not_isOfFinOrder_fromPath_expLoop`: the class of
  `Circle.expLoop` generates `π₁(Circle, 1)` and has infinite order.
* `Circle.mapOfEq_toCircle_expLoop`: a loop `γ`, read as a map from the circle, sends the class
  of `Circle.expLoop` to the class of `γ`.
* `Path.exists_map_eq_mul_inv_of_toCircle`: a functor from a fundamental groupoid to a group that
  kills the class of a loop is a coboundary on the paths that factor through the loop, read as a map
  from the circle.
* `Circle.mapOfEq_toCircle`: a loop `γ`, read as a map from the circle, induces on fundamental
  groups the homomorphism sending a class of degree `k` to the `k`-th power of the class of `γ`.
* `Circle.bijective_mapOfEq_toCircle_of_zpowers_eq_top`: a loop generating an infinite
  fundamental group, read as a map from the circle, is bijective on fundamental groups.
* `Circle.fundamentalGroupMulEquiv_fromPath`: the class of a loop is sent to its degree
  `Circle.degree`, computed from angle lifts.
* `Circle.fundamentalGroupMulEquiv_map_pow`: the `n`-th power map of the circle acts on the
  fundamental group as multiplication by `n`.
* `Circle.mapOfEq_pow`: at the basepoint `1`, the `n`-th power map of the circle induces
  `γ ↦ γ ^ n` on the fundamental group.
* `Circle.mem_range_mapOfEq_pow_iff`: its image consists of the classes whose degree is divisible
  by `n`.
* `Circle.zpowers_fromPath_eq_top_of_degree_map_eq_one`,
  `Circle.fromPath_eq_zpow_of_degree_map_eq_one`, `Circle.homotopic_trans_of_degree_map_eq`: for
  a map `d : X → Circle` injective on fundamental groups, the degree of the image of a loop detects
  generators, powers of a generator and conjugate loops.

## References

It consumes Mathlib's `AddCircle` covering map (`AddCircle.isCoveringMap_coe`, Junyan Xu) and
the contractibility of a real topological vector space, together with Tau Ceti's
deck-transformation theory.

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3 (path lifting and
  monodromy of a covering), used for the basepoint independence of the winding number.
-/

public section

open TauCeti AddSubgroup

namespace AddCircle

variable {𝕜 : Type*} [AddCommGroup 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
  {p : 𝕜} [SimplyConnectedSpace 𝕜]
  [TotallyDisconnectedSpace (zmultiples p)]

/-- For a covering projection `(↑) : 𝕜 → AddCircle p` from a simply connected preconnected
topological additive commutative group with totally disconnected period subgroup, the
fundamental group of `AddCircle p` is the multiplicative period subgroup. -/
noncomputable def fundamentalGroupMulEquivZMultiples (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p))
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x}) :
    FundamentalGroup (AddCircle p) x ≃* Multiplicative (zmultiples p) :=
  (Deck.isRegular_addCircleCoe.fundamentalGroupDeckEquiv hcov e
    (fun a b => Deck.addCircleMulEquiv.symm.injective (by simp [mul_comm]))).trans
    Deck.addCircleMulEquiv.symm

/-- Characterization of the period-subgroup element assigned by
`fundamentalGroupMulEquivZMultiples`: a loop class maps to `n` exactly when its monodromy
translate of the chosen lift differs by the element `n`. -/
lemma fundamentalGroupMulEquivZMultiples_apply_eq_iff (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p))
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x})
    (γ : FundamentalGroup (AddCircle p) x) (n : Multiplicative (zmultiples p)) :
    fundamentalGroupMulEquivZMultiples hcov e γ = n ↔
      (hcov.monodromy γ.toPath e : 𝕜) = (e : 𝕜) + (n.toAdd : 𝕜) := by
  rw [fundamentalGroupMulEquivZMultiples, MulEquiv.trans_apply, MulEquiv.symm_apply_eq,
    Deck.IsRegular.fundamentalGroupDeckEquiv_apply_eq_iff]
  simp only [deck.smul_eq_apply, Deck.addCircleMulEquiv_apply,
    Deck.addRightZMultiples_apply, eq_comm]

/-- The inverse of the period-subgroup equivalence sends `n` to the loop class whose monodromy
translates the chosen lift by `n`. -/
@[simp]
lemma fundamentalGroupMulEquivZMultiples_symm_monodromy
    (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p))
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x}) (n : Multiplicative (zmultiples p)) :
    (hcov.monodromy ((fundamentalGroupMulEquivZMultiples hcov e).symm n).toPath e : 𝕜) =
      (e : 𝕜) + (n.toAdd : 𝕜) := by
  exact (fundamentalGroupMulEquivZMultiples_apply_eq_iff hcov e
    ((fundamentalGroupMulEquivZMultiples hcov e).symm n) n).1
      (MulEquiv.apply_symm_apply _ _)

/-- A loop class maps to `1` under the period-subgroup equivalence exactly when its monodromy
fixes the chosen lift. -/
lemma fundamentalGroupMulEquivZMultiples_eq_one_iff (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p))
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x}) (γ : FundamentalGroup (AddCircle p) x) :
    fundamentalGroupMulEquivZMultiples hcov e γ = 1 ↔ hcov.monodromy γ.toPath e = e := by
  rw [fundamentalGroupMulEquivZMultiples_apply_eq_iff]
  simpa using (Iff.symm Subtype.ext_iff :
    ((hcov.monodromy γ.toPath e : 𝕜) = (e : 𝕜) ↔ hcov.monodromy γ.toPath e = e))

/-- For a covering projection `(↑) : 𝕜 → AddCircle p` from a simply connected preconnected
topological additive commutative group with totally disconnected non-torsion period subgroup,
the fundamental group of `AddCircle p` is infinite cyclic:
`FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ`. -/
noncomputable def fundamentalGroupMulEquivInt
    (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p)) (hp : ¬ IsOfFinAddOrder p)
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x}) :
    FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ :=
  (fundamentalGroupMulEquivZMultiples hcov e).trans (intEquivZMultiples hp).toMultiplicative.symm

/-- Characterization of the integer assigned by `fundamentalGroupMulEquivInt`: a loop
class maps to `n` exactly when its monodromy translate of the chosen lift differs by `n • p`. -/
lemma fundamentalGroupMulEquivInt_apply_eq_iff
    (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p)) (hp : ¬ IsOfFinAddOrder p)
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x})
    (γ : FundamentalGroup (AddCircle p) x) (n : Multiplicative ℤ) :
    fundamentalGroupMulEquivInt hcov hp e γ = n ↔
      (hcov.monodromy γ.toPath e : 𝕜) = (e : 𝕜) + n.toAdd • p := by
  dsimp [fundamentalGroupMulEquivInt]
  rw [MulEquiv.symm_apply_eq]
  simpa using fundamentalGroupMulEquivZMultiples_apply_eq_iff hcov e γ
    ((intEquivZMultiples hp).toMultiplicative n)

/-- The inverse generic integer equivalence sends `n` to the loop class whose monodromy
translates the chosen lift by `n • p`. -/
@[simp]
lemma fundamentalGroupMulEquivInt_symm_monodromy
    (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p)) (hp : ¬ IsOfFinAddOrder p)
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x}) (n : Multiplicative ℤ) :
    (hcov.monodromy ((fundamentalGroupMulEquivInt hcov hp e).symm n).toPath e : 𝕜) =
      (e : 𝕜) + n.toAdd • p := by
  exact (fundamentalGroupMulEquivInt_apply_eq_iff hcov hp e
    ((fundamentalGroupMulEquivInt hcov hp e).symm n) n).1
      (MulEquiv.apply_symm_apply _ _)

/-- A loop class maps to `1` under the generic integer equivalence exactly when its monodromy
fixes the chosen lift. -/
lemma fundamentalGroupMulEquivInt_eq_one_iff
    (hcov : IsCoveringMap ((↑) : 𝕜 → AddCircle p)) (hp : ¬ IsOfFinAddOrder p)
    {x : AddCircle p} (e : ((↑) : 𝕜 → AddCircle p) ⁻¹' {x}) (γ : FundamentalGroup (AddCircle p) x) :
    fundamentalGroupMulEquivInt hcov hp e γ = 1 ↔ hcov.monodromy γ.toPath e = e := by
  rw [fundamentalGroupMulEquivInt_apply_eq_iff]
  simpa using (Iff.symm Subtype.ext_iff :
    ((hcov.monodromy γ.toPath e : 𝕜) = (e : 𝕜) ↔ hcov.monodromy γ.toPath e = e))

variable (p : ℝ)

/-- For a nonzero real period `p`, the fundamental group of the circle `AddCircle p`, based at
any point `x` with a chosen lift `e : (↑) ⁻¹' {x}`, is infinite cyclic:
`FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ`. -/
noncomputable def fundamentalGroupMulEquiv (hp : p ≠ 0) {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) :
    FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ :=
  fundamentalGroupMulEquivInt (AddCircle.isCoveringMap_coe p)
    (not_isOfFinAddOrder_of_isAddTorsionFree hp) e

/-- Characterization of the integer assigned by `fundamentalGroupMulEquiv`: a loop class maps
to `n` exactly when its monodromy translate of the chosen lift differs by `n • p`. -/
lemma fundamentalGroupMulEquiv_apply_eq_iff (hp : p ≠ 0) {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) (γ : FundamentalGroup (AddCircle p) x)
    (n : Multiplicative ℤ) :
    fundamentalGroupMulEquiv p hp e γ = n ↔
      ((AddCircle.isCoveringMap_coe p).monodromy γ.toPath e : ℝ) = (e : ℝ) + n.toAdd • p :=
  fundamentalGroupMulEquivInt_apply_eq_iff (AddCircle.isCoveringMap_coe p)
    (not_isOfFinAddOrder_of_isAddTorsionFree hp) e γ n

/-- The inverse equivalence sends `n` to the loop class whose monodromy translates the chosen
lift by `n • p`. -/
@[simp]
lemma fundamentalGroupMulEquiv_symm_monodromy (hp : p ≠ 0) {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) (n : Multiplicative ℤ) :
    ((AddCircle.isCoveringMap_coe p).monodromy ((fundamentalGroupMulEquiv p hp e).symm n).toPath e :
      ℝ) = (e : ℝ) + n.toAdd • p :=
  fundamentalGroupMulEquivInt_symm_monodromy (AddCircle.isCoveringMap_coe p)
    (not_isOfFinAddOrder_of_isAddTorsionFree hp) e n

/-- A loop class maps to `1` under `fundamentalGroupMulEquiv` exactly when its monodromy fixes
the chosen lift. -/
lemma fundamentalGroupMulEquiv_eq_one_iff (hp : p ≠ 0) {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) (γ : FundamentalGroup (AddCircle p) x) :
    fundamentalGroupMulEquiv p hp e γ = 1 ↔
      (AddCircle.isCoveringMap_coe p).monodromy γ.toPath e = e :=
  fundamentalGroupMulEquivInt_eq_one_iff (AddCircle.isCoveringMap_coe p)
    (not_isOfFinAddOrder_of_isAddTorsionFree hp) e γ

/-- The fundamental group of the circle `AddCircle p` based at `0`, with the lift `0 : ℝ`, is
`Multiplicative ℤ`. -/
noncomputable def fundamentalGroupMulEquivZero (hp : p ≠ 0) :
    FundamentalGroup (AddCircle p) 0 ≃* Multiplicative ℤ :=
  fundamentalGroupMulEquiv p hp ⟨0, by simp⟩

/-- Characterization of the integer assigned by the basepoint-`0` specialization. -/
lemma fundamentalGroupMulEquivZero_apply_eq_iff (hp : p ≠ 0)
    (γ : FundamentalGroup (AddCircle p) 0) (n : Multiplicative ℤ) :
    fundamentalGroupMulEquivZero p hp γ = n ↔
      ((AddCircle.isCoveringMap_coe p).monodromy γ.toPath ⟨0, by simp⟩ : ℝ) = n.toAdd • p := by
  rw [fundamentalGroupMulEquivZero]
  simpa using fundamentalGroupMulEquiv_apply_eq_iff p hp ⟨0, by simp⟩ γ n

@[simp]
lemma fundamentalGroupMulEquivZero_apply (hp : p ≠ 0) (γ : FundamentalGroup (AddCircle p) 0) :
    fundamentalGroupMulEquivZero p hp γ = fundamentalGroupMulEquiv p hp ⟨0, by simp⟩ γ := by
  apply (fundamentalGroupMulEquivZero_apply_eq_iff p hp γ _).2
  simpa using (fundamentalGroupMulEquiv_apply_eq_iff p hp ⟨0, by simp⟩ γ _).1 rfl

@[simp]
lemma fundamentalGroupMulEquivZero_symm_apply (hp : p ≠ 0) (n : Multiplicative ℤ) :
    (fundamentalGroupMulEquivZero p hp).symm n =
      (fundamentalGroupMulEquiv p hp ⟨0, by simp⟩).symm n := by
  apply (fundamentalGroupMulEquivZero p hp).injective
  rw [MulEquiv.apply_symm_apply, fundamentalGroupMulEquivZero_apply, MulEquiv.apply_symm_apply]

/-- The inverse of the basepoint-`0` specialization has monodromy translation `n • p`. -/
lemma fundamentalGroupMulEquivZero_symm_monodromy (hp : p ≠ 0) (n : Multiplicative ℤ) :
    ((AddCircle.isCoveringMap_coe p).monodromy ((fundamentalGroupMulEquivZero p hp).symm n).toPath
      ⟨0, by simp⟩ : ℝ) = n.toAdd • p := by
  rw [fundamentalGroupMulEquivZero]
  simp

/-- A loop class maps to `1` under the basepoint-`0` specialization exactly when its monodromy
fixes the zero lift. -/
lemma fundamentalGroupMulEquivZero_eq_one_iff (hp : p ≠ 0) (γ : FundamentalGroup (AddCircle p) 0) :
    fundamentalGroupMulEquivZero p hp γ = 1 ↔
      (AddCircle.isCoveringMap_coe p).monodromy γ.toPath ⟨0, by simp⟩ = ⟨0, by simp⟩ := by
  rw [fundamentalGroupMulEquivZero]
  exact fundamentalGroupMulEquiv_eq_one_iff p hp ⟨0, by simp⟩ γ

/-- **The winding loops of the circle.** For `p ≠ 0`, the class of Mathlib's loop
`AddCircle.zsmulLoop p x n`, `t ↦ n • t p + x`, is sent to `n` by
`π₁(AddCircle p, x) ≃* Multiplicative ℤ` with the lift `x`; for `n = 1` it is the generator. For
`0 < p` this is also Mathlib's `AddCircle.windingNumber_zsmulLoop`. -/
theorem fundamentalGroupMulEquiv_fromPath_zsmulLoop (hp : p ≠ 0) (x : ℝ) (n : ℤ) :
    fundamentalGroupMulEquiv p hp ⟨x, rfl⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (zsmulLoop p x n))) =
      Multiplicative.ofAdd n := by
  rw [fundamentalGroupMulEquiv_apply_eq_iff, toAdd_ofAdd]
  have h := (isCoveringMap_coe p).monodromy_eq_apply_one
    (γ := zsmulLoop p x n) (e := ⟨x, rfl⟩)
    (Γ := ⟨fun t : unitInterval ↦ n • ((t : ℝ) * p) + x, by fun_prop⟩)
    (by funext t; exact (zsmulLoop_apply p x n t).symm) (by simp)
  simpa [add_comm] using h

/-- The basepoint-`0` case of `AddCircle.fundamentalGroupMulEquiv_fromPath_zsmulLoop`: the class
of `AddCircle.zsmulLoop p 0 n`, `t ↦ n • t p`, is sent to `n` by
`π₁(AddCircle p, 0) ≃* Multiplicative ℤ`. -/
theorem fundamentalGroupMulEquivZero_fromPath_zsmulLoop (hp : p ≠ 0) (n : ℤ) :
    fundamentalGroupMulEquivZero p hp
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (zsmulLoop p 0 n))) =
      Multiplicative.ofAdd n := by
  rw [fundamentalGroupMulEquivZero_apply]
  exact fundamentalGroupMulEquiv_fromPath_zsmulLoop p hp 0 n

/-- For positive periods, the chosen-lift equivalence agrees with Mathlib's winding-number
isomorphism. In particular it is independent of the chosen lift and has the same orientation. -/
lemma fundamentalGroupMulEquiv_eq_windingNumberIso [hp : Fact (0 < p)] {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) :
    fundamentalGroupMulEquiv p hp.out.ne' e = windingNumberIso x := by
  ext ⟨γ⟩ : 1
  induction γ using Path.Homotopic.Quotient.ind with
  | _ γ =>
    obtain ⟨f, hf, hf0⟩ := (isCoveringMap_coe p).exists_path_lifts γ.toContinuousMap e
      (γ.source.trans e.property.symm)
    have hm := (isCoveringMap_coe p).monodromy_eq_apply_one hf hf0
    have hn := (fundamentalGroupMulEquiv_apply_eq_iff p hp.out.ne' e
      (FundamentalGroup.fromPath (.mk γ)) _).mp rfl
    rw [hm] at hn
    apply Multiplicative.toAdd.injective
    apply Int.cast_injective (α := ℝ)
    have hw := windingNumber_eq_div γ f hf
    rw [hf0, hn, zsmul_eq_mul] at hw
    simpa [windingNumber, hp.out.ne'] using hw.symm

/-- Mathlib's winding-number isomorphism sends a loop class to `n` exactly when monodromy
translates any chosen lift by `n • p`. -/
lemma windingNumberIso_apply_eq_iff [hp : Fact (0 < p)] {x : AddCircle p}
    (e : ((↑) : ℝ → AddCircle p) ⁻¹' {x}) (γ : FundamentalGroup (AddCircle p) x)
    (n : Multiplicative ℤ) :
    windingNumberIso x γ = n ↔
      ((isCoveringMap_coe p).monodromy γ.toPath e : ℝ) = (e : ℝ) + n.toAdd • p := by
  rw [← fundamentalGroupMulEquiv_eq_windingNumberIso p e]
  exact fundamentalGroupMulEquiv_apply_eq_iff p hp.out.ne' e γ n

/-- The fundamental group of a circle of positive period is torsion-free, being isomorphic to
`ℤ`. -/
instance [Fact (0 < p)] (x : AddCircle p) :
    IsMulTorsionFree (FundamentalGroup (AddCircle p) x) :=
  (windingNumberIso x).injective.isMulTorsionFree (windingNumberIso x).toMonoidHom

variable {p} in
/-- Mathlib's winding-number isomorphism sends a loop class to its winding number. -/
@[simp]
lemma windingNumberIso_apply [Fact (0 < p)] {x : AddCircle p}
    (γ : FundamentalGroup (AddCircle p) x) :
    windingNumberIso x γ = Multiplicative.ofAdd (windingNumber γ) :=
  (ofAdd_toAdd _).symm

variable {p} in
/-- **A loop class generates `π₁(AddCircle p)` iff its winding number is `±1`.** -/
theorem zpowers_eq_top_iff_isUnit_windingNumber [Fact (0 < p)] {x : AddCircle p}
    (γ : FundamentalGroup (AddCircle p) x) :
    Subgroup.zpowers γ = ⊤ ↔ IsUnit (windingNumber γ) := by
  rw [(windingNumberIso x).zpowers_eq_top_iff_isUnit_toAdd, windingNumberIso_apply, toAdd_ofAdd]

variable {p} in
/-- **A loop class in `π₁(AddCircle p)` has finite order iff its winding number is `0`.** -/
@[simp]
theorem isOfFinOrder_iff_windingNumber_eq_zero [Fact (0 < p)] {x : AddCircle p}
    (γ : FundamentalGroup (AddCircle p) x) : IsOfFinOrder γ ↔ windingNumber γ = 0 := by
  rw [(windingNumberIso x).isOfFinOrder_iff_toAdd_eq_zero, windingNumberIso_apply, toAdd_ofAdd]

/-- **The winding number does not depend on the basepoint**: changing the basepoint of the
fundamental group of the circle along any path, by
`FundamentalGroup.fundamentalGroupMulEquivOfPath`, preserves the winding number. -/
theorem windingNumberIso_fundamentalGroupMulEquivOfPath [Fact (0 < p)] {a b : AddCircle p}
    (δ : Path a b) (g : FundamentalGroup (AddCircle p) a) :
    windingNumberIso b (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) =
      windingNumberIso a g := by
  have hq := isAddQuotientCoveringMap_coe p
  let ea : ((↑) : ℝ → AddCircle p) ⁻¹' {a} := ⟨(equivIco p 0 a : ℝ), coe_equivIco⟩
  -- `windingNumberIso` reads loops through a lift of the basepoint; since the group of periods is
  -- commutative, the lift may be taken to be the transport of `ea` along `δ`.
  simp only [windingNumberIso, MulEquiv.trans_apply]
  rw [hq.fundamentalGroupEquiv_eq _ (hq.isCoveringMap.monodromy (.mk δ) ea),
    hq.fundamentalGroupEquiv_fundamentalGroupMulEquivOfPath]

/-- **Rescaling the circle preserves winding numbers**: the homeomorphism `ℝ ⧸ pℤ ≃ₜ ℝ ⧸ qℤ`,
`x ↦ x q / p`, of two circles of positive periods induces on fundamental groups a map preserving
the winding number. -/
theorem windingNumber_mapOfEq_homeomorphAddCircle {q : ℝ} [hp : Fact (0 < p)] [hq : Fact (0 < q)]
    {x : AddCircle p} {y : AddCircle q} (h : homeomorphAddCircle p q hp.out.ne' hq.out.ne' x = y)
    (g : FundamentalGroup (AddCircle p) x) :
    windingNumber (FundamentalGroup.mapOfEq
        (homeomorphAddCircle p q hp.out.ne' hq.out.ne').toContinuousMap h g) =
      windingNumber g := by
  subst h
  -- A lift `f` of a loop of `ℝ ⧸ pℤ` rescales to the lift `f q / p` of its image, and the winding
  -- number is the displacement of the lift divided by the period.
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x x, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    ⟨_, FundamentalGroup.fromPath_mk_out g⟩
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨f, hf, -⟩ := (isAddQuotientCoveringMap_coe p).isCoveringMap.exists_path_lifts
    γ.toContinuousMap e (by simpa using he.symm)
  have h₁ := windingNumber_eq_div γ f hf
  have h₂ := windingNumber_eq_div (γ.map (homeomorphAddCircle p q hp.out.ne' hq.out.ne').continuous)
    ⟨fun t ↦ f t * (p⁻¹ * q), by fun_prop⟩ (by
      funext t
      simp only [Function.comp_apply, ContinuousMap.coe_mk, Path.map_coe]
      rw [← homeomorphAddCircle_apply_mk]
      exact congrArg _ (congrFun hf t))
  rw [← Int.cast_inj (α := ℝ)]
  erw [FundamentalGroup.mapOfEq_apply]
  refine (h₂.trans ?_).trans h₁.symm
  have := hq.out.ne'
  simp only [ContinuousMap.coe_mk]
  field_simp

end AddCircle

namespace UnitAddCircle

/-- Characterization of the integer assigned by the unit-circle equivalence. -/
lemma windingNumberIso_apply_eq_iff (γ : FundamentalGroup UnitAddCircle 0)
    (n : Multiplicative ℤ) :
    AddCircle.windingNumberIso (p := 1) 0 γ = n ↔
      ((AddCircle.isCoveringMap_coe 1).monodromy γ.toPath ⟨0, by simp⟩ : ℝ) = n.toAdd := by
  simpa using AddCircle.windingNumberIso_apply_eq_iff 1 ⟨0, by simp⟩ γ n

/-- The inverse of the unit-circle equivalence has monodromy translation by `n`. -/
@[simp]
lemma windingNumberIso_symm_monodromy (n : Multiplicative ℤ) :
    ((AddCircle.isCoveringMap_coe 1).monodromy
      ((AddCircle.windingNumberIso (p := 1) 0).symm n).toPath ⟨0, by simp⟩ : ℝ) = n.toAdd := by
  exact (windingNumberIso_apply_eq_iff _ n).mp (MulEquiv.apply_symm_apply _ _)

/-- A unit-circle loop class maps to `1` exactly when its monodromy fixes the zero lift. -/
lemma windingNumberIso_eq_one_iff (γ : FundamentalGroup UnitAddCircle 0) :
    AddCircle.windingNumberIso (p := 1) 0 γ = 1 ↔
      (AddCircle.isCoveringMap_coe 1).monodromy γ.toPath ⟨0, by simp⟩ = ⟨0, by simp⟩ := by
  rw [windingNumberIso_apply_eq_iff]
  constructor
  · intro h
    apply Subtype.ext
    simpa using h
  · intro h
    simpa using congrArg Subtype.val h

end UnitAddCircle

noncomputable section

namespace Circle

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The fundamental group of the complex unit circle `Circle = {z : ℂ | ‖z‖ = 1}`, based at
`x`, is `Multiplicative ℤ`: `π₁(S¹, x) ≅ ℤ`. It is obtained by changing the basepoint to
`1 : Circle`, then transporting the additive-circle computation at `0` across
`AddCircle.homeomorphCircle : AddCircle (2 * π) ≃ₜ Circle`. -/
def fundamentalGroupMulEquiv (x : Circle) : FundamentalGroup Circle x ≃* Multiplicative ℤ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x 1).trans
    ((FundamentalGroup.homeomorphMulEquivOfEq
          (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').symm
          (AddCircle.homeomorphCircle_symm_one Real.two_pi_pos.ne')).trans
      (AddCircle.windingNumberIso (p := 2 * Real.pi) 0))

/-- `fundamentalGroupMulEquiv` factors as Mathlib's basepoint-change isomorphism
`FundamentalGroup Circle x ≃* FundamentalGroup Circle 1`, followed by the canonical-basepoint
computation transported from `AddCircle (2 * π)` along `AddCircle.homeomorphCircle`. -/
theorem fundamentalGroupMulEquiv_def (x : Circle) :
    fundamentalGroupMulEquiv x =
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x 1).trans
        ((FundamentalGroup.homeomorphMulEquivOfEq
          (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').symm
            (AddCircle.homeomorphCircle_symm_one Real.two_pi_pos.ne')).trans
          (AddCircle.windingNumberIso (p := 2 * Real.pi) 0)) :=
  (rfl)

/-- **The angle lift computes the monodromy.** Transport a loop `γ` at `1 : Circle` to
`AddCircle (2 * π)` along `AddCircle.homeomorphCircle`. Its monodromy carries the lift `0` of the
basepoint to the endpoint of any continuous angle lift `θ` of `γ` starting at `0`. -/
private theorem monodromy_homeomorphMulEquivOfEq_fromPath (γ : Path (1 : Circle) 1) {a : ℝ}
    (θ : Path (0 : ℝ) a) (hθ : ∀ t, exp (θ t) = γ t) :
    ((AddCircle.isCoveringMap_coe (2 * Real.pi)).monodromy
      ((FundamentalGroup.homeomorphMulEquivOfEq
        (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').symm
          (AddCircle.homeomorphCircle_symm_one Real.two_pi_pos.ne'))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toPath
      ⟨0, by simp⟩ : ℝ) = a := by
  -- The additive-circle point of an angle `r` corresponds to `exp r` on the complex circle.
  have hcoe (r : ℝ) : ((r : ℝ) : AddCircle (2 * Real.pi)) =
      (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm (exp r) := by
    rw [Homeomorph.eq_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    congr 1
    field_simp
  have ha : a ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' {0} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, hcoe, ← θ.target, hθ, γ.target,
      AddCircle.homeomorphCircle_symm_one]
  refine congrArg Subtype.val ((AddCircle.isCoveringMap_coe (2 * Real.pi)).monodromy_eq_of_map_eq
    (ey := ⟨a, ha⟩) (Path.Homotopic.Quotient.mk θ) ?_)
  rw [FundamentalGroup.homeomorphMulEquivOfEq_apply]
  erw [FundamentalGroup.mapOfEq_apply]
  rw [← Path.Homotopic.Quotient.mk_map]
  -- Casting a path class casts its representative, and `Path.cast` does not change the
  -- underlying function. Both are unfolded definitionally rather than by `mk_cast` and
  -- `Path.cast_coe`, because the endpoint proofs supplied by `monodromy_eq_of_map_eq` are fibre
  -- memberships, which `rw` and `simp` cannot see as the endpoint equations `cast` expects.
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  have ht : ((θ t : ℝ) : AddCircle (2 * Real.pi)) =
      (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm (γ t) := by
    rw [hcoe, hθ]
  exact ht

/-- **The degree at the basepoint `1`.** The additive-circle computation, transported to `Circle`
along `AddCircle.homeomorphCircle`, sends the class of a loop at `1` to its degree. -/
private theorem homeomorphMulEquivOfEq_trans_windingNumberIso_fromPath
    (γ : Path (1 : Circle) 1) :
    ((FundamentalGroup.homeomorphMulEquivOfEq
          (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').symm
          (AddCircle.homeomorphCircle_symm_one Real.two_pi_pos.ne')).trans
      (AddCircle.windingNumberIso (p := 2 * Real.pi) 0))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (degree γ) := by
  rw [MulEquiv.trans_apply, AddCircle.windingNumberIso_apply_eq_iff (2 * Real.pi) ⟨0, by simp⟩]
  simp only [zero_add]
  obtain ⟨θ, hθ, hθ0⟩ := isCoveringMap_exp.exists_path_lifts γ.toContinuousMap 0 (by simp)
  have hθγ (t : unitInterval) : exp (θ t) = γ t := congr_fun hθ t
  rw [monodromy_homeomorphMulEquivOfEq_fromPath γ ⟨θ, hθ0, rfl⟩ hθγ]
  simpa [hθ0, zsmul_eq_mul] using sub_eq_degree_mul γ θ.continuous hθγ

/-- **The isomorphism `π₁(S¹) ≃* ℤ` is the degree.** The class of a loop is sent to its degree
`Circle.degree`, the number of full turns of any continuous angle lift. -/
theorem fundamentalGroupMulEquiv_fromPath {x : Circle} (γ : Path x x) :
    fundamentalGroupMulEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (degree γ) := by
  -- Changing the basepoint to `1` along a path `p` replaces `γ` by `p⁻¹ ⬝ γ ⬝ p`, of the same
  -- degree.
  rw [fundamentalGroupMulEquiv_def, MulEquiv.trans_apply,
    FundamentalGroup.fundamentalGroupMulEquivOfPathConnected,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  exact (homeomorphMulEquivOfEq_trans_windingNumberIso_fromPath _).trans
    (congrArg Multiplicative.ofAdd (degree_symm_trans_trans γ _))

/-- **The counterclockwise loop generates `π₁(S¹)` positively.** The isomorphism
`π₁(Circle, 1) ≃* Multiplicative ℤ` sends the class of `t ↦ exp(2πit)` to `ofAdd 1`. -/
@[simp]
theorem fundamentalGroupMulEquiv_expLoop :
    fundamentalGroupMulEquiv 1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk expLoop)) =
      Multiplicative.ofAdd 1 := by
  rw [fundamentalGroupMulEquiv_fromPath, degree_expLoop]

/-- The fundamental group of the circle is torsion-free, being isomorphic to `ℤ`. -/
instance (x : Circle) : IsMulTorsionFree (FundamentalGroup Circle x) :=
  (fundamentalGroupMulEquiv x).injective.isMulTorsionFree (fundamentalGroupMulEquiv x).toMonoidHom

/-- The fundamental group of the circle is commutative, being isomorphic to `ℤ`. -/
instance (x : Circle) : IsMulCommutative (FundamentalGroup Circle x) :=
  (fundamentalGroupMulEquiv x).isMulCommutative.2 inferInstance

/-- **A loop generates `π₁(S¹)` iff its degree is `±1`.** -/
theorem zpowers_fromPath_eq_top_iff {x : Circle} (γ : Path x x) :
    Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = ⊤ ↔
      IsUnit (degree γ) := by
  rw [(fundamentalGroupMulEquiv x).zpowers_eq_top_iff_isUnit_toAdd,
    fundamentalGroupMulEquiv_fromPath, toAdd_ofAdd]

/-- **A loop class in `π₁(S¹)` has finite order iff the loop has degree `0`.** -/
@[simp]
theorem isOfFinOrder_fromPath_iff {x : Circle} (γ : Path x x) :
    IsOfFinOrder (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ↔ degree γ = 0 := by
  rw [(fundamentalGroupMulEquiv x).isOfFinOrder_iff_toAdd_eq_zero,
    fundamentalGroupMulEquiv_fromPath, toAdd_ofAdd]

/-- **The counterclockwise loop generates `π₁(S¹)`.** Every class in `π₁(Circle, 1)` is a power
of the class of `t ↦ exp(2πit)`. -/
theorem zpowers_fromPath_expLoop :
    Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk expLoop)) = ⊤ :=
  (zpowers_fromPath_eq_top_iff expLoop).mpr (degree_expLoop ▸ isUnit_one)

/-- **The counterclockwise loop has infinite order in `π₁(S¹)`.** -/
theorem not_isOfFinOrder_fromPath_expLoop :
    ¬IsOfFinOrder (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk expLoop)) := by
  simp [degree_expLoop]

/-- A loop `γ`, read as a map from the circle by `Path.toCircle`, sends the class of the
counterclockwise loop `expLoop` to the class of `γ`. So every element of a fundamental group is
the image of the generator of `π₁(S¹)` under a based map from the circle. -/
theorem mapOfEq_toCircle_expLoop {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) :
    FundamentalGroup.mapOfEq γ.toCircle γ.toCircle_one
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk expLoop)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  have h : (expLoop.map γ.toCircle.continuous).cast γ.toCircle_one.symm γ.toCircle_one.symm =
      γ := by
    ext t
    simpa using γ.toCircle_exp t
  conv_rhs => rw [← h, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]
  exact FundamentalGroup.mapOfEq_apply _ _ _

open CategoryTheory unitInterval in
/-- **A group-valued functor that kills a loop is a coboundary along the loop.** Let `G` be a
functor from the fundamental groupoid of `X` to a group that sends the class of a loop `p` to `1`.
Then on the paths that factor through `p`, read as a map from the circle, the value of `G` is
`d b * (d a)⁻¹` for a function `d` on the circle, where `a` and `b` are the points of the circle at
which the path starts and ends. -/
theorem _root_.Path.exists_map_eq_mul_inv_of_toCircle {X : Type*} [TopologicalSpace X] {x : X}
    {M : Type*} [Group M] (p : Path x x) {G : FundamentalGroupoid X ⥤ SingleObj M}
    (hp : G.map (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)).asHom = (1 : M)) :
    ∃ d : Circle → M, ∀ {y z : X} (q : Path y z) (u : C(I, Circle)),
      (∀ t, q t = p.toCircle (u t)) →
        G.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)) =
          d (u 1) * (d (u 0))⁻¹ := by
  -- The value of `G` on the class of a path depends only on the points of the path.
  have hG {y z y' z' : X} (q : Path y z) (q' : Path y' z') (h : ∀ t, q t = q' t) :
      (G.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)) : M) =
        G.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q')) := by
    obtain rfl : y = y' := q.source.symm.trans ((h 0).trans q'.source)
    obtain rfl : z = z' := q.target.symm.trans ((h 1).trans q'.target)
    rw [Path.ext (funext h)]
  let K := FundamentalGroupoid.map p.toCircle ⋙ G
  -- By definition, `K` is `G` on the image of a path under `p.toCircle`.
  have hK {a b : Circle} (v : Path a b) :
      K.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk v)) =
        G.map (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (v.map p.toCircle.continuous))) := rfl
  -- The functor `K` kills the generator of the fundamental group of the circle, so every loop.
  have hexp : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk expLoop) ∈
      (K.mapEnd (.mk 1)).ker := by
    refine MonoidHom.mem_ker.2 (End.ext ?_)
    rw [Functor.mapEnd_apply_asHom, End.one_asHom, SingleObj.id_as_one, ← hp,
      Path.Homotopic.Quotient.asHom_fromPath, Path.Homotopic.Quotient.asHom_fromPath, hK]
    exact hG _ p fun t ↦ by simp [p.toCircle_exp]
  have hloop (g : FundamentalGroup Circle 1) : K.map g.asHom = (1 : M) := by
    have hg : g ∈ (K.mapEnd (.mk 1)).ker :=
      Subgroup.zpowers_le.2 hexp (zpowers_fromPath_expLoop ▸ Subgroup.mem_top g)
    rw [← Functor.mapEnd_apply_asHom, MonoidHom.mem_ker.1 hg, End.one_asHom, SingleObj.id_as_one]
  let τ (a : Circle) : FundamentalGroupoid.mk (1 : Circle) ⟶ .mk a :=
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath 1 a))
  refine ⟨fun a ↦ K.map (τ a), fun q u h ↦ ?_⟩
  let v : Path (u 0) (u 1) := ⟨u, rfl, rfl⟩
  have hv := hloop (.of (τ (u 0) ≫
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk v) ≫ inv (τ (u 1))))
  rw [K.map_comp, K.map_comp, K.map_inv, SingleObj.comp_as_mul, SingleObj.comp_as_mul,
    SingleObj.inv_as_inv, mul_assoc, inv_mul_eq_one, hK] at hv
  exact (hG q (v.map p.toCircle.continuous) h).trans (eq_mul_inv_of_mul_eq hv.symm)

/-- **A loop, read as a map from the circle, induces the power map of its class.** The loop `γ`,
read as a map from the circle by `Path.toCircle`, induces on fundamental groups the composite of
the degree isomorphism `fundamentalGroupMulEquiv 1 : π₁(S¹, 1) ≃* ℤ` with the homomorphism
`zpowersHom` sending `k` to the `k`-th power of the class of `γ`. -/
theorem mapOfEq_toCircle {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) :
    FundamentalGroup.mapOfEq γ.toCircle (Path.toCircle_one _) =
      (zpowersHom _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).comp
        (fundamentalGroupMulEquiv 1).toMonoidHom := by
  -- Both sides are homomorphisms out of `π₁(S¹) ≅ ℤ`, so it suffices to compare them on the
  -- counterclockwise loop, which the circle identification sends to the generator.
  refine (MonoidHom.cancel_right (f := (fundamentalGroupMulEquiv 1).symm.toMonoidHom)
    (fundamentalGroupMulEquiv 1).symm.surjective).1 (MonoidHom.ext_mint ?_)
  have hgen : (fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd 1) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk expLoop) :=
    (fundamentalGroupMulEquiv 1).symm_apply_eq.2 fundamentalGroupMulEquiv_expLoop.symm
  simp [hgen, mapOfEq_toCircle_expLoop]

/-- Pointwise form of `mapOfEq_toCircle`: the loop `γ`, read as a map from the circle by
`Path.toCircle`, sends a class of `π₁(S¹, 1)` of degree `k` to the `k`-th power of the class of
`γ`. -/
theorem mapOfEq_toCircle_apply {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x)
    (δ : FundamentalGroup Circle 1) :
    FundamentalGroup.mapOfEq γ.toCircle (Path.toCircle_one _) δ =
      zpowersHom _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
        (fundamentalGroupMulEquiv 1 δ) := by
  simp [mapOfEq_toCircle]

/-- **A generating loop, read as a map from the circle, induces the identity of `ℤ`.** Given a
homomorphism `e : π₁(X, x) →* ℤ` and a loop `γ` whose class is sent to the generator `ofAdd 1`,
the loop `γ`, read as a map from the circle by `Path.toCircle`, induces on fundamental groups a
map that `e` and `fundamentalGroupMulEquiv` identify with the identity of `ℤ`. -/
theorem apply_mapOfEq_toCircle_of_apply_eq_ofAdd_one {X : Type*} [TopologicalSpace X] {x : X}
    (e : FundamentalGroup X x →* Multiplicative ℤ) (γ : Path x x)
    (hγ : e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Multiplicative.ofAdd 1)
    (δ : FundamentalGroup Circle 1) :
    e (FundamentalGroup.mapOfEq γ.toCircle (Path.toCircle_one _) δ) =
      fundamentalGroupMulEquiv 1 δ := by
  simp [mapOfEq_toCircle_apply, hγ, ← ofAdd_zsmul]

/-- **A generating loop, read as a map from the circle, is bijective on fundamental groups.** A
loop `γ` whose class generates an infinite fundamental group `π₁(X, x)`, read as a map from the
circle, induces a bijection `π₁(S¹, 1) → π₁(X, x)`. -/
theorem bijective_mapOfEq_toCircle_of_zpowers_eq_top {X : Type*} [TopologicalSpace X] {x : X}
    [Infinite (FundamentalGroup X x)] (γ : Path x x)
    (hγ : Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = ⊤) :
    Function.Bijective (FundamentalGroup.mapOfEq γ.toCircle (Path.toCircle_one _)) := by
  rw [mapOfEq_toCircle, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact (zpowersHom_bijective hγ).comp (fundamentalGroupMulEquiv 1).bijective

/-- A loop whose class is sent to the generator by an identification `π₁(X, x) ≃* ℤ`, read as a
map from the circle, induces a bijection on fundamental groups. -/
theorem bijective_mapOfEq_toCircle_of_apply_eq_ofAdd_one {X : Type*} [TopologicalSpace X]
    {x : X} (e : FundamentalGroup X x ≃* Multiplicative ℤ) (γ : Path x x)
    (hγ : e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1) :
    Function.Bijective (FundamentalGroup.mapOfEq γ.toCircle (Path.toCircle_one _)) :=
  haveI := Infinite.of_injective e.symm e.symm.injective
  bijective_mapOfEq_toCircle_of_zpowers_eq_top γ (e.zpowers_eq_top_of_apply_eq_ofAdd_one hγ)

/-- **The `n`-th power map of the circle acts on `π₁(S¹) ≅ ℤ` as multiplication by `n`.** The
isomorphism `fundamentalGroupMulEquiv` sends the image of a loop class under `z ↦ z ^ n` to the
`n`-th power of the image of the class. -/
theorem fundamentalGroupMulEquiv_map_pow (n : ℕ) {x : Circle} (γ : FundamentalGroup Circle x) :
    fundamentalGroupMulEquiv _ (FundamentalGroup.map ⟨(· ^ n), continuous_pow n⟩ x γ) =
      fundamentalGroupMulEquiv x γ ^ n := by
  obtain ⟨γ⟩ := γ
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  calc _ = Multiplicative.ofAdd (degree (γ.map (continuous_pow n))) :=
        fundamentalGroupMulEquiv_fromPath _
    _ = Multiplicative.ofAdd (degree γ) ^ n := by
        rw [degree_map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
    _ = _ := congrArg (· ^ n) (fundamentalGroupMulEquiv_fromPath γ).symm

/-- **The `n`-th power map of the circle raises loop classes to the `n`-th power.** On the
fundamental group of the circle at `1`, which `z ↦ z ^ n` fixes, the induced endomorphism is
`γ ↦ γ ^ n`. -/
@[simp]
theorem mapOfEq_pow (n : ℕ) (γ : FundamentalGroup Circle 1) :
    FundamentalGroup.mapOfEq ⟨(· ^ n), continuous_pow n⟩ (one_pow n) γ = γ ^ n := by
  -- Changing the basepoint along an equality does not change the image in `ℤ`.
  have key : ∀ {x y : Circle} (h : x = y) (δ : FundamentalGroup Circle x),
      fundamentalGroupMulEquiv y
          ((CategoryTheory.eqToIso (congrArg FundamentalGroupoid.mk h)).conj δ) =
        fundamentalGroupMulEquiv x δ := by
    rintro x _ rfl δ
    simp
  -- Unfold `mapOfEq` into the conjugation by `eqToIso` of `FundamentalGroup.map`, then compare
  -- the images in `ℤ`.
  apply (fundamentalGroupMulEquiv 1).injective
  rw [FundamentalGroup.mapOfEq, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_pow,
    ← fundamentalGroupMulEquiv_map_pow n γ]
  exact key (one_pow n) _

/-- **The image of the `n`-th power map on `π₁(S¹)`.** A loop class at `1` is in the image of the
endomorphism induced by `z ↦ z ^ n` exactly when `n` divides its degree. -/
theorem mem_range_mapOfEq_pow_iff (n : ℕ) (γ : FundamentalGroup Circle 1) :
    γ ∈ (FundamentalGroup.mapOfEq ⟨(· ^ n), continuous_pow n⟩ (one_pow n)).range ↔
      (n : ℤ) ∣ (fundamentalGroupMulEquiv 1 γ).toAdd := by
  simp only [MonoidHom.mem_range, mapOfEq_pow]
  constructor
  · rintro ⟨δ, rfl⟩
    exact ⟨(fundamentalGroupMulEquiv 1 δ).toAdd, by rw [map_pow, toAdd_pow, nsmul_eq_mul]⟩
  · rintro ⟨k, hk⟩
    refine ⟨(fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd k), ?_⟩
    apply (fundamentalGroupMulEquiv 1).injective
    apply Multiplicative.toAdd.injective
    simp [hk]

section Detect

variable {X : Type*} [TopologicalSpace X] {d : C(X, Circle)}

/-- **A loop of degree one generates.** If `d : X → Circle` induces an injection of fundamental
groups at `x`, then the class of a loop at `x` whose image under `d` has degree `1` generates
`π₁(X, x)`. -/
theorem zpowers_fromPath_eq_top_of_degree_map_eq_one {x : X}
    (hd : Function.Injective (FundamentalGroup.map d x)) {γ : Path x x}
    (hγ : degree (γ.map d.continuous) = 1) :
    Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = ⊤ := by
  have h : fundamentalGroupMulEquiv _
      (FundamentalGroup.map d x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        Multiplicative.ofAdd 1 := by
    rw [FundamentalGroup.map_fromPath d x γ, fundamentalGroupMulEquiv_fromPath, hγ]
  refine (Subgroup.eq_top_iff' _).mpr fun g =>
    ⟨(fundamentalGroupMulEquiv _ (FundamentalGroup.map d x g)).toAdd,
      hd ((fundamentalGroupMulEquiv _).injective ?_)⟩
  rw [map_zpow, map_zpow, h, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]

/-- **A loop is the power of a loop of degree one given by its degree.** If `d : X → Circle`
induces an injection of fundamental groups at `x`, and the image under `d` of a loop `γ` at `x`
has degree `1`, then the class of every loop `ℓ` at `x` is the `k`-th power of the class of `γ`,
where `k` is the degree of the image of `ℓ` under `d`. -/
theorem fromPath_eq_zpow_of_degree_map_eq_one {x : X}
    (hd : Function.Injective (FundamentalGroup.map d x)) {γ : Path x x}
    (hγ : degree (γ.map d.continuous) = 1) (ℓ : Path x x) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ^ degree (ℓ.map d.continuous) := by
  rw [← hd.eq_iff, ← (fundamentalGroupMulEquiv _).injective.eq_iff, map_zpow, map_zpow,
    FundamentalGroup.map_fromPath, FundamentalGroup.map_fromPath, fundamentalGroupMulEquiv_fromPath,
    fundamentalGroupMulEquiv_fromPath, hγ, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- **Loops whose images have the same degree are conjugate.** If `d : X → Circle` induces an
injection of fundamental groups at `x`, and the images under `d` of a loop `γ` at `x` and a loop
`δ` at `y` have the same degree, then `γ` is homotopic to `δ` conjugated by any path `α` from `x`
to `y`. -/
theorem homotopic_trans_of_degree_map_eq {x y : X}
    (hd : Function.Injective (FundamentalGroup.map d x)) {γ : Path x x} {δ : Path y y}
    (h : degree (γ.map d.continuous) = degree (δ.map d.continuous)) (α : Path x y) :
    γ.Homotopic (α.trans (δ.trans α.symm)) := by
  refine Path.Homotopic.Quotient.exact (congrArg CategoryTheory.End.asHom
    (@hd (FundamentalGroup.fromPath (.mk γ))
      (FundamentalGroup.fromPath (.mk (α.trans (δ.trans α.symm))))
      ((fundamentalGroupMulEquiv _).injective ?_)))
  rw [FundamentalGroup.map_fromPath d x γ, FundamentalGroup.map_fromPath d x _,
    fundamentalGroupMulEquiv_fromPath,
    fundamentalGroupMulEquiv_fromPath, Path.map_trans, Path.map_trans, ← Path.map_symm, h]
  -- Conjugating by the image of `α` does not change the degree.
  simpa using (degree_symm_trans_trans (δ.map d.continuous) (α.map d.continuous).symm).symm

end Detect

end Circle

end
