/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RelativePosition.Bounded
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.StringLength
import TauCeti.Algebra.AlgebraicGroup.RelativePosition.Composition
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Relative positions on the affine root curves

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `R`,
let `P` be a root datum on the character lattice of `T`, and let `x_i : 𝔾ₐ → G` be a system of root
groups. For a coweight `y` write `λ_y` for its cocharacter. This file determines double cosets of
the points

`λ_y(ϖ) x_i(ϖ⁻ʲ a)`

for `G(O)`, where `O → K` is a homomorphism of `R`-algebras, `ϖ ∈ O` becomes a unit of `K`, and
`a ∈ O`. For `O = k⟦t⟧` and `K = k⸨t⸩` these are the points of the affine root curves in the affine
Grassmannian.

The computation is the identity of `SL₂`, valid for all units `u` and `a` of `K`,

`λ_y(u) x_i(u⁻ʲ a) =
  x_{-i}(u^(j - ⟨α_i, y⟩) (1 - uʲ) a⁻¹) λ_{y - j α_i^∨}(u) x_i(a) x_{-i}((uʲ - 1) a⁻¹)`.

If `j ≥ 0` and `j ≥ ⟨α_i, y⟩`, and `a` is a unit of `O`, then all factors but the second are points
of `G(O)` for `u = ϖ`. So the point lies in the double coset of `λ_{y - j α_i^∨}(ϖ)`. For the other
values of `j` it lies in the double coset of `λ_y(ϖ)`, for every `a ∈ O`. The Weyl elements
`n_i(1)` are points of `G(R)`, so the double coset of `λ_y(ϖ)` depends only on the orbit of `y`
under the Weyl group.

Together with the combinatorics of the saturated set of a coweight `μ`, this shows that over a
discrete valuation ring `O` the point `λ_y(ϖ) x_i(ϖ⁻ʲ a)` has relative position at most `μ` for
every `a ∈ O` and every `j` up to the string length `k_{α_i}` of `y`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.pointsHom_cocharacter_mul_rootPoints_zpow_neg_mul`: the
  factorization of `λ_y(u) x_i(u⁻ʲ a)` for units `u` and `a`.
* `TauCeti.SplitMaximalTorus.RootGroups.doubleCoset_pointsHom_cocharacter_weylGroup_smul` and
  `TauCeti.SplitMaximalTorus.RootGroups.hasRelativePosition_cocharacter_weylGroup_smul_iff`: the
  double coset of `λ_y(u)` depends only on the Weyl orbit of `y`.
* `TauCeti.SplitMaximalTorus.RootGroups.pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset_sub`:
  the double coset of the point for a unit `a`, if `j ≥ 0` and `j ≥ ⟨α_i, y⟩`.
* `TauCeti.SplitMaximalTorus.RootGroups.pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset_self`:
  the double coset of the point for the other values of `j`.
* `TauCeti.SplitMaximalTorus.RootGroups.hasRelativePositionLE_pointsHom_cocharacter_mul_rootPoints`:
  the bound by `μ`.
* `TauCeti.SplitMaximalTorus.RootGroups.eq_of_hasRelativePosition_of_mem_dominantChamber`: for a
  smooth group with connected generic fibre, the double cosets of `λ_μ(ϖ)` for different dominant
  `μ` are disjoint.
* `TauCeti.SplitMaximalTorus.RootGroups.hasRelativePosition_iff_exists_weylGroup_smul_eq`: in the
  same situation, the relative positions of a point form one orbit of the Weyl group.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, §4.2.1 and Proposition 4.2.2.
-/

public section

open scoped TensorProduct
open DoubleCoset RootPairing TauCeti.Cocharacter WithConv

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)
variable {K : Type*} [CommRing K] [Algebra R K]

/-- **The factorization of an affine root curve.** For units `u` and `a` of `K`,
`λ_y(u) x_i(u⁻ʲ a) =
  x_{-i}(u^(j - ⟨α_i, y⟩) (1 - uʲ) a⁻¹) λ_{y - j α_i^∨}(u) x_i(a) x_{-i}((uʲ - 1) a⁻¹)`. -/
theorem pointsHom_cocharacter_mul_rootPoints_zpow_neg_mul (i : ι) (y : Y) (j : ℤ) (u a : Kˣ) :
    pointsHom K (T.cocharacter P y) u * D.rootPoints i (.ofAdd (↑(u ^ (-j)) * (a : K))) =
      D.rootPoints (P.reflectionPerm i i)
          (.ofAdd (↑(u ^ (j - P.toLinearMap (P.root i) y)) * ((1 - ↑(u ^ j)) * ↑a⁻¹) : K)) *
        pointsHom K (T.cocharacter P (y - j • P.coroot i)) u *
        (D.rootPoints i (.ofAdd (a : K)) *
          D.rootPoints (P.reflectionPerm i i) (.ofAdd ((↑(u ^ j) - 1) * ↑a⁻¹ : K))) := by
  have hu : (↑(u ^ (-j)) : K) * ↑(u ^ j) = 1 := by rw [zpow_neg, Units.inv_mul]
  -- `x_i(u⁻ʲ a) x_{-i}(b)` for `b = (1 - uʲ) a⁻¹`, where `1 + u⁻ʲ a b = u⁻ʲ`.
  have h := D.rootPoints_mul_opposite i (↑(u ^ (-j)) * (a : K)) ((1 - ↑(u ^ j)) * ↑a⁻¹) (u ^ (-j))
    (by linear_combination (-(↑(u ^ (-j)) : K) * (1 - ↑(u ^ j))) * a.mul_inv + hu)
  rw [← eq_mul_inv_iff_mul_eq, ← map_inv, ← ofAdd_neg, ← neg_mul, neg_sub] at h
  have ha : (↑(u ^ (-j))⁻¹ : K) * (↑(u ^ (-j)) * (a : K)) = a := Units.inv_mul_cancel_left _ _
  have hy : pointsHom K (T.cocharacter P y) u * T.corootPoints P i (u ^ (-j)) =
      pointsHom K (T.cocharacter P (y - j • P.coroot i)) u := by
    rw [pointsHom_cocharacter_sub_zsmul_coroot, zpow_neg, map_inv]
  have hm : (↑(u ^ P.toLinearMap (P.root (P.reflectionPerm i i)) y) : K) *
      (↑(u ^ (-j))⁻¹ * ((1 - ↑(u ^ j)) * ↑a⁻¹)) =
        ↑(u ^ (j - P.toLinearMap (P.root i) y)) * ((1 - ↑(u ^ j)) * ↑a⁻¹) := by
    rw [← mul_assoc, ← Units.val_mul]
    simp [zpow_sub, mul_comm (u ^ j)]
  rw [h, ha, ← hy, ← hm, ← mul_assoc _ (pointsHom K _ u), ← pointsHom_cocharacter_mul_rootPoints]
  simp only [mul_assoc]

section DoubleCoset

variable {O : Type*} [CommRing O] [Algebra R O] (φ : O →ₐ[R] K)

include D in
/-- **The double coset of `λ_y(u)` for `G(O)` depends only on the Weyl orbit of `y`.** Here `G(O)`
is mapped to `G(K)` by an arbitrary homomorphism `φ : O → K` of `R`-algebras, and `u` is an
arbitrary unit of `K`. -/
theorem doubleCoset_pointsHom_cocharacter_weylGroup_smul (w : P.flip.weylGroup) (y : Y) (u : Kˣ) :
    doubleCoset (pointsHom K (T.cocharacter P (w • y)) u)
        (AlgHom.mapValue (H := H) φ).range (AlgHom.mapValue (H := H) φ).range =
      doubleCoset (pointsHom K (T.cocharacter P y) u)
        (AlgHom.mapValue (H := H) φ).range (AlgHom.mapValue (H := H) φ).range := by
  refine doubleCoset_eq_of_mem ((weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := {z | pointsHom K (T.cocharacter P z) u ∈ doubleCoset (pointsHom K (T.cocharacter P y) u)
      (AlgHom.mapValue (H := H) φ).range (AlgHom.mapValue (H := H) φ).range}) (fun i z hz ↦ ?_)
    w).mpr (mem_doubleCoset_self _ _ _))
  -- `t^{s_i z} = n_i(1) t^z n_i(1)⁻¹`
  have hn : D.weylElement i (1 : Kˣ) ∈ (AlgHom.mapValue (H := H) φ).range :=
    ⟨D.weylElement i 1, by rw [mapValue_weylElement, map_one]⟩
  have h := eq_mul_inv_of_mul_eq (D.weylElement_mul_pointsHom_cocharacter i 1 u z).symm
  rw [Set.mem_ofPred_eq, ← coreflection_eq_flip_reflection, h]
  exact mul_mul_mem_doubleCoset hn hz (inv_mem hn)

variable {φ} {i : ι} {y : Y} {j : ℤ} {u : Kˣ} {ϖ : O}

/-- If `ϖ ∈ O` maps to the unit `u` of `K`, then the powers `uⁿ` with `0 ≤ n` come from `O`. -/
private theorem val_zpow_mem_range (hϖ : φ ϖ = u) {n : ℤ} (hn : 0 ≤ n) :
    (↑(u ^ n) : K) ∈ φ.range := by
  lift n to ℕ using hn
  exact ⟨ϖ ^ n, by simp [hϖ]⟩

/-- **The generic points of an affine root curve.** Let `ϖ ∈ O` map to the unit `u` of `K`. If
`0 ≤ j` and `⟨α_i, y⟩ ≤ j`, then for every unit `a` of `O` the point `λ_y(u) x_i(u⁻ʲ a)` lies in the
double coset of `λ_{y - j α_i^∨}(u)` for `G(O)`. -/
theorem pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset_sub (hϖ : φ ϖ = u)
    (hj : 0 ≤ j) (hij : P.toLinearMap (P.root i) y ≤ j) (a : Oˣ) :
    pointsHom K (T.cocharacter P y) u * D.rootPoints i (.ofAdd (↑(u ^ (-j)) * φ a)) ∈
      doubleCoset (pointsHom K (T.cocharacter P (y - j • P.coroot i)) u)
        (AlgHom.mapValue (H := H) φ).range (AlgHom.mapValue (H := H) φ).range := by
  have ha (b : Oˣ) : (↑(Units.map (φ : O →* K) b) : K) ∈ φ.range := ⟨b, rfl⟩
  have h := D.pointsHom_cocharacter_mul_rootPoints_zpow_neg_mul i y j u (Units.map (φ : O →* K) a)
  rw [Units.coe_map, MonoidHom.coe_ofClass, ← map_inv] at h
  rw [h]
  refine mul_mul_mem_doubleCoset ?_ (mem_doubleCoset_self _ _ _) (mul_mem ?_ ?_) <;>
    refine (D.rootPoints_mem_range_mapValue_iff φ _).mpr ?_
  · exact mul_mem (val_zpow_mem_range hϖ (sub_nonneg.mpr hij))
      (mul_mem (sub_mem (one_mem _) (val_zpow_mem_range hϖ hj)) (ha _))
  · exact ⟨a, rfl⟩
  · exact mul_mem (sub_mem (val_zpow_mem_range hϖ hj) (one_mem _)) (ha _)

/-- Let `ϖ ∈ O` map to the unit `u` of `K`. If `j ≤ 0` or `j ≤ ⟨α_i, y⟩`, then for every `a ∈ O` the
point `λ_y(u) x_i(u⁻ʲ a)` lies in the double coset of `λ_y(u)` for `G(O)`. -/
theorem pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset_self (hϖ : φ ϖ = u)
    (hij : j ≤ max 0 (P.toLinearMap (P.root i) y)) (a : O) :
    pointsHom K (T.cocharacter P y) u * D.rootPoints i (.ofAdd (↑(u ^ (-j)) * φ a)) ∈
      doubleCoset (pointsHom K (T.cocharacter P y) u)
        (AlgHom.mapValue (H := H) φ).range (AlgHom.mapValue (H := H) φ).range := by
  have hpow {n : ℤ} (hn : 0 ≤ n) : (↑(u ^ n) : K) * φ a ∈ φ.range :=
    mul_mem (val_zpow_mem_range hϖ hn) ⟨a, rfl⟩
  obtain hj | hj := le_max_iff.mp hij
  · exact mul_mem_doubleCoset_of_mem_right (mem_doubleCoset_self _ _ _)
      ((D.rootPoints_mem_range_mapValue_iff φ i).mpr (hpow (neg_nonneg.mpr hj)))
  · rw [pointsHom_cocharacter_mul_rootPoints, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    refine (mul_mem_doubleCoset_iff ((D.rootPoints_mem_range_mapValue_iff φ i).mpr
      (hpow ?_))).mpr (mem_doubleCoset_self _ _ _)
    omega

/-- **Double cosets of the points `λ_y(u) x_i(u⁻ʲ a)` below `μ`.** Let `y` lie in the saturated set
of the coweight `μ`, and let `j` be at most the string length of `y` in the direction `α_i`. If
`a ∈ O` is zero or a unit, then `λ_y(u) x_i(u⁻ʲ a)` lies in the double coset of `λ_ν(u)` for `G(O)`,
for a dominant coweight `ν` below `μ`. -/
theorem exists_pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset {b : P.Base} {μ : Y}
    (hy : y ∈ P.flip.saturatedSet b.flip μ) (hj : j ≤ P.flip.saturatedStringLength b.flip μ y i)
    (hϖ : φ ϖ = u) {a : O} (ha : a = 0 ∨ IsUnit a) :
    ∃ ν ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ ∧
      pointsHom K (T.cocharacter P y) u * D.rootPoints i (.ofAdd (↑(u ^ (-j)) * φ a)) ∈
        doubleCoset (pointsHom K (T.cocharacter P ν) u)
          (AlgHom.mapValue (H := H) φ).range (AlgHom.mapValue (H := H) φ).range := by
  -- It suffices to find such a `z` in the saturated set, which can then be made dominant.
  suffices ∃ z ∈ P.flip.saturatedSet b.flip μ,
      pointsHom K (T.cocharacter P y) u * D.rootPoints i (.ofAdd (↑(u ^ (-j)) * φ a)) ∈
        doubleCoset (pointsHom K (T.cocharacter P z) u)
          (AlgHom.mapValue (H := H) φ).range (AlgHom.mapValue (H := H) φ).range by
    obtain ⟨z, hz, h⟩ := this
    obtain ⟨w, hw⟩ := exists_weylGroup_smul_mem_dominantChamber_of_mem_saturatedSet hz
    exact ⟨w • z, hw, mem_saturatedSet_iff.mp hz w,
      (D.doubleCoset_pointsHom_cocharacter_weylGroup_smul φ w z u).symm ▸ h⟩
  obtain hle | hlt := le_or_gt j (max 0 (P.toLinearMap (P.root i) y))
  · exact ⟨y, hy, D.pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset_self hϖ hle a⟩
  obtain ⟨h0, hle⟩ := max_lt_iff.mp hlt
  obtain rfl | ⟨a, rfl⟩ := ha
  · refine ⟨y, hy, ?_⟩
    rw [map_zero, mul_zero, ofAdd_zero, map_one, mul_one]
    exact mem_doubleCoset_self _ _ _
  refine ⟨y - j • P.coroot i, ?_,
    D.pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset_sub hϖ h0.le hle.le a⟩
  lift j to ℕ using h0.le
  rw [natCast_zsmul]
  exact (sub_nsmul_root_mem_saturatedSet_iff (P := P.flip) hy).mpr (mod_cast hj)

end DoubleCoset

section RelativePosition

variable {O : Type*} [CommRing O] [Algebra R O] [Algebra O K] [IsScalarTower R O K]

include D in
/-- **Coweights in one orbit of the Weyl group define the same relative position.** Unlike
`BialgHom.hasRelativePosition_coweightCocharacter_smul_iff`, this needs no connected base, since the
Weyl elements of the root groups are rational points. -/
theorem hasRelativePosition_cocharacter_weylGroup_smul_iff (w : P.flip.weylGroup) (y : Y)
    {g : WithConv (H →ₐ[R] K)} :
    HasRelativePosition O (T.cocharacter P (w • y)) g ↔
      HasRelativePosition O (T.cocharacter P y) g := by
  simp only [hasRelativePosition_iff, D.doubleCoset_pointsHom_cocharacter_weylGroup_smul]

/-- **The relative position on an affine root curve is at most `μ`.** Let `O` be a discrete
valuation ring with uniformizer `ϖ`, let `y` lie in the saturated set of the coweight `μ`, and let
`j` be at most the string length of `y` in the direction `α_i`. Then `λ_y(ϖ) x_i(ϖ⁻ʲ a)` has
relative position at most `μ` for every `a ∈ O`. -/
theorem hasRelativePositionLE_pointsHom_cocharacter_mul_rootPoints [IsDomain O]
    [IsDiscreteValuationRing O] {b : P.Base} {μ y : Y}
    (hy : y ∈ P.flip.saturatedSet b.flip μ) {i : ι} {j : ℤ}
    (hj : j ≤ P.flip.saturatedStringLength b.flip μ y i) {ϖ : O} {u : Kˣ} (hϖ : Irreducible ϖ)
    (hu : algebraMap O K ϖ = u) (a : O) :
    BialgHom.HasRelativePositionLE (X := ULift.{u} (Fin r) →₀ ℤ) O T.coordinateMap.hom b μ
      (pointsHom K (T.cocharacter P y) u *
        D.rootPoints i (.ofAdd (↑(u ^ (-j)) * algebraMap O K a))) := by
  -- If `a = v ϖᵐ` for a unit `v`, then the step `j` with parameter `a` is the step `j - m` with
  -- parameter `v`.
  obtain ⟨m, v, hv, h⟩ : ∃ (m : ℕ) (v : O), (v = 0 ∨ IsUnit v) ∧
      (↑(u ^ (-j)) * algebraMap O K a : K) = ↑(u ^ (-(j - m))) * algebraMap O K v := by
    obtain rfl | ha := eq_or_ne a 0
    · exact ⟨0, 0, .inl rfl, by simp⟩
    obtain ⟨m, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    refine ⟨m, v, .inr v.isUnit, ?_⟩
    rw [map_mul, map_pow, hu, neg_sub, sub_eq_neg_add, zpow_add, zpow_natCast]
    push_cast
    ring
  obtain ⟨ν, hν, hle, hmem⟩ := D.exists_pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset
    (φ := IsScalarTower.toAlgHom R O K) hy (i := i) (j := j - m) (by omega) hu hv
  refine BialgHom.hasRelativePositionLE_iff.mpr ⟨ν, hν, hle, ?_⟩
  rw [h, coweightCocharacter_eq_toLinearMap, ← cocharacter_def]
  exact hasRelativePosition_iff.mpr ⟨ϖ, u, hϖ, hu, hmem⟩

end RelativePosition

section Uniqueness

include D in
/-- The root datum of a system of root groups is finite, since its roots are adjoint weights. -/
private theorem finite_index [Nontrivial R] [Module.Projective R (Bialgebra.CotangentSpace R H)] :
    Finite ι :=
  BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge

variable [Algebra.Smooth R H] {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra R O] [Field K] [Algebra R K] [Algebra O K] [IsScalarTower R O K] [IsFractionRing O K]
  [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]

include D in
/-- **Uniqueness of the dominant relative position** for a smooth group over a commutative ring `R`
with root groups and connected generic fibre `G_K`, for instance a split reductive group over the
ring of integers `R = O` of a `p`-adic field. This is
`BialgHom.eq_of_hasRelativePosition_of_mem_dominantChamber` for `G_O`, whose hypotheses on the
adjoint weights and on the Weyl group follow from the root groups. -/
theorem eq_of_hasRelativePosition_of_mem_dominantChamber {b : P.Base} {μ ν : Y}
    (hμ : μ ∈ dominantChamber P.flip b.flip) (hν : ν ∈ dominantChamber P.flip b.flip)
    {g : WithConv (H →ₐ[R] K)} (hgμ : HasRelativePosition O (T.cocharacter P μ) g)
    (hgν : HasRelativePosition O (T.cocharacter P ν) g) : μ = ν := by
  -- Pass to `G_O`, since `O` has a connected spectrum.
  let D' := D.baseChange O
  have : ConnectedSpace (PrimeSpectrum (K ⊗[O] (O ⊗[R] H))) :=
    (PrimeSpectrum.homeomorphOfRingEquiv
      (Algebra.TensorProduct.cancelBaseChange R O K K H).toRingEquiv).connectedSpace_iff.mpr ‹_›
  have := D'.finite_index
  rw [← hasRelativePosition_baseChangeCocharacter_iff O, ← cocharacter_baseChange, cocharacter_def,
    ← coweightCocharacter_eq_toLinearMap] at hgμ hgν
  refine BialgHom.eq_of_hasRelativePosition_of_mem_dominantChamber (X := ULift.{u} (Fin r) →₀ ℤ)
    (hπ := (T.baseChange O).surjective) (fun χ hχ ↦ ?_)
    -- `rfl`: an automorphism of `P` acts on the characters through its action on the weights.
    (fun i _ ↦ ⟨_, D'.reflection_mem_weylGroup i, fun _ ↦ rfl⟩) hμ hν hgμ hgν
  obtain ⟨i, hi⟩ := D'.nontrivialAdjointWeights_subset_range_root hχ
  exact ⟨i, congrArg Multiplicative.toAdd hi⟩

include D in
/-- **The relative positions of a point form one orbit of the Weyl group**, for a smooth group over
a commutative ring with root groups, a reduced root datum and connected generic fibre. So the double
cosets of `λ_μ(ϖ)` and `λ_ν(ϖ)` are equal if `μ` and `ν` lie in one orbit, and disjoint
otherwise. -/
theorem hasRelativePosition_iff_exists_weylGroup_smul_eq [P.IsReduced] {μ ν : Y}
    {g : WithConv (H →ₐ[R] K)} (hgμ : HasRelativePosition O (T.cocharacter P μ) g) :
    HasRelativePosition O (T.cocharacter P ν) g ↔ ∃ w : P.flip.weylGroup, w • μ = ν := by
  refine ⟨fun hgν ↦ ?_, ?_⟩
  · have := (D.baseChange O).finite_index
    have : Module.Finite ℤ Y := .equiv P.flip.toLinearMap.toPerfPair.symm
    obtain ⟨b⟩ := P.nonempty_base_int
    have := b.flip.isReduced
    have := P.flip.finite_weylGroup_of_base b.flip
    obtain ⟨v, hv⟩ := exists_mem_dominantChamber_of_finite_weylGroup P.flip b.flip μ
    obtain ⟨w, hw⟩ := exists_mem_dominantChamber_of_finite_weylGroup P.flip b.flip ν
    refine ⟨w⁻¹ * v, ?_⟩
    rw [mul_smul, inv_smul_eq_iff]
    exact D.eq_of_hasRelativePosition_of_mem_dominantChamber hv hw
      ((D.hasRelativePosition_cocharacter_weylGroup_smul_iff v μ).mpr hgμ)
      ((D.hasRelativePosition_cocharacter_weylGroup_smul_iff w ν).mpr hgν)
  · rintro ⟨w, rfl⟩
    exact (D.hasRelativePosition_cocharacter_weylGroup_smul_iff w μ).mpr hgμ

end Uniqueness

end TauCeti.SplitMaximalTorus.RootGroups
