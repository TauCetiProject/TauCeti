/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.Padics.Complex.FixedPoints

/-!
# Hodge–Tate weight multiplicities and Hodge–Tate jumps

Let `L` be a finite extension of `ℚ_p` inside `PadicAlgCl p`, and let `W` be a `ℂ_p`-vector space
equipped with a `ℂ_p`-semilinear action `act` of `Gal(PadicAlgCl p / L)`. For each `u : ℤ`, the
twisted invariant space `PadicComplex.hodgeTateTwistInvariants L act hsmul u` (classically
`W{u} := W(u)^{G_L}`) is the `L`-subspace of `W` (with scalars restricted from `PadicAlgCl p` to
`L`) consisting of vectors `w` satisfying `χ(g) ^ u · act g w = w` for all
`g ∈ Gal(PadicAlgCl p / L)`.

When `W` admits a finite `ℂ_p`-basis `e : Basis ι ℂ_p W` of twisted eigenvectors
`act g (e i) = χ(g) ^ (-k i) · e i` (so `W ≃ ⨁ i, ℂ_p(-k i)` is Hodge–Tate with weights `-k i`),
Tate's theorem (`PadicComplex.eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq`) kills every
coordinate with `k i ≠ u` and the Ax–Sen–Tate theorem (`PadicComplex.fixedPoints_algEquiv_eq_range`)
identifies each coordinate with `k i = u` as an element of `L`. This yields an `L`-linear
equivalence `PadicComplex.hodgeTateTwistInvariantsEquivPi` between `W{u}` and `{i // k i = u} → L`,
so `Module.finrank L W{u} = #{i | k i = u}`.

When `W` models the base change `ℂ_p ⊗_{R, γ} T` of an `R`-linear representation `ρ` of
`Gal(PadicAlgCl p / L)` via an equivariant `γ`-semilinear map `ιT : T →ₛₗ[γ] W` whose dual
pullback `(W →ₗ[ℂ_p] ℂ_p) ≃ₗ[ℂ_p] (T →ₛₗ[γ] ℂ_p)` is an equivalence, pulling back the dual basis
of `e` produces a `ℂ_p`-basis `PadicComplex.hodgeTateDualBasis` of `T →ₛₗ[γ] ℂ_p` consisting of
Hodge–Tate maps of weights `k i`. Consequently the multiset of Hodge–Tate jumps is
`Finset.univ.val.map k` (`PadicComplex.hasHodgeTateJumps_of_hodgeTateBasis`), and
`hodgeTateJump j_L ρ γ u = Module.finrank L W{u}`
(`PadicComplex.hodgeTateJump_eq_finrank_hodgeTateTwistInvariants`).

## Main definitions

* `PadicComplex.hodgeTateTwistInvariants`: the `L`-subspace `W{u} = W(u)^{G_L}` of a
  `ℂ_p`-semilinear `Gal(PadicAlgCl p / L)`-space `W`.
* `PadicComplex.hodgeTateTwistInvariantsFromPi`: the `L`-linear map
  `({i // k i = u} → L) →ₗ[L] hodgeTateTwistInvariants L act hsmul u` sending coordinates to their
  `L`-linear combination in the basis `e`.
* `PadicComplex.hodgeTateTwistInvariantsEquivPi`: for a finite `ℂ_p`-basis `e` of twisted
  eigenvectors of weights `-k i`, the `L`-linear equivalence
  `hodgeTateTwistInvariants L act hsmul u ≃ₗ[L] ({i // k i = u} → L)`.
* `PadicComplex.hodgeTateDualBasis`: the `ℂ_p`-basis of `T →ₛₗ[γ] ℂ_p` obtained by pulling back
  `e.dualBasis` along an equivariant `γ`-semilinear map `ιT : T →ₛₗ[γ] W`.

## Main results

* `PadicComplex.algEquiv_smul_coe_intermediateField`: `g ∈ Gal(PadicAlgCl p / L)` fixes every
  element of `L` inside `ℂ_p`.
* `PadicComplex.repr_act`: for a Hodge–Tate basis `e`,
  `e.repr (act g w) i = χ(g) ^ (-k i) * g • e.repr w i`.
* `PadicComplex.mem_hodgeTateTwistInvariants`: membership characterization for
  `hodgeTateTwistInvariants`.
* `PadicComplex.twist_sub_mul_smul_repr_eq`: the coordinate equivariance identity for a vector in
  `hodgeTateTwistInvariants` with respect to a Hodge–Tate basis.
* `PadicComplex.repr_eq_zero_of_mem_hodgeTateTwistInvariants`: coordinates with `k i ≠ u` vanish.
* `PadicComplex.exists_coe_eq_repr_of_mem_hodgeTateTwistInvariants`: coordinates with `k i = u` lie
  in `L`.
* `PadicComplex.sum_smul_mem_hodgeTateTwistInvariants`: any `L`-linear combination of basis vectors
  of weight `-u` lies in `hodgeTateTwistInvariants`.
* `PadicComplex.hodgeTateTwistInvariantsFromPi_apply`,
  `PadicComplex.repr_hodgeTateTwistInvariantsFromPi`,
  `PadicComplex.hodgeTateTwistInvariantsFromPi_bijective`: evaluation, coordinate extraction, and
  bijectivity of `hodgeTateTwistInvariantsFromPi`.
* `PadicComplex.hodgeTateTwistInvariantsEquivPi_symm_apply`,
  `PadicComplex.hodgeTateTwistInvariantsEquivPi_apply`: inverse and forward coordinate formulas for
  `hodgeTateTwistInvariantsEquivPi`.
* `PadicComplex.finrank_hodgeTateTwistInvariants_eq_card`:
  `Module.finrank L (hodgeTateTwistInvariants L act hsmul u) = (Finset.univ.filter (k · = u)).card`.
* `PadicComplex.coord_comp_mem_hodgeTateMaps`, `PadicComplex.hodgeTateDualBasis_mem`: pulling back
  `e.coord i` (or `hodgeTateDualBasis ... i`) along an equivariant `γ`-semilinear map
  `ιT : T →ₛₗ[γ] W` produces a weight-`k i` Hodge–Tate map.
* `PadicComplex.hasHodgeTateJumps_of_hodgeTateBasis`: the multiset of Hodge–Tate jumps is
  `Finset.univ.val.map k`.
* `PadicComplex.hodgeTateJump_eq_finrank_hodgeTateTwistInvariants`: equality
  `hodgeTateJump j_L ρ γ u = Module.finrank L (hodgeTateTwistInvariants L act hsmul u)`.

## References

* J. Tate, *p-divisible groups*, Local Fields (Driebergen, 1966), Springer, 1967, §3.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §2.
-/

public section

open Topology Filter Module

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Every `g : Gal(PadicAlgCl p / L)` fixes the image of `a : L` inside `ℂ_p`. -/
theorem algEquiv_smul_coe_intermediateField {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (a : L) :
    g • ((a : PadicAlgCl p) : ℂ_[p]) = ((a : PadicAlgCl p) : ℂ_[p]) := by
  rw [UniformSpace.Completion.algEquiv_smul_coe]
  exact congrArg ((↑) : PadicAlgCl p → ℂ_[p]) (g.commutes a)

section SemilinearBasis

variable {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
  (act : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) → W →+ W)
  (hsmul : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (c : ℂ_[p]) (w : W),
    act g (c • w) = (g • c) • act g w)

include hsmul in
/-- For a `ℂ_p`-basis `e` of twisted eigenvectors `act g (e j) = χ(g) ^ (-k j) · e j`, the
`i`-th coordinate of `act g w` is `χ(g) ^ (-k i) * g • e.repr w i`. -/
theorem repr_act {ι : Type*} (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (w : W) (i : ι) :
    e.repr (act g w) i = twist (-k i) g.toRingEquiv * g • e.repr w i := by
  classical
  have hact : act g w =
      ∑ j ∈ (e.repr w).support, (twist (-k j) g.toRingEquiv * g • e.repr w j) • e j := by
    conv_lhs => rw [← e.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, hsmul, he, smul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  have hcoord := congrArg (fun v : W ↦ e.coord i v) hact
  simp only [map_sum, LinearMap.map_smul, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at hcoord
  split_ifs at hcoord with hi
  · exact hcoord
  · simp [hcoord, Finsupp.notMem_support_iff.mp hi]

section TwistInvariants

variable [Module (PadicAlgCl p) W] [IsScalarTower (PadicAlgCl p) ℂ_[p] W]

/-- The `L`-vector space `W{u} = W(u)^{G_L}` of twisted `Gal(PadicAlgCl p / L)`-invariants of `W`:
vectors `w : W` (viewed in `RestrictScalars L (PadicAlgCl p) W`) satisfying
`χ(g) ^ u · act g w = w` for all `g : Gal(PadicAlgCl p / L)`. -/
noncomputable def hodgeTateTwistInvariants (u : ℤ) :
    Submodule L (RestrictScalars L (PadicAlgCl p) W) where
  carrier := {w | ∀ g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p,
    twist u g.toRingEquiv • act g (RestrictScalars.addEquiv L (PadicAlgCl p) W w) =
      RestrictScalars.addEquiv L (PadicAlgCl p) W w}
  zero_mem' g := by simp
  add_mem' hw hw' g := by
    simp only [map_add, smul_add, hw g, hw' g]
  smul_mem' c w hw g := by
    rw [RestrictScalars.addEquiv_map_smul, IntermediateField.algebraMap_apply,
      ← algebraMap_smul (R := PadicAlgCl p) ℂ_[p] (c : PadicAlgCl p), ← coe_eq, hsmul,
      algEquiv_smul_coe_intermediateField, smul_comm (twist u g.toRingEquiv), hw g]

variable {L act hsmul} in
/-- Characterization of membership in `hodgeTateTwistInvariants`. -/
@[simp]
theorem mem_hodgeTateTwistInvariants {u : ℤ} {w : RestrictScalars L (PadicAlgCl p) W} :
    w ∈ hodgeTateTwistInvariants L act hsmul u ↔
      ∀ g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p,
        twist u g.toRingEquiv • act g (RestrictScalars.addEquiv L (PadicAlgCl p) W w) =
          RestrictScalars.addEquiv L (PadicAlgCl p) W w :=
  Iff.rfl

/-- Coordinate equivariance for a twisted invariant vector in a Hodge–Tate basis: if
`w ∈ W{u}` and `act g (e j) = χ(g) ^ (-k j) · e j`, then each coordinate satisfies
`χ(g) ^ (u - k i) * g • (e.repr w i) = e.repr w i`. -/
theorem twist_sub_mul_smul_repr_eq {ι : Type*} (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) {u : ℤ}
    {w : RestrictScalars L (PadicAlgCl p) W} (hw : w ∈ hodgeTateTwistInvariants L act hsmul u)
    (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι) :
    twist (u - k i) g.toRingEquiv *
        g • e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i =
      e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i := by
  have hEq := congrArg (fun v : W ↦ e.repr v i) (hw g)
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, repr_act L act hsmul e he,
    ← mul_assoc, ← twist_add, ← sub_eq_add_neg] at hEq
  exact hEq

/-- By Tate's theorem, every coordinate of a vector in `W{u}` at a basis index `i` with `k i ≠ u`
vanishes. -/
theorem repr_eq_zero_of_mem_hodgeTateTwistInvariants [FiniteDimensional ℚ_[p] L]
    {ι : Type*} (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) {u : ℤ}
    {w : RestrictScalars L (PadicAlgCl p) W} (hw : w ∈ hodgeTateTwistInvariants L act hsmul u)
    {i : ι} (hi : k i ≠ u) :
    e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i = 0 := by
  refine eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq (K := L)
    (sub_ne_zero.mpr hi.symm) fun g ↦ ?_
  simpa only [← twist_def] using twist_sub_mul_smul_repr_eq L act hsmul e he hw g i

/-- By the Ax–Sen–Tate theorem, every coordinate of a vector in `W{u}` at a basis index `i` with
`k i = u` lies in `L`. -/
theorem exists_coe_eq_repr_of_mem_hodgeTateTwistInvariants [FiniteDimensional ℚ_[p] L]
    {ι : Type*} (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) {u : ℤ}
    {w : RestrictScalars L (PadicAlgCl p) W} (hw : w ∈ hodgeTateTwistInvariants L act hsmul u)
    {i : ι} (hi : k i = u) :
    ∃ a : L, ((a : PadicAlgCl p) : ℂ_[p]) =
      e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i := by
  have hfix : e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w) i ∈
      MulAction.fixedPoints (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) ℂ_[p] := fun g ↦ by
    have h := twist_sub_mul_smul_repr_eq L act hsmul e he hw g i
    rw [hi, sub_self, twist_zero, one_mul] at h
    exact h
  exact (fixedPoints_algEquiv_eq_range L).subset hfix

/-- Any `L`-linear combination of basis vectors of weight `-u` lies in
`hodgeTateTwistInvariants L act hsmul u`. -/
theorem sum_smul_mem_hodgeTateTwistInvariants {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W)
    {k : ι → ℤ} (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) {u : ℤ}
    (c : {i : ι // k i = u} → L) :
    (RestrictScalars.addEquiv L (PadicAlgCl p) W).symm
        (∑ i : {i : ι // k i = u}, (((c i : L) : PadicAlgCl p) : ℂ_[p]) • e i.val) ∈
      hodgeTateTwistInvariants L act hsmul u := by
  rw [mem_hodgeTateTwistInvariants]
  intro g
  rw [AddEquiv.apply_symm_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsmul, he, algEquiv_smul_coe_intermediateField, smul_smul, smul_smul, mul_right_comm,
    i.property, ← twist_add, add_neg_cancel, twist_zero, one_mul]

/-- The `L`-linear map sending a tuple `c : {i // k i = u} → L` to the corresponding `L`-linear
combination of basis vectors of weight `-u` in `hodgeTateTwistInvariants L act hsmul u`. -/
noncomputable def hodgeTateTwistInvariantsFromPi {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W)
    {k : ι → ℤ} (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ) :
    ({i : ι // k i = u} → L) →ₗ[L] hodgeTateTwistInvariants L act hsmul u where
  toFun c := ⟨_, sum_smul_mem_hodgeTateTwistInvariants L act hsmul e he c⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext; apply (RestrictScalars.addEquiv L (PadicAlgCl p) W).injective
    simp [UniformSpace.Completion.coe_add, ← Finset.sum_add_distrib, add_smul]
  map_smul' a c := by
    apply Subtype.ext; apply (RestrictScalars.addEquiv L (PadicAlgCl p) W).injective
    simp [RestrictScalars.addEquiv_map_smul, IntermediateField.algebraMap_apply,
      ← algebraMap_smul (R := PadicAlgCl p) ℂ_[p] (a : PadicAlgCl p), ← coe_eq,
      UniformSpace.Completion.coe_mul, Finset.smul_sum, smul_smul]

/-- Evaluation formula for `hodgeTateTwistInvariantsFromPi`. -/
@[simp]
theorem hodgeTateTwistInvariantsFromPi_apply {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W)
    {k : ι → ℤ} (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ)
    (c : {i : ι // k i = u} → L) :
    RestrictScalars.addEquiv L (PadicAlgCl p) W
        (hodgeTateTwistInvariantsFromPi L act hsmul e he u c).val =
      ∑ i : {i : ι // k i = u}, (((c i : L) : PadicAlgCl p) : ℂ_[p]) • e i.val :=
  AddEquiv.apply_symm_apply _ _

/-- Coordinate extraction for `hodgeTateTwistInvariantsFromPi`: the `i`-th `e`-coordinate of
`hodgeTateTwistInvariantsFromPi L act hsmul e he u c` is `c i`. -/
theorem repr_hodgeTateTwistInvariantsFromPi {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W)
    {k : ι → ℤ} (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ)
    (c : {i : ι // k i = u} → L) (i : {i : ι // k i = u}) :
    e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W
        (hodgeTateTwistInvariantsFromPi L act hsmul e he u c).val) i.val =
      (((c i : L) : PadicAlgCl p) : ℂ_[p]) := by
  classical
  have hEq : e.coord i.val (RestrictScalars.addEquiv L (PadicAlgCl p) W
      (hodgeTateTwistInvariantsFromPi L act hsmul e he u c).val) =
      (((c i : L) : PadicAlgCl p) : ℂ_[p]) := by
    rw [hodgeTateTwistInvariantsFromPi_apply]
    simp only [map_sum, LinearMap.map_smul, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Subtype.val_injective.ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  simpa only [Basis.coord_apply] using hEq

/-- For a finite extension `L / ℚ_p`, `hodgeTateTwistInvariantsFromPi` is bijective. -/
theorem hodgeTateTwistInvariantsFromPi_bijective [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ) :
    Function.Bijective (hodgeTateTwistInvariantsFromPi L act hsmul e he u) := by
  refine ⟨fun c₁ c₂ h ↦ ?_, fun w ↦ ?_⟩
  · ext i
    apply UniformSpace.Completion.coe_injective
    rw [← repr_hodgeTateTwistInvariantsFromPi L act hsmul e he u c₁ i,
      ← repr_hodgeTateTwistInvariantsFromPi L act hsmul e he u c₂ i, h]
  · refine ⟨fun i ↦ (exists_coe_eq_repr_of_mem_hodgeTateTwistInvariants L act hsmul e he
      w.property i.property).choose, ?_⟩
    apply Subtype.ext; apply (RestrictScalars.addEquiv L (PadicAlgCl p) W).injective
    rw [hodgeTateTwistInvariantsFromPi_apply]
    trans ∑ i : {i : ι // k i = u},
        e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val) i.val • e i.val
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(exists_coe_eq_repr_of_mem_hodgeTateTwistInvariants L act hsmul e he
        w.property i.property).choose_spec]
    · conv_rhs => rw [← e.sum_repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val)]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ k i = u)]
      have h0 : ∑ i : {i : ι // ¬k i = u},
          e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val) i.val • e i.val = 0 :=
        Fintype.sum_eq_zero _ fun i ↦ by
          rw [repr_eq_zero_of_mem_hodgeTateTwistInvariants L act hsmul e he w.property i.property,
            zero_smul]
      rw [h0, add_zero]

/-- For a finite `ℂ_p`-basis `e` of twisted eigenvectors `act g (e i) = χ(g) ^ (-k i) · e i` over
a finite extension `L / ℚ_p`, the `e`-coordinates at `{i // k i = u}` identify
`hodgeTateTwistInvariants L act hsmul u` `L`-linearly with `{i // k i = u} → L`. -/
noncomputable def hodgeTateTwistInvariantsEquivPi [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ) :
    hodgeTateTwistInvariants L act hsmul u ≃ₗ[L] ({i : ι // k i = u} → L) :=
  (LinearEquiv.ofBijective (hodgeTateTwistInvariantsFromPi L act hsmul e he u)
    (hodgeTateTwistInvariantsFromPi_bijective L act hsmul e he u)).symm

/-- Inverse formula for `hodgeTateTwistInvariantsEquivPi`. -/
@[simp]
theorem hodgeTateTwistInvariantsEquivPi_symm_apply [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ)
    (c : {i : ι // k i = u} → L) :
    RestrictScalars.addEquiv L (PadicAlgCl p) W
        ((hodgeTateTwistInvariantsEquivPi L act hsmul e he u).symm c).val =
      ∑ i : {i : ι // k i = u}, (((c i : L) : PadicAlgCl p) : ℂ_[p]) • e i.val := by
  rw [hodgeTateTwistInvariantsEquivPi, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    hodgeTateTwistInvariantsFromPi_apply]

/-- Forward coordinate formula for `hodgeTateTwistInvariantsEquivPi`. -/
@[simp]
theorem hodgeTateTwistInvariantsEquivPi_apply [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ)
    (w : hodgeTateTwistInvariants L act hsmul u) (i : {i : ι // k i = u}) :
    ((hodgeTateTwistInvariantsEquivPi L act hsmul e he u w i : PadicAlgCl p) : ℂ_[p]) =
      e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val) i.val := by
  rw [← repr_hodgeTateTwistInvariantsFromPi L act hsmul e he u
      (hodgeTateTwistInvariantsEquivPi L act hsmul e he u w) i]
  have hsymm : hodgeTateTwistInvariantsFromPi L act hsmul e he u
      (hodgeTateTwistInvariantsEquivPi L act hsmul e he u w) = w := by
    rw [← LinearEquiv.ofBijective_apply (f := hodgeTateTwistInvariantsFromPi L act hsmul e he u)
      (hf := hodgeTateTwistInvariantsFromPi_bijective L act hsmul e he u)]
    exact (hodgeTateTwistInvariantsEquivPi L act hsmul e he u).symm_apply_apply w
  rw [hsymm]

/-- The `L`-dimension of `hodgeTateTwistInvariants L act hsmul u` equals the number of basis
elements of weight `-u`. -/
theorem finrank_hodgeTateTwistInvariants_eq_card [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ) :
    Module.finrank L (hodgeTateTwistInvariants L act hsmul u) =
      (Finset.univ.filter fun i ↦ k i = u).card := by
  rw [(hodgeTateTwistInvariantsEquivPi L act hsmul e he u).finrank_eq, Module.finrank_pi,
    Fintype.card_subtype]

end TwistInvariants

section RepresentationComparison

variable {R T : Type*} [CommSemiring R] [AddCommMonoid T] [Module R T]
  {ρ : Representation R (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) T} {γ : R →+* ℂ_[p]}

include hsmul in
/-- Pulling back the `i`-th coordinate functional `e.coord i` along an equivariant `γ`-semilinear
map `ιT : T →ₛₗ[γ] W` produces a Hodge–Tate map of weight `k i`. -/
theorem coord_comp_mem_hodgeTateMaps {ι : Type*} (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (ιT : T →ₛₗ[γ] W) (hι : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
      act g (ιT x) = ιT (ρ g x)) (i : ι) :
    (e.coord i).comp ιT ∈
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ (k i) := by
  refine mem_hodgeTateMaps.mpr fun x ↦ Eventually.of_forall fun g ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Basis.coord_apply, Basis.coord_apply, ← hι g x,
    repr_act L act hsmul e he g (ιT x) i, AlgEquiv.restrictScalarsHom_apply,
    UniformSpace.Completion.algEquiv_restrictScalars_smul (R := ℚ_[p])]
  rfl

/-- Given a finite `ℂ_p`-basis `e` of `W` and a `γ`-semilinear map `ιT : T →ₛₗ[γ] W` whose dual
pullback `(W →ₗ[ℂ_p] ℂ_p) → (T →ₛₗ[γ] ℂ_p)` is bijective, pulling back `e.dualBasis` along `ιT`
produces a `ℂ_p`-basis of `T →ₛₗ[γ] ℂ_p`. -/
noncomputable def hodgeTateDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℂ_[p] W)
    (ιT : T →ₛₗ[γ] W)
    (hdual : Function.Bijective (fun φ : W →ₗ[ℂ_[p]] ℂ_[p] ↦ φ.comp ιT)) :
    Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) :=
  e.dualBasis.map <| LinearEquiv.ofBijective
    { toFun := fun φ ↦ φ.comp ιT
      map_add' := fun φ ψ ↦ LinearMap.add_comp ιT ψ φ
      map_smul' := fun c φ ↦ LinearMap.smul_comp c φ ιT } hdual

include hsmul in
/-- If `e` is a Hodge–Tate basis of weights `-k i` and `ιT : T →ₛₗ[γ] W` is equivariant, then
each element `hodgeTateDualBasis e ιT hdual i` is a Hodge–Tate map of weight `k i`. -/
theorem hodgeTateDualBasis_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℂ_[p] W)
    {k : ι → ℤ} (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (ιT : T →ₛₗ[γ] W) (hι : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
      act g (ιT x) = ιT (ρ g x))
    (hdual : Function.Bijective (fun φ : W →ₗ[ℂ_[p]] ℂ_[p] ↦ φ.comp ιT)) (i : ι) :
    hodgeTateDualBasis e ιT hdual i ∈
      hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ (k i) := by
  simpa only [hodgeTateDualBasis, Basis.map_apply, LinearEquiv.ofBijective_apply,
    LinearMap.coe_mk, AddHom.coe_mk, congrFun e.coe_dualBasis i] using
    coord_comp_mem_hodgeTateMaps L act hsmul e he ιT hι i

include hsmul in
/-- **Multiset of Hodge–Tate jumps from a Hodge–Tate basis of `W`.** If `W` has a finite
`ℂ_p`-basis `e` of twisted eigenvectors `act g (e i) = χ(g) ^ (-k i) · e i` and an equivariant
`γ`-semilinear map `ιT : T →ₛₗ[γ] W` whose dual pullback is bijective, then the multiset of
Hodge–Tate jumps is `Finset.univ.val.map k`. -/
theorem hasHodgeTateJumps_of_hodgeTateBasis [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (ιT : T →ₛₗ[γ] W) (hι : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
      act g (ιT x) = ιT (ρ g x))
    (hdual : Function.Bijective (fun φ : W →ₗ[ℂ_[p]] ℂ_[p] ↦ φ.comp ιT)) :
    HasHodgeTateJumps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ (Finset.univ.val.map k) := by
  classical
  exact hasHodgeTateJumps_of_basis L.range_restrictScalarsHom_mem_nhds_one
    (hodgeTateDualBasis e ιT hdual) (hodgeTateDualBasis_mem L act hsmul e he ιT hι hdual)

variable [Module (PadicAlgCl p) W] [IsScalarTower (PadicAlgCl p) ℂ_[p] W]

/-- **Hodge–Tate jumps equal twisted-invariant multiplicities.** If `W` has a finite `ℂ_p`-basis
`e` of twisted eigenvectors `act g (e i) = χ(g) ^ (-k i) · e i` and an equivariant `γ`-semilinear
map `ιT : T →ₛₗ[γ] W` identifying `W →ₗ[ℂ_p] ℂ_p` with `T →ₛₗ[γ] ℂ_p` by precomposition, then
`hodgeTateJump j_L ρ γ u = Module.finrank L (hodgeTateTwistInvariants L act hsmul u)`. -/
theorem hodgeTateJump_eq_finrank_hodgeTateTwistInvariants [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Finite ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (ιT : T →ₛₗ[γ] W) (hι : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
      act g (ιT x) = ιT (ρ g x))
    (hdual : Function.Bijective (fun φ : W →ₗ[ℂ_[p]] ℂ_[p] ↦ φ.comp ιT)) (u : ℤ) :
    hodgeTateJump (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ u =
      Module.finrank L (hodgeTateTwistInvariants L act hsmul u) := by
  classical
  have := Fintype.ofFinite ι
  rw [hodgeTateJump_eq_card_of_basis L.range_restrictScalarsHom_mem_nhds_one
      (hodgeTateDualBasis e ιT hdual) (hodgeTateDualBasis_mem L act hsmul e he ιT hι hdual) u,
    finrank_hodgeTateTwistInvariants_eq_card L act hsmul e he u]

end RepresentationComparison

end SemilinearBasis

end PadicComplex
