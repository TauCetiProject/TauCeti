/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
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
of `e` produces a `ℂ_p`-basis of `T →ₛₗ[γ] ℂ_p` consisting of Hodge–Tate maps of weights `k i`.
Consequently `hodgeTateJump j_L ρ γ u = Module.finrank L W{u}`
(`PadicComplex.hodgeTateJump_eq_finrank_hodgeTateTwistInvariants`), and the multiset of
Hodge–Tate jumps is `Finset.univ.val.map k`
(`PadicComplex.hasHodgeTateJumps_of_hodgeTateBasis`).

## Main definitions

* `PadicComplex.hodgeTateTwistInvariants`: the `L`-subspace `W{u} = W(u)^{G_L}` of a
  `ℂ_p`-semilinear `Gal(PadicAlgCl p / L)`-space `W`.
* `PadicComplex.hodgeTateTwistInvariantsEquivPi`: for a finite `ℂ_p`-basis `e` of twisted
  eigenvectors of weights `-k i`, the `L`-linear equivalence
  `hodgeTateTwistInvariants L act hsmul u ≃ₗ[L] ({i // k i = u} → L)`.

## Main results

* `PadicComplex.mem_hodgeTateTwistInvariants`: membership characterization for
  `hodgeTateTwistInvariants`.
* `PadicComplex.twist_sub_mul_smul_repr_eq`: the coordinate equivariance identity for a vector in
  `hodgeTateTwistInvariants` with respect to a Hodge–Tate basis.
* `PadicComplex.repr_eq_zero_of_mem_hodgeTateTwistInvariants`: coordinates with `k i ≠ u` vanish.
* `PadicComplex.exists_coe_eq_repr_of_mem_hodgeTateTwistInvariants`: coordinates with `k i = u` lie
  in `L`.
* `PadicComplex.sum_smul_mem_hodgeTateTwistInvariants`: any `L`-linear combination of basis vectors
  of weight `-u` lies in `hodgeTateTwistInvariants`.
* `PadicComplex.hodgeTateTwistInvariantsEquivPi_apply`,
  `PadicComplex.hodgeTateTwistInvariantsEquivPi_symm_apply`: forward and inverse coordinate
  formulas for `hodgeTateTwistInvariantsEquivPi`.
* `PadicComplex.finrank_hodgeTateTwistInvariants_eq_card`:
  `Module.finrank L (hodgeTateTwistInvariants L act hsmul u) = (Finset.univ.filter (k · = u)).card`.
* `PadicComplex.range_restrictScalarsHom_mem_nhds_one`: for a finite extension `L / ℚ_p` inside
  `PadicAlgCl p`, the image of `AlgEquiv.restrictScalarsHom ℚ_[p]` is a Krull neighbourhood of `1`.
* `PadicComplex.coord_comp_mem_hodgeTateMaps`: pulling back `e.coord i` along an equivariant
  `γ`-semilinear map `ιT : T →ₛₗ[γ] W` produces a weight-`k i` Hodge–Tate map.
* `PadicComplex.hodgeTateJump_eq_finrank_hodgeTateTwistInvariants`: equality
  `hodgeTateJump j_L ρ γ u = Module.finrank L (hodgeTateTwistInvariants L act hsmul u)`.
* `PadicComplex.hasHodgeTateJumps_of_hodgeTateBasis`: the multiset of Hodge–Tate jumps is
  `Finset.univ.val.map k`.

## References

* J. Tate, *p-divisible groups*, Local Fields (Driebergen, 1966), Springer, 1967, §3.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §2.
-/

public section

open Topology Filter Module

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- For a finite extension `L / ℚ_p` inside `PadicAlgCl p`, the image of
`AlgEquiv.restrictScalarsHom ℚ_[p] : Gal(PadicAlgCl p / L) →* Gal(PadicAlgCl p / ℚ_p)` is a
Krull neighbourhood of `1`. -/
theorem range_restrictScalarsHom_mem_nhds_one [FiniteDimensional ℚ_[p] L] :
    Set.range (AlgEquiv.restrictScalarsHom ℚ_[p] :
      (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ∈
        𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
  refine Filter.mem_of_superset (L.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun σ hσ ↦ ?_
  let gL : PadicAlgCl p ≃ₐ[L] PadicAlgCl p :=
    { σ.toRingEquiv with
      map_smul' := fun c y ↦ by
        have hc : σ (c : PadicAlgCl p) = c :=
          (IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ c c.property
        simp [Algebra.smul_def, hc] }
  refine ⟨gL, ?_⟩
  ext y
  simp only [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.coe_restrictScalars, gL,
    AlgEquiv.coe_mk, AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe]

section TwistInvariants

variable {W : Type*} [AddCommGroup W] [Module ℂ_[p] W] [Module (PadicAlgCl p) W]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] W]
  (act : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) → W →+ W)
  (hsmul : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (c : ℂ_[p]) (w : W),
    act g (c • w) = (g • c) • act g w)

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
    have hc : g • ((c : PadicAlgCl p) : ℂ_[p]) = ((c : PadicAlgCl p) : ℂ_[p]) := by
      rw [UniformSpace.Completion.algEquiv_smul_coe]
      exact congrArg ((↑) : PadicAlgCl p → ℂ_[p]) (g.commutes c)
    rw [RestrictScalars.addEquiv_map_smul, IntermediateField.algebraMap_apply,
      ← algebraMap_smul (R := PadicAlgCl p) ℂ_[p] (c : PadicAlgCl p), ← coe_eq, hsmul, hc,
      smul_comm (twist u g.toRingEquiv), hw g]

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
  classical
  let w' : W := RestrictScalars.addEquiv L (PadicAlgCl p) W w
  have hact : twist u g.toRingEquiv • act g w' =
      ∑ j ∈ (e.repr w').support,
        (twist (u - k j) g.toRingEquiv * g • e.repr w' j) • e j := by
    conv_lhs => rw [← e.linearCombination_repr w', Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, hsmul, he, Finset.smul_sum, smul_smul, sub_eq_add_neg, twist_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  have hEq := congrArg (fun v : W ↦ e.coord i v) (hact.symm.trans (hw g))
  simp only [map_sum, LinearMap.map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at hEq
  split_ifs at hEq with hi
  · exact hEq
  · simp [w', Finsupp.notMem_support_iff.mp hi]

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
  classical
  rw [mem_hodgeTateTwistInvariants]
  intro g
  rw [AddEquiv.apply_symm_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsmul, he, UniformSpace.Completion.algEquiv_smul_coe]
  have hc : ((g (c i : PadicAlgCl p) : PadicAlgCl p) : ℂ_[p]) =
      (((c i : L) : PadicAlgCl p) : ℂ_[p]) :=
    congrArg ((↑) : PadicAlgCl p → ℂ_[p]) (g.commutes (c i))
  rw [hc, smul_smul, smul_smul, mul_right_comm, i.property, ← twist_add, add_neg_cancel,
    twist_zero, one_mul]

/-- For a finite `ℂ_p`-basis `e` of twisted eigenvectors `act g (e i) = χ(g) ^ (-k i) · e i` over
a finite extension `L / ℚ_p`, the `e`-coordinates at `{i // k i = u}` identify
`hodgeTateTwistInvariants L act hsmul u` `L`-linearly with `{i // k i = u} → L`. -/
noncomputable def hodgeTateTwistInvariantsEquivPi [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ) :
    hodgeTateTwistInvariants L act hsmul u ≃ₗ[L] ({i : ι // k i = u} → L) := by
  classical
  let invL : ({i : ι // k i = u} → L) →ₗ[L] hodgeTateTwistInvariants L act hsmul u :=
    { toFun := fun c ↦ ⟨_, sum_smul_mem_hodgeTateTwistInvariants L act hsmul e he c⟩
      map_add' := fun c₁ c₂ ↦ by
        apply Subtype.ext; apply (RestrictScalars.addEquiv L (PadicAlgCl p) W).injective
        simp [UniformSpace.Completion.coe_add, ← Finset.sum_add_distrib, add_smul]
      map_smul' := fun a c ↦ by
        apply Subtype.ext; apply (RestrictScalars.addEquiv L (PadicAlgCl p) W).injective
        simp [RestrictScalars.addEquiv_map_smul, IntermediateField.algebraMap_apply,
          ← algebraMap_smul (R := PadicAlgCl p) ℂ_[p] (a : PadicAlgCl p), ← coe_eq,
          UniformSpace.Completion.coe_mul, Finset.smul_sum, smul_smul] }
  have hcoord : ∀ (c : {i : ι // k i = u} → L) (i : {i : ι // k i = u}),
      e.coord i.val (RestrictScalars.addEquiv L (PadicAlgCl p) W (invL c).val) =
        (((c i : L) : PadicAlgCl p) : ℂ_[p]) := fun c i ↦ by
    simp only [invL, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.apply_symm_apply, map_sum,
      LinearMap.map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Subtype.val_injective.ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  have hinj : Function.Injective invL := fun c₁ c₂ h ↦ by
    ext i
    apply UniformSpace.Completion.coe_injective
    rw [← hcoord c₁ i, ← hcoord c₂ i, h]
  have hsurj : Function.Surjective invL := fun w ↦ by
    refine ⟨fun i ↦ (exists_coe_eq_repr_of_mem_hodgeTateTwistInvariants L act hsmul e he
      w.property i.property).choose, ?_⟩
    apply Subtype.ext; apply (RestrictScalars.addEquiv L (PadicAlgCl p) W).injective
    simp only [invL, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.apply_symm_apply]
    trans ∑ i : {i : ι // k i = u},
        e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val) i.val • e i.val
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(exists_coe_eq_repr_of_mem_hodgeTateTwistInvariants L act hsmul e he
        w.property i.property).choose_spec]
    · conv_rhs => rw [← e.sum_repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val)]
      rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ k i = u) (fun _ ↦ by simp)
          (fun i ↦ e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val) i • e i),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ k i = u)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬k i = u),
          e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val) i • e i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [repr_eq_zero_of_mem_hodgeTateTwistInvariants L act hsmul e he w.property
            (Finset.mem_filter.mp hi).right, zero_smul]
      rw [h0, add_zero]
  exact (LinearEquiv.ofBijective invL ⟨hinj, hsurj⟩).symm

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
  classical
  exact AddEquiv.apply_symm_apply _ _

/-- Forward coordinate formula for `hodgeTateTwistInvariantsEquivPi`. -/
@[simp]
theorem hodgeTateTwistInvariantsEquivPi_apply [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ)
    (w : hodgeTateTwistInvariants L act hsmul u) (i : {i : ι // k i = u}) :
    ((hodgeTateTwistInvariantsEquivPi L act hsmul e he u w i : PadicAlgCl p) : ℂ_[p]) =
      e.repr (RestrictScalars.addEquiv L (PadicAlgCl p) W w.val) i.val := by
  classical
  have hw := congrArg (fun v : hodgeTateTwistInvariants L act hsmul u ↦
      e.coord i.val (RestrictScalars.addEquiv L (PadicAlgCl p) W v.val))
    ((hodgeTateTwistInvariantsEquivPi L act hsmul e he u).symm_apply_apply w)
  rw [hodgeTateTwistInvariantsEquivPi_symm_apply] at hw
  simp only [map_sum, LinearMap.map_smul, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hw
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Subtype.val_injective.ne hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hw
  simpa using hw

/-- The `L`-dimension of `hodgeTateTwistInvariants L act hsmul u` equals the number of basis
elements of weight `-u`. -/
theorem finrank_hodgeTateTwistInvariants_eq_card [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i) (u : ℤ) :
    Module.finrank L (hodgeTateTwistInvariants L act hsmul u) =
      (Finset.univ.filter fun i ↦ k i = u).card := by
  classical
  rw [(hodgeTateTwistInvariantsEquivPi L act hsmul e he u).finrank_eq, Module.finrank_pi,
    Fintype.card_subtype]

end TwistInvariants

section RepresentationComparison

variable {W : Type*} [AddCommGroup W] [Module ℂ_[p] W]
  (act : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) → W →+ W)
  (hsmul : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (c : ℂ_[p]) (w : W),
    act g (c • w) = (g • c) • act g w)
  {R T : Type*} [CommSemiring R] [AddCommMonoid T] [Module R T]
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
  classical
  refine mem_hodgeTateMaps.mpr fun x ↦ Eventually.of_forall fun g ↦ ?_
  have hact : ιT (ρ g x) =
      ∑ j ∈ (e.repr (ιT x)).support,
        (twist (-k j) g.toRingEquiv * g • e.repr (ιT x) j) • e j := by
    rw [← hι g x]
    conv_lhs => rw [← e.linearCombination_repr (ιT x), Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, hsmul, he, smul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  have hcoord := congrArg (fun v : W ↦ e.coord i v) hact
  simp only [map_sum, LinearMap.map_smul, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at hcoord
  rw [LinearMap.comp_apply, Basis.coord_apply, hcoord, AlgEquiv.restrictScalarsHom_apply,
    UniformSpace.Completion.algEquiv_restrictScalars_smul (R := ℚ_[p])]
  split_ifs with hi
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hi]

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
  let pullEquiv : (W →ₗ[ℂ_[p]] ℂ_[p]) ≃ₗ[ℂ_[p]] (T →ₛₗ[γ] ℂ_[p]) :=
    LinearEquiv.ofBijective
      { toFun := fun φ ↦ φ.comp ιT
        map_add' := fun φ ψ ↦ LinearMap.add_comp ιT ψ φ
        map_smul' := fun c φ ↦ LinearMap.smul_comp c φ ιT } hdual
  let b : Basis ι ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) := e.dualBasis.map pullEquiv
  have hdual_eq : ∀ i, e.dualBasis i = e.coord i := fun i ↦ by
    apply e.ext
    intro j
    simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hb : ∀ i, b i ∈ hodgeTateMaps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ (k i) := fun i ↦ by
    simpa only [b, Basis.map_apply, pullEquiv, LinearEquiv.ofBijective_apply, LinearMap.coe_mk,
      AddHom.coe_mk, hdual_eq] using
      coord_comp_mem_hodgeTateMaps L act hsmul e he ιT hι i
  rw [hodgeTateJump_eq_card_of_basis (range_restrictScalarsHom_mem_nhds_one L) b hb u,
    finrank_hodgeTateTwistInvariants_eq_card L act hsmul e he u]

include hsmul in
/-- **Multiset of Hodge–Tate jumps from a Hodge–Tate basis of `W`.** Under the hypotheses of
`hodgeTateJump_eq_finrank_hodgeTateTwistInvariants`, the multiset of Hodge–Tate jumps is
`Finset.univ.val.map k`. -/
theorem hasHodgeTateJumps_of_hodgeTateBasis [FiniteDimensional ℚ_[p] L]
    {ι : Type*} [Fintype ι] (e : Basis ι ℂ_[p] W) {k : ι → ℤ}
    (he : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ι),
      act g (e i) = twist (-k i) g.toRingEquiv • e i)
    (ιT : T →ₛₗ[γ] W) (hι : ∀ (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : T),
      act g (ιT x) = ιT (ρ g x))
    (hdual : Function.Bijective (fun φ : W →ₗ[ℂ_[p]] ℂ_[p] ↦ φ.comp ιT)) :
    HasHodgeTateJumps (AlgEquiv.restrictScalarsHom ℚ_[p]) ρ γ (Finset.univ.val.map k) := by
  rw [hasHodgeTateJumps_iff]
  intro u
  rw [hodgeTateJump_eq_finrank_hodgeTateTwistInvariants L act hsmul e he ιT hι hdual u,
    finrank_hodgeTateTwistInvariants_eq_card L act hsmul e he u, Multiset.count_map,
    Finset.card_def, Finset.filter_val]
  simp_rw [eq_comm]

end RepresentationComparison

end PadicComplex
