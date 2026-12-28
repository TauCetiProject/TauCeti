/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Hom
public import TauCeti.LinearAlgebra.RootSystem.Neg
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
public import TauCeti.RingTheory.Idempotents.SquareRootOne
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# Real-form involution sets and shifted lattices of a root datum

A real form of a connected reductive group acts on its based root datum `(X*, Φ, X_*, Φ^∨)` by an
automorphism `ϑ₀`, well defined up to the Weyl group `W`. The **real-form involution set** is

`θ = {w ϑ₀ | w ∈ W, (w ϑ₀)² = 1}`,

the involutions in the coset `W ϑ₀`. It is finite when `W` is, and stable under conjugation by
`W`, because `W` is normal in the automorphism group. For each `ϑ ∈ θ` the real Cartan dual
`h* = ℝ ⊗ X*` splits into the `±1`-eigenspaces of `ϑ`, and the **shifted lattice**

`Y_ϑ = pr_{-ϑ} (ρ + X*)`

is the image of the coset `ρ + X*` under the projection `pr_{-ϑ} = ½ (1 - ϑ)` onto the
`-1`-eigenspace, where `ρ` is the Weyl vector of a base. Every point of the vertical strips
attached to a real form is the sum of a point of `h*_{ϑ, ℂ}` and a point of `Y_ϑ`, and the spectral
symbols of a real reductive group are measured on these translated strips.

Everything is stated for a root pairing `P` over a commutative ring `R` and its extension of
scalars to an `R`-algebra `S` in which `2` is invertible; a root datum is the case `R = ℤ`, with
`S = ℝ` giving the real Cartan dual. The automorphism `ϑ₀` is an arbitrary automorphism of `P`.

About `Y_ϑ` it is proved that it lies in the `-1`-eigenspace when `ϑ² = 1` and that it is a
coset of the subgroup `pr_{-ϑ}(X*)`, which lies in `½ X*` because
`2 pr_{-ϑ}(1 ⊗ λ) = 1 ⊗ (λ - ϑ λ)`. That `pr_{-ϑ}(X*)` is discrete and spans the eigenspace, which
would make `Y_ϑ` an affine lattice there, is not proved here. Changing the base does not
change `Y_ϑ`, since two Weyl vectors differ by a sum of roots
(`TauCeti.weylVector_sub_weylVector`). An automorphism `g` carries `ρ + X*` onto itself
(`TauCeti.weylVector_map`), so `Y_{g ϑ g⁻¹} = g Y_ϑ`: different identifications of the abstract
Cartan subspace, which differ by the Weyl group, give corresponding lattices.

## Main definitions

* `RootPairing.realFormInvolutions P ϑ₀`: the involutions in the coset `W ϑ₀`.
* `RootPairing.negEigenProjection P S ϑ`: the projection `½ (1 - ϑ)` of `S ⊗ M` onto the
  `-1`-eigenspace of `ϑ`.
* `RootPairing.shiftedLattice P S b ϑ`: the shifted lattice `Y_ϑ = pr_{-ϑ}(ρ_b + X*)`.

## Main results

* `RootPairing.finite_realFormInvolutions`: `θ` is finite when the Weyl group is.
* `RootPairing.mul_mul_inv_mem_realFormInvolutions`: `θ` is stable under conjugation by `W`.
* `RootPairing.realFormInvolutions_mul_left`: `θ` depends only on the coset `W ϑ₀`.
* `RootPairing.realFormInvolutions_eq_of_mem`: any element of `θ` generates the same `θ`.
* `RootPairing.smul_eq_neg_of_mem_shiftedLattice`: `Y_ϑ` lies in the `-1`-eigenspace of `ϑ`.
* `RootPairing.add_negEigenProjection_tmul_mem_shiftedLattice` and
  `RootPairing.exists_sub_eq_negEigenProjection_tmul`: `Y_ϑ` is a coset of `pr_{-ϑ}(X*)`.
* `RootPairing.two_smul_negEigenProjection_tmul`: `2 pr_{-ϑ}(1 ⊗ λ) = 1 ⊗ (λ - ϑ λ)`, so
  `pr_{-ϑ}(X*) ⊆ ½ X*`.
* `RootPairing.shiftedLattice_eq_shiftedLattice`: `Y_ϑ` does not depend on the base.
* `RootPairing.shiftedLattice_mul_mul_inv`: `Y_{g ϑ g⁻¹} = g Y_ϑ` for every automorphism `g`.
* `RootPairing.shiftedLattice_one` and `RootPairing.shiftedLattice_neg`: `Y_1 = {0}` and
  `Y_{-1} = ρ + X*`. For the split torus `G_m`, `θ = {1}` and `Y_1 = {0}`; for the anisotropic
  torus `U(1)`, `θ = {-1}` (`RootPairing.realFormInvolutions_eq_singleton`) and `Y_{-1} = X*`
  (`RootPairing.shiftedLattice_neg_of_isEmpty`).

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. 194 (2021), §2.2 and §2.3.
-/

public section

open TensorProduct
open scoped Pointwise

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-! ### The real-form involution set -/

/-- The **real-form involution set** `θ = {w ϑ₀ | w ∈ W, (w ϑ₀)² = 1}` of an automorphism `ϑ₀`:
the involutions in the coset of `ϑ₀` modulo the Weyl group. For the action `ϑ₀` of a real form on
the root datum of a reductive group, each real Cartan subgroup of the real form gives an element of
this set; the elements that arise this way form a subset `θ_G`, which in general is smaller than
`θ`. -/
def realFormInvolutions (ϑ₀ : P.Aut) : Set P.Aut :=
  {ϑ | ϑ * ϑ₀⁻¹ ∈ P.weylGroup ∧ ϑ * ϑ = 1}

variable {P} {ϑ₀ ϑ : P.Aut}

/-- Membership in `θ`: `ϑ` is an involution congruent to `ϑ₀` modulo the Weyl group. -/
theorem mem_realFormInvolutions_iff :
    ϑ ∈ P.realFormInvolutions ϑ₀ ↔ ϑ * ϑ₀⁻¹ ∈ P.weylGroup ∧ ϑ * ϑ = 1 :=
  Iff.rfl

/-- Membership in `θ` written as in its definition, `ϑ = w ϑ₀` with `w` in the Weyl group. -/
theorem mem_realFormInvolutions_iff_exists :
    ϑ ∈ P.realFormInvolutions ϑ₀ ↔ ∃ w ∈ P.weylGroup, w * ϑ₀ = ϑ ∧ ϑ * ϑ = 1 := by
  refine ⟨fun h ↦ ⟨ϑ * ϑ₀⁻¹, h.1, inv_mul_cancel_right ϑ ϑ₀, h.2⟩, ?_⟩
  rintro ⟨w, hw, rfl, h⟩
  exact ⟨by rwa [mul_inv_cancel_right], h⟩

/-- `ϑ₀` lies in its own involution set exactly when it is an involution. -/
@[simp]
theorem self_mem_realFormInvolutions_iff :
    ϑ₀ ∈ P.realFormInvolutions ϑ₀ ↔ ϑ₀ * ϑ₀ = 1 := by
  simp [mem_realFormInvolutions_iff, one_mem]

/-- **`θ` depends only on the coset `W ϑ₀`**: replacing `ϑ₀` by `w ϑ₀` with `w` in the Weyl group
does not change it. -/
theorem realFormInvolutions_mul_left {w : P.Aut} (hw : w ∈ P.weylGroup) (ϑ₀ : P.Aut) :
    P.realFormInvolutions (w * ϑ₀) = P.realFormInvolutions ϑ₀ := by
  ext ϑ
  simp only [mem_realFormInvolutions_iff, mul_inv_rev, ← mul_assoc,
    Subgroup.mul_mem_cancel_right _ (inv_mem hw)]

/-- Any element of `θ` generates the same involution set as `ϑ₀`. -/
theorem realFormInvolutions_eq_of_mem (h : ϑ ∈ P.realFormInvolutions ϑ₀) :
    P.realFormInvolutions ϑ = P.realFormInvolutions ϑ₀ := by
  rw [← inv_mul_cancel_right ϑ ϑ₀, realFormInvolutions_mul_left h.1]

/-- **`θ` is stable under conjugation by the Weyl group**, which is normal in the automorphism
group. -/
theorem mul_mul_inv_mem_realFormInvolutions {w : P.Aut} (hw : w ∈ P.weylGroup)
    (h : ϑ ∈ P.realFormInvolutions ϑ₀) : w * ϑ * w⁻¹ ∈ P.realFormInvolutions ϑ₀ := by
  refine ⟨?_, ?_⟩
  · have hconj : ϑ * w⁻¹ * ϑ⁻¹ ∈ P.weylGroup :=
      (weylGroup_normal (P := P)).conj_mem _ (inv_mem hw) ϑ
    have : w * ϑ * w⁻¹ * ϑ₀⁻¹ = w * (ϑ * w⁻¹ * ϑ⁻¹) * (ϑ * ϑ₀⁻¹) := by group
    rw [this]
    exact mul_mem (mul_mem hw hconj) h.1
  · have : w * ϑ * w⁻¹ * (w * ϑ * w⁻¹) = w * (ϑ * ϑ) * w⁻¹ := by group
    rw [this, h.2, mul_one, mul_inv_cancel]

variable (P) in
/-- **`θ` is finite when the Weyl group is**, since it lies in the single coset `W ϑ₀`. -/
theorem finite_realFormInvolutions [Finite P.weylGroup] (ϑ₀ : P.Aut) :
    (P.realFormInvolutions ϑ₀).Finite := by
  refine (Set.finite_range fun w : P.weylGroup ↦ (w : P.Aut) * ϑ₀).subset fun ϑ h ↦ ?_
  exact ⟨⟨ϑ * ϑ₀⁻¹, h.1⟩, inv_mul_cancel_right ϑ ϑ₀⟩

/-- **With trivial Weyl group, `θ` is `{ϑ₀}`** for an involution `ϑ₀`. This is the case of a
torus (`RootPairing.weylGroup_eq_bot_of_isEmpty`): the split torus `G_m` has `θ = {1}` and the
anisotropic torus `U(1)` has `θ = {-1}`. -/
theorem realFormInvolutions_eq_singleton (hW : P.weylGroup = ⊥) (h₀ : ϑ₀ * ϑ₀ = 1) :
    P.realFormInvolutions ϑ₀ = {ϑ₀} := by
  ext ϑ
  simp only [mem_realFormInvolutions_iff, hW, Subgroup.mem_bot, mul_inv_eq_one,
    Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro rfl
  exact h₀

/-! ### The projection onto the `-1`-eigenspace -/

section Projection

variable [Module.Free R N] [Module.Finite R N] (S : Type*) [CommRing S] [Algebra R S]
  [FaithfulSMul R S] [Invertible (2 : S)]

variable (P) in
/-- The projection `pr_{-ϑ} = ½ (1 - ϑ)` of `S ⊗[R] M` onto the `-1`-eigenspace of the extension
of scalars of an automorphism `ϑ`. It is idempotent with that eigenspace as image when `ϑ² = 1`,
and its kernel is always the space of `ϑ`-fixed vectors. -/
noncomputable def negEigenProjection (ϑ : P.Aut) : Module.End S (S ⊗[R] M) :=
  TauCeti.halfOneAdd S (-DistribSMul.toLinearMap S (S ⊗[R] M) (Equiv.baseChangeHom P S ϑ))

/-- The defining formula `pr_{-ϑ}(x) = ½ (x - ϑ x)`. -/
theorem negEigenProjection_apply (ϑ : P.Aut) (x : S ⊗[R] M) :
    P.negEigenProjection S ϑ x = (⅟2 : S) • (x - Equiv.baseChangeHom P S ϑ • x) := by
  simp [negEigenProjection, TauCeti.halfOneAdd_def, sub_eq_add_neg]

omit [Invertible (2 : S)] in
/-- The extension of scalars of an involution `ϑ` squares to `1` as an endomorphism. -/
private theorem toLinearMap_baseChangeHom_mul_self (h : ϑ * ϑ = 1) :
    DistribSMul.toLinearMap S (S ⊗[R] M) (Equiv.baseChangeHom P S ϑ) *
      DistribSMul.toLinearMap S (S ⊗[R] M) (Equiv.baseChangeHom P S ϑ) = 1 :=
  LinearMap.ext fun x ↦ by simp [← mul_smul, ← map_mul, h]

/-- **`pr_{-ϑ}` lands in the `-1`-eigenspace** of an involution `ϑ`. -/
theorem smul_negEigenProjection (h : ϑ * ϑ = 1) (x : S ⊗[R] M) :
    Equiv.baseChangeHom P S ϑ • P.negEigenProjection S ϑ x = -P.negEigenProjection S ϑ x :=
  LinearMap.congr_fun (TauCeti.mul_halfOneAdd_neg (A := Module.End S (S ⊗[R] M)) S
    (toLinearMap_baseChangeHom_mul_self S h)) x

/-- The vectors fixed by `pr_{-ϑ}` are the `-1`-eigenvectors of `ϑ`. -/
theorem negEigenProjection_eq_self_iff {x : S ⊗[R] M} :
    P.negEigenProjection S ϑ x = x ↔ Equiv.baseChangeHom P S ϑ • x = -x := by
  rw [negEigenProjection, ← Module.End.smul_def, TauCeti.halfOneAdd_smul_eq_self_iff,
    Module.End.smul_def, LinearMap.neg_apply, DistribSMul.toLinearMap_apply, neg_eq_iff_eq_neg]

/-- The kernel of `pr_{-ϑ}` consists of the vectors fixed by `ϑ`. -/
theorem negEigenProjection_eq_zero_iff {x : S ⊗[R] M} :
    P.negEigenProjection S ϑ x = 0 ↔ Equiv.baseChangeHom P S ϑ • x = x := by
  rw [negEigenProjection, ← Module.End.smul_def, TauCeti.halfOneAdd_smul_eq_zero_iff,
    Module.End.smul_def, LinearMap.neg_apply, DistribSMul.toLinearMap_apply, neg_inj]

/-- **`pr_{-ϑ}` is idempotent** for an involution `ϑ`. -/
theorem isIdempotentElem_negEigenProjection (h : ϑ * ϑ = 1) :
    IsIdempotentElem (P.negEigenProjection S ϑ) :=
  TauCeti.isIdempotentElem_halfOneAdd_neg (A := Module.End S (S ⊗[R] M)) S
    (toLinearMap_baseChangeHom_mul_self S h)

/-- **Twice `pr_{-ϑ}` maps `X*` into `X*`**: `2 pr_{-ϑ}(1 ⊗ λ) = 1 ⊗ (λ - ϑ λ)`. So
`pr_{-ϑ}(X*) ⊆ ½ X*`. -/
theorem two_smul_negEigenProjection_tmul (ϑ : P.Aut) (m : M) :
    (2 : S) • P.negEigenProjection S ϑ (1 ⊗ₜ m) = 1 ⊗ₜ (m - ϑ • m) := by
  rw [negEigenProjection_apply, smul_smul, mul_invOf_self, one_smul,
    Equiv.baseChangeHom_smul_tmul, tmul_sub]

/-- For the identity, `pr_{-1}` is zero. -/
@[simp]
theorem negEigenProjection_one : P.negEigenProjection S 1 = 0 := by
  ext x
  simp [negEigenProjection_apply]

/-- For the negation `-1` of the weight space, `pr_{-ϑ}` is the identity. -/
@[simp]
theorem negEigenProjection_neg : P.negEigenProjection S (Equiv.neg P) = 1 := by
  refine LinearMap.ext fun x ↦ (negEigenProjection_eq_self_iff S).mpr ?_
  induction x with
  | tmul a m => rw [Equiv.baseChangeHom_smul_tmul, Equiv.neg_smul_eq_neg, tmul_neg]
  | add x y hx hy => rw [smul_add, hx, hy, neg_add]

/-- **Conjugate projections**: `pr_{-g ϑ g⁻¹}(g x) = g pr_{-ϑ}(x)` for every automorphism `g`. -/
theorem negEigenProjection_mul_mul_inv_smul (g ϑ : P.Aut) (x : S ⊗[R] M) :
    P.negEigenProjection S (g * ϑ * g⁻¹) (Equiv.baseChangeHom P S g • x) =
      Equiv.baseChangeHom P S g • P.negEigenProjection S ϑ x := by
  rw [negEigenProjection_apply, negEigenProjection_apply,
    ← mul_smul (Equiv.baseChangeHom P S (g * ϑ * g⁻¹)), ← map_mul, inv_mul_cancel_right, map_mul,
    mul_smul, ← smul_sub, smul_comm (Equiv.baseChangeHom P S g) (⅟2 : S)]

end Projection

/-! ### The shifted lattice -/

section ShiftedLattice

variable [Module.Free R N] [Module.Finite R N] (S : Type*) [CommRing S] [Algebra R S]
  [FaithfulSMul R S] [CharZero S] [Invertible (2 : S)] [Finite ι]

variable (P) in
/-- The **shifted lattice** `Y_ϑ = pr_{-ϑ}(ρ + X*)` of an automorphism `ϑ`: the image of the coset
of `X* = 1 ⊗ M` through the Weyl vector `ρ` of a base `b` of the extension of scalars, under the
projection onto the `-1`-eigenspace of `ϑ`. It does not depend on the base
(`RootPairing.shiftedLattice_eq_shiftedLattice`). -/
noncomputable def shiftedLattice (b : (P.baseChange S).Base) (ϑ : P.Aut) : Set (S ⊗[R] M) :=
  Set.range fun m : M ↦
    P.negEigenProjection S ϑ (TauCeti.weylVector (P.baseChange S) b + 1 ⊗ₜ m)

variable {S} {b : (P.baseChange S).Base} {y y' : S ⊗[R] M}

/-- Membership in `Y_ϑ`: being `pr_{-ϑ}(ρ + 1 ⊗ λ)` for some `λ`. -/
theorem mem_shiftedLattice_iff :
    y ∈ P.shiftedLattice S b ϑ ↔
      ∃ m : M, P.negEigenProjection S ϑ (TauCeti.weylVector (P.baseChange S) b + 1 ⊗ₜ m) = y :=
  Iff.rfl

/-- **`Y_ϑ` lies in the `-1`-eigenspace** of an involution `ϑ`. -/
theorem smul_eq_neg_of_mem_shiftedLattice (h : ϑ * ϑ = 1) (hy : y ∈ P.shiftedLattice S b ϑ) :
    Equiv.baseChangeHom P S ϑ • y = -y := by
  obtain ⟨m, rfl⟩ := hy
  exact smul_negEigenProjection S h _

/-- **`Y_ϑ` is stable under translation by `pr_{-ϑ}(X*)`.** -/
theorem add_negEigenProjection_tmul_mem_shiftedLattice (hy : y ∈ P.shiftedLattice S b ϑ)
    (m : M) : y + P.negEigenProjection S ϑ (1 ⊗ₜ m) ∈ P.shiftedLattice S b ϑ := by
  obtain ⟨m', rfl⟩ := hy
  exact ⟨m' + m, by dsimp only; rw [tmul_add, ← add_assoc, map_add]⟩

/-- **Two points of `Y_ϑ` differ by a point of `pr_{-ϑ}(X*)`.** With
`RootPairing.add_negEigenProjection_tmul_mem_shiftedLattice`, `Y_ϑ` is a coset of `pr_{-ϑ}(X*)`,
which lies in `½ X*` by `RootPairing.two_smul_negEigenProjection_tmul`. -/
theorem exists_sub_eq_negEigenProjection_tmul (hy : y ∈ P.shiftedLattice S b ϑ)
    (hy' : y' ∈ P.shiftedLattice S b ϑ) : ∃ m : M, y - y' = P.negEigenProjection S ϑ (1 ⊗ₜ m) := by
  obtain ⟨m, rfl⟩ := hy
  obtain ⟨m', rfl⟩ := hy'
  exact ⟨m - m', by rw [← map_sub, tmul_sub]; congr 1; abel⟩

/-- The coset `ρ_b + X*` does not depend on the base `b`: two Weyl vectors differ by a sum of
roots. -/
theorem exists_weylVector_add_tmul_eq (b' : (P.baseChange S).Base) (m : M) :
    ∃ m' : M, TauCeti.weylVector (P.baseChange S) b' + 1 ⊗ₜ m' =
      TauCeti.weylVector (P.baseChange S) b + 1 ⊗ₜ m := by
  classical
  refine ⟨m - ∑ j ∈ (TauCeti.posRootsFinset (P.baseChange S) b').filter
    (fun j ↦ ¬ b.IsPos j), P.root j, ?_⟩
  have h := TauCeti.weylVector_sub_weylVector (P.baseChange S) b' b
  simp only [baseChange_root, ← tmul_sum] at h
  rw [tmul_sub]
  linear_combination (norm := module) -h

/-- **`Y_ϑ` does not depend on the base**: changing the positive roots changes `ρ` by an element of
the root lattice, which lies in `X*`. -/
theorem shiftedLattice_eq_shiftedLattice (b b' : (P.baseChange S).Base) (ϑ : P.Aut) :
    P.shiftedLattice S b ϑ = P.shiftedLattice S b' ϑ := by
  refine Set.Subset.antisymm ?_ ?_ <;> rintro _ ⟨m, rfl⟩
  · obtain ⟨m', hm'⟩ := exists_weylVector_add_tmul_eq b' m
    exact ⟨m', by dsimp only; rw [hm']⟩
  · obtain ⟨m', hm'⟩ := exists_weylVector_add_tmul_eq b m
    exact ⟨m', by dsimp only; rw [hm']⟩

/-- An automorphism `g` carries the coset `ρ + X*` into itself. -/
theorem exists_smul_weylVector_add_tmul_eq (g : P.Aut) (m : M) :
    ∃ m' : M, Equiv.baseChangeHom P S g • (TauCeti.weylVector (P.baseChange S) b + 1 ⊗ₜ m) =
      TauCeti.weylVector (P.baseChange S) b + 1 ⊗ₜ m' := by
  obtain ⟨m', hm'⟩ :=
    exists_weylVector_add_tmul_eq (b := b.map (Equiv.baseChangeHom P S g)) b (g • m)
  refine ⟨m', ?_⟩
  rw [hm', TauCeti.weylVector_map, smul_add, Equiv.baseChangeHom_smul_tmul,
    ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply]

/-- **Conjugate involutions have translated shifted lattices**: `Y_{g ϑ g⁻¹} = g Y_ϑ` for every
automorphism `g`. So the lattices attached to the elements of a Weyl-conjugation-stable set
`θ` form a Weyl-equivariant family. -/
theorem shiftedLattice_mul_mul_inv (g ϑ : P.Aut) :
    P.shiftedLattice S b (g * ϑ * g⁻¹) = Equiv.baseChangeHom P S g • P.shiftedLattice S b ϑ := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨m, rfl⟩
    obtain ⟨m', hm'⟩ := exists_smul_weylVector_add_tmul_eq (S := S) (b := b) g⁻¹ m
    refine ⟨P.negEigenProjection S ϑ (TauCeti.weylVector (P.baseChange S) b + 1 ⊗ₜ m'),
      ⟨m', rfl⟩, ?_⟩
    dsimp only
    rw [← hm', ← negEigenProjection_mul_mul_inv_smul, ← mul_smul, ← map_mul, mul_inv_cancel,
      map_one, one_smul]
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    obtain ⟨m', hm'⟩ := exists_smul_weylVector_add_tmul_eq (S := S) (b := b) g m
    exact ⟨m', by dsimp only; rw [← hm', negEigenProjection_mul_mul_inv_smul]⟩

variable (P S b) in
/-- **The identity has shifted lattice `{0}`**, as for the split torus `G_m`. -/
@[simp]
theorem shiftedLattice_one : P.shiftedLattice S b 1 = {0} := by
  ext y
  simp [mem_shiftedLattice_iff, eq_comm]

variable (P S b) in
/-- **The negation has shifted lattice `ρ + X*`**. -/
theorem shiftedLattice_neg :
    P.shiftedLattice S b (Equiv.neg P) =
      Set.range fun m : M ↦ TauCeti.weylVector (P.baseChange S) b + 1 ⊗ₜ m := by
  simp [shiftedLattice]

variable (P S b) in
/-- **Without roots, the negation has shifted lattice `X*`**, as for the anisotropic torus
`U(1)`, where `ρ = 0`. -/
theorem shiftedLattice_neg_of_isEmpty [IsEmpty ι] :
    P.shiftedLattice S b (Equiv.neg P) = Set.range fun m : M ↦ (1 : S) ⊗ₜ m := by
  simp [shiftedLattice_neg]

end ShiftedLattice

end RootPairing
