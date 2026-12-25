/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Length
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Shrunken
public import TauCeti.LinearAlgebra.RootSystem.Weyl.StabilizerFactorization
public import TauCeti.NumberTheory.HeckeStacks.ADLV.DoubleFlat
import TauCeti.LinearAlgebra.RootSystem.Coxeter.BasedAut
import TauCeti.LinearAlgebra.RootSystem.Inversions.Flip
import TauCeti.LinearAlgebra.RootSystem.Weyl.Face

/-!
# The parabolic factorization of a shrunken Iwahori–Weyl element

Let `P` be a finite reduced crystallographic root system with coweight space `N`, let `b` be a base,
and let `σ` be an automorphism of `P` preserving `b`, such as the action of Frobenius on the root
system of a quasi-split group. Let `w = x t^λ y` be an element of the Iwahori–Weyl group, with
`x` and `y` in the finite Weyl group `W₀` and `λ` a dominant coweight such that `t^λ y` is minimal
in its coset `W₀ t^λ y`. He bounds the dimension of the affine Deligne–Lusztig variety of a shrunken
`w` from below by splitting `w` as a product `w₁ w₂` whose lengths add up, and then moving `w₂` past
the Frobenius to reach an element `a t^γ` with `a` in `W₀` and `γ` dominant. This file constructs
the factorization and proves its combinatorial properties.

Let `J = {s : s y < y}` be the left descent set of `y`, let `ρ_J^∨` be the sum of the fundamental
coweights of `J`, and put `μ = λ - ρ_J^∨`. Then

* `μ` is dominant; let `J'` be the set of the simple roots vanishing on it;
* `σ⁻¹(y) x = x' z`, the finite factor of `w`, with `x'` minimal in its coset modulo `W_{J'}` and
  `z` in `W_{J'}`;
* `β = μ + x'⁻¹ σ⁻¹ ρ_J^∨`, and `γ` is the dominant representative of `β`;
* `β = y' γ` with `y'` minimal in its coset modulo the stabilizer of `γ`;
* `w₁ = x z⁻¹ t^μ y'` and `w₂ = y'⁻¹ z t^{ρ_J^∨} y`.

The elements `x'`, `z` and `y'` are the components of `RootPairing.Base.parabolicFactorization`, the
factorization of `RootPairing.Base.StabilizerFactorization` for the root system `P.flip`, whose
weight space is `N`. The Weyl groups of `P` and `P.flip` are identified by
`RootPairing.weylGroupFlipEquiv`.

Since `z` fixes `μ`, one has `w₁ = x t^μ u` and `w₂ = u⁻¹ t^{ρ_J^∨} y` for `u = z⁻¹ y'`, so the
product is `w`. The lengths add up because `x` makes every positive root orthogonal to `μ` negative:
at a simple root of `J'` the coweight `λ` takes the same value as `ρ_J^∨`, and if `x` kept that root
positive then this value would be too small for `w` to be shrunken.

**Orientation.** The fundamental alcove `A` lies in the dominant chamber, and He's base alcove is
`-A`. As in `RootPairing.IsShrunken`, which refers to `-A`, the element `t^λ` is the translation by
`-λ`. The length `RootPairing.Base.extendedAffineLength` refers to `A`, and the length for `-A` is
its composite with the conjugation by `-1`
(`RootPairing.Base.extendedAffineLength_conjExtendedAffineWeylGroup_neg_eq_ncard`). The lengths of
`w₁` and `w₂` below are those for `-A`.

## Main definitions

* `RootPairing.Base.parabolicFactorization`: the elements `x'`, `z`, `y'` and the coweights `β`,
  `γ`.
* `RootPairing.Base.parabolicFactorLeft` and `RootPairing.Base.parabolicFactorRight`: the elements
  `w₁` and `w₂`.
* `RootPairing.Base.parabolicTerminalFactor`: the element `a = σ⁻¹(y'⁻¹ z) ⋆ (x' y')`, for the
  Demazure product `⋆`.

## Main results

* `RootPairing.Base.coe_parabolicFactorLeft_mul_parabolicFactorRight`: `w₁ w₂ = x t^λ y`.
* **The lengths of `w₁` and `w₂` add up** if `w` is shrunken. In the namespace `RootPairing.Base`:
`extendedAffineLength_conjExtendedAffineWeylGroup_neg_parabolicFactorLeft_mul_parabolicFactorRight`.
* `RootPairing.Base.doubleFlatOfWeyl_rootLE_dominantWeight_parabolicFactorization`: `γ ≥ λ_w^♭♭`.
* `RootPairing.Base.coweightCoinvariantsMk_dominantWeight_parabolicFactorization`: `γ` and `λ` have
  the same class in the coinvariants of `P^∨ / Q^∨`.
* `RootPairing.Base.length_add_length_parabolicFactorization`: the lengths of `y'⁻¹ z` and `x' y'`
  add up to that of `σ⁻¹(y) x`.
* `RootPairing.Base.conjWeylGroup_mul_mem_parabolic_of_parabolicTerminalFactor_mem`: the
  `σ`-support of `a` contains that of `σ⁻¹(y) x`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4.
-/

public section

open Set TauCeti

namespace RootPairing.Base

section CommRing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  [P.IsRootSystem] (b : P.Base) (σ : b.basedAut) (x y : P.weylGroup) (lam : N)

/-- **The parabolic factorization data** of `w = x t^λ y`. With `J` the left descent set of `y` and
`μ = λ - ρ_J^∨`, this is the factorization `σ⁻¹(y) x = x' z` along the simple roots vanishing on
`μ`, together with the minimal `y'` making `y'⁻¹ (μ + x'⁻¹ σ⁻¹ ρ_J^∨)` dominant. In the fields of
`RootPairing.Base.StabilizerFactorization` the element `x'` is `left`, `z` is `right` and `y'` is
`transport`; the coweight `β` is `weight` and `γ` is `dominantWeight`. The data are unique, by the
instance `Unique` on that structure. -/
noncomputable def parabolicFactorization : b.flip.StabilizerFactorization
    (P.weylGroupFlipEquiv (b.conjWeylGroup σ⁻¹ y * x))
    (lam - b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y))
    ((σ : P.Aut).coweightEquiv
      (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y))) :=
  default

/-- The coweight `β` is `λ - ρ_J^∨ + x'⁻¹ σ⁻¹ ρ_J^∨`. -/
theorem weight_parabolicFactorization : (b.parabolicFactorization σ x y lam).weight =
    lam - b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y) +
      (b.parabolicFactorization σ x y lam).left⁻¹ • (σ : P.Aut).coweightEquiv
        (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)) :=
  StabilizerFactorization.weight_def _

/-- For `y = 1` there is no correction: `β` is `λ`. -/
@[simp]
theorem weight_parabolicFactorization_one : (b.parabolicFactorization σ x 1 lam).weight = lam := by
  rw [weight_parabolicFactorization]
  -- The type of the factorization mentions the coweight that vanishes.
  generalize (b.parabolicFactorization σ x 1 lam).left⁻¹ = g
  rw [CoxeterSystem.leftDescents_one, fundamentalCoweightSum_empty, map_zero, smul_zero, sub_zero,
    add_zero]

/-- For `y = 1` and dominant `λ` there is no correction: `γ` is `λ`. -/
theorem dominantWeight_parabolicFactorization_one {lam : N}
    (hdom : lam ∈ dominantChamber P.flip b.flip) :
    (b.parabolicFactorization σ x 1 lam).dominantWeight = lam := by
  rw [StabilizerFactorization.dominantWeight_eq_dominantRepresentative,
    weight_parabolicFactorization_one, dominantRepresentative_eq_self_iff.mpr hdom]

/-- **The coweight `γ` lies above `λ_w^♭♭`** in the integral dominance order. -/
theorem doubleFlatOfWeyl_rootLE_dominantWeight_parabolicFactorization [Archimedean R] {lam : N}
    (hlam : lam ∈ P.coweightLattice) :
    P.flip.rootLE b.flip (b.doubleFlatOfWeyl σ y lam)
      (b.parabolicFactorization σ x y lam).dominantWeight := by
  rw [StabilizerFactorization.dominantWeight_eq_dominantRepresentative,
    weight_parabolicFactorization]
  exact b.doubleFlatOfWeyl_rootLE_dominantRepresentative σ y hlam _

/-- The coweight `γ` is `λ + σ⁻¹ ρ_J^∨ - ρ_J^∨` modulo the coroot lattice. -/
theorem dominantWeight_parabolicFactorization_sub_mem_corootSpan {lam : N}
    (hlam : lam ∈ P.coweightLattice) :
    (b.parabolicFactorization σ x y lam).dominantWeight - (lam + ((σ : P.Aut).coweightEquiv
      (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)) -
        b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y))) ∈ P.corootSpan ℤ := by
  have hρ := b.fundamentalCoweightSum_mem_coweightLattice ((weylCoxeterSystem P b).leftDescents y)
  rw [add_sub_left_comm, add_comm]
  -- The root span of `P.flip` is the coroot span of `P`, and `P.flip.flip` is `P`, by definition.
  exact (b.parabolicFactorization σ x y lam).dominantWeight_sub_mem_rootSpan (sub_mem hlam hρ)
    ((σ : P.Aut).coweightEquiv_apply_mem_coweightLattice hρ)

/-- The coweight `γ` lies in the coweight lattice if `λ` does. -/
theorem dominantWeight_parabolicFactorization_mem_coweightLattice {lam : N}
    (hlam : lam ∈ P.coweightLattice) :
    (b.parabolicFactorization σ x y lam).dominantWeight ∈ P.coweightLattice := by
  have hρ := b.fundamentalCoweightSum_mem_coweightLattice ((weylCoxeterSystem P b).leftDescents y)
  simpa only [sub_add_cancel] using add_mem (P.corootSpan_le_coweightLattice
    (b.dominantWeight_parabolicFactorization_sub_mem_corootSpan σ x y hlam))
      (add_mem hlam (sub_mem ((σ : P.Aut).coweightEquiv_apply_mem_coweightLattice hρ) hρ))

/-- **The coweights `γ` and `λ` have the same image in the coinvariants of `P^∨ / Q^∨`** under every
action `μ` of a monoid `Γ` such that `σ` is the action of an element of `Γ`. For the
`σ`-coinvariants take the inclusion of `Subgroup.zpowers σ`. -/
theorem coweightCoinvariantsMk_dominantWeight_parabolicFactorization
    {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut} (hσ : (σ : P.Aut) ∈ MonoidHom.mrange μ) {lam : N}
    (hlam : lam ∈ P.coweightLattice) :
    P.coweightCoinvariantsMk μ ⟨_,
        b.dominantWeight_parabolicFactorization_mem_coweightLattice σ x y hlam⟩ =
      P.coweightCoinvariantsMk μ ⟨lam, hlam⟩ :=
  coweightCoinvariantsMk_eq_of_sub_mem_corootSpan hσ hlam _
    (b.fundamentalCoweightSum_mem_coweightLattice _)
    (b.dominantWeight_parabolicFactorization_sub_mem_corootSpan σ x y hlam)

/-- **The left factor** `w₁ = x z⁻¹ t^{λ - ρ_J^∨} y'` of `w = x t^λ y`. Here `t^μ` is the
translation by `-μ`, for the base alcove `-A`. -/
noncomputable def parabolicFactorLeft {lam : N} (hlam : lam ∈ P.coweightLattice) :
    P.extendedAffineWeylGroup :=
  ⟨P.coweightAffineHom ((x * P.weylGroupFlipEquiv.symm
      (b.parabolicFactorization σ x y lam).right⁻¹ : P.weylGroup) : P.Aut) *
    AffineEquiv.constVAdd R N
      (-(lam - b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y))) *
    P.coweightAffineHom (P.weylGroupFlipEquiv.symm
      (b.parabolicFactorization σ x y lam).transport : P.weylGroup),
  coweightAffineHom_mul_constVAdd_mul_mem_extendedAffineWeylGroup_iff.mpr
    (neg_mem (sub_mem hlam (b.fundamentalCoweightSum_mem_coweightLattice _)))⟩

/-- **The right factor** `w₂ = y'⁻¹ z t^{ρ_J^∨} y` of `w = x t^λ y`. Here `t^μ` is the
translation by `-μ`, for the base alcove `-A`. -/
noncomputable def parabolicFactorRight : P.extendedAffineWeylGroup :=
  ⟨P.coweightAffineHom (P.weylGroupFlipEquiv.symm
      ((b.parabolicFactorization σ x y lam).transport⁻¹ *
        (b.parabolicFactorization σ x y lam).right) : P.weylGroup) *
    AffineEquiv.constVAdd R N
      (-b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)) *
    P.coweightAffineHom y,
  coweightAffineHom_mul_constVAdd_mul_mem_extendedAffineWeylGroup_iff.mpr
    (neg_mem (b.fundamentalCoweightSum_mem_coweightLattice _))⟩

/-- The left factor is `x z⁻¹ t^{λ - ρ_J^∨} y'`, by definition. -/
theorem coe_parabolicFactorLeft_def {lam : N} (hlam : lam ∈ P.coweightLattice) :
    (b.parabolicFactorLeft σ x y hlam : N ≃ᵃ[R] N) =
      P.coweightAffineHom ((x * P.weylGroupFlipEquiv.symm
        (b.parabolicFactorization σ x y lam).right⁻¹ : P.weylGroup) : P.Aut) *
      AffineEquiv.constVAdd R N
        (-(lam - b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y))) *
      P.coweightAffineHom (P.weylGroupFlipEquiv.symm
        (b.parabolicFactorization σ x y lam).transport : P.weylGroup) :=
  (rfl)

/-- The right factor is `y'⁻¹ z t^{ρ_J^∨} y`, by definition. -/
theorem coe_parabolicFactorRight_def :
    (b.parabolicFactorRight σ x y lam : N ≃ᵃ[R] N) =
      P.coweightAffineHom (P.weylGroupFlipEquiv.symm
        ((b.parabolicFactorization σ x y lam).transport⁻¹ *
          (b.parabolicFactorization σ x y lam).right) : P.weylGroup) *
      AffineEquiv.constVAdd R N
        (-b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)) *
      P.coweightAffineHom y :=
  (rfl)

/-- The left factor is `x t^{λ - ρ_J^∨} u` for `u = z⁻¹ y'`, because `z` fixes `λ - ρ_J^∨`. -/
theorem coe_parabolicFactorLeft {lam : N} (hlam : lam ∈ P.coweightLattice) :
    (b.parabolicFactorLeft σ x y hlam : N ≃ᵃ[R] N) = P.coweightAffineHom x *
      AffineEquiv.constVAdd R N
        (-(lam - b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y))) *
      P.coweightAffineHom (P.weylGroupFlipEquiv.symm ((b.parabolicFactorization σ x y lam).right⁻¹ *
        (b.parabolicFactorization σ x y lam).transport) : P.weylGroup) := by
  set F := b.parabolicFactorization σ x y lam
  -- `z⁻¹` fixes `μ = λ - ρ_J^∨`, so it commutes with the translation by `-μ`.
  have hz := inv_smul_eq_iff.mpr F.right_smul.symm
  have hA (g : P.flip.weylGroup) (v : N) :
      P.coweightAffineHom (P.weylGroupFlipEquiv.symm g : P.weylGroup) v = g • v := by
    rw [coweightAffineHom_apply, ← weylGroupFlipEquiv_smul, MulEquiv.apply_symm_apply]
  ext v
  simp only [coe_parabolicFactorLeft_def, AffineEquiv.coe_mul, Function.comp_apply, map_mul,
    Subgroup.coe_mul, hA, AffineEquiv.constVAdd_apply, vadd_eq_add, smul_add, smul_neg, F]
  rw [hz]

/-- The right factor is `u⁻¹ t^{ρ_J^∨} y` for `u = z⁻¹ y'`. -/
theorem coe_parabolicFactorRight :
    (b.parabolicFactorRight σ x y lam : N ≃ᵃ[R] N) =
      (P.coweightAffineHom (P.weylGroupFlipEquiv.symm
        ((b.parabolicFactorization σ x y lam).right⁻¹ *
          (b.parabolicFactorization σ x y lam).transport) : P.weylGroup))⁻¹ *
      AffineEquiv.constVAdd R N
        (-b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)) *
      P.coweightAffineHom y := by
  rw [coe_parabolicFactorRight_def, ← map_inv, ← Subgroup.coe_inv, ← map_inv, mul_inv_rev, inv_inv]

/-- **The two factors multiply to `x t^λ y`.** -/
theorem coe_parabolicFactorLeft_mul_parabolicFactorRight {lam : N}
    (hlam : lam ∈ P.coweightLattice) :
    ((b.parabolicFactorLeft σ x y hlam * b.parabolicFactorRight σ x y lam :
      P.extendedAffineWeylGroup) : N ≃ᵃ[R] N) =
      P.coweightAffineHom x * AffineEquiv.constVAdd R N (-lam) * P.coweightAffineHom y := by
  rw [Subgroup.coe_mul, coe_parabolicFactorLeft, coe_parabolicFactorRight]
  conv_rhs => rw [← sub_add_cancel lam
    (b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y)), neg_add,
    AffineEquiv.constVAdd_add]
  simp only [mul_assoc, mul_inv_cancel_left, ← AffineEquiv.mul_def]

omit [P.flip.IsReduced] in
variable {b y} in
/-- If `λ` is dominant and orthogonal to no inversion of `y⁻¹`, that is, if `t^λ y` is minimal in
its coset `W₀ t^λ y`, then `λ - ρ_J^∨` is dominant for the left descent set `J` of `y`. -/
theorem sub_fundamentalCoweightSum_leftDescents_mem_dominantChamber {lam : N}
    (hlam : lam ∈ P.coweightLattice) (hdom : lam ∈ dominantChamber P.flip b.flip)
    (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0) :
    lam - b.fundamentalCoweightSum ((weylCoxeterSystem P b).leftDescents y) ∈
      dominantChamber P.flip b.flip := by
  classical
  refine (mem_dominantChamber _ _ _).mpr fun i hi ↦ ?_
  -- `b.flip.support` is `b.support` by definition.
  have h0 : 0 ≤ P.root' i lam := (mem_dominantChamber _ _ _).mp hdom i hi
  rw [flip_coroot', map_sub, b.root'_fundamentalCoweightSum _ ⟨i, hi⟩]
  split_ifs with hJ
  · have hinv : i ∈ inversions P b y⁻¹ := (mem_inversions P b _ _).mpr
      ⟨b.isPos_of_mem_support hi,
        (isLeftDescent_weylCoxeterSystem_iff P b y ⟨i, hi⟩).mp
          (CoxeterSystem.mem_leftDescents.mp hJ)⟩
    have hne := hy i hinv
    obtain ⟨n, hn⟩ := P.mem_coweightLattice.mp hlam i
    rw [hn] at h0 hne ⊢
    have : 1 ≤ n := by
      have := Int.cast_nonneg_iff.mp h0
      have := Int.cast_ne_zero.mp hne
      omega
    exact sub_nonneg.mpr (by exact_mod_cast this)
  · simpa using h0

/-- The elements `x' y'` and `y'⁻¹ z` multiply to `σ⁻¹(y) x`. -/
theorem parabolicFactorization_left_mul_transport_mul :
    P.weylGroupFlipEquiv.symm ((b.parabolicFactorization σ x y lam).left *
        (b.parabolicFactorization σ x y lam).transport) *
      P.weylGroupFlipEquiv.symm ((b.parabolicFactorization σ x y lam).transport⁻¹ *
        (b.parabolicFactorization σ x y lam).right) = b.conjWeylGroup σ⁻¹ y * x := by
  rw [← map_mul, StabilizerFactorization.left_mul_transport_mul, MulEquiv.symm_apply_apply]

/-- **The terminal finite factor** `a = σ⁻¹(y'⁻¹ z) ⋆ (x' y')` of `w = x t^λ y`, for the Demazure
product `⋆` of the Weyl group (`CoxeterSystem.demazureMul`). -/
noncomputable def parabolicTerminalFactor : P.weylGroup :=
  (weylCoxeterSystem P b).demazureMul
    (b.conjWeylGroup σ⁻¹ (P.weylGroupFlipEquiv.symm
      ((b.parabolicFactorization σ x y lam).transport⁻¹ *
        (b.parabolicFactorization σ x y lam).right)))
    (P.weylGroupFlipEquiv.symm ((b.parabolicFactorization σ x y lam).left *
      (b.parabolicFactorization σ x y lam).transport))

/-- The terminal factor is `σ⁻¹(y'⁻¹ z) ⋆ (x' y')`, by definition. -/
theorem parabolicTerminalFactor_def : b.parabolicTerminalFactor σ x y lam =
    (weylCoxeterSystem P b).demazureMul
      (b.conjWeylGroup σ⁻¹ (P.weylGroupFlipEquiv.symm
        ((b.parabolicFactorization σ x y lam).transport⁻¹ *
          (b.parabolicFactorization σ x y lam).right)))
      (P.weylGroupFlipEquiv.symm ((b.parabolicFactorization σ x y lam).left *
        (b.parabolicFactorization σ x y lam).transport)) :=
  (rfl)

variable {b σ x y lam} in
/-- **The `σ`-support of the terminal factor contains that of `σ⁻¹(y) x`.** The `σ`-support of an
element is the smallest `σ`-stable set `J` of simple roots whose standard parabolic subgroup `W_J`
contains it, so the inclusion says that `W_J` contains `σ⁻¹(y) x` whenever `J` is `σ`-stable and
`W_J` contains the terminal factor. -/
theorem conjWeylGroup_mul_mem_parabolic_of_parabolicTerminalFactor_mem {J : Set b.support}
    (hJ : b.basedAutSupportPerm σ '' J = J)
    (ha : b.parabolicTerminalFactor σ x y lam ∈ (weylCoxeterSystem P b).parabolic J) :
    b.conjWeylGroup σ⁻¹ y * x ∈ (weylCoxeterSystem P b).parabolic J := by
  have hσ (g : P.weylGroup) : b.conjWeylGroup σ⁻¹ g ∈ (weylCoxeterSystem P b).parabolic J ↔
      g ∈ (weylCoxeterSystem P b).parabolic J := by
    rw [← conjWeylGroup_mem_parabolic_image_iff (δ := σ), hJ, map_inv, MulAut.apply_inv_self]
  rw [parabolicTerminalFactor_def, CoxeterSystem.demazureMul_mem_parabolic_iff, hσ] at ha
  rw [← b.parabolicFactorization_left_mul_transport_mul σ x y lam]
  exact mul_mem ha.2 ha.1

/-- **The lengths of `x' y'` and `y'⁻¹ z` add up to that of their product `σ⁻¹(y) x`.** -/
theorem length_add_length_parabolicFactorization {lam : N}
    (hlam : lam ∈ P.coweightLattice) (hdom : lam ∈ dominantChamber P.flip b.flip)
    (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0) :
    (weylCoxeterSystem P b).length (P.weylGroupFlipEquiv.symm
          ((b.parabolicFactorization σ x y lam).transport⁻¹ *
            (b.parabolicFactorization σ x y lam).right)) +
        (weylCoxeterSystem P b).length (P.weylGroupFlipEquiv.symm
          ((b.parabolicFactorization σ x y lam).left *
            (b.parabolicFactorization σ x y lam).transport)) =
      (weylCoxeterSystem P b).length (b.conjWeylGroup σ⁻¹ y * x) := by
  have hlen (g : P.flip.weylGroup) : (weylCoxeterSystem P b).length (P.weylGroupFlipEquiv.symm g) =
      (weylCoxeterSystem P.flip b.flip).length g := by
    obtain ⟨w, rfl⟩ := P.weylGroupFlipEquiv.surjective g
    rw [MulEquiv.symm_apply_apply, length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq,
      inversions_weylGroupFlipEquiv]
  rw [hlen, hlen, (b.parabolicFactorization σ x y lam).length_add_length
    (sub_fundamentalCoweightSum_leftDescents_mem_dominantChamber hlam hdom hy)
    ((coweightEquiv_apply_mem_dominantChamber_flip_iff σ.property).mpr
      (b.fundamentalCoweightSum_mem_dominantChamber _)), ← hlen, MulEquiv.symm_apply_apply]

end CommRing

section Field

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [Nonempty ι] [DecidableEq ι] [P.IsCrystallographic]
  [P.IsReduced] [P.flip.IsReduced] [P.IsRootSystem] [P.IsIrreducible]
  (b : P.Base) (σ : b.basedAut) (x y : P.weylGroup)

/-- **The factorization of a shrunken element is length additive**: if `t^λ y` is minimal in its
coset `W₀ t^λ y` and `w = x t^λ y` is shrunken, then `ℓ(w₁ w₂) = ℓ(w₁) + ℓ(w₂)`, where `w₁ w₂ = w`
by `RootPairing.Base.coe_parabolicFactorLeft_mul_parabolicFactorRight`. Here `ℓ` is the length for
the base alcove `-A`, to which shrunkenness refers; it is `RootPairing.Base.extendedAffineLength`
after conjugation by `-1`, by
`RootPairing.Base.extendedAffineLength_conjExtendedAffineWeylGroup_neg_eq_ncard`. -/
theorem
  extendedAffineLength_conjExtendedAffineWeylGroup_neg_parabolicFactorLeft_mul_parabolicFactorRight
    {lam : N}
    (hlam : lam ∈ P.coweightLattice) (hdom : lam ∈ dominantChamber P.flip b.flip)
    (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0)
    (hw : IsShrunken P b (P.coweightAffineHom x * (AffineEquiv.constVAdd R N (-lam) *
      P.coweightAffineHom y))) :
    b.extendedAffineLength (P.conjExtendedAffineWeylGroup (Equiv.neg P)
        (b.parabolicFactorLeft σ x y hlam * b.parabolicFactorRight σ x y lam)) =
      b.extendedAffineLength
          (P.conjExtendedAffineWeylGroup (Equiv.neg P) (b.parabolicFactorLeft σ x y hlam)) +
        b.extendedAffineLength
          (P.conjExtendedAffineWeylGroup (Equiv.neg P) (b.parabolicFactorRight σ x y lam)) := by
  classical
  have hμ := sub_fundamentalCoweightSum_leftDescents_mem_dominantChamber hlam hdom hy
  have hρ := b.fundamentalCoweightSum_mem_dominantChamber (R := R)
    ((weylCoxeterSystem P b).leftDescents y)
  -- Conjugation by `-1` turns the translations by `-μ` and `-ρ_J^∨` into those by `μ` and `ρ_J^∨`.
  have hw₁ := coe_conjExtendedAffineWeylGroup_neg_of_eq_mul (b.coe_parabolicFactorLeft σ x y hlam)
  have hw₂ := b.coe_parabolicFactorRight σ x y lam
  rw [← map_inv] at hw₂
  replace hw₂ := coe_conjExtendedAffineWeylGroup_neg_of_eq_mul hw₂
  rw [neg_neg] at hw₁
  rw [map_inv, neg_neg] at hw₂
  rw [map_mul]
  refine b.extendedAffineLength_mul_of_eq_mul hw₁ hw₂ hμ hρ (fun i hi hi0 ↦ ?_) fun i hi hi0 ↦ ?_
  · -- At a simple root of `J'` the coweight `λ` takes the same value as `ρ_J^∨`, which is too small
    -- for `x` to keep the root positive.
    refine not_isPos_weylGroupToPerm_of_mem_leviRoots (fun j hj hxj ↦ ?_) hi
      ((root'_eq_zero_iff_mem_leviRoots hμ i).mp hi0)
    obtain ⟨h₁, h₂⟩ := (isShrunken_coweightAffineHom_mul_constVAdd_neg_mul_iff hlam hdom hy).mp hw j
      (b.isPos_of_mem_support j.property) hxj
    rw [mem_ofPred_eq, map_sub, b.root'_fundamentalCoweightSum, sub_eq_zero] at hj
    rw [hj] at h₁ h₂
    split_ifs at h₁ h₂ with hJ
    · have := h₂ ((isLeftDescent_weylCoxeterSystem_iff P b y j).mp
        (CoxeterSystem.mem_leftDescents.mp hJ))
      norm_num at this
    · norm_num at h₁
  · -- `y⁻¹` keeps the simple roots outside `J` positive, and with them the roots orthogonal
    -- to `ρ_J^∨`.
    refine ((mem_inversions P b _ i).mp hi).2 (isPos_weylGroupToPerm_of_mem_leviRoots
      (fun j hj ↦ ?_) ((mem_inversions P b _ i).mp hi).1
        ((root'_eq_zero_iff_mem_leviRoots hρ i).mp hi0))
    rw [mem_ofPred_eq, b.root'_fundamentalCoweightSum, ite_eq_right_iff] at hj
    by_contra h
    exact one_ne_zero (hj (CoxeterSystem.mem_leftDescents.mpr
      ((isLeftDescent_weylCoxeterSystem_iff P b y j).mpr h)))

end Field

end RootPairing.Base
