/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.Scaled
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Semidirect

/-!
# The points of the coadjoint nilpotent cone with values in an algebra

Let `G = Spec H` be an affine group over a commutative ring `R` whose augmentation cotangent space
is finite projective, with Lie algebra `𝔤`, and let `A` be a commutative `R`-algebra. An `A`-point
of the dual `𝔤*` is a linear form on `A ⊗ 𝔤`. It lies on the scheme-theoretic coadjoint nilpotent
cone if and only if every polynomial in the ideal `TauCeti.coadjointNilpotentConeIdeal R H` vanishes
at it.

If a point of `G` scales a linear form by `c`, then the linear form lies on the cone, provided that
`c ^ n - 1` is left regular for the degrees `n` of homogeneous generators of the invariant
polynomials. This is the criterion of
`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.Scaled` for linear forms on `A ⊗ 𝔤`.

If a group `Θ` acts on `G` by automorphisms, then `Θ` preserves the invariant polynomials. So the
cone is stable under `G(A) ⋊ Θ`, which for a dual group is the group of `A`-points of the L-group.

## Main definitions

* `TauCeti.coadjointNilpotentConePoints`: the `A`-points of the coadjoint nilpotent cone, as a set
  of linear forms on `A ⊗ 𝔤`.

## Main results

* `TauCeti.mem_coadjointNilpotentConePoints` and
  `TauCeti.mem_coadjointNilpotentConePoints_iff_homogeneous`: membership in terms of the invariant
  polynomials.
* `AlgHom.liftBaseChange_comp_mem_coadjointNilpotentConePoints`: functoriality in `A`.
* `TauCeti.mem_coadjointNilpotentConePoints_of_comp_endOfPoint_eq_smul` and
  `TauCeti.mem_coadjointNilpotentConePoints_of_adjoin_eq`: linear forms scaled by a point of `G`.
* `TauCeti.map_tangentAction_mem_coadjointInvariantPolynomials`: automorphisms of `G` preserve the
  invariant polynomials.
* `TauCeti.dual_semidirectAdjoint_mem_coadjointNilpotentConePoints_iff`: the cone is stable under
  `G(A) ⋊ Θ`.
* `TauCeti.coadjointNilpotentConePoints_eq_singleton_zero_of_isCocomm`: for a commutative group over
  a field, the cone has the single point `0`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.2](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v

attribute [local instance] Derivation.adjointComodule

section Points

variable (R : Type u) [CommRing R] (H : Type v) [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] (A : Type*) [CommRing A] [Algebra R A]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- The `A`-points of the coadjoint nilpotent cone of the affine group `Spec H`: the linear forms on
`A ⊗ 𝔤` at which every polynomial in the ideal of the cone vanishes. The value at `ψ` of an element
of `Sym 𝔤` is its image under the algebra map that sends `x : 𝔤` to `ψ (1 ⊗ x)`. -/
def coadjointNilpotentConePoints : Set (Module.Dual A (A ⊗[R] 𝔤)) :=
  {ψ | coadjointNilpotentConeIdeal R H ≤
    RingHom.ker (SymmetricAlgebra.lift ((LinearMap.liftBaseChangeEquiv A).symm ψ) : _ →+* A)}

variable {R H A}

/-- A linear form is a point of the cone if and only if the ideal of the cone vanishes at it. -/
theorem mem_coadjointNilpotentConePoints_iff_le_ker {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ coadjointNilpotentConePoints R H A ↔ coadjointNilpotentConeIdeal R H ≤
      RingHom.ker (SymmetricAlgebra.lift ((LinearMap.liftBaseChangeEquiv A).symm ψ) : _ →+* A) :=
  Iff.rfl

/-- The linear form on `A ⊗ 𝔤` that extends `ψ : 𝔤 → A` is a point of the cone if and only if the
ideal of the cone vanishes at `ψ`. -/
@[simp]
theorem liftBaseChange_mem_coadjointNilpotentConePoints_iff {ψ : 𝔤 →ₗ[R] A} :
    LinearMap.liftBaseChange A ψ ∈ coadjointNilpotentConePoints R H A ↔
      coadjointNilpotentConeIdeal R H ≤ RingHom.ker (SymmetricAlgebra.lift ψ : _ →+* A) := by
  rw [mem_coadjointNilpotentConePoints_iff_le_ker, LinearEquiv.symm_apply_apply]

/-- A linear form is a point of the cone if and only if every invariant polynomial function on `𝔤*`
that vanishes at the origin vanishes at it. -/
theorem mem_coadjointNilpotentConePoints {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ coadjointNilpotentConePoints R H A ↔ ∀ p ∈ coadjointInvariantPolynomials R H,
      SymmetricAlgebra.algebraMapInv p = 0 →
        SymmetricAlgebra.lift ((LinearMap.liftBaseChangeEquiv A).symm ψ) p = 0 := by
  simp only [mem_coadjointNilpotentConePoints_iff_le_ker, coadjointNilpotentConeIdeal_le_iff,
    RingHom.mem_ker, RingHom.coe_coe]

/-- A linear form is a point of the cone if and only if every homogeneous invariant polynomial
function of positive degree vanishes at it. -/
theorem mem_coadjointNilpotentConePoints_iff_homogeneous {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∈ coadjointNilpotentConePoints R H A ↔
      ∀ n, 0 < n → ∀ p ∈ coadjointInvariantPolynomials R H,
        p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 n →
          SymmetricAlgebra.lift ((LinearMap.liftBaseChangeEquiv A).symm ψ) p = 0 := by
  rw [mem_coadjointNilpotentConePoints_iff_le_ker, coadjointNilpotentConeIdeal_def,
    Subalgebra.symmetricAlgebraHilbertIdeal_le_iff_of_isHomogeneous fun n _ hp ↦
      decompose_mem_coadjointInvariantPolynomials hp n]
  simp only [RingHom.mem_ker, RingHom.coe_coe]

/-- The coadjoint nilpotent cone is stable under scaling. -/
theorem smul_mem_coadjointNilpotentConePoints (a : A) {ψ : Module.Dual A (A ⊗[R] 𝔤)}
    (hψ : ψ ∈ coadjointNilpotentConePoints R H A) :
    a • ψ ∈ coadjointNilpotentConePoints R H A := by
  rw [mem_coadjointNilpotentConePoints_iff_homogeneous] at hψ ⊢
  intro n hn p hp hpn
  rw [map_smul, SymmetricAlgebra.lift_smul_of_mem_homogeneousSubmodule R _ _ a hpn,
    hψ n hn p hp hpn, smul_zero]

/-- The coadjoint nilpotent cone is stable under negation. -/
@[simp]
theorem neg_mem_coadjointNilpotentConePoints_iff {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    -ψ ∈ coadjointNilpotentConePoints R H A ↔ ψ ∈ coadjointNilpotentConePoints R H A := by
  have h {φ : Module.Dual A (A ⊗[R] 𝔤)} (hφ : φ ∈ coadjointNilpotentConePoints R H A) :
      -φ ∈ coadjointNilpotentConePoints R H A := by
    rw [← neg_one_smul A φ]
    exact smul_mem_coadjointNilpotentConePoints (-1) hφ
  exact ⟨fun hψ ↦ neg_neg ψ ▸ h hψ, h⟩

variable (R H A) in
/-- The origin lies on the coadjoint nilpotent cone. -/
@[simp]
theorem zero_mem_coadjointNilpotentConePoints : 0 ∈ coadjointNilpotentConePoints R H A := by
  refine mem_coadjointNilpotentConePoints_iff_homogeneous.mpr fun n hn p _ hpn ↦ ?_
  rw [map_zero, ← zero_smul A (0 : 𝔤 →ₗ[R] A),
    SymmetricAlgebra.lift_smul_of_mem_homogeneousSubmodule R _ _ (0 : A) hpn, zero_pow hn.ne',
    zero_smul]

/-- The points of the coadjoint nilpotent cone are functorial in the coefficient algebra. -/
theorem _root_.AlgHom.liftBaseChange_comp_mem_coadjointNilpotentConePoints {B : Type*} [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) {ψ : 𝔤 →ₗ[R] A}
    (hψ : LinearMap.liftBaseChange A ψ ∈ coadjointNilpotentConePoints R H A) :
    LinearMap.liftBaseChange B (f.toLinearMap ∘ₗ ψ) ∈ coadjointNilpotentConePoints R H B := by
  rw [liftBaseChange_mem_coadjointNilpotentConePoints_iff] at hψ ⊢
  have h : SymmetricAlgebra.lift (f.toLinearMap ∘ₗ ψ) = f.comp (SymmetricAlgebra.lift ψ) := by
    ext
    simp
  intro p hp
  have hp' : SymmetricAlgebra.lift ψ p = 0 := hψ hp
  rw [RingHom.mem_ker, RingHom.coe_coe, h, AlgHom.comp_apply, hp', map_zero]

/-- A point `g` of the group scales a linear form `ψ` on `A ⊗ 𝔤` by `c` if and only if it scales the
values of `ψ` at the elements `1 ⊗ x`. -/
theorem comp_endOfPoint_eq_smul_iff {g : H →ₐ[R] A} {c : A} {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∘ₗ Comodule.endOfPoint 𝔤 g = c • ψ ↔
      ∀ x : 𝔤, LinearMap.liftBaseChange A ((LinearMap.liftBaseChangeEquiv A).symm ψ)
        (Comodule.endOfPoint 𝔤 g (1 ⊗ₜ[R] x)) = c * (LinearMap.liftBaseChangeEquiv A).symm ψ x := by
  rw [LinearMap.liftBaseChange, LinearEquiv.apply_symm_apply]
  refine ⟨fun h x ↦ by simpa using LinearMap.congr_fun h (1 ⊗ₜ[R] x), fun h ↦ ?_⟩
  ext x
  simpa using h x

/-- **Scaled linear forms lie on the cone.** Suppose that an `A`-valued point `g` of the group
scales the linear form `ψ` by `c`. If `c ^ n - 1` is left regular for all `n > 0`, then `ψ` lies on
the coadjoint nilpotent cone, because the homogeneous invariants of positive degree vanish at `ψ`.
-/
theorem mem_coadjointNilpotentConePoints_of_comp_endOfPoint_eq_smul {g : H →ₐ[R] A} {c : A}
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} (hg : ψ ∘ₗ Comodule.endOfPoint 𝔤 g = c • ψ)
    (hc : ∀ n, 0 < n → IsLeftRegular (c ^ n - 1)) :
    ψ ∈ coadjointNilpotentConePoints R H A := by
  refine mem_coadjointNilpotentConePoints_iff_homogeneous.mpr fun n hn p hp hpn ↦ ?_
  rw [coadjointInvariantPolynomials_def] at hp
  exact ComoduleAlgebra.lift_eq_zero_of_endOfPoint_eq_mul (comp_endOfPoint_eq_smul_iff.mp hg)
    (hc n hn) hp hpn

/-- **Scaled linear forms lie on the cone, with generators of the invariants.** Suppose that an
`A`-valued point `g` of the group scales the linear form `ψ` by `c`. If `c ^ n - 1` is left regular
for the degree `n` of each element of a set of homogeneous generators of the invariant polynomial
functions on `𝔤*`, then `ψ` lies on the coadjoint nilpotent cone. -/
theorem mem_coadjointNilpotentConePoints_of_adjoin_eq {g : H →ₐ[R] A} {c : A}
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} (hg : ψ ∘ₗ Comodule.endOfPoint 𝔤 g = c • ψ)
    {s : Set (SymmetricAlgebra R 𝔤)} (hs : Algebra.adjoin R s = coadjointInvariantPolynomials R H)
    (hc : ∀ p ∈ s, ∃ n, p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 n ∧
      IsLeftRegular (c ^ n - 1)) :
    ψ ∈ coadjointNilpotentConePoints R H A :=
  mem_coadjointNilpotentConePoints_iff_le_ker.mpr <|
    coadjointNilpotentConeIdeal_le_ker_lift_of_endOfPoint_eq_mul (comp_endOfPoint_eq_smul_iff.mp hg)
      hs hc

/-- **The coadjoint nilpotent cone is stable under the points of the group.** A linear form lies on
the cone if and only if its composite with the adjoint action of an `A`-valued point does. -/
@[simp]
theorem comp_endOfPoint_mem_coadjointNilpotentConePoints_iff (g : H →ₐ[R] A)
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∘ₗ Comodule.endOfPoint 𝔤 g ∈ coadjointNilpotentConePoints R H A ↔
      ψ ∈ coadjointNilpotentConePoints R H A := by
  simp only [mem_coadjointNilpotentConePoints]
  refine forall₂_congr fun p hp ↦ ?_
  have h := lift_liftBaseChange_endOfPoint_of_mem_coadjointInvariantPolynomials hp g
    ((LinearMap.liftBaseChangeEquiv A).symm ψ)
  rw [LinearMap.liftBaseChange, LinearEquiv.apply_symm_apply] at h
  rw [← h]
  -- Both sides evaluate `p` at the linear map `x ↦ ψ (g • (1 ⊗ x))`.
  congr!

end Points

section Semidirect

open _root_.TauCeti.CommHopfAlgCat

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {Θ : Type*} [Group Θ]
  {A : Type*} [CommRing A] [Algebra R A]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **Automorphisms preserve the invariants.** An action of `Θ` on the group `Spec H` by
automorphisms preserves the invariant polynomial functions on `𝔤*`. -/
theorem map_tangentAction_mem_coadjointInvariantPolynomials (ρ : Θ →* Aut H) (θ : Θ)
    {p : SymmetricAlgebra R 𝔤} (hp : p ∈ coadjointInvariantPolynomials R H) :
    SymmetricAlgebra.map R (tangentAction ρ θ) p ∈ coadjointInvariantPolynomials R H := by
  refine mem_coadjointInvariantPolynomials_iff_lift_liftBaseChange_endOfPoint.mpr fun B _ _ g ψ ↦ ?_
  -- A commutative `R`-algebra is a commutative ring, the setting of the action on points.
  let : CommRing B := (algebraMap R B).commSemiringToCommRing
  -- The translate of `ψ` by `g`, composed with `θ`, is the translate of `ψ ∘ θ` by `θ⁻¹ • g`.
  rw [SymmetricAlgebra.lift_map_apply, SymmetricAlgebra.lift_map_apply,
    ← lift_liftBaseChange_endOfPoint_of_mem_coadjointInvariantPolynomials hp
      (pointsAction ρ B θ⁻¹ (WithConv.toConv g)).ofConv (ψ ∘ₗ tangentAction ρ θ)]
  congr 2
  ext x
  have h := baseChange_tangentAction_endOfPoint ρ θ (pointsAction ρ B θ⁻¹ (WithConv.toConv g))
    (1 ⊗ₜ[R] x)
  simp only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply,
    LinearMap.baseChange_tmul, WithConv.ofConv_toConv] at h
  have h' : LinearMap.liftBaseChange B (ψ ∘ₗ tangentAction ρ θ) =
      LinearMap.liftBaseChange B ψ ∘ₗ (tangentAction ρ θ).baseChange B := by
    ext
    simp
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply, h', h]

/-- **The coadjoint nilpotent cone is stable under the semidirect product** of the `A`-valued points
of the group by a group `Θ` of automorphisms. -/
@[simp]
theorem comp_semidirectAdjoint_mem_coadjointNilpotentConePoints_iff (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ) {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∘ₗ semidirectAdjoint ρ A x ∈ coadjointNilpotentConePoints R H A ↔
      ψ ∈ coadjointNilpotentConePoints R H A := by
  -- It is enough to prove one implication for all `x`, because `x` is invertible.
  have h (y : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ) {φ : Module.Dual A (A ⊗[R] 𝔤)}
      (hφ : φ ∈ coadjointNilpotentConePoints R H A) :
      φ ∘ₗ semidirectAdjoint ρ A y ∈ coadjointNilpotentConePoints R H A := by
    have hy : semidirectAdjoint ρ A y =
        Comodule.endOfPoint 𝔤 y.left.ofConv ∘ₗ (tangentAction ρ y.right).baseChange A :=
      LinearMap.ext fun z ↦ semidirectAdjoint_apply ρ y z
    rw [hy, ← LinearMap.comp_assoc]
    replace hφ := (comp_endOfPoint_mem_coadjointNilpotentConePoints_iff y.left.ofConv).mpr hφ
    rw [mem_coadjointNilpotentConePoints] at hφ ⊢
    intro p hp hp₀
    have := hφ _ (map_tangentAction_mem_coadjointInvariantPolynomials ρ y.right hp) (by simpa)
    rw [SymmetricAlgebra.lift_map_apply] at this
    rw [← this]
    congr 2
  refine ⟨fun hψ ↦ ?_, h x⟩
  have h' := h x⁻¹ hψ
  rwa [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_eq_id, LinearMap.comp_id] at h'

/-- The coadjoint nilpotent cone is stable under the coadjoint representation of the semidirect
product of the `A`-valued points of the group by a group `Θ` of automorphisms. -/
theorem dual_semidirectAdjoint_mem_coadjointNilpotentConePoints_iff (ρ : Θ →* Aut H)
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ) {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    (semidirectAdjoint ρ A).dual x ψ ∈ coadjointNilpotentConePoints R H A ↔
      ψ ∈ coadjointNilpotentConePoints R H A := by
  rw [Representation.dual_apply, Module.Dual.transpose_apply,
    comp_semidirectAdjoint_mem_coadjointNilpotentConePoints_iff]

end Semidirect

section Cocomm

/-- **The coadjoint nilpotent cone of a commutative group.** If the coordinate Hopf algebra is
cocommutative, then the cone has the single point `0` over every algebra `A`. The algebra `A` can
have nilpotent elements. -/
theorem coadjointNilpotentConePoints_eq_singleton_zero_of_isCocomm {k : Type u} [Field k]
    (H : _root_.CommHopfAlgCat.{u} k) [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Coalgebra.IsCocomm k H] (A : Type*) [CommRing A] [Algebra k A] :
    coadjointNilpotentConePoints k H A = {0} := by
  ext ψ
  rw [mem_coadjointNilpotentConePoints_iff_le_ker,
    coadjointNilpotentConeIdeal_le_ker_lift_iff_of_isCocomm, LinearEquiv.map_eq_zero_iff,
    Set.mem_singleton_iff]

end Cocomm

end TauCeti
