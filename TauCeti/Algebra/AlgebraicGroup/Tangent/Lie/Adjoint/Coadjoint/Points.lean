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

Suppose that `ψ ∘ Ad(g) = c • ψ` for a linear form `ψ` and a point `g` of `G`. This composite is the
translate of `ψ` by `g⁻¹` under the coadjoint action. Then `ψ` lies on the cone, provided that
`c ^ n - 1` is left regular for the degrees `n` of homogeneous generators of the invariant
polynomials. This is the criterion of
`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.Scaled` for linear forms on `A ⊗ 𝔤`.

The algebra `A` can be nonreduced. If `A` is reduced, a covector with values in `A` lies on the cone
if and only if all its geometric points do. This is false if `A` is not reduced. For example, if `G`
is commutative, then the cone is the origin. So a covector whose values are nilpotent and not all
zero is not on the cone, although all its geometric points are `0`.

If a group `Θ` acts on `G` by automorphisms, then `Θ` preserves the invariant polynomials. So the
cone is stable under `G(A) ⋊ Θ`. For a dual group with the action of a Galois group, this is the
group in which the lifts of L-parameters take their values.

## Main definitions

* `TauCeti.coadjointNilpotentConePoints`: the `A`-points of the coadjoint nilpotent cone, as a set
  of linear forms on `A ⊗ 𝔤`.
* `TauCeti.coadjointNilpotentConePointsAlgHomEquiv`: the `A`-points of the cone as homomorphisms
  from its coordinate ring.

## Main results

* `TauCeti.mem_coadjointNilpotentConePoints` and
  `TauCeti.mem_coadjointNilpotentConePoints_iff_homogeneous`: membership in terms of the invariant
  polynomials.
* `AlgHom.liftBaseChange_comp_mem_coadjointNilpotentConePoints`: functoriality in `A`, with
  `AlgHom.coadjointNilpotentConePointsAlgHomEquiv_liftBaseChange_comp` in terms of the coordinate
  ring.
* `TauCeti.liftBaseChange_mem_coadjointNilpotentConePoints_iff_forall_isAlgClosed`: over a reduced
  algebra, it suffices to test the geometric points.
* `TauCeti.liftBaseChange_comp_mem_coadjointNilpotentConePoints_of_isNilpotent`: the image in every
  reduced algebra of a covector with nilpotent values lies on the cone.
* `TauCeti.mem_coadjointNilpotentConePoints_of_comp_endOfPoint_eq_smul` and
  `TauCeti.mem_coadjointNilpotentConePoints_of_adjoin_eq`: linear forms `ψ` with
  `ψ ∘ Ad(g) = c • ψ` for a point `g` of `G`.
* `AlgHom.comp_endOfPoint_mem_coadjointNilpotentConePoints_iff`: the cone is stable under `G(A)`.
* `BialgHom.comp_baseChange_dualCotangentMap_mem_coadjointNilpotentConePoints`: functoriality in `G`
  for homomorphisms with injective comorphism, for example isomorphisms.
* `MonoidHom.map_tangentAction_mem_coadjointInvariantPolynomials`: automorphisms of `G` preserve the
  invariant polynomials.
* `MonoidHom.dual_semidirectAdjoint_mem_coadjointNilpotentConePoints_iff`: the cone is stable under
  `G(A) ⋊ Θ`.
* `TauCeti.coadjointNilpotentConePoints_eq_singleton_zero_of_isCocomm`: for a commutative group,
  the cone has the single point `0`.

## Provenance

The construction of the points and the proofs of their stability properties are adapted from the
adjoint case: `TauCeti.nilpotentConePoints` in
`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Points`, and
`TauCeti.CommHopfAlgCat.semidirectAdjoint_mem_nilpotentConePoints_iff` in
`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Semidirect`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.2](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w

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

/-- The image of a covector `ψ` under a homomorphism `f` of coefficient algebras is a point of the
cone if and only if the composite of evaluation at `ψ` with `f` kills the ideal of the cone. -/
theorem _root_.AlgHom.liftBaseChange_comp_mem_coadjointNilpotentConePoints_iff {B : Type*}
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B) {ψ : 𝔤 →ₗ[R] A} :
    LinearMap.liftBaseChange B (f.toLinearMap ∘ₗ ψ) ∈ coadjointNilpotentConePoints R H B ↔
      coadjointNilpotentConeIdeal R H ≤
        RingHom.ker (f.comp (SymmetricAlgebra.lift ψ) : _ →+* B) := by
  have h : SymmetricAlgebra.lift (f.toLinearMap ∘ₗ ψ) = f.comp (SymmetricAlgebra.lift ψ) := by
    ext
    simp
  rw [liftBaseChange_mem_coadjointNilpotentConePoints_iff, h]

/-- The points of the coadjoint nilpotent cone are functorial in the coefficient algebra. -/
theorem _root_.AlgHom.liftBaseChange_comp_mem_coadjointNilpotentConePoints {B : Type*} [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) {ψ : 𝔤 →ₗ[R] A}
    (hψ : LinearMap.liftBaseChange A ψ ∈ coadjointNilpotentConePoints R H A) :
    LinearMap.liftBaseChange B (f.toLinearMap ∘ₗ ψ) ∈ coadjointNilpotentConePoints R H B := by
  rw [liftBaseChange_mem_coadjointNilpotentConePoints_iff] at hψ
  refine f.liftBaseChange_comp_mem_coadjointNilpotentConePoints_iff.2 fun p hp ↦ ?_
  have hp' := RingHom.mem_ker.mp (hψ hp)
  rw [RingHom.coe_coe] at hp'
  rw [RingHom.mem_ker, RingHom.coe_coe, AlgHom.comp_apply, hp', map_zero]

/-- **Testing on geometric points.** A covector `ψ` with values in a reduced algebra `A` lies on the
coadjoint nilpotent cone if and only if its image under every homomorphism from `A` to an
algebraically closed field does. -/
theorem liftBaseChange_mem_coadjointNilpotentConePoints_iff_forall_isAlgClosed {A : Type w}
    [CommRing A] [Algebra R A] [IsReduced A] {ψ : 𝔤 →ₗ[R] A} :
    LinearMap.liftBaseChange A ψ ∈ coadjointNilpotentConePoints R H A ↔
      ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra R K] (f : A →ₐ[R] K),
        LinearMap.liftBaseChange K (f.toLinearMap ∘ₗ ψ) ∈ coadjointNilpotentConePoints R H K := by
  simp only [AlgHom.liftBaseChange_comp_mem_coadjointNilpotentConePoints_iff]
  rw [liftBaseChange_mem_coadjointNilpotentConePoints_iff, coadjointNilpotentConeIdeal_def]
  exact Subalgebra.symmetricAlgebraHilbertIdeal_le_ker_iff_forall_isAlgClosed

/-- **The geometric points of a nilpotent covector lie on the cone.** If every value of the covector
`ψ` is nilpotent, then the image of `ψ` in every reduced algebra lies on the coadjoint nilpotent
cone, because it is `0`. But `ψ` itself need not lie on the cone: if `G` is commutative, then `0` is
the only point of the cone by
`TauCeti.coadjointNilpotentConePoints_eq_singleton_zero_of_isCocomm`. -/
theorem liftBaseChange_comp_mem_coadjointNilpotentConePoints_of_isNilpotent {ψ : 𝔤 →ₗ[R] A}
    (hψ : ∀ x, IsNilpotent (ψ x)) {B : Type*} [CommRing B] [IsReduced B] [Algebra R B]
    (f : A →ₐ[R] B) :
    LinearMap.liftBaseChange B (f.toLinearMap ∘ₗ ψ) ∈ coadjointNilpotentConePoints R H B := by
  have h : f.toLinearMap ∘ₗ ψ = 0 := LinearMap.ext fun x ↦ by simpa using ((hψ x).map f).eq_zero
  have h₀ : LinearMap.liftBaseChange B (0 : 𝔤 →ₗ[R] B) = 0 :=
    map_zero (LinearMap.liftBaseChangeEquiv B)
  rw [h, h₀]
  exact zero_mem_coadjointNilpotentConePoints R H B

variable (R H A) in
/-- **The coordinate ring represents the coadjoint nilpotent cone**: the `A`-points of the cone are
the algebra homomorphisms to `A` from the quotient of the polynomial functions on `𝔤*` by the ideal
of the cone. -/
noncomputable def coadjointNilpotentConePointsAlgHomEquiv :
    coadjointNilpotentConePoints R H A ≃
      (SymmetricAlgebra R 𝔤 ⧸ coadjointNilpotentConeIdeal R H →ₐ[R] A) :=
  (((LinearMap.liftBaseChangeEquiv A).symm.toEquiv.trans SymmetricAlgebra.lift).subtypeEquiv
    fun ψ ↦ by
      rw [mem_coadjointNilpotentConePoints_iff_le_ker, Equiv.trans_apply,
        LinearEquiv.coe_toEquiv]).trans
    (Ideal.Quotient.liftₐEquiv R (coadjointNilpotentConeIdeal R H))

/-- The homomorphism of a point `ψ` of the cone sends the class of a polynomial `p` to its value at
`ψ`. -/
@[simp]
theorem coadjointNilpotentConePointsAlgHomEquiv_mk (ψ : coadjointNilpotentConePoints R H A)
    (p : SymmetricAlgebra R 𝔤) :
    coadjointNilpotentConePointsAlgHomEquiv R H A ψ (Ideal.Quotient.mk _ p) =
      SymmetricAlgebra.lift ((LinearMap.liftBaseChangeEquiv A).symm ψ.val) p := by
  simp [coadjointNilpotentConePointsAlgHomEquiv]

/-- The evaluation of polynomials at the point of the cone attached to a homomorphism `φ` from the
coordinate ring is the composite of `φ` with the quotient map. -/
@[simp]
theorem _root_.AlgHom.lift_coadjointNilpotentConePointsAlgHomEquiv_symm
    (φ : SymmetricAlgebra R 𝔤 ⧸ coadjointNilpotentConeIdeal R H →ₐ[R] A) :
    SymmetricAlgebra.lift ((LinearMap.liftBaseChangeEquiv A).symm
        ((coadjointNilpotentConePointsAlgHomEquiv R H A).symm φ).val) =
      φ.comp (Ideal.Quotient.mkₐ R (coadjointNilpotentConeIdeal R H)) := by
  refine AlgHom.ext fun p ↦ ?_
  rw [← coadjointNilpotentConePointsAlgHomEquiv_mk, Equiv.apply_symm_apply, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk]

/-- The description of the points of the cone by the coordinate ring is natural in the coefficient
algebra. -/
@[simp]
theorem _root_.AlgHom.coadjointNilpotentConePointsAlgHomEquiv_liftBaseChange_comp {B : Type*}
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B) {ψ : 𝔤 →ₗ[R] A}
    (hψ : LinearMap.liftBaseChange A ψ ∈ coadjointNilpotentConePoints R H A) :
    coadjointNilpotentConePointsAlgHomEquiv R H B
        ⟨LinearMap.liftBaseChange B (f.toLinearMap ∘ₗ ψ),
          f.liftBaseChange_comp_mem_coadjointNilpotentConePoints hψ⟩ =
      f.comp (coadjointNilpotentConePointsAlgHomEquiv R H A
        ⟨LinearMap.liftBaseChange A ψ, hψ⟩) := by
  -- It is enough to compare the two homomorphisms at the linear functions.
  refine Ideal.Quotient.algHom_ext _ (SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ ?_))
  simp

/-- **Scaled linear forms lie on the cone.** Suppose that `ψ ∘ Ad(g) = c • ψ` for
a linear form `ψ` and an `A`-valued point `g` of the group. If `c ^ n - 1` is left regular for all
`n > 0`, then `ψ` lies on the coadjoint nilpotent cone, because the homogeneous invariants of
positive degree vanish at `ψ`. -/
theorem mem_coadjointNilpotentConePoints_of_comp_endOfPoint_eq_smul {g : H →ₐ[R] A} {c : A}
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} (hg : ψ ∘ₗ Comodule.endOfPoint 𝔤 g = c • ψ)
    (hc : ∀ n, 0 < n → IsLeftRegular (c ^ n - 1)) :
    ψ ∈ coadjointNilpotentConePoints R H A := by
  refine mem_coadjointNilpotentConePoints_iff_homogeneous.mpr fun n hn p hp hpn ↦ ?_
  rw [coadjointInvariantPolynomials_def] at hp
  exact ComoduleAlgebra.lift_eq_zero_of_endOfPoint_eq_mul
    (Comodule.comp_endOfPoint_eq_smul_iff.mp hg) (hc n hn) hp hpn

/-- **Scaled linear forms lie on the cone, with generators of the invariants.** Suppose that
`ψ ∘ Ad(g) = c • ψ` for a linear form `ψ` and an `A`-valued point `g` of the group. If
`c ^ n - 1` is left regular for the degree `n` of each element of a set of homogeneous generators of
the invariant polynomial functions on `𝔤*`, then `ψ` lies on the coadjoint nilpotent cone. -/
theorem mem_coadjointNilpotentConePoints_of_adjoin_eq {g : H →ₐ[R] A} {c : A}
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} (hg : ψ ∘ₗ Comodule.endOfPoint 𝔤 g = c • ψ)
    {s : Set (SymmetricAlgebra R 𝔤)} (hs : Algebra.adjoin R s = coadjointInvariantPolynomials R H)
    (hc : ∀ p ∈ s, ∃ n, p ∈ SymmetricAlgebra.homogeneousSubmodule R 𝔤 n ∧
      IsLeftRegular (c ^ n - 1)) :
    ψ ∈ coadjointNilpotentConePoints R H A :=
  mem_coadjointNilpotentConePoints_iff_le_ker.mpr <|
    coadjointNilpotentConeIdeal_le_ker_lift_of_endOfPoint_eq_mul
      (Comodule.comp_endOfPoint_eq_smul_iff.mp hg) hs hc

/-- **The coadjoint nilpotent cone is stable under the points of the group.** A linear form lies on
the cone if and only if its composite with the adjoint action of an `A`-valued point does. -/
@[simp]
theorem _root_.AlgHom.comp_endOfPoint_mem_coadjointNilpotentConePoints_iff (g : H →ₐ[R] A)
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∘ₗ Comodule.endOfPoint 𝔤 g ∈ coadjointNilpotentConePoints R H A ↔
      ψ ∈ coadjointNilpotentConePoints R H A := by
  simp only [mem_coadjointNilpotentConePoints]
  refine forall₂_congr fun p hp ↦ ?_
  have h := lift_liftBaseChange_endOfPoint_of_mem_coadjointInvariantPolynomials hp g
    ((LinearMap.liftBaseChangeEquiv A).symm ψ)
  rw [LinearMap.liftBaseChange, LinearEquiv.apply_symm_apply] at h
  -- Both sides evaluate `p` at the linear map `x ↦ ψ (g • (1 ⊗ x))`.
  have hψ : (LinearMap.liftBaseChangeEquiv A).symm (ψ ∘ₗ Comodule.endOfPoint 𝔤 g) =
      ψ.restrictScalars R ∘ₗ (Comodule.endOfPoint 𝔤 g).restrictScalars R ∘ₗ
        TensorProduct.mk R A 𝔤 1 := by
    ext
    simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, TensorProduct.mk_apply]
  rw [hψ, h]

/-- **Dominant homomorphisms and the coadjoint nilpotent cone.** Let `φ : H → K` be injective. A
linear form on the cone of `Spec H`, composed with the differential of the homomorphism
`Spec K → Spec H` attached to `φ`, lies on the cone of `Spec K`. This applies to every isomorphism.
The hypothesis cannot be dropped: the cone of a torus is the origin, but a linear form on the cone
of `GL₂` can have a nonzero restriction to the diagonal matrices. -/
theorem _root_.BialgHom.comp_baseChange_dualCotangentMap_mem_coadjointNilpotentConePoints
    {K : Type*} [CommRing K] [HopfAlgebra R K] [Module.Finite R (Bialgebra.CotangentSpace R K)]
    [Module.Projective R (Bialgebra.CotangentSpace R K)] (φ : H →ₐc[R] K)
    (hφ : Function.Injective φ) {ψ : Module.Dual A (A ⊗[R] 𝔤)}
    (hψ : ψ ∈ coadjointNilpotentConePoints R H A) :
    ψ ∘ₗ (Derivation.dualCotangentMap φ).baseChange A ∈ coadjointNilpotentConePoints R K A := by
  rw [mem_coadjointNilpotentConePoints] at hψ ⊢
  intro p hp hp₀
  have h := hψ _ (φ.map_dualCotangentMap_mem_coadjointInvariantPolynomials hφ hp) (by simpa)
  have hψφ : (LinearMap.liftBaseChangeEquiv A).symm
      (ψ ∘ₗ (Derivation.dualCotangentMap φ).baseChange A) =
        (LinearMap.liftBaseChangeEquiv A).symm ψ ∘ₗ Derivation.dualCotangentMap φ := by
    ext
    simp
  rwa [SymmetricAlgebra.lift_map_apply, ← hψφ] at h

variable (R H A) in
/-- **The coadjoint nilpotent cone of a commutative group.** If the coordinate Hopf algebra is
cocommutative, then every linear function on `𝔤*` is invariant, so the cone has the single point `0`
over every algebra `A`. The algebra `A` can have nilpotent elements. -/
theorem coadjointNilpotentConePoints_eq_singleton_zero_of_isCocomm [Coalgebra.IsCocomm R H] :
    coadjointNilpotentConePoints R H A = {0} :=
  Set.ext fun ψ ↦ by
    rw [mem_coadjointNilpotentConePoints_iff_le_ker,
      coadjointNilpotentConeIdeal_le_ker_lift_iff_of_isCocomm, LinearEquiv.map_eq_zero_iff,
      Set.mem_singleton_iff]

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
theorem _root_.MonoidHom.map_tangentAction_mem_coadjointInvariantPolynomials (ρ : Θ →* Aut H)
    (θ : Θ) {p : SymmetricAlgebra R 𝔤} (hp : p ∈ coadjointInvariantPolynomials R H) :
    SymmetricAlgebra.map R (tangentAction ρ θ) p ∈ coadjointInvariantPolynomials R H := by
  rw [tangentAction_apply]
  exact BialgHom.map_dualCotangentMap_mem_coadjointInvariantPolynomials _
    (ConcreteCategory.bijective_of_isIso _).injective hp

/-- **The coadjoint nilpotent cone is stable under the semidirect product** of the `A`-valued points
of the group by a group `Θ` of automorphisms. -/
@[simp]
theorem _root_.MonoidHom.comp_semidirectAdjoint_mem_coadjointNilpotentConePoints_iff
    (ρ : Θ →* Aut H) (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ)
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    ψ ∘ₗ semidirectAdjoint ρ A x ∈ coadjointNilpotentConePoints R H A ↔
      ψ ∈ coadjointNilpotentConePoints R H A := by
  -- It is enough to prove one implication for all `x`, because `x` is invertible.
  have h (y : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ) {φ : Module.Dual A (A ⊗[R] 𝔤)}
      (hφ : φ ∈ coadjointNilpotentConePoints R H A) :
      φ ∘ₗ semidirectAdjoint ρ A y ∈ coadjointNilpotentConePoints R H A := by
    have hy : semidirectAdjoint ρ A y =
        Comodule.endOfPoint 𝔤 y.left.ofConv ∘ₗ (tangentAction ρ y.right).baseChange A :=
      LinearMap.ext fun z ↦ by rw [semidirectAdjoint_apply, LinearMap.comp_apply]
    rw [hy, ← LinearMap.comp_assoc, tangentAction_apply]
    exact BialgHom.comp_baseChange_dualCotangentMap_mem_coadjointNilpotentConePoints _
      (ConcreteCategory.bijective_of_isIso _).injective
      (y.left.ofConv.comp_endOfPoint_mem_coadjointNilpotentConePoints_iff.mpr hφ)
  refine ⟨fun hψ ↦ ?_, h x⟩
  convert h x⁻¹ hψ using 1
  exact LinearMap.ext fun z ↦ by simp only [LinearMap.comp_apply, Representation.self_inv_apply]

/-- The coadjoint nilpotent cone is stable under the coadjoint representation of the semidirect
product of the `A`-valued points of the group by a group `Θ` of automorphisms. -/
-- The rule has to fire before `Representation.dual_apply` expands the coadjoint representation.
@[simp↓]
theorem _root_.MonoidHom.dual_semidirectAdjoint_mem_coadjointNilpotentConePoints_iff
    (ρ : Θ →* Aut H) (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Θ)
    {ψ : Module.Dual A (A ⊗[R] 𝔤)} :
    (semidirectAdjoint ρ A).dual x ψ ∈ coadjointNilpotentConePoints R H A ↔
      ψ ∈ coadjointNilpotentConePoints R H A := by
  rw [Representation.dual_apply, Module.Dual.transpose_apply,
    MonoidHom.comp_semidirectAdjoint_mem_coadjointNilpotentConePoints_iff]

end Semidirect

end TauCeti
