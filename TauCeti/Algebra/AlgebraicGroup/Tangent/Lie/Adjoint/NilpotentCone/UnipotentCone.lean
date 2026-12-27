/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Cone
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Exponential
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.AlgebraicGroup.QuasiUnipotentPoint.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Translation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.ClassFunction
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange

/-!
# The exponential identifies the nilpotent cone with the unipotent cone

Let `G = Spec H` be a linearly reductive affine group with finite-dimensional Lie algebra `𝔤` over a
field `k` of characteristic zero, for instance a reductive group
(`TauCeti.reductiveCommHopfAlgProperty.linearlyReductive`). The nilpotent cone of `𝔤` is the zero
fibre of `𝔤 → 𝔤 // G`, and the unipotent cone of `G` is the fibre over `1` of `G → G // G`. Both
are closed subschemes defined by their ideals `TauCeti.nilpotentConeIdeal` and
`TauCeti.HopfAlgebra.unipotentConeIdeal`, which are not replaced by their radicals.

This file proves that the exponential is an isomorphism of schemes from the nilpotent cone to the
unipotent cone. It gives a bijection on the points with values in every commutative `k`-algebra `A`,
also if `A` has nilpotent elements, and an isomorphism of the coordinate rings.

The proof compares invariant functions on the two sides. Let `f` be a class function on `G`. The
Taylor polynomials of `f` at the identity are invariant polynomials on `𝔤`, so those of positive
degree vanish on the nilpotent cone, and `f (exp z) = f 1` for `z` in the cone. This part does not
use that `G` is linearly reductive. Conversely, let `exp z` be in the unipotent cone. Then so are
its powers `exp (m z)`, and `f (exp (m z))` is a polynomial in `m` with constant values. So all
Taylor polynomials of `f` of positive degree vanish at `z`. Because `G` is linearly reductive, every
homogeneous invariant polynomial on `𝔤` is a Taylor polynomial of a class function, hence `z` is in
the nilpotent cone. Finally, a point of the unipotent cone is locally unipotent, so it has a
logarithm.

The bijection is equivariant for the adjoint action and natural in `A` and in `G`. In particular,
for a closed embedding `G → GL_n` the logarithm on the unipotent cone of `G` is the restriction of
the logarithm on the unipotent cone of `GL_n`.

## Main declarations

* `TauCeti.nilpotentConeExp_mem_unipotentConePoints`: the exponential maps the nilpotent cone of an
  affine group to its unipotent cone.
* `TauCeti.expValuePoint_mem_unipotentConePoints_iff`: for a linearly reductive group, only the
  points of the nilpotent cone have their exponential in the unipotent cone.
* `TauCeti.exists_nilpotentConeExp_eq_pow`: for every affine group of finite type, a point `u` which
  is conjugate to `u ^ q` for some `q ≠ 1` has a positive power in the image of the exponential.
* `TauCeti.nilpotentConeExpEquiv`: the exponential as a bijection on points.
* `TauCeti.nilpotentConeExpEquiv_symm_pow`, `TauCeti.nilpotentConeExpEquiv_symm_inv` and
  `TauCeti.nilpotentConeExpEquiv_symm_one`: `log (g ^ n) = n • log g`, `log g⁻¹ = -log g` and
  `log 1 = 0`.
* `TauCeti.baseChange_dualCotangentMap_nilpotentConeExpEquiv_symm`: the logarithm is natural in the
  group.
* `AlgHom.rTensor_nilpotentConeExpEquiv_symm`: the logarithm is natural in the coefficient algebra.
* `TauCeti.endOfPoint_nilpotentConeExpEquiv_symm`: the logarithm is equivariant for the adjoint
  action.
* `TauCeti.unipotentConeCoordinateAlgEquiv`: the isomorphism of coordinate rings.
* `TauCeti.nilpotentConePointsAlgHomEquiv_unipotentConeCoordinateAlgEquiv_mk`: this isomorphism is
  the pullback of functions along the exponential.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, §VIII.2, for the use of the exponential on the nilpotent cone.
* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. 85 (1963), 327–404.
* A. Bertoloni Meli, N. Imai and A. Youcis, *The Jacobson–Morozov morphism for Langlands
  parameters in the relative setting*, §2.1.
-/

public section

open TensorProduct WithConv

namespace TauCeti

universe u

attribute [local instance] Derivation.adjointComodule

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type*} [CommRing A] [Algebra k A]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "P" => SymmetricAlgebra k (Module.Dual k 𝔤)

/-- **A power of a point conjugate to its own `q`-th power is an exponential.** Let `u` and `F` be
`A`-valued points of an affine group of finite type over a field of characteristic zero, with
`F * u * F⁻¹ = u ^ q` for some `q ≠ 1`. Then a positive power of `u` is the exponential of a point
of the nilpotent cone. The group need not be reductive or connected, and `A` can have nilpotent
elements. -/
theorem exists_nilpotentConeExp_eq_pow [Algebra.FiniteType k H] {u F : WithConv (H →ₐ[k] A)}
    {q : ℕ} (hq : q ≠ 1) (h : F * u = u ^ q * F) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ (z : A ⊗[k] 𝔤) (hz : z ∈ nilpotentConePoints k H A),
      nilpotentConeExp z hz = u ^ m := by
  obtain rfl | hq0 := eq_or_ne q 0
  · obtain rfl : u = 1 := by simpa using h
    exact ⟨1, one_ne_zero, 0, zero_mem_nilpotentConePoints k H A, by simp⟩
  let : Algebra ℚ (A ⊗[k] H) := Algebra.compHom _ (algebraMap ℚ k)
  let : Algebra ℚ A := Algebra.compHom _ (algebraMap ℚ k)
  -- A positive power of `u` is unipotent, so it has a logarithm `z`.
  let e := AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := H) (R := A)
  obtain ⟨m, hm, hum⟩ := HopfAlgebra.isQuasiUnipotentPoint_iff.1
    (HopfAlgebra.isQuasiUnipotentPoint_of_mul_mapDomain_eq_pow_mul_of_finiteType (k := k)
      (θ := .id A _) (u := e u) (F := e F) (m := 1) hq one_ne_zero (by simp)
      (by simpa using congrArg e h))
  rw [← map_pow] at hum
  obtain ⟨d, hd, hdu⟩ := HopfAlgebra.exists_expValuePoint_eq (u ^ m) hum
  obtain ⟨z, rfl⟩ :=
    (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A)).surjective d
  have hFm : F * u ^ m * F⁻¹ = (u ^ m) ^ q := by
    have h' : SemiconjBy F u (u ^ q) := h
    rw [mul_inv_eq_iff_eq_mul, (h'.pow_right m).eq, pow_right_comm]
  -- The logarithm of `u ^ m` is an eigenvector of `Ad F` for `q`, by injectivity of `exp`.
  have hz : Comodule.endOfPoint 𝔤 F.ofConv z = (q : A) • z := by
    refine (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A)).injective ?_
    rw [← Derivation.adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv, map_smul,
      Nat.cast_smul_eq_nsmul]
    refine (Bialgebra.expValuePoint_inj ?_ ?_).1 ?_
    · rw [tangentBaseChangeLieEquiv_adDerivation]
      exact BialgHom.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero _ _ hd
    · rw [map_nsmul]
      exact Bialgebra.exists_iterate_leftInvariantDerivation_nsmul_eq_zero hd q
    · rw [Bialgebra.expValuePoint_adDerivation hd, Bialgebra.expValuePoint_nsmul hd, hdu, hFm]
  -- Since `q ^ n - 1` is invertible in `A` for `n > 0`, an eigenvector for `q` is in the cone.
  have hzc : z ∈ nilpotentConePoints k H A := by
    refine mem_nilpotentConePoints_of_endOfPoint_eq_smul hz fun n hn ↦ ?_
    have hqn : q ^ n - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn.ne' (by lia))
    simpa [Nat.cast_sub (Nat.one_le_pow n q (by lia))] using
      (isUnit_natCast_of_ne_zero (A := A) k hqn).isRegular.left
  exact ⟨m, hm, z, hzc, by rw [nilpotentConeExp_eq_expValuePoint, hdu]⟩

variable [Module.Finite k (Bialgebra.CotangentSpace k H)]

omit [CharZero k] in
/-- The positive convolution powers of a point of the nilpotent cone vanish at class functions. -/
private theorem convPow_apply_eq_zero_of_mem_nilpotentConePoints {z : A ⊗[k] 𝔤}
    (hz : z ∈ nilpotentConePoints k H A) {f : H} (hf : f ∈ HopfAlgebra.classFunctions k H) {n : ℕ}
    (hn : 0 < n) :
    (toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H A).toLinearMap ∘ₗ
      (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z).toLinearMap) ^
        n).ofConv f = 0 := by
  rw [← lift_convPow_tangentPolynomial_apply]
  exact mem_nilpotentConePoints.mp hz _
    (convPow_tangentPolynomial_apply_mem_adjointInvariantPolynomials hf n)
    (algebraMapInv_convPow_tangentPolynomial_apply hn.ne' f)

/-- **The exponential maps the nilpotent cone to the unipotent cone.** The affine group need not be
reductive or connected, and the algebra `A` can have nilpotent elements. -/
theorem nilpotentConeExp_mem_unipotentConePoints {z : A ⊗[k] 𝔤}
    (hz : z ∈ nilpotentConePoints k H A) :
    nilpotentConeExp z hz ∈ HopfAlgebra.unipotentConePoints k H A := by
  let : Algebra ℚ (A ⊗[k] H) := Algebra.compHom _ (algebraMap ℚ k)
  refine HopfAlgebra.mem_unipotentConePoints.mpr fun f hf ↦ ?_
  rw [nilpotentConeExp_eq_expValuePoint]
  simpa using (Bialgebra.forall_pow_expValuePoint_apply_eq_iff _ f).mpr
    (fun n hn ↦ convPow_apply_eq_zero_of_mem_nilpotentConePoints hz hf hn) 1

/-- **Only the nilpotent cone has its exponential in the unipotent cone.** Let `z` be a vector of
`A ⊗ 𝔤` with locally nilpotent vector field, for a linearly reductive group over a field of
characteristic zero. Then `exp z` is in the unipotent cone if and only if `z` is in the nilpotent
cone. -/
theorem expValuePoint_mem_unipotentConePoints_iff [Algebra ℚ (A ⊗[k] H)]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) {z : A ⊗[k] 𝔤} (hz) :
    Bialgebra.expValuePoint (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A) z)
        hz ∈ HopfAlgebra.unipotentConePoints k H A ↔ z ∈ nilpotentConePoints k H A := by
  refine ⟨fun h ↦ mem_nilpotentConePoints_iff_homogeneous.mpr fun n hn p hp hpn ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ :=
      exists_mem_classFunctions_convPow_tangentPolynomial_apply_eq hH hp hpn
    rw [lift_convPow_tangentPolynomial_apply]
    exact (Bialgebra.forall_pow_expValuePoint_apply_eq_iff hz f).mp (fun m ↦
      HopfAlgebra.mem_unipotentConePoints.mp (HopfAlgebra.pow_mem_unipotentConePoints h m) f hf)
      n hn
  · rw [← nilpotentConeExp_eq_expValuePoint h]
    exact nilpotentConeExp_mem_unipotentConePoints h

/-- **Every point of the unipotent cone is the exponential of a point of the nilpotent cone**, for a
linearly reductive group over a field of characteristic zero. -/
theorem exists_nilpotentConeExp_eq (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    {g : WithConv (H →ₐ[k] A)} (hg : g ∈ HopfAlgebra.unipotentConePoints k H A) :
    ∃ (z : A ⊗[k] 𝔤) (hz : z ∈ nilpotentConePoints k H A), nilpotentConeExp z hz = g := by
  let : Algebra ℚ (A ⊗[k] H) := Algebra.compHom _ (algebraMap ℚ k)
  obtain ⟨d, hd, rfl⟩ := HopfAlgebra.exists_expValuePoint_eq g
    (HopfAlgebra.isUnipotentPoint_of_mem_unipotentConePoints
      hg).exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero
  obtain ⟨z, rfl⟩ :=
    (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A)).surjective d
  have hz := (expValuePoint_mem_unipotentConePoints_iff hH hd).mp hg
  exact ⟨z, hz, nilpotentConeExp_eq_expValuePoint hz⟩

variable (A) in
/-- **The exponential bijection from the nilpotent cone to the unipotent cone.** For a linearly
reductive affine group over a field `k` of characteristic zero, the exponential is a bijection from
the `A`-valued points of the nilpotent cone to the `A`-valued points of the unipotent cone, for
every commutative `k`-algebra `A`. Its inverse is the logarithm. -/
noncomputable def nilpotentConeExpEquiv (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    nilpotentConePoints k H A ≃ HopfAlgebra.unipotentConePoints k H A :=
  Equiv.ofBijective
    (fun z ↦ ⟨nilpotentConeExp z.val z.property,
      nilpotentConeExp_mem_unipotentConePoints z.property⟩)
    ⟨fun z z' h ↦ Subtype.ext
      ((nilpotentConeExp_inj z.property z'.property).mp (congrArg Subtype.val h)), fun g ↦ by
        obtain ⟨z, hz, h⟩ := exists_nilpotentConeExp_eq hH g.property
        exact ⟨⟨z, hz⟩, Subtype.ext h⟩⟩

/-- The exponential bijection is given by the exponential. -/
@[simp]
theorem coe_nilpotentConeExpEquiv_apply (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (z : nilpotentConePoints k H A) :
    (nilpotentConeExpEquiv A hH z : WithConv (H →ₐ[k] A)) = nilpotentConeExp z.val z.property :=
  (rfl)

/-- The exponential of the logarithm of a point `g` of the unipotent cone is `g`. -/
@[simp]
theorem nilpotentConeExp_nilpotentConeExpEquiv_symm
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (g : HopfAlgebra.unipotentConePoints k H A) :
    nilpotentConeExp _ ((nilpotentConeExpEquiv A hH).symm g).property = g := by
  rw [← coe_nilpotentConeExpEquiv_apply hH, Equiv.apply_symm_apply]

/-- The logarithm of the exponential of a point `z` of the nilpotent cone is `z`. -/
@[simp]
theorem nilpotentConeExpEquiv_symm_nilpotentConeExp
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) {z : A ⊗[k] 𝔤}
    (hz : z ∈ nilpotentConePoints k H A) :
    (nilpotentConeExpEquiv A hH).symm
        ⟨nilpotentConeExp z hz, nilpotentConeExp_mem_unipotentConePoints hz⟩ = ⟨z, hz⟩ :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext (coe_nilpotentConeExpEquiv_apply hH ⟨z, hz⟩).symm)

variable (A) in
/-- The logarithm of the identity is the origin: `log 1 = 0`. -/
@[simp]
theorem nilpotentConeExpEquiv_symm_one (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    (nilpotentConeExpEquiv A hH).symm ⟨1, HopfAlgebra.one_mem_unipotentConePoints k H A⟩ =
      ⟨0, zero_mem_nilpotentConePoints k H A⟩ :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext (by simp))

/-- **The logarithm of a power** of a point `g` of the unipotent cone: `log (g ^ n) = n • log g`. -/
@[simp]
theorem nilpotentConeExpEquiv_symm_pow (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (g : HopfAlgebra.unipotentConePoints k H A) (n : ℕ) :
    (nilpotentConeExpEquiv A hH).symm
        ⟨g.val ^ n, HopfAlgebra.pow_mem_unipotentConePoints g.property n⟩ =
      ⟨n • ((nilpotentConeExpEquiv A hH).symm g).val,
        nsmul_mem_nilpotentConePoints n (Subtype.property _)⟩ :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext (by simp [nilpotentConeExp_nsmul (Subtype.property _)]))

/-- **The logarithm of the inverse** of a point `g` of the unipotent cone: `log g⁻¹ = -log g`. -/
@[simp]
theorem nilpotentConeExpEquiv_symm_inv (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (g : HopfAlgebra.unipotentConePoints k H A) :
    (nilpotentConeExpEquiv A hH).symm
        ⟨g.val⁻¹, HopfAlgebra.inv_mem_unipotentConePoints_iff.mpr g.property⟩ =
      ⟨-((nilpotentConeExpEquiv A hH).symm g).val,
        neg_mem_nilpotentConePoints_iff.mpr (Subtype.property _)⟩ :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext (by simp))

/-- **The logarithm on the unipotent cone is natural in the group.** Let `f : G → G'` be a
homomorphism of linearly reductive groups, for instance a closed embedding in `GL_n`. For a point
`g` of the unipotent cone of `G`, the differential of `f` sends `log g` to `log (f g)`. -/
@[simp]
theorem baseChange_dualCotangentMap_nilpotentConeExpEquiv_symm {K : Type u} [CommRing K]
    [HopfAlgebra k K] [Module.Finite k (Bialgebra.CotangentSpace k K)]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (hK : Coalgebra.IsLinearlyReductive.{u, u, u} k K) (f : K →ₐc[k] H)
    (g : HopfAlgebra.unipotentConePoints k H A) :
    (Derivation.dualCotangentMap f).baseChange A ((nilpotentConeExpEquiv A hH).symm g) =
      (nilpotentConeExpEquiv A hK).symm
        ⟨BialgHom.mapDomain f g, f.mapDomain_mem_unipotentConePoints g.property⟩ := by
  refine (nilpotentConeExp_inj (f.baseChange_dualCotangentMap_mem_nilpotentConePoints
    ((nilpotentConeExpEquiv A hH).symm g).property) (Subtype.property _)).mp ?_
  rw [← f.mapDomain_nilpotentConeExp (Subtype.property _),
    nilpotentConeExp_nilpotentConeExpEquiv_symm, nilpotentConeExp_nilpotentConeExpEquiv_symm]

/-- **The logarithm on the unipotent cone is natural in the coefficient algebra**:
`φ (log g) = log (φ g)`. -/
@[simp]
theorem _root_.AlgHom.rTensor_nilpotentConeExpEquiv_symm {B : Type*} [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (g : HopfAlgebra.unipotentConePoints k H A) :
    φ.toLinearMap.rTensor 𝔤 ((nilpotentConeExpEquiv A hH).symm g).val =
      (nilpotentConeExpEquiv B hH).symm
        ⟨AlgHom.mapValue φ g, φ.mapValue_mem_unipotentConePoints g.property⟩ := by
  refine (nilpotentConeExp_inj (φ.rTensor_mem_nilpotentConePoints (Subtype.property _))
    (Subtype.property _)).mp ?_
  rw [← φ.mapValue_nilpotentConeExp (Subtype.property _),
    nilpotentConeExp_nilpotentConeExpEquiv_symm, nilpotentConeExp_nilpotentConeExpEquiv_symm]

/-- **The logarithm on the unipotent cone is equivariant for the adjoint action**:
`Ad x (log g) = log (x * g * x⁻¹)`. -/
@[simp]
theorem endOfPoint_nilpotentConeExpEquiv_symm (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (x : WithConv (H →ₐ[k] A)) (g : HopfAlgebra.unipotentConePoints k H A) :
    Comodule.endOfPoint 𝔤 x.ofConv ((nilpotentConeExpEquiv A hH).symm g).val =
      (nilpotentConeExpEquiv A hH).symm
        ⟨x * g * x⁻¹, HopfAlgebra.mul_mul_inv_mem_unipotentConePoints_iff.mpr g.property⟩ := by
  refine (nilpotentConeExp_inj ((AlgHom.endOfPoint_mem_nilpotentConePoints_iff _).mpr
    (Subtype.property _)) (Subtype.property _)).mp ?_
  rw [nilpotentConeExp_endOfPoint (Subtype.property _),
    nilpotentConeExp_nilpotentConeExpEquiv_symm, nilpotentConeExp_nilpotentConeExpEquiv_symm]

section CoordinateRing

/-- The specialization of the exponential of the universal point of the nilpotent cone at a point
`z` is the exponential of `z`. -/
private theorem nilpotentConePointsAlgHomEquiv_comp_exp_generic
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) (z : nilpotentConePoints k H A) :
    (nilpotentConePointsAlgHomEquiv k H A z).comp
        (HopfAlgebra.unipotentConePointsAlgHomEquiv k H _
          (nilpotentConeExpEquiv _ hH (genericNilpotentConePoint k H))) =
      HopfAlgebra.unipotentConePointsAlgHomEquiv k H A (nilpotentConeExpEquiv A hH z) := by
  have h : toConv ((nilpotentConePointsAlgHomEquiv k H A z).comp
      (nilpotentConeExpEquiv _ hH (genericNilpotentConePoint k H)).val.ofConv) =
        (nilpotentConeExpEquiv A hH z).val := by
    simp only [← AlgHom.mapValue_apply, coe_nilpotentConeExpEquiv_apply,
      AlgHom.mapValue_nilpotentConeExp, rTensor_genericNilpotentConePoint]
  rw [← HopfAlgebra.unipotentConePointsAlgHomEquiv_toConv_comp _ _ (h ▸ Subtype.property _)]
  exact congrArg _ (Subtype.ext h)

/-- The specialization of the logarithm of the universal point of the unipotent cone at a point `g`
is the logarithm of `g`. -/
private theorem unipotentConePointsAlgHomEquiv_comp_log_generic
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (g : HopfAlgebra.unipotentConePoints k H A) :
    (HopfAlgebra.unipotentConePointsAlgHomEquiv k H A g).comp
        (nilpotentConePointsAlgHomEquiv k H _
          ((nilpotentConeExpEquiv _ hH).symm (HopfAlgebra.genericUnipotentConePoint k H))) =
      nilpotentConePointsAlgHomEquiv k H A ((nilpotentConeExpEquiv A hH).symm g) := by
  rw [← nilpotentConePointsAlgHomEquiv_rTensor]
  refine congrArg _ (Subtype.ext ?_)
  simp only [AlgHom.rTensor_nilpotentConeExpEquiv_symm,
    HopfAlgebra.mapValue_genericUnipotentConePoint]

/-- **The unipotent cone and the nilpotent cone have isomorphic coordinate rings.** For a linearly
reductive affine group `G` over a field of characteristic zero, this isomorphism is the pullback of
functions along the exponential
(`TauCeti.nilpotentConePointsAlgHomEquiv_unipotentConeCoordinateAlgEquiv_mk`), and its inverse is
the pullback along the logarithm. The two rings are the quotients of `O(G)` and `O(𝔤)` by the ideals
of the cones, not by the radicals of the ideals. -/
noncomputable def unipotentConeCoordinateAlgEquiv
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    (H ⧸ HopfAlgebra.unipotentConeIdeal k H) ≃ₐ[k] (P ⧸ nilpotentConeIdeal k H) :=
  AlgEquiv.ofAlgHom
    (HopfAlgebra.unipotentConePointsAlgHomEquiv k H _
      (nilpotentConeExpEquiv _ hH (genericNilpotentConePoint k H)))
    (nilpotentConePointsAlgHomEquiv k H _
      ((nilpotentConeExpEquiv _ hH).symm (HopfAlgebra.genericUnipotentConePoint k H)))
    (by rw [unipotentConePointsAlgHomEquiv_comp_log_generic, Equiv.symm_apply_apply,
      nilpotentConePointsAlgHomEquiv_genericNilpotentConePoint])
    (by rw [nilpotentConePointsAlgHomEquiv_comp_exp_generic, Equiv.apply_symm_apply,
      HopfAlgebra.unipotentConePointsAlgHomEquiv_genericUnipotentConePoint])

/-- The isomorphism of coordinate rings sends the class of a function `h` on the group to the value
of `h` at the exponential of the universal point of the nilpotent cone. -/
theorem unipotentConeCoordinateAlgEquiv_mk (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (h : H) :
    unipotentConeCoordinateAlgEquiv hH (Ideal.Quotient.mk _ h) =
      (nilpotentConeExp _ (genericNilpotentConePoint k H).property).ofConv h := by
  rw [unipotentConeCoordinateAlgEquiv, AlgEquiv.ofAlgHom_apply,
    HopfAlgebra.unipotentConePointsAlgHomEquiv_mk, coe_nilpotentConeExpEquiv_apply]

/-- The inverse isomorphism of coordinate rings sends the class of a polynomial `p` on the Lie
algebra to the value of `p` at the logarithm of the universal point of the unipotent cone. -/
theorem unipotentConeCoordinateAlgEquiv_symm_mk
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) (p : P) :
    (unipotentConeCoordinateAlgEquiv hH).symm (Ideal.Quotient.mk _ p) =
      SymmetricAlgebra.lift ((Module.Dual.baseChange _).flip
        ((nilpotentConeExpEquiv _ hH).symm (HopfAlgebra.genericUnipotentConePoint k H)).val) p := by
  rw [unipotentConeCoordinateAlgEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply,
    nilpotentConePointsAlgHomEquiv_mk]

/-- **The isomorphism of coordinate rings is the pullback along the exponential**: the value of the
image of a function `h` on the group at a point `z` of the nilpotent cone is `h (exp z)`. -/
@[simp]
theorem nilpotentConePointsAlgHomEquiv_unipotentConeCoordinateAlgEquiv_mk
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) (z : nilpotentConePoints k H A) (h : H) :
    nilpotentConePointsAlgHomEquiv k H A z
        (unipotentConeCoordinateAlgEquiv hH (Ideal.Quotient.mk _ h)) =
      (nilpotentConeExp z.val z.property).ofConv h := by
  rw [unipotentConeCoordinateAlgEquiv, AlgEquiv.ofAlgHom_apply, ← AlgHom.comp_apply,
    nilpotentConePointsAlgHomEquiv_comp_exp_generic, HopfAlgebra.unipotentConePointsAlgHomEquiv_mk,
    coe_nilpotentConeExpEquiv_apply]

/-- **The inverse isomorphism of coordinate rings is the pullback along the logarithm**: the value
of the image of a polynomial `p` on the Lie algebra at a point `g` of the unipotent cone is
`p (log g)`. -/
@[simp]
theorem unipotentConePointsAlgHomEquiv_unipotentConeCoordinateAlgEquiv_symm_mk
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (g : HopfAlgebra.unipotentConePoints k H A) (p : P) :
    HopfAlgebra.unipotentConePointsAlgHomEquiv k H A g
        ((unipotentConeCoordinateAlgEquiv hH).symm (Ideal.Quotient.mk _ p)) =
      SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip
        ((nilpotentConeExpEquiv A hH).symm g).val) p := by
  rw [unipotentConeCoordinateAlgEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply,
    ← AlgHom.comp_apply, unipotentConePointsAlgHomEquiv_comp_log_generic,
    nilpotentConePointsAlgHomEquiv_mk]

end CoordinateRing

end TauCeti
