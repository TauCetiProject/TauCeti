/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Cone
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Exponential
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.TangentPolynomial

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

The bijection is equivariant for the adjoint action (`TauCeti.nilpotentConeExp_endOfPoint`) and
natural in `A` and in `G`. In particular, for a closed embedding `G → GL_n` the logarithm on the
unipotent cone of `G` is the restriction of the logarithm on the unipotent cone of `GL_n`.

## Main declarations

* `TauCeti.nilpotentConeExp_mem_unipotentConePoints`: the exponential maps the nilpotent cone of an
  affine group to its unipotent cone.
* `TauCeti.expValuePoint_mem_unipotentConePoints_iff`: for a linearly reductive group, only the
  points of the nilpotent cone have their exponential in the unipotent cone.
* `TauCeti.nilpotentConeExpEquiv`: the exponential as a bijection on points.
* `TauCeti.baseChange_dualCotangentMap_nilpotentConeExpEquiv_symm`: the logarithm is natural in the
  group.
* `TauCeti.unipotentConeCoordinateAlgEquiv`: the isomorphism of coordinate rings.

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
  [Module.Finite k (Bialgebra.CotangentSpace k H)] {A : Type*} [CommRing A] [Algebra k A]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)
local notation "P" => SymmetricAlgebra k (Module.Dual k 𝔤)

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
    (HopfAlgebra.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_mem_unipotentConePoints
      hg)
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

/-- **The logarithm on the unipotent cone is natural in the group.** Let `f : G → G'` be a
homomorphism of linearly reductive groups, for instance a closed embedding in `GL_n`. For a point
`g` of the unipotent cone of `G`, the differential of `f` sends `log g` to `log (f g)`. -/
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

section CoordinateRing

variable (k H) in
/-- The universal point of the nilpotent cone, with values in its coordinate ring. -/
private noncomputable def genericNilpotentConePoint : (P ⧸ nilpotentConeIdeal k H) ⊗[k] 𝔤 :=
  LinearMap.tensorComponentEquiv.symm
    ((Ideal.Quotient.mkₐ k (nilpotentConeIdeal k H)).toLinearMap ∘ₗ
      SymmetricAlgebra.ι k (Module.Dual k 𝔤))

omit [CharZero k] in
private theorem lift_genericNilpotentConePoint :
    SymmetricAlgebra.lift ((Module.Dual.baseChange (P ⧸ nilpotentConeIdeal k H)).flip
      (genericNilpotentConePoint k H)) = Ideal.Quotient.mkₐ k (nilpotentConeIdeal k H) := by
  rw [← LinearMap.tensorComponentEquiv_eq_flip_baseChange, genericNilpotentConePoint,
    LinearEquiv.apply_symm_apply]
  exact SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by simp)

omit [CharZero k] in
private theorem genericNilpotentConePoint_mem :
    genericNilpotentConePoint k H ∈ nilpotentConePoints k H (P ⧸ nilpotentConeIdeal k H) := by
  rw [mem_nilpotentConePoints_iff_le_ker, lift_genericNilpotentConePoint]
  exact (Ideal.Quotient.mkₐ_ker k (nilpotentConeIdeal k H)).ge

omit [CharZero k] in
/-- A vector of `A ⊗ 𝔤` is determined by the evaluation of polynomials at it. -/
private theorem eq_of_lift_flip_baseChange_eq {z z' : A ⊗[k] 𝔤}
    (h : SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z) =
      SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z')) : z = z' :=
  Module.Dual.eq_of_baseChange_eq fun φ ↦ by
    simpa using DFunLike.congr_fun h (SymmetricAlgebra.ι k _ φ)

omit [CharZero k] in
/-- The universal point of the nilpotent cone specializes to every point. -/
private theorem rTensor_genericNilpotentConePoint {z : A ⊗[k] 𝔤}
    (φ : (P ⧸ nilpotentConeIdeal k H) →ₐ[k] A)
    (hφ : φ.comp (Ideal.Quotient.mkₐ k (nilpotentConeIdeal k H)) =
      SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z)) :
    φ.toLinearMap.rTensor 𝔤 (genericNilpotentConePoint k H) = z :=
  eq_of_lift_flip_baseChange_eq (by
    rw [φ.lift_flip_baseChange_rTensor, lift_genericNilpotentConePoint, hφ])

variable (k H) in
/-- The universal point of the unipotent cone, with values in its coordinate ring. -/
private noncomputable def genericUnipotentConePoint :
    HopfAlgebra.unipotentConePoints k H (H ⧸ HopfAlgebra.unipotentConeIdeal k H) :=
  ⟨toConv (Ideal.Quotient.mkₐ k _), HopfAlgebra.mem_unipotentConePoints_iff_le_ker.mpr
    (Ideal.Quotient.mkₐ_ker k _).ge⟩

variable (k H) in
/-- The pullback of functions along the exponential. -/
private noncomputable def expCoordinateHom :
    (H ⧸ HopfAlgebra.unipotentConeIdeal k H) →ₐ[k] (P ⧸ nilpotentConeIdeal k H) :=
  Ideal.Quotient.liftₐ _ (nilpotentConeExp _ genericNilpotentConePoint_mem).ofConv
    fun _ h ↦ HopfAlgebra.mem_unipotentConePoints_iff_le_ker.mp
      (nilpotentConeExp_mem_unipotentConePoints genericNilpotentConePoint_mem) h

variable (k H) in
private theorem expCoordinateHom_comp_mkₐ :
    (expCoordinateHom k H).comp (Ideal.Quotient.mkₐ k _) =
      (nilpotentConeExp _ genericNilpotentConePoint_mem).ofConv :=
  Ideal.Quotient.liftₐ_comp _ _ _

/-- The pullback of functions along the logarithm. -/
private noncomputable def logCoordinateHom (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    (P ⧸ nilpotentConeIdeal k H) →ₐ[k] (H ⧸ HopfAlgebra.unipotentConeIdeal k H) :=
  Ideal.Quotient.liftₐ _ (SymmetricAlgebra.lift ((Module.Dual.baseChange _).flip
      ((nilpotentConeExpEquiv _ hH).symm (genericUnipotentConePoint k H)).val))
    fun _ h ↦ mem_nilpotentConePoints_iff_le_ker.mp (Subtype.property _) h

private theorem logCoordinateHom_comp_mkₐ (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    (logCoordinateHom hH).comp (Ideal.Quotient.mkₐ k _) =
      SymmetricAlgebra.lift ((Module.Dual.baseChange _).flip
        ((nilpotentConeExpEquiv _ hH).symm (genericUnipotentConePoint k H)).val) :=
  Ideal.Quotient.liftₐ_comp _ _ _

/-- The value of the pullback along the exponential, composed with evaluation at `z`. -/
private theorem comp_expCoordinateHom_comp_mkₐ {z : A ⊗[k] 𝔤} (hz : z ∈ nilpotentConePoints k H A)
    (χ : (P ⧸ nilpotentConeIdeal k H) →ₐ[k] A)
    (hχ : χ.comp (Ideal.Quotient.mkₐ k (nilpotentConeIdeal k H)) =
      SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z)) :
    (χ.comp (expCoordinateHom k H)).comp (Ideal.Quotient.mkₐ k _) =
      (nilpotentConeExp z hz).ofConv := by
  obtain rfl := rTensor_genericNilpotentConePoint χ hχ
  rw [← AlgHom.mapValue_nilpotentConeExp χ genericNilpotentConePoint_mem, AlgHom.comp_assoc,
    expCoordinateHom_comp_mkₐ, AlgHom.mapValue_apply, ofConv_toConv]

private theorem expCoordinateHom_comp_logCoordinateHom
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    (expCoordinateHom k H).comp (logCoordinateHom hH) = AlgHom.id k _ := by
  refine Ideal.Quotient.algHom_ext _ ?_
  have hz := ((nilpotentConeExpEquiv _ hH).symm (genericUnipotentConePoint k H)).property
  have h : (expCoordinateHom k H).toLinearMap.rTensor 𝔤
      ((nilpotentConeExpEquiv _ hH).symm (genericUnipotentConePoint k H)).val =
        genericNilpotentConePoint k H := by
    refine (nilpotentConeExp_inj ((expCoordinateHom k H).rTensor_mem_nilpotentConePoints hz)
      genericNilpotentConePoint_mem).mp ?_
    rw [← AlgHom.mapValue_nilpotentConeExp _ hz, nilpotentConeExp_nilpotentConeExpEquiv_symm,
      AlgHom.mapValue_apply, genericUnipotentConePoint, ofConv_toConv, expCoordinateHom_comp_mkₐ,
      toConv_ofConv]
  rw [AlgHom.comp_assoc, logCoordinateHom_comp_mkₐ, ← AlgHom.lift_flip_baseChange_rTensor, h,
    lift_genericNilpotentConePoint, AlgHom.id_comp]

private theorem logCoordinateHom_comp_expCoordinateHom
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    (logCoordinateHom hH).comp (expCoordinateHom k H) = AlgHom.id k _ := by
  refine Ideal.Quotient.algHom_ext _ ?_
  rw [comp_expCoordinateHom_comp_mkₐ (Subtype.property _) _ (logCoordinateHom_comp_mkₐ hH),
    nilpotentConeExp_nilpotentConeExpEquiv_symm, genericUnipotentConePoint, ofConv_toConv,
    AlgHom.id_comp]

/-- **The unipotent cone and the nilpotent cone have isomorphic coordinate rings.** For a linearly
reductive affine group `G` over a field of characteristic zero, this isomorphism is the pullback of
functions along the exponential, `TauCeti.lift_unipotentConeCoordinateAlgEquiv_mk`. The two rings
are the quotients of `O(G)` and `O(𝔤)` by the ideals of the cones, not by the radicals of the
ideals. -/
noncomputable def unipotentConeCoordinateAlgEquiv
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    (H ⧸ HopfAlgebra.unipotentConeIdeal k H) ≃ₐ[k] (P ⧸ nilpotentConeIdeal k H) :=
  AlgEquiv.ofAlgHom (expCoordinateHom k H) (logCoordinateHom hH)
    (expCoordinateHom_comp_logCoordinateHom hH) (logCoordinateHom_comp_expCoordinateHom hH)

/-- **The isomorphism of coordinate rings is the pullback along the exponential**: the value of the
image of a function `h` on the group at a point `z` of the nilpotent cone is `h (exp z)`. -/
theorem lift_unipotentConeCoordinateAlgEquiv_mk (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    {z : A ⊗[k] 𝔤} (hz : z ∈ nilpotentConePoints k H A) (h : H) :
    Ideal.Quotient.liftₐ (nilpotentConeIdeal k H)
        (SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z))
        (fun _ h ↦ mem_nilpotentConePoints_iff_le_ker.mp hz h)
        (unipotentConeCoordinateAlgEquiv hH (Ideal.Quotient.mk _ h)) =
      (nilpotentConeExp z hz).ofConv h :=
  DFunLike.congr_fun (comp_expCoordinateHom_comp_mkₐ hz (Ideal.Quotient.liftₐ _ _
    fun _ hp ↦ RingHom.mem_ker.mp (mem_nilpotentConePoints_iff_le_ker.mp hz hp))
    (Ideal.Quotient.liftₐ_comp _ _ _)) h

end CoordinateRing

end TauCeti
