/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Points
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Negative
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Sheaf
import TauCeti.Algebra.TrivSqZeroExt.Basic

/-!
# Tangent spaces of the loop Grassmannian

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`, and let
`Gr_G` be its loop Grassmannian, the fpqc quotient `LG/L⁺G`. A tangent vector `x` of `G` with values
in `R⸨t⸩` deforms a point `z` of `Gr_G(R)` to the point `(1 + ε x) z` over the dual numbers `R[ε]`.
This file computes the tangent space of `Gr_G` at the class of a loop `g`, the set of points over
`R[ε]` that reduce to this class. Each of them is the deformation by a unique tangent vector in
`Ad(g) Lie(G)(t⁻¹R[t⁻¹])`, the Lie algebra of `g L⁻⁻G g⁻¹`. This holds for every `G`, smooth or not.

A point of the sheaf `Gr_G` over `R[ε]` is only locally the class of a loop. The proof finds loops
in `L⁻⁻G` locally and glues them, since `L⁻⁻G → Gr_G` is injective. It gives, more generally, that a
point of `Gr_G(R)` that is the base point modulo an ideal of square zero is the class of a strictly
negative loop over `R` itself.

## Main definitions

* `TauCeti.HopfAlgebra.loopGrassmannianDeformation z x`: the deformation `(1 + ε x) z`.
* `TauCeti.HopfAlgebra.loopGrassmannianTangentEquiv g`: the tangent space at the class of `g`.

## Main results

* `TauCeti.HopfAlgebra.injOn_loopGrassmannianClass_negativeLoopSubgroup`: `L⁻⁻G → Gr_G` is
  injective.
* `TauCeti.HopfAlgebra.exists_mem_negativeLoopSubgroup_loopGrassmannianClass_eq`: strictly
  negative loops lift the base point along extensions by ideals of square zero.
* `TauCeti.HopfAlgebra.smul_loopGrassmannianDeformation`: translation by a loop acts on
  deformations by the adjoint action.
* `TauCeti.HopfAlgebra.exists_loopGrassmannianDeformation_loopGrassmannianClass_eq`: every point
  over `R[ε]` that reduces to the class of a loop is a deformation of it.
* `TauCeti.HopfAlgebra.loopGrassmannianDeformation_loopGrassmannianClass_eq_iff`: two tangent
  vectors give the same deformation of the class of `g` exactly when they differ by an element of
  `Ad(g) Lie(G)(R⟦t⟧)`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §2.3, in
  particular Lemma 2.3.5, for `L⁻⁻G` and the open cell `L⁻⁻G → Gr_G`.
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.1.7, for the chart `t^λ L⁻⁻G t^(-λ) → Gr_G` and
  the tangent space at `t^λ`, and §4.2, for its use for Schubert varieties.
-/

public section

open CategoryTheory Opposite WithConv TrivSqZeroExt
open scoped LaurentSeries DualNumber

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

open TauCeti.CategoryTheory

universe u v

noncomputable section

section Lifting

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [_root_.HopfAlgebra k H]

/-- **`L⁻⁻G → Gr_G` is injective**: strictly negative loops over `R` with the same class in
`Gr_G(R)` are equal. -/
theorem injOn_loopGrassmannianClass_negativeLoopSubgroup (R : Type u) [CommRing R] [Algebra k R] :
    Set.InjOn loopGrassmannianClass (SetLike.coe (negativeLoopSubgroup k H R)) := fun _ hg _ hg' h ↦
  (inv_mul_mem_range_positiveLoopToLoop_iff_of_mem_negativeLoopSubgroup
    (R := CommAlgCat.of k R) hg hg').1
      (mem_range_positiveLoopToLoop_app_iff.2 (loopGrassmannianClass_eq_iff.1 h))

/-- Let `y` be a point over `R` that is the base point modulo an ideal `I` of square zero. If the
image of `y` over `S` is the class of a loop, then it is the class of a strictly negative loop. -/
private theorem exists_mem_negativeLoopSubgroup_loopGrassmannianClass_eq_loopGrassmannianMapValue
    {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {I : Ideal R}
    (hI : I * I = ⊥) {y : LoopGrassmannianPoints k H R}
    (hy : loopGrassmannianMapValue (Ideal.Quotient.mkₐ k I) y =
      loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k (R ⧸ I)))))
    (f : R →ₐ[k] S) {h : WithConv (H →ₐ[k] S⸨X⸩)}
    (hh : loopGrassmannianClass h = loopGrassmannianMapValue f y) :
    ∃ g ∈ negativeLoopSubgroup k H S,
      loopGrassmannianClass g = loopGrassmannianMapValue f y := by
  let J : Ideal S := I.map (f : R →+* S)
  have hJ : J * J = ⊥ := by rw [← Ideal.map_mul, hI, Ideal.map_bot]
  have hh' : loopGrassmannianMapValue (Ideal.Quotient.mkₐ k J) (loopGrassmannianClass h) =
      loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k (S ⧸ J)))) := by
    rw [hh, loopGrassmannianMapValue_loopGrassmannianMapValue,
      ← Ideal.quotient_map_comp_mkₐ J f Ideal.le_comap_map,
      ← loopGrassmannianMapValue_loopGrassmannianMapValue, hy, loopGrassmannianMapValue_basePoint]
  rw [loopGrassmannianMapValue_loopGrassmannianClass, loopGrassmannianClass_eq_basePoint_iff] at hh'
  obtain ⟨g, hg, hgh⟩ := exists_mem_negativeLoopSubgroup_inv_mul_mem_range
    (R := CommAlgCat.of k S) hJ hh'
  exact ⟨g, hg, (loopGrassmannianClass_eq_iff.2
    (mem_range_positiveLoopToLoop_app_iff.1 hgh)).trans hh⟩

/-- **Strictly negative loops lift the base point along square-zero extensions.** Let `I` be an
ideal of `R` of square zero. A point of `Gr_G(R)` that is the base point modulo `I` is the class of
a strictly negative loop over `R`, which is unique by
`injOn_loopGrassmannianClass_negativeLoopSubgroup`. No covering of `R` is needed. -/
theorem exists_mem_negativeLoopSubgroup_loopGrassmannianClass_eq {R : Type u} [CommRing R]
    [Algebra k R] {I : Ideal R} (hI : I * I = ⊥) (y : LoopGrassmannianPoints k H R)
    (hy : loopGrassmannianMapValue (Ideal.Quotient.mkₐ k I) y =
      loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k (R ⧸ I))))) :
    ∃ g ∈ negativeLoopSubgroup k H R, loopGrassmannianClass g = y := by
  -- The point `y` is locally the class of a loop, hence of a strictly negative loop.
  let S : Sieve (op (CommAlgCat.of k R)) := Presheaf.imageSieve (loopGrassmannianProjection k H) y
  have hS : S ∈ CommAlgCat.fpqcTopology k (op (CommAlgCat.of k R)) :=
    Presheaf.imageSieve_mem (CommAlgCat.fpqcTopology k) (loopGrassmannianProjection k H) y
  have hloc ⦃Y : (CommAlgCat.{u} k)ᵒᵖ⦄ (f : Y ⟶ op (CommAlgCat.of k R)) (hf : S f) :
      ∃ g ∈ negativeLoopSubgroup k H Y.unop, loopGrassmannianClass g =
        loopGrassmannianMapValue f.unop.hom y := by
    -- Here `h` is an element of `(loopGroup k H).obj Y.unop`, which is `WithConv (H →ₐ[k] Y⸨X⸩)`
    -- only after unfolding.
    obtain ⟨⟨h⟩, hh⟩ := hf
    exact exists_mem_negativeLoopSubgroup_loopGrassmannianClass_eq_loopGrassmannianMapValue hI hy
      f.unop.hom ((loopGrassmannianClass_def h).trans
        (hh.trans (loopGrassmannianMapValue_def _ y).symm))
  choose x' hx hxy using hloc
  -- The family `x'` of loops `H → Y⸨t⸩` is a family of sections of `loopGroup k H`: the group
  -- `(loopGroup k H).obj Y` is `WithConv (H →ₐ[k] Y⸨X⸩)` only after unfolding.
  let x : Presieve.FamilyOfElements
    ((unopUnop (CommAlgCat.{u} k) ⋙ loopGroup k H) ⋙ forget GrpCat) S.arrows := x'
  -- By uniqueness these loops agree on overlaps, so they come from a loop over `R`.
  have hcompat : x.SieveCompatible := by
    intro Y Z f e hf
    -- The restriction of `x' f hf` along `e` is its image under `AlgHom.mapValue`, again after
    -- unfolding `loopGroup`.
    refine injOn_loopGrassmannianClass_negativeLoopSubgroup Z.unop (hx _ _)
      (negativeLoopSubgroup_le_comap_mapValue e.unop.hom (hx f hf)) ?_
    refine (hxy _ _).trans (Eq.trans ?_
      (loopGrassmannianMapValue_loopGrassmannianClass e.unop.hom (x' f hf)))
    rw [hxy f hf, loopGrassmannianMapValue_loopGrassmannianMapValue, unop_comp, CommAlgCat.hom_comp]
  obtain ⟨g, hg, -⟩ := (isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_loopGroup_fpqcTopology k H)
    S hS x ((Presieve.compatible_iff_sieveCompatible x).2 hcompat)
  -- Below, the restriction of `g` along `f` in `hg` is the loop `AlgHom.mapValue _ g`, and `x` is
  -- `x'`, only after unfolding `loopGroup`; so `hg` is used in terms, not in `rw`.
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨n, B, f, hff, hSf⟩ := CommAlgCat.mem_fpqcTopology_iff.mp hS
    exact mem_negativeLoopSubgroup_of_forall_mapValue (fun i ↦ (f i).hom)
      (fun r hr ↦ hff.injective ((funext hr).trans (map_zero _).symm)) fun i ↦
        (hg (f i).op (hSf i)).symm ▸ hx (f i).op (hSf i)
  · refine (((isSheaf_iff_isSheaf_of_type _ _).1 (loopGrassmannian k H).property).isSeparated _
      hS).ext fun Y f hf ↦ ?_
    refine ((loopGrassmannianMapValue_def f.unop.hom _).symm.trans
      (loopGrassmannianMapValue_loopGrassmannianClass f.unop.hom g)).trans ?_
    refine Eq.trans ?_ ((hxy f hf).trans (loopGrassmannianMapValue_def f.unop.hom y))
    exact congrArg loopGrassmannianClass (hg f hf)

end Lifting

section Deformation

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R]

/-- **First-order deformations.** The deformation `(1 + ε x) z` over `R[ε]` of a point `z` of
`Gr_G(R)` by a tangent vector `x` of the loop group, a tangent vector of `G` with values in
`R⸨t⸩`. -/
def loopGrassmannianDeformation (z : LoopGrassmannianPoints k H R)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩)) : LoopGrassmannianPoints k H R[ε] :=
  (derivationMulEquivLoopTangentKer k H R (.ofAdd x)).val •
    loopGrassmannianMapValue (inlAlgHom k R R) z

variable (z : LoopGrassmannianPoints k H R) (g : WithConv (H →ₐ[k] R⸨X⸩))
  (x y : Derivation k H (Bialgebra.CounitAlgebra k H R⸨X⸩))

/-- The deformation of `z` by `x` is the translate by the loop `1 + ε x` of `z`, regarded as a point
over `R[ε]`. -/
theorem loopGrassmannianDeformation_def : loopGrassmannianDeformation z x =
    (derivationMulEquivLoopTangentKer k H R (.ofAdd x)).val •
      loopGrassmannianMapValue (inlAlgHom k R R) z :=
  (rfl)

/-- The deformation by `0` is the constant deformation. -/
@[simp]
theorem loopGrassmannianDeformation_zero :
    loopGrassmannianDeformation z 0 = loopGrassmannianMapValue (inlAlgHom k R R) z := by
  rw [loopGrassmannianDeformation_def, ofAdd_zero, map_one, OneMemClass.coe_one, one_smul]

/-- The loop `1 + ε x` acts on deformations by adding `x`. -/
theorem derivationMulEquivLoopTangentKer_smul_loopGrassmannianDeformation :
    (derivationMulEquivLoopTangentKer k H R (.ofAdd x)).val • loopGrassmannianDeformation z y =
      loopGrassmannianDeformation z (x + y) := by
  rw [loopGrassmannianDeformation_def, loopGrassmannianDeformation_def, ofAdd_add, map_mul,
    Subgroup.coe_mul]
  -- `exact`, not `rw`: the two instances on the loops over `R[ε]` that occur here agree only after
  -- unfolding.
  exact (mul_smul _ _ _).symm

/-- The deformation of the class of a loop `g` is the class of `(1 + ε x) g`. -/
theorem loopGrassmannianDeformation_loopGrassmannianClass :
    loopGrassmannianDeformation (loopGrassmannianClass g) x =
      loopGrassmannianClass ((derivationMulEquivLoopTangentKer k H R (.ofAdd x)).val *
        AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R)) g) := by
  rw [loopGrassmannianDeformation_def, loopGrassmannianMapValue_loopGrassmannianClass,
    smul_loopGrassmannianClass]

/-- The deformation of the base point is the class of the loop `1 + ε x`. -/
theorem loopGrassmannianDeformation_basePoint :
    loopGrassmannianDeformation (loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k R)))) x =
      loopGrassmannianClass (derivationMulEquivLoopTangentKer k H R (.ofAdd x)).val := by
  rw [← loopGrassmannianClass_one, loopGrassmannianDeformation_loopGrassmannianClass, map_one]
  -- `exact`, not `rw`: the two instances on the loops over `R[ε]` that occur here agree only after
  -- unfolding.
  exact congrArg _ (mul_one (M := WithConv (H →ₐ[k] R[ε]⸨X⸩)) _)

/-- A deformation of `z` reduces to `z` modulo `ε`. -/
@[simp]
theorem loopGrassmannianMapValue_fstHom_loopGrassmannianDeformation :
    loopGrassmannianMapValue (fstHom k R R) (loopGrassmannianDeformation z x) = z := by
  rw [loopGrassmannianDeformation_def, loopGrassmannianMapValue_smul,
    mem_loopTangentKer_iff.1 (derivationMulEquivLoopTangentKer k H R (.ofAdd x)).property,
    loopGrassmannianMapValue_loopGrassmannianMapValue, fstHom_comp_inlAlgHom,
    loopGrassmannianMapValue_id, one_smul]

/-- Deformations are natural in the coefficients. -/
theorem loopGrassmannianMapValue_dualNumberMap_loopGrassmannianDeformation {S : Type u} [CommRing S]
    [Algebra k S] (f : R →ₐ[k] S) :
    loopGrassmannianMapValue f.dualNumberMap (loopGrassmannianDeformation z x) =
      loopGrassmannianDeformation (loopGrassmannianMapValue f z)
        (Derivation.mapValue (HahnSeries.mapAlgHom f) x) := by
  rw [loopGrassmannianDeformation_def, loopGrassmannianDeformation_def,
    loopGrassmannianMapValue_smul, loopGrassmannianMapValue_loopGrassmannianMapValue,
    loopGrassmannianMapValue_loopGrassmannianMapValue, AlgHom.dualNumberMap_comp_inlAlgHom,
    mapValue_mapAlgHom_dualNumberMap_derivationMulEquivLoopTangentKer, toAdd_ofAdd]

/-- **Translation acts on deformations by the adjoint action**: `g ((1 + ε x) z)` is
`(1 + ε Ad(g) x) (g z)`, for a loop `g` over `R`. -/
theorem smul_loopGrassmannianDeformation :
    AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R)) g •
      loopGrassmannianDeformation z x =
    loopGrassmannianDeformation (g • z) (Derivation.adDerivation R⸨X⸩
      ((Bialgebra.CounitAlgebra.pointsMulEquiv k H R⸨X⸩).symm g) x) := by
  rw [loopGrassmannianDeformation_def, loopGrassmannianDeformation_def,
    loopGrassmannianMapValue_smul, ← mul_smul, ← mul_smul,
    mapValue_mapAlgHom_inlAlgHom_mul_derivationMulEquivLoopTangentKer]

/-- Translation by `g` sends the deformation of the base point by `x` to the deformation of the
class of `g` by `Ad(g) x`. -/
private theorem smul_loopGrassmannianDeformation_basePoint :
    AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R)) g •
      loopGrassmannianDeformation (loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k R)))) x =
    loopGrassmannianDeformation (loopGrassmannianClass g) (Derivation.adDerivation R⸨X⸩
      ((Bialgebra.CounitAlgebra.pointsMulEquiv k H R⸨X⸩).symm g) x) := by
  rw [smul_loopGrassmannianDeformation, ← loopGrassmannianClass_one, smul_loopGrassmannianClass,
    mul_one]

variable {g x y}

/-- **Equality of deformations.** The deformations of the class of a loop `g` by `x` and by `y` are
equal exactly when `x - y` lies in `Ad(g) Lie(G)(R⟦t⟧)`. -/
theorem loopGrassmannianDeformation_loopGrassmannianClass_eq_iff :
    loopGrassmannianDeformation (loopGrassmannianClass g) x =
        loopGrassmannianDeformation (loopGrassmannianClass g) y ↔
      x - y ∈ Bialgebra.adTangentValuedIn g (LaurentSeries.lattice k R 0) := by
  -- Translate by `g⁻¹` to the base point.
  have hAd := ((Derivation.adRepresentation R⸨X⸩).apply_bijective
    ((Bialgebra.CounitAlgebra.pointsMulEquiv k H R⸨X⸩).symm g)).surjective
  obtain ⟨x, rfl⟩ := hAd x
  obtain ⟨y, rfl⟩ := hAd y
  rw [← map_sub, Derivation.adRepresentation_apply, Derivation.adRepresentation_apply,
    Derivation.adRepresentation_apply, Bialgebra.adDerivation_mem_adTangentValuedIn_iff,
    ← smul_loopGrassmannianDeformation_basePoint, ← smul_loopGrassmannianDeformation_basePoint]
  refine (MulAction.injective
    (AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R)) g)).eq_iff.trans ?_
  rw [eq_comm, loopGrassmannianDeformation_basePoint, loopGrassmannianDeformation_basePoint,
    loopGrassmannianClass_eq_iff, ← Subgroup.coe_inv, ← Subgroup.coe_mul, ← map_inv, ← map_mul,
    ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
  exact mem_range_positiveLoopToLoop_app_iff.symm.trans
    derivationMulEquivLoopTangentKer_mem_range_positiveLoopToLoop_iff

/-- A point of `Gr_G(R[ε])` over the base point is a deformation of it by a tangent vector with
values in `t⁻¹R[t⁻¹]`. -/
private theorem exists_loopGrassmannianDeformation_basePoint_eq
    (y : LoopGrassmannianPoints k H R[ε])
    (hy : loopGrassmannianMapValue (fstHom k R R) y =
      loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k R)))) :
    ∃ x ∈ Bialgebra.tangentValuedIn k H (LaurentSeries.principalPartSubmodule k R 0),
      loopGrassmannianDeformation
        (loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k R)))) x = y := by
  let I : Ideal R[ε] := kerIdeal R R
  have hI : I * I = ⊥ := by rw [← sq, kerIdeal_sq]
  have hmk : Ideal.Quotient.mkₐ k I =
      ((Ideal.Quotient.mkₐ k I).comp (inlAlgHom k R R)).comp (fstHom k R R) := by
    refine AlgHom.ext fun a ↦ Ideal.Quotient.eq.2 ?_
    simp [I, kerIdeal, RingHom.mem_ker]
  obtain ⟨g, hg, rfl⟩ := exists_mem_negativeLoopSubgroup_loopGrassmannianClass_eq hI y <| by
    rw [hmk, ← loopGrassmannianMapValue_loopGrassmannianMapValue, hy,
      loopGrassmannianMapValue_basePoint]
  -- The strictly negative loop `g` is positive modulo `ε`, so it is `1` modulo `ε`.
  have hg' : g ∈ loopTangentKer k H R := by
    rw [loopGrassmannianMapValue_loopGrassmannianClass,
      loopGrassmannianClass_eq_basePoint_iff] at hy
    exact mem_loopTangentKer_iff.2
      (eq_one_of_mem_negativeLoopSubgroup_of_mem_range_positiveLoopToLoop (R := CommAlgCat.of k R)
        (negativeLoopSubgroup_le_comap_mapValue (fstHom k R R) hg) hy)
  obtain ⟨x, hx⟩ := (derivationMulEquivLoopTangentKer k H R).surjective ⟨g, hg'⟩
  have hx' : (derivationMulEquivLoopTangentKer k H R (.ofAdd x.toAdd)).val = g :=
    congrArg Subtype.val hx
  refine ⟨x.toAdd, derivationMulEquivLoopTangentKer_mem_negativeLoopSubgroup_iff.1 (hx' ▸ hg), ?_⟩
  rw [loopGrassmannianDeformation_basePoint, hx']

/-- **Every point of `Gr_G(R[ε])` over the class of a loop is a deformation.** Let `y` be a point
over `R[ε]` that reduces to the class of a loop `g` modulo `ε`. Then `y` is the class of
`(1 + ε x) g` for a tangent vector `x` in `Ad(g) Lie(G)(t⁻¹R[t⁻¹])`. -/
theorem exists_loopGrassmannianDeformation_loopGrassmannianClass_eq
    (y : LoopGrassmannianPoints k H R[ε])
    (hy : loopGrassmannianMapValue (fstHom k R R) y = loopGrassmannianClass g) :
    ∃ x ∈ Bialgebra.adTangentValuedIn g (LaurentSeries.principalPartSubmodule k R 0),
      loopGrassmannianDeformation (loopGrassmannianClass g) x = y := by
  let c := AlgHom.mapValue (H := H) (HahnSeries.mapAlgHom (Γ := ℤ) (inlAlgHom k R R))
  obtain ⟨x, hx, hxy⟩ := exists_loopGrassmannianDeformation_basePoint_eq (c g⁻¹ • y) <| by
    have hc : AlgHom.mapValue (HahnSeries.mapAlgHom (Γ := ℤ) (fstHom k R R)) (c g⁻¹) = g⁻¹ := by
      ext h n
      simp [c]
    rw [loopGrassmannianMapValue_smul, hc, hy, smul_loopGrassmannianClass, inv_mul_cancel,
      loopGrassmannianClass_one]
  refine ⟨_, Bialgebra.adDerivation_mem_adTangentValuedIn_iff.2 hx, ?_⟩
  have h : c g • c g⁻¹ • y = y := by
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one]
    -- `exact`, not `rw`: the two instances on the loops over `R[ε]` that occur here agree only
    -- after unfolding.
    exact one_smul (WithConv (H →ₐ[k] R[ε]⸨X⸩)) y
  rwa [← hxy, smul_loopGrassmannianDeformation_basePoint] at h

variable (g) in
/-- **The tangent space of `Gr_G` at the class of a loop `g`.** The points of `Gr_G(R[ε])`
over the class of `g` are the tangent vectors in `Ad(g) Lie(G)(t⁻¹R[t⁻¹])`, by `x ↦ (1 + ε x) g`. -/
def loopGrassmannianTangentEquiv :
    Bialgebra.adTangentValuedIn g (LaurentSeries.principalPartSubmodule k R 0) ≃
      {y : LoopGrassmannianPoints k H R[ε] //
        loopGrassmannianMapValue (fstHom k R R) y = loopGrassmannianClass g} :=
  Equiv.ofBijective (fun x ↦ ⟨loopGrassmannianDeformation (loopGrassmannianClass g) x,
    loopGrassmannianMapValue_fstHom_loopGrassmannianDeformation _ _⟩) <| by
      have hc := Bialgebra.isCompl_adTangentValuedIn g
        (LaurentSeries.isCompl_lattice_principalPartSubmodule 0)
      refine ⟨fun x y hxy ↦ Subtype.ext (sub_eq_zero.1 ?_), fun y ↦ ?_⟩
      · exact Submodule.disjoint_def.1 hc.disjoint _
          (loopGrassmannianDeformation_loopGrassmannianClass_eq_iff.1 (congrArg Subtype.val hxy))
          (sub_mem x.property y.property)
      · obtain ⟨x, hx, hxy⟩ :=
          exists_loopGrassmannianDeformation_loopGrassmannianClass_eq y.val y.property
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- The tangent vector `x` corresponds to the class of `(1 + ε x) g`. -/
@[simp]
theorem coe_loopGrassmannianTangentEquiv_apply
    (x : Bialgebra.adTangentValuedIn g (LaurentSeries.principalPartSubmodule k R 0)) :
    (loopGrassmannianTangentEquiv g x : LoopGrassmannianPoints k H R[ε]) =
      loopGrassmannianDeformation (loopGrassmannianClass g) x :=
  (rfl)

end Deformation

end

end TauCeti.HopfAlgebra
