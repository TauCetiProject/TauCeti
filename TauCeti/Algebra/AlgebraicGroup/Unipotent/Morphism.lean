/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterKernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Triangular

/-!
# Quotients of unipotent groups and homomorphisms to and from diagonalizable groups

Let `H` be the coordinate Hopf algebra of a unipotent affine group `G` over a field `k`, in the
comodule sense `TauCeti.unipotentCommHopfAlgProperty`: every nonzero finite-dimensional
representation has a nonzero fixed vector.

A quotient `G → Q` is represented by an injective morphism of Hopf algebras `k[Q] → k[G]`. A
representation of `Q` is a representation of `G` by corestricting the coaction, and a vector fixed
by `G` is fixed by `Q`, since tensoring with `M` over a field preserves the injectivity of
`k[Q] → k[G]`. So **quotients of unipotent groups are unipotent**
(`TauCeti.unipotentCommHopfAlgProperty.of_injective`; Milne, Corollary 14.7). The argument only
uses that `k[Q] → k[G]` is an injective coalgebra map sending `1` to `1`
(`TauCeti.unipotentCommHopfAlgProperty.of_coalgHom_injective`).

A character of `G` is a group-like element of `H`, and a nontrivial one excludes unipotence, so
the only character of a unipotent group is trivial
(`TauCeti.unipotentCommHopfAlgProperty.eq_one_of_isGroupLikeElem`). So the image of a homomorphism
from `G` to any affine group lies in the common kernel of the characters of that group
(`TauCeti.unipotentCommHopfAlgProperty.characterKernelIdeal_toIdeal_le_ker`). A homomorphism
`G → D` to a diagonalizable group, whose coordinate Hopf algebra `A` is spanned by its group-like
elements, is given by a morphism `A → H` of bialgebras; it sends each group-like element to a
character of `G`, hence to `1`. So **every homomorphism from a unipotent group to a diagonalizable
group is trivial**: the morphism is `algebraMap k H ∘ counit`
(`TauCeti.unipotentCommHopfAlgProperty.apply_eq_algebraMap_counit_of_groupLikeSetSpan_eq_top`;
Milne, Corollary 14.18, for diagonalizable targets). This only uses that `A` is a coalgebra and
that the morphism preserves the coalgebra structure. Applied to the identity of `H`, it shows that
a group which is both unipotent and diagonalizable is trivial
(`TauCeti.unipotentCommHopfAlgProperty.algebraMap_bijective_of_groupLikeSetSpan_eq_top`).

In the other direction, a homomorphism `D → G` from a diagonalizable group is given by a morphism
`φ : H → K` of bialgebras, where `K` is spanned by its group-like elements. Every element of `H`
is a matrix coefficient of a finite-dimensional subcomodule of the regular comodule, which has an
upper-unitriangular coefficient matrix because `G` is unipotent. A bialgebra spanned by its
group-like elements has no nonzero primitive elements, so `φ` sends that matrix to the identity
matrix. So **every homomorphism from a diagonalizable group to a unipotent group is trivial**
(`TauCeti.unipotentCommHopfAlgProperty.bialgHom_eq_unit_comp_counit_of_groupLikeSetSpan_eq_top`).
The argument only uses that `φ` is a morphism of coalgebras with `φ 1 = 1`
(`apply_eq_algebraMap_counit_of_map_one_of_groupLikeSetSpan_eq_top` in the same namespace).
Unlike the statement for reduced groups with unipotent points in
`TauCeti.Algebra.AlgebraicGroup.Unipotent.Diagonalizable`, it holds over every field and assumes
neither reducedness nor finite type of `G`. Hence two homomorphisms `u` and `s` from a
diagonalizable group that agree modulo a central unipotent subgroup are equal, because their ratio
`u s⁻¹` is a homomorphism to that subgroup.

## Main declarations

In the `TauCeti.unipotentCommHopfAlgProperty` namespace:

* `of_coalgHom_injective`: unipotence pulls back along an injective coalgebra map preserving `1`.
* `of_injective`: a quotient of a unipotent group is unipotent.
* `characterKernelIdeal_toIdeal_le_ker`: the image of a homomorphism from a unipotent group lies in
  the common kernel of the characters of its target.
* `apply_eq_algebraMap_counit_of_groupLikeSetSpan_eq_top`: homomorphisms from a unipotent group to
  a diagonalizable group are trivial.
* `algebraMap_bijective_of_groupLikeSetSpan_eq_top`: a unipotent diagonalizable group is trivial.
* `apply_eq_algebraMap_counit_of_map_one_of_groupLikeSetSpan_eq_top` and
  `bialgHom_eq_unit_comp_counit_of_groupLikeSetSpan_eq_top`: homomorphisms from a diagonalizable
  group to a unipotent group are trivial.
* `eq_of_mul_inv_mem_quotientPointsSubgroup_of_isCentral`: homomorphisms from a diagonalizable group
  that agree modulo a central unipotent subgroup are equal.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 14.7, p. 282, and Corollary 14.18, p. 284.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

open Comodule

universe u v w

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]

namespace unipotentCommHopfAlgProperty

variable (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- **Unipotence pulls back along injective unital coalgebra maps.** If `f : A → H` is an injective
morphism of coalgebras with `f 1 = 1` between commutative Hopf algebras, and `H` is unipotent, then
so is `A`. The map need not be multiplicative: this applies to the inclusion of the coalgebra
`k[x]/(xᵖ)` of `αₚ` into `k[x]` as `span {1, x, …, xᵖ⁻¹}`. -/
theorem of_coalgHom_injective {A : Type w} [CommRing A] [HopfAlgebra k A] (f : A →ₗc[k] H)
    (hf : Function.Injective f) (h1 : f 1 = 1) :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k A) := by
  -- An `A`-comodule is an `H`-comodule through `f`; a vector fixed by `H` is fixed by `A`, since
  -- tensoring with `M` over a field preserves the injectivity of `f` and `f 1 = 1`.
  refine (unipotentCommHopfAlgProperty_iff k _).mpr fun M _ _ _ _ _ ↦ ?_
  let _ : Comodule k H M := Corestrict f
  obtain ⟨v, hv, hvc⟩ :=
    hasNonzeroFixedVector_iff.mp ((unipotentCommHopfAlgProperty_iff k _).mp hH M)
  rw [corestrict_coact_apply] at hvc
  refine hasNonzeroFixedVector_iff.mpr ⟨v, hv, ?_⟩
  have hinj : Function.Injective (f.toLinearMap.lTensor M) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hf
  apply hinj
  rw [LinearMap.lTensor_def, hvc]
  simp [h1]

/-- **A quotient of a unipotent group is unipotent.** If `f : A → H` is an injective morphism of
Hopf algebras, representing a quotient of the group of `H`, and `H` is unipotent, then so is
`A`. -/
theorem of_injective {A : Type w} [CommRing A] [HopfAlgebra k A] (f : A →ₐc[k] H)
    (hf : Function.Injective f) : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k A) :=
  hH.of_coalgHom_injective f.toCoalgHom hf (map_one f)

/-- **The image of a homomorphism from a unipotent group lies in the common kernel of the characters
of its target**, scheme-theoretically: its coordinate map `f` kills the character kernel ideal,
because a unipotent group has no nontrivial characters. Neither smoothness nor finite type is
assumed, so this applies to `αₚ`. -/
theorem characterKernelIdeal_toIdeal_le_ker {A : _root_.CommHopfAlgCat.{max u w} k}
    (f : A →ₐc[k] H) :
    (_root_.CommHopfAlgCat.characterKernelIdeal A).toIdeal ≤ RingHom.ker f.toAlgHom.toRingHom :=
  (_root_.CommHopfAlgCat.characterKernelIdeal_toIdeal_le_ker_iff A f.toAlgHom).mpr fun x ↦
    hH.eq_one_of_isGroupLikeElem (x.isGroupLikeElem_val.map f)

/-- **Every homomorphism from a unipotent group to a diagonalizable group is trivial.** If the
coalgebra `A` is spanned by its group-like elements, in the sense of
`TauCeti.DiagonalizableGroup.groupLikeSpannedProperty`, and `H` is unipotent, then every coalgebra
morphism `f : A → H`, in particular every bialgebra morphism, is `algebraMap k H ∘ counit`. -/
theorem apply_eq_algebraMap_counit_of_groupLikeSetSpan_eq_top {A : Type w} [AddCommGroup A]
    [Module k A] [Coalgebra k A] (hA : Subcoalgebra.groupLikeSetSpan (R := k) (C := A) Set.univ = ⊤)
    {F : Type*} [FunLike F A H] [CoalgHomClass F k A H] (f : F) (a : A) :
    f a = algebraMap k H (Coalgebra.counit a) :=
  LinearMap.congr_fun ((Subcoalgebra.groupLikeBasis hA).ext (f₁ := (f : A →ₗ[k] H))
    (f₂ := (Algebra.linearMap k H).comp Coalgebra.counit) fun g ↦ by
      simp [Subcoalgebra.groupLikeBasis_apply, hH.eq_one_of_isGroupLikeElem
        (g.isGroupLikeElem_val.map f), g.isGroupLikeElem_val.counit_eq_one]) a

/-- **A group that is both unipotent and diagonalizable is trivial.** If `H` is unipotent and
spanned by its group-like elements, then it is the base field. -/
theorem algebraMap_bijective_of_groupLikeSetSpan_eq_top
    (hspan : Subcoalgebra.groupLikeSetSpan (R := k) (C := H) Set.univ = ⊤) :
    Function.Bijective (algebraMap k H) :=
  ⟨Bialgebra.algebraMap_injective H, fun a ↦ ⟨Coalgebra.counit a,
    (hH.apply_eq_algebraMap_counit_of_groupLikeSetSpan_eq_top hspan (CoalgHom.id k H) a).symm⟩⟩

/-- **Every homomorphism from a diagonalizable group to a unipotent group is trivial**, on
coalgebras. If `H` is unipotent and the bialgebra `K` is spanned by its group-like elements, then
every coalgebra morphism `f : H → K` with `f 1 = 1` is `algebraMap k K ∘ counit`. Neither
smoothness nor finite type is assumed, so this applies to `αₚ`. The hypothesis `f 1 = 1` cannot be
dropped: `c ↦ counit c • g` is a coalgebra morphism for every group-like element `g` of `K`. -/
theorem apply_eq_algebraMap_counit_of_map_one_of_groupLikeSetSpan_eq_top {K : Type w} [Ring K]
    [Bialgebra k K] (hK : Subcoalgebra.groupLikeSetSpan (R := k) (C := K) Set.univ = ⊤)
    (f : H →ₗc[k] K) (h1 : f 1 = 1) (c : H) : f c = algebraMap k K (Coalgebra.counit c) := by
  classical
  -- `c` lies in a finite-dimensional subcomodule `S` of the regular comodule, and `f` sends an
  -- upper-unitriangular coefficient matrix of `S` to the identity matrix.
  obtain ⟨S, hS, hc⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) c
  let _ : AddCommGroup S := Module.addCommMonoidToAddCommGroup k
  let _ : Module.Finite k S := hS
  obtain ⟨n, b, hb⟩ := hH.exists_basis_coefficientMatrix_isUpperUnitriangular (M := S)
  have hone := b.map_coefficientMatrix_eq_one_of_isUpperTriangular_of_groupLikeSetSpan_eq_top f
    (hb.isUpperTriangular.map f) hK fun i ↦ by rw [hb.apply_diag i, h1]
  -- So `f` and `algebraMap k K ∘ counit` agree on the matrix coefficients of `S`, among them `c`.
  have hle : matrixCoefficientSubmodule (R := k) (C := H) (M := S) ≤
      LinearMap.eqLocus (f : H →ₗ[k] K) ((Algebra.linearMap k K).comp Coalgebra.counit) :=
    b.matrixCoefficientSubmodule_le_of_coefficientMatrix_mem fun i j ↦ by
      have hij : f (coefficientMatrix (C := H) b i j) = (1 : Matrix (Fin n) (Fin n) K) i j := by
        rw [← hone, Matrix.map_apply]
      simp [LinearMap.mem_eqLocus, hij, counit_coefficientMatrix, Matrix.one_apply]
  simpa using LinearMap.mem_eqLocus.mp (hle (S.toSubmodule_le_matrixCoefficientSubmodule hc))

/-- **Every homomorphism from a diagonalizable group to a unipotent group is trivial.** If `H` is
unipotent and the bialgebra `K` is spanned by its group-like elements, then every bialgebra
morphism `H → K` is the counit followed by the unit. -/
theorem bialgHom_eq_unit_comp_counit_of_groupLikeSetSpan_eq_top {K : Type w} [Ring K]
    [Bialgebra k K] (hK : Subcoalgebra.groupLikeSetSpan (R := k) (C := K) Set.univ = ⊤)
    (φ : H →ₐc[k] K) :
    φ = (Bialgebra.unitBialgHom k K).comp (Bialgebra.counitBialgHom k H) :=
  BialgHom.ext fun c ↦
    hH.apply_eq_algebraMap_counit_of_map_one_of_groupLikeSetSpan_eq_top hK φ.toCoalgHom
      (map_one φ) c

end unipotentCommHopfAlgProperty

/-- **Homomorphisms from a diagonalizable group that agree modulo a central unipotent subgroup are
equal.** Here `F` cuts out the central unipotent subgroup, and `u` and `s` are homomorphisms from
the group of `B`, regarded as points with values in `B`. -/
theorem unipotentCommHopfAlgProperty.eq_of_mul_inv_mem_quotientPointsSubgroup_of_isCentral
    {Q : _root_.CommHopfAlgCat.{v} k} {F : HopfIdeal k Q}
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient Q F)) (hF : F.IsCentral)
    {B : Type w} [CommRing B] [Bialgebra k B]
    (hB : Subcoalgebra.groupLikeSetSpan (R := k) (C := B) Set.univ = ⊤) (u s : Q →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup Q F (CommAlgCat.of k B)) : u = s := by
  let n : WithConv (Q →ₐ[k] B) := toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹
  have hc : HopfAlgebra.IsCentralPoint n :=
    CommHopfAlgCat.isCentralPoint_of_mem_quotientPointsSubgroup Q F hF (CommAlgCat.of k B) h
  -- As `n` is central, it is a homomorphism.
  have hcomul : AlgHom.mapValue (Bialgebra.comulAlgHom k B) n =
      AlgHom.mapValue Algebra.TensorProduct.includeLeft n *
        AlgHom.mapValue Algebra.TensorProduct.includeRight n := by
    rw [BialgHom.mapValue_comulAlgHom_mul_inv, ← (hc.commute_mapValue _ _).eq,
      mul_inv_cancel_right]
  let ν : Q →ₐc[k] B := .ofAlgHom n.ofConv
    (WithConv.toConv_injective (by
      rw [Bialgebra.toConv_counitAlgHom, ← BialgHom.mapValue_counitAlgHom_mul_inv u s,
        AlgHom.mapValue_apply]))
    (WithConv.toConv_injective (by
      rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
        Algebra.TensorProduct.map_comp_includeRight]
      simpa only [AlgHom.mapValue_apply] using hcomul.symm))
  have hν : F.toIdeal ≤ RingHom.ker ν.toAlgHom.toRingHom := fun x hx ↦
    (CommHopfAlgCat.mem_quotientPointsSubgroup_iff Q F _ _).mp h x hx
  -- A homomorphism from a diagonalizable group to a unipotent group is trivial.
  have htriv := hU.bialgHom_eq_unit_comp_counit_of_groupLikeSetSpan_eq_top hB
    (Bialgebra.Quotient.liftBialgHom F.toIdeal ν hν)
  have hn : n = 1 := by
    apply WithConv.ofConv_injective
    ext x
    have hx := DFunLike.congr_fun htriv (Ideal.Quotient.mk F.toIdeal x)
    simpa [ν] using hx
  exact BialgHom.coe_toAlgHom_injective (WithConv.toConv_injective (mul_inv_eq_one.mp hn))

end TauCeti
