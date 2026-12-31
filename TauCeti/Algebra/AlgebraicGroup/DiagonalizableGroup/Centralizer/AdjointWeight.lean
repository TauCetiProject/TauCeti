/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.InfinitesimalNeighborhood
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# The intersection of the kernels of the roots is central

Let `G = Spec H` be a connected affine group scheme of finite type over a field `k`, and let the
bialgebra map `π : H →ₐc[k] k[X]` present a homomorphism `D(X) → G` from a diagonalizable group.
Its **nontrivial adjoint weights** are the nontrivial weights of `D(X)` on the Lie algebra of `G`;
they are the roots when `D(X)` is a maximal torus of a reductive group. Let `Q` be the subgroup of
`X` that they generate, the root lattice. The subgroup `D(X ⧸ Q)` of `D(X)` is the intersection of
the kernels of these weights. This file proves the following.

1. The subgroup `D(X ⧸ Q)` is central in `G`.
2. The weights of `D(X)` on a simple representation of `G` lie in one coset of `Q`.
3. If `D(X)` is closed in `G`, every character `x` of `D(X)` has a power `x ^ n`, `n ≥ 1`, that
   agrees modulo `Q` with the restriction of a character of `G`.
4. A point of `D(X)` over any `k`-algebra is central in `G` exactly when the nontrivial adjoint
   weights take the value `1` at it. So if `D(X)` is closed in `G` and contains the centre of `G`,
   then `D(X ⧸ Q)` is the centre.

The first three facts make the order by the root lattice usable for the weights of a simple
module: its weights are comparable only within one coset of `Q`. The fourth, applied to a split
maximal torus that contains the centre, computes the scheme-theoretic centre from the roots. The
statements here use no root datum, no reductivity and no smoothness hypothesis, `D(X)` need not be
a torus, and `D(X ⧸ Q)` need not be reduced.

## Proof

The first statement is a case of the criterion
`BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty`: `D(X)` is central
exactly when it acts trivially on the Lie algebra of `G`. When `G` is smooth, the centralizer is
smooth with the full Lie algebra, so it is `G`. We argue without smoothness. The centralizer is the
fixed locus of the conjugation action. If `D(X)` fixes the first-order neighbourhood of the
identity it fixes every infinitesimal neighbourhood, because a diagonalizable group is linearly
reductive (`TauCeti.ComoduleAlgebra.fixedPointIdeal_le_pow`), and a closed subgroup of a connected
group containing all of them is the whole group
(`TauCeti.HopfIdeal.eq_bot_of_forall_toIdeal_le_pow_augmentationIdeal`).

Characters are written multiplicatively, so `x⁻¹ * y ∈ Q` says that `x` and `y` lie in one coset.

## Main results

* `BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty`: **a diagonalizable
  subgroup of a connected group is central exactly when it has no nontrivial adjoint weight.**
* `BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff`: the subgroup that a
  homomorphism of character groups defines is central exactly when the homomorphism kills the
  nontrivial adjoint weights.
* `BialgHom.centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot`: **the intersection of
  the kernels of the nontrivial adjoint weights is central.**
* `BialgHom.isCentralPoint_mapDomain_iff`: a point of `D(X)` over a `k`-algebra is central in `G`
  exactly when every nontrivial adjoint weight takes the value `1` at it.
* `BialgHom.kerOfSurjective_mapDomainBialgHom_comp_eq_centerDefiningIdeal_sup`: if `D(X)` is
  closed, then `D(X ⧸ Q)` is the scheme-theoretic intersection of `D(X)` with the centre.
* `BialgHom.range_mapDomain_mapDomainBialgHom_comp_eq_center` and
  `BialgHom.kerOfSurjective_mapDomainBialgHom_comp_eq_centerDefiningIdeal`: if `D(X)` is closed and
  contains the centre, then the centre is `D(X ⧸ Q)`, on points and as a closed subgroup scheme.
* `BialgHom.inv_mul_mem_closure_nontrivialAdjointWeights`: **the weights of a simple module lie in
  one coset of the root lattice.**
* `BialgHom.exists_groupLike_map_eq_single_and_inv_mul_mem_closure`: **a positive power of every
  character of a closed diagonalizable subgroup agrees modulo the root lattice with the restriction
  of a character of the group.**

## References

* J. E. Humphreys, *Linear Algebraic Groups*, Sections 31.2 and 31.4.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 21.
-/

public section

open scoped TensorProduct
open TauCeti WithConv

namespace BialgHom

universe u w

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommGroup X]

/-- The case of `BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty` in
which the characters lie in the universe of the base field. -/
private theorem centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty_aux
    (π : H →ₐc[k] MonoidAlgebra k X) :
    centralizerHopfIdeal π = ⊥ ↔ Derivation.nontrivialAdjointWeights π = ∅ := by
  have hmem := cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_iff π
  rw [Derivation.nontrivialAdjointWeights_eq_empty_iff]
  constructor
  · intro h
    refine eq_top_iff.mpr fun x _ ↦ (hmem x).mp ?_
    rw [h, HopfIdeal.lieSubalgebra_bot]
    exact LieSubalgebra.mem_top _
  · intro h
    -- The centralizer has the full Lie algebra, so its ideal vanishes to second order.
    have hsq : (centralizerHopfIdeal π).toIdeal ≤ Bialgebra.AugmentationIdeal k H ^ 2 := by
      rw [← HopfIdeal.conormalSubspace_eq_bot_iff_toIdeal_le_sq_augmentationIdeal,
        ← HopfIdeal.quotientLieHom_surjective_iff_conormalSubspace_eq_bot]
      refine (LieHom.range_eq_top _).mp ?_
      rw [← HopfIdeal.lieSubalgebra_eq_range, eq_top_iff]
      intro d _
      obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).surjective d
      exact (hmem x).mpr (h ▸ Submodule.mem_top)
    -- It is the fixed-point ideal of the conjugation action, so it vanishes to every order.
    let _ := conjugationComoduleAlgebra π
    have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
    refine HopfIdeal.eq_bot_of_forall_toIdeal_le_pow_augmentationIdeal fun n ↦ ?_
    rw [centralizerHopfIdeal_toIdeal_eq_fixedPointIdeal] at hsq ⊢
    exact ComoduleAlgebra.fixedPointIdeal_le_pow hsq n

/-- **A diagonalizable subgroup of a connected group is central exactly when it has no nontrivial
adjoint weight.** Let `π` present a homomorphism `D(X) → G` to a connected affine group of finite
type over a field. The centralizer of `D(X)` is all of `G` exactly when `D(X)` acts trivially on
the Lie algebra of `G`. The group `G` need not be smooth, `D(X)` need not be reduced, and the
characters may lie in another universe. -/
theorem centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty
    {X : Type w} [CommGroup X] [Small.{u} X] (π : H →ₐc[k] MonoidAlgebra k X) :
    centralizerHopfIdeal π = ⊥ ↔ Derivation.nontrivialAdjointWeights π = ∅ := by
  have he : ⇑(Shrink.mulEquiv.symm : X ≃* Shrink.{u} X).toMonoidHom ⁻¹' {1} = {1} :=
    Set.ext fun _ ↦ map_eq_one_iff _ Shrink.mulEquiv.symm.injective
  rw [← centralizerHopfIdeal_mapDomainBialgHom_shrink_comp.{_, _, _, u},
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty_aux,
    Derivation.nontrivialAdjointWeights_eq_empty_iff,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp, he, iSup_singleton,
    Derivation.nontrivialAdjointWeights_eq_empty_iff]

/-- **The central subgroups of a diagonalizable subgroup.** Let `G` be connected of finite type
over a field. For a homomorphism `q : X →* Y` of character groups, the image of
`D(Y) → D(X) → G` is central exactly when `q` kills every nontrivial adjoint weight of `D(X)`. -/
theorem centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff
    (π : H →ₐc[k] MonoidAlgebra k X) {Y : Type u} [CommGroup Y] (q : X →* Y) :
    centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom k q).comp π) = ⊥ ↔
      Derivation.nontrivialAdjointWeights π ⊆ q.ker := by
  rw [centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty,
    Derivation.nontrivialAdjointWeights_eq_empty_iff,
    Derivation.adjointWeightSpace_mapDomainBialgHom_comp, MonoidHom.coe_ker]
  refine (Derivation.iSup_adjointWeightSpace_eq_top_iff π (· ∈ q ⁻¹' {1})).trans
    ⟨fun h χ hχ ↦ ?_, fun h χ hχ ↦ ?_⟩
  · by_contra hq
    exact (Derivation.mem_nontrivialAdjointWeights.mp hχ).2 (h χ hq)
  · by_contra hne
    exact hχ (h (Derivation.mem_nontrivialAdjointWeights.mpr
      ⟨fun h₁ ↦ hχ (by simp [h₁]), hne⟩))

/-- **The intersection of the kernels of the roots is central.** Let `G` be a connected affine
group of finite type over a field, `D(X) → G` a homomorphism from a diagonalizable group, and `Q`
the subgroup of `X` that the nontrivial adjoint weights generate. Then the subgroup `D(X ⧸ Q)` of
`D(X)`, the intersection of the kernels of these weights, is central in `G`. It need not be
reduced: for the diagonal torus of `SL₂` it is `μ₂`. -/
theorem centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot
    (π : H →ₐc[k] MonoidAlgebra k X) :
    centralizerHopfIdeal ((MonoidAlgebra.mapDomainBialgHom k (QuotientGroup.mk'
      (Subgroup.closure (Derivation.nontrivialAdjointWeights π)))).comp π) = ⊥ := by
  rw [centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff, QuotientGroup.ker_mk']
  exact Subgroup.subset_closure

/-- **A central point of a diagonalizable subgroup is killed by the roots.** Let `G` be an affine
group over a field whose cotangent space at the identity is finite-dimensional, for example a group
of finite type, and let `D(X) → G` be a homomorphism from a diagonalizable group. If the image in
`G` of a point of `D(X)` over a `k`-algebra `A` is central, then every nontrivial adjoint weight
takes the value `1` at the point. For connected `G` of finite type the converse is
`isCentralPoint_mapDomain_iff`. -/
theorem charOfPoint_eq_one_of_isCentralPoint_mapDomain {k H X : Type*} [Field k]
    [CommRing H] [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)] [CommGroup X]
    (π : H →ₐc[k] MonoidAlgebra k X) {A : Type w}
    [CommRing A] [Algebra k A] {t : WithConv (MonoidAlgebra k X →ₐ[k] A)}
    (ht : HopfAlgebra.IsCentralPoint (BialgHom.mapDomain π t)) {x : X}
    (hx : x ∈ Derivation.nontrivialAdjointWeights π) :
    DiagonalizableGroup.charOfPoint t.ofConv x = 1 := by
  obtain ⟨v, hv, hv0⟩ :=
    (Submodule.ne_bot_iff _).mp (Derivation.mem_nontrivialAdjointWeights.mp hx).2
  -- The point scales `1 ⊗ v` by `t x` since `v` has weight `x`, and fixes it since it is central.
  have hscale := (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A)).injective <|
    (Derivation.adDerivation_tmul_of_mem_adjointWeightSpace π t 1 hv).symm.trans <| by
      rw [Derivation.adDerivation_pointsMulEquiv_symm,
        Derivation.adjointRepresentation_eq_one_of_isCentralPoint ht, one_apply_eq_self]
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := A)
    (LinearMap.toSpanSingleton k _ v)
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton k hv0))
  have h1 := @hinj ((1 * t.ofConv (.single x 1)) ⊗ₜ 1) (1 ⊗ₜ 1) (by simpa using hscale)
  ext
  simpa using congrArg (TensorProduct.rid k A) h1

/-- **The central points of a diagonalizable subgroup.** Let `G` be connected of finite type over a
field and `D(X) → G` a homomorphism from a diagonalizable group. The image in `G` of a point of
`D(X)` over a `k`-algebra `A` is central exactly when every nontrivial adjoint weight takes the
value `1` at the point. -/
theorem isCentralPoint_mapDomain_iff (π : H →ₐc[k] MonoidAlgebra k X) {A : Type w} [CommRing A]
    [Algebra k A] {t : WithConv (MonoidAlgebra k X →ₐ[k] A)} :
    HopfAlgebra.IsCentralPoint (BialgHom.mapDomain π t) ↔
      ∀ x ∈ Derivation.nontrivialAdjointWeights π,
        DiagonalizableGroup.charOfPoint t.ofConv x = 1 := by
  refine ⟨fun ht x hx ↦ charOfPoint_eq_one_of_isCentralPoint_mapDomain π ht hx, fun ht ↦ ?_⟩
  let q := QuotientGroup.mk' (Subgroup.closure (Derivation.nontrivialAdjointWeights π))
  -- The point comes from a point `s` of the central subgroup `D(X ⧸ Q)`.
  obtain ⟨s, rfl⟩ : t ∈ (DiagonalizableGroup.pointsMap q).range := by
    rw [DiagonalizableGroup.mem_range_pointsMap_iff (QuotientGroup.mk'_surjective _),
      QuotientGroup.ker_mk', Subgroup.closure_le]
    exact fun x hx ↦ MonoidHom.mem_ker.mpr (ht x hx)
  have hc := (centralizerHopfIdeal_eq_bot_iff_isCentralPoint _).mp
    (centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot π)
  convert hc.mapValue s.ofConv using 1
  ext h
  simp [DiagonalizableGroup.pointsMap_apply, q]

section Center

variable {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (π : H →ₐc[k] MonoidAlgebra k X)

/-- **The central points of a diagonalizable subgroup, as a subgroup.** Let `G` be connected of
finite type over a field with a homomorphism `D(X) → G` from a diagonalizable group, and let `Q` be
the subgroup of `X` that the nontrivial adjoint weights generate. If `q : X →* Y` presents `Y` as
`X ⧸ Q`, then for every `k`-algebra `A` the image of `D(Y)(A)` in `G(A)` consists of the central
points in the image of `D(X)(A)`. -/
theorem range_mapDomain_mapDomainBialgHom_comp_eq_center_inf
    {Y : Type v} [CommGroup Y] {q : X →* Y} (hq : Function.Surjective q)
    (hker : q.ker = Subgroup.closure (Derivation.nontrivialAdjointWeights π))
    (A : Type w) [CommRing A] [Algebra k A] :
    (BialgHom.mapDomain (A := A) ((MonoidAlgebra.mapDomainBialgHom k q).comp π)).range =
      HopfAlgebra.center k H A ⊓ (BialgHom.mapDomain (A := A) π).range := by
  ext g
  rw [Subgroup.mem_inf, HopfAlgebra.mem_center, BialgHom.mapDomain_comp,
    ← DiagonalizableGroup.pointsMap, MonoidHom.range_comp, Subgroup.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [isCentralPoint_mapDomain_iff]
    exact ⟨fun x hx ↦ MonoidHom.mem_ker.mp <|
      (DiagonalizableGroup.mem_range_pointsMap_iff hq).mp ht (hker ▸ Subgroup.subset_closure hx),
      t, rfl⟩
  · rintro ⟨hg, t, rfl⟩
    refine ⟨t, (DiagonalizableGroup.mem_range_pointsMap_iff hq).mpr ?_, rfl⟩
    rw [hker, Subgroup.closure_le]
    exact fun x hx ↦ MonoidHom.mem_ker.mpr ((isCentralPoint_mapDomain_iff π).mp hg x hx)

/-- **The intersection of the centre with a closed diagonalizable subgroup is the intersection of
the kernels of the roots.** Let `G` be connected of finite type over a field with a closed
diagonalizable subgroup `D(X)`, and let `Q` be the subgroup of `X` that the nontrivial adjoint
weights generate. If `q : X →* Y` presents `Y` as `X ⧸ Q`, then the closed subgroup `D(Y)` is the
scheme-theoretic intersection of `D(X)` with the centre of `G`. -/
theorem kerOfSurjective_mapDomainBialgHom_comp_eq_centerDefiningIdeal_sup
    {Y : Type v} [CommGroup Y] {q : X →* Y} (hq : Function.Surjective q)
    (hker : q.ker = Subgroup.closure (Derivation.nontrivialAdjointWeights π))
    (hπ : Function.Surjective π)
    (hs : Function.Surjective ((MonoidAlgebra.mapDomainBialgHom k q).comp π)) :
    HopfIdeal.kerOfSurjective ((MonoidAlgebra.mapDomainBialgHom k q).comp π) hs =
      CommHopfAlgCat.centerDefiningIdeal H ⊔ HopfIdeal.kerOfSurjective π hπ :=
  HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦
    (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range _ hs A).trans <|
      (range_mapDomain_mapDomainBialgHom_comp_eq_center_inf π hq hker A).trans <|
        (congrArg₂ (· ⊓ ·) (CommHopfAlgCat.centerPointsSubgroup_eq_center H A)
          (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ A)).symm.trans
          (CommHopfAlgCat.quotientPointsSubgroup_sup H _ _ A).symm

variable (hπ : Function.Surjective π)
  (hZ : HopfIdeal.kerOfSurjective π hπ ≤ CommHopfAlgCat.centerDefiningIdeal H)
  {Y : Type v} [CommGroup Y] {q : X →* Y} (hq : Function.Surjective q)
  (hker : q.ker = Subgroup.closure (Derivation.nontrivialAdjointWeights π))
include hZ hq hker

/-- **The points of the centre.** Let `G` be connected of finite type over a field with a closed
diagonalizable subgroup `D(X)` that contains the centre of `G`, and let `Q` be the subgroup of `X`
that the nontrivial adjoint weights generate. If `q : X →* Y` presents `Y` as `X ⧸ Q`, then for
every `k`-algebra `A` the image of `D(Y)(A)` in `G(A)` is the group of central points. -/
theorem range_mapDomain_mapDomainBialgHom_comp_eq_center (A : Type w) [CommRing A] [Algebra k A] :
    (BialgHom.mapDomain (A := A) ((MonoidAlgebra.mapDomainBialgHom k q).comp π)).range =
      HopfAlgebra.center k H A := by
  rw [range_mapDomain_mapDomainBialgHom_comp_eq_center_inf π hq hker, inf_eq_left]
  exact (CommHopfAlgCat.centerPointsSubgroup_eq_center H (CommAlgCat.of k A)).ge.trans <|
    (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H hZ (CommAlgCat.of k A)).trans
      (HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range π hπ (CommAlgCat.of k A)).le

/-- **The centre is the intersection of the kernels of the roots.** Let `G` be connected of finite
type over a field with a closed diagonalizable subgroup `D(X)` that contains the centre of `G`, and
let `Q` be the subgroup of `X` that the nontrivial adjoint weights generate. If `q : X →* Y`
presents `Y` as `X ⧸ Q`, then the closed subgroup `D(Y)` is the scheme-theoretic centre of `G`. -/
theorem kerOfSurjective_mapDomainBialgHom_comp_eq_centerDefiningIdeal
    (hs : Function.Surjective ((MonoidAlgebra.mapDomainBialgHom k q).comp π)) :
    HopfIdeal.kerOfSurjective ((MonoidAlgebra.mapDomainBialgHom k q).comp π) hs =
      CommHopfAlgCat.centerDefiningIdeal H := by
  rw [kerOfSurjective_mapDomainBialgHom_comp_eq_centerDefiningIdeal_sup π hq hker hπ hs,
    sup_eq_left.mpr hZ]

end Center

/-- **The weights of a simple module lie in one coset of the root lattice.** Let `G` be a connected
affine group of finite type over a field, `D(X) → G` a homomorphism from a diagonalizable group,
and `V` a simple representation of `G`. Any two weights of `D(X)` on `V` differ by an element of
the subgroup of `X` that the nontrivial adjoint weights generate. -/
theorem inv_mul_mem_closure_nontrivialAdjointWeights
    (π : H →ₐc[k] MonoidAlgebra k X) {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V]
    [IsSimpleOrder (Subcomodule k H V)] {x y : X}
    (hx : DiagonalizableGroup.weightSpace V π.toCoalgHom x ≠ ⊥)
    (hy : DiagonalizableGroup.weightSpace V π.toCoalgHom y ≠ ⊥) :
    x⁻¹ * y ∈ Subgroup.closure (Derivation.nontrivialAdjointWeights π) := by
  let q := QuotientGroup.mk' (Subgroup.closure (Derivation.nontrivialAdjointWeights π))
  let πQ := (MonoidAlgebra.mapDomainBialgHom k q).comp π
  obtain ⟨z, hz⟩ := exists_weightSpace_eq_top πQ
    (centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot π) V
  -- The central subgroup acts through the class of every weight.
  have hclass {w : X} (hw : DiagonalizableGroup.weightSpace V π.toCoalgHom w ≠ ⊥) : q w = z := by
    by_contra hne
    have hle : DiagonalizableGroup.weightSpace V π.toCoalgHom w ≤
        DiagonalizableGroup.weightSpace V πQ.toCoalgHom (q w) := by
      rw [BialgHom.comp_toCoalgHom]
      exact DiagonalizableGroup.weightSpace_le_weightSpace_mapDomainBialgHom_comp V _ q w
    exact hw (le_bot_iff.mp
      (hle.trans_eq (DiagonalizableGroup.weightSpace_eq_bot_of_eq_top hz hne)))
  exact QuotientGroup.eq.mp ((hclass hx).trans (hclass hy).symm)

/-- **Every character of a diagonalizable subgroup extends to the group up to a power and the root
lattice.** Let `D(X)` be a closed diagonalizable subgroup of a connected affine group `G` of finite
type over a field. For every character `x` of `D(X)` there are `n ≥ 1` and a character of `G` whose
restriction `y` to `D(X)` differs from `x ^ n` by an element of the subgroup of `X` that the
nontrivial adjoint weights generate. -/
theorem exists_groupLike_map_eq_single_and_inv_mul_mem_closure
    (π : H →ₐc[k] MonoidAlgebra k X) (hπ : Function.Surjective π) (x : X) :
    ∃ n, 0 < n ∧ ∃ (g : GroupLike k H) (y : X), π g = MonoidAlgebra.single y 1 ∧
      (x ^ n)⁻¹ * y ∈ Subgroup.closure (Derivation.nontrivialAdjointWeights π) := by
  let q := QuotientGroup.mk' (Subgroup.closure (Derivation.nontrivialAdjointWeights π))
  have hq : Function.Surjective ((MonoidAlgebra.mapDomainBialgHom k q).comp π) := by
    rw [BialgHom.coe_comp]
    exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
      (QuotientGroup.mk'_surjective _)).comp hπ
  obtain ⟨n, hn, g, hg⟩ := exists_groupLike_map_eq_single_pow _ hq
    (centralizerHopfIdeal_mapDomainBialgHom_mk'_closure_comp_eq_bot π) (q x)
  obtain ⟨y, hy, -⟩ :=
    (MonoidAlgebra.isGroupLikeElem_iff_eq_single _).mp (g.isGroupLikeElem_val.map π)
  refine ⟨n, hn, g, y, hy, QuotientGroup.eq.mp ?_⟩
  rw [BialgHom.comp_apply, hy, MonoidAlgebra.mapDomainBialgHom_single] at hg
  exact (map_pow q x n).trans (MonoidAlgebra.single_left_injective one_ne_zero hg).symm

end BialgHom
