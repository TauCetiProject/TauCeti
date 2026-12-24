/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.TwistedConjClasses

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.TwistedConj
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.NumberTheory.LocalField.Unramified.ZHat
import TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField

/-!
# Galois cohomology inside Kottwitz's set `B(G)`

Let `E` be a nonarchimedean local field, `E^{ur}` its maximal unramified extension, `Breve E` the
completion of `E^{ur}`, and `σ` the arithmetic Frobenius. Let `G` be an affine group over `E` with
coordinate ring `H`. A continuous cocycle `c` of `Gal(E^{ur}/E)` with values in the discrete group
`G(E^{ur})` has a value `c σ ∈ G(E^{ur}) ⊆ G(Breve E)`. Its `σ`-conjugacy class depends only on the
class of `c`, which gives a map

`H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)`.

This map is injective, and its image consists of the classes of the `b` with
`b * σ b * ⋯ * σ^(r - 1) b = 1` for some `r ≠ 0`. For commutative `G`, for instance a torus, it is a
group homomorphism with values in the torsion subgroup of `B(G)`. For `G = GL_n` the image is the
class of `1`, because a matrix `b` as above has all Newton slopes `0`. So
`H¹(Gal(E^{ur}/E), GL_n(E^{ur}))` is trivial, a case of Hilbert's Theorem 90.

The group `G(E^{ur})` with its discrete topology and its Galois action enters as any group `A` with
this structure and an equivariant isomorphism `e : A ≃* WithConv (H →ₐ[E] E^{ur})`. The action on
`A` has to be continuous, that is, each point has to be fixed by an open subgroup. This holds when
`H` is of finite type over `E`. Equivariance is only used for the arithmetic Frobenius, so only this
case is assumed.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSet`: the map to `B(G)`.
* `TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSetHom`: this map as a homomorphism, for
  commutative `G`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSet_injective`: the map is injective.
* `TauCeti.MaxUnramifiedCompletion.mem_range_nonabelianH1ToKottwitzSet_iff`: the image of the map.
* `TauCeti.MaxUnramifiedCompletion.mapDomain_nonabelianH1ToKottwitzSet`: naturality in `G`.
* `TauCeti.MaxUnramifiedCompletion.isOfFinOrder_nonabelianH1ToKottwitzSetHom`: for commutative `G`,
  the values of the map have finite order.
* `TauCeti.MaxUnramifiedCompletion.subsingleton_nonabelianH1_generalLinearGroup`:
  `H¹(Gal(E^{ur}/E), GL_n(E^{ur}))` is trivial.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §1.3.
* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), §3.2.
-/

public section

open AlgHom Matrix

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-! ### The map to `B(G)` -/

section Points

variable {H : Type*} [Semiring H] [HopfAlgebra E H] {A : Type*} [Group A]

/-- The inclusion into `G(Breve E)` of a model `A` of the group `G(E^{ur})`. -/
private noncomputable abbrev modelInclusion (e : A ≃* WithConv (H →ₐ[E] Unramified E)) :
    A →* WithConv (H →ₐ[E] Breve E) :=
  (mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E))).comp (e : A →* _)

private theorem modelInclusion_injective (e : A ≃* WithConv (H →ₐ[E] Unramified E)) :
    Function.Injective (modelInclusion e) :=
  (mapValue_injective (UniformSpace.Completion.coe_injective _)).comp e.injective

/-- A periodic point over `Breve E` is a point over `E^{ur}`. -/
private theorem periodicPts_subset_range_modelInclusion
    (e : A ≃* WithConv (H →ₐ[E] Unramified E)) :
    Function.periodicPts (mapValue (H := H) (frobenius E : Breve E →ₐ[E] Breve E)) ⊆
      Set.range (modelInclusion e) := by
  rw [MonoidHom.coe_comp, MonoidHom.coe_ofClass, e.surjective.range_comp]
  exact periodicPts_mapValue_subset _ (UniformSpace.Completion.coe_injective _)
    (periodicPts_frobenius E).subset

variable [MulDistribMulAction Gal(Unramified E/E) A]

/-- The inclusion of points intertwines the Frobenius endomorphisms. -/
private theorem modelInclusion_smul (e : A ≃* WithConv (H →ₐ[E] Unramified E))
    (he : ∀ a, e (unramifiedFrobenius E • a) = mapValue (unramifiedFrobenius E) (e a)) (a : A) :
    modelInclusion e (unramifiedFrobenius E • a) = mapValue (frobenius E) (modelInclusion e a) := by
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass, he, mapValue_mapValue,
    mapValue_mapValue]
  congr 2
  ext x
  exact (frobenius_coe x).symm

variable [TopologicalSpace A]

/-- **From Galois cohomology to `B(G)`.** Let `A` be a model of the group `G(E^{ur})` with its
Galois action. The map `H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)` sends the class of a continuous cocycle
`c` to the `σ`-conjugacy class of its value `c σ` at the arithmetic Frobenius. -/
noncomputable def nonabelianH1ToKottwitzSet (e : A ≃* WithConv (H →ₐ[E] Unramified E))
    (he : ∀ a, e (unramifiedFrobenius E • a) = mapValue (unramifiedFrobenius E) (e a)) :
    NonabelianH1 Gal(Unramified E/E) A → KottwitzSet E H :=
  NonabelianH1.toTwistedConjClasses (unramifiedFrobenius E) (modelInclusion e)
    (modelInclusion_smul e he)

variable {e : A ≃* WithConv (H →ₐ[E] Unramified E)}
  (he : ∀ a, e (unramifiedFrobenius E • a) = mapValue (unramifiedFrobenius E) (e a))

@[simp]
theorem nonabelianH1ToKottwitzSet_mk (c : NonabelianH1.Cocycle Gal(Unramified E/E) A) :
    nonabelianH1ToKottwitzSet e he (.mk c) =
      .mk _ (mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E))
        (e (c (unramifiedFrobenius E)))) :=
  NonabelianH1.toTwistedConjClasses_mk (modelInclusion_smul e he) c

/-- The base point goes to the class of `1`. -/
@[simp]
theorem nonabelianH1ToKottwitzSet_one : nonabelianH1ToKottwitzSet e he 1 = .mk _ 1 :=
  NonabelianH1.toTwistedConjClasses_one (modelInclusion_smul e he)

/-- **Naturality in `G`.** Let `φ : H →ₐc[E] H'` be a morphism of coordinate rings, that is, a
morphism `G' → G` of affine groups, and let `f : A' → A` be the map on points over `E^{ur}` which it
induces. Then the maps to `B(G')` and `B(G)` commute with the maps induced by `φ` and `f`. -/
theorem mapDomain_nonabelianH1ToKottwitzSet {H' : Type*} [Semiring H'] [HopfAlgebra E H']
    {A' : Type*} [Group A'] [TopologicalSpace A'] [MulDistribMulAction Gal(Unramified E/E) A']
    {e' : A' ≃* WithConv (H' →ₐ[E] Unramified E)}
    (he' : ∀ a, e' (unramifiedFrobenius E • a) = mapValue (unramifiedFrobenius E) (e' a))
    (φ : H →ₐc[E] H') (f : A' →ₜ* A) (hf : ∀ (g : Gal(Unramified E/E)) a, f (g • a) = g • f a)
    (h : ∀ a, e (f a) = BialgHom.mapDomain φ (e' a)) (x : NonabelianH1 Gal(Unramified E/E) A') :
    AlgHom.TwistedConjClasses.mapDomain _ φ (nonabelianH1ToKottwitzSet e' he' x) =
      nonabelianH1ToKottwitzSet e he
        (NonabelianH1.map (.id _) f (by simpa using hf) x) := by
  induction x using NonabelianH1.induction_on with | mk c =>
  rw [NonabelianH1.map_mk, nonabelianH1ToKottwitzSet_mk, nonabelianH1ToKottwitzSet_mk,
    AlgHom.TwistedConjClasses.mapDomain_mk, NonabelianH1.Cocycle.map_apply, h,
    BialgHom.mapDomain_mapValue_apply, ContinuousMonoidHom.id_toFun]

section Discrete

variable [DiscreteTopology A] [ContinuousSMul Gal(Unramified E/E) A]

/-- **`H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)` is injective.** -/
theorem nonabelianH1ToKottwitzSet_injective :
    Function.Injective (nonabelianH1ToKottwitzSet e he) :=
  NonabelianH1.toTwistedConjClasses_injective _
    topologicalClosure_zpowers_maximalUnramifiedFrobenius (modelInclusion_injective e)
    (periodicPts_subset_range_modelInclusion e)

/-- **The image of Galois cohomology in `B(G)`** consists of the classes of the `b ∈ G(Breve E)`
with `b * σ b * ⋯ * σ^(r - 1) b = 1` for some `r ≠ 0`. -/
theorem mem_range_nonabelianH1ToKottwitzSet_iff {x : KottwitzSet E H} :
    x ∈ Set.range (nonabelianH1ToKottwitzSet e he) ↔
      ∃ r ≠ 0, ∃ b, (mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm r b = 1 ∧
        .mk _ b = x :=
  NonabelianH1.mem_range_toTwistedConjClasses_iff _
    topologicalClosure_zpowers_maximalUnramifiedFrobenius
    (fun _ ↦ exists_dvd_orderOf_mk_maximalUnramifiedFrobenius E (AlgebraicClosure E))
    (modelInclusion_injective e) (periodicPts_subset_range_modelInclusion e)

end Discrete

end Points

/-! ### Commutative groups -/

section Commutative

section CommRing

/- This section restates the general results for the points of a commutative affine group over an
arbitrary commutative ring `B`. Over `Breve E` itself, unification does not identify the several
paths to the ring structure. -/

variable {R B H Γ A : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [Semiring H]
  [HopfAlgebra R H] [Coalgebra.IsCocomm R H] [Group Γ] [TopologicalSpace Γ] [CommGroup A]
  [TopologicalSpace A] [IsTopologicalGroup A] [MulDistribMulAction Γ A] {σ : B →ₐ[R] B} {φ : Γ}
  {i : A →* WithConv (H →ₐ[R] B)}

private noncomputable def pointsHom (hi : ∀ a, i (φ • a) = mapValue σ (i a)) :
    NonabelianH1 Γ A →* σ.TwistedConjClasses H :=
  NonabelianH1.toTwistedConjClassesHom φ i hi

private theorem pointsHom_apply (hi : ∀ a, i (φ • a) = mapValue σ (i a)) (x : NonabelianH1 Γ A) :
    pointsHom hi x = NonabelianH1.toTwistedConjClasses φ i hi x :=
  NonabelianH1.toTwistedConjClassesHom_apply hi x

private theorem isOfFinOrder_pointsHom [CompactSpace Γ] [DiscreteTopology A]
    (hi : ∀ a, i (φ • a) = mapValue σ (i a)) (x : NonabelianH1 Γ A) :
    IsOfFinOrder (pointsHom hi x) :=
  NonabelianH1.isOfFinOrder_toTwistedConjClassesHom hi x

end CommRing

variable {H : Type*} [Semiring H] [HopfAlgebra E H] [Coalgebra.IsCocomm E H]
  {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [MulDistribMulAction Gal(Unramified E/E) A]

/-- For a commutative affine group `G`, for instance a torus, the map
`H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)` as a group homomorphism. -/
noncomputable def nonabelianH1ToKottwitzSetHom (e : A ≃* WithConv (H →ₐ[E] Unramified E))
    (he : ∀ a, e (unramifiedFrobenius E • a) = mapValue (unramifiedFrobenius E) (e a)) :
    NonabelianH1 Gal(Unramified E/E) A →* KottwitzSet E H :=
  pointsHom (modelInclusion_smul e he)

variable {e : A ≃* WithConv (H →ₐ[E] Unramified E)}
  (he : ∀ a, e (unramifiedFrobenius E • a) = mapValue (unramifiedFrobenius E) (e a))

@[simp]
theorem nonabelianH1ToKottwitzSetHom_apply (x : NonabelianH1 Gal(Unramified E/E) A) :
    nonabelianH1ToKottwitzSetHom e he x = nonabelianH1ToKottwitzSet e he x :=
  pointsHom_apply (modelInclusion_smul e he) x

/-- For a commutative affine group `G`, the map `H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)` takes values
in the torsion subgroup. -/
theorem isOfFinOrder_nonabelianH1ToKottwitzSetHom [DiscreteTopology A]
    (x : NonabelianH1 Gal(Unramified E/E) A) :
    IsOfFinOrder (nonabelianH1ToKottwitzSetHom e he x) :=
  isOfFinOrder_pointsHom (modelInclusion_smul e he) x

end Commutative

/-! ### The general linear group -/

/-- **Hilbert's Theorem 90 for `GL_n` over `E^{ur}/E`**: `H¹(Gal(E^{ur}/E), GL_n(E^{ur}))` is
trivial. Here `A` is a discrete model of `GL_n(E^{ur})` with its Galois action. -/
theorem subsingleton_nonabelianH1_generalLinearGroup {n : ℕ} {A : Type*} [Group A]
    [TopologicalSpace A] [DiscreteTopology A] [MulDistribMulAction Gal(Unramified E/E) A]
    [ContinuousSMul Gal(Unramified E/E) A] (e : A ≃* GL (Fin n) (Unramified E))
    (he : ∀ a, e (unramifiedFrobenius E • a) =
      GeneralLinearGroup.map (unramifiedFrobenius E : Unramified E →+* Unramified E) (e a)) :
    Subsingleton (NonabelianH1 Gal(Unramified E/E) A) := by
  let e' := e.trans (GeneralLinear.pointsMulEquiv (R := E) n).symm
  have he' (a : A) :
      e' (unramifiedFrobenius E • a) = mapValue (unramifiedFrobenius E) (e' a) := by
    rw [← (GeneralLinear.pointsMulEquiv n).injective.eq_iff, GeneralLinear.pointsMulEquiv_mapValue]
    simp [e', he]
  refine subsingleton_of_forall_eq 1 fun x ↦ nonabelianH1ToKottwitzSet_injective he' ?_
  obtain ⟨r, hr, b, hb, hbx⟩ := (mem_range_nonabelianH1ToKottwitzSet_iff he').mp ⟨x, rfl⟩
  apply (GeneralLinear.twistedConjClassesEquiv n (frobenius E : Breve E →ₐ[E] Breve E)).injective
  rw [← hbx, nonabelianH1ToKottwitzSet_one, GeneralLinear.twistedConjClassesEquiv_mk,
    GeneralLinear.twistedConjClassesEquiv_mk, map_one]
  refine mk_eq_mk_one_of_twistedNorm_eq_one hr ?_
  have h := MonoidHom.map_twistedNorm
    ((GeneralLinear.pointsMulEquiv (R := E) (A := Breve E) n).toMonoidHom)
    (GeneralLinear.pointsMulEquiv_mapValue n (frobenius E : Breve E →ₐ[E] Breve E)) r b
  rw [hb, map_one] at h
  exact h.symm

end TauCeti.MaxUnramifiedCompletion
