/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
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
group homomorphism with values in the torsion subgroup of `B(G)`. For `G = GL_n` the image consists
of the class of `1` only, because a matrix `b` as above has all Newton slopes `0`. So for `G = G_m`
the image is the class with Newton point `0`, and not all of `B(G_m)`.

The group `G(E^{ur})` with its discrete topology and its Galois action is
`TauCeti.GaloisPoints E H E^{ur}`. Injectivity and the description of the image are proved when this
action is continuous, that is, when each point is fixed by an open subgroup. This holds when `H` is
of finite type over `E`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSet`: the map to `B(G)`.
* `TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSetHom`: this map as a homomorphism, for
  commutative `G`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.nonabelianH1ToKottwitzSet_injective`: the map is injective.
* `TauCeti.MaxUnramifiedCompletion.mem_range_nonabelianH1ToKottwitzSet_iff`: the image of the map.
* `exists_twistedNorm_eq_one_and_mk_eq_nonabelianH1ToKottwitzSet` in the namespace
  `TauCeti.MaxUnramifiedCompletion`: each value of the map is the class of some `b` with
  `b * σ b * ⋯ * σ^(r - 1) b = 1` for some `r ≠ 0`, also if the action is not continuous.
* `TauCeti.MaxUnramifiedCompletion.mapDomain_nonabelianH1ToKottwitzSet`: naturality in `G`.
* `TauCeti.MaxUnramifiedCompletion.mapValue_frobenius_mapValue_unramified`: the map from `G(E^{ur})`
  to `G(Breve E)` commutes with the Frobenius automorphisms.
* `TauCeti.MaxUnramifiedCompletion.isOfFinOrder_nonabelianH1ToKottwitzSetHom`: for commutative `G`,
  the values of the map have finite order.
* `TauCeti.MaxUnramifiedCompletion.range_nonabelianH1ToKottwitzSet_generalLinear`: for `G = GL_n`,
  the image of the map is the class of `1`.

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

variable {H : Type*} [Semiring H] [HopfAlgebra E H]

variable (E H) in
/-- The inclusion of `G(E^{ur})` into `G(Breve E)`. -/
private noncomputable abbrev pointsInclusion :
    GaloisPoints E H (Unramified E) →* WithConv (H →ₐ[E] Breve E) :=
  (mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E))).comp
    (GaloisPoints.equiv E H (Unramified E)).symm

variable (E H) in
private theorem pointsInclusion_injective : Function.Injective (pointsInclusion E H) :=
  (mapValue_injective (coe_toAlgHom E ▸ UniformSpace.Completion.coe_injective _)).comp
    (MulEquiv.injective _)

variable (E H) in
/-- A periodic point over `Breve E` is a point over `E^{ur}`. -/
private theorem periodicPts_subset_range_pointsInclusion :
    Function.periodicPts (mapValue (H := H) (frobenius E : Breve E →ₐ[E] Breve E)) ⊆
      Set.range (pointsInclusion E H) := by
  rw [MonoidHom.coe_comp, MonoidHom.coe_ofClass, (MulEquiv.surjective _).range_comp]
  refine periodicPts_mapValue_subset_range ?_ ?_
  · rw [coe_toAlgHom]
    exact UniformSpace.Completion.coe_injective _
  · rw [coe_toAlgHom]
    exact (periodicPts_frobenius E).subset

/-- The map `G(E^{ur}) → G(Breve E)` carries the action of the arithmetic Frobenius of `E^{ur}` to
that of the Frobenius of `Breve E`. -/
theorem mapValue_frobenius_mapValue_unramified (x : WithConv (H →ₐ[E] Unramified E)) :
    mapValue (frobenius E : Breve E →ₐ[E] Breve E)
        (mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E)) x) =
      mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E))
        (mapValue (unramifiedFrobenius E : Unramified E →ₐ[E] Unramified E) x) := by
  rw [mapValue_mapValue, mapValue_mapValue]
  congr 2
  ext x
  simp only [AlgHom.comp_apply, coe_toAlgHom]
  exact frobenius_coe x

variable (E H) in
/-- The inclusion of points intertwines the Frobenius endomorphisms. -/
private theorem pointsInclusion_smul (x : GaloisPoints E H (Unramified E)) :
    pointsInclusion E H (unramifiedFrobenius E • x) =
      mapValue (frobenius E) (pointsInclusion E H x) := by
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    GaloisPoints.equiv_symm_smul]
  exact (mapValue_frobenius_mapValue_unramified _).symm

/-- The inclusion of points is natural in `G`. -/
private theorem mapDomain_pointsInclusion {H' : Type*} [Semiring H'] [HopfAlgebra E H']
    (φ : H →ₐc[E] H') (x : GaloisPoints E H' (Unramified E)) :
    BialgHom.mapDomain φ (pointsInclusion E H' x) =
      pointsInclusion E H (GaloisPoints.map (Unramified E) φ x) := by
  obtain ⟨x, rfl⟩ := (GaloisPoints.equiv E H' (Unramified E)).surjective x
  rw [GaloisPoints.map_equiv, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    BialgHom.mapDomain_mapValue_apply]

variable (E H) in
/-- **From Galois cohomology to `B(G)`.** The map `H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)` sends the
class of a continuous cocycle `c` to the `σ`-conjugacy class of its value `c σ` at the arithmetic
Frobenius. -/
noncomputable def nonabelianH1ToKottwitzSet :
    NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E)) → KottwitzSet E H :=
  NonabelianH1.toTwistedConjClasses (unramifiedFrobenius E) (pointsInclusion E H)
    (pointsInclusion_smul E H)

@[simp]
theorem nonabelianH1ToKottwitzSet_mk
    (c : NonabelianH1.Cocycle Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) :
    nonabelianH1ToKottwitzSet E H (.mk c) =
      .mk _ (mapValue (IsScalarTower.toAlgHom E (Unramified E) (Breve E))
        ((GaloisPoints.equiv E H (Unramified E)).symm (c (unramifiedFrobenius E)))) :=
  NonabelianH1.toTwistedConjClasses_mk (pointsInclusion_smul E H) c

variable (E H) in
/-- The base point goes to the class of `1`. -/
@[simp]
theorem nonabelianH1ToKottwitzSet_one : nonabelianH1ToKottwitzSet E H 1 = .mk _ 1 :=
  NonabelianH1.toTwistedConjClasses_one (pointsInclusion_smul E H)

/-- **Naturality in `G`.** Let `φ : H →ₐc[E] H'` be a morphism of coordinate rings, that is, a
morphism `G' → G` of affine groups. Then the maps to `B(G')` and `B(G)` commute with the maps
induced by `φ`. -/
theorem mapDomain_nonabelianH1ToKottwitzSet {H' : Type*} [Semiring H'] [HopfAlgebra E H']
    (φ : H →ₐc[E] H')
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H' (Unramified E))) :
    AlgHom.TwistedConjClasses.mapDomain _ φ (nonabelianH1ToKottwitzSet E H' x) =
      nonabelianH1ToKottwitzSet E H
        (NonabelianH1.map (.id _) (GaloisPoints.map (Unramified E) φ) (by simp) x) := by
  rw [AlgHom.TwistedConjClasses.mapDomain_eq_map]
  exact (NonabelianH1.toTwistedConjClasses_map (pointsInclusion_smul E H')
    (pointsInclusion_smul E H) (.id _) rfl (GaloisPoints.map (Unramified E) φ) (by simp)
    (BialgHom.mapDomain φ) (BialgHom.mapValue_mapDomain φ _) (mapDomain_pointsInclusion φ) x).symm

/-- Each class from Galois cohomology is the class of some `b ∈ G(Breve E)` with
`b * σ b * ⋯ * σ^(r - 1) b = 1` for some `r ≠ 0`. The action on `G(E^{ur})` need not be continuous.
For a continuous action, `mem_range_nonabelianH1ToKottwitzSet_iff` has the converse. -/
theorem exists_twistedNorm_eq_one_and_mk_eq_nonabelianH1ToKottwitzSet
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) :
    ∃ r ≠ 0, ∃ b, (mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm r b = 1 ∧
      .mk _ b = nonabelianH1ToKottwitzSet E H x :=
  NonabelianH1.exists_twistedNorm_eq_one_and_mk_eq_toTwistedConjClasses
    (B := WithConv (H →ₐ[E] Breve E)) (pointsInclusion_smul E H) x

section ContinuousSMul

variable [ContinuousSMul Gal(Unramified E/E) (GaloisPoints E H (Unramified E))]

variable (E H) in
/-- **`H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)` is injective.** -/
theorem nonabelianH1ToKottwitzSet_injective :
    Function.Injective (nonabelianH1ToKottwitzSet E H) :=
  NonabelianH1.toTwistedConjClasses_injective _
    topologicalClosure_zpowers_maximalUnramifiedFrobenius (pointsInclusion_injective E H)
    (periodicPts_subset_range_pointsInclusion E H)

/-- **The image of Galois cohomology in `B(G)`** consists of the classes of the `b ∈ G(Breve E)`
with `b * σ b * ⋯ * σ^(r - 1) b = 1` for some `r ≠ 0`. -/
theorem mem_range_nonabelianH1ToKottwitzSet_iff {x : KottwitzSet E H} :
    x ∈ Set.range (nonabelianH1ToKottwitzSet E H) ↔
      ∃ r ≠ 0, ∃ b, (mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm r b = 1 ∧
        .mk _ b = x :=
  NonabelianH1.mem_range_toTwistedConjClasses_iff _
    topologicalClosure_zpowers_maximalUnramifiedFrobenius
    (fun _ ↦ exists_dvd_orderOf_mk_maximalUnramifiedFrobenius E (AlgebraicClosure E))
    (pointsInclusion_injective E H) (periodicPts_subset_range_pointsInclusion E H)

end ContinuousSMul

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

end CommRing

variable {H : Type*} [Semiring H] [HopfAlgebra E H] [Coalgebra.IsCocomm E H]

variable (E H) in
/-- For a commutative affine group `G`, for instance a torus, the map
`H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)` as a group homomorphism. -/
noncomputable def nonabelianH1ToKottwitzSetHom :
    NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E)) →* KottwitzSet E H :=
  pointsHom (pointsInclusion_smul E H)

@[simp]
theorem nonabelianH1ToKottwitzSetHom_apply
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) :
    nonabelianH1ToKottwitzSetHom E H x = nonabelianH1ToKottwitzSet E H x :=
  pointsHom_apply (pointsInclusion_smul E H) x

/-- For a commutative affine group `G`, the map `H¹(Gal(E^{ur}/E), G(E^{ur})) → B(G)` takes values
in the torsion subgroup. -/
theorem isOfFinOrder_nonabelianH1ToKottwitzSetHom
    (x : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E H (Unramified E))) :
    IsOfFinOrder (nonabelianH1ToKottwitzSetHom E H x) :=
  (nonabelianH1ToKottwitzSetHom E H).isOfFinOrder (NonabelianH1.isOfFinOrder x)

end Commutative

/-! ### The general linear group -/

/-- **The image of Galois cohomology in `B(GL_n)`** is the class of `1`. -/
theorem range_nonabelianH1ToKottwitzSet_generalLinear (n : ℕ) :
    Set.range (nonabelianH1ToKottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) =
      {.mk _ 1} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨1, nonabelianH1ToKottwitzSet_one E _⟩, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, b, hb, rfl⟩ := (mem_range_nonabelianH1ToKottwitzSet_iff (E := E)).mp hx
  apply (GeneralLinear.twistedConjClassesEquiv n (frobenius E : Breve E →ₐ[E] Breve E)).injective
  rw [GeneralLinear.twistedConjClassesEquiv_mk, GeneralLinear.twistedConjClassesEquiv_mk, map_one]
  refine twistedConjClassesMk_generalLinearGroup_eq_mk_one_of_twistedNorm_eq_one hr ?_
  have h := MonoidHom.map_twistedNorm
    ((GeneralLinear.pointsMulEquiv (R := E) (A := Breve E) n).toMonoidHom)
    (GeneralLinear.pointsMulEquiv_mapValue n (frobenius E : Breve E →ₐ[E] Breve E)) r b
  rw [hb, map_one] at h
  exact h.symm

end TauCeti.MaxUnramifiedCompletion
