/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.RingTheory.Pure.Basic

/-!
# Functoriality of the diagonalizable group in the abelian group

`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic` computes the functor of points of the
diagonalizable group `D(G) = Spec R[G]`: for every commutative `R`-algebra `A`, the
convolution group of `R`-algebra maps `R[G] →ₐ[R] A` is the character group `G →* Aˣ`. This
file records the remaining variance, making `D` into a **contravariant functor** on commutative
groups: a group homomorphism `φ : G →* G'` induces a homomorphism of group functors
`D(φ) : D(G') → D(G)`, and under the character identification this is just **precomposition**
`χ ↦ χ ∘ φ` of characters.

Concretely `φ` induces, by `MonoidAlgebra.mapDomainBialgHom`, the bialgebra map
`R[G] →ₐc[R] R[G']`, which `BialgHom.mapDomain` turns into a monoid homomorphism
`WithConv (R[G'] →ₐ[R] A) →* WithConv (R[G] →ₐ[R] A)` of convolution groups. The headline
calculation `pointsMulEquiv_pointsMap` says this monoid homomorphism is intertwined by
`pointsMulEquiv` with precomposition by `φ` on character groups, so the contravariant functor
`G ↦ D(G)` agrees on points with the contravariant functor `G ↦ (G →* Aˣ)`. This is the
on-points half of the anti-equivalence `M ↦ D(M)`.

## Main declarations

* `TauCeti.DiagonalizableGroup.pointsMap`: the homomorphism of convolution groups of points
  induced by a group homomorphism `φ : G →* G'`, contravariantly.
* `TauCeti.DiagonalizableGroup.pointsMap_id`, `TauCeti.DiagonalizableGroup.pointsMap_comp`:
  the contravariant functoriality of `pointsMap`.
* `TauCeti.DiagonalizableGroup.mapValue_pointsMap`: `pointsMap` is natural in the value
  algebra, commuting with `AlgHom.mapValue`.
* `TauCeti.DiagonalizableGroup.charOfPoint_comp`: reading off the character of a precomposed
  point is precomposition of the character by `φ`.
* `TauCeti.DiagonalizableGroup.pointsMulEquiv_pointsMap`: the points homomorphism is
  intertwined by `pointsMulEquiv` with precomposition of characters by `φ`.
* `TauCeti.DiagonalizableGroup.mem_range_pointsMap_iff`: for surjective `φ`, a point of `D(G)` comes
  from `D(G')` exactly when its character is trivial on the kernel of `φ`.
* `TauCeti.DiagonalizableGroup.twistedNorm_pointsMap_ofConv_single`: the values of the characters at
  twisted norms of points.
* `BialgHom.mapDomain_pointsMap` and `BialgHom.twistedNorm_mapDomain`: an equivariant homomorphism
  `D(G) → Spec H` is equivariant on points and compatible with twisted norms.
* `TauCeti.DiagonalizableGroup.groupLikePoint`: the point of `D(G)` with values in `B[G']` given by
  a homomorphism `G → G'`.
* `TauCeti.DiagonalizableGroup.mapValue_groupLikePoint`: every point of `D(G')` with values in a
  `B`-algebra is an image of the universal one, `groupLikePoint R B (.id G')`.
* `TauCeti.DiagonalizableGroup.mapValue_mapAlgHom_groupLikePoint`: the point of `f : G → G'` is
  compatible with homomorphisms `B → A` of `R`-algebras.
* `TauCeti.DiagonalizableGroup.toConv_mapDomainBialgHom_pow_comp`: the homomorphisms to an affine
  group obtained from `D(φ ^ n)` are the `n`-th powers of those obtained from `D(φ)`.
* `BialgHom.isCentralPoint_mapDomainBialgHom_comp_iff`: for injective `φ`, a homomorphism
  `D(G) → H` to an affine group is central if and only if its composite with `D(φ)` is central.

## References

The group-algebra bialgebra functoriality `MonoidAlgebra.mapDomainBialgHom` is Mathlib's
(`Mathlib.RingTheory.Bialgebra.MonoidAlgebra`). The convolution-group functoriality in the
coordinate Hopf algebra is Tau Ceti's `BialgHom.mapDomain`
(`TauCeti.Algebra.AlgebraicGroup.Hopf.Map`).
-/

public section

open WithConv

namespace TauCeti

universe u v w w' w''

namespace DiagonalizableGroup

variable {R : Type u} {A : Type v} {G : Type w} {G' : Type w'} {G'' : Type w''}
variable [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [CommGroup G] [CommGroup G'] [CommGroup G'']

/-- **The diagonalizable group is contravariant in the abelian group.** A group homomorphism
`φ : G →* G'` induces, by pre-composition with the bialgebra map `R[G] →ₐc[R] R[G']`, a
homomorphism of convolution groups of points `D(G')(A) → D(G)(A)`. -/
@[expose] noncomputable def pointsMap (φ : G →* G') :
    WithConv (MonoidAlgebra R G' →ₐ[R] A) →* WithConv (MonoidAlgebra R G →ₐ[R] A) :=
  BialgHom.mapDomain (MonoidAlgebra.mapDomainBialgHom R φ)

/-- `pointsMap φ` acts by pre-composition with the induced bialgebra map. -/
@[simp]
theorem pointsMap_apply (φ : G →* G') (f : WithConv (MonoidAlgebra R G' →ₐ[R] A)) :
    pointsMap (A := A) φ f =
      toConv (f.ofConv.comp
        (MonoidAlgebra.mapDomainBialgHom R φ : MonoidAlgebra R G →ₐ[R] MonoidAlgebra R G')) :=
  BialgHom.mapDomain_apply _ _

/-- Pre-composition by the identity homomorphism is the identity on points. -/
@[simp]
theorem pointsMap_id :
    (pointsMap (MonoidHom.id G) :
        WithConv (MonoidAlgebra R G →ₐ[R] A) →* WithConv (MonoidAlgebra R G →ₐ[R] A)) =
      MonoidHom.id _ := by
  rw [pointsMap, MonoidAlgebra.mapDomainBialgHom_id, BialgHom.mapDomain_id]

/-- **Contravariant functoriality.** Pre-composition by a composite homomorphism is the
composite of the induced points homomorphisms, in the opposite order. -/
theorem pointsMap_comp (φ : G →* G') (ψ : G' →* G'') :
    (pointsMap (A := A) (ψ.comp φ) :
        WithConv (MonoidAlgebra R G'' →ₐ[R] A) →* WithConv (MonoidAlgebra R G →ₐ[R] A)) =
      (pointsMap (R := R) (A := A) φ).comp (pointsMap (R := R) (A := A) ψ) := by
  rw [pointsMap, pointsMap, pointsMap, MonoidAlgebra.mapDomainBialgHom_comp,
    BialgHom.mapDomain_comp]

/-- **Naturality in the value algebra.** The contravariant points homomorphism `pointsMap φ`
commutes with the value-algebra functoriality `AlgHom.mapValue χ`: pre-composition by the
induced bialgebra map and post-composition by `χ : A →ₐ[R] B` may be applied in either order.
This makes `pointsMap φ` a natural transformation of functors of points. -/
theorem mapValue_pointsMap {B : Type*} [CommSemiring B] [Algebra R B] (φ : G →* G')
    (χ : A →ₐ[R] B) :
    (pointsMap (A := B) φ).comp (AlgHom.mapValue (H := MonoidAlgebra R G') χ) =
      (AlgHom.mapValue (H := MonoidAlgebra R G) χ).comp (pointsMap (A := A) φ) := by
  rw [pointsMap, pointsMap]
  exact BialgHom.mapValue_mapDomain (MonoidAlgebra.mapDomainBialgHom R φ) χ

/-- Reading off the character of a point pre-composed by the induced bialgebra map is the
character of the original point pre-composed by `φ`. -/
@[simp]
theorem charOfPoint_comp {G G' : Type*} [Group G] [Group G'] (φ : G →* G')
    (f : MonoidAlgebra R G' →ₐ[R] A) :
    charOfPoint (f.comp
        (MonoidAlgebra.mapDomainBialgHom R φ : MonoidAlgebra R G →ₐ[R] MonoidAlgebra R G')) =
      (charOfPoint f).comp φ := by
  ext g
  rw [charOfPoint_apply_coe, AlgHom.comp_apply, MonoidHom.comp_apply, charOfPoint_apply_coe,
    BialgHom.coe_toAlgHom (MonoidAlgebra.mapDomainBialgHom R φ),
    MonoidAlgebra.mapDomainBialgHom, _root_.BialgHom.ofAlgHom_apply,
    MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

/-- **The points homomorphism is precomposition of characters.** Under the identification of
points of `D(G)` with characters of `G`, the homomorphism `pointsMap φ` induced by
`φ : G →* G'` is intertwined with precomposition `χ ↦ χ ∘ φ` of characters. -/
theorem pointsMulEquiv_pointsMap (φ : G →* G') (f : WithConv (MonoidAlgebra R G' →ₐ[R] A)) :
    pointsMulEquiv (pointsMap (A := A) φ f) = (pointsMulEquiv f).comp φ := by
  rw [pointsMap_apply, pointsMulEquiv_apply, ofConv_toConv, pointsMulEquiv_apply, charOfPoint_comp]

/-- If `φ` is surjective, then the induced contravariant map on diagonalizable-group points is
injective. Under the character identification this is injectivity of precomposition by a
surjective homomorphism. -/
theorem pointsMap_injective (φ : G →* G') (hφ : Function.Surjective φ) :
    Function.Injective (pointsMap (R := R) (A := A) φ) := by
  intro f g hfg
  apply (pointsMulEquiv (R := R) (A := A) (G := G')).injective
  have hchar : (pointsMulEquiv f).comp φ = (pointsMulEquiv g).comp φ := by
    rw [← pointsMulEquiv_pointsMap, ← pointsMulEquiv_pointsMap, hfg]
  exact DFunLike.coe_injective
    (hφ.injective_comp_right (funext fun x => DFunLike.congr_fun hchar x))

/-- Mapping the point attached to a character is precomposition of that character by `φ`. -/
theorem pointsMap_pointsMulEquiv_symm_apply (φ : G →* G') (χ : G' →* Aˣ) :
    pointsMap (R := R) (A := A) φ ((pointsMulEquiv (R := R) (A := A) (G := G')).symm χ) =
      (pointsMulEquiv (R := R) (A := A) (G := G)).symm (χ.comp φ) := by
  apply (pointsMulEquiv (R := R) (A := A) (G := G)).injective
  rw [pointsMulEquiv_pointsMap]
  rw [(pointsMulEquiv (R := R) (A := A) (G := G')).apply_symm_apply χ]
  exact ((pointsMulEquiv (R := R) (A := A) (G := G)).apply_symm_apply (χ.comp φ)).symm

/-- **The image of `D(G')` in `D(G)`.** If `φ : G →* G'` is surjective, so that `D(G')` is a closed
subgroup of `D(G)`, then a point of `D(G)` comes from `D(G')` exactly when its character is trivial
on the kernel of `φ`. -/
theorem mem_range_pointsMap_iff {φ : G →* G'} (hφ : Function.Surjective φ)
    {f : WithConv (MonoidAlgebra R G →ₐ[R] A)} :
    f ∈ (pointsMap φ).range ↔ φ.ker ≤ (charOfPoint f.ofConv).ker := by
  constructor
  · rintro ⟨s, rfl⟩ x hx
    rw [MonoidHom.mem_ker, ← pointsMulEquiv_apply, pointsMulEquiv_pointsMap, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hx, map_one]
  · intro h
    refine ⟨pointsMulEquiv.symm (φ.liftOfSurjective hφ ⟨charOfPoint f.ofConv, h⟩), ?_⟩
    rw [pointsMap_pointsMulEquiv_symm_apply, MonoidHom.liftOfRightInverse_comp,
      MulEquiv.symm_apply_eq, pointsMulEquiv_apply]

/-- **Powers of homomorphisms of characters are powers of points.** Let `ν : D(G) → Spec A` be a
homomorphism to an affine group, given by its coordinate map `A → R[G]`. For `φ : G → H`, the
composite of `ν` with the homomorphism `D(H) → D(G)` attached to `φ ^ n` is the `n`-th power of the
composite of `ν` with the one attached to `φ`, in the monoid of `R[H]`-valued points of `Spec A`.
The bialgebra `A` need not be cocommutative. -/
theorem toConv_mapDomainBialgHom_pow_comp {R G H A : Type*} [CommSemiring R] [Monoid G]
    [CommMonoid H] [Semiring A] [Bialgebra R A] (φ : G →* H)
    (ν : A →ₐc[R] MonoidAlgebra R G) (n : ℕ) :
    toConv ((MonoidAlgebra.mapDomainBialgHom R (φ ^ n)).comp ν : A →ₐ[R] MonoidAlgebra R H) =
      toConv ((MonoidAlgebra.mapDomainBialgHom R φ).comp ν : A →ₐ[R] MonoidAlgebra R H) ^ n := by
  have h := congrArg (fun f ↦ toConv (f.ofConv : MonoidAlgebra R G →ₐ[R] MonoidAlgebra R H))
    (MonoidAlgebra.toConv_mapDomainBialgHom_pow R φ n)
  rw [BialgHom.toAlgHom_convPow] at h
  have hν := congrArg (BialgHom.mapDomain ν) h
  rw [map_pow] at hν
  simpa using hν

/-- The homomorphisms of points induced by an isomorphism and its inverse are inverse to each
other. -/
-- Not `@[simp]`: `pointsMap_apply` already simplifies the left-hand side.
theorem pointsMap_pointsMap_symm (e : G ≃* G') (f : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    pointsMap e.toMonoidHom (pointsMap e.symm.toMonoidHom f) = f := by
  rw [← MonoidHom.comp_apply, ← pointsMap_comp, e.toMonoidHom_eq_coe, e.symm.toMonoidHom_eq_coe,
    e.toMonoidHom_symm_comp_toMonoidHom, pointsMap_id, MonoidHom.id_apply]

/-- The homomorphisms of points induced by the inverse of an isomorphism and by the isomorphism are
inverse to each other. -/
-- Not `@[simp]`: `pointsMap_apply` already simplifies the left-hand side.
theorem pointsMap_symm_pointsMap (e : G ≃* G') (f : WithConv (MonoidAlgebra R G' →ₐ[R] A)) :
    pointsMap e.symm.toMonoidHom (pointsMap e.toMonoidHom f) = f := by
  simpa only [MulEquiv.symm_symm] using pointsMap_pointsMap_symm e.symm f

/-! ### Twisted norms -/

/-- The character `x` takes the twisted norm of a point `t` of `D(G)`, for the endomorphism of
`D(G)` induced by `f`, to the value at `t` of the twisted norm of `x` for `f`. -/
theorem twistedNorm_pointsMap_ofConv_single (f : G →* G) (n : ℕ)
    (t : WithConv (MonoidAlgebra R G →ₐ[R] A)) (x : G) :
    ((pointsMap f).twistedNorm n t).ofConv (.single x 1) =
      t.ofConv (.single (f.twistedNorm n x) 1) := by
  induction n generalizing x with
  | zero => simp [← MonoidAlgebra.one_def]
  | succ n ih =>
    rw [MonoidHom.twistedNorm_succ, MonoidAlgebra.convMul_algHom_single_one, pointsMap_apply,
      MonoidHom.twistedNorm_succ, ← one_mul (1 : R), ← MonoidAlgebra.single_mul_single, map_mul,
      one_mul]
    simp [ih, MonoidHom.map_twistedNorm f (τ := f) (τ' := f) fun _ ↦ rfl]

section MapDomain

variable {H : Type*} [Semiring H] [Bialgebra R H] {π : H →ₐc[R] MonoidAlgebra R G} {σ : H →ₐc[R] H}
  {f : G →* G} (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)

include hσ

/-- If an endomorphism `σ` of `Spec H` induces the endomorphism of `D(G)` given by `f`, along a
homomorphism `D(G) → Spec H`, then this homomorphism is equivariant on points. -/
theorem _root_.BialgHom.mapDomain_pointsMap (t : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    π.mapDomain (pointsMap f t) = σ.mapDomain (π.mapDomain t) := by
  rw [pointsMap, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    ← BialgHom.mapDomain_comp, hσ]

/-- A homomorphism `D(G) → Spec H` that is equivariant for `f` and `σ` is compatible with twisted
norms of points. -/
theorem _root_.BialgHom.twistedNorm_mapDomain (n : ℕ) (t : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    σ.mapDomain.twistedNorm n (π.mapDomain t) = π.mapDomain ((pointsMap f).twistedNorm n t) :=
  (π.mapDomain.map_twistedNorm (BialgHom.mapDomain_pointsMap hσ) n t).symm

end MapDomain

/-! ### Points with values in a group algebra -/

section GroupLikePoint

variable (R) (B : Type*) [CommSemiring B] [Algebra R B]

/-- A homomorphism `f : G → G'` of commutative groups gives a point of `D(G)` with values in
`B[G']`: the character `g` takes the value `f g`. For `f = id` this is the universal point among
those with values in `B`-algebras, see `TauCeti.DiagonalizableGroup.mapValue_groupLikePoint`. For
`B = R` it is the homomorphism `R[G] → R[G']` induced by `f`, see
`TauCeti.DiagonalizableGroup.groupLikePoint_self`. -/
noncomputable def groupLikePoint (f : G →* G') :
    WithConv (MonoidAlgebra R G →ₐ[R] MonoidAlgebra B G') :=
  pointsMulEquiv.symm ((MonoidAlgebra.of B G').toHomUnits.comp f)

/-- The character of `G` that belongs to the point of `f` is `f`, with values in the group elements
of `B[G']`. -/
-- Not `@[simp]`: `pointsMulEquiv_apply` already simplifies the left-hand side.
theorem pointsMulEquiv_groupLikePoint_apply (f : G →* G') (g : G) :
    (pointsMulEquiv (groupLikePoint R B f) g : MonoidAlgebra B G') = .single (f g) 1 := by
  rw [groupLikePoint, MulEquiv.apply_symm_apply, MonoidHom.comp_apply, MonoidHom.coe_toHomUnits,
    MonoidAlgebra.of_apply]

/-- The point of `f` maps `r g` to `r f(g)`, for `r` in `R` and `g` in `G`. -/
@[simp]
theorem groupLikePoint_ofConv_single (f : G →* G') (g : G) (r : R) :
    (groupLikePoint R B f).ofConv (.single g r) = .single (f g) (algebraMap R B r) := by
  rw [groupLikePoint, pointsMulEquiv_symm_apply, ofConv_toConv, point_single, MonoidHom.comp_apply,
    MonoidHom.coe_toHomUnits, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
    Algebra.algebraMap_eq_smul_one]

/-- For `B = R` the point of `f` is the homomorphism `R[G] → R[G']` induced by `f`. -/
-- Not `@[simp]`: `groupLikePoint` is the simp normal form, with its own evaluation lemma.
theorem groupLikePoint_self (f : G →* G') :
    groupLikePoint R R f = toConv (MonoidAlgebra.mapDomainAlgHom R R f) := by
  refine WithConv.ofConv_injective ?_
  ext g
  simp

/-- The point of the identity of `G`, with values in `R[G]`, is the identity of `R[G]`. -/
@[simp]
theorem groupLikePoint_id : groupLikePoint R R (.id G) = toConv (AlgHom.id R _) := by
  rw [groupLikePoint_self, MonoidAlgebra.mapDomainAlgHom_id]

/-- The homomorphism of points induced by `g` maps the point of `f` to the point of `f ∘ g`. -/
-- Not `@[simp]`: `pointsMap_apply` already simplifies the left-hand side.
theorem pointsMap_groupLikePoint (f : G' →* G'') (g : G →* G') :
    pointsMap g (groupLikePoint R B f) = groupLikePoint R B (f.comp g) := by
  rw [groupLikePoint, pointsMap_pointsMulEquiv_symm_apply, groupLikePoint, MonoidHom.comp_assoc]

/-- Every point is an image of the universal point: a point `t` of `D(G')` with values in a
`B`-algebra `A` gives a homomorphism `B[G'] → A` of `B`-algebras, by the character of `t`. It maps
the point of `id` to `t`, and the point of `f : G → G'` to the image of `t` in `D(G)`. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side.
theorem mapValue_groupLikePoint [Algebra B A] [IsScalarTower R B A] (f : G →* G')
    (t : WithConv (MonoidAlgebra R G' →ₐ[R] A)) :
    AlgHom.mapValue ((point (R := B) (charOfPoint t.ofConv)).restrictScalars R)
      (groupLikePoint R B f) = pointsMap f t := by
  refine WithConv.ofConv_injective ?_
  ext g
  simp

/-- A homomorphism `φ : B → A` of `R`-algebras maps the point of `f` with values in `B[G']` to the
point of `f` with values in `A[G']`. -/
-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side.
theorem mapValue_mapAlgHom_groupLikePoint (φ : B →ₐ[R] A) (f : G →* G') :
    AlgHom.mapValue (MonoidAlgebra.mapAlgHom G' φ) (groupLikePoint R B f) =
      groupLikePoint R A f := by
  refine WithConv.ofConv_injective ?_
  ext g
  simp

/-- If `B` is nonzero, then a homomorphism `G → G'` is determined by its point with values in
`B[G']`. -/
theorem groupLikePoint_injective [Nontrivial B] :
    Function.Injective (groupLikePoint R B : (G →* G') → _) := fun f f' h ↦ by
  ext g
  have h1 := congrArg (fun t ↦ t.ofConv (.single g 1)) h
  simp only [groupLikePoint_ofConv_single, map_one] at h1
  exact MonoidAlgebra.single_left_injective one_ne_zero h1

/-- For an `S`-algebra `B`, the points of `f` over `R` and over `S` agree on `R[G]`. -/
theorem groupLikePoint_ofConv_mapAlgHom {S : Type*} [CommSemiring S] [Algebra R S] [Algebra S B]
    [IsScalarTower R S B] (f : G →* G') (z : MonoidAlgebra R G) :
    (groupLikePoint S B f).ofConv (MonoidAlgebra.mapAlgHom G (Algebra.ofId R S) z) =
      (groupLikePoint R B f).ofConv z := by
  have h : ((groupLikePoint S B f).ofConv.restrictScalars R).comp
      (MonoidAlgebra.mapAlgHom G (Algebra.ofId R S)) = (groupLikePoint R B f).ofConv := by
    ext g
    simp
  rw [← h, AlgHom.comp_apply, AlgHom.restrictScalars_apply]

end GroupLikePoint

end DiagonalizableGroup

/-- An injective map of character groups does not change whether a composite `D(Y) → D(X) → G` is
central. Here `G` may be an affine monoid, and `X` and `Y` commutative monoids. -/
theorem _root_.BialgHom.isCentralPoint_mapDomainBialgHom_comp_iff {R H X Y : Type*} [CommRing R]
    [CommRing H] [Bialgebra R H] [CommMonoid X] [CommMonoid Y] (π : H →ₐc[R] MonoidAlgebra R X)
    {f : X →* Y} (hf : Function.Injective f) :
    HopfAlgebra.IsCentralPoint
        (toConv ((MonoidAlgebra.mapDomainBialgHom R f).comp π).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (toConv π.toAlgHom) := by
  -- The restriction of coefficients along `f` is a linear left inverse.
  rw [← HopfAlgebra.isCentralPoint_mapValue_iff_of_rTensor_injective
    ((LinearMap.isPure_of_comp_eq_id
      (MonoidAlgebra.comapDomainLinearMap_comp_mapDomainBialgHom f hf)).rTensor_injective H)
    (g := toConv π.toAlgHom), AlgHom.mapValue_apply, ofConv_toConv, BialgHom.comp_toAlgHom]

end TauCeti
