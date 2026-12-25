/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Polynomial.LatticeChart
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic
import TauCeti.LinearAlgebra.Span.ScalarTower
import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic

/-!
# The polynomial Beilinson–Drinfeld Grassmannian of `GL_n`

Let `P` be a monic polynomial over a commutative ring `R`. Its zero locus is a relative effective
Cartier divisor of the affine line over `R`, finite over `R`. For a commutative `R`-algebra `A`, a
rank-`n` vector bundle on the affine line over `A` with a trivialization away from this divisor is
the same as a finite projective `A[X]`-lattice `Λ ⊆ A[X][1/P] ^ n`. The functor
`A ↦ {Λ ⊆ A[X][1/P] ^ n}` is the *polynomial Beilinson–Drinfeld Grassmannian* of `GL_n` at `P`,
`TauCeti.AffineGrassmannian.polynomialLatticeFunctor P n`. Coefficient maps act by base change of
lattices.

The lattices with `P ^ N A[X] ^ n ⊆ Λ ⊆ P ^ (-N) A[X] ^ n` form an increasing sequence of
subfunctors with union the whole functor, and the `N`-th one is the functor of points of the
projective `R`-scheme `TauCeti.AffineGrassmannian.polynomialLatticeChart (P ^ N) n`. Hence the
functor is an ind-projective ind-scheme over `R`, and in particular an fpqc sheaf
(`TauCeti.AffineGrassmannian.isIndProjectiveIndScheme_polynomialLatticeFunctor`). The test algebras
are arbitrary, and nothing is assumed about `P` beyond being monic: its roots may collide in
special fibres of `R`.

## Main declarations

* `TauCeti.AffineGrassmannian.PolynomialLattice`: the finite projective lattices in
  `A[X][1/P] ^ n`.
* `TauCeti.AffineGrassmannian.polynomialLatticeMap`: base change of such lattices, compatible with
  bounds, the standard lattice and the action of `GL_n(A[X][1/P])`.
* `TauCeti.AffineGrassmannian.polynomialLatticeFunctor`: the functor of lattices, with its neutral
  point `TauCeti.AffineGrassmannian.polynomialLatticeFunctorStandard`.
* `TauCeti.AffineGrassmannian.boundedPolynomialLatticeSubfunctorIso`: the lattices with poles
  bounded by `P ^ N` are the points of a projective scheme.
* `TauCeti.AffineGrassmannian.isIndProjectiveIndScheme_polynomialLatticeFunctor`: the functor of
  lattices is an ind-projective ind-scheme.
* `TauCeti.AffineGrassmannian.subsingleton_polynomialLattice_of_eq_one`: for `P = 1` the standard
  lattice is the only one.

## References

* B. Levin, *Local models for Weil-restricted groups*, arXiv:1412.7135v2, §4.1.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §§1.1
  and 3.1.
-/

public section

open CategoryTheory AlgebraicGeometry Matrix Polynomial

namespace TauCeti.AffineGrassmannian

universe u

variable {R : Type u} [CommRing R] (P : R[X])

/-- The ring `A[X][1/P]` of functions on the complement of the zero locus of `P` in the affine line
over an `R`-algebra `A`, for a polynomial `P` over `R`. -/
abbrev AwayRing (A : Type*) [CommRing A] [Algebra R A] : Type _ :=
  Localization.Away (P.map (algebraMap R A))

/-- The finite projective `A[X]`-lattices in `A[X][1/P] ^ n`, for a polynomial `P` over `R` and an
`R`-algebra `A`. -/
abbrev PolynomialLattice (n : ℕ) (A : Type*) [CommRing A] [Algebra R A] : Type _ :=
  ProjectiveLattice A[X] (AwayRing P A) (Fin n → AwayRing P A)

section CoefficientMap

variable {A B C : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C]
  [Algebra R C]

/-- For `P` monic, `A[X] → A[X][1/P]` is injective. -/
instance faithfulSMul_away_map [hP : Fact P.Monic] : FaithfulSMul A[X] (AwayRing P A) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr <| IsLocalization.injective _ <|
    Submonoid.powers_le.mpr (hP.out.map (algebraMap R A)).mem_nonZeroDivisors

/-- The ring homomorphism `A[X][1/P] → B[X][1/P]` applying `φ : A →ₐ[R] B` to coefficients. -/
noncomputable def awayPolynomialMap (φ : A →ₐ[R] B) : AwayRing P A →+* AwayRing P B :=
  IsLocalization.map _ (mapRingHom φ.toRingHom) (M := .powers (P.map (algebraMap R A)))
    (T := .powers (P.map (algebraMap R B))) <| Submonoid.powers_le.mpr <| by
      simp [Polynomial.map_map, Submonoid.mem_powers]

/-- The map `A[X][1/P] → B[X][1/P]` extends the coefficient map `A[X] → B[X]`. -/
@[simp]
theorem awayPolynomialMap_algebraMap (φ : A →ₐ[R] B) (p : A[X]) :
    awayPolynomialMap P φ (algebraMap A[X] _ p) = algebraMap B[X] _ (p.map φ.toRingHom) :=
  IsLocalization.map_eq _ p

/-- The identity of `A` induces the identity of `A[X][1/P]`. -/
@[simp]
theorem awayPolynomialMap_id : awayPolynomialMap P (AlgHom.id R A) = RingHom.id _ :=
  IsLocalization.ringHom_ext (.powers (P.map (algebraMap R A))) <| RingHom.ext fun p ↦ by simp

/-- The map induced by a composite is the composite of the induced maps. -/
theorem awayPolynomialMap_comp (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) :
    awayPolynomialMap P (ψ.comp φ) = (awayPolynomialMap P ψ).comp (awayPolynomialMap P φ) :=
  IsLocalization.ringHom_ext (.powers (P.map (algebraMap R A))) <| RingHom.ext fun p ↦ by
    simp [Polynomial.map_map, AlgHom.comp_toRingHom]

/-- The coordinatewise map `A[X][1/P] ^ n → B[X][1/P] ^ n` induced by `φ : A →ₐ[R] B`, semilinear
over `A[X] → B[X]`. -/
private noncomputable def awayPolynomialSemilinearMap (φ : A →ₐ[R] B) (n : ℕ) :
    (Fin n → AwayRing P A) →ₛₗ[mapRingHom φ.toRingHom] (Fin n → AwayRing P B) where
  toFun v := awayPolynomialMap P φ ∘ v
  map_add' v w := funext fun i ↦ by simp
  map_smul' p v := funext fun i ↦ by simp [Algebra.smul_def]

end CoefficientMap

section LatticeMap

variable {A B C : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C]
  [Algebra R C]

section Instances

attribute [local instance] Polynomial.algebra

variable (A B) [Algebra A B] [IsScalarTower R A B]

/-- The image in `B[X]` of a polynomial over `R` does not depend on whether it is computed through
`A[X]`. -/
private theorem algebraMap_map_eq_map (S : R[X]) :
    algebraMap A[X] B[X] (S.map (algebraMap R A)) = S.map (algebraMap R B) := by
  simpa only [algebraMap_def, coe_mapRingHom] using
    (IsScalarTower.algebraMap_apply R[X] A[X] B[X] S).symm

/-- The algebra structure of `B[X][1/P]` over `A[X][1/P]`, for an `A`-algebra `B`. -/
private noncomputable abbrev algebraAway : Algebra (AwayRing P A) (AwayRing P B) :=
  (awayPolynomialMap P (IsScalarTower.toAlgHom R A B)).toAlgebra

attribute [local instance] algebraAway

private theorem isScalarTower_away :
    IsScalarTower A[X] (AwayRing P A) (AwayRing P B) :=
  .of_algebraMap_eq fun p ↦ (IsScalarTower.algebraMap_apply A[X] B[X] _ p).trans
    (awayPolynomialMap_algebraMap P (IsScalarTower.toAlgHom R A B) p).symm

private theorem isLocalization_away :
    IsLocalization (Algebra.algebraMapSubmonoid B[X] (.powers (P.map (algebraMap R A))))
      (AwayRing P B) := by
  rw [Algebra.algebraMapSubmonoid_powers, algebraMap_map_eq_map]
  infer_instance

end Instances

attribute [local instance] Polynomial.algebra algebraAway isScalarTower_away isLocalization_away

variable {P} [Fact P.Monic] {n : ℕ} (φ : A →ₐ[R] B) (Λ : PolynomialLattice P n A)

/-- **Base change of lattices.** The image of an `A[X]`-lattice `Λ ⊆ A[X][1/P] ^ n` under a map
`φ : A →ₐ[R] B` of coefficients: the `B[X]`-span of the image of `Λ` in `B[X][1/P] ^ n`
(`TauCeti.AffineGrassmannian.toSubmodule_polynomialLatticeMap`). -/
noncomputable def polynomialLatticeMap : PolynomialLattice P n B :=
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower R A B := .of_algHom φ
  Λ.baseChange B[X] (.powers (P.map (algebraMap R A))) (.finitePow (Fin n) (.linearMap _ _))

/-- The base change of a lattice along `φ` is the span of its coordinatewise image. -/
@[simp]
theorem toSubmodule_polynomialLatticeMap :
    (polynomialLatticeMap φ Λ).toSubmodule =
      Submodule.span B[X] ((awayPolynomialMap P φ ∘ ·) '' Λ) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algHom φ
  exact ProjectiveLattice.toSubmodule_baseChange _ _ Λ

/-- Base change along the identity is the identity. -/
@[simp]
theorem polynomialLatticeMap_id : polynomialLatticeMap (AlgHom.id R A) Λ = Λ := by
  rw [← ProjectiveLattice.toSubmodule_inj, toSubmodule_polynomialLatticeMap,
    awayPolynomialMap_id]
  simpa using Submodule.span_eq Λ.toSubmodule

/-- Base change along a composite is the composite of the base changes. -/
theorem polynomialLatticeMap_comp (ψ : B →ₐ[R] C) :
    polynomialLatticeMap (ψ.comp φ) Λ = polynomialLatticeMap ψ (polynomialLatticeMap φ Λ) := by
  rw [← ProjectiveLattice.toSubmodule_inj]
  simp only [toSubmodule_polynomialLatticeMap, ← ProjectiveLattice.coe_toSubmodule]
  -- The coordinatewise map induced by `ψ` is semilinear.
  have h : (awayPolynomialMap P (ψ.comp φ) ∘ · : (Fin n → _) → Fin n → _) =
      awayPolynomialSemilinearMap P ψ n ∘ (awayPolynomialMap P φ ∘ ·) :=
    funext fun v ↦ funext fun i ↦ congr($(awayPolynomialMap_comp P φ ψ) (v i))
  rw [h, Set.image_comp]
  exact (Submodule.span_image_span (awayPolynomialSemilinearMap P ψ n) _).symm

variable {φ Λ}

/-- Base change preserves bounds: a lattice bounded by a polynomial over `R` stays bounded by it. -/
theorem isBoundedBy_polynomialLatticeMap {S : R[X]} (h : Λ.IsBoundedBy (S.map (algebraMap R A))) :
    (polynomialLatticeMap φ Λ).IsBoundedBy (S.map (algebraMap R B)) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algHom φ
  rw [← algebraMap_map_eq_map A B S]
  exact h.baseChange (.powers (P.map (algebraMap R A)))

variable (φ)

/-- Base change preserves the standard lattice. -/
@[simp]
theorem polynomialLatticeMap_standard :
    polynomialLatticeMap φ (.standard A[X] (AwayRing P A) (Fin n)) = .standard B[X] _ (Fin n) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algHom φ
  exact ProjectiveLattice.baseChange_standard (.powers (P.map (algebraMap R A))) (Fin n)

/-- Base change commutes with the action of the general linear group. -/
@[simp]
theorem polynomialLatticeMap_GL_smul (g : GL (Fin n) (AwayRing P A)) :
    polynomialLatticeMap φ (g • Λ) =
      GeneralLinearGroup.map (awayPolynomialMap P φ) g • polynomialLatticeMap φ Λ := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algHom φ
  exact ProjectiveLattice.baseChange_GL_smul (.powers (P.map (algebraMap R A))) g Λ

end LatticeMap

section Functor

variable [hP : Fact P.Monic] (n : ℕ)

omit hP in
/-- The polynomial `P ^ N` is invertible in `A[X][1/P]`. -/
theorem isUnit_algebraMap_awayRing_pow (A : Type*) [CommRing A] [Algebra R A] (N : ℕ) :
    IsUnit (algebraMap A[X] (AwayRing P A) ((P ^ N).map (algebraMap R A))) := by
  rw [Polynomial.map_pow, map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit _).pow N

attribute [local instance] Polynomial.algebra algebraAway isScalarTower_away isLocalization_away in
/-- **Naturality of the chart points.** The point of the base change of a lattice along `φ : A → B`
is the composite of the point of the lattice with `Spec B ⟶ Spec A`. -/
theorem polynomialLatticeChartEquiv_polynomialLatticeMap {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) {S : R[X]} (hS : S.Monic)
    (hA : IsUnit (algebraMap A[X] (AwayRing P A) (S.map (algebraMap R A))))
    (hB : IsUnit (algebraMap B[X] (AwayRing P B) (S.map (algebraMap R B))))
    (Λ : {Λ : PolynomialLattice P n A // Λ.IsBoundedBy (S.map (algebraMap R A))}) :
    (polynomialLatticeChartEquiv n hS hB
      ⟨polynomialLatticeMap φ Λ.val, isBoundedBy_polynomialLatticeMap Λ.property⟩).val =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (polynomialLatticeChartEquiv n hS hA Λ).val := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algHom φ
  exact polynomialLatticeChartEquiv_baseChange hS (.powers (P.map (algebraMap R A))) hA hB Λ _

/-- **The polynomial Beilinson–Drinfeld Grassmannian of `GL_n`.** For a monic polynomial `P` over
`R`, the functor of the finite projective `A[X]`-lattices in `A[X][1/P] ^ n` on commutative
`R`-algebras `A`, with maps given by base change. An abbreviation, so that the lattice structure is
available on its values. -/
noncomputable abbrev polynomialLatticeFunctor : CommAlgCat.{u} R ⥤ Type u where
  obj A := PolynomialLattice P n A
  map f := ↾polynomialLatticeMap f.hom
  map_id _ := ConcreteCategory.hom_ext _ _ fun Λ ↦ polynomialLatticeMap_id Λ
  map_comp f g := ConcreteCategory.hom_ext _ _ fun Λ ↦ polynomialLatticeMap_comp f.hom Λ g.hom

/-- A morphism of coefficient algebras acts by base change of lattices. -/
theorem polynomialLatticeFunctor_map_apply {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (Λ : (polynomialLatticeFunctor P n).obj A) :
    (polynomialLatticeFunctor P n).map f Λ = polynomialLatticeMap f.hom Λ :=
  (rfl)

/-- The standard lattice gives a point of the functor of lattices, natural in the coefficient
ring. -/
noncomputable def polynomialLatticeFunctorStandard :
    (Functor.const (CommAlgCat.{u} R)).obj PUnit ⟶ polynomialLatticeFunctor P n where
  app A := ↾fun _ ↦ .standard A[X] (AwayRing P A) (Fin n)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ ↦
    (polynomialLatticeMap_standard f.hom).symm

/-- The natural standard lattice evaluated at an algebra. -/
@[simp]
theorem polynomialLatticeFunctorStandard_app (A : CommAlgCat.{u} R) (x : PUnit) :
    dsimp% (polynomialLatticeFunctorStandard P n).app A x =
      .standard A[X] (AwayRing P A) (Fin n) :=
  (rfl)

/-- The subfunctor of lattices with `P ^ N A[X] ^ n ⊆ Λ ⊆ P ^ (-N) A[X] ^ n`. The body is exposed so
that its points can be used directly in `polynomialLatticeChartEquiv`. -/
@[expose] noncomputable def boundedPolynomialLatticeSubfunctor (N : ℕ) :
    Subfunctor (polynomialLatticeFunctor P n) where
  obj _ := {Λ | Λ.IsBoundedBy ((P ^ N).map (algebraMap R _))}
  map _ _ hΛ := isBoundedBy_polynomialLatticeMap hΛ

variable {P n}

/-- Membership in the bounded subfunctor is the pole bound `P ^ N`. -/
@[simp]
theorem mem_boundedPolynomialLatticeSubfunctor {N : ℕ} {A : CommAlgCat.{u} R}
    {Λ : (polynomialLatticeFunctor P n).obj A} :
    Λ ∈ (boundedPolynomialLatticeSubfunctor P n N).obj A ↔
      Λ.IsBoundedBy ((P ^ N).map (algebraMap R A)) :=
  Iff.rfl

variable (P n)

/-- The bounded subfunctors increase with the pole order. -/
theorem boundedPolynomialLatticeSubfunctor_monotone :
    Monotone (boundedPolynomialLatticeSubfunctor P n) := by
  intro N M h A Λ hΛ
  rw [mem_boundedPolynomialLatticeSubfunctor] at hΛ ⊢
  rw [← Nat.sub_add_cancel h, pow_add, Polynomial.map_mul]
  exact hΛ.mul_left _

/-- Every lattice has bounded pole order. -/
theorem iSup_boundedPolynomialLatticeSubfunctor :
    ⨆ N, boundedPolynomialLatticeSubfunctor P n N = ⊤ := by
  ext A Λ
  simp only [Subfunctor.iSup_obj, Subfunctor.top_obj, Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := Λ.exists_isBoundedBy (.powers (P.map (algebraMap R A)))
  exact ⟨N, mem_boundedPolynomialLatticeSubfunctor.mpr (by rwa [Polynomial.map_pow])⟩

/-- **The bounded lattices are the points of the chart.** The subfunctor of lattices with poles
bounded by `P ^ N` is isomorphic to the functor of points of the projective `R`-scheme
`polynomialLatticeChart (P ^ N) n`. Its component at `A` is `polynomialLatticeChartEquiv`. -/
noncomputable def boundedPolynomialLatticeSubfunctorIso (N : ℕ) :
    (boundedPolynomialLatticeSubfunctor P n N).toFunctor ≅
      opOp (CommAlgCat.{u} R) ⋙ (CommAlgCat.pointsFunctor R).obj
        (Over.mk (polynomialLatticeChartToSpec (P ^ N) n)) :=
  NatIso.ofComponents
    (fun A ↦ ((polynomialLatticeChartEquiv n (hP.out.pow N)
      (isUnit_algebraMap_awayRing_pow P A N)).trans (SchemePointTopology.overHomEquiv A
        (Over.mk (polynomialLatticeChartToSpec (P ^ N) n))).symm).toIso)
    fun f ↦ ConcreteCategory.hom_ext _ _ fun Λ ↦ Over.OverMorphism.ext <|
      (SchemePointTopology.overHomEquiv_symm_apply_left
        (X := Over.mk (polynomialLatticeChartToSpec (P ^ N) n)) _).trans <|
      (polynomialLatticeChartEquiv_polynomialLatticeMap P n f.hom _ _ _ Λ).trans <|
        congrArg (_ ≫ ·) (SchemePointTopology.overHomEquiv_symm_apply_left
          (X := Over.mk (polynomialLatticeChartToSpec (P ^ N) n)) (polynomialLatticeChartEquiv n
            (hP.out.pow N) (isUnit_algebraMap_awayRing_pow P _ N) Λ)).symm

/-- The morphism of schemes underlying the point of a bounded lattice is its chart point. -/
@[simp]
theorem boundedPolynomialLatticeSubfunctorIso_hom_app_left {N : ℕ} {A : CommAlgCat.{u} R}
    (Λ : (boundedPolynomialLatticeSubfunctor P n N).toFunctor.obj A) :
    dsimp% Over.Hom.left ((boundedPolynomialLatticeSubfunctorIso P n N).hom.app A Λ) =
      (polynomialLatticeChartEquiv n (hP.out.pow N) (isUnit_algebraMap_awayRing_pow P A N) Λ).val :=
  SchemePointTopology.overHomEquiv_symm_apply_left
    (X := Over.mk (polynomialLatticeChartToSpec (P ^ N) n)) _

/-- The bounded lattice of a point of the chart is the one given by the inverse of
`polynomialLatticeChartEquiv`. -/
@[simp]
theorem boundedPolynomialLatticeSubfunctorIso_inv_app {N : ℕ} {A : CommAlgCat.{u} R}
    (x : (algSpec (.of R)).obj (.op A) ⟶ Over.mk (polynomialLatticeChartToSpec (P ^ N) n)) :
    dsimp% (boundedPolynomialLatticeSubfunctorIso P n N).inv.app A x =
      (polynomialLatticeChartEquiv n (hP.out.pow N) (isUnit_algebraMap_awayRing_pow P A N)).symm
        ⟨x.left, Over.w x⟩ :=
  congrArg (polynomialLatticeChartEquiv n _ _).symm <| Subtype.ext
    (a1 := SchemePointTopology.overHomEquiv A
      (Over.mk (polynomialLatticeChartToSpec (P ^ N) n)) x)
    (SchemePointTopology.overHomEquiv_apply_val x)

/-- **The polynomial Beilinson–Drinfeld Grassmannian of `GL_n` is ind-projective.** For `P` monic
over an arbitrary commutative ring `R`, the functor `A ↦ {Λ ⊆ A[X][1/P] ^ n}` of finite projective
lattices is an ind-projective ind-scheme over `R`: it is the increasing union of the projective
schemes of lattices with poles bounded by `P ^ N`. -/
theorem isIndProjectiveIndScheme_polynomialLatticeFunctor :
    (unopUnop (CommAlgCat.{u} R) ⋙ polynomialLatticeFunctor P n).IsIndProjectiveIndScheme := by
  let S (N : ℕ) : Subfunctor (unopUnop (CommAlgCat.{u} R) ⋙ polynomialLatticeFunctor P n) :=
    { obj A := (boundedPolynomialLatticeSubfunctor P n N).obj A.unop.unop
      map f := (boundedPolynomialLatticeSubfunctor P n N).map f.unop.unop }
  have (N : ℕ) := isProjectiveOver_overMk_polynomialLatticeChart (n := n) (hP.out.pow N)
  refine Functor.isIndProjectiveIndScheme_of_iSup_eq_top (S := S)
    (fun N A ↦ boundedPolynomialLatticeSubfunctor_monotone P n N.le_succ A.unop.unop) ?_
    (X := fun N ↦ Over.mk (polynomialLatticeChartToSpec (P ^ N) n)) fun N ↦
      (Functor.isoWhiskerLeft (unopUnop (CommAlgCat.{u} R))
        (boundedPolynomialLatticeSubfunctorIso P n N)).symm
  ext A Λ
  have h := congr(Λ ∈ $(iSup_boundedPolynomialLatticeSubfunctor P n).obj A.unop.unop)
  rw [Subfunctor.iSup_obj] at h ⊢
  exact Iff.of_eq h

variable {P} in
omit hP in
/-- For `P = 1` there is only one lattice, the standard one: a trivialization away from the empty
divisor is global. -/
theorem subsingleton_polynomialLattice_of_eq_one (h : P = 1) (A : Type*) [CommRing A]
    [Algebra R A] : Subsingleton (PolynomialLattice P n A) := by
  subst h
  have : Fact (1 : R[X]).Monic := ⟨monic_one⟩
  refine subsingleton_of_forall_eq (.standard A[X] (AwayRing 1 A) (Fin n)) fun Λ ↦ ?_
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ :=
    Λ.exists_isBoundedBy (.powers ((1 : R[X]).map (algebraMap R A)))
  exact ProjectiveLattice.isBoundedBy_one_iff.mp (by simpa using hN)

end Functor

end TauCeti.AffineGrassmannian
