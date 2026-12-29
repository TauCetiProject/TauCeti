/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Basic
public import TauCeti.Algebra.Module.ProjectiveLattice.Determinant
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.LatticeChart

/-!
# The functor of Laurent-series lattices

Over a commutative ring `R`, the lattice functor of `GL_n` sends a commutative `R`-algebra `A`
to the type of finite projective `A⟦X⟧`-lattices in `A⸨X⸩ⁿ`, and a coefficient map to base
change of lattices. Its bounded subfunctors form an increasing family with union the whole
functor. The loop matrices act naturally on lattices, and the standard lattice is natural in
the coefficient algebra.

Base change preserves the ranks of quotients of lattices
(`TauCeti.AffineGrassmannian.rankAtStalk_relQuotient_latticeMap`), and the point of a Grassmannian
given by a bounded lattice of constant colength is natural
(`TauCeti.AffineGrassmannian.boundedGrassmannianPoint_latticeMap`).

We use Mathlib's localization algebra structure of Laurent series over power series and
coefficientwise maps between series over different coefficient rings, as in `latticeChartEquiv`.
The loop group acts through its existing identification with matrices using the coefficientwise
base-ring algebra structure of Laurent series. The construction works over arbitrary commutative
test algebras, including nonreduced ones.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

open CategoryTheory AlgebraicGeometry Matrix
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable {R : Type u} [CommRing R] (n : ℕ)

attribute [local instance] ProjectiveLattice.instAlgebraPowerSeries
  ProjectiveLattice.instAlgebraLaurentSeries
  ProjectiveLattice.instIsScalarTowerPowerSeriesLaurentSeries
  ProjectiveLattice.instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

/-- Base change of a Laurent-series lattice along a morphism of coefficient algebras. -/
noncomputable def latticeMap {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)) :
    ProjectiveLattice B⟦X⟧ B⸨X⸩ (Fin n → B⸨X⸩) :=
  letI := f.hom.toRingHom.toAlgebra
  Λ.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
    (.finitePow (Fin n) (.linearMap A⸨X⸩ B⸨X⸩))

/-- The lattice map is base change for the coefficient algebra induced by the morphism. -/
theorem latticeMap_eq_baseChange {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)) :
    latticeMap n f Λ =
      (letI := f.hom.toRingHom.toAlgebra
       Λ.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
         (.finitePow (Fin n) (.linearMap A⸨X⸩ B⸨X⸩))) := (rfl)

/-- The submodule underlying a lattice after base change is the power-series span of its
coefficientwise image. -/
@[simp] theorem toSubmodule_latticeMap {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)) :
    (latticeMap n f Λ).toSubmodule = Submodule.span B⟦X⟧
      ((fun v : Fin n → A⸨X⸩ ↦ fun i ↦ HahnSeries.mapRingHom f.hom.toRingHom (v i)) '' Λ) := by
  let := f.hom.toRingHom.toAlgebra
  exact ProjectiveLattice.toSubmodule_baseChange (Submonoid.powers (PowerSeries.X : A⟦X⟧))
    (.finitePow (Fin n) (.linearMap A⸨X⸩ B⸨X⸩)) Λ

/-- The coefficientwise image of a vector of a lattice lies in the base change of the lattice. -/
theorem mapRingHom_mem_latticeMap {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)} {v : Fin n → A⸨X⸩} (hv : v ∈ Λ) :
    (fun i ↦ HahnSeries.mapRingHom f.hom.toRingHom (v i)) ∈ latticeMap n f Λ := by
  rw [← ProjectiveLattice.mem_toSubmodule, toSubmodule_latticeMap]
  exact Submodule.subset_span ⟨v, hv, rfl⟩

/-- A lower bound for minors of vectors in the base change of a lattice only has to be checked on
the images of the vectors of the lattice. -/
theorem det_mem_lattice_of_mem_latticeMap {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : ℤ} {c : κ → Fin n}
    (h : ∀ w : κ → Fin n → A⸨X⸩, (∀ a, w a ∈ Λ) →
      HahnSeries.mapRingHom f.hom.toRingHom (of fun a b ↦ w a (c b)).det ∈
        LaurentSeries.lattice B B m)
    {v : κ → Fin n → B⸨X⸩} (hv : ∀ a, v a ∈ latticeMap n f Λ) :
    (of fun a b ↦ v a (c b)).det ∈ LaurentSeries.lattice B B m := by
  refine LaurentSeries.det_mem_lattice_of_mem_span (fun w hw ↦ ?_) fun a ↦
    toSubmodule_latticeMap n f Λ ▸ ProjectiveLattice.mem_toSubmodule.mpr (hv a)
  choose w' hw' hww' using hw
  obtain rfl : w = _ := (funext hww').symm
  convert h w' hw' using 1
  exact ((RingHom.map_det _ _).trans (congrArg det (by ext; simp))).symm

/-- The determinant module of the base change of a lattice is generated by the coefficientwise image
of the determinant module of the lattice. -/
theorem detSpan_latticeMap {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)) :
    (latticeMap n f Λ).detSpan =
      Submodule.span B⟦X⟧ (HahnSeries.mapRingHom (Γ := ℤ) f.hom.toRingHom '' Λ.detSpan) := by
  let := f.hom.toRingHom.toAlgebra
  exact ProjectiveLattice.detSpan_baseChange (Submonoid.powers (PowerSeries.X : A⟦X⟧)) Λ

/-- Base change preserves the lattice bound. -/
theorem isBounded_latticeMap {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)} {N : ℕ} (hΛ : Λ.IsBounded N) :
    (latticeMap n f Λ).IsBounded N := by
  let := f.hom.toRingHom.toAlgebra
  exact hΛ.baseChange

/-- The chart point of a bounded lattice after base change is obtained by precomposition
with the corresponding affine scheme morphism. -/
theorem latticeChartEquiv_latticeMap {A B : CommAlgCat.{u} R} (f : A ⟶ B) {N : ℕ}
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N}) :
    (latticeChartEquiv R n N B ⟨latticeMap n f Λ.val, isBounded_latticeMap n f Λ.property⟩).val =
      Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ (latticeChartEquiv R n N A Λ).val := by
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algHom f.hom
  exact latticeChartEquiv_baseChange Λ

variable (R) in
/-- The functor of `GL_n`-lattices on commutative `R`-algebras, with maps given by base change.
An abbreviation so that the native lattice structure and its instances are available on its
values. -/
noncomputable abbrev latticeFunctor :
    CommAlgCat.{u} R ⥤ Type u where
  obj A := ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)
  map f := ↾latticeMap n f
  map_id A := by
    -- Compare the lattice and its base change in a chart containing both.
    apply ConcreteCategory.hom_ext
    intro Λ
    obtain ⟨N, hN⟩ := Λ.exists_isBounded
    have heq : (⟨latticeMap n (𝟙 A) Λ, isBounded_latticeMap n (𝟙 A) hN⟩ :
        {L : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // L.IsBounded N}) = ⟨Λ, hN⟩ := by
      apply (latticeChartEquiv R n N A).injective
      apply Subtype.ext
      rw [latticeChartEquiv_latticeMap n (𝟙 A) ⟨Λ, hN⟩]
      simp [CommAlgCat.hom_id]
    exact congrArg Subtype.val heq
  map_comp {A B C} f g := by
    -- The original bound is valid for both successive base changes and the composite.
    apply ConcreteCategory.hom_ext
    intro Λ
    obtain ⟨N, hN⟩ := Λ.exists_isBounded
    have heq : (⟨latticeMap n (f ≫ g) Λ, isBounded_latticeMap n (f ≫ g) hN⟩ :
        {L : ProjectiveLattice C⟦X⟧ C⸨X⸩ (Fin n → C⸨X⸩) // L.IsBounded N}) =
        ⟨latticeMap n g (latticeMap n f Λ),
          isBounded_latticeMap n g (isBounded_latticeMap n f hN)⟩ := by
      apply (latticeChartEquiv R n N C).injective
      apply Subtype.ext
      rw [latticeChartEquiv_latticeMap n (f ≫ g) ⟨Λ, hN⟩,
        latticeChartEquiv_latticeMap n g ⟨latticeMap n f Λ, isBounded_latticeMap n f hN⟩,
        latticeChartEquiv_latticeMap n f ⟨Λ, hN⟩]
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, CommAlgCat.hom_comp]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom]
    exact congrArg Subtype.val heq

/-- A morphism of coefficient algebras acts by base change of the lattice. -/
theorem latticeFunctor_map_apply {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (Λ : (latticeFunctor R n).obj A) : (latticeFunctor R n).map f Λ = latticeMap n f Λ :=
  (rfl)

/-- Base change of lattices along the identity is the identity. -/
@[simp] theorem latticeMap_id {A : CommAlgCat.{u} R}
    (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)) : latticeMap n (𝟙 A) Λ = Λ :=
  ConcreteCategory.congr_hom ((latticeFunctor R n).map_id A) Λ

/-- Base change of lattices along a composite is the composite of the base changes. -/
@[simp] theorem latticeMap_comp {A B C : CommAlgCat.{u} R} (f : A ⟶ B) (g : B ⟶ C)
    (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)) :
    latticeMap n (f ≫ g) Λ = latticeMap n g (latticeMap n f Λ) :=
  ConcreteCategory.congr_hom ((latticeFunctor R n).map_comp f g) Λ

/-- Base change of lattices commutes with the natural action of Laurent-series matrices.
Together with the pointwise `MulAction` on `ProjectiveLattice`, this gives the loop matrix group
its natural action on the lattice functor. -/
@[simp] theorem latticeMap_smul {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (g : GL (Fin n) A⸨X⸩) (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)) :
    latticeMap n f (g • Λ) =
      GeneralLinearGroup.map (HahnSeries.mapRingHom f.hom.toRingHom) g • latticeMap n f Λ := by
  let := f.hom.toRingHom.toAlgebra
  exact ProjectiveLattice.baseChange_GL_smul (Submonoid.powers (PowerSeries.X : A⟦X⟧)) g Λ

/-- Base change along `f : A → B` of a translate by `g ∈ GLₙ(A⟦X⟧)` is the translate of the base
change by the image of `g` in `GLₙ(B⟦X⟧)`. -/
theorem latticeMap_map_algebraMap_smul {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (g : GL (Fin n) A⟦X⟧) (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)) :
    latticeMap n f (GeneralLinearGroup.map (algebraMap A⟦X⟧ A⸨X⸩) g • Λ) =
      GeneralLinearGroup.map (algebraMap B⟦X⟧ B⸨X⸩)
        (GeneralLinearGroup.map (PowerSeries.map f.hom.toRingHom) g) • latticeMap n f Λ := by
  simp

/-- The standard lattice is preserved by every coefficient map. -/
@[simp] theorem latticeMap_standard {A B : CommAlgCat.{u} R} (f : A ⟶ B) :
    latticeMap n f (ProjectiveLattice.standard A⟦X⟧ A⸨X⸩ (Fin n)) =
      ProjectiveLattice.standard B⟦X⟧ B⸨X⸩ (Fin n) := by
  let := f.hom.toRingHom.toAlgebra
  exact ProjectiveLattice.baseChange_standard (Submonoid.powers (PowerSeries.X : A⟦X⟧)) (Fin n)

/-- The lattices `diag(X^a) A⟦X⟧ⁿ` are preserved by every coefficient map. -/
@[simp] theorem latticeMap_diagonal {A B : CommAlgCat.{u} R} (f : A ⟶ B) (a : Fin n → ℤ) :
    latticeMap n f (ProjectiveLattice.diagonal a
        (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : A⟦X⟧))) =
      ProjectiveLattice.diagonal a
        (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : B⟦X⟧)) := by
  simp only [← ProjectiveLattice.diagGL_smul_standard, latticeMap_smul, latticeMap_standard,
    map_diagGL, LaurentSeries.algebraMap_isUnit_X_unit_eq_unitX, map_zpow,
    LaurentSeries.map_mapRingHom_unitX]

section GrassmannianPoint

open _root_.Module ProjectiveLattice

variable {A B : CommAlgCat.{u} R} (f : A ⟶ B)

/-- The lattices `X ^ (-N) A⟦X⟧ⁿ` are preserved by every coefficient map. -/
@[simp]
theorem latticeMap_windowLattice (N : ℕ) :
    latticeMap n f (windowLattice A (Fin n) N) = windowLattice B (Fin n) N := by
  rw [windowLattice_eq_diagonal, latticeMap_diagonal, windowLattice_eq_diagonal]

/-- The kernel of the base change of a bounded lattice is the kernel of the base change of the
quotient by its kernel. -/
private theorem coe_boundedTensorEquiv_latticeMap {N : ℕ}
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N}) :
    letI := f.hom.toRingHom.toAlgebra
    haveI : IsScalarTower R A B := IsScalarTower.of_algHom f.hom
    (boundedTensorEquiv R B (Fin n) N
        ⟨latticeMap n f Λ.val, isBounded_latticeMap n f Λ.property⟩).val =
      (Grassmannian.baseChangeMkQ B (boundedTensorEquiv R A (Fin n) N Λ).val).ker := by
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algHom f.hom
  simp only [latticeMap_eq_baseChange]
  exact boundedTensorEquiv_baseChange A Λ

/-- For lattices `Λ' ≤ Λ` over `A` and `f : A → B`, the rank over `B` of the quotient of their base
changes is the rank over `A` of `Λ ⧸ Λ'` at the image of the given prime. -/
theorem rankAtStalk_relQuotient_latticeMap {Λ Λ' : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)}
    (h : Λ' ≤ Λ) (𝔮 : PrimeSpectrum B) :
    rankAtStalk (R := B) (RelQuotient (latticeMap n f Λ) (latticeMap n f Λ')) 𝔮 =
      rankAtStalk (R := A) (RelQuotient Λ Λ') (𝔮.comap f.hom.toRingHom) := by
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algHom f.hom
  -- For the quotients of `X ^ (-N) A⟦X⟧ⁿ` this is base change of the quotients by the kernels.
  have key {N : ℕ} {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩)} (hΛ : Λ.IsBounded N) :
      rankAtStalk (R := B) (RelQuotient (windowLattice B (Fin n) N) (latticeMap n f Λ)) 𝔮 =
        rankAtStalk (R := A) (RelQuotient (windowLattice A (Fin n) N) Λ)
          (𝔮.comap f.hom.toRingHom) := by
    obtain ⟨_, _, _⟩ := (boundedTensorEquiv R A (Fin n) N ⟨Λ, hΛ⟩).property
    rw [← rankAtStalk_quotient_boundedTensorEquiv (R := R) B ⟨_, isBounded_latticeMap n f hΛ⟩,
      ← rankAtStalk_quotient_boundedTensorEquiv (R := R) A ⟨Λ, hΛ⟩,
      coe_boundedTensorEquiv_latticeMap n f ⟨Λ, hΛ⟩,
      Grassmannian.rankAtStalk_quotient_ker_baseChangeMkQ, RingHom.algebraMap_toAlgebra]
  obtain ⟨N₁, h₁⟩ := Λ.exists_isBounded
  obtain ⟨N₂, h₂⟩ := Λ'.exists_isBounded
  have hΛ := h₁.mono (le_max_left N₁ N₂)
  have hA := congrFun (rankAtStalk_relQuotient_eq_add hΛ.le_windowLattice h)
    (𝔮.comap f.hom.toRingHom)
  have h' : latticeMap n f Λ' ≤ latticeMap n f Λ := by
    simpa only [latticeMap_eq_baseChange] using baseChange_mono _ _ h
  have hB := congrFun (rankAtStalk_relQuotient_eq_add
    (isBounded_latticeMap n f hΛ).le_windowLattice h') 𝔮
  rw [Pi.add_apply, ← key hΛ, ← key (h₂.mono (le_max_right N₁ N₂))] at hA
  exact Nat.add_right_cancel (hB.symm.trans hA)

/-- **Naturality of the Grassmannian point of a bounded lattice.** The point of the base change of a
lattice along `f : A → B` is the base change of its point. -/
theorem boundedGrassmannianPoint_latticeMap {N r : ℕ}
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N})
    (h : ∀ 𝔭, rankAtStalk (R := A) (RelQuotient (windowLattice A (Fin n) N) Λ.val) 𝔭 = r) :
    boundedGrassmannianPoint R ⟨latticeMap n f Λ.val, isBounded_latticeMap n f Λ.property⟩
        (fun 𝔮 ↦ by rw [← latticeMap_windowLattice n f, rankAtStalk_relQuotient_latticeMap n f
          Λ.property.le_windowLattice, h]) =
      Grassmannian.map f.hom (boundedGrassmannianPoint R Λ h) := by
  refine Grassmannian.ext ?_
  rw [toSubmodule_boundedGrassmannianPoint, coe_boundedTensorEquiv_latticeMap,
    Grassmannian.map_toSubmodule, toSubmodule_boundedGrassmannianPoint]

end GrassmannianPoint

variable {n}

/-- Translation of lattices by a matrix `g ∈ GLₙ(R⸨X⸩)` over the base ring, as an endomorphism of
the lattice functor. -/
noncomputable def latticeTranslation (g : GL (Fin n) R⸨X⸩) :
    latticeFunctor R n ⟶ latticeFunctor R n where
  app A := ↾fun Λ ↦ GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R A)) g • Λ
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro Λ
    exact ((latticeMap_smul n f _ Λ).trans
      (congrArg (· • _) (LaurentSeries.map_mapRingHom_map_mapRingHom_algebraMap f.hom g))).symm

/-- The translation by `g` acts on the `A`-points through the image of `g` in `GLₙ(A⸨X⸩)`. -/
@[simp] theorem latticeTranslation_app (g : GL (Fin n) R⸨X⸩) (A : CommAlgCat.{u} R)
    (Λ : (latticeFunctor R n).obj A) :
    dsimp% (latticeTranslation g).app A Λ =
      GeneralLinearGroup.map (HahnSeries.mapRingHom (algebraMap R A)) g • Λ :=
  (rfl)

/-- Translation by the identity matrix is the identity. -/
@[simp] theorem latticeTranslation_one : latticeTranslation (1 : GL (Fin n) R⸨X⸩) = 𝟙 _ := by
  ext A : 2
  refine ConcreteCategory.hom_ext _ _ fun Λ ↦ ?_
  rw [latticeTranslation_app, map_one, one_smul, NatTrans.id_app, ConcreteCategory.id_apply]

/-- Translation by `g * h` is translation by `h` followed by translation by `g`. -/
theorem latticeTranslation_mul (g h : GL (Fin n) R⸨X⸩) :
    latticeTranslation (g * h) = latticeTranslation h ≫ latticeTranslation g := by
  ext A : 2
  refine ConcreteCategory.hom_ext _ _ fun Λ ↦ ?_
  rw [NatTrans.comp_app_apply, latticeTranslation_app, latticeTranslation_app,
    latticeTranslation_app, map_mul, mul_smul]

variable (R n)

/-- The standard lattice gives a point of the lattice functor, natural in the coefficient ring. -/
noncomputable def latticeFunctorStandard :
    (Functor.const (CommAlgCat.{u} R)).obj PUnit ⟶ latticeFunctor R n where
  app A := ↾fun _ ↦ ProjectiveLattice.standard A⟦X⟧ A⸨X⸩ (Fin n)
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro _
    exact (latticeMap_standard n f).symm

/-- The natural standard lattice evaluated at an algebra. -/
@[simp] theorem latticeFunctorStandard_app (A : CommAlgCat.{u} R) (x : PUnit) :
    dsimp% (latticeFunctorStandard R n).app A x = ProjectiveLattice.standard A⟦X⟧ A⸨X⸩ (Fin n) :=
  (rfl)

section LoopAction

open MonoidalCategory

-- The loop group's points use the coefficientwise algebra over the base ring.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- The action of the loop group of `GL_n` on the lattice functor, through the pointwise
identification of loops with matrices. -/
noncomputable def latticeFunctorAction :
    (HopfAlgebra.loopGroup R (GeneralLinear.coordinateHopfAlgebra R n) ⋙ forget GrpCat) ⊗
      latticeFunctor R n ⟶ latticeFunctor R n where
  app A := ↾fun p ↦ GeneralLinear.pointsMulEquiv n p.1 • p.2
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨g, Λ⟩
    have hg : GeneralLinear.pointsMulEquiv n
        ((HopfAlgebra.loopGroup R (GeneralLinear.coordinateHopfAlgebra R n)).map f g) =
        GeneralLinearGroup.map (HahnSeries.mapRingHom f.hom.toRingHom)
          (GeneralLinear.pointsMulEquiv n g) := by
      rw [HopfAlgebra.loopGroup_map_apply]
      simpa only [HahnSeries.coe_mapAlgHom, AlgHom.toRingHom_eq_coe] using
        GeneralLinear.pointsMulEquiv_mapValue (A := A⸨X⸩) (B := B⸨X⸩) n
          (HahnSeries.mapAlgHom f.hom) g
    exact (congrArg (· • (latticeFunctor R n).map f Λ) hg).trans
      (latticeMap_smul n f (GeneralLinear.pointsMulEquiv n g) Λ).symm

/-- The action on points is the ordinary matrix action on lattices. -/
@[simp] theorem latticeFunctorAction_app (A : CommAlgCat.{u} R)
    (g : (HopfAlgebra.loopGroup R (GeneralLinear.coordinateHopfAlgebra R n)).obj A)
    (Λ : (latticeFunctor R n).obj A) :
    dsimp% (latticeFunctorAction R n).app A (g, Λ) = GeneralLinear.pointsMulEquiv n g • Λ :=
  (rfl)

end LoopAction

/-- The subfunctor of lattices contained between `X^N A⟦X⟧ⁿ` and `X^(-N) A⟦X⟧ⁿ`.
The body is exposed so that its bounded points can be used directly in `latticeChartEquiv`. -/
@[expose] noncomputable def boundedLatticeSubfunctor (N : ℕ) : Subfunctor (latticeFunctor R n) where
  obj _ := {Λ | Λ.IsBounded N}
  map f := fun _ hΛ ↦ isBounded_latticeMap n f hΛ

/-- Membership in the bounded subfunctor is exactly the corresponding lattice bound. -/
@[simp] theorem mem_boundedLatticeSubfunctor {N : ℕ} {A : CommAlgCat.{u} R}
    {Λ : (latticeFunctor R n).obj A} :
    Λ ∈ (boundedLatticeSubfunctor R n N).obj A ↔ Λ.IsBounded N := Iff.rfl

/-- The bounded subfunctors increase with the pole bound. -/
theorem boundedLatticeSubfunctor_monotone : Monotone (boundedLatticeSubfunctor R n) :=
  fun _ _ h _ _ hΛ ↦ hΛ.mono h

/-- Every lattice belongs to a bounded subfunctor. -/
theorem iSup_boundedLatticeSubfunctor : ⨆ N, boundedLatticeSubfunctor R n N = ⊤ := by
  ext A Λ
  simp only [Subfunctor.iSup_obj, Subfunctor.top_obj, Set.mem_iUnion, Set.mem_univ, iff_true]
  exact Λ.exists_isBounded

end TauCeti.AffineGrassmannian
