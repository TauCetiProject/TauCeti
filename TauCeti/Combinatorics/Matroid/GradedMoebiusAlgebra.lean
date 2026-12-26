/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FastInstance
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Combinatorics.Matroid.Flat.Lattice
public import TauCeti.LinearAlgebra.DirectSum.Basis
public import TauCeti.RingTheory.GradedAlgebra.Degree.Filtration

/-!
# The graded Möbius algebra of a matroid

The graded Möbius algebra `H(M)` of a matroid `M` with coefficients in a commutative semiring `R`
is the free `R`-module with basis `y_F`, one for each flat `F` of `M`, with the product
`y_F y_G = y_{F ⊔ G}` when the ranks of `F` and `G` add up to the rank of `F ⊔ G`, and
`y_F y_G = 0` otherwise. For a matroid of finite rank this product is associative, commutative
and unital with unit `y_⊥`, and `H(M)` is a commutative `R`-algebra, graded by the rank of
flats. (The grading `Matroid.gradedMoebiusGrading` places `y_F` in degree `(M.eRk F).toNat`,
which is the rank of `F` whenever `F` has finite rank; a flat of infinite rank lands in degree
zero, but this only happens when `M` has infinite rank, where no algebra structure is built.)

Its degree-zero part is spanned by `y_⊥`, since the flat of loops is the only flat of rank zero,
so the augmentation reading off the coefficient of `y_⊥` has the ideal of positive degree, the
irrelevant ideal, as its kernel. When `R` is a commutative ring the quotient by the irrelevant
ideal is therefore `R`. A product of `k` elements of positive degree lies in degree at least `k`,
while no flat has rank above the rank of `M`, so the irrelevant ideal is nilpotent.

When `R` is a commutative ring and `M` has finitely many flats, the graded Möbius algebra maps to
the augmented Chow ring of `M` by a graded algebra map sending `y_F` to the monomial
`∏_{e ∈ I} y_e` over a basis `I` of `F` (`Matroid.GradedMoebiusAlgebra.toAugmentedChowRing`, in
the file of the augmented Chow ring). In that setting the map is injective, and its image is the
subalgebra over which the intersection cohomology module of `M` is a module, but injectivity is
not proved here.

## Main definitions

* `Matroid.GradedMoebiusAlgebra M R`: the graded Möbius algebra, with basis
  `Matroid.GradedMoebiusAlgebra.basis M R` given by the vectors `Matroid.GradedMoebiusAlgebra.y F`.
* `Matroid.GradedMoebiusAlgebra.mul M R`: its product, as a bilinear map.
* `Matroid.gradedMoebiusGrading M R`: the grading by the rank of flats.
* `Matroid.GradedMoebiusAlgebra.augmentation`: the algebra map to `R` reading off the coefficient
  of `y_⊥`.
* `Matroid.GradedMoebiusAlgebra.quotientIrrelevantAlgEquiv`: for a commutative ring `R`, the
  quotient by the irrelevant ideal is `R`.

## Main results

* `Matroid.GradedMoebiusAlgebra.y_mul_y`: the product formula.
* `Matroid.GradedMoebiusAlgebra.linearMap_ext`, `Matroid.GradedMoebiusAlgebra.algHom_ext`: linear
  maps and algebra maps out of the graded Möbius algebra are determined by the basis vectors.
* `Matroid.GradedMoebiusAlgebra.map_mul_of_map_y_mul_y`: a linear map out of the graded Möbius
  algebra is multiplicative once it is multiplicative on pairs of basis vectors.
* `Matroid.GradedMoebiusAlgebra.isInternal_gradedMoebiusGrading`: the graded pieces form a direct
  sum decomposition, which makes the graded Möbius algebra a `GradedAlgebra`.
* `Matroid.GradedMoebiusAlgebra.proj_zero`: the degree-zero component of an element is its
  augmentation times the unit.
* `Matroid.GradedMoebiusAlgebra.ker_augmentation`: the kernel of the augmentation is the
  irrelevant ideal.
* `Matroid.GradedMoebiusAlgebra.irrelevant_pow_eq_bot`,
  `Matroid.GradedMoebiusAlgebra.isNilpotent_irrelevant`: the `n`-th power of the irrelevant ideal
  vanishes once `n` exceeds the rank of `M`.

## Implementation notes

The product follows the pattern of `Algebra.TensorProduct` in Mathlib
(`Mathlib/RingTheory/TensorProduct/Basic.lean`): it is first defined as a bilinear map
`Matroid.GradedMoebiusAlgebra.mul`, whose algebra laws are proved as the `protected` theorems
`Matroid.GradedMoebiusAlgebra.mul_comm`, `Matroid.GradedMoebiusAlgebra.one_mul` and
`Matroid.GradedMoebiusAlgebra.mul_assoc` by reduction to basis vectors, and the `Mul`, semiring
and algebra instances are then built from it.

## References

* T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *A semi-small decomposition of
  the Chow ring of a matroid*, arXiv:2002.03341, §2 (the graded Möbius algebra and its
  embedding into the augmented Chow ring).
* T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *Singular Hodge theory for
  combinatorial geometries*, arXiv:2010.06088, §§1 and 3.
-/

public section

open Module

namespace Matroid

variable {α : Type*} (M : Matroid α) (R : Type*) [CommSemiring R]

/-- The graded Möbius algebra of the matroid `M` with coefficients in `R`: the free `R`-module on
the flats of `M`. Its basis vector of a flat `F` is `Matroid.GradedMoebiusAlgebra.y F`, and its
product is given by `Matroid.GradedMoebiusAlgebra.y_mul_y`. -/
@[expose] def GradedMoebiusAlgebra : Type _ := M.Flat →₀ R

namespace GradedMoebiusAlgebra

noncomputable instance : AddCommMonoid (M.GradedMoebiusAlgebra R) :=
  fast_instance% inferInstanceAs (AddCommMonoid (M.Flat →₀ R))

noncomputable instance : Module R (M.GradedMoebiusAlgebra R) :=
  fast_instance% inferInstanceAs (Module R (M.Flat →₀ R))

noncomputable instance {R : Type*} [CommRing R] : AddCommGroup (M.GradedMoebiusAlgebra R) :=
  fast_instance% inferInstanceAs (AddCommGroup (M.Flat →₀ R))

/-- The basis of the graded Möbius algebra indexed by the flats. -/
noncomputable def basis : Basis M.Flat R (M.GradedMoebiusAlgebra R) :=
  Finsupp.basisSingleOne

/-- The graded Möbius algebra is a free module, with basis indexed by the flats. -/
instance : Module.Free R (M.GradedMoebiusAlgebra R) :=
  .of_basis (basis M R)

/-- The graded Möbius algebra of a matroid with finitely many flats is a finite module. -/
instance [Finite M.Flat] : Module.Finite R (M.GradedMoebiusAlgebra R) :=
  .of_basis (basis M R)

/-- The graded Möbius algebra is nontrivial over nontrivial coefficients. -/
instance [Nontrivial R] : Nontrivial (M.GradedMoebiusAlgebra R) :=
  ⟨basis M R ⊥, 0, (basis M R).ne_zero ⊥⟩

variable {M R}

/-- The basis vector `y_F` of a flat `F` in the graded Möbius algebra. -/
noncomputable def y (F : M.Flat) : M.GradedMoebiusAlgebra R :=
  Finsupp.single F 1

@[simp]
theorem basis_apply (F : M.Flat) : basis M R F = y F :=
  congrFun Finsupp.coe_basisSingleOne F

/-- The coordinates of the basis vector `y_F`. -/
@[simp]
theorem repr_y (F : M.Flat) : (basis M R).repr (y F) = Finsupp.single F 1 := by
  rw [← basis_apply, Basis.repr_self]

/-- An element lies in the span of the basis vectors `y F` of the flats in `s` exactly when its
coordinates vanish outside `s`. -/
theorem mem_span_image_y_iff {s : Set M.Flat} {f : M.GradedMoebiusAlgebra R} :
    f ∈ Submodule.span R (y '' s) ↔ ↑((basis M R).repr f).support ⊆ s := by
  rw [← Basis.mem_span_image]
  simp only [basis_apply]

/-- Induction principle for the graded Möbius algebra: a property closed under addition that holds
for `0` and for every multiple `a • y F` holds everywhere. -/
@[elab_as_elim]
theorem induction_linear {p : M.GradedMoebiusAlgebra R → Prop} (f : M.GradedMoebiusAlgebra R)
    (zero : p 0) (add : ∀ f g, p f → p g → p (f + g)) (smul_y : ∀ (a : R) F, p (a • y F)) :
    p f := by
  rw [← (basis M R).repr.symm_apply_apply f]
  induction (basis M R).repr f using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using zero
  | add g h hg hh => simpa only [map_add] using add _ _ hg hh
  | single F a => simpa only [Basis.repr_symm_single, basis_apply] using smul_y a F

/-- Two (semi)linear maps out of the graded Möbius algebra agree as soon as they agree on the
basis vectors `y F`. -/
@[ext]
theorem linearMap_ext {S N : Type*} [Semiring S] {σ : R →+* S} [AddCommMonoid N] [Module S N]
    {f g : M.GradedMoebiusAlgebra R →ₛₗ[σ] N} (h : ∀ F, f (y F) = g (y F)) : f = g :=
  (basis M R).ext fun F ↦ by rw [basis_apply, h]

/-! ### The product -/

variable (M R) in
open scoped Classical in
/-- The product of the graded Möbius algebra as a bilinear map: `y_F y_G` is `y_{F ⊔ G}` if the
ranks of `F` and `G` add up to the rank of `F ⊔ G`, and `0` otherwise
(`Matroid.GradedMoebiusAlgebra.mul_y_y`). -/
noncomputable def mul :
    M.GradedMoebiusAlgebra R →ₗ[R] M.GradedMoebiusAlgebra R →ₗ[R] M.GradedMoebiusAlgebra R :=
  (basis M R).constr R fun F ↦ (basis M R).constr R fun G ↦
    if M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat) then y (F ⊔ G) else 0

open scoped Classical in
/-- The bilinear product on two basis vectors. -/
theorem mul_y_y (F G : M.Flat) :
    mul M R (y F) (y G) =
      if M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat) then y (F ⊔ G) else 0 := by
  rw [← basis_apply F, ← basis_apply G, mul, Basis.constr_basis, Basis.constr_basis]

/-- The product of the graded Möbius algebra is commutative. -/
protected theorem mul_comm (f g : M.GradedMoebiusAlgebra R) : mul M R f g = mul M R g f := by
  classical
  suffices h : (mul M R).flip = mul M R by
    rw [← LinearMap.flip_apply (mul M R) g f, h]
  ext F G : 2
  simp only [LinearMap.flip_apply, mul_y_y, add_comm (M.eRk G), sup_comm G]

/-- The basis vector `y ⊥` of the flat of loops is a left unit for the product. -/
protected theorem one_mul (f : M.GradedMoebiusAlgebra R) : mul M R (y ⊥) f = f := by
  suffices mul M R (y ⊥) = LinearMap.id from LinearMap.congr_fun this f
  ext G : 1
  classical
  simp [mul_y_y]

/-- For a matroid of finite rank, the condition on ranks in the product of three basis vectors
does not depend on how the product is associated. -/
private theorem y_mul_y_mul_y [M.RankFinite] (F G K : M.Flat) :
    mul M R (mul M R (y F) (y G)) (y K) = mul M R (y F) (mul M R (y G) (y K)) := by
  classical
  have key := Flat.eRk_add_eRk_eq_and_eRk_sup_add_eRk_eq_iff (G := G) (M.isRkFinite_set F)
    (M.isRkFinite_set K)
  rw [sup_assoc] at key
  rw [mul_y_y F G, mul_y_y G K, apply_ite (mul M R (y F)), apply_ite (fun f ↦ mul M R f (y K))]
  simp only [mul_y_y, map_zero, LinearMap.zero_apply, ← ite_and, key, sup_assoc]

/-- For a matroid of finite rank, the product of the graded Möbius algebra is associative. -/
protected theorem mul_assoc [M.RankFinite] (f g h : M.GradedMoebiusAlgebra R) :
    mul M R (mul M R f g) h = mul M R f (mul M R g h) := by
  -- For fixed `h`, both sides are bilinear in `f` and `g`, so it suffices to compare them on
  -- pairs of basis vectors; there both sides are linear in `h`, so on basis triples.
  have key (F G : M.Flat) : mul M R (mul M R (y F) (y G)) = mul M R (y F) ∘ₗ mul M R (y G) :=
    linearMap_ext fun K ↦ by rw [LinearMap.comp_apply, y_mul_y_mul_y]
  suffices H : (mul M R).compr₂ ((mul M R).flip h) = (mul M R).compl₂ ((mul M R).flip h) by
    simpa only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.flip_apply] using
      LinearMap.congr_fun₂ H f g
  ext F G : 2
  rw [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.flip_apply, LinearMap.flip_apply,
    key, LinearMap.comp_apply]

/-! ### The algebra structure -/

/-- The product of the graded Möbius algebra, `Matroid.GradedMoebiusAlgebra.mul`. -/
noncomputable instance : Mul (M.GradedMoebiusAlgebra R) :=
  ⟨fun f g ↦ mul M R f g⟩

/-- The unit of the graded Möbius algebra, the basis vector of the flat of loops. -/
noncomputable instance : One (M.GradedMoebiusAlgebra R) :=
  ⟨y ⊥⟩

/-- The bilinear map `Matroid.GradedMoebiusAlgebra.mul` is the product. -/
@[simp]
theorem mul_apply (f g : M.GradedMoebiusAlgebra R) : mul M R f g = f * g :=
  (rfl)

/-- The basis vector of the flat of loops is the unit. -/
@[simp]
theorem y_bot : (y ⊥ : M.GradedMoebiusAlgebra R) = 1 :=
  (rfl)

/-- The coordinates of the unit: it is the basis vector of the flat of loops. -/
@[simp]
theorem repr_one : (basis M R).repr (1 : M.GradedMoebiusAlgebra R) = Finsupp.single ⊥ 1 :=
  repr_y ⊥

noncomputable instance : NonUnitalNonAssocSemiring (M.GradedMoebiusAlgebra R) where
  left_distrib f g h := map_add (mul M R f) g h
  right_distrib f g h := LinearMap.map_add₂ (mul M R) f g h
  zero_mul f := LinearMap.map_zero₂ (mul M R) f
  mul_zero f := map_zero (mul M R f)

noncomputable instance : NonAssocSemiring (M.GradedMoebiusAlgebra R) where
  one_mul := GradedMoebiusAlgebra.one_mul
  mul_one f := (GradedMoebiusAlgebra.mul_comm f (y ⊥)).trans (GradedMoebiusAlgebra.one_mul f)

/-- For a matroid of finite rank, the graded Möbius algebra is a commutative semiring, with unit
`y ⊥`. -/
noncomputable instance [M.RankFinite] : CommSemiring (M.GradedMoebiusAlgebra R) where
  mul_assoc := GradedMoebiusAlgebra.mul_assoc
  mul_comm := GradedMoebiusAlgebra.mul_comm

/-- For a matroid of finite rank, the graded Möbius algebra is an `R`-algebra. -/
noncomputable instance [M.RankFinite] : Algebra R (M.GradedMoebiusAlgebra R) :=
  Algebra.ofModule (fun a f g ↦ LinearMap.map_smul₂ (mul M R) a f g)
    fun a f g ↦ map_smul (mul M R f) a g

/-- Two algebra maps out of the graded Möbius algebra agree as soon as they agree on the basis
vectors `y F`. -/
@[ext]
theorem algHom_ext [M.RankFinite] {A : Type*} [Semiring A] [Algebra R A]
    {f g : M.GradedMoebiusAlgebra R →ₐ[R] A} (h : ∀ F, f (y F) = g (y F)) : f = g :=
  AlgHom.toLinearMap_injective (linearMap_ext h)

noncomputable instance {R : Type*} [CommRing R] [M.RankFinite] :
    CommRing (M.GradedMoebiusAlgebra R) where

open scoped Classical in
/-- The product of two basis vectors of the graded Möbius algebra. -/
theorem y_mul_y (F G : M.Flat) :
    (y F * y G : M.GradedMoebiusAlgebra R) =
      if M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat) then y (F ⊔ G) else 0 :=
  mul_y_y F G

/-- The product formula of the graded Möbius algebra when the ranks add up. -/
@[simp]
theorem y_mul_y_eq_y_sup_of_eRk_add_eq {F G : M.Flat}
    (h : M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat)) :
    (y F * y G : M.GradedMoebiusAlgebra R) = y (F ⊔ G) := by
  classical
  rw [y_mul_y, ite_eq_left_iff.2 fun h' ↦ (h' h).elim]

/-- The product formula of the graded Möbius algebra when the ranks do not add up. The hypothesis
uses the rank of `F ∪ G`, the simp normal form of the rank of `F ⊔ G`, so that simp can apply it. -/
@[simp]
theorem y_mul_y_eq_zero_of_eRk_add_ne {F G : M.Flat}
    (h : M.eRk F + M.eRk G ≠ M.eRk (F ∪ G : Set α)) :
    (y F * y G : M.GradedMoebiusAlgebra R) = 0 := by
  classical
  rw [y_mul_y, Flat.coe_sup, eRk_closure_eq, ite_eq_right_iff.2 fun h' ↦ (h h').elim]

/-! ### The grading -/

variable (M R) in
/-- The degree-`k` part of the graded Möbius algebra: the span of the basis vectors `y F` of the
flats `F` with `(M.eRk F).toNat = k`. For a flat of finite rank, as every flat is when `M` has
finite rank, this degree is its rank; a flat of infinite rank is assigned degree zero. -/
noncomputable def _root_.Matroid.gradedMoebiusGrading (k : ℕ) :
    Submodule R (M.GradedMoebiusAlgebra R) :=
  Submodule.span R (y '' {F | (M.eRk F).toNat = k})

/-- The degree-`k` part is the span of the basis vectors of the flats `F` with
`(M.eRk F).toNat = k`, the flats of rank `k` when `M` has finite rank. -/
theorem gradedMoebiusGrading_def (k : ℕ) :
    M.gradedMoebiusGrading R k = Submodule.span R (y '' {F | (M.eRk F).toNat = k}) :=
  (rfl)

/-- An element has degree `k` exactly when its coordinates vanish on the flats `F` with
`(M.eRk F).toNat ≠ k`. -/
theorem mem_gradedMoebiusGrading_iff {k : ℕ} {f : M.GradedMoebiusAlgebra R} :
    f ∈ M.gradedMoebiusGrading R k ↔
      ↑((basis M R).repr f).support ⊆ {F : M.Flat | (M.eRk F).toNat = k} := by
  rw [gradedMoebiusGrading, mem_span_image_y_iff]

/-- The basis vector `y_F` has degree `(M.eRk F).toNat`: the rank of `F` if it is finite, and
zero otherwise. -/
theorem y_mem_gradedMoebiusGrading (F : M.Flat) :
    y F ∈ M.gradedMoebiusGrading R (M.eRk F).toNat :=
  Submodule.subset_span ⟨F, rfl, rfl⟩

/-- The unit has degree zero. -/
theorem one_mem_gradedMoebiusGrading :
    (1 : M.GradedMoebiusAlgebra R) ∈ M.gradedMoebiusGrading R 0 := by
  simpa using y_mem_gradedMoebiusGrading (R := R) (⊥ : M.Flat)

private theorem y_mul_y_mem_gradedMoebiusGrading [M.RankFinite] (F G : M.Flat) :
    (y F * y G : M.GradedMoebiusAlgebra R) ∈
      M.gradedMoebiusGrading R ((M.eRk F).toNat + (M.eRk G).toNat) := by
  by_cases h : M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat)
  · rw [y_mul_y_eq_y_sup_of_eRk_add_eq h,
      ← Flat.toNat_eRk_sup_of_eRk_add_eq (M.isRkFinite_set F) (M.isRkFinite_set G) h]
    exact y_mem_gradedMoebiusGrading _
  · rw [y_mul_y, ite_eq_right h]
    exact zero_mem _

/-- The product of elements of degrees `i` and `j` has degree `i + j`. -/
theorem mul_mem_gradedMoebiusGrading [M.RankFinite] {i j : ℕ} {f g : M.GradedMoebiusAlgebra R}
    (hf : f ∈ M.gradedMoebiusGrading R i) (hg : g ∈ M.gradedMoebiusGrading R j) :
    f * g ∈ M.gradedMoebiusGrading R (i + j) := by
  have hfg := Submodule.mul_mem_mul hf hg
  rw [gradedMoebiusGrading_def, gradedMoebiusGrading_def, Submodule.span_mul_span] at hfg
  refine Submodule.span_le.2 (Set.mul_subset_iff.2 ?_) hfg
  rintro _ ⟨F, rfl, rfl⟩ _ ⟨G, rfl, rfl⟩
  exact y_mul_y_mem_gradedMoebiusGrading F G

/-- For a matroid of finite rank, the grading by the rank of flats is multiplicative. -/
instance [M.RankFinite] : SetLike.GradedMonoid (M.gradedMoebiusGrading R) where
  one_mem := one_mem_gradedMoebiusGrading
  mul_mem _ _ _ _ := mul_mem_gradedMoebiusGrading

/-- The graded pieces of the graded Möbius algebra form a direct sum decomposition. -/
theorem isInternal_gradedMoebiusGrading : DirectSum.IsInternal (M.gradedMoebiusGrading R) := by
  have h := (basis M R).isInternal_span_image_fiber fun F ↦ (M.eRk F).toNat
  rw [show ⇑(basis M R) = y from funext basis_apply] at h
  rw [show M.gradedMoebiusGrading R = _ from funext gradedMoebiusGrading_def]
  exact h

/-- For a matroid of finite rank, the graded Möbius algebra is graded by the rank of flats. -/
noncomputable instance [M.RankFinite] : GradedAlgebra (M.gradedMoebiusGrading R) where
  __ := (inferInstance : SetLike.GradedMonoid (M.gradedMoebiusGrading R))
  __ := isInternal_gradedMoebiusGrading.chooseDecomposition

/-! ### The augmentation and the irrelevant ideal -/

private theorem coord_bot_y_of_ne_bot {F : M.Flat} (hF : F ≠ ⊥) :
    (basis M R).coord ⊥ (y F) = 0 := by
  rw [← basis_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne' hF]

private theorem coord_bot_y_bot : (basis M R).coord ⊥ (y ⊥) = 1 := by
  rw [← basis_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]

/-- A linear map out of the graded Möbius algebra preserves products as soon as it preserves the
products of pairs of basis vectors. -/
theorem map_mul_of_map_y_mul_y {A : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (φ : M.GradedMoebiusAlgebra R →ₗ[R] A)
    (h : ∀ F G, φ (y F * y G) = φ (y F) * φ (y G)) (f g : M.GradedMoebiusAlgebra R) :
    φ (f * g) = φ f * φ g := by
  -- Both sides are bilinear in `f` and `g`, so it suffices to compare them on basis vectors.
  suffices H : (mul M R).compr₂ φ = (LinearMap.mul R A).compl₁₂ φ φ from
    LinearMap.congr_fun₂ H f g
  ext F G : 2
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', mul_apply]
  exact h F G

private theorem coord_bot_mul (f g : M.GradedMoebiusAlgebra R) :
    (basis M R).coord ⊥ (f * g) = (basis M R).coord ⊥ f * (basis M R).coord ⊥ g := by
  refine map_mul_of_map_y_mul_y _ (fun F G ↦ ?_) f g
  by_cases hF : F = ⊥
  · subst hF
    rw [coord_bot_y_bot, one_mul, y_bot, one_mul]
  by_cases hG : G = ⊥
  · subst hG
    rw [coord_bot_y_bot, mul_one, y_bot, mul_one]
  rw [coord_bot_y_of_ne_bot hF, zero_mul]
  by_cases h : M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat)
  · rw [y_mul_y_eq_y_sup_of_eRk_add_eq h,
      coord_bot_y_of_ne_bot fun h' ↦ hF (eq_bot_mono le_sup_left h')]
  · rw [y_mul_y, ite_eq_right h, map_zero]

section Augmentation

variable [M.RankFinite]

variable (M R) in
/-- The augmentation of the graded Möbius algebra: the algebra map to `R` reading off the
coefficient of `y ⊥`. Its kernel is the irrelevant ideal
(`Matroid.GradedMoebiusAlgebra.ker_augmentation`). -/
noncomputable def augmentation : M.GradedMoebiusAlgebra R →ₐ[R] R :=
  AlgHom.ofLinearMap ((basis M R).coord ⊥)
    coord_bot_y_bot coord_bot_mul

/-- The augmentation vanishes on the basis vectors of the flats other than `⊥`. -/
@[simp]
theorem augmentation_y_of_ne_bot {F : M.Flat} (hF : F ≠ ⊥) :
    augmentation M R (y F) = 0 :=
  coord_bot_y_of_ne_bot hF

/-- The augmentation is the coefficient of `y ⊥`. -/
theorem augmentation_apply (f : M.GradedMoebiusAlgebra R) :
    augmentation M R f = (basis M R).repr f ⊥ :=
  (rfl)

/-- The component of degree zero is the coefficient of `y ⊥` times the unit. -/
theorem proj_zero (f : M.GradedMoebiusAlgebra R) :
    GradedRing.proj (M.gradedMoebiusGrading R) 0 f = algebraMap R _ (augmentation M R f) := by
  classical
  refine (basis M R).ext_elem fun F ↦ ?_
  rw [GradedRing.proj_apply, (basis M R).repr_decompose_apply
    (fun F ↦ by simpa using y_mem_gradedMoebiusGrading F)]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, repr_one, augmentation_apply,
    Finsupp.smul_single_one, Finsupp.single_apply]
  simp only [Flat.toNat_eRk_eq_zero_iff (M.isRkFinite_set _), eq_comm (a := F)]
  split_ifs with h
  · rw [h]
  · rfl

/-- The kernel of the augmentation is the irrelevant ideal, the ideal of elements with no
component of degree zero. -/
theorem ker_augmentation :
    RingHom.ker (augmentation M R : M.GradedMoebiusAlgebra R →+* R) =
      (HomogeneousIdeal.irrelevant (M.gradedMoebiusGrading R)).toIdeal := by
  ext f
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, HomogeneousIdeal.mem_iff,
    HomogeneousIdeal.mem_irrelevant_iff, proj_zero]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  simpa using congr(augmentation M R $h)

/-- The `n`-th power of the irrelevant ideal of the graded Möbius algebra vanishes as soon as `n`
exceeds the rank of the matroid. -/
theorem irrelevant_pow_eq_bot {n : ℕ} (hn : M.eRank < n) :
    (HomogeneousIdeal.irrelevant (M.gradedMoebiusGrading R)).toIdeal ^ n = ⊥ := by
  -- The irrelevant ideal is the first term of the filtration by degree, whose powers land
  -- in the higher terms, and the `n`-th term vanishes since no flat has rank `n` or more.
  have hneg (i : ℕ) (hi : Nat.castAddMonoidHom ℤ i < 0) : M.gradedMoebiusGrading R i = ⊥ := by
    rw [Nat.coe_castAddMonoidHom] at hi
    exact absurd hi (Int.natCast_nonneg i).not_gt
  have h₁ : (HomogeneousIdeal.irrelevant (M.gradedMoebiusGrading R)).toIdeal ≤
      (TauCeti.GradedAlgebra.degreeFiltration _ (Nat.castAddMonoidHom ℤ) hneg).ideal 1 := by
    intro f hf
    rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hf
    rw [TauCeti.GradedAlgebra.mem_degreeFiltration_ideal_iff]
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    exact hf
  refine eq_bot_iff.2 <| (Ideal.pow_right_mono h₁ n).trans <|
    (TauCeti.AlgFiltration.ideal_one_pow_le _ n).trans ?_
  rw [TauCeti.GradedAlgebra.degreeFiltration_ideal, TauCeti.GradedAlgebra.degreeIdeal_le_iff]
  intro i hi f hf
  rw [gradedMoebiusGrading_def, Set.image_eq_empty.2, Submodule.span_empty] at hf
  · exact Ideal.mem_bot.2 ((Submodule.mem_bot R).1 hf)
  refine Set.eq_empty_of_forall_notMem fun F (hF : _ = i) ↦ hn.not_ge ?_
  have hni : n ≤ (M.eRk F).toNat := hF ▸ (by simpa using hi)
  calc (n : ℕ∞) ≤ (M.eRk F).toNat := Nat.cast_le.2 hni
    _ = M.eRk F := ENat.natCast_toNat (eRk_ne_top_iff.2 (M.isRkFinite_set _))
    _ ≤ M.eRank := M.eRk_le_eRank _

/-- The irrelevant ideal of the graded Möbius algebra of a matroid of finite rank is
nilpotent. -/
theorem isNilpotent_irrelevant :
    IsNilpotent (HomogeneousIdeal.irrelevant (M.gradedMoebiusGrading R)).toIdeal := by
  obtain ⟨n, hn⟩ := ENat.exists_nat_gt (M.eRank_ne_top_iff.2 inferInstance)
  exact ⟨n, irrelevant_pow_eq_bot hn⟩

variable (M) in
/-- The quotient of the graded Möbius algebra by its irrelevant ideal is the coefficient ring,
through the augmentation. -/
noncomputable def quotientIrrelevantAlgEquiv {R : Type*} [CommRing R] :
    (M.GradedMoebiusAlgebra R ⧸ (HomogeneousIdeal.irrelevant (M.gradedMoebiusGrading R)).toIdeal)
      ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R ker_augmentation.symm).trans <|
    Ideal.quotientKerAlgEquivOfSurjective fun r ↦ ⟨algebraMap R _ r, (augmentation M R).commutes r⟩

/-- The isomorphism of the quotient by the irrelevant ideal with `R` is induced by the
augmentation. It is a `simp↓` lemma, firing before simp rewrites the irrelevant ideal in the type
of `Matroid.GradedMoebiusAlgebra.quotientIrrelevantAlgEquiv` by
`HomogeneousIdeal.toIdeal_irrelevant`. -/
@[simp↓]
theorem quotientIrrelevantAlgEquiv_mk {R : Type*} [CommRing R] (f : M.GradedMoebiusAlgebra R) :
    quotientIrrelevantAlgEquiv M (Ideal.Quotient.mk _ f) = augmentation M R f := by
  rw [quotientIrrelevantAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk _ f

end Augmentation

end GradedMoebiusAlgebra

end Matroid
