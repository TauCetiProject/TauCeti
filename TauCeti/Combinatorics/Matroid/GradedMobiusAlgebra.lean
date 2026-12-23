/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FastInstance
public import TauCeti.Combinatorics.Matroid.Flat.Lattice

/-!
# The graded Möbius algebra of a matroid

The graded Möbius algebra `H(M)` of a matroid `M` with coefficients in a commutative semiring `R`
is the free `R`-module with basis `y_F`, one for each flat `F` of `M`, with the product
`y_F y_G = y_{F ⊔ G}` when the ranks of `F` and `G` add up to the rank of `F ⊔ G`, and
`y_F y_G = 0` otherwise. For a matroid of finite rank this product is associative, commutative
and unital with unit `y_⊥`, and `H(M)` is a commutative `R`-algebra, graded by the rank of
flats.

Its degree-zero part is spanned by `y_⊥`, since the flat of loops is the only flat of rank zero,
so the quotient by the ideal of positive degree, the irrelevant ideal, is `R`. A product of
`k` elements of positive degree lies in degree at least `k`, while no flat has rank above the
rank of `M`, so the irrelevant ideal is nilpotent.

The graded Möbius algebra maps to the augmented Chow ring of `M` by a graded algebra map sending
`y_F` to the monomial `∏_{e ∈ I} y_e` over a basis `I` of `F`
(`Matroid.GradedMobiusAlgebra.toAugmentedChowRing`, in the file of the augmented Chow ring).
That map is injective, and its image is the subalgebra over which the intersection cohomology
module of `M` is a module, but injectivity is not proved here.

## Main definitions

* `Matroid.GradedMobiusAlgebra M R`: the graded Möbius algebra, with basis
  `Matroid.GradedMobiusAlgebra.basis M R` given by the vectors `Matroid.GradedMobiusAlgebra.y F`.
* `Matroid.GradedMobiusAlgebra.mul M R`: its product, as a bilinear map.
* `Matroid.gradedMobiusGrading M R`: the grading by the rank of flats.
* `Matroid.GradedMobiusAlgebra.augmentation`: the algebra map to `R` reading off the coefficient
  of `y_⊥`.
* `Matroid.GradedMobiusAlgebra.quotientIrrelevantAlgEquiv`: the quotient by the irrelevant ideal
  is `R`.

## Main results

* `Matroid.GradedMobiusAlgebra.y_mul_y`: the product formula.
* `Matroid.GradedMobiusAlgebra.isInternal_gradedMobiusGrading`: the graded pieces form a direct
  sum decomposition, which makes the graded Möbius algebra a `GradedAlgebra`.
* `Matroid.GradedMobiusAlgebra.ker_augmentation`: the kernel of the augmentation is the
  irrelevant ideal.
* `Matroid.GradedMobiusAlgebra.irrelevant_pow_eq_bot`,
  `Matroid.GradedMobiusAlgebra.isNilpotent_irrelevant`: the `n`-th power of the irrelevant ideal
  vanishes once `n` exceeds the rank of `M`.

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
the flats of `M`. Its basis vector of a flat `F` is `Matroid.GradedMobiusAlgebra.y F`, and its
product is given by `Matroid.GradedMobiusAlgebra.y_mul_y`. -/
@[expose] def GradedMobiusAlgebra : Type _ := M.Flat →₀ R

namespace GradedMobiusAlgebra

noncomputable instance : AddCommMonoid (M.GradedMobiusAlgebra R) :=
  fast_instance% inferInstanceAs (AddCommMonoid (M.Flat →₀ R))

noncomputable instance : Module R (M.GradedMobiusAlgebra R) :=
  fast_instance% inferInstanceAs (Module R (M.Flat →₀ R))

noncomputable instance {R : Type*} [CommRing R] : AddCommGroup (M.GradedMobiusAlgebra R) :=
  fast_instance% inferInstanceAs (AddCommGroup (M.Flat →₀ R))

/-- The basis of the graded Möbius algebra indexed by the flats. -/
noncomputable def basis : Basis M.Flat R (M.GradedMobiusAlgebra R) :=
  Finsupp.basisSingleOne

variable {M R}

/-- The basis vector `y_F` of a flat `F` in the graded Möbius algebra. -/
noncomputable def y (F : M.Flat) : M.GradedMobiusAlgebra R :=
  Finsupp.single F 1

@[simp]
theorem basis_apply (F : M.Flat) : basis M R F = y F :=
  (rfl)

/-- An element lies in the span of the basis vectors `y F` of the flats in `s` exactly when its
coordinates vanish outside `s`. -/
theorem mem_span_image_y_iff {s : Set M.Flat} {f : M.GradedMobiusAlgebra R} :
    f ∈ Submodule.span R (y '' s) ↔ ↑((basis M R).repr f).support ⊆ s := by
  rw [← Basis.mem_span_image]
  simp only [basis_apply]

/-- Induction principle for the graded Möbius algebra: a property closed under addition that holds
for `0` and for every multiple `a • y F` holds everywhere. -/
@[elab_as_elim]
theorem induction_linear {p : M.GradedMobiusAlgebra R → Prop} (f : M.GradedMobiusAlgebra R)
    (zero : p 0) (add : ∀ f g, p f → p g → p (f + g)) (smul_y : ∀ (a : R) F, p (a • y F)) :
    p f :=
  Finsupp.induction_linear f zero add fun F a ↦
    (Finsupp.smul_single_one F a : (a • y F : M.GradedMobiusAlgebra R) = _) ▸ smul_y a F

/-! ### The product -/

variable (M R) in
open scoped Classical in
/-- The product on the underlying finitely supported functions, used to define
`Matroid.GradedMobiusAlgebra.mul`. -/
private noncomputable def mulAux : (M.Flat →₀ R) →ₗ[R] (M.Flat →₀ R) →ₗ[R] (M.Flat →₀ R) :=
  Finsupp.lsum R fun F ↦ LinearMap.toSpanSingleton R _ <| Finsupp.lsum R fun G ↦
    if M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat) then Finsupp.lsingle (F ⊔ G) else 0

open scoped Classical in
private theorem mulAux_single_single (F G : M.Flat) :
    mulAux M R (Finsupp.single F 1) (Finsupp.single G 1) =
      if M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat) then Finsupp.single (F ⊔ G) 1 else 0 := by
  rw [mulAux, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul, Finsupp.lsum_single]
  split_ifs <;> rfl

variable (M R) in
/-- The product of the graded Möbius algebra as a bilinear map: `y_F y_G` is `y_{F ⊔ G}` if the
ranks of `F` and `G` add up to the rank of `F ⊔ G`, and `0` otherwise
(`Matroid.GradedMobiusAlgebra.mul_y_y`). -/
noncomputable def mul :
    M.GradedMobiusAlgebra R →ₗ[R] M.GradedMobiusAlgebra R →ₗ[R] M.GradedMobiusAlgebra R :=
  mulAux M R

open scoped Classical in
/-- The bilinear product on two basis vectors. -/
theorem mul_y_y (F G : M.Flat) :
    mul M R (y F) (y G) =
      if M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat) then y (F ⊔ G) else 0 :=
  mulAux_single_single F G

/-- The product of the graded Möbius algebra is commutative. -/
protected theorem mul_comm (f g : M.GradedMobiusAlgebra R) : mul M R f g = mul M R g f := by
  classical
  suffices h : (mul M R).flip = mul M R by
    rw [← LinearMap.flip_apply (mul M R) g f, h]
  refine (basis M R).ext fun F ↦ (basis M R).ext fun G ↦ ?_
  simp only [LinearMap.flip_apply, basis_apply, mul_y_y, add_comm (M.eRk G), sup_comm G]

/-- The basis vector `y ⊥` of the flat of loops is a left unit for the product. -/
protected theorem one_mul (f : M.GradedMobiusAlgebra R) : mul M R (y ⊥) f = f := by
  suffices mul M R (y ⊥) = LinearMap.id from LinearMap.congr_fun this f
  refine (basis M R).ext fun G ↦ ?_
  classical
  simp [mul_y_y]

/-- For a matroid of finite rank, the condition on ranks in the product of three basis vectors
does not depend on how the product is associated. -/
private theorem y_mul_y_mul_y [M.RankFinite] (F G K : M.Flat) :
    mul M R (mul M R (y F) (y G)) (y K) = mul M R (y F) (mul M R (y G) (y K)) := by
  classical
  have key := Flat.eRk_add_eRk_eq_and_eRk_sup_add_eRk_eq_iff F G K
  simp only [mul_y_y]
  by_cases h₁ : M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat) <;>
    by_cases h₂ : M.eRk (F ⊔ G : M.Flat) + M.eRk K = M.eRk (F ⊔ G ⊔ K : M.Flat) <;>
    by_cases h₃ : M.eRk G + M.eRk K = M.eRk (G ⊔ K : M.Flat) <;>
    by_cases h₄ : M.eRk F + M.eRk (G ⊔ K : M.Flat) = M.eRk (F ⊔ (G ⊔ K) : M.Flat) <;>
    simp_all [mul_y_y, sup_assoc]

/-- For a matroid of finite rank, the product of the graded Möbius algebra is associative. -/
protected theorem mul_assoc [M.RankFinite] (f g h : M.GradedMobiusAlgebra R) :
    mul M R (mul M R f g) h = mul M R f (mul M R g h) := by
  induction f using induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul_y a F =>
  induction g using induction_linear with
  | zero => simp
  | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul_y b G =>
  induction h using induction_linear with
  | zero => simp
  | add h₁ h₂ k₁ k₂ => simp only [map_add, k₁, k₂]
  | smul_y c K => simp [y_mul_y_mul_y]

/-! ### The algebra structure -/

/-- The product of the graded Möbius algebra, `Matroid.GradedMobiusAlgebra.mul`. -/
noncomputable instance : Mul (M.GradedMobiusAlgebra R) :=
  ⟨fun f g ↦ mul M R f g⟩

/-- The unit of the graded Möbius algebra, the basis vector of the flat of loops. -/
noncomputable instance : One (M.GradedMobiusAlgebra R) :=
  ⟨y ⊥⟩

/-- The bilinear map `Matroid.GradedMobiusAlgebra.mul` is the product. -/
@[simp]
theorem mul_apply (f g : M.GradedMobiusAlgebra R) : mul M R f g = f * g :=
  (rfl)

/-- The basis vector of the flat of loops is the unit. -/
@[simp]
theorem y_bot : (y ⊥ : M.GradedMobiusAlgebra R) = 1 :=
  (rfl)

noncomputable instance : NonUnitalNonAssocSemiring (M.GradedMobiusAlgebra R) where
  left_distrib f g h := map_add (mul M R f) g h
  right_distrib f g h := LinearMap.map_add₂ (mul M R) f g h
  zero_mul f := LinearMap.map_zero₂ (mul M R) f
  mul_zero f := map_zero (mul M R f)

noncomputable instance : NonAssocSemiring (M.GradedMobiusAlgebra R) where
  one_mul := GradedMobiusAlgebra.one_mul
  mul_one f := (GradedMobiusAlgebra.mul_comm f (y ⊥)).trans (GradedMobiusAlgebra.one_mul f)

/-- For a matroid of finite rank, the graded Möbius algebra is a commutative semiring, with unit
`y ⊥`. -/
noncomputable instance [M.RankFinite] : CommSemiring (M.GradedMobiusAlgebra R) where
  mul_assoc := GradedMobiusAlgebra.mul_assoc
  mul_comm := GradedMobiusAlgebra.mul_comm

/-- For a matroid of finite rank, the graded Möbius algebra is an `R`-algebra. -/
noncomputable instance [M.RankFinite] : Algebra R (M.GradedMobiusAlgebra R) :=
  Algebra.ofModule (fun a f g ↦ LinearMap.map_smul₂ (mul M R) a f g)
    fun a f g ↦ map_smul (mul M R f) a g

noncomputable instance {R : Type*} [CommRing R] [M.RankFinite] :
    CommRing (M.GradedMobiusAlgebra R) where

open scoped Classical in
/-- The product of two basis vectors of the graded Möbius algebra. -/
theorem y_mul_y (F G : M.Flat) :
    (y F * y G : M.GradedMobiusAlgebra R) =
      if M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat) then y (F ⊔ G) else 0 :=
  mul_y_y F G

/-- The product formula of the graded Möbius algebra when the ranks add up. -/
theorem y_mul_y_of_eRk_add_eq {F G : M.Flat} (h : M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat)) :
    (y F * y G : M.GradedMobiusAlgebra R) = y (F ⊔ G) := by
  classical
  rw [y_mul_y, ite_eq_left_iff.2 fun h' ↦ (h' h).elim]

/-- The product formula of the graded Möbius algebra when the ranks do not add up. -/
theorem y_mul_y_of_eRk_add_ne {F G : M.Flat} (h : M.eRk F + M.eRk G ≠ M.eRk (F ⊔ G : M.Flat)) :
    (y F * y G : M.GradedMobiusAlgebra R) = 0 := by
  classical
  rw [y_mul_y, ite_eq_right_iff.2 fun h' ↦ (h h').elim]

/-- In a matroid of finite rank, the only flat whose rank has `toNat` equal to `0` is `⊥`. -/
private theorem toNat_eRk_eq_zero_iff [M.RankFinite] {F : M.Flat} :
    (M.eRk F).toNat = 0 ↔ F = ⊥ := by
  rw [ENat.toNat_eq_zero, Flat.eRk_eq_zero_iff,
    or_iff_left (eRk_ne_top_iff.2 (M.isRkFinite_set _))]

/-- When the ranks of two flats add up to the rank of their join, so do their ranks as natural
numbers. -/
private theorem toNat_eRk_sup_of_eRk_add_eq [M.RankFinite] {F G : M.Flat}
    (h : M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat)) :
    (M.eRk (F ⊔ G : M.Flat)).toNat = (M.eRk F).toNat + (M.eRk G).toNat := by
  rw [← h, ENat.toNat_add (eRk_ne_top_iff.2 (M.isRkFinite_set _))
    (eRk_ne_top_iff.2 (M.isRkFinite_set _))]

/-! ### The grading -/

variable (M R) in
/-- The degree-`k` part of the graded Möbius algebra: the span of the basis vectors `y F` of the
flats `F` of rank `k`. -/
noncomputable def _root_.Matroid.gradedMobiusGrading (k : ℕ) :
    Submodule R (M.GradedMobiusAlgebra R) :=
  Submodule.span R (y '' {F | (M.eRk F).toNat = k})

/-- The degree-`k` part is the span of the basis vectors of the flats of rank `k`. -/
theorem gradedMobiusGrading_def (k : ℕ) :
    M.gradedMobiusGrading R k = Submodule.span R (y '' {F | (M.eRk F).toNat = k}) :=
  (rfl)

/-- An element has degree `k` exactly when its coordinates vanish on the flats whose rank is not
`k`. -/
theorem mem_gradedMobiusGrading_iff {k : ℕ} {f : M.GradedMobiusAlgebra R} :
    f ∈ M.gradedMobiusGrading R k ↔
      ↑((basis M R).repr f).support ⊆ {F : M.Flat | (M.eRk F).toNat = k} := by
  rw [gradedMobiusGrading, mem_span_image_y_iff]

/-- The basis vector `y_F` has degree the rank of `F`. -/
theorem y_mem_gradedMobiusGrading (F : M.Flat) :
    y F ∈ M.gradedMobiusGrading R (M.eRk F).toNat :=
  Submodule.subset_span ⟨F, rfl, rfl⟩

/-- The unit has degree zero. -/
theorem one_mem_gradedMobiusGrading :
    (1 : M.GradedMobiusAlgebra R) ∈ M.gradedMobiusGrading R 0 := by
  simpa using y_mem_gradedMobiusGrading (R := R) (⊥ : M.Flat)

private theorem y_mul_y_mem_gradedMobiusGrading [M.RankFinite] (F G : M.Flat) :
    (y F * y G : M.GradedMobiusAlgebra R) ∈
      M.gradedMobiusGrading R ((M.eRk F).toNat + (M.eRk G).toNat) := by
  by_cases h : M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat)
  · rw [y_mul_y_of_eRk_add_eq h, ← toNat_eRk_sup_of_eRk_add_eq h]
    exact y_mem_gradedMobiusGrading _
  · rw [y_mul_y_of_eRk_add_ne h]
    exact zero_mem _

/-- The product of elements of degrees `i` and `j` has degree `i + j`. -/
theorem mul_mem_gradedMobiusGrading [M.RankFinite] {i j : ℕ} {f g : M.GradedMobiusAlgebra R}
    (hf : f ∈ M.gradedMobiusGrading R i) (hg : g ∈ M.gradedMobiusGrading R j) :
    f * g ∈ M.gradedMobiusGrading R (i + j) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨F, rfl, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨G, rfl, rfl⟩ := hg
      exact y_mul_y_mem_gradedMobiusGrading F G
    | zero => simp
    | add g g' _ _ hg hg' => rw [mul_add]; exact add_mem hg hg'
    | smul a g _ hg => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hg
  | zero => simp
  | add f f' _ _ hf hf' => rw [add_mul]; exact add_mem hf hf'
  | smul a f _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hf

/-- For a matroid of finite rank, the grading by the rank of flats is multiplicative. -/
instance [M.RankFinite] : SetLike.GradedMonoid (M.gradedMobiusGrading R) where
  one_mem := one_mem_gradedMobiusGrading
  mul_mem _ _ _ _ := mul_mem_gradedMobiusGrading

variable (M R) in
/-- The decomposition of an element of the graded Möbius algebra into its graded pieces. -/
private noncomputable def decompose :
    M.GradedMobiusAlgebra R →ₗ[R] DirectSum ℕ fun k ↦ M.gradedMobiusGrading R k :=
  (basis M R).constr R fun F ↦
    DirectSum.lof R ℕ (fun k ↦ M.gradedMobiusGrading R k) _ ⟨y F, y_mem_gradedMobiusGrading F⟩

private theorem decompose_y (F : M.Flat) :
    decompose M R (y F) =
      DirectSum.of (fun k ↦ M.gradedMobiusGrading R k) _ ⟨y F, y_mem_gradedMobiusGrading F⟩ := by
  exact ((basis M R).constr_basis R _ F).trans (DirectSum.lof_eq_of R _ _ _ _)

private theorem decompose_of_mem {k : ℕ} {f : M.GradedMobiusAlgebra R}
    (hf : f ∈ M.gradedMobiusGrading R k) :
    decompose M R f = DirectSum.of (fun k ↦ M.gradedMobiusGrading R k) k ⟨f, hf⟩ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨F, rfl, rfl⟩ := hf
    exact decompose_y F
  | zero => rw [map_zero]; exact (map_zero _).symm
  | add f g _ _ hf hg =>
    rw [map_add, hf, hg, ← map_add]
    rfl
  | smul a f _ hf =>
    rw [map_smul, hf, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, ← map_smul]
    rfl

/-- The graded pieces of the graded Möbius algebra form a direct sum decomposition. -/
theorem isInternal_gradedMobiusGrading : DirectSum.IsInternal (M.gradedMobiusGrading R) := by
  refine Function.bijective_iff_has_inverse.2 ⟨decompose M R, fun x ↦ ?_, fun f ↦ ?_⟩
  · induction x using DirectSum.induction_on with
    | zero => simp
    | of k f =>
      rw [DirectSum.coeAddMonoidHom_of]
      exact decompose_of_mem f.property
    | add x x' hx hx' => rw [map_add, map_add, hx, hx']
  · induction f using induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | smul_y a F => rw [map_smul, decompose_y, ← DirectSum.lof_eq_of R, ← map_smul,
        DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]; rfl

/-- For a matroid of finite rank, the graded Möbius algebra is graded by the rank of flats. -/
noncomputable instance [M.RankFinite] : GradedAlgebra (M.gradedMobiusGrading R) where
  __ := (inferInstance : SetLike.GradedMonoid (M.gradedMobiusGrading R))
  __ := isInternal_gradedMobiusGrading.chooseDecomposition

/-! ### The augmentation and the irrelevant ideal -/

private theorem coord_bot_y_of_ne_bot {F : M.Flat} (hF : F ≠ ⊥) :
    (basis M R).coord ⊥ (y F) = 0 := by
  rw [← basis_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne' hF]

private theorem coord_bot_y_bot : (basis M R).coord ⊥ (y ⊥) = 1 := by
  rw [← basis_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]

section Augmentation

variable [M.RankFinite]

private theorem coord_bot_mul (f g : M.GradedMobiusAlgebra R) :
    (basis M R).coord ⊥ (f * g) = (basis M R).coord ⊥ f * (basis M R).coord ⊥ g := by
  -- Both sides are bilinear in `f` and `g`, so it suffices to compare them on basis vectors.
  suffices h : (mul M R).compr₂ ((basis M R).coord ⊥) =
      (LinearMap.mul R R).compl₁₂ ((basis M R).coord ⊥) ((basis M R).coord ⊥) from
    LinearMap.congr_fun₂ h f g
  refine (basis M R).ext fun F ↦ (basis M R).ext fun G ↦ ?_
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', basis_apply,
    mul_apply]
  by_cases hF : F = ⊥
  · subst hF
    rw [coord_bot_y_bot, one_mul, y_bot, one_mul]
  by_cases hG : G = ⊥
  · subst hG
    rw [coord_bot_y_bot, mul_one, y_bot, mul_one]
  rw [coord_bot_y_of_ne_bot hF, zero_mul]
  by_cases h : M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat)
  · rw [y_mul_y_of_eRk_add_eq h, coord_bot_y_of_ne_bot fun h' ↦ hF (eq_bot_mono le_sup_left h')]
  · rw [y_mul_y_of_eRk_add_ne h, map_zero]

variable (M R) in
/-- The augmentation of the graded Möbius algebra: the algebra map to `R` reading off the
coefficient of `y ⊥`. Its kernel is the irrelevant ideal
(`Matroid.GradedMobiusAlgebra.ker_augmentation`). -/
noncomputable def augmentation : M.GradedMobiusAlgebra R →ₐ[R] R :=
  AlgHom.ofLinearMap ((basis M R).coord ⊥)
    coord_bot_y_bot coord_bot_mul

/-- The augmentation vanishes on the basis vectors of the flats other than `⊥`. -/
theorem augmentation_y_of_ne_bot {F : M.Flat} (hF : F ≠ ⊥) :
    augmentation M R (y F) = 0 :=
  coord_bot_y_of_ne_bot hF

/-- The augmentation is the coefficient of `y ⊥`. -/
theorem augmentation_apply (f : M.GradedMobiusAlgebra R) :
    augmentation M R f = (basis M R).repr f ⊥ :=
  (rfl)

/-- The component of degree zero is the coefficient of `y ⊥` times the unit. -/
private theorem proj_zero (f : M.GradedMobiusAlgebra R) :
    GradedRing.proj (M.gradedMobiusGrading R) 0 f = algebraMap R _ (augmentation M R f) := by
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | smul_y a F =>
    rw [GradedRing.proj_apply]
    by_cases hF : F = ⊥
    · subst hF
      rw [y_bot, ← Algebra.algebraMap_eq_smul_one, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, DirectSum.decompose_of_mem_same _ (SetLike.algebraMap_mem_graded _ a)]
    · rw [map_smul (augmentation M R), augmentation_y_of_ne_bot hF, smul_zero, map_zero,
        DirectSum.decompose_of_mem_ne _ (Submodule.smul_mem _ a (y_mem_gradedMobiusGrading F))
          (fun h ↦ hF ((toNat_eRk_eq_zero_iff).1 h))]

/-- The kernel of the augmentation is the irrelevant ideal, the ideal of elements with no
component of degree zero. -/
theorem ker_augmentation :
    RingHom.ker (augmentation M R : M.GradedMobiusAlgebra R →+* R) =
      (HomogeneousIdeal.irrelevant (M.gradedMobiusGrading R)).toIdeal := by
  ext f
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, HomogeneousIdeal.mem_iff,
    HomogeneousIdeal.mem_irrelevant_iff, proj_zero]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  simpa using congr(augmentation M R $h)

/-- An element of the irrelevant ideal is a combination of basis vectors of flats of positive
rank. -/
private theorem mem_span_of_mem_irrelevant {f : M.GradedMobiusAlgebra R}
    (hf : f ∈ HomogeneousIdeal.irrelevant (M.gradedMobiusGrading R)) :
    f ∈ Submodule.span R (y '' {F : M.Flat | 1 ≤ (M.eRk F).toNat}) := by
  rw [← HomogeneousIdeal.mem_iff, ← ker_augmentation, RingHom.mem_ker, AlgHom.coe_toRingHom,
    augmentation_apply] at hf
  refine mem_span_image_y_iff.2 fun F hF ↦ ?_
  rw [Set.mem_ofPred_eq, Nat.one_le_iff_ne_zero, Ne, toNat_eRk_eq_zero_iff]
  rintro rfl
  exact (Finsupp.mem_support_iff.1 hF) hf

/-- The span of the basis vectors of flats of rank at least `a`, times that of flats of rank at
least `b`, lies in the span of the basis vectors of flats of rank at least `a + b`. -/
private theorem mul_mem_span_rank_ge {a b : ℕ} {f g : M.GradedMobiusAlgebra R}
    (hf : f ∈ Submodule.span R (y '' {F : M.Flat | a ≤ (M.eRk F).toNat}))
    (hg : g ∈ Submodule.span R (y '' {F : M.Flat | b ≤ (M.eRk F).toNat})) :
    f * g ∈ Submodule.span R (y '' {F : M.Flat | a + b ≤ (M.eRk F).toNat}) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨F, hF, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨G, hG, rfl⟩ := hg
      by_cases h : M.eRk F + M.eRk G = M.eRk (F ⊔ G : M.Flat)
      · rw [y_mul_y_of_eRk_add_eq h]
        refine Submodule.subset_span ⟨F ⊔ G, ?_, rfl⟩
        rw [Set.mem_ofPred_eq, toNat_eRk_sup_of_eRk_add_eq h]
        exact Nat.add_le_add hF hG
      · rw [y_mul_y_of_eRk_add_ne h]
        exact zero_mem _
    | zero => simp
    | add g g' _ _ hg hg' => rw [mul_add]; exact add_mem hg hg'
    | smul c g _ hg => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hg
  | zero => simp
  | add f f' _ _ hf hf' => rw [add_mul]; exact add_mem hf hf'
  | smul c f _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hf

private theorem mem_span_of_mem_irrelevant_pow (n : ℕ) {f : M.GradedMobiusAlgebra R}
    (hf : f ∈ (HomogeneousIdeal.irrelevant (M.gradedMobiusGrading R)).toIdeal ^ n) :
    f ∈ Submodule.span R (y '' {F : M.Flat | n ≤ (M.eRk F).toNat}) := by
  induction n generalizing f with
  | zero =>
    exact mem_span_image_y_iff.2 fun F _ ↦ Nat.zero_le _
  | succ n ih =>
    rw [pow_succ] at hf
    exact Submodule.mul_induction_on hf
      (fun g hg h hh ↦ mul_mem_span_rank_ge (ih hg) (mem_span_of_mem_irrelevant hh))
      fun _ _ ↦ add_mem

/-- The `n`-th power of the irrelevant ideal of the graded Möbius algebra vanishes as soon as `n`
exceeds the rank of the matroid. -/
theorem irrelevant_pow_eq_bot {n : ℕ} (hn : M.eRank < n) :
    (HomogeneousIdeal.irrelevant (M.gradedMobiusGrading R)).toIdeal ^ n = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ ?_
  have hf := mem_span_of_mem_irrelevant_pow n hf
  rwa [Set.image_eq_empty.2, Submodule.span_empty] at hf
  refine Set.eq_empty_of_forall_notMem fun F (hF : n ≤ _) ↦ hn.not_ge ?_
  calc (n : ℕ∞) ≤ (M.eRk F).toNat := Nat.cast_le.2 hF
    _ = M.eRk F := ENat.natCast_toNat (eRk_ne_top_iff.2 (M.isRkFinite_set _))
    _ ≤ M.eRank := M.eRk_le_eRank _

/-- The irrelevant ideal of the graded Möbius algebra of a matroid of finite rank is
nilpotent. -/
theorem isNilpotent_irrelevant :
    IsNilpotent (HomogeneousIdeal.irrelevant (M.gradedMobiusGrading R)).toIdeal := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 (M.eRank_ne_top_iff.2 inferInstance)
  exact ⟨r + 1, irrelevant_pow_eq_bot (by rw [← hr]; exact_mod_cast Nat.lt_succ_self r)⟩

variable (M) in
/-- The quotient of the graded Möbius algebra by its irrelevant ideal is the coefficient ring,
through the augmentation. -/
noncomputable def quotientIrrelevantAlgEquiv {R : Type*} [CommRing R] :
    (M.GradedMobiusAlgebra R ⧸ (HomogeneousIdeal.irrelevant (M.gradedMobiusGrading R)).toIdeal)
      ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R ker_augmentation.symm).trans <|
    Ideal.quotientKerAlgEquivOfSurjective fun r ↦ ⟨algebraMap R _ r, (augmentation M R).commutes r⟩

/-- The isomorphism of the quotient by the irrelevant ideal with `R` is induced by the
augmentation. This is not a simp lemma: simp rewrites the irrelevant ideal in the type of
`Matroid.GradedMobiusAlgebra.quotientIrrelevantAlgEquiv` by `HomogeneousIdeal.toIdeal_irrelevant`,
so the left-hand side is not in simp normal form. -/
theorem quotientIrrelevantAlgEquiv_mk {R : Type*} [CommRing R] (f : M.GradedMobiusAlgebra R) :
    quotientIrrelevantAlgEquiv M (Ideal.Quotient.mk _ f) = augmentation M R f :=
  (rfl)

end Augmentation

end GradedMobiusAlgebra

end Matroid
