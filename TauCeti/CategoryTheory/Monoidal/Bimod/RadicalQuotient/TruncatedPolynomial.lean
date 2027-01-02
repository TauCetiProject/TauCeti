/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod.RadicalQuotient
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# The exponent-four lift in truncated polynomial algebras

Over any field, the ideal `(x)` in `k[x]/(x²)` and the kernel of the projection from
`k[x]/(x⁴)` both have exponent two, while the lifted ideal has exponent four.
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj Polynomial

universe u

namespace CategoryTheory.MonoidalCategory.RadicalQuotient

noncomputable section

variable (k : Type u) [CommRing k]

/-- The principal polynomial ideal `(X)`. -/
abbrev polynomialIdeal : Ideal k[X] := Ideal.span {X}

/-- The fourth truncated polynomial algebra. -/
abbrev fourthQuotient := k[X] ⧸ (polynomialIdeal k) ^ 4

/-- The second truncated polynomial algebra. -/
abbrev secondQuotient := k[X] ⧸ (polynomialIdeal k) ^ 2

/-- The actual projection `k[X]/(X⁴) → k[X]/(X²)`. -/
abbrev truncatedProjection : fourthQuotient k →+* secondQuotient k :=
  Ideal.Quotient.factorPow (polynomialIdeal k) (show 2 ≤ 4 by decide)

/-- The ideal `(x)` in the fourth truncated polynomial algebra. -/
abbrev liftedIdeal : Ideal (fourthQuotient k) :=
  (polynomialIdeal k).map (Ideal.Quotient.mk ((polynomialIdeal k) ^ 4))

/-- The ideal `(x)` in the second truncated polynomial algebra. -/
abbrev targetIdeal : Ideal (secondQuotient k) :=
  (polynomialIdeal k).map (Ideal.Quotient.mk ((polynomialIdeal k) ^ 2))

/-- The inverse image of `(x)` is exactly the lifted principal ideal. -/
lemma truncatedProjection_comap : (targetIdeal k).comap (truncatedProjection k) = liftedIdeal k :=
  Ideal.map_mk_comap_factorPow (polynomialIdeal k) (by decide) (by decide)

/-- The kernel of the actual projection is the image of `(X²)`. -/
lemma truncatedProjection_ker : RingHom.ker (truncatedProjection k) =
    ((polynomialIdeal k) ^ 2).map (Ideal.Quotient.mk ((polynomialIdeal k) ^ 4)) :=
  Ideal.Quotient.factor_ker _

/-- The target ideal has square zero. -/
lemma targetIdeal_sq : (targetIdeal k) ^ 2 = ⊥ := by
  rw [targetIdeal, ← Ideal.map_pow, Ideal.map_quotient_self]

/-- The kernel of the projection has square zero. -/
lemma truncatedProjection_ker_sq : RingHom.ker (truncatedProjection k) ^ 2 = ⊥ := by
  rw [truncatedProjection_ker, ← Ideal.map_pow, ← pow_mul]
  norm_num

/-- The lifted ideal has fourth power zero. -/
lemma liftedIdeal_fourth : (liftedIdeal k) ^ 4 = ⊥ := by
  rw [liftedIdeal, ← Ideal.map_pow, Ideal.map_quotient_self]

/-- The class of `X^r` is nonzero whenever `r < n`. -/
lemma quotient_X_pow_ne_zero [Nontrivial k] {n r : ℕ} (h : r < n) :
    Ideal.Quotient.mk ((polynomialIdeal k) ^ n) (X ^ r) ≠ 0 := by
  rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, polynomialIdeal, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro H
  have := H r h
  simp at this

/-- The lift really needs exponent four: its cube is nonzero. -/
lemma liftedIdeal_cube_ne_bot [Nontrivial k] : (liftedIdeal k) ^ 3 ≠ ⊥ := by
  intro h
  have hx : Ideal.Quotient.mk ((polynomialIdeal k) ^ 4) (X : k[X]) ∈ liftedIdeal k :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
  have hp := Ideal.pow_mem_pow hx 3
  rw [h, Ideal.mem_bot, ← map_pow] at hp
  exact quotient_X_pow_ne_zero k (by decide : 3 < 4) hp
/-- The square-zero target ideal is nonzero. -/
lemma targetIdeal_ne_bot [Nontrivial k] : targetIdeal k ≠ ⊥ := by
  intro h
  have hx : Ideal.Quotient.mk ((polynomialIdeal k) ^ 2) (X : k[X]) ∈ targetIdeal k :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))
  rw [h, Ideal.mem_bot] at hx
  exact quotient_X_pow_ne_zero k (by decide : 1 < 2) (by simpa only [pow_one] using hx)

/-- The square-zero projection kernel is nonzero. -/
lemma truncatedProjection_ker_ne_bot [Nontrivial k] : RingHom.ker (truncatedProjection k) ≠ ⊥ := by
  intro h
  have hx : (X : k[X]) ^ 2 ∈ (polynomialIdeal k) ^ 2 :=
    Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2
  have hp := Ideal.mem_map_of_mem (Ideal.Quotient.mk ((polynomialIdeal k) ^ 4)) hx
  rw [← truncatedProjection_ker, h, Ideal.mem_bot] at hp
  exact quotient_X_pow_ne_zero k (by decide : 2 < 4) hp

private lemma augmentation_relation (f : k[X]) (hf : f ∈ (polynomialIdeal k) ^ 4) :
    Polynomial.aeval (0 : k) f = 0 := by
  have hX : polynomialIdeal k ≤ RingHom.ker (Polynomial.aeval (0 : k)).toRingHom := by
    rw [polynomialIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp
  exact RingHom.mem_ker.mp (hX (Ideal.pow_le_self (by decide : 4 ≠ 0) hf))

/-- Evaluation at zero on the fourth truncated algebra, as an actual algebra homomorphism. -/
def augmentation : fourthQuotient k →ₐ[k] k :=
  Ideal.Quotient.liftₐ ((polynomialIdeal k) ^ 4) (Polynomial.aeval (0 : k))
    (augmentation_relation k)

/-- Constants show that the actual augmentation is surjective. -/
lemma augmentation_surjective : Function.Surjective (augmentation k) := by
  intro a
  refine ⟨Ideal.Quotient.mk ((polynomialIdeal k) ^ 4) (C a), ?_⟩
  erw [augmentation, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk, Polynomial.aeval_C]
  simp

/-- The truncated projection as an actual algebra homomorphism. -/
def truncatedProjectionAlg : fourthQuotient k →ₐ[k] secondQuotient k where
  __ := truncatedProjection k
  commutes' _ := rfl

/-- The exponent-four lifting example uses this actual native monoid projection. -/
def truncatedProjectionMonoid :
    ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k (fourthQuotient k)) ⟶
      ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k (secondQuotient k)) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.map (AlgCat.ofHom (truncatedProjectionAlg k))

/-- The native truncated projection is an ambient epimorphism. -/
instance truncatedProjectionMonoid_epi : Epi (truncatedProjectionMonoid k).hom := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  exact Ideal.Quotient.factor_surjective
    (Ideal.pow_le_pow_right (by decide : 2 ≤ 4))

/-- The same projection as a native monoid morphism in the category of modules. -/
def augmentationMonoid :
    (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k (fourthQuotient k))) ⟶
      ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k k) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.map (AlgCat.ofHom (augmentation k))

/-- The native monoid map is an epimorphism on its actual underlying modules. -/
instance augmentationMonoid_epi : Epi (augmentationMonoid k).hom := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  exact augmentation_surjective k

/-- The actual augmentation is the cokernel of its ambient kernel subobject. -/
private noncomputable def augmentation_isColimit : IsColimit
    (CokernelCofork.ofπ (augmentationMonoid k).hom
      (kernelSubobject_arrow_comp (augmentationMonoid k).hom)) := by
  let p := (augmentationMonoid k).hom
  letI := normalEpiOfEpi p
  let K := kernelSubobject p
  have hF : K.Factors (NormalEpi.g (f := p)) :=
    kernelSubobject_factors p _ (NormalEpi.w (f := p))
  exact isCokernelOfComp (K.factorThru _ hF) (NormalEpi.g (f := p)) (NormalEpi.isColimit (f := p))
    (kernelSubobject_arrow_comp p) (K.factorThru_arrow _ hF)

/-- The native augmentation onto `k` has its unique monoid factorization through the
actual cokernel quotient. The unique factor is the identity of the native `k` algebra. -/
lemma augmentation_unique_factor : ∃! f :
    ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k k) ⟶
      ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k k),
    augmentationMonoid k ≫ f = augmentationMonoid k :=
  existsUnique_monoid_factor_of_cokernel
    (kernelSubobject (augmentationMonoid k).hom) (augmentationMonoid k)
    (kernelSubobject_arrow_comp _) (augmentation_isColimit k) (augmentationMonoid k)
    (kernelSubobject_arrow_comp _)

end

end CategoryTheory.MonoidalCategory.RadicalQuotient
