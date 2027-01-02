/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Generators of symmetric algebras

The canonical map from a module over a commutative semiring into its symmetric algebra is
injective, without a freeness assumption (`SymmetricAlgebra.ι_injective`). Its main application
is that an abelian Lie algebra embeds in its universal enveloping algebra, which is its symmetric
algebra (`TauCeti.UniversalEnvelopingAlgebra.ι_injective_of_isLieAbelian`).

The canonical generators generate the symmetric algebra (`SymmetricAlgebra.adjoin_range_ι`),
and so do the images of any spanning family
(`SymmetricAlgebra.adjoin_range_ι_comp_eq_top_of_span_eq_top`). So over a commutative ring the
symmetric algebra is integral over a subalgebra as soon as the elements of a spanning set are
(`SymmetricAlgebra.isIntegral_of_span_eq_top`).

For the symmetric algebra of the base semiring itself, every subset containing the degree-one
element `ι R R 1` generates the whole algebra (`SymmetricAlgebra.adjoin_eq_top_of_ι_one_mem`).
An algebra morphism whose range contains this element is therefore surjective, a criterion used
for coordinate morphisms of additive root subgroups.

A ring homomorphism out of a symmetric algebra is determined by its values on scalars and on
generators (`SymmetricAlgebra.ringHom_ext`), even when its target is nonassociative, and an
algebra homomorphism into a possibly noncommutative algebra is determined by its restriction to
generators (`SymmetricAlgebra.hom_ext`). The `ext` tactic reduces equality to agreement on scalars
and generators for ring homomorphisms and on generators alone for algebra homomorphisms. A linear
map into a possibly noncommutative algebra lifts to an algebra homomorphism out of
`SymmetricAlgebra R M` exactly when its values pairwise commute (`SymmetricAlgebra.liftOfCommute`),
generalizing `SymmetricAlgebra.lift` and its inverse (`SymmetricAlgebra.lift_symm_apply`).

Over a `ℚ`-algebra the symmetric algebra has unique divisibility
(`SymmetricAlgebra.instHasUniqueDiv`), being a `ℚ`-vector space through its scalars.
The scalars always act faithfully on it (`SymmetricAlgebra.instFaithfulSMul`). The symmetric algebra
of the zero module is the base semiring (`SymmetricAlgebra.algebraMap_bijective_of_subsingleton`).
-/

public section

namespace SymmetricAlgebra

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- The canonical map into the symmetric algebra is injective for every module over a
commutative semiring. -/
theorem ι_injective : Function.Injective (ι R M) := by
  -- Adapted from Mathlib's `TensorAlgebra.ι_leftInverse`.
  let : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  exact Function.LeftInverse.injective (g := (TrivSqZeroExt.sndHom R M).comp
    (lift (TrivSqZeroExt.inrHom R M)).toLinearMap) fun x ↦ by simp

variable (R M) in
/-- The symmetric algebra is generated as an algebra by the image of the generator map. -/
theorem adjoin_range_ι : Algebra.adjoin R (Set.range (ι R M)) = ⊤ :=
  top_unique fun x _ ↦ SymmetricAlgebra.induction R M (algebraMap_mem _)
    (fun m ↦ Algebra.subset_adjoin (Set.mem_range_self m)) (fun _ _ ↦ mul_mem)
    (fun _ _ ↦ add_mem) x

/-- The images of a spanning family generate the symmetric algebra as an algebra. -/
theorem adjoin_range_ι_comp_eq_top_of_span_eq_top {ι : Type*} (x : ι → M)
    (hx : Submodule.span R (Set.range x) = ⊤) :
    Algebra.adjoin R (Set.range (SymmetricAlgebra.ι R M ∘ x)) = ⊤ := by
  rw [Set.range_comp, ← Algebra.adjoin_span, Submodule.span_image, hx, Submodule.map_top,
    LinearMap.coe_range, adjoin_range_ι]

/-- The symmetric algebra of `M` is integral over a subalgebra `A` if the elements `ι m` are, for
`m` in a spanning set of `M`. -/
theorem isIntegral_of_span_eq_top {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (A : Subalgebra R (SymmetricAlgebra R M)) {s : Set M}
    (hs : Submodule.span R s = ⊤) (h : ∀ m ∈ s, IsIntegral A (ι R M m)) :
    Algebra.IsIntegral A (SymmetricAlgebra R M) := by
  have hle : Algebra.adjoin R (Set.range (ι R M ∘ ((↑) : s → M))) ≤
      (integralClosure A (SymmetricAlgebra R M)).restrictScalars R :=
    Algebra.adjoin_le <| Set.range_subset_iff.2 fun m ↦ h m m.property
  rw [adjoin_range_ι_comp_eq_top_of_span_eq_top _ (by rwa [Subtype.range_coe])] at hle
  exact ⟨fun _ ↦ hle Algebra.mem_top⟩

/-- Every subset of `R[x] = SymmetricAlgebra R R` containing the degree-one generator
`x = ι R R 1` generates it as an `R`-algebra. -/
theorem adjoin_eq_top_of_ι_one_mem {s : Set (SymmetricAlgebra R R)} (h : ι R R 1 ∈ s) :
    Algebra.adjoin R s = ⊤ := by
  rw [eq_top_iff, ← adjoin_range_ι R R, Algebra.adjoin_le_iff]
  rintro _ ⟨r, rfl⟩
  simpa only [SetLike.mem_coe, ← map_smul, smul_eq_mul, mul_one] using
    Subalgebra.smul_mem _ (Algebra.subset_adjoin h) r

/-- A ring homomorphism out of a symmetric algebra is determined by its values on scalars and on
generators. See note [partially-applied ext lemmas]. -/
@[ext high]
theorem ringHom_ext {A : Type*} [NonAssocSemiring A] {F G : SymmetricAlgebra R M →+* A}
    (h₁ : F.comp (algebraMap R _) = G.comp (algebraMap R _))
    (h₂ : ∀ m, F (ι R M m) = G (ι R M m)) : F = G := by
  refine RingHom.ext fun x ↦ ?_
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact DFunLike.congr_fun h₁ r
  | ι m => exact h₂ m
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- Two algebra homomorphisms out of a symmetric algebra into a (possibly noncommutative) algebra
agree if they agree on generators. See note [partially-applied ext lemmas]. -/
@[ext 1100]
theorem hom_ext {A : Type*} [Semiring A] [Algebra R A] {F G : SymmetricAlgebra R M →ₐ[R] A}
    (h : F.toLinearMap.comp (ι R M) = G.toLinearMap.comp (ι R M)) : F = G :=
  AlgHom.toRingHom_injective <| ringHom_ext (by ext; simp) fun m ↦ LinearMap.congr_fun h m

/-- The inverse of `SymmetricAlgebra.lift` restricts an algebra morphism to the generators: it
sends `H` to the linear map `x ↦ H (ι x)`. -/
@[simp]
theorem lift_symm_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (H : SymmetricAlgebra R M →ₐ[R] A) : lift.symm H = H.toLinearMap ∘ₗ ι R M :=
  lift.symm_apply_eq.2 <| by ext; simp

open scoped IsMulCommutative in
private def liftOfCommuteHom {A : Type*} [Semiring A] [Algebra R A] (f : M →ₗ[R] A)
    (hf : ∀ x y, Commute (f x) (f y)) : SymmetricAlgebra R M →ₐ[R] A :=
  let S := Algebra.adjoin R (Set.range f)
  letI : IsMulCommutative S :=
    Algebra.isMulCommutative_adjoin R <| by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _; exact hf x y
  S.val.comp <|
    lift (A := S) <| f.codRestrict S.toSubmodule fun m ↦
      Algebra.subset_adjoin (Set.mem_range_self m)

private theorem liftOfCommuteHom_ι {A : Type*} [Semiring A] [Algebra R A] (f : M →ₗ[R] A)
    (hf : ∀ x y, Commute (f x) (f y)) (m : M) :
    liftOfCommuteHom f hf (ι R M m) = f m := by
  simp only [liftOfCommuteHom, AlgHom.comp_apply, Subalgebra.coe_val, lift_ι_apply]
  exact LinearMap.codRestrict_apply _ _ m

/-- Universal property of `SymmetricAlgebra R M` into a (possibly noncommutative) `R`-algebra `A`:
`R`-algebra homomorphisms `SymmetricAlgebra R M →ₐ[R] A` correspond bijectively to `R`-linear maps
`M →ₗ[R] A` with pairwise-commuting values. -/
def liftOfCommute {A : Type*} [Semiring A] [Algebra R A] :
    {f : M →ₗ[R] A // ∀ x y, Commute (f x) (f y)} ≃ (SymmetricAlgebra R M →ₐ[R] A) where
  toFun f := liftOfCommuteHom f.val f.property
  invFun F :=
    ⟨F.toLinearMap.comp (ι R M), fun x y ↦ by
      simpa only [Commute, SemiconjBy, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        ← map_mul] using congrArg F (mul_comm (ι R M x) (ι R M y))⟩
  left_inv f := Subtype.ext <| LinearMap.ext fun m ↦ liftOfCommuteHom_ι f.val f.property m
  right_inv F := by
    ext m
    simp [liftOfCommuteHom_ι]

/-- Evaluating `SymmetricAlgebra.liftOfCommute` on a generator returns the underlying linear map. -/
@[simp]
theorem liftOfCommute_ι_apply {A : Type*} [Semiring A] [Algebra R A] (f : M →ₗ[R] A)
    (hf : ∀ x y, Commute (f x) (f y)) (m : M) :
    liftOfCommute ⟨f, hf⟩ (ι R M m) = f m :=
  liftOfCommuteHom_ι f hf m

/-- Precomposing `SymmetricAlgebra.liftOfCommute` with `SymmetricAlgebra.ι` recovers the linear
map. -/
@[simp]
theorem liftOfCommute_comp_ι {A : Type*} [Semiring A] [Algebra R A] (f : M →ₗ[R] A)
    (hf : ∀ x y, Commute (f x) (f y)) :
    (liftOfCommute ⟨f, hf⟩).toLinearMap.comp (ι R M) = f :=
  LinearMap.ext <| liftOfCommute_ι_apply f hf

/-- The inverse of `SymmetricAlgebra.liftOfCommute` restricts an algebra morphism to generators. -/
@[simp]
theorem coe_liftOfCommute_symm_apply {A : Type*} [Semiring A] [Algebra R A]
    (F : SymmetricAlgebra R M →ₐ[R] A) :
    (liftOfCommute.symm F : M →ₗ[R] A) = F.toLinearMap.comp (ι R M) :=
  (rfl)

/-- Over a `ℚ`-algebra the symmetric algebra has unique divisibility: it is a `ℚ`-vector space
through the scalars `ℚ → R`. -/
instance instHasUniqueDiv {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommMonoid M]
    [Module R M] : HasUniqueDiv (SymmetricAlgebra R M) :=
  letI : Module ℚ (SymmetricAlgebra R M) := Module.compHom _ (algebraMap ℚ R)
  HasUniqueDiv.of_module_rat _

/-- The scalars act faithfully on the symmetric algebra: they are a retract of it. -/
instance instFaithfulSMul : FaithfulSMul R (SymmetricAlgebra R M) :=
  (faithfulSMul_iff_algebraMap_injective R _).2 (algebraMap_leftInverse M).injective

variable (R M) in
/-- If `M` is the zero module, then the structure map `R → SymmetricAlgebra R M` is bijective. -/
theorem algebraMap_bijective_of_subsingleton [Subsingleton M] :
    Function.Bijective (algebraMap R (SymmetricAlgebra R M)) := by
  have h : (Algebra.ofId R (SymmetricAlgebra R M)).comp algebraMapInv = AlgHom.id R _ :=
    hom_ext (Subsingleton.elim _ _)
  exact ⟨(algebraMap_leftInverse M).injective, fun x ↦ ⟨algebraMapInv x, DFunLike.congr_fun h x⟩⟩

end SymmetricAlgebra

namespace AlgHom

/-- An algebra morphism into the symmetric algebra of the base semiring is surjective if its
range contains the degree-one generator. -/
theorem surjective_of_ι_one_mem_range {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (f : A →ₐ[R] SymmetricAlgebra R R)
    (hgen : SymmetricAlgebra.ι R R 1 ∈ f.range) : Function.Surjective f := by
  rw [← f.range_eq_top, eq_top_iff, ← SymmetricAlgebra.adjoin_range_ι, Algebra.adjoin_le_iff]
  rintro _ ⟨r, rfl⟩
  simpa only [SetLike.mem_coe, ← map_smul, smul_eq_mul, mul_one] using f.range.smul_mem hgen r

end AlgHom
