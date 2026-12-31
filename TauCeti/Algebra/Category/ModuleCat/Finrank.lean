/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Finrank and rank of zero objects, biproducts and short exact sequences in `ModuleCat`

Vanishing and direct sums of objects of `ModuleCat R` are naturally expressed categorically, as
`CategoryTheory.Limits.IsZero` and biproducts `M ⊞ N`, while the dimension counts that consume them
speak of `Module.finrank`. This file supplies the translations between the two: the ring itself
has finrank one (`ModuleCat.finrank_of_self`), a zero object is finitely generated
(`ModuleCat.finite_of_isZero`) of finrank zero, a module isomorphic to a finite coproduct of
finitely generated modules is finitely generated (`ModuleCat.finite_of_iso_sigma`), and finrank is
additive on biproducts of finite free modules (`ModuleCat.finrank_biprod`, the analogue of
`FGModuleCat.finrank_biprod`). In a commuting square of morphisms of modules whose vertical sides
are an epimorphism and an isomorphism, the ranges of the horizontal sides have the same finrank
(`ModuleCat.finrank_range_hom_eq_of_comp_eq`).

Over a ring satisfying the rank-nullity theorem (`HasRankNullity`), such as a division ring or a
commutative domain, the rank is additive on every short exact sequence
(`CategoryTheory.ShortComplex.ShortExact.moduleCat_rank_eq_add`), and finrank is additive on every
short exact sequence whose middle term is finitely generated
(`CategoryTheory.ShortComplex.ShortExact.moduleCat_finrank_eq_add`), hence on binary biproducts
(`ModuleCat.finrank_biprod_of_hasRankNullity`) and finite biproducts
(`ModuleCat.finrank_biproduct`) of finitely generated modules, and so on every finitely generated
module isomorphic to a finite coproduct (`ModuleCat.finrank_eq_sum_of_iso_sigma`, and
`ModuleCat.finrank_eq_natCard_mul_of_iso_sigma_const` for copies of one module). Unlike Mathlib's
`ModuleCat.free_shortExact_rank_add` and `ModuleCat.free_shortExact_finrank_add`, no freeness is
assumed, so this covers biproducts and sequences of finitely generated abelian groups with torsion.

Over a field, in an exact sequence `U → V → W` with `U` and `W` finite-dimensional, bounds `p` and
`q` on the dimensions of `U` and `W` with `p + q ≤ dim V` are attained by `U`, and `U → V` is
injective (`CategoryTheory.ShortComplex.Exact.moduleCat_injective_and_finrank_eq`).

The first translation is what bounds the `Module.finrank` support of a bounded complex of vector
spaces by its bounding interval, which is in turn what makes Mathlib's `finsum`-based Euler
characteristic of such a complex an honest finite sum. For an `ℕ`-indexed family vanishing from
some degree on, `ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range` records that finite sum
directly.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace ModuleCat

variable {R : Type u} [Ring R]

/-- A zero object of `ModuleCat R` is a finitely generated module. -/
theorem finite_of_isZero {X : ModuleCat.{v} R} (hX : IsZero X) : Module.Finite R X :=
  have := subsingleton_of_isZero hX
  inferInstance

/-- A module isomorphic to a coproduct `∐ W` of finitely many finitely generated modules is
finitely generated. -/
theorem finite_of_iso_sigma {ι : Type*} [Finite ι] {X : ModuleCat.{v} R}
    {W : ι → ModuleCat.{v} R} [∀ i, Module.Finite R (W i)] (e : X ≅ ∐ W) : Module.Finite R X :=
  have := finite_biproduct W
  Module.Finite.equiv (e ≪≫ (biproduct.isoCoproduct W).symm).symm.toLinearEquiv

section Nontrivial

variable [Nontrivial R]

/-- The ring `R`, as an object of `ModuleCat R`, has finrank one. -/
theorem finrank_of_self (R : Type u) [Ring R] [StrongRankCondition R] :
    Module.finrank R (ModuleCat.of R R) = 1 :=
  Module.finrank_self R

/-- A zero object in `ModuleCat R` has finrank zero. -/
theorem finrank_eq_zero_of_isZero {X : ModuleCat.{v} R} (hX : IsZero X) :
    Module.finrank R X = 0 :=
  have := subsingleton_of_isZero hX
  Module.finrank_zero_of_subsingleton

/-- If an `ℕ`-indexed family in `ModuleCat R` vanishes from degree `N` on, the alternating
`finsum` of its finranks is the honest finite sum over the degrees below `N`. -/
theorem finsum_neg_one_pow_finrank_eq_sum_range {M : ℕ → ModuleCat.{v} R} {N : ℕ}
    (hN : ∀ n ≥ N, IsZero (M n)) :
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Module.finrank R (M n) =
      ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * Module.finrank R (M n) := by
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  contrapose hn
  simp [finrank_eq_zero_of_isZero (hN n (by simpa using hn))]

end Nontrivial

/-- In a commuting square `e₁ ≫ g = f ≫ e₂` in `ModuleCat R` with `e₁` an epimorphism and `e₂` an
isomorphism, the ranges of `f` and `g` have the same finrank. This is
`LinearMap.finrank_range_eq_of_comp_eq` for morphisms of `ModuleCat R`. -/
theorem finrank_range_hom_eq_of_comp_eq {M N M' N' : ModuleCat.{v} R} {f : M ⟶ N}
    {g : M' ⟶ N'} {e₁ : M ⟶ M'} {e₂ : N ⟶ N'} [Epi e₁] [IsIso e₂] (h : e₁ ≫ g = f ≫ e₂) :
    Module.finrank R (LinearMap.range g.hom) = Module.finrank R (LinearMap.range f.hom) :=
  LinearMap.finrank_range_eq_of_comp_eq f.hom (asIso e₂).toLinearEquiv
    ((epi_iff_surjective e₁).1 inferInstance)
    ((hom_comp _ _).symm.trans ((congrArg Hom.hom h).trans (hom_comp _ _)))

/-- The finrank of a biproduct of finite free modules is the sum of their finranks. -/
@[simp]
theorem finrank_biprod [StrongRankCondition R] (M N : ModuleCat.{v} R)
    [Module.Free R M] [Module.Free R N] [Module.Finite R M] [Module.Finite R N] :
    Module.finrank R ↑(M ⊞ N) = Module.finrank R M + Module.finrank R N :=
  (biprodIsoProd M N).toLinearEquiv.finrank_eq.trans Module.finrank_prod

end ModuleCat

namespace CategoryTheory.ShortComplex.ShortExact

/-- Over a ring with the rank-nullity property, such as a division ring or a commutative domain, the
rank is additive on a short exact sequence of modules. -/
theorem moduleCat_rank_eq_add {R : Type u} [Ring R] [HasRankNullity.{v} R]
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) :
    Module.rank R S.X₂ = Module.rank R S.X₁ + Module.rank R S.X₃ := by
  -- Rank-nullity for `g`, whose kernel is the image of the injective map `f`.
  rw [S.g.hom.rank_eq_of_surjective hS.moduleCat_surjective_g, ← hS.exact.moduleCat_range_eq_ker,
    (LinearEquiv.ofInjective _ hS.moduleCat_injective_f).rank_eq.symm, add_comm]

variable {R : Type u} [Ring R] [StrongRankCondition R] [HasRankNullity.{v} R]

/-- Over a ring with the rank-nullity property, finrank is additive on a short exact sequence of
modules whose middle term is finitely generated. -/
theorem moduleCat_finrank_eq_add {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    [Module.Finite R S.X₂] :
    Module.finrank R S.X₂ = Module.finrank R S.X₁ + Module.finrank R S.X₃ := by
  -- Take `Cardinal.toNat` of the rank identity; the middle rank, hence both summands, is finite.
  have h := hS.moduleCat_rank_eq_add
  have h₂ : Module.rank R S.X₁ + Module.rank R S.X₃ < Cardinal.aleph0 :=
    h ▸ Module.rank_lt_aleph0 R S.X₂
  simp only [Module.finrank]
  rw [h, Cardinal.toNat_add (le_self_add.trans_lt h₂) (le_add_self.trans_lt h₂)]

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ShortComplex.Exact

/-- **Bounds attained in an exact sequence of vector spaces.** In an exact sequence `U → V → W` of
vector spaces with `U` and `W` finite-dimensional, if the dimensions of `U` and `W` are bounded by
numbers `p` and `q` with `p + q ≤ dim V`, then `U → V` is injective and the first bound is attained.
-/
theorem moduleCat_injective_and_finrank_eq {K : Type u} [Field K]
    {T : ShortComplex (ModuleCat.{v} K)} (hT : T.Exact) (h₁ : Module.Finite K T.X₁)
    (h₃ : Module.Finite K T.X₃) {p q : ℕ} (hp : Module.finrank K T.X₁ ≤ p)
    (hq : Module.finrank K T.X₃ ≤ q) (hpq : p + q ≤ Module.finrank K T.X₂) :
    Function.Injective T.f ∧ Module.finrank K T.X₁ = p := by
  have hex : Function.Exact T.f.hom T.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hT
  have hex' : Function.Exact T.f.hom T.g.hom.rangeRestrict :=
    fun v ↦ Subtype.ext_iff.trans (hex v)
  have : Module.Finite K T.X₂ := Module.Finite.of_exact hex' T.g.hom.surjective_rangeRestrict
  have h₁ := T.f.hom.finrank_range_add_finrank_ker
  have h₂ := T.g.hom.finrank_range_add_finrank_ker
  have h₃ := T.g.hom.range.finrank_le
  rw [hex.linearMap_ker_eq] at h₂
  have hker : Module.finrank K T.f.hom.ker = 0 := by omega
  exact ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 hker), by omega⟩

end CategoryTheory.ShortComplex.Exact

namespace ModuleCat

variable {R : Type u} [Ring R] [StrongRankCondition R] [HasRankNullity.{v} R]

/-- Over a ring satisfying the strong rank condition and the rank-nullity property
(`HasRankNullity`), such as a division ring or a commutative domain, the finrank of a binary
biproduct of finitely generated modules is the sum of their finranks, without assuming freeness. -/
theorem finrank_biprod_of_hasRankNullity (M N : ModuleCat.{v} R)
    [Module.Finite R M] [Module.Finite R N] :
    Module.finrank R ↑(M ⊞ N) = Module.finrank R M + Module.finrank R N := by
  have : Module.Finite R ↑(M ⊞ N) := Module.Finite.equiv (biprodIsoProd M N).symm.toLinearEquiv
  exact (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact.moduleCat_finrank_eq_add

/-- Over a ring satisfying the strong rank condition and the rank-nullity property
(`HasRankNullity`), such as a division ring or a commutative domain, the finrank of a finite
biproduct of finitely generated modules is the sum of their finranks. Unlike
`ModuleCat.finrank_biprod`, no freeness is assumed, so this covers finitely generated abelian
groups with torsion. -/
theorem finrank_biproduct {ι : Type*} [Fintype ι] (V : ι → ModuleCat.{v} R)
    [∀ i, Module.Finite R (V i)] :
    Module.finrank R (⨁ V : ModuleCat.{v} R) = ∑ i, Module.finrank R (V i) := by
  refine Fintype.induction_empty_option
    (P := fun α [Fintype α] ↦ ∀ (W : α → ModuleCat.{v} R) [∀ i, Module.Finite R (W i)],
      Module.finrank R (⨁ W : ModuleCat.{v} R) = ∑ i, Module.finrank R (W i))
    ?_ ?_ ?_ ι V
  · intro α β _ e ih W _
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have hsum := Equiv.sum_comp e (fun i ↦ Module.finrank R (W i))
    rw [((biproduct.whiskerEquiv e fun _ ↦ Iso.refl _).symm).toLinearEquiv.finrank_eq,
      ih (fun a ↦ W (e a)), hsum]
  · intro W _
    have := subsingleton_of_isZero (TauCeti.isZero_biproduct_of_isEmpty W)
    simp [Module.finrank_zero_of_subsingleton]
  · intro α _ ih W _
    have : Module.Finite R (⨁ fun j ↦ W (some j) : ModuleCat.{v} R) :=
      finite_biproduct (fun j ↦ W (some j))
    rw [(TauCeti.biproductOptionIso W).toLinearEquiv.finrank_eq,
      finrank_biprod_of_hasRankNullity, ih (fun j ↦ W (some j)), Fintype.sum_option]

/-- Over a ring satisfying the strong rank condition and the rank-nullity property
(`HasRankNullity`), such as a division ring or a commutative domain, a finitely generated module
isomorphic to a finite coproduct `∐ W` has finrank the sum of the finranks of the `W i`. -/
theorem finrank_eq_sum_of_iso_sigma {ι : Type*} [Fintype ι] {X : ModuleCat.{v} R}
    [Module.Finite R X] {W : ι → ModuleCat.{v} R} (e : X ≅ ∐ W) :
    Module.finrank R X = ∑ i, Module.finrank R (W i) := by
  let e' := e ≪≫ (biproduct.isoCoproduct W).symm
  have := Module.Finite.equiv e'.toLinearEquiv
  have := finite_of_finite_biproduct W
  rw [e'.toLinearEquiv.finrank_eq, finrank_biproduct]

/-- Over a ring satisfying the strong rank condition and the rank-nullity property
(`HasRankNullity`), such as a division ring or a commutative domain, a module isomorphic to a
coproduct `∐ _ : ι, V` of finitely many copies of a finitely generated module `V` has finrank
`Nat.card ι * finrank V`. -/
theorem finrank_eq_natCard_mul_of_iso_sigma_const {ι : Type*} [Finite ι] {X V : ModuleCat.{v} R}
    [Module.Finite R V] (e : X ≅ ∐ fun _ : ι ↦ V) :
    Module.finrank R X = Nat.card ι * Module.finrank R V := by
  have := Fintype.ofFinite ι
  have := finite_of_iso_sigma e
  rw [finrank_eq_sum_of_iso_sigma e, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

end ModuleCat
