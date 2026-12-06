/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import TauCeti.Algebra.Homology.Ext.EquivFor
public import TauCeti.Algebra.Homology.Ext.Total
import Mathlib.CategoryTheory.Linear.Basic
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Torsion annihilation and surjectivity of pullbacks on Ext and TotalExt

For an `R`-linear abelian category `C` (`[Ring R] [Linear R C]`), a scalar `r : R`, an object
`M : C` killed by `r` (`r • 𝟙 M = 0`), and an object `N : C` with `Mono (r • 𝟙 N)`, we prove that
`r` annihilates `Extⁿ(N, M)`, that pullback along `cokernel.π (r • 𝟙 N) : N ⟶ cokernel (r • 𝟙 N)`
is surjective on `Extⁿ(-, M)` and `TotalExt (-, M)`, and that any morphism `f : N ⟶ L` factoring
after postcomposition through `q ≫ cokernel.π (r • 𝟙 R') ≫ j` with surjective pullbacks along `q`
and `j` induces surjective pullbacks on `Extⁿ(-, M)` and `TotalExt (-, M)`. The `ℕ`-scalar
(`ℓ • 𝟙 _`) versions follow by taking `R = ℤ`:

* `CategoryTheory.Abelian.Ext.comp_mk₀_smul_id` and `CategoryTheory.Abelian.Ext.mk₀_smul_id_comp`
  (plus `ℕ`-scalar specializations `Ext.comp_mk₀_nsmul_id` and `Ext.mk₀_nsmul_id_comp`): composing
  with `Ext.mk₀ (r • 𝟙 _)` is scalar multiplication by `r`.
* `CategoryTheory.Abelian.TotalExt.mk₀_comp_surjective_iff` and
  `CategoryTheory.Abelian.IsExtEquivFor.bijective_totalExt_mk₀_comp_iff`: degreewise
  characterizations of surjectivity and bijectivity for `TotalExt.comp (TotalExt.mk₀ α)`.
* `CategoryTheory.Abelian.Ext.smul_eq_zero_of_smul_id_eq_zero`,
  `CategoryTheory.Abelian.TotalExt.smul_eq_zero_of_smul_id_eq_zero`,
  `CategoryTheory.Abelian.Ext.nsmul_eq_zero_of_nsmul_id_eq_zero`, and
  `CategoryTheory.Abelian.TotalExt.nsmul_eq_zero_of_nsmul_id_eq_zero`: torsion annihilation.
* `CategoryTheory.Abelian.Ext.precomp_mk₀_cokernel_π_smul_surjective`,
  `CategoryTheory.Abelian.TotalExt.mk₀_comp_cokernel_π_smul_surjective`,
  `CategoryTheory.Abelian.Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul`,
  `CategoryTheory.Abelian.TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π_smul` (and their
  `ℕ`-scalar specializations): surjectivity of pullbacks on `Ext` and `TotalExt`.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/Cohomology/TorsionTheories.lean` (`New.Variety.TorsionCoeff.nsmul_totalH_eq_zero`,
  `New.Variety.TorsionCoeff.pullbackAlong_abCoker_pi_surjective`,
  `New.Variety.TorsionCoeff.pullbackAlong_oneLocConst_surjective`), generalized from
  `ℓ`-torsion functor coefficients on `C ⥤ AddCommGrpCat` to arbitrary `R`-linear abelian
  categories.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

section Linear

variable {R : Type*} [Ring R] [Linear R C]

/-- Postcomposing with `Ext.mk₀ (r • 𝟙 M)` is scalar multiplication by `r`. -/
@[simp]
theorem Ext.comp_mk₀_smul_id {N M : C} {n : ℕ} (r : R) (y : Ext.{w} N M n) :
    y.comp (Ext.mk₀ (r • 𝟙 M)) (add_zero n) = r • y :=
  (Ext.smul_eq_comp_mk₀ y r).symm

/-- Precomposing with `Ext.mk₀ (r • 𝟙 N)` is scalar multiplication by `r`. -/
@[simp]
theorem Ext.mk₀_smul_id_comp {N M : C} {n : ℕ} (r : R) (y : Ext.{w} N M n) :
    (Ext.mk₀ (r • 𝟙 N)).comp y (zero_add n) = r • y := by
  rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]

/-- If `r • 𝟙 M = 0`, then `r` annihilates `Extⁿ(N, M)` for every `N` and `n`. -/
theorem Ext.smul_eq_zero_of_smul_id_eq_zero {N M : C} {r : R} {n : ℕ} (hM : r • 𝟙 M = 0)
    (y : Ext.{w} N M n) : r • y = 0 := by
  rw [← Ext.comp_mk₀_smul_id r y, hM, Ext.mk₀_zero, Ext.comp_zero]

/-- If `r • 𝟙 M = 0`, then `r` annihilates `TotalExt N M` for every `N`. -/
theorem TotalExt.smul_eq_zero_of_smul_id_eq_zero {N M : C} {r : R} (hM : r • 𝟙 M = 0)
    (y : TotalExt.{w} N M) : r • y = 0 := by
  ext n
  simp only [DirectSum.smul_apply, DirectSum.zero_apply]
  exact Ext.smul_eq_zero_of_smul_id_eq_zero hM (y n)

/-- If `r • 𝟙 N` is a monomorphism and `r • 𝟙 M = 0`, then pullback along
`cokernel.π (r • 𝟙 N) : N ⟶ cokernel (r • 𝟙 N)` is surjective on `Extⁿ(-, M)`. -/
theorem Ext.precomp_mk₀_cokernel_π_smul_surjective {N M : C} {r : R} [Mono (r • 𝟙 N)]
    (hM : r • 𝟙 M = 0) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (cokernel.π (r • 𝟙 N))).precomp M (zero_add n)) := fun y ↦
  Ext.contravariant_sequence_exact₂ (TauCeti.cokernelSequence_shortExact (r • 𝟙 N)) M y <| by
    dsimp only [ShortComplex.cokernelSequence]
    rw [Ext.mk₀_smul_id_comp]
    exact Ext.smul_eq_zero_of_smul_id_eq_zero hM y

/-- If `f ≫ s = q ≫ cokernel.π (r • 𝟙 A) ≫ j` where pullbacks along `q` and `j` are surjective on
`Extⁿ(-, M)`, `r • 𝟙 A` is a monomorphism, and `r • 𝟙 M = 0`, then pullback along `f` is surjective
on `Extⁿ(-, M)`. -/
theorem Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul {N L A Q M : C} {r : R}
    {f : N ⟶ L} {s : L ⟶ Q} {q : N ⟶ A} {j : cokernel (r • 𝟙 A) ⟶ Q}
    (hfac : f ≫ s = q ≫ cokernel.π (r • 𝟙 A) ≫ j) [Mono (r • 𝟙 A)] {n : ℕ}
    (hq : Function.Surjective ((Ext.mk₀ q).precomp M (zero_add n)))
    (hj : Function.Surjective ((Ext.mk₀ j).precomp M (zero_add n))) (hM : r • 𝟙 M = 0) :
    Function.Surjective ((Ext.mk₀ f).precomp M (zero_add n)) := by
  have h := hq.comp ((Ext.precomp_mk₀_cokernel_π_smul_surjective hM n).comp hj)
  rw [← Ext.precomp_mk₀_comp, ← Ext.precomp_mk₀_comp, ← hfac, Ext.precomp_mk₀_comp] at h
  exact h.of_comp

end Linear

/-- Left multiplication by `TotalExt.mk₀ f` is surjective on `TotalExt (-, M)` if and only if
precomposition with `Ext.mk₀ f` is surjective on `Extⁿ(-, M)` in every degree `n`. -/
theorem TotalExt.mk₀_comp_surjective_iff {N L M : C} (f : N ⟶ L) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀.{w} f)) ↔
      ∀ n : ℕ, Function.Surjective ((Ext.mk₀.{w} f).precomp M (zero_add n)) := by
  have hfun : ⇑(TotalExt.comp (Z := M) (TotalExt.mk₀.{w} f)) =
      ⇑(DirectSum.map fun n ↦ (Ext.mk₀.{w} f).precomp M (zero_add n)) :=
    funext (TotalExt.mk₀_comp f)
  rw [hfun, DirectSum.map_surjective]

/-- A morphism `α` is an `Ext`-equivalence for `M` if and only if left multiplication by
`TotalExt.mk₀ α` is bijective on `TotalExt (-, M)`. -/
theorem IsExtEquivFor.bijective_totalExt_mk₀_comp_iff {A B M : C} (α : A ⟶ B) :
    IsExtEquivFor.{w} M α ↔
      Function.Bijective (TotalExt.comp (Z := M) (TotalExt.mk₀.{w} α)) := by
  have hfun : ⇑(TotalExt.comp (Z := M) (TotalExt.mk₀.{w} α)) =
      ⇑(DirectSum.map fun n ↦ (Ext.mk₀.{w} α).precomp M (zero_add n)) :=
    funext (TotalExt.mk₀_comp α)
  rw [hfun, Function.Bijective, DirectSum.map_injective, DirectSum.map_surjective, ← forall_and,
    isExtEquivFor_iff]
  rfl

/-- If `r • 𝟙 N` is a monomorphism and `r • 𝟙 M = 0` in an `R`-linear abelian category, then
pullback along `cokernel.π (r • 𝟙 N)` is surjective on `TotalExt (-, M)`. -/
theorem TotalExt.mk₀_comp_cokernel_π_smul_surjective {R : Type*} [Ring R] [Linear R C]
    {N M : C} {r : R} [Mono (r • 𝟙 N)] (hM : r • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ (cokernel.π (r • 𝟙 N)))) :=
  (TotalExt.mk₀_comp_surjective_iff _).mpr (Ext.precomp_mk₀_cokernel_π_smul_surjective hM)

/-- `TotalExt` counterpart of `Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul`. -/
theorem TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π_smul {R : Type*} [Ring R] [Linear R C]
    {N L A Q M : C} {r : R} {f : N ⟶ L} {s : L ⟶ Q} {q : N ⟶ A} {j : cokernel (r • 𝟙 A) ⟶ Q}
    (hfac : f ≫ s = q ≫ cokernel.π (r • 𝟙 A) ≫ j) [Mono (r • 𝟙 A)]
    (hq : ∀ n, Function.Surjective ((Ext.mk₀ q).precomp M (zero_add n)))
    (hj : ∀ n, Function.Surjective ((Ext.mk₀ j).precomp M (zero_add n))) (hM : r • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ f)) :=
  (TotalExt.mk₀_comp_surjective_iff f).mpr fun n ↦
    Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul hfac (hq n) (hj n) hM

/-- Postcomposing with `Ext.mk₀ (ℓ • 𝟙 M)` is multiplication by `ℓ`. -/
@[simp]
theorem Ext.comp_mk₀_nsmul_id {N M : C} {n : ℕ} (ℓ : ℕ) (y : Ext.{w} N M n) :
    y.comp (Ext.mk₀ (ℓ • 𝟙 M)) (add_zero n) = ℓ • y := by
  rw [← natCast_zsmul (𝟙 M) ℓ, Ext.comp_mk₀_smul_id]
  exact @Nat.cast_smul_eq_nsmul ℤ _ _ _ Ext.instModule ℓ y

/-- Precomposing with `Ext.mk₀ (ℓ • 𝟙 N)` is multiplication by `ℓ`. -/
@[simp]
theorem Ext.mk₀_nsmul_id_comp {N M : C} {n : ℕ} (ℓ : ℕ) (y : Ext.{w} N M n) :
    (Ext.mk₀ (ℓ • 𝟙 N)).comp y (zero_add n) = ℓ • y := by
  rw [← natCast_zsmul (𝟙 N) ℓ, Ext.mk₀_smul_id_comp]
  exact @Nat.cast_smul_eq_nsmul ℤ _ _ _ Ext.instModule ℓ y

/-- If `ℓ • 𝟙 M = 0`, then `ℓ` annihilates `Extⁿ(N, M)` for every `N` and `n`. -/
theorem Ext.nsmul_eq_zero_of_nsmul_id_eq_zero {N M : C} {ℓ n : ℕ} (hM : ℓ • 𝟙 M = 0)
    (y : Ext.{w} N M n) : ℓ • y = 0 := by
  rw [← natCast_zsmul (𝟙 M) ℓ] at hM
  rw [← @Nat.cast_smul_eq_nsmul ℤ _ _ _ Ext.instModule ℓ y]
  exact Ext.smul_eq_zero_of_smul_id_eq_zero hM y

/-- If `ℓ • 𝟙 M = 0`, then `ℓ` annihilates `TotalExt N M` for every `N`. -/
theorem TotalExt.nsmul_eq_zero_of_nsmul_id_eq_zero {N M : C} {ℓ : ℕ} (hM : ℓ • 𝟙 M = 0)
    (y : TotalExt.{w} N M) : ℓ • y = 0 := by
  rw [← natCast_zsmul (𝟙 M) ℓ] at hM
  convert TotalExt.smul_eq_zero_of_smul_id_eq_zero hM y using 1
  ext n
  exact (@Nat.cast_smul_eq_nsmul ℤ _ _ _ Ext.instModule ℓ (y n)).symm

/-- If `ℓ • 𝟙 N` is a monomorphism and `ℓ • 𝟙 M = 0`, then pullback along
`cokernel.π (ℓ • 𝟙 N)` is surjective on `Extⁿ(-, M)`. -/
theorem Ext.precomp_mk₀_cokernel_π_surjective {N M : C} {ℓ : ℕ} [Mono (ℓ • 𝟙 N)]
    (hM : ℓ • 𝟙 M = 0) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (cokernel.π (ℓ • 𝟙 N))).precomp M (zero_add n)) := by
  rw [← natCast_zsmul (𝟙 N) ℓ] at *
  rw [← natCast_zsmul (𝟙 M) ℓ] at hM
  exact Ext.precomp_mk₀_cokernel_π_smul_surjective hM n

/-- If `ℓ • 𝟙 N` is a monomorphism and `ℓ • 𝟙 M = 0`, then pullback along
`cokernel.π (ℓ • 𝟙 N)` is surjective on `TotalExt (-, M)`. -/
theorem TotalExt.mk₀_comp_cokernel_π_surjective {N M : C} {ℓ : ℕ} [Mono (ℓ • 𝟙 N)]
    (hM : ℓ • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ (cokernel.π (ℓ • 𝟙 N)))) :=
  (TotalExt.mk₀_comp_surjective_iff _).mpr (Ext.precomp_mk₀_cokernel_π_surjective hM)

/-- `ℕ`-scalar specialization of `Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul`. -/
theorem Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π {N L A Q M : C} {ℓ : ℕ}
    {f : N ⟶ L} {s : L ⟶ Q} {q : N ⟶ A} {j : cokernel (ℓ • 𝟙 A) ⟶ Q}
    (hfac : f ≫ s = q ≫ cokernel.π (ℓ • 𝟙 A) ≫ j) [Mono (ℓ • 𝟙 A)] {n : ℕ}
    (hq : Function.Surjective ((Ext.mk₀ q).precomp M (zero_add n)))
    (hj : Function.Surjective ((Ext.mk₀ j).precomp M (zero_add n))) (hM : ℓ • 𝟙 M = 0) :
    Function.Surjective ((Ext.mk₀ f).precomp M (zero_add n)) := by
  rw [← natCast_zsmul (𝟙 M) ℓ] at hM
  revert j hfac hj ‹Mono (ℓ • 𝟙 A)›
  rw [← natCast_zsmul (𝟙 A) ℓ]
  intro j hfac _ hj
  exact Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π_smul hfac hq hj hM

/-- `ℕ`-scalar specialization of `TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π_smul`. -/
theorem TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π {N L A Q M : C} {ℓ : ℕ}
    {f : N ⟶ L} {s : L ⟶ Q} {q : N ⟶ A} {j : cokernel (ℓ • 𝟙 A) ⟶ Q}
    (hfac : f ≫ s = q ≫ cokernel.π (ℓ • 𝟙 A) ≫ j) [Mono (ℓ • 𝟙 A)]
    (hq : ∀ n, Function.Surjective ((Ext.mk₀ q).precomp M (zero_add n)))
    (hj : ∀ n, Function.Surjective ((Ext.mk₀ j).precomp M (zero_add n))) (hM : ℓ • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ f)) :=
  (TotalExt.mk₀_comp_surjective_iff f).mpr fun n ↦
    Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π hfac (hq n) (hj n) hM

end CategoryTheory.Abelian
