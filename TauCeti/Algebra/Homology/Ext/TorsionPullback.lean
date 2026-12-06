/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.EquivFor
public import TauCeti.Algebra.Homology.Ext.Total
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Torsion annihilation and surjectivity of pullbacks on Ext and TotalExt

For an abelian category `C`, an object `M : C` killed by `ℓ : ℕ` (`ℓ • 𝟙 M = 0`), and an object
`N : C` with `Mono (ℓ • 𝟙 N)`, we prove that `ℓ` annihilates `Extⁿ(N, M)` and `TotalExt N M`, that
pullback along `cokernel.π (ℓ • 𝟙 N) : N ⟶ cokernel (ℓ • 𝟙 N)` is surjective on both `Extⁿ(-, M)`
and `TotalExt (-, M)`, and that any morphism `f : N ⟶ L` factoring after postcomposition through
`q ≫ cokernel.π (ℓ • 𝟙 R) ≫ j` with `IsExtEquivFor M q`, `Mono (ℓ • 𝟙 R)`, and `IsExtEquivFor M j`
induces surjective pullbacks on `Extⁿ(-, M)` and `TotalExt (-, M)`:

* `CategoryTheory.Abelian.Ext.comp_mk₀_nsmul_id` and `CategoryTheory.Abelian.Ext.mk₀_nsmul_id_comp`:
  composing on the right or left with `Ext.mk₀ (ℓ • 𝟙 _)` is multiplication by `ℓ`.
* `CategoryTheory.Abelian.shortExact_nsmul_cokernel`: short exactness of
  `0 ⟶ N --(ℓ • 𝟙 N)--> N ⟶ cokernel (ℓ • 𝟙 N) ⟶ 0` when `Mono (ℓ • 𝟙 N)`.
* `CategoryTheory.Abelian.TotalExt.mk₀_comp_surjective_iff` and
  `CategoryTheory.Abelian.IsExtEquivFor.bijective_totalExt_mk₀_comp_iff`: degreewise
  characterizations of surjectivity and bijectivity for `TotalExt.comp (TotalExt.mk₀ α)`.
* `CategoryTheory.Abelian.Ext.nsmul_eq_zero_of_nsmul_id_eq_zero` and
  `CategoryTheory.Abelian.TotalExt.nsmul_eq_zero_of_nsmul_id_eq_zero`: torsion annihilation.
* `CategoryTheory.Abelian.Ext.precomp_mk₀_cokernel_π_surjective`,
  `CategoryTheory.Abelian.TotalExt.mk₀_comp_cokernel_π_surjective`,
  `CategoryTheory.Abelian.Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π`, and
  `CategoryTheory.Abelian.TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π`: surjectivity of
  pullbacks on `Ext` and `TotalExt`.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/Cohomology/TorsionTheories.lean` (`New.Variety.TorsionCoeff.nsmul_totalH_eq_zero`,
  `New.Variety.TorsionCoeff.pullbackAlong_abCoker_pi_surjective`,
  `New.Variety.TorsionCoeff.pullbackAlong_oneLocConst_surjective`), generalized from
  `ℓ`-torsion functor coefficients on `C ⥤ AddCommGrpCat` to arbitrary abelian categories.
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- When `ℓ • 𝟙 N` is a monomorphism, `0 ⟶ N --(ℓ • 𝟙 N)--> N ⟶ cokernel (ℓ • 𝟙 N) ⟶ 0` is short
exact. -/
theorem shortExact_nsmul_cokernel {N : C} {ℓ : ℕ} [Mono (ℓ • 𝟙 N)] :
    (ShortComplex.mk (ℓ • 𝟙 N) (cokernel.π (ℓ • 𝟙 N)) (cokernel.condition _)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    inferInstance inferInstance

variable [HasExt.{w} C]

/-- Postcomposing with `Ext.mk₀ (ℓ • 𝟙 M)` is multiplication by `ℓ`. -/
@[simp]
theorem Ext.comp_mk₀_nsmul_id {N M : C} {n : ℕ} (ℓ : ℕ) (y : Ext.{w} N M n) :
    y.comp (Ext.mk₀ (ℓ • 𝟙 M)) (add_zero n) = ℓ • y := by
  induction ℓ with
  | zero => simp
  | succ k ih => simp [add_nsmul, Ext.mk₀_add, Ext.comp_add, ih, Ext.comp_mk₀_id]

/-- Precomposing with `Ext.mk₀ (ℓ • 𝟙 N)` is multiplication by `ℓ`. -/
@[simp]
theorem Ext.mk₀_nsmul_id_comp {N M : C} {n : ℕ} (ℓ : ℕ) (y : Ext.{w} N M n) :
    (Ext.mk₀ (ℓ • 𝟙 N)).comp y (zero_add n) = ℓ • y := by
  induction ℓ with
  | zero => simp
  | succ k ih => simp [add_nsmul, Ext.mk₀_add, Ext.add_comp, ih, Ext.mk₀_id_comp]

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

/-- If `ℓ • 𝟙 M = 0`, then `ℓ` annihilates `Extⁿ(N, M)` for every `N` and `n`. -/
theorem Ext.nsmul_eq_zero_of_nsmul_id_eq_zero {N M : C} {ℓ n : ℕ} (hM : ℓ • 𝟙 M = 0)
    (y : Ext.{w} N M n) : ℓ • y = 0 := by
  rw [← Ext.comp_mk₀_nsmul_id ℓ y, hM, Ext.mk₀_zero, Ext.comp_zero]

/-- If `ℓ • 𝟙 M = 0`, then `ℓ` annihilates `TotalExt N M` for every `N`. -/
theorem TotalExt.nsmul_eq_zero_of_nsmul_id_eq_zero {N M : C} {ℓ : ℕ} (hM : ℓ • 𝟙 M = 0)
    (y : TotalExt.{w} N M) : ℓ • y = 0 := by
  ext n
  simp only [DirectSum.smul_apply, DirectSum.zero_apply]
  exact Ext.nsmul_eq_zero_of_nsmul_id_eq_zero hM (y n)

/-- If `ℓ • 𝟙 N` is a monomorphism and `ℓ • 𝟙 M = 0`, then pullback along
`cokernel.π (ℓ • 𝟙 N) : N ⟶ cokernel (ℓ • 𝟙 N)` is surjective on `Extⁿ(-, M)`. -/
theorem Ext.precomp_mk₀_cokernel_π_surjective {N M : C} {ℓ : ℕ} [Mono (ℓ • 𝟙 N)]
    (hM : ℓ • 𝟙 M = 0) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (cokernel.π (ℓ • 𝟙 N))).precomp M (zero_add n)) := fun y ↦
  Ext.contravariant_sequence_exact₂ shortExact_nsmul_cokernel M y <| by
    rw [Ext.mk₀_nsmul_id_comp, Ext.nsmul_eq_zero_of_nsmul_id_eq_zero hM y]

/-- If `ℓ • 𝟙 N` is a monomorphism and `ℓ • 𝟙 M = 0`, then pullback along
`cokernel.π (ℓ • 𝟙 N) : N ⟶ cokernel (ℓ • 𝟙 N)` is surjective on `TotalExt (-, M)`. -/
theorem TotalExt.mk₀_comp_cokernel_π_surjective {N M : C} {ℓ : ℕ} [Mono (ℓ • 𝟙 N)]
    (hM : ℓ • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ (cokernel.π (ℓ • 𝟙 N)))) :=
  (TotalExt.mk₀_comp_surjective_iff _).mpr (Ext.precomp_mk₀_cokernel_π_surjective hM)

/-- If `f ≫ r = q ≫ cokernel.π (ℓ • 𝟙 R) ≫ j` where `q` and `j` are `Ext`-equivalences for `M`,
`ℓ • 𝟙 R` is a monomorphism, and `ℓ • 𝟙 M = 0`, then pullback along `f` is surjective on
`Extⁿ(-, M)` in every degree `n`. -/
theorem Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π {N L R Q M : C} {ℓ : ℕ}
    {f : N ⟶ L} {r : L ⟶ Q} {q : N ⟶ R} {j : cokernel (ℓ • 𝟙 R) ⟶ Q}
    (hfac : f ≫ r = q ≫ cokernel.π (ℓ • 𝟙 R) ≫ j) [Mono (ℓ • 𝟙 R)]
    (hq : IsExtEquivFor.{w} M q) (hj : IsExtEquivFor.{w} M j) (hM : ℓ • 𝟙 M = 0) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ f).precomp M (zero_add n)) := by
  have h := (hq.bijective n).surjective.comp
    ((Ext.precomp_mk₀_cokernel_π_surjective hM n).comp (hj.bijective n).surjective)
  rw [← Ext.precomp_mk₀_comp, ← Ext.precomp_mk₀_comp, ← hfac, Ext.precomp_mk₀_comp] at h
  exact h.of_comp

/-- If `f ≫ r = q ≫ cokernel.π (ℓ • 𝟙 R) ≫ j` where `q` and `j` are `Ext`-equivalences for `M`,
`ℓ • 𝟙 R` is a monomorphism, and `ℓ • 𝟙 M = 0`, then pullback along `f` is surjective on
`TotalExt (-, M)`. -/
theorem TotalExt.mk₀_comp_surjective_of_comp_eq_cokernel_π {N L R Q M : C} {ℓ : ℕ}
    {f : N ⟶ L} {r : L ⟶ Q} {q : N ⟶ R} {j : cokernel (ℓ • 𝟙 R) ⟶ Q}
    (hfac : f ≫ r = q ≫ cokernel.π (ℓ • 𝟙 R) ≫ j) [Mono (ℓ • 𝟙 R)]
    (hq : IsExtEquivFor.{w} M q) (hj : IsExtEquivFor.{w} M j) (hM : ℓ • 𝟙 M = 0) :
    Function.Surjective (TotalExt.comp (Z := M) (TotalExt.mk₀ f)) :=
  (TotalExt.mk₀_comp_surjective_iff f).mpr
    (Ext.precomp_mk₀_surjective_of_comp_eq_cokernel_π hfac hq hj hM)

end CategoryTheory.Abelian
