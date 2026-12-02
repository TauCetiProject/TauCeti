/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Data.Rat.Defs
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Order.Ring.Opposite
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.GroupTheory.Divisible.Rat
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Units

/-!
# The Kummer sequence and rational Tate module of a functor to abelian groups

For any functor `G : C ⥤ AddCommGrpCat`, evaluation at `1 : ℚ` gives a natural transformation
`CategoryTheory.evalOneNatTrans G` from `CategoryTheory.homRatFunctor G` (`c ↦ (ℚ →+ G.obj c)`)
to `G`. Its objectwise kernel is the rational Tate module functor
`CategoryTheory.ratTateFunctor G` (`c ↦ {χ : ℚ →+ G.obj c // χ 1 = 0}`), forming the short complex
`CategoryTheory.ratTateShortComplex G`.

## Main results

* `CategoryTheory.ratTateFunctor_hasFlatValues`: `ratTateFunctor G` always has flat values over `ℤ`.
* `CategoryTheory.ratTateFunctor_apply_inv_nsmul`: for `χ ∈ (ratTateFunctor G).obj c` and `n : ℕ`,
  `n • χ (n : ℚ)⁻¹ = 0`.
* `CategoryTheory.ratTateShortComplex_shortExact_iff`: `ratTateShortComplex G` is short exact if
  and only if multiplication by every nonzero `n : ℕ` is surjective on every `G.obj c`.
* `CategoryTheory.kummerShortComplex_shortExact`: for `g : C ⥤ CommRingCat` taking values in
  absolutely integrally closed rings, `ratTateShortComplex (g ⋙ CommRingCat.unitsAddFunctor)` is
  short exact.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (declarations `New.Variety.kummerSeq`,
  `New.Variety.tateModule`, `New.Variety.shortExact_kummerSeq`,
  `New.Variety.tateModule_apply_inv_mem_rootsOfUnity`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  Adapted and generalized to arbitrary functors to abelian groups and arbitrary functors to
  absolutely integrally closed commutative rings.
-/

public section

open CategoryTheory

universe w v u

namespace CommRingCat

/-- The functor sending a commutative ring `R` to its unit group written additively,
`Additive Rˣ`. -/
@[expose] def unitsAddFunctor : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (Additive Rˣ)
  map f := AddCommGrpCat.ofHom (Units.map f.hom.toMonoidHom).toAdditive
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl
  map_comp _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl

end CommRingCat

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The functor sending `c : C` to the abelian group of additive homomorphisms `ℚ →+ G.obj c`. -/
@[expose] def homRatFunctor (G : C ⥤ AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} where
  obj c := AddCommGrpCat.of (ℚ →+ G.obj c)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.compHom (G.map f).hom)
  map_id _ := by ext χ q; simp
  map_comp f g := by ext χ q; simp

/-- Evaluation at `1 : ℚ`, as a natural transformation `homRatFunctor G ⟶ G`. -/
@[expose] def evalOneNatTrans (G : C ⥤ AddCommGrpCat.{w}) : homRatFunctor G ⟶ G where
  app _ := AddCommGrpCat.ofHom (AddMonoidHom.eval (1 : ℚ))
  naturality _ _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl

/-- The rational Tate module functor of `G : C ⥤ AddCommGrpCat`: its value at `c` is the kernel
of evaluation at `1 : ℚ` on `ℚ →+ G.obj c`. -/
@[expose] def ratTateFunctor (G : C ⥤ AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} where
  obj c := AddCommGrpCat.of (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker
  map f := AddCommGrpCat.ofHom
    (((AddMonoidHom.compHom (G.map f).hom).comp (AddMonoidHom.eval (1 : ℚ)).ker.subtype).codRestrict
      (AddMonoidHom.eval (1 : ℚ)).ker fun χ ↦ by
        rw [AddMonoidHom.mem_ker]
        exact (congrArg (G.map f).hom (AddMonoidHom.mem_ker.mp χ.property)).trans (map_zero _))
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun χ ↦ Subtype.ext <|
    AddMonoidHom.ext fun q ↦ by simp
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun χ ↦ Subtype.ext <|
    AddMonoidHom.ext fun q ↦ by simp

/-- The rational Tate short complex `0 → ratTateFunctor G → homRatFunctor G → G → 0`, with the
second map given by evaluation at `1 : ℚ`. -/
@[expose] def ratTateShortComplex (G : C ⥤ AddCommGrpCat.{w}) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) where
  X₁ := ratTateFunctor G
  X₂ := homRatFunctor G
  X₃ := G
  f :=
    { app c :=
        AddCommGrpCat.ofHom (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker.subtype
      naturality _ _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl }
  g := evalOneNatTrans G
  zero := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun χ ↦
    AddMonoidHom.mem_ker.mp χ.property

/-- Every rational Tate module functor has flat values over `ℤ`, because `ℚ →+ G.obj c` is a
`ℚ`-vector space and hence torsion-free over `ℤ`. -/
instance ratTateFunctor_hasFlatValues (G : C ⥤ AddCommGrpCat.{w}) :
    (ratTateFunctor G).HasFlatValues where
  flat c := by
    let : Module ℚᵐᵒᵖ (ℚ →+ G.obj c) := AddMonoidHom.instDomMulActModule
    have : HasUniqueDiv (ℚ →+ G.obj c) := HasUniqueDiv.of_isTorsionFree ℚᵐᵒᵖ (ℚ →+ G.obj c)
    let φ : (ℚ →+ G.obj c) →+ G.obj c := AddMonoidHom.eval 1
    exact inferInstanceAs (Module.Flat ℤ φ.ker)

/-- Evaluating an element `χ` of `(ratTateFunctor G).obj c` at `(n : ℚ)⁻¹` produces an
`n`-torsion element of `G.obj c`. -/
theorem ratTateFunctor_apply_inv_nsmul (G : C ⥤ AddCommGrpCat.{w}) {c : C}
    (χ : (ratTateFunctor G).obj c) (n : ℕ) :
    n • χ.val (n : ℚ)⁻¹ = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]
    exact AddMonoidHom.mem_ker.mp χ.property

/-- The rational Tate short complex `0 → ratTateFunctor G → homRatFunctor G → G → 0` is short exact
if and only if every value `G.obj c` is `ℕ`-divisible. -/
theorem ratTateShortComplex_shortExact_iff (G : C ⥤ AddCommGrpCat.{w}) :
    (ratTateShortComplex G).ShortExact ↔
      ∀ (c : C) (n : ℕ), n ≠ 0 → Function.Surjective fun x : G.obj c ↦ n • x := by
  constructor
  · intro hS c n hn x
    have : Epi (evalOneNatTrans G) := hS.epi_g
    have hsurj : Function.Surjective ((evalOneNatTrans G).app c) :=
      (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨(χ : ℚ →+ G.obj c), hχ⟩ := hsurj x
    refine ⟨χ (n : ℚ)⁻¹, ?_⟩
    dsimp only
    rw [← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]
    exact hχ
  · intro hdiv
    refine ShortComplex.shortExact_of_forall_function_exact
      (fun _ ↦ Subtype.val_injective)
      (fun _ χ ↦ ⟨fun h ↦ ⟨⟨χ, h⟩, rfl⟩, by rintro ⟨⟨_, h⟩, rfl⟩; exact h⟩)
      (fun c x ↦ ?_)
    have hmul : ∀ n : ℕ, n ≠ 0 →
        Function.Surjective fun z : Multiplicative (G.obj c) ↦ z ^ n := fun n hn z ↦ by
      obtain ⟨y, hy⟩ := hdiv c n hn z.toAdd
      exact ⟨Multiplicative.ofAdd y, congrArg Multiplicative.ofAdd hy⟩
    obtain ⟨r, hr⟩ :=
      (TauCeti.forall_exists_monoidHom_rat_apply_ofAdd_one_iff.mpr hmul) (Multiplicative.ofAdd x)
    exact ⟨r.toAdditiveLeft, congrArg Multiplicative.toAdd hr⟩

/-- **Kummer sequence for functors to absolutely integrally closed rings.** For any functor
`g : C ⥤ CommRingCat` taking values in absolutely integrally closed rings, the sequence
`0 → 𝕋 → Hom(ℚ, G_m) → G_m → 0` is short exact. -/
theorem kummerShortComplex_shortExact (g : C ⥤ CommRingCat.{u})
    [∀ c, TauCeti.IsAbsolutelyIntegrallyClosed (g.obj c)] :
    (ratTateShortComplex (g ⋙ CommRingCat.unitsAddFunctor)).ShortExact :=
  (ratTateShortComplex_shortExact_iff _).mpr fun c n hn x ↦
    ⟨Additive.ofMul (RootableBy.root (A := (g.obj c)ˣ) x.toMul n),
      congrArg Additive.ofMul (RootableBy.root_cancel (A := (g.obj c)ˣ) x.toMul hn)⟩

end CategoryTheory
