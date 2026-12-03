/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Defs
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.Algebra.Category.Ring.Units
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Order.Ring.Opposite
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.GroupTheory.Divisible.Rat
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Units

/-!
# The Kummer sequence and Tate module of a functor to abelian groups

For any functor `G : C ⥤ AddCommGrpCat`, evaluation at `1 : ℚ` gives a natural transformation
`CategoryTheory.Functor.evalOneNatTrans G` from `CategoryTheory.Functor.homRatFunctor G`
(`c ↦ (ℚ →+ G.obj c)`) to `G`. Its objectwise kernel is the integral Tate module functor
`CategoryTheory.Functor.tateFunctor G` (`c ↦ {χ : ℚ →+ G.obj c // χ 1 = 0}`, canonically
identifying `Hom(ℚ/ℤ, G)`), forming the short complex
`CategoryTheory.Functor.tateShortComplex G`.

## Main results

* `CategoryTheory.Functor.tateShortComplexIsLimitKernelFork`: `G.tateFunctor` is unconditionally
  the kernel of `G.evalOneNatTrans`.
* `CategoryTheory.Functor.tateFunctor_hasFlatValues`: `G.tateFunctor` always has flat values
  over `ℤ`.
* `CategoryTheory.Functor.tateFunctor_apply_inv_nsmul`: for `χ : G.tateFunctor.obj c` and `n : ℕ`,
  `n • χ.val (n : ℚ)⁻¹ = 0`.
* `CategoryTheory.Functor.tateShortComplex_shortExact_iff`: `G.tateShortComplex` is short exact if
  and only if multiplication by every nonzero `n : ℕ` is surjective on every `G.obj c`.
* `CategoryTheory.Functor.kummerShortComplex_shortExact`: for `g : C ⥤ CommRingCat.{w}` taking
  values in absolutely integrally closed rings, `(g ⋙ CommRingCat.additiveUnits).tateShortComplex`
  is short exact.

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

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

/-- The functor sending `c : C` to the abelian group of additive homomorphisms `ℚ →+ G.obj c`. -/
@[expose] def homRatFunctor (G : C ⥤ AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} where
  obj c := AddCommGrpCat.of (ℚ →+ G.obj c)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.compHom (G.map f).hom)
  map_id _ := by ext χ q; simp
  map_comp f g := by ext χ q; simp

@[simp]
theorem homRatFunctor_obj (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    G.homRatFunctor.obj c = AddCommGrpCat.of (ℚ →+ G.obj c) :=
  (rfl)

@[simp]
theorem homRatFunctor_map_apply (G : C ⥤ AddCommGrpCat.{w}) {c₁ c₂ : C} (f : c₁ ⟶ c₂)
    (χ : G.homRatFunctor.obj c₁) :
    G.homRatFunctor.map f χ = (G.map f).hom.comp χ :=
  rfl

/-- Evaluation at `1 : ℚ`, as a natural transformation `G.homRatFunctor ⟶ G`. -/
def evalOneNatTrans (G : C ⥤ AddCommGrpCat.{w}) : G.homRatFunctor ⟶ G where
  app _ := AddCommGrpCat.ofHom (AddMonoidHom.eval (1 : ℚ))
  naturality _ _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl

@[simp]
theorem evalOneNatTrans_app (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    G.evalOneNatTrans.app c =
      AddCommGrpCat.ofHom (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c) :=
  (rfl)

/-- The integral Tate module functor of `G : C ⥤ AddCommGrpCat`: its value at `c` is the kernel
of evaluation at `1 : ℚ` on `ℚ →+ G.obj c` (identifying `Hom(ℚ/ℤ, G.obj c)`). -/
@[expose] def tateFunctor (G : C ⥤ AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} where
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

@[simp]
theorem tateFunctor_obj (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    G.tateFunctor.obj c =
      AddCommGrpCat.of (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker :=
  (rfl)

@[simp]
theorem tateFunctor_map_apply_val (G : C ⥤ AddCommGrpCat.{w}) {c₁ c₂ : C} (f : c₁ ⟶ c₂)
    (χ : G.tateFunctor.obj c₁) :
    (G.tateFunctor.map f χ).val = (G.map f).hom.comp χ.val :=
  rfl

/-- The Tate short complex `0 → G.tateFunctor → G.homRatFunctor → G → 0`, with the second map
given by evaluation at `1 : ℚ`. -/
def tateShortComplex (G : C ⥤ AddCommGrpCat.{w}) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) where
  X₁ := G.tateFunctor
  X₂ := G.homRatFunctor
  X₃ := G
  f :=
    { app c :=
        AddCommGrpCat.ofHom (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker.subtype
      naturality _ _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl }
  g := G.evalOneNatTrans
  zero := by
    ext c χ
    exact AddMonoidHom.mem_ker.mp χ.property

@[simp]
theorem tateShortComplex_X₁ (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateShortComplex.X₁ = G.tateFunctor :=
  (rfl)

@[simp]
theorem tateShortComplex_X₂ (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateShortComplex.X₂ = G.homRatFunctor :=
  (rfl)

@[simp]
theorem tateShortComplex_X₃ (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateShortComplex.X₃ = G :=
  (rfl)

@[simp]
theorem tateShortComplex_f_app (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    G.tateShortComplex.f.app c =
      eqToHom (congrArg (fun F ↦ F.obj c) (tateShortComplex_X₁ G)) ≫
        AddCommGrpCat.ofHom
          (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker.subtype ≫
        eqToHom (congrArg (fun F ↦ F.obj c) (tateShortComplex_X₂ G)).symm :=
  (rfl)

@[simp]
theorem tateShortComplex_g (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateShortComplex.g =
      eqToHom (tateShortComplex_X₂ G) ≫ G.evalOneNatTrans ≫
        eqToHom (tateShortComplex_X₃ G).symm :=
  (rfl)

/-- `G.tateFunctor` is unconditionally the kernel of `G.evalOneNatTrans : G.homRatFunctor ⟶ G`. -/
noncomputable def tateShortComplexIsLimitKernelFork (G : C ⥤ AddCommGrpCat.{w}) :
    Limits.IsLimit (Limits.KernelFork.ofι G.tateShortComplex.f G.tateShortComplex.zero) :=
  Limits.evaluationJointlyReflectsLimits _ fun c ↦
    (Limits.KernelFork.isLimitMapConeEquiv _ _).symm <|
      Limits.IsLimit.ofIsoLimit (AddCommGrpCat.kernelIsLimit (G.evalOneNatTrans.app c))
        (Limits.Fork.ext (Iso.refl _) (by ext; rfl))

/-- Every Tate module functor has flat values over `ℤ`, because `ℚ →+ G.obj c` is a
`ℚ`-vector space and hence torsion-free over `ℤ`. -/
instance tateFunctor_hasFlatValues (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateFunctor.HasFlatValues where
  flat c := by
    let : Module ℚᵐᵒᵖ (ℚ →+ G.obj c) := AddMonoidHom.instDomMulActModule
    have : HasUniqueDiv (ℚ →+ G.obj c) := HasUniqueDiv.of_isTorsionFree ℚᵐᵒᵖ (ℚ →+ G.obj c)
    let φ : (ℚ →+ G.obj c) →+ G.obj c := AddMonoidHom.eval 1
    exact inferInstanceAs (Module.Flat ℤ φ.ker)

/-- Evaluating an element `χ` of `G.tateFunctor.obj c` at `(n : ℚ)⁻¹` produces an
`n`-torsion element of `G.obj c`. -/
@[simp]
theorem tateFunctor_apply_inv_nsmul (G : C ⥤ AddCommGrpCat.{w}) {c : C}
    (χ : G.tateFunctor.obj c) (n : ℕ) :
    n • χ.val (n : ℚ)⁻¹ = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [← _root_.map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]
    exact AddMonoidHom.mem_ker.mp χ.property

/-- The Tate short complex `0 → G.tateFunctor → G.homRatFunctor → G → 0` is short exact
if and only if every value `G.obj c` is `ℕ`-divisible. -/
theorem tateShortComplex_shortExact_iff (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateShortComplex.ShortExact ↔
      ∀ (c : C) (n : ℕ), n ≠ 0 → Function.Surjective fun x : G.obj c ↦ n • x := by
  constructor
  · intro hS c n hn x
    have : Epi G.evalOneNatTrans := hS.epi_g
    have hsurj : Function.Surjective (G.evalOneNatTrans.app c) :=
      (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
    have hmul : ∀ z : Multiplicative (G.obj c),
        ∃ r : Multiplicative ℚ →* Multiplicative (G.obj c), r (Multiplicative.ofAdd 1) = z := by
      intro z
      obtain ⟨(χ : ℚ →+ G.obj c), hχ⟩ := hsurj z.toAdd
      rw [evalOneNatTrans_app] at hχ
      exact ⟨χ.toMultiplicative, congrArg Multiplicative.ofAdd hχ⟩
    obtain ⟨y, hy⟩ :=
      (TauCeti.forall_exists_monoidHom_rat_apply_ofAdd_one_iff.mp hmul n hn)
        (Multiplicative.ofAdd x)
    exact ⟨y.toAdd, congrArg Multiplicative.toAdd hy⟩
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
`g : C ⥤ CommRingCat.{w}` taking values in absolutely integrally closed rings, the sequence
`0 → 𝕋 → Hom(ℚ, G_m) → G_m → 0` is short exact. -/
theorem kummerShortComplex_shortExact (g : C ⥤ CommRingCat.{w})
    [∀ c, TauCeti.IsAbsolutelyIntegrallyClosed (g.obj c)] :
    (g ⋙ CommRingCat.additiveUnits).tateShortComplex.ShortExact :=
  (tateShortComplex_shortExact_iff _).mpr fun c n hn x ↦
    ⟨Additive.ofMul (RootableBy.root (A := (g.obj c)ˣ) x.toMul n),
      congrArg Additive.ofMul (RootableBy.root_cancel (A := (g.obj c)ˣ) x.toMul hn)⟩

end CategoryTheory.Functor
