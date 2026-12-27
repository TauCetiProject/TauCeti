/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.RingTheory.Length
public import TauCeti.Algebra.BigOperators.AlternatingSum
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.RingTheory.Length

/-!
# The length Euler characteristic of a homological functor

Let `F : C ⥤ R-Mod` be a homological functor on a pretriangulated category, equipped with a shift
sequence, so that `Fⁿ = F.shift n` is its cohomology in degree `n`. For an object `X` whose
cohomology modules `Fⁿ X` have finite length and vanish for all but finitely many `n`, this file
studies the Euler characteristic

`χ_F(X) = ∑ₙ (-1)ⁿ ℓ_R(Fⁿ X)`.

The objects with this finiteness property (`CategoryTheory.Functor.HasFiniteLengthCohomology`)
satisfy the two-out-of-three property for distinguished triangles, and `χ_F` is additive on
distinguished triangles of such objects.

`TauCeti.CategoryTheory.GrothendieckGroup.HomologicalFunctor` has the analogous statement for the
alternating class in the Grothendieck group of an essentially small abelian category. Here the
values lie in the category of all `R`-modules, whose Grothendieck group is zero, and the finiteness
of the cohomology is a condition on the object.

## Main declarations

* `CategoryTheory.Functor.HasFiniteLengthCohomology`: the cohomology `Fⁿ X` has finite length in
  each degree and vanishes in all but finitely many degrees.
* `CategoryTheory.Functor.lengthEulerChar`: the Euler characteristic `χ_F(X)`.
* `CategoryTheory.Functor.lengthEulerChar_eq_add`: additivity on distinguished triangles.
* `CategoryTheory.Functor.lengthEulerChar_shift`: `χ_F(X⟦m⟧) = (-1)ᵐ χ_F(X)`.
-/

public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [HasShift C ℤ] {R : Type*} [Ring R]
  (F : C ⥤ ModuleCat R) [F.ShiftSequence ℤ]

/-- An object `X` has *finite length cohomology* for `F` if the modules `Fⁿ X` have finite length
and vanish for all but finitely many `n`. -/
structure HasFiniteLengthCohomology (X : C) : Prop where
  isFiniteLength (n : ℤ) : IsFiniteLength R ((F.shift n).obj X)
  finite_nontrivial : {n : ℤ | Nontrivial ((F.shift n).obj X)}.Finite

/-- The **length Euler characteristic** `χ_F(X) = ∑ₙ (-1)ⁿ ℓ_R(Fⁿ X)` of an object `X` for a
functor `F` with values in `R`-modules and a shift sequence `Fⁿ`. It has this meaning when `X` has
finite length cohomology (`CategoryTheory.Functor.HasFiniteLengthCohomology`). In general a degree
in which `Fⁿ X` has infinite length contributes `0`, and the sum is `0` if infinitely many terms are
nonzero. -/
noncomputable def lengthEulerChar (X : C) : ℤ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * ((Module.length R ((F.shift n).obj X)).toNat : ℤ)

theorem lengthEulerChar_def (X : C) : F.lengthEulerChar X =
    ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * ((Module.length R ((F.shift n).obj X)).toNat : ℤ) :=
  (rfl)

variable {F}

/-- Finite length cohomology is invariant under isomorphism. -/
theorem HasFiniteLengthCohomology.of_iso {X Y : C} (e : X ≅ Y)
    (h : F.HasFiniteLengthCohomology X) : F.HasFiniteLengthCohomology Y where
  isFiniteLength n := ((F.shift n).mapIso e).toLinearEquiv.isFiniteLength (h.isFiniteLength n)
  finite_nontrivial := h.finite_nontrivial.subset fun n (_ : Nontrivial _) ↦
    ((F.shift n).mapIso e).toLinearEquiv.toEquiv.nontrivial

/-- Having finite length cohomology is invariant under the shift. -/
theorem HasFiniteLengthCohomology.shift {X : C} (h : F.HasFiniteLengthCohomology X) (m : ℤ) :
    F.HasFiniteLengthCohomology (X⟦m⟧) where
  isFiniteLength n := ((F.shiftIso m n (m + n) rfl).app X).symm.toLinearEquiv.isFiniteLength
    (h.isFiniteLength (m + n))
  finite_nontrivial := (h.finite_nontrivial.preimage (add_right_injective m).injOn).subset
    fun n (hn : Nontrivial _) ↦
      @Equiv.nontrivial _ _ ((F.shiftIso m n (m + n) rfl).app X).symm.toLinearEquiv.toEquiv hn

/-- The sum defining the Euler characteristic of an object with finite length cohomology is
finite. -/
theorem HasFiniteLengthCohomology.finite_support {X : C} (h : F.HasFiniteLengthCohomology X) :
    (Function.support fun n : ℤ ↦
      (n.negOnePow : ℤ) * ((Module.length R ((F.shift n).obj X)).toNat : ℤ)).Finite :=
  h.finite_nontrivial.subset fun n hn ↦ by
    by_contra hn'
    have := not_nontrivial_iff_subsingleton.1 hn'
    simp [Module.length_eq_zero] at hn

variable (F)

/-- Isomorphic objects have the same Euler characteristic. -/
theorem lengthEulerChar_congr {X Y : C} (e : X ≅ Y) : F.lengthEulerChar X = F.lengthEulerChar Y :=
  finsum_congr fun n ↦ by rw [((F.shift n).mapIso e).toLinearEquiv.length_eq]

/-- The Euler characteristic is the finite alternating sum over any finite set of degrees containing
those in which the cohomology is nonzero. -/
theorem lengthEulerChar_eq_finiteEulerSum (X : C) {s : Finset ℤ}
    (hs : ∀ n ∉ s, Subsingleton ((F.shift n).obj X)) :
    F.lengthEulerChar X = TauCeti.finiteEulerSum
      (fun n ↦ ((Module.length R ((F.shift n).obj X)).toNat : ℤ)) s := by
  rw [TauCeti.finiteEulerSum_def]
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  by_contra hns
  have := hs n hns
  simp [Module.length_eq_zero] at hn

/-- Shifting an object by `m` multiplies its Euler characteristic by `(-1)ᵐ`. -/
@[simp]
theorem lengthEulerChar_shift (X : C) (m : ℤ) :
    F.lengthEulerChar (X⟦m⟧) = (m.negOnePow : ℤ) * F.lengthEulerChar X := by
  rw [lengthEulerChar_def, lengthEulerChar_def, mul_finsum, ← finsum_comp_equiv (Equiv.addLeft m)
    (f := fun n : ℤ ↦ (m.negOnePow : ℤ) *
      ((n.negOnePow : ℤ) * ((Module.length R ((F.shift n).obj X)).toNat : ℤ)))]
  refine finsum_congr fun n ↦ ?_
  have h : Module.length R ((F.shift n).obj (X⟦m⟧)) = Module.length R ((F.shift (m + n)).obj X) :=
    ((F.shiftIso m n (m + n) rfl).app X).toLinearEquiv.length_eq
  rw [h, Equiv.coe_addLeft, Int.negOnePow_add, Units.val_mul, ← mul_assoc, ← mul_assoc,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [F.IsHomological] {T : Triangle C} (hT : T ∈ distTriang C)

section

include hT

/-- `Fⁿ(X₁) ⟶ Fⁿ(X₂) ⟶ Fⁿ(X₃)` is exact as a sequence of linear maps. -/
private lemma exact₂ (n : ℤ) : Function.Exact ((F.shift n).map T.mor₁).hom
    ((F.shift n).map T.mor₂).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (F.homologySequence_exact₂ T hT n)

/-- `Fⁿ(X₂) ⟶ Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)` is exact as a sequence of linear maps. -/
private lemma exact₃ (n : ℤ) : Function.Exact ((F.shift n).map T.mor₂).hom
    (F.homologySequenceδ T n (n + 1) rfl).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (F.homologySequence_exact₃ T hT n (n + 1) rfl)

/-- `Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁) ⟶ Fⁿ⁺¹(X₂)` is exact as a sequence of linear maps. -/
private lemma exact₁ (n : ℤ) : Function.Exact (F.homologySequenceδ T n (n + 1) rfl).hom
    ((F.shift (n + 1)).map T.mor₁).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (F.homologySequence_exact₁ T hT n (n + 1) rfl)

/-- The degree-`n` relation behind additivity: the long exact sequence is cut at the kernels of
`Fⁿ(T.mor₁)` and `Fⁿ⁺¹(T.mor₁)`. -/
private lemma length_add_length (n : ℤ) :
    Module.length R ((F.shift n).obj T.obj₁) + Module.length R ((F.shift n).obj T.obj₃) =
      Module.length R ((F.shift n).obj T.obj₂) +
        (Module.length R (LinearMap.ker ((F.shift n).map T.mor₁).hom) +
          Module.length R (LinearMap.ker ((F.shift (n + 1)).map T.mor₁).hom)) := by
  rw [((F.shift n).map T.mor₁).hom.length_eq_length_ker_add_length_range,
    ((F.shift n).map T.mor₂).hom.length_eq_length_ker_add_length_range,
    (F.homologySequenceδ T n (n + 1) rfl).hom.length_eq_length_ker_add_length_range,
    (F.exact₂ hT n).linearMap_ker_eq, (F.exact₃ hT n).linearMap_ker_eq,
    (F.exact₁ hT n).linearMap_ker_eq]
  ac_rfl

variable {F}

/-- If the first and the third object of a distinguished triangle have finite length cohomology, so
does the second. -/
theorem HasFiniteLengthCohomology.obj₂ (h₁ : F.HasFiniteLengthCohomology T.obj₁)
    (h₃ : F.HasFiniteLengthCohomology T.obj₃) : F.HasFiniteLengthCohomology T.obj₂ where
  isFiniteLength n := Module.length_ne_top_iff.mp <| TauCeti.length_ne_top_of_exact (F.exact₂ hT n)
    (Module.length_ne_top_iff.mpr (h₁.isFiniteLength n))
    (Module.length_ne_top_iff.mpr (h₃.isFiniteLength n))
  finite_nontrivial := by
    refine (h₁.finite_nontrivial.union h₃.finite_nontrivial).subset fun n (hn : Nontrivial _) ↦ ?_
    by_contra h
    obtain ⟨h1, h3⟩ : Subsingleton ((F.shift n).obj T.obj₁) ∧
        Subsingleton ((F.shift n).obj T.obj₃) := by
      simpa only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_nontrivial_iff_subsingleton] using h
    obtain ⟨x, hx⟩ := exists_ne (0 : (F.shift n).obj T.obj₂)
    obtain ⟨y, rfl⟩ := (F.exact₂ hT n x).mp (Subsingleton.elim _ _)
    exact hx (by rw [Subsingleton.elim y 0, map_zero])

/-- If the first two objects of a distinguished triangle have finite length cohomology, so does the
third. -/
theorem HasFiniteLengthCohomology.obj₃ (h₁ : F.HasFiniteLengthCohomology T.obj₁)
    (h₂ : F.HasFiniteLengthCohomology T.obj₂) : F.HasFiniteLengthCohomology T.obj₃ :=
  h₂.obj₂ (rot_of_distTriang _ hT) (h₁.shift 1)

/-- If the last two objects of a distinguished triangle have finite length cohomology, so does the
first. -/
theorem HasFiniteLengthCohomology.obj₁ (h₂ : F.HasFiniteLengthCohomology T.obj₂)
    (h₃ : F.HasFiniteLengthCohomology T.obj₃) : F.HasFiniteLengthCohomology T.obj₁ :=
  (h₃.shift (-1)).obj₂ (inv_rot_of_distTriang _ hT) h₂

variable (F)

/-- The relation `length_add_length` for objects with finite length cohomology, as an equality of
integers. -/
private lemma toNat_length_add_toNat_length (h₁ : F.HasFiniteLengthCohomology T.obj₁)
    (h₃ : F.HasFiniteLengthCohomology T.obj₃) (n : ℤ) :
    ((Module.length R ((F.shift n).obj T.obj₁)).toNat : ℤ) +
      (Module.length R ((F.shift n).obj T.obj₃)).toNat =
      (Module.length R ((F.shift n).obj T.obj₂)).toNat +
        ((Module.length R (LinearMap.ker ((F.shift n).map T.mor₁).hom)).toNat +
          (Module.length R (LinearMap.ker ((F.shift (n + 1)).map T.mor₁).hom)).toNat) := by
  have hker (m : ℤ) : Module.length R (LinearMap.ker ((F.shift m).map T.mor₁).hom) ≠ ⊤ :=
    ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr (h₁.isFiniteLength m))
      (Module.length_le_of_injective _ (Submodule.subtype_injective _))
  have h := congrArg ENat.toNat (F.length_add_length hT n)
  rw [ENat.toNat_add (Module.length_ne_top_iff.mpr (h₁.isFiniteLength n))
      (Module.length_ne_top_iff.mpr (h₃.isFiniteLength n)),
    ENat.toNat_add (n := Module.length R (LinearMap.ker ((F.shift n).map T.mor₁).hom) +
        Module.length R (LinearMap.ker ((F.shift (n + 1)).map T.mor₁).hom))
      (Module.length_ne_top_iff.mpr ((h₁.obj₂ hT h₃).isFiniteLength n))
      (WithTop.add_ne_top.mpr ⟨hker n, hker (n + 1)⟩),
    ENat.toNat_add (hker n) (hker (n + 1))] at h
  exact_mod_cast h

/-- **Additivity of the Euler characteristic on distinguished triangles.** If `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧`
is a distinguished triangle and `X₁` and `X₃` have finite length cohomology for the homological
functor `F`, then `χ_F(X₂) = χ_F(X₁) + χ_F(X₃)`. -/
theorem lengthEulerChar_eq_add (h₁ : F.HasFiniteLengthCohomology T.obj₁)
    (h₃ : F.HasFiniteLengthCohomology T.obj₃) :
    F.lengthEulerChar T.obj₂ = F.lengthEulerChar T.obj₁ + F.lengthEulerChar T.obj₃ := by
  let K (n : ℤ) : ℤ := (Module.length R (LinearMap.ker ((F.shift n).map T.mor₁).hom)).toNat
  have hK : Function.HasFiniteSupport K := h₁.finite_nontrivial.subset fun n hn ↦ by
    by_contra hn'
    have : Subsingleton ((F.shift n).obj T.obj₁) := not_nontrivial_iff_subsingleton.1 hn'
    simp [K, Module.length_eq_zero] at hn
  -- the lengths of the kernels cancel in the alternating sum
  have hsum : ∑ᶠ n : ℤ, (K n • (n.negOnePow : ℤ) + K (n + 1) • (n.negOnePow : ℤ)) = 0 := by
    rw [finsum_add_distrib (hK.subset fun n ↦ by simp +contextual)
      ((hK.preimage (add_left_injective (1 : ℤ)).injOn).subset fun n ↦ by simp +contextual)]
    exact TauCeti.finsum_smul_add_finsum_comp_add_right_smul_eq_zero hK
      fun n ↦ by simp [Int.negOnePow_succ]
  simp only [lengthEulerChar_def]
  rw [← finsum_add_distrib h₁.finite_support h₃.finite_support, ← add_zero (finsum _), ← hsum,
    ← finsum_add_distrib (h₁.obj₂ hT h₃).finite_support
      ((hK.union (hK.preimage (add_left_injective (1 : ℤ)).injOn)).subset fun n hn ↦ by
        by_contra h
        simp_all)]
  refine finsum_congr fun n ↦ ?_
  rw [← mul_add, F.toNat_length_add_toNat_length hT h₁ h₃ n]
  simp only [K, smul_eq_mul]
  ring

end

end CategoryTheory.Functor
