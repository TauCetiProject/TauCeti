/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars
public import TauCeti.Algebra.Category.GradedModuleCat.ZMod
public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators
public import TauCeti.RingTheory.GradedAlgebra.PositivePart

/-!
# The grading of the mod 2 Steenrod algebra

The mod 2 Steenrod algebra `A` is graded, with `Sq^i` in degree `i`: the Adem relations are
homogeneous. The degree `d` part is spanned by the products `Sq^{i₁} ⋯ Sq^{iₙ}` with
`i₁ + ⋯ + iₙ = d`. The grading is indexed by the integers, so that `A` can act on modules with
elements of negative degree. It is connected: `A` vanishes in negative degrees and is `𝔽₂` in degree
zero. The elements without component in degree zero are those of the augmentation ideal.

A graded `A`-module is the same as an `A`-module with a grading by subgroups such that `Sq^i` raises
degrees by `i`.

## Main definitions

* `TauCeti.ModTwoSteenrodAlgebra.grading`: the grading, with the instance that it makes `A` a graded
  algebra.
* `TauCeti.ModTwoSteenrodAlgebra.gradedModuleOfSteenrodSq`: the graded `A`-module given by a grading
  by subgroups for which `Sq^i` raises degrees by `i`.
* `TauCeti.ModTwoSteenrodAlgebra.trivialGradedModule`: a vector space over `𝔽₂`, as a graded
  `A`-module concentrated in one degree on which `A` acts through its augmentation.

## Main results

* `TauCeti.ModTwoSteenrodAlgebra.isInternal_grading`: `A` is the direct sum of its homogeneous
  parts.
* `TauCeti.ModTwoSteenrodAlgebra.grading_eq_bot_of_neg`,
  `TauCeti.ModTwoSteenrodAlgebra.grading_zero`: the grading is connected.
* `TauCeti.ModTwoSteenrodAlgebra.mem_positivePart_grading_iff`: the part of positive degree is the
  kernel of the augmentation.

## The proof

The homogeneous parts are defined as spans of words. That their sum is direct is not clear from this
definition, but amounts to an algebra map `A → ⨁ A_d` with `Sq^i ↦ Sq^i` in degree `i`. By the
presentation of `A`, such a map exists because both sides of an Adem relation lie in the same
summand, where they agree since they do in `A`.

## References

* N. E. Steenrod and D. B. A. Epstein, *Cohomology operations*, Annals of Mathematics Studies 50
  (1962), Chapter I.
* J. Milnor, *The Steenrod algebra and its dual*, Annals of Mathematics 67 (1958), 150–171.
-/

public section

namespace TauCeti.ModTwoSteenrodAlgebra

open scoped _root_.DirectSum

/-- The grading of the mod 2 Steenrod algebra, with `Sq^i` in degree `i`. The part of degree `d` is
spanned by the products of squares whose degrees add up to `d`. -/
noncomputable def grading : ℤ → Submodule (ZMod 2) ModTwoSteenrodAlgebra :=
  GradedAlgebra.wordSpan (ZMod 2) steenrodSq fun i ↦ (i : ℤ)

/-- The part of degree `d` is the span of the words of total degree `d` in the squares. -/
theorem grading_def (d : ℤ) :
    grading d = GradedAlgebra.wordSpan (ZMod 2) steenrodSq (fun i ↦ (i : ℤ)) d := by
  rw [grading]

instance : SetLike.GradedMonoid grading :=
  inferInstanceAs (SetLike.GradedMonoid (GradedAlgebra.wordSpan (ZMod 2) steenrodSq _))

/-- The square `Sq^i` has degree `i`. -/
theorem steenrodSq_mem_grading (i : ℕ) : steenrodSq i ∈ grading i :=
  GradedAlgebra.mem_wordSpan_self steenrodSq (fun i ↦ (i : ℤ)) i

/-- The square `Sq^i` in the summand of degree `i`. -/
private noncomputable def gradedSq (i : ℕ) : ⨁ d, grading d :=
  DirectSum.of (fun d ↦ grading d) i ⟨steenrodSq i, steenrodSq_mem_grading i⟩

private theorem isAdemFamily_gradedSq : IsAdemFamily 2 fun i j ↦ gradedSq i * gradedSq j :=
  .of_mem_summand (deg := fun n ↦ (n : ℤ))
    (fun i j ↦ by
      rw [Nat.cast_add]
      exact SetLike.mul_mem_graded (DirectSum.of_mem_summand _ _) (DirectSum.of_mem_summand _ _))
    (by simpa only [DirectSum.coeLinearMap_eq_coeAlgHom, map_mul, gradedSq,
      DirectSum.coeAlgHom_of] using isAdemFamily_steenrodSq_mul_steenrodSq)

private theorem gradedSq_zero : gradedSq 0 = 1 :=
  DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext Nat.cast_zero steenrodSq_zero)

/-- The algebra map to the direct sum of the homogeneous parts sending `Sq^i` to `Sq^i`. -/
private noncomputable def decomposeAlgHom : ModTwoSteenrodAlgebra →ₐ[ZMod 2] ⨁ d, grading d :=
  lift gradedSq gradedSq_zero isAdemFamily_gradedSq

private theorem decomposeAlgHom_steenrodSq (i : ℕ) : decomposeAlgHom (steenrodSq i) = gradedSq i :=
  lift_steenrodSq _ _ _ i

/-- The mod 2 Steenrod algebra is the direct sum of its homogeneous parts. -/
theorem isInternal_grading : DirectSum.IsInternal grading :=
  GradedAlgebra.isInternal_wordSpan_of_algHom _ _ decomposeAlgHom
    (algHom_ext fun i ↦
      (congrArg (DirectSum.coeAlgHom grading) (decomposeAlgHom_steenrodSq i)).trans
        (DirectSum.coeAlgHom_of grading _ _))
    fun i ↦ (decomposeAlgHom_steenrodSq i).symm ▸ DirectSum.of_mem_summand _ _

/-- The mod 2 Steenrod algebra is a graded algebra. -/
noncomputable instance : GradedAlgebra grading := isInternal_grading.gradedAlgebra

/-! ### Connectivity -/

/-- The mod 2 Steenrod algebra vanishes in negative degrees. -/
theorem grading_eq_bot_of_neg {d : ℤ} (hd : d < 0) : grading d = ⊥ :=
  GradedAlgebra.wordSpan_eq_bot_of_not_nonneg _ (fun _ ↦ Int.natCast_nonneg _) hd.not_ge

/-- The part of degree zero of the mod 2 Steenrod algebra is `𝔽₂`. -/
theorem grading_zero : grading 0 = Submodule.span (ZMod 2) {1} :=
  GradedAlgebra.wordSpan_zero_eq_span_one _ (fun _ ↦ Int.natCast_nonneg _) fun i hi ↦ by
    simp [Int.natCast_eq_zero.1 hi, Submodule.mem_span_singleton_self]

/-- The augmentation is a graded map to `𝔽₂` in degree zero. -/
theorem counit_mem_trivialGrading {d : ℤ} {a : ModTwoSteenrodAlgebra} (ha : a ∈ grading d) :
    counit a ∈ trivialGrading (ZMod 2) (ZMod 2) d :=
  GradedAlgebra.map_mem_of_mem_wordSpan counit (AddMonoidHom.id ℤ)
    (fun i ↦ by obtain rfl | hi := eq_or_ne i 0 <;> simp [*]) ha

/-- The augmentation vanishes on elements of nonzero degree. -/
theorem counit_eq_zero_of_mem_grading {d : ℤ} (hd : d ≠ 0) {a : ModTwoSteenrodAlgebra}
    (ha : a ∈ grading d) : counit a = 0 := by
  simpa [hd] using counit_mem_trivialGrading ha

/-- An element of the mod 2 Steenrod algebra has no component of degree zero if and only if its
augmentation vanishes. -/
@[simp]
theorem mem_positivePart_grading_iff {a : ModTwoSteenrodAlgebra} :
    a ∈ positivePart grading ↔ counit a = 0 := by
  rw [← counit.ker_eq_positivePart (fun _ ↦ grading_eq_bot_of_neg) grading_zero.le
    fun _ hd _ ↦ counit_eq_zero_of_mem_grading hd.ne', LinearMap.mem_ker, AlgHom.toLinearMap_apply]

/-! ### Graded modules -/

universe v

/-- A family of additive submonoids of a module is graded over the mod 2 Steenrod algebra as soon as
`Sq^i` raises degrees by `i`. -/
theorem gradedSMul_grading {M σ : Type*} [AddCommMonoid M] [Module ModTwoSteenrodAlgebra M]
    [SetLike σ M] [AddSubmonoidClass σ M] {ℳ : ℤ → σ}
    (h : ∀ (i : ℕ) (d : ℤ), ∀ x ∈ ℳ d, steenrodSq i • x ∈ ℳ (d + i)) :
    SetLike.GradedSMul grading ℳ :=
  GradedAlgebra.gradedSMul_wordSpan_zmod fun i d x hx ↦ by
    simpa only [vadd_eq_add, add_comm] using h i d x hx

/-- In a graded module over the mod 2 Steenrod algebra, `Sq^i` raises degrees by `i`. -/
theorem steenrodSq_smul_mem_piece (M : GradedModuleCat.{v} grading) (i : ℕ) (d : ℤ) (x : M)
    (hx : x ∈ M.grading.piece d) : steenrodSq i • x ∈ M.grading.piece (d + i) := by
  have h := SetLike.GradedSMul.smul_mem (B := M.grading.piece) (steenrodSq_mem_grading i) hx
  rwa [vadd_eq_add, add_comm] at h

variable {M : Type v} [AddCommGroup M] [Module ModTwoSteenrodAlgebra M] (ℳ : ℤ → AddSubgroup M)
  [DirectSum.Decomposition ℳ]
  (hℳ : ∀ (i : ℕ) (d : ℤ), ∀ x ∈ ℳ d, steenrodSq i • x ∈ ℳ (d + i))

/-- The graded module over the mod 2 Steenrod algebra given by a module with a grading by subgroups
for which `Sq^i` raises degrees by `i`. Its underlying module is `M` by definition. -/
@[expose]
noncomputable def gradedModuleOfSteenrodSq : GradedModuleCat.{v} grading :=
  haveI := gradedSMul_grading hℳ
  .ofAddSubgroups grading ℳ

/-- The homogeneous elements of `gradedModuleOfSteenrodSq ℳ hℳ` are those of `ℳ`. -/
@[simp]
theorem mem_gradedModuleOfSteenrodSq_piece_iff {d : ℤ} {x : M} :
    x ∈ (gradedModuleOfSteenrodSq ℳ hℳ).grading.piece d ↔ x ∈ ℳ d :=
  Iff.rfl

/-- A subobject of `gradedModuleOfSteenrodSq ℳ hℳ` is homogeneous if and only if it is homogeneous
for the grading `ℳ`. -/
theorem isHomogeneous_gradedModuleOfSteenrodSq_iff {P : Type*} [SetLike P M] (U : P) :
    DirectSum.SetLike.IsHomogeneous (M := gradedModuleOfSteenrodSq ℳ hℳ)
      (gradedModuleOfSteenrodSq ℳ hℳ).grading.piece U ↔
        DirectSum.SetLike.IsHomogeneous ℳ U :=
  haveI := gradedSMul_grading hℳ
  GradedModuleCat.isHomogeneous_ofAddSubgroups_iff grading ℳ U

variable (V : Type v) [AddCommGroup V] [Module (ZMod 2) V] (d : ℤ)

/-- The vector space `V` over `𝔽₂`, as a graded module over the mod 2 Steenrod algebra which is
concentrated in degree `d` and on which the algebra acts through its augmentation. For `V = 𝔽₂` this
is the suspension `Σ^d 𝔽₂`. Its underlying module is `V` by definition. -/
@[expose]
noncomputable def trivialGradedModule : GradedModuleCat.{v} grading :=
  .restrictScalarsObj counit (fun _ _ ↦ counit_mem_trivialGrading)
    (.ofInternalGrading (.concentrated (ZMod 2) V d))

/-- The Steenrod algebra acts on `trivialGradedModule V d` through its augmentation. -/
@[simp]
theorem trivialGradedModule_smul_def (a : ModTwoSteenrodAlgebra) (x : trivialGradedModule V d) :
    a • x = (counit a • (x : V) : V) :=
  rfl

/-- The elements of degree `e` of `trivialGradedModule V d` are all elements if `e = d`, and only
zero otherwise. -/
@[simp]
theorem mem_trivialGradedModule_piece_iff {e : ℤ} {x : V} :
    x ∈ (trivialGradedModule V d).grading.piece e ↔ e = d ∨ x = 0 :=
  InternalGrading.mem_concentrated_piece (ZMod 2) V

/-- The graded module `trivialGradedModule V d` is concentrated in degree `d`. -/
theorem trivialGradedModule_piece_eq_bot {e : ℤ} (he : e ≠ d) :
    (trivialGradedModule V d).grading.piece e = ⊥ :=
  InternalGrading.concentrated_piece_of_ne (ZMod 2) V he

/-- The underlying vector space of `trivialGradedModule V d` is `V` by definition, so it is
finite-dimensional if `V` is. By instance search, so are its homogeneous pieces. -/
instance [Module.Finite (ZMod 2) V] : Module.Finite (ZMod 2) (trivialGradedModule V d) :=
  inferInstanceAs (Module.Finite (ZMod 2) V)

end TauCeti.ModTwoSteenrodAlgebra
