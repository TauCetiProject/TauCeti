/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars
public import TauCeti.Algebra.Category.GradedModuleCat.ZMod
public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators
public import TauCeti.RingTheory.GradedAlgebra.PositivePart

/-!
# The grading of the Steenrod algebra at an odd prime

For an odd prime `p` the mod `p` Steenrod algebra `A` is graded, with the Bockstein `β` in degree
one and the reduced power `P^i` in degree `2 (p - 1) i`: the Adem relations are homogeneous. The
degree `d` part is spanned by the products of `β` and the `P^i` whose degrees add up to `d`. The
grading is indexed by the integers, so that `A` can act on modules with elements of negative degree.
It is connected: `A` vanishes in negative degrees and is `𝔽_p` in degree zero. The elements without
component in degree zero are those of the augmentation ideal.

A graded `A`-module is the same as an `A`-module with a grading by subgroups such that `β` raises
degrees by one and `P^i` raises them by `2 (p - 1) i`.

As in `TauCeti.Algebra.SteenrodAlgebra.OddPrime.Basic`, nothing in this file needs `p` to be odd.

## Main definitions

* `TauCeti.OddPrimeSteenrodAlgebra.grading`: the grading, with the instance that it makes `A` a
  graded algebra.
* `TauCeti.OddPrimeSteenrodAlgebra.gradedModuleOfOperations`: the graded `A`-module given by a
  grading by subgroups for which `β` and the `P^i` raise degrees as they should.
* `TauCeti.OddPrimeSteenrodAlgebra.trivialGradedModule`: a vector space over `𝔽_p`, as a graded
  `A`-module concentrated in one degree on which `A` acts through its augmentation.

## Main results

* `TauCeti.OddPrimeSteenrodAlgebra.isInternal_grading`: `A` is the direct sum of its homogeneous
  parts.
* `TauCeti.OddPrimeSteenrodAlgebra.grading_eq_bot_of_neg`,
  `TauCeti.OddPrimeSteenrodAlgebra.grading_zero`: the grading is connected.
* `TauCeti.OddPrimeSteenrodAlgebra.mem_positivePart_grading_iff`: the part of positive degree is the
  kernel of the augmentation.

## The proof

The homogeneous parts are defined as spans of words. That their sum is direct amounts to an algebra
map `A → ⨁ A_d` which sends `β` and `P^i` to themselves, in degrees `1` and `2 (p - 1) i`. By the
presentation of `A`, such a map exists because both sides of an Adem relation lie in the same
summand, where they agree since they do in `A`.

## References

* N. E. Steenrod and D. B. A. Epstein, *Cohomology operations*, Annals of Mathematics Studies 50
  (1962), Chapter VI.
* J. Milnor, *The Steenrod algebra and its dual*, Annals of Mathematics 67 (1958), 150–171.
-/

public section

namespace TauCeti.OddPrimeSteenrodAlgebra

open scoped _root_.DirectSum

variable (p : ℕ)

/-- The element of the mod `p` Steenrod algebra named by a symbol: the Bockstein `β` or a reduced
power `P^i`. -/
noncomputable def Generator.toSteenrodAlgebra : Generator → OddPrimeSteenrodAlgebra p
  | .bockstein => OddPrimeSteenrodAlgebra.bockstein
  | .reducedPower i => OddPrimeSteenrodAlgebra.reducedPower i

@[simp]
theorem Generator.toSteenrodAlgebra_bockstein :
    Generator.bockstein.toSteenrodAlgebra p = OddPrimeSteenrodAlgebra.bockstein :=
  (rfl)

@[simp]
theorem Generator.toSteenrodAlgebra_reducedPower (i : ℕ) :
    (Generator.reducedPower i).toSteenrodAlgebra p = OddPrimeSteenrodAlgebra.reducedPower i :=
  (rfl)

/-- The degree of a symbol: `β` has degree one and `P^i` has degree `2 (p - 1) i`. -/
def Generator.degree : Generator → ℤ
  | .bockstein => 1
  | .reducedPower i => 2 * ((p - 1) * i)

@[simp]
theorem Generator.degree_bockstein : Generator.bockstein.degree p = 1 :=
  (rfl)

@[simp]
theorem Generator.degree_reducedPower (i : ℕ) :
    (Generator.reducedPower i).degree p = 2 * ((p - 1) * i) :=
  (rfl)

/-- The grading of the mod `p` Steenrod algebra, with the Bockstein `β` in degree one and `P^i` in
degree `2 (p - 1) i`. The part of degree `d` is spanned by the products of these elements whose
degrees add up to `d`. -/
noncomputable def grading : ℤ → Submodule (ZMod p) (OddPrimeSteenrodAlgebra p) :=
  GradedAlgebra.wordSpan (ZMod p) (Generator.toSteenrodAlgebra p) (Generator.degree p)

/-- The part of degree `d` is the span of the words of total degree `d` in `β` and the `P^i`. -/
theorem grading_def (d : ℤ) : grading p d =
    GradedAlgebra.wordSpan (ZMod p) (Generator.toSteenrodAlgebra p) (Generator.degree p) d := by
  rw [grading]

instance : SetLike.GradedMonoid (grading p) :=
  inferInstanceAs (SetLike.GradedMonoid (GradedAlgebra.wordSpan (ZMod p) _ _))

private theorem toSteenrodAlgebra_mem_grading (s : Generator) :
    s.toSteenrodAlgebra p ∈ grading p (s.degree p) :=
  GradedAlgebra.mem_wordSpan_self (Generator.toSteenrodAlgebra p) (Generator.degree p) s

/-- The Bockstein `β` has degree one. -/
theorem bockstein_mem_grading : bockstein ∈ grading p 1 :=
  toSteenrodAlgebra_mem_grading p .bockstein

/-- The reduced power `P^i` has degree `2 (p - 1) i`. -/
theorem reducedPower_mem_grading (i : ℕ) : reducedPower i ∈ grading p (2 * ((p - 1) * i)) :=
  toSteenrodAlgebra_mem_grading p (.reducedPower i)

/-- The generators in the summands of their degrees. -/
private noncomputable def gradedGenerator (s : Generator) : ⨁ d, grading p d :=
  DirectSum.of (fun d ↦ grading p d) (s.degree p) ⟨_, toSteenrodAlgebra_mem_grading p s⟩

private theorem gradedGenerator_mem_summand (s : Generator) :
    gradedGenerator p s ∈ DirectSum.summand (ZMod p) (fun d ↦ grading p d) (s.degree p) :=
  DirectSum.of_mem_summand _ _

private theorem coeAlgHom_gradedGenerator (s : Generator) :
    DirectSum.coeAlgHom (grading p) (gradedGenerator p s) = s.toSteenrodAlgebra p :=
  DirectSum.coeAlgHom_of _ _ _

private theorem gradedGenerator_reducedPower_mul_mem_summand (i j : ℕ) :
    gradedGenerator p (.reducedPower i) * gradedGenerator p (.reducedPower j) ∈
      DirectSum.summand (ZMod p) (fun d ↦ grading p d) (2 * ((p - 1) * (i + j : ℕ))) := by
  convert SetLike.mul_mem_graded (gradedGenerator_mem_summand p (.reducedPower i))
    (gradedGenerator_mem_summand p (.reducedPower j)) using 2
  simp only [Generator.degree_reducedPower]
  push_cast
  ring

private theorem gradedGenerator_mul_mul_mem_summand {s t u : Generator} {d : ℤ}
    (hd : s.degree p + t.degree p + u.degree p = d) :
    gradedGenerator p s * gradedGenerator p t * gradedGenerator p u ∈
      DirectSum.summand (ZMod p) (fun d ↦ grading p d) d :=
  hd ▸ SetLike.mul_mem_graded (SetLike.mul_mem_graded (gradedGenerator_mem_summand p s)
    (gradedGenerator_mem_summand p t)) (gradedGenerator_mem_summand p u)

private theorem gradedGenerator_bockstein_mul_self :
    gradedGenerator p .bockstein * gradedGenerator p .bockstein = 0 := by
  refine (DirectSum.eq_of_mem_summand_of_coeAlgHom_eq (grading p) (x := 0)
    (SetLike.mul_mem_graded (gradedGenerator_mem_summand p .bockstein)
      (gradedGenerator_mem_summand p .bockstein)) ?_).trans (map_zero _)
  simp [coeAlgHom_gradedGenerator]

private theorem gradedGenerator_reducedPower_zero : gradedGenerator p (.reducedPower 0) = 1 :=
  DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext
    ((Generator.degree_reducedPower p 0).trans
      (by simp : (2 * ((p - 1) * (0 : ℕ)) : ℤ) = 0))
    ((Generator.toSteenrodAlgebra_reducedPower p 0).trans reducedPower_zero))

private theorem isAdemFamily_gradedGenerator_mul : IsAdemFamily p fun i j ↦
    gradedGenerator p (.reducedPower i) * gradedGenerator p (.reducedPower j) :=
  .of_mem_summand (ℳ := grading p) (deg := fun n ↦ 2 * ((p - 1) * n))
    (gradedGenerator_reducedPower_mul_mem_summand p)
    (by simpa only [DirectSum.coeLinearMap_eq_coeAlgHom, map_mul, coeAlgHom_gradedGenerator]
      using! isAdemFamily_reducedPower_mul_reducedPower)

section Decomposition

variable [Fact p.Prime]

private theorem isAdemFamily_gradedGenerator_mul_bockstein_mul_sub : IsAdemFamily p fun i j ↦
    gradedGenerator p (.reducedPower (i + 1)) * gradedGenerator p .bockstein *
        gradedGenerator p (.reducedPower j) -
      gradedGenerator p .bockstein * gradedGenerator p (.reducedPower (i + 1)) *
        gradedGenerator p (.reducedPower j) := by
  refine .of_mem_summand (ℳ := grading p) (deg := fun n ↦ 2 * ((p - 1) * (n + 1)) + 1)
    (fun i j ↦ ?_) ?_
  · refine DirectSum.Decomposition.sub_mem (gradedGenerator_mul_mul_mem_summand p ?_)
      (gradedGenerator_mul_mul_mem_summand p ?_)
    all_goals
      simp only [Generator.degree_reducedPower, Generator.degree_bockstein]
      push_cast
      ring
  · simpa only [DirectSum.coeLinearMap_eq_coeAlgHom, map_sub, map_mul, coeAlgHom_gradedGenerator]
      using! isAdemFamily_reducedPower_mul_bockstein_mul_reducedPower_sub

/-- The algebra map to the direct sum of the homogeneous parts which sends `β` and `P^i` to
themselves. -/
private noncomputable def decomposeAlgHom :
    OddPrimeSteenrodAlgebra p →ₐ[ZMod p] ⨁ d, grading p d :=
  lift (gradedGenerator p .bockstein) (fun i ↦ gradedGenerator p (.reducedPower i))
    (gradedGenerator_bockstein_mul_self p) (gradedGenerator_reducedPower_zero p)
    (isAdemFamily_gradedGenerator_mul p) (isAdemFamily_gradedGenerator_mul_bockstein_mul_sub p)

private theorem decomposeAlgHom_toSteenrodAlgebra (s : Generator) :
    decomposeAlgHom p (s.toSteenrodAlgebra p) = gradedGenerator p s := by
  cases s <;> simp [decomposeAlgHom]

/-- The mod `p` Steenrod algebra is the direct sum of its homogeneous parts. -/
theorem isInternal_grading : DirectSum.IsInternal (grading p) := by
  have h (s : Generator) : DirectSum.coeAlgHom (grading p)
      (decomposeAlgHom p (s.toSteenrodAlgebra p)) = s.toSteenrodAlgebra p := by
    rw [decomposeAlgHom_toSteenrodAlgebra, coeAlgHom_gradedGenerator]
  exact GradedAlgebra.isInternal_wordSpan_of_algHom _ _ (decomposeAlgHom p)
    (algHom_ext (h .bockstein) fun i ↦ h (.reducedPower i))
    fun s ↦ (decomposeAlgHom_toSteenrodAlgebra p s).symm ▸ gradedGenerator_mem_summand p s

/-- The mod `p` Steenrod algebra is a graded algebra. -/
noncomputable instance : GradedAlgebra (grading p) := (isInternal_grading p).gradedAlgebra

end Decomposition

/-! ### Connectivity -/

variable {p}

section NeZero

variable [NeZero p]

private theorem degree_nonneg (s : Generator) : 0 ≤ s.degree p := by
  have hp : (1 : ℤ) ≤ p := mod_cast NeZero.one_le
  rcases s with - | i
  · simp
  · simpa using mul_nonneg (sub_nonneg.2 hp) i.cast_nonneg

/-- The mod `p` Steenrod algebra vanishes in negative degrees. -/
theorem grading_eq_bot_of_neg {d : ℤ} (hd : d < 0) : grading p d = ⊥ :=
  GradedAlgebra.wordSpan_eq_bot_of_not_nonneg _ degree_nonneg hd.not_ge

/-- The part of degree zero of the mod `p` Steenrod algebra is `𝔽_p`. -/
theorem grading_zero : grading p 0 = Submodule.span (ZMod p) {1} := by
  obtain rfl | hp := eq_or_ne p 1
  · have := Module.subsingleton (ZMod 1) (OddPrimeSteenrodAlgebra 1)
    exact Subsingleton.elim _ _
  refine GradedAlgebra.wordSpan_zero_eq_span_one _ degree_nonneg fun s hs ↦ ?_
  rcases s with - | i
  · simp at hs
  · obtain rfl : i = 0 := by simpa [sub_eq_zero, hp] using hs
    simp [Submodule.mem_span_singleton_self]

end NeZero

section Counit

variable [Fact p.Prime]

/-- The augmentation is a graded map to `𝔽_p` in degree zero. -/
theorem counit_mem_trivialGrading {d : ℤ} {a : OddPrimeSteenrodAlgebra p} (ha : a ∈ grading p d) :
    counit a ∈ trivialGrading (ZMod p) (ZMod p) d :=
  GradedAlgebra.map_mem_of_mem_wordSpan counit (AddMonoidHom.id ℤ)
    (fun s ↦ by
      by_cases hs : s.degree p = 0
      · simp [hs]
      · obtain - | i := s
        · simp
        · obtain rfl | hi := eq_or_ne i 0 <;> simp_all) ha

/-- The augmentation vanishes on elements of nonzero degree. -/
theorem counit_eq_zero_of_mem_grading {d : ℤ} (hd : d ≠ 0) {a : OddPrimeSteenrodAlgebra p}
    (ha : a ∈ grading p d) : counit a = 0 := by
  simpa [hd] using counit_mem_trivialGrading ha

/-- An element of the mod `p` Steenrod algebra has no component of degree zero if and only if its
augmentation vanishes. -/
@[simp]
theorem mem_positivePart_grading_iff {a : OddPrimeSteenrodAlgebra p} :
    a ∈ positivePart (grading p) ↔ counit a = 0 := by
  rw [← counit.ker_eq_positivePart (fun _ ↦ grading_eq_bot_of_neg) grading_zero.le
    fun _ hd _ ↦ counit_eq_zero_of_mem_grading hd.ne', LinearMap.mem_ker, AlgHom.toLinearMap_apply]

end Counit

/-! ### Graded modules -/

universe v

/-- A family of additive submonoids of a module is graded over the mod `p` Steenrod algebra as soon
as `β` raises degrees by one and `P^i` raises them by `2 (p - 1) i`. -/
theorem gradedSMul_grading [NeZero p] {M σ : Type*} [AddCommMonoid M]
    [Module (OddPrimeSteenrodAlgebra p) M] [SetLike σ M] [AddSubmonoidClass σ M] {ℳ : ℤ → σ}
    (hβ : ∀ d, ∀ x ∈ ℳ d, (bockstein : OddPrimeSteenrodAlgebra p) • x ∈ ℳ (d + 1))
    (hP : ∀ (i : ℕ) (d : ℤ), ∀ x ∈ ℳ d,
      (reducedPower i : OddPrimeSteenrodAlgebra p) • x ∈ ℳ (d + 2 * ((p - 1) * i))) :
    SetLike.GradedSMul (grading p) ℳ :=
  GradedAlgebra.gradedSMul_wordSpan_zmod fun s d x hx ↦ by
    rw [vadd_eq_add, add_comm]
    cases s with
    | bockstein => simpa using hβ d x hx
    | reducedPower i => simpa using hP i d x hx

/-- In a graded module over the mod `p` Steenrod algebra, `β` raises degrees by one. -/
theorem bockstein_smul_mem_piece (M : GradedModuleCat.{v} (grading p)) (d : ℤ) (x : M)
    (hx : x ∈ M.grading.piece d) :
    (bockstein : OddPrimeSteenrodAlgebra p) • x ∈ M.grading.piece (d + 1) := by
  have h := SetLike.GradedSMul.smul_mem (B := M.grading.piece) (bockstein_mem_grading p) hx
  rwa [vadd_eq_add, add_comm] at h

/-- In a graded module over the mod `p` Steenrod algebra, `P^i` raises degrees by
`2 (p - 1) i`. -/
theorem reducedPower_smul_mem_piece (M : GradedModuleCat.{v} (grading p)) (i : ℕ) (d : ℤ) (x : M)
    (hx : x ∈ M.grading.piece d) : (reducedPower i : OddPrimeSteenrodAlgebra p) • x ∈
      M.grading.piece (d + 2 * ((p - 1) * i)) := by
  have h := SetLike.GradedSMul.smul_mem (B := M.grading.piece) (reducedPower_mem_grading p i) hx
  rwa [vadd_eq_add, add_comm] at h

section GradedModuleOfOperations

variable [NeZero p] {M : Type v} [AddCommGroup M] [Module (OddPrimeSteenrodAlgebra p) M]
  (ℳ : ℤ → AddSubgroup M) [DirectSum.Decomposition ℳ]
  (hβ : ∀ d, ∀ x ∈ ℳ d, (bockstein : OddPrimeSteenrodAlgebra p) • x ∈ ℳ (d + 1))
  (hP : ∀ (i : ℕ) (d : ℤ), ∀ x ∈ ℳ d,
    (reducedPower i : OddPrimeSteenrodAlgebra p) • x ∈ ℳ (d + 2 * ((p - 1) * i)))

/-- The graded module over the mod `p` Steenrod algebra given by a module with a grading by
subgroups for which `β` raises degrees by one and `P^i` raises them by `2 (p - 1) i`. Its underlying
module is `M` by definition. -/
@[expose]
noncomputable def gradedModuleOfOperations : GradedModuleCat.{v} (grading p) :=
  haveI := gradedSMul_grading hβ hP
  .ofAddSubgroups (grading p) ℳ

/-- The homogeneous elements of `gradedModuleOfOperations ℳ hβ hP` are those of `ℳ`. -/
@[simp]
theorem mem_gradedModuleOfOperations_piece_iff {d : ℤ} {x : M} :
    x ∈ (gradedModuleOfOperations ℳ hβ hP).grading.piece d ↔ x ∈ ℳ d :=
  Iff.rfl

/-- A subobject of `gradedModuleOfOperations ℳ hβ hP` is homogeneous if and only if it is
homogeneous for the grading `ℳ`. -/
theorem isHomogeneous_gradedModuleOfOperations_iff {P : Type*} [SetLike P M] (U : P) :
    DirectSum.SetLike.IsHomogeneous (M := gradedModuleOfOperations ℳ hβ hP)
      (gradedModuleOfOperations ℳ hβ hP).grading.piece U ↔
        DirectSum.SetLike.IsHomogeneous ℳ U :=
  haveI := gradedSMul_grading hβ hP
  GradedModuleCat.isHomogeneous_ofAddSubgroups_iff (grading p) ℳ U

end GradedModuleOfOperations

section TrivialGradedModule

variable (p) [Fact p.Prime] (V : Type v) [AddCommGroup V] [Module (ZMod p) V] (d : ℤ)

/-- The vector space `V` over `𝔽_p`, as a graded module over the mod `p` Steenrod algebra which is
concentrated in degree `d` and on which the algebra acts through its augmentation. For `V = 𝔽_p`
this is the suspension `Σ^d 𝔽_p`. Its underlying module is `V` by definition. -/
@[expose]
noncomputable def trivialGradedModule : GradedModuleCat.{v} (grading p) :=
  .restrictScalarsObj counit (fun _ _ ↦ counit_mem_trivialGrading)
    (.ofInternalGrading (.concentrated (ZMod p) V d))

/-- The Steenrod algebra acts on `trivialGradedModule p V d` through its augmentation. -/
@[simp]
theorem trivialGradedModule_smul_def (a : OddPrimeSteenrodAlgebra p)
    (x : trivialGradedModule p V d) : a • x = (counit a • (x : V) : V) :=
  rfl

/-- The elements of degree `e` of `trivialGradedModule p V d` are all elements if `e = d`, and only
zero otherwise. -/
@[simp]
theorem mem_trivialGradedModule_piece_iff {e : ℤ} {x : V} :
    x ∈ (trivialGradedModule p V d).grading.piece e ↔ e = d ∨ x = 0 :=
  InternalGrading.mem_concentrated_piece (ZMod p) V

/-- The graded module `trivialGradedModule p V d` is concentrated in degree `d`. -/
theorem trivialGradedModule_piece_eq_bot {e : ℤ} (he : e ≠ d) :
    (trivialGradedModule p V d).grading.piece e = ⊥ :=
  InternalGrading.concentrated_piece_of_ne (ZMod p) V he

end TrivialGradedModule

end TauCeti.OddPrimeSteenrodAlgebra
