/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Hom
import TauCeti.Algebra.Vertex.Module.Identities
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination

/-!
# The derivative quotient of the mode space

The finitely supported mode space `ℤ →₀ V` is quotiented by the image of
`D(a(m)) = (T a)(m) + m a(m-1)`. Its generators therefore satisfy the translation
relation. Every linear family satisfying that relation extends uniquely to the quotient.
In particular, every weak module gives an action of the quotient by its actual state modes,
and weak-module morphisms intertwine the entire action.

The construction adapts `VHat.loopDerivSubmodule`, `gen_Lneg1`, and the generator-span
argument in `VOA/Modules/ZhuVermaAnArchVhat.lean`, together with `assembleAct_mapsDeriv`
and `VHatModeData.actHat` in the associated ModeData and RepMU files of Popov's Lean_VOA,
revision faedf8eb9e3fe275d3ac09e645aac694e496e965. Popov formalized the source; Leonardo
Rastelli is credited for the informal mathematical development. The image definition is
proved equal to the source's span of derivative generators. The native
weak-module translation identity supplies descent without another module axiom.
The iterated translation formula also adapts the maintained `mode_Lneg1_pow` at
Lean_VOA revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1, using translation covariance
from *Vertex Operator Algebras in Lean*, v1.1, Theorem 4.19.

The source's complex specialization is preserved by taking `R = ℂ`. The linear argument
uses only the existing formal vertex and full weak-module identities over a commutative
ring; it does not generalize the source's graded or conformal VOA theory. No Lie bracket
or completion is asserted here.

## References

* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, §4.
* H. Li, *Local systems of vertex operators, vertex superalgebras and modules*, §2.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, §3.2.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The translation-plus-loop derivative on the finitely supported mode space. -/
def modeDerivation (A : FormalVertexAxioms R V) : (ℤ →₀ V) →ₗ[R] (ℤ →₀ V) :=
  Finsupp.lsum R fun m ↦
    (Finsupp.lsingle m).comp A.translation + (m : R) • Finsupp.lsingle (m - 1)

/-- On one mode, the derivative is `(T a)(m) + m a(m-1)`. -/
@[simp]
theorem modeDerivation_single (A : FormalVertexAxioms R V) (a : V) (m : ℤ) :
    A.modeDerivation (Finsupp.single m a) =
      Finsupp.single m (A.translation a) + (m : R) • Finsupp.single (m - 1) a := by
  simp only [modeDerivation, Finsupp.lsum_single, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lsingle_apply]

/-- The derivative image is precisely the source's span of derivative generators. -/
theorem range_modeDerivation (A : FormalVertexAxioms R V) :
    LinearMap.range A.modeDerivation = Submodule.span R
      {x | ∃ (a : V) (m : ℤ),
        x = Finsupp.single m (A.translation a) + (m : R) • Finsupp.single (m - 1) a} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | single m a =>
      rw [modeDerivation_single]
      exact Submodule.subset_span ⟨a, m, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, m, rfl⟩
    exact ⟨Finsupp.single m a, A.modeDerivation_single a m⟩

/-- The mode space modulo the translation-plus-loop derivative relation. -/
abbrev ModeQuotient (A : FormalVertexAxioms R V) :=
  (ℤ →₀ V) ⧸ LinearMap.range A.modeDerivation

namespace ModeQuotient

variable (A : FormalVertexAxioms R V)

/-- The quotient generator `a(m)`. -/
def generator (a : V) (m : ℤ) : ModeQuotient A :=
  (LinearMap.range A.modeDerivation).mkQ (Finsupp.single m a)

/-- The canonical quotient of one mode is its state-mode generator. -/
@[simp]
theorem mk_single (a : V) (m : ℤ) :
    Submodule.Quotient.mk (Finsupp.single m a) = generator A a m := (rfl)

/-- The mode generator at a fixed loop index, as a linear map in the state. -/
def generatorₗ (m : ℤ) : V →ₗ[R] ModeQuotient A :=
  (LinearMap.range A.modeDerivation).mkQ.comp (Finsupp.lsingle m)

/-- The linear generator map sends a state to its mode generator. -/
@[simp]
theorem generatorₗ_apply (m : ℤ) (a : V) : generatorₗ A m a = generator A a m := (rfl)

/-- A quotient generator is additive in its state. -/
@[simp]
theorem generator_add (a b : V) (m : ℤ) :
    generator A (a + b) m = generator A a m + generator A b m := by
  simp only [generator, Finsupp.single_add, map_add]

/-- A quotient generator is linear in its state. -/
@[simp]
theorem generator_smul (r : R) (a : V) (m : ℤ) :
    generator A (r • a) m = r • generator A a m := by
  simp only [generator, ← Finsupp.smul_single, map_smul]

/-- The zero state gives the zero generator. -/
@[simp]
theorem generator_zero (m : ℤ) : generator A (0 : V) m = 0 := by
  simp only [generator, Finsupp.single_zero, map_zero]

/-- Translation in a generator lowers its loop index by one. -/
theorem generator_translation (a : V) (m : ℤ) :
    generator A (A.translation a) m = -(m : R) • generator A a (m - 1) := by
  have h : (LinearMap.range A.modeDerivation).mkQ
      (A.modeDerivation (Finsupp.single m a)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨Finsupp.single m a, rfl⟩
  rw [A.modeDerivation_single, map_add, map_smul, Submodule.mkQ_apply,
    Submodule.mkQ_apply, mk_single, mk_single] at h
  rw [neg_smul, eq_neg_iff_add_eq_zero]
  exact h

/-- Translation powers have integer falling-factorial coefficients over any commutative ring. -/
theorem generator_translation_pow_zsmul (A : FormalVertexAxioms R V) (a : V) (n : ℤ) (j : ℕ) :
    generator A ((A.translation ^ j) a) n =
      ((-1 : ℤ) ^ j * (j.factorial : ℤ) * Ring.choose n j) •
        generator A a (n - j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, generator_translation, ih (n - 1),
      ← Int.cast_neg, Int.cast_smul_eq_zsmul, smul_smul]
    have hindex : n - 1 - (j : ℤ) = n - ((j + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one]
      omega
    rw [hindex]
    congr 1
    have hc := TauCeti.Ring.add_one_mul_choose_add_one n j
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    linear_combination ((-1 : ℤ) ^ j * (j.factorial : ℤ)) * hc

section UniversalProperty

variable {X : Type*} [AddCommMonoid X] [Module R X]

/-- Linear maps out of the quotient are determined by all its state-mode generators. -/
@[ext]
theorem ext {f g : ModeQuotient A →ₗ[R] X}
    (h : ∀ (a : V) (m : ℤ), f (generator A a m) = g (generator A a m)) : f = g := by
  let _ : AddCommGroup X := Module.addCommMonoidToAddCommGroup R
  apply (LinearMap.range A.modeDerivation).linearMap_qext
  apply Finsupp.lhom_ext
  intro m a
  simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, mk_single] using h a m

/-- All quotient classes are spanned by the state-mode generators. -/
theorem span_range_generator :
    Submodule.span R (Set.range fun p : V × ℤ ↦ generator A p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := (LinearMap.range A.modeDerivation).mkQ_surjective x
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | single m a => exact Submodule.subset_span ⟨(a, m), rfl⟩

variable (f : ℤ → V →ₗ[R] X)
  (hf : ∀ (a : V) (m : ℤ), f m (A.translation a) + (m : R) • f (m - 1) a = 0)

include hf in
private theorem range_le_ker_lsum :
    LinearMap.range A.modeDerivation ≤ LinearMap.ker (Finsupp.lsum R f) := by
  rw [A.range_modeDerivation]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, m, rfl⟩
  apply (LinearMap.mem_ker (f := Finsupp.lsum R f)).mpr
  rw [map_add, map_smul, Finsupp.lsum_single, Finsupp.lsum_single]
  exact hf a m

include f hf in
/-- Extend a linear mode family through the derivative quotient by the translation relation. -/
def lift : ModeQuotient A →ₗ[R] X := by
  letI : AddCommGroup X := Module.addCommMonoidToAddCommGroup R
  exact (LinearMap.range A.modeDerivation).liftQ (Finsupp.lsum R f)
    (range_le_ker_lsum A f hf)

/-- The extension on a projected vector is the canonical finite linear sum of its modes. -/
@[simp]
theorem lift_mk (x : ℤ →₀ V) :
    lift A f hf (Submodule.Quotient.mk x) = Finsupp.lsum R f x := by
  simp [lift]

/-- The extension has exactly the prescribed values on generators. -/
@[simp]
theorem lift_generator (a : V) (m : ℤ) : lift A f hf (generator A a m) = f m a := by
  rw [← mk_single, lift_mk, Finsupp.lsum_single]

include hf in
/-- A relation-compatible linear mode family has a unique extension to the quotient. -/
theorem existsUnique_lift :
    ∃! g : ModeQuotient A →ₗ[R] X, ∀ (a : V) (m : ℤ), g (generator A a m) = f m a := by
  refine ⟨lift A f hf, lift_generator A f hf, ?_⟩
  intro g hg
  apply ext A
  intro a m
  rw [hg, lift_generator]

end UniversalProperty

section WeakModuleAction

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A weak module acts on the derivative quotient by its actual state modes. -/
def action (B : A.WeakModule M) : ModeQuotient A →ₗ[R] Module.End R M :=
  lift A (fun m ↦ (LinearMap.proj m).comp (VertexOperator.ncoeff.comp B.field)) (by
    intro a m
    simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    rw [B.ncoeff_field_translation, Int.cast_smul_eq_zsmul, neg_smul, neg_add_cancel])

/-- The quotient generator acts as the weak module's literal mode, with no quotient of `M`. -/
@[simp]
theorem action_generator (B : A.WeakModule M) (a : V) (m : ℤ) :
    action A B (generator A a m) = (B.field a)[[m]] := by
  simp [action]

/-- On a projected mode vector, the action is the finite linear sum of its state modes. -/
@[simp]
theorem action_mk (B : A.WeakModule M) (y : ℤ →₀ V) :
    action A B (Submodule.Quotient.mk y) =
      Finsupp.lsum R (fun m ↦ (LinearMap.proj m).comp
        (VertexOperator.ncoeff.comp B.field)) y := by
  unfold action
  exact lift_mk A _ _ y

variable {N : Type*} [AddCommGroup N] [Module R N]
  {B : A.WeakModule M} {C : A.WeakModule N}

/-- The intertwining identity holds as an equality of linear maps on the module. -/
theorem comp_action (f : WeakModule.Hom B C) (q : ModeQuotient A) :
    f.toLinearMap.comp (action A B q) = (action A C q).comp f.toLinearMap := by
  have h :
      (LinearMap.llcomp R M M N f.toLinearMap).comp (action A B) =
        ((LinearMap.llcomp R M N N).flip f.toLinearMap).comp (action A C) := by
    apply ext A
    intro a m
    simp only [LinearMap.comp_apply, action_generator, LinearMap.flip_apply,
      LinearMap.llcomp_apply']
    exact f.comp_ncoeff_field a m
  exact LinearMap.congr_fun h q

/-- A weak-module morphism intertwines the complete derivative-quotient action. -/
theorem map_action_apply (f : WeakModule.Hom B C) (q : ModeQuotient A) (x : M) :
    f (action A B q x) = action A C q (f x) :=
  LinearMap.congr_fun (comp_action A f q) x

end WeakModuleAction

end ModeQuotient

end TauCeti.FormalVertexAxioms

namespace TauCeti.FormalVertexAxioms.WeakModule

open scoped VertexOperator

variable {𝕜 V M : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup M] [Module 𝕜 M] {A : FormalVertexAxioms 𝕜 V}

/-- Iterated translation of a state lowers the module mode by `j` and multiplies it by the
signed falling factorial at the original mode. -/
theorem ncoeff_field_translation_pow (B : A.WeakModule M) (u : V) (k : ℤ) (j : ℕ) :
    (B.field ((A.translation ^ j) u))[[k]] =
      ((-1 : ℤ) ^ j * (j.factorial : ℤ) * Ring.choose k j) •
        (B.field u)[[k - j]] := by
  simpa only [map_zsmul, ModeQuotient.action_generator] using
    congrArg (ModeQuotient.action A B) (ModeQuotient.generator_translation_pow_zsmul A u k j)

end TauCeti.FormalVertexAxioms.WeakModule
