/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import TauCeti.LinearAlgebra.CliffordAlgebra.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The degree-zero real Atiyah–Bott–Shapiro coefficient

A graded module for the real Clifford algebra on zero generators is a pair of real
spaces. For the negative one-generator Clifford algebra we identify an odd action
on a fixed pair with a linear equivalence from the even to the odd part. Up to
graded isomorphism the finite-dimensional objects are therefore classified by
two dimensions in degree zero and a single dimension in degree one.

Restriction of scalars on those dimension monoids is the diagonal. On passing
to their Grothendieck groups its cokernel is the integers, with sign fixed by the
even real line. This computes the algebraic coefficient before any comparison
with topological K-theory.

## References

* M. Atiyah, R. Bott, A. Shapiro, *Clifford modules*, §§6, 11.
-/

@[expose] public section

open Algebra Module CliffordAlgebraComplex

noncomputable section

namespace CliffordAlgebra.ABSZero

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A representation of the negative real Clifford line on a graded real space,
with each vector acting by an odd endomorphism. -/
abbrev Action (E F : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] :=
  { ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℝ (E × F) //
    (∀ t (x : E), (ρ (ι Q t) (x, 0)).1 = 0) ∧
    (∀ t (y : F), (ρ (ι Q t) (0, y)).2 = 0) }

/-- Clifford multiplication at the positive unit vector identifies the two degrees.
The inverse is minus the other off-diagonal block since the generator squares to −1. -/
def symbol (ρ : Action E F) : E ≃ₗ[ℝ] F where
  toLinearMap := (LinearMap.snd ℝ E F).comp
    ((ρ.val (ι Q 1)).comp (LinearMap.inl ℝ E F))
  invFun y := -(ρ.val (ι Q 1) (0, y)).1
  left_inv x := by
    change -(ρ.val (ι Q 1) (0, (ρ.val (ι Q 1) (x, 0)).2)).1 = x
    rw [show (0, (ρ.val (ι Q 1) (x, 0)).2) = ρ.val (ι Q 1) (x, 0) by
      exact Prod.ext (ρ.property.1 1 x).symm rfl,
      ρ.val.map_cliffordAlgebraι_apply_self_of_eq_neg_one (by simp)]
    simp
  right_inv y := by
    change (ρ.val (ι Q 1) (-(ρ.val (ι Q 1) (0, y)).1, 0)).2 = y
    rw [show (-(ρ.val (ι Q 1) (0, y)).1, (0 : F)) = -ρ.val (ι Q 1) (0, y) by
      exact Prod.ext rfl (by simp [ρ.property.2])]
    rw [map_neg, ρ.val.map_cliffordAlgebraι_apply_self_of_eq_neg_one (by simp)]
    simp

/-- All vector operators are determined by the symbol at one. -/
theorem apply_vector (ρ : Action E F) (t : ℝ) (x : E) (y : F) :
    ρ.val (ι Q t) (x, y) = t • (-(symbol ρ).symm y, symbol ρ x) := by
  rw [show ι Q t = t • ι Q 1 by rw [← map_smul, smul_eq_mul, mul_one],
    map_smul, LinearMap.smul_apply]
  congr 1
  change _ = (- -(ρ.val (ι Q 1) (0, y)).1, (ρ.val (ι Q 1) (x, 0)).2)
  rw [neg_neg, show (x, y) = (x, 0) + (0, y) by simp, map_add]
  exact Prod.ext (by simp [ρ.property.1]) (by simp [ρ.property.2])

/-- Construct the odd action with a prescribed symbol at one. -/
def ofSymbol (e : E ≃ₗ[ℝ] F) : Action E F := by
  let J : Module.End ℝ (E × F) :=
    (-(e.symm.toLinearMap.comp (LinearMap.snd ℝ E F))).prod
      (e.toLinearMap.comp (LinearMap.fst ℝ E F))
  let c := LinearMap.toSpanSingleton ℝ (Module.End ℝ (E × F)) J
  have hc (t : ℝ) (z : E × F) : c t (c t z) = Q t • z := by
    ext <;> simp [c, J, LinearMap.toSpanSingleton, mul_smul]
  refine ⟨liftEnd Q c hc, fun t x ↦ ?_, fun t y ↦ ?_⟩ <;>
    simp [J, c, LinearMap.toSpanSingleton]

/-- The extension problem for the Clifford line is exactly the choice of a
linear equivalence between the two homogeneous components. -/
def actionEquiv (E F : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] :
    Action E F ≃ (E ≃ₗ[ℝ] F) where
  toFun := symbol
  invFun := ofSymbol
  left_inv ρ := by
    apply Subtype.ext
    apply CliffordAlgebra.hom_ext
    refine LinearMap.ext fun t ↦ LinearMap.ext fun z ↦ ?_
    change (ofSymbol (symbol ρ)).val (ι Q t) z = ρ.val (ι Q t) z
    rw [apply_vector ρ t z.1 z.2]
    simp [ofSymbol, LinearMap.toSpanSingleton]
  right_inv e := by
    ext x
    change ((ofSymbol e).val (ι Q 1) (x, 0)).2 = e x
    simp [ofSymbol, LinearMap.toSpanSingleton]

/-- A finite-dimensional graded real space extends to the Clifford line if and
only if its homogeneous components have equal dimension. -/
theorem nonempty_action_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    Nonempty (Action E F) ↔ finrank ℝ E = finrank ℝ F :=
  ⟨fun ⟨ρ⟩ ↦ (symbol ρ).finrank_eq, fun h ↦ ⟨ofSymbol (LinearEquiv.ofFinrankEq E F h)⟩⟩

section Classification

variable {E' F' : Type*} [AddCommGroup E'] [Module ℝ E'] [AddCommGroup F'] [Module ℝ F']

/-- An equivalence on even components specifies the odd component of
an intertwiner. This formula intertwines the action of every Clifford element. -/
theorem intertwines (ρ : Action E F) (σ : Action E' F') (e : E ≃ₗ[ℝ] E')
    (a : CliffordAlgebra Q) (v : E × F) :
    let f := (symbol ρ).symm.trans (e.trans (symbol σ))
    (e.prodCongr f) (ρ.val a v) = σ.val a ((e.prodCongr f) v) := by
  induction a using CliffordAlgebra.induction generalizing v with
  | algebraMap r => simp [Module.algebraMap_end_apply]
  | ι t =>
    rcases v with ⟨x, y⟩
    simp [apply_vector]
  | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- Graded isomorphism classes of finite-dimensional modules on the Clifford line
are classified by the dimension of their even part. -/
theorem exists_intertwiner_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (ρ : Action E F) (σ : Action E' F') :
    (∃ (e : E ≃ₗ[ℝ] E') (f : F ≃ₗ[ℝ] F'), ∀ (a : CliffordAlgebra Q) (v : E × F),
      e.prodCongr f (ρ.val a v) = σ.val a (e.prodCongr f v)) ↔ finrank ℝ E = finrank ℝ E' := by
  refine ⟨fun ⟨e, _⟩ ↦ e.finrank_eq, fun h ↦ ?_⟩
  let e := LinearEquiv.ofFinrankEq E E' h
  exact ⟨e, _, intertwines ρ σ e⟩

/-- Direct sum of two graded modules on the Clifford line, with the two
even spaces collected first and the two odd spaces second. -/
def sumAction (ρ : Action E F) (σ : Action E' F') : Action (E × E') (F × F') :=
  ofSymbol ((symbol ρ).prodCongr (symbol σ))

/-- The diagonal Clifford action is the direct sum in the indicated ordering. -/
theorem sumAction_apply_vector (ρ : Action E F) (σ : Action E' F') (t : ℝ)
    (x : E) (x' : E') (y : F) (y' : F') :
    (sumAction ρ σ).val (ι Q t) ((x, x'), (y, y')) =
      (((ρ.val (ι Q t) (x, y)).1, (σ.val (ι Q t) (x', y')).1),
        ((ρ.val (ι Q t) (x, y)).2, (σ.val (ι Q t) (x', y')).2)) := by
  have he : symbol (sumAction ρ σ) = (symbol ρ).prodCongr (symbol σ) :=
    (actionEquiv _ _).apply_symm_apply _
  simp [apply_vector, he]

end Classification

/-- Restriction on the group completions of the dimension monoids. A module
of even dimension n has odd dimension n as well. -/
def restriction : GrothendieckAddGroup ℕ →+ GrothendieckAddGroup (ℕ × ℕ) :=
  GrothendieckAddGroup.map ((AddMonoidHom.id ℕ).prod (AddMonoidHom.id ℕ))

/-- Forgetting the Clifford action repeats the even dimension. -/
theorem restriction_of (n : ℕ) :
    restriction (GrothendieckAddGroup.of n) = GrothendieckAddGroup.of (n, n) := by
  exact GrothendieckAddGroup.map_of _ _

/-- The diagonal homomorphism sends the class of an actual Clifford module to
the class of its underlying graded space. -/
theorem restriction_action (ρ : Action E F) :
    restriction (GrothendieckAddGroup.of (finrank ℝ E)) =
      GrothendieckAddGroup.of (finrank ℝ E, finrank ℝ F) := by
  rw [restriction_of, (symbol ρ).finrank_eq]

/-- The virtual dimension of the even component minus that of the odd component. -/
def superdimension : GrothendieckAddGroup (ℕ × ℕ) →+ ℤ :=
  GrothendieckAddGroup.lift ((Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.fst ℕ ℕ) -
    (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.snd ℕ ℕ))

/-- Superdimension on the generators of the completed dimension monoid. -/
theorem superdimension_of (m n : ℕ) :
    superdimension (GrothendieckAddGroup.of (m, n)) = (m : ℤ) - n := by
  exact GrothendieckAddGroup.lift_of _ _

/-- Exactness on virtual classes. -/
theorem range_restriction : restriction.range = superdimension.ker := by
  ext z
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨a, b, hw⟩ := GrothendieckAddGroup.exists_add_of_eq_of w
    rw [eq_sub_of_add_eq hw]
    rw [map_sub, restriction_of, restriction_of, map_sub, superdimension_of,
      superdimension_of, sub_self, sub_self, sub_self]
  · intro hz
    obtain ⟨⟨a, b⟩, ⟨c, d⟩, h⟩ := GrothendieckAddGroup.exists_add_of_eq_of z
    rw [eq_sub_of_add_eq h] at hz ⊢
    rw [map_sub, superdimension_of, superdimension_of] at hz
    refine ⟨GrothendieckAddGroup.of a - GrothendieckAddGroup.of c, ?_⟩
    rw [map_sub, restriction_of, restriction_of, sub_eq_sub_iff_add_eq_add, ← map_add,
      ← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp; omega)

/-- Each integer is represented by a genuine graded space. -/
theorem superdimension_surjective : Function.Surjective superdimension := by
  intro z
  exact ⟨GrothendieckAddGroup.of (z.toNat, (-z).toNat),
    (superdimension_of _ _).trans (Int.toNat_sub_toNat_neg z)⟩

/-- The degree-zero real ABS restriction cokernel. -/
abbrev Coefficient := GrothendieckAddGroup (ℕ × ℕ) ⧸ restriction.range

/-- Superdimension identifies the degree-zero restriction cokernel with ℤ. -/
def coefficientEquiv : Coefficient ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq range_restriction).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective superdimension superdimension_surjective)

/-- The class of a graded space given by its two real dimensions. -/
def classOf : ℕ × ℕ →+ Coefficient :=
  (QuotientAddGroup.mk' restriction.range).comp GrothendieckAddGroup.of

/-- Evaluate the integer coefficient of an actual graded class. -/
theorem coefficientEquiv_classOf (m n : ℕ) :
    coefficientEquiv (classOf (m, n)) = (m : ℤ) - n :=
  superdimension_of m n

/-- The obstruction in the restriction cokernel detects existence of a genuine
extension, without adding any auxiliary graded spaces. -/
theorem classOf_eq_zero_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    classOf (finrank ℝ E, finrank ℝ F) = 0 ↔ Nonempty (Action E F) := by
  rw [← coefficientEquiv.map_eq_zero_iff, coefficientEquiv_classOf, sub_eq_zero,
    Int.ofNat_inj, nonempty_action_iff]

/-- The mod-two coefficient of a graded class. -/
def modTwo : Coefficient →+ ZMod 2 :=
  (Int.castRingHom (ZMod 2)).toAddMonoidHom.comp coefficientEquiv.toAddMonoidHom

/-- The even real line gives the positive generator. -/
theorem coefficientEquiv_evenLine : coefficientEquiv (classOf (1, 0)) = 1 := by
  simp [coefficientEquiv_classOf]

/-- In particular the even real line maps to the unit mod two. -/
theorem modTwo_evenLine : modTwo (classOf (1, 0)) = 1 := by
  change (coefficientEquiv (classOf (1, 0)) : ZMod 2) = 1
  rw [coefficientEquiv_evenLine, Int.cast_one]

/-- Reversing the grading changes the sign of the class. -/
theorem classOf_swap (m n : ℕ) : classOf (n, m) = -classOf (m, n) := by
  apply coefficientEquiv.injective
  rw [map_neg, coefficientEquiv_classOf, coefficientEquiv_classOf, neg_sub]

/-- Every graded coefficient is the signed dimension times the even real line. -/
theorem eq_smul_evenLine (z : Coefficient) :
    z = coefficientEquiv z • classOf (1, 0) := by
  apply coefficientEquiv.injective
  rw [map_zsmul, coefficientEquiv_evenLine, zsmul_eq_mul, mul_one, Int.cast_id]

/-- A mod-two additive invariant of degree-zero ABS coefficients which takes the
even real line to one is the reduction of superdimension. -/
theorem eq_modTwo_of_evenLine (φ : Coefficient →+ ZMod 2) (hφ : φ (classOf (1, 0)) = 1) :
    φ = modTwo := by
  apply AddMonoidHom.ext
  intro z
  rw [eq_smul_evenLine z, map_zsmul, map_zsmul, hφ, modTwo_evenLine]

/-- The mod-two coefficient is the parity of the total real dimension. -/
theorem modTwo_classOf (m n : ℕ) : modTwo (classOf (m, n)) = ((m + n : ℕ) : ZMod 2) := by
  change (coefficientEquiv (classOf (m, n)) : ZMod 2) = _
  rw [coefficientEquiv_classOf, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add]
  exact (show ∀ x y : ZMod 2, x - y = x + y by decide) _ _

end CliffordAlgebra.ABSZero

end
