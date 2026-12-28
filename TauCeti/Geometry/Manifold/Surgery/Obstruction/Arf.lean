/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Surgery.Obstruction.Basic
public import TauCeti.Algebra.Module.Torsion.Int
public import TauCeti.LinearAlgebra.QuadraticForm.Arf.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
public import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Algebra.CharP.Two

/-!
# The Arf invariant of integral surgery forms

Reduction of the lattice modulo two carries the given quadratic refinement to a
nonsingular quadratic form over the field of two elements. For odd middle dimension
the refinement already takes values in this field, so reducing the integral pairing
alone would lose the information distinguishing the two binary forms.

The descent adapts the radical quotient construction of
`TauCeti.LinearAlgebra.QuadraticForm.ModTwo` to sign-dependent refinement values.
We use the Arf invariant of `TauCeti.LinearAlgebra.QuadraticForm.Arf.Basic` and check
all three relations in the additive presentation. See C. T. C. Wall, *Surgery on
Compact Manifolds*, §§5 and 13A.
-/

public section

noncomputable section

open scoped Pointwise

namespace TauCeti

/-- Reduction of a Wall quadratic value modulo two, the identity in odd middle dimension. -/
def WallQuadraticValue.modTwo (q : ℕ) : WallQuadraticValue q →+* ZMod 2 :=
  ZMod.castHom (by split <;> simp) _

namespace EvenWallForm

variable {q : ℕ} (F : EvenWallForm q)

/-- The quadratic refinement on the lattice modulo two. In contrast to the reduction
of an integer-valued quadratic form, the starting refinement may itself be mod two. -/
def modTwo : QuadraticForm (ZMod 2) (QuotSMulTop (2 : ℤ) (WallLattice F.rank)) := by
  let Q := (WallQuadraticValue.modTwo q).toAddMonoidHom.toIntLinearMap.compQuadraticMap F.quadratic
  have h : (2 : ℤ) • (⊤ : Submodule ℤ (WallLattice F.rank)) ≤ Q.radical := by
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.mem_smul_top_iff_exists.mp hx
    refine ⟨?_, LinearMap.ext fun z ↦ ?_⟩
    · rw [Q.map_smul, mul_smul, CharTwo.two_zsmul]
    · simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_smul_left,
        CharTwo.two_zsmul, LinearMap.zero_apply]
  let R := Q.lift _ h
  refine QuadraticMap.ofPolar R ?_ (QuadraticMap.polar_add_left R) ?_
  · intro a x
    rcases ZMod.eq_zero_or_eq_one a with rfl | rfl <;> simp
  · intro a x y
    rcases ZMod.eq_zero_or_eq_one a with rfl | rfl <;> simp

/-- The value on a residue class is the reduction of the chosen refinement. -/
@[simp]
theorem modTwo_mk (x : WallLattice F.rank) :
    F.modTwo (Submodule.Quotient.mk x) = WallQuadraticValue.modTwo q (F.quadratic x) :=
  (rfl)

/-- The polar pairing on residue classes is the integral pairing modulo two. -/
@[simp]
theorem polar_modTwo_mk (x y : WallLattice F.rank) :
    QuadraticMap.polar F.modTwo (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      (F.pairing x y : ZMod 2) := by
  simpa [QuadraticMap.polar, ← Submodule.Quotient.mk_add] using
    congrArg (WallQuadraticValue.modTwo q) (F.polar_eq x y)

/-- The polar pairing remains nonsingular modulo two, including in rank zero. -/
theorem nondegenerate_polarBilin_modTwo : F.modTwo.polarBilin.Nondegenerate := by
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingRight (B := F.modTwo.polarBilin)
    (QuadraticMap.isSymm_polarBilin _).isRefl]
  intro c hc
  induction c using Submodule.Quotient.induction_on with
  | _ x =>
    have hx (i : Fin F.rank) : (2 : ℤ) ∣ x i := by
      obtain ⟨y, hy⟩ := F.unimodular.2 (LinearMap.proj i)
      have h := hc (Submodule.Quotient.mk y)
      rw [QuadraticMap.polarBilin_apply_apply, polar_modTwo_mk, hy, LinearMap.proj_apply] at h
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
    choose z hz using hx
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff_exists]
    exact ⟨z, funext fun i ↦ (hz i).symm⟩

/-- Recognize the reduction in any system of mod-two coordinates. A surjective additive
map respecting quadratic values induces an isometry, since the reduction is nonsingular. -/
theorem equivalent_modTwo_of_surjective {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (p : WallLattice F.rank →ₗ[ℤ] V)
    (hp : Function.Surjective p)
    (h : ∀ x, Q (p x) = WallQuadraticValue.modTwo q (F.quadratic x)) :
    F.modTwo.Equivalent Q := by
  obtain ⟨f, hf⟩ : ∃ f : QuotSMulTop (2 : ℤ) (WallLattice F.rank) →ₗ[ZMod 2] V,
      ∀ x, f (Submodule.Quotient.mk x) = p x := by
    let S := (2 : ℤ) • (⊤ : Submodule ℤ (WallLattice F.rank))
    have hS : S ≤ LinearMap.ker p := by
      intro x hx
      obtain ⟨y, rfl⟩ := Submodule.mem_smul_top_iff_exists.mp hx
      rw [LinearMap.mem_ker, map_smul, ← Int.cast_smul_eq_zsmul (ZMod 2),
        show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_smul]
    exact ⟨(S.liftQ p hS).toAddMonoidHom.toZModLinearMap 2, Submodule.liftQ_apply S p (h := hS)⟩
  have he (c) : Q (f c) = F.modTwo c := by
    induction c using Submodule.Quotient.induction_on with
    | _ x => rw [hf, h, modTwo_mk]
  let e : F.modTwo.Isometry Q := { f with map_app' := he }
  have hnd := QuadraticMap.nondegenerate_of_nondegenerate_polarBilin
    F.nondegenerate_polarBilin_modTwo
  have hi : Function.Injective f := e.injective_of_radical_eq_bot hnd.radical_eq_bot
  have hs : Function.Surjective f := fun v ↦ by
    obtain ⟨x, rfl⟩ := hp v
    exact ⟨_, hf x⟩
  exact ⟨{ LinearEquiv.ofBijective f ⟨hi, hs⟩ with map_app' := he }⟩

variable {F} {G K : EvenWallForm q}

/-- An integral isometry identifies the two quadratic forms modulo two. -/
theorem Isometry.equivalent_modTwo (e : F.Isometry G) : F.modTwo.Equivalent G.modTwo := by
  let S := (2 : ℤ) • (⊤ : Submodule ℤ (WallLattice G.rank))
  refine F.equivalent_modTwo_of_surjective _
    (S.mkQ.comp e.quadraticIsometry.toLinearEquiv.toLinearMap)
    (S.mkQ_surjective.comp e.quadraticIsometry.surjective) ?_
  intro x
  simp [Submodule.mkQ_apply]

/-- A decomposition of the integral lattice induces an orthogonal decomposition modulo two. -/
theorem SumIsometry.equivalent_modTwo (e : F.SumIsometry G K) :
    K.modTwo.Equivalent (F.modTwo.prod G.modTwo) := by
  let S := (2 : ℤ) • (⊤ : Submodule ℤ (WallLattice F.rank))
  let T := (2 : ℤ) • (⊤ : Submodule ℤ (WallLattice G.rank))
  refine K.equivalent_modTwo_of_surjective _
    ((S.mkQ.prodMap T.mkQ).comp e.toLinearEquiv.symm.toLinearMap)
    ((S.mkQ_surjective.prodMap T.mkQ_surjective).comp e.toLinearEquiv.symm.surjective) ?_
  intro x
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
  simp [Submodule.mkQ_apply, e.quadratic_eq]

/-- The Arf invariant of the reduction in binary coordinates. -/
theorem arf_modTwo_of_binary (e : WallLattice 2 ≃ₗ[ℤ] WallLattice F.rank) (a b : ZMod 2)
    (h : ∀ x, WallQuadraticValue.modTwo q (F.quadratic (e x)) =
      a * (x 0 : ZMod 2) ^ 2 + x 0 * x 1 + b * (x 1 : ZMod 2) ^ 2) :
    F.modTwo.arf = a * b := by
  let p : WallLattice 2 →ₗ[ℤ] (Fin 2 → ZMod 2) :=
    LinearMap.pi fun i ↦ (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.proj i)
  have hp : Function.Surjective p := by
    intro x
    choose y hy using fun i ↦ ZMod.intCast_surjective (x i)
    exact ⟨y, funext hy⟩
  rw [← arf_binaryQuadraticForm]
  refine (F.equivalent_modTwo_of_surjective _ (p.comp e.symm.toLinearMap)
    (hp.comp e.symm.surjective) ?_).arf_eq
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp [p, h]

/-- A hyperbolic plane reduces to a form of Arf invariant zero. -/
theorem IsHyperbolicPlane.arf_modTwo (h : F.IsHyperbolicPlane) : F.modTwo.arf = 0 := by
  obtain ⟨e, -, he⟩ := F.isHyperbolicPlane_iff.mp h
  simpa using arf_modTwo_of_binary e 0 0 (F := F) (fun x ↦ by simp [he])

/-- The integral symplectic plane with refinement `a x² + xy + b y²` modulo two.
The parameters give the refinements of the two coordinate vectors. -/
abbrev binary (hq : Odd q) (a b : ℤ) : EvenWallForm q where
  rank := 2
  pairing := planeDetForm
  quadratic := (Int.castAddHom (WallQuadraticValue q)).toIntLinearMap.compQuadraticMap
    (binaryQuadraticForm ℤ a b)
  pairing_symmetry x y := by simp [hq.neg_one_pow, mul_comm]
  polar_eq x y := by
    have := WallQuadraticValue.charP_two hq
    have h := congrArg (Int.castRingHom (WallQuadraticValue q)) (polar_binaryQuadraticForm a b x y)
    simpa [QuadraticMap.polar, CharTwo.two_eq_zero, CharTwo.sub_eq_add] using h
  unimodular := by
    let c := Pi.basisFun ℤ (Fin 2)
    apply (Module.Basis.isPerfPair_of_isUnit_det c c planeDetForm ?_).bijective_left
    simp [Matrix.det_fin_two, LinearMap.toMatrix₂_apply, c, Pi.basisFun_apply]

@[simp]
theorem binary_rank (hq : Odd q) (a b : ℤ) : (binary hq a b).rank = 2 := (rfl)

/-- The standard hyperbolic plane represents the zero relation. -/
theorem isHyperbolicPlane_binary_zero (hq : Odd q) : (binary hq 0 0).IsHyperbolicPlane := by
  rw [isHyperbolicPlane_iff]
  refine ⟨LinearEquiv.refl ℤ _, fun x y ↦ ?_, fun x ↦ ?_⟩ <;>
    simp [hq.neg_one_pow, sub_eq_add_neg]

/-- The binary plane with both refinements odd detects the nonzero Arf value. -/
@[simp]
theorem arf_modTwo_binary (hq : Odd q) (a b : ℤ) :
    (binary hq a b).modTwo.arf = (a : ZMod 2) * b := by
  refine arf_modTwo_of_binary (LinearEquiv.refl ℤ _) _ _ ?_
  intro x
  simp

end EvenWallForm

namespace EvenWallGroup

/-- The Arf invariant of the reduced surgery kernel. In dimensions `4 * k + 2` this
retains the given mod-two quadratic refinement. -/
def arf (q : ℕ) : EvenWallGroup q →+ ZMod 2 :=
  lift (fun F ↦ F.modTwo.arf)
    (fun e ↦ e.equivalent_modTwo.arf_eq)
    (fun {F G _} e ↦ e.equivalent_modTwo.arf_eq.trans
      (QuadraticMap.arf_prod F.nondegenerate_polarBilin_modTwo G.nondegenerate_polarBilin_modTwo))
    (fun h ↦ h.arf_modTwo)

/-- The Arf homomorphism evaluates on a form by reducing the lattice modulo two. -/
@[simp]
theorem arf_of {q : ℕ} (F : EvenWallForm q) : arf q (of F) = F.modTwo.arf := by
  simp only [arf, lift_of]

/-- In odd middle dimension, every Arf value is realized by an integral surgery form. -/
theorem arf_surjective {q : ℕ} (hq : Odd q) : Function.Surjective (arf q) := by
  intro a
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
  exact ⟨of (EvenWallForm.binary hq b 1), by rw [arf_of, EvenWallForm.arf_modTwo_binary]; simp⟩

end EvenWallGroup

end TauCeti
