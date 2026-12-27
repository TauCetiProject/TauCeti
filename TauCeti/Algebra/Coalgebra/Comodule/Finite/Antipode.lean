/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.RightRigid
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient

/-!
# Detecting bijectivity of the antipode by left duals

In an exact pairing of finite projective comodules, the coefficient space of the right
member is the antipode image of that of the left member. This gives the inverse-antipode
formula for the coefficients of any left dual when the antipode is bijective.

Conversely, if every finite-dimensional right comodule over a Hopf algebra has a left
dual, the antipode is bijective. Every element is a matrix coefficient, so the formula
immediately gives surjectivity. For injectivity we apply left duality to a subcomodule
of the ordinary right dual, the kernel of a coefficient map. Its inclusion transposes to
a comodule morphism that detects vanishing of the original coefficient.

We use the right dual and the coefficient identity of
`TauCeti.Comodule.matrixCoefficient_dual_eval`. For one-sided duals and the antipode see
Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §5.3. Their left dual is
Mathlib's right dual.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing
open scoped TensorProduct

universe u v

open HopfAlgebra TauCeti TauCeti.FGComoduleCat

attribute [local instance] Comodule.dual Comodule.tensor

section Pairing

variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [HopfAlgebra k H]
variable {M N : FGComoduleCat.{u, v, u} k H} [Module.Projective k M]

/-- The mate of a map of antipode-twisted duals acts by transposition. -/
@[simp]
theorem TauCeti.FGComoduleCat.apply_leftMate_dual [Module.Projective k N]
    (f : dual k H N ⟶ dual k H M) (φ : dual k H N) (m : M) :
    φ (leftMate (instExactPairingDual k H N) (instExactPairingDual k H M) f m) = f φ m := by
  have h := leftMate_comp_evaluation (instExactPairingDual k H N)
    (instExactPairingDual k H M) f
  rw [evaluation_dual, evaluation_dual] at h
  have he := ConcreteCategory.congr_hom h (φ ⊗ₜ[k] m)
  simp only [ConcreteCategory.comp_apply, whiskerLeft_tmul, whiskerRight_tmul] at he
  exact (dualEvaluation_apply k H N φ _).symm.trans
    (he.trans (dualEvaluation_apply k H M (f φ) m))

/-- In any exact pairing with projective left member, the coefficient space of the right
member is the antipode image of the coefficient space of the left member. -/
theorem CategoryTheory.ExactPairing.matrixCoefficientSubmodule_right (p : ExactPairing M N) :
    Comodule.matrixCoefficientSubmodule (R := k) (C := H) (M := N) =
      (Comodule.matrixCoefficientSubmodule (R := k) (C := H) (M := M)).map (antipode k) := by
  rw [matrixCoefficientSubmodule_eq_of_iso (rightDualIso p (instExactPairingDual k H M)),
    Comodule.matrixCoefficientSubmodule_def, Comodule.matrixCoefficientSubmodule_def,
    Submodule.map_span, ← Comodule.matrixCoefficientSet_dual]

/-- The coefficient space of a left dual is the inverse-antipode image of the original
coefficient space. This holds for any choice of the dual pairing. -/
theorem CategoryTheory.ExactPairing.matrixCoefficientSubmodule_left (p : ExactPairing M N)
    (hS : Function.Bijective (antipode k : H →ₗ[k] H)) :
    Comodule.matrixCoefficientSubmodule (R := k) (C := H) (M := M) =
      (Comodule.matrixCoefficientSubmodule (R := k) (C := H) (M := N)).map
        (TauCeti.HopfAlgebra.inverseAntipode hS) := by
  rw [p.matrixCoefficientSubmodule_right, ← Submodule.map_comp]
  have h : TauCeti.HopfAlgebra.inverseAntipode hS ∘ₗ antipode k = LinearMap.id :=
    LinearMap.ext (TauCeti.HopfAlgebra.inverseAntipode_antipode hS)
  rw [h, Submodule.map_id]

end Pairing

namespace TauCeti.FGComoduleCat

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

private theorem matrixCoefficient_eq_zero_of_antipode_eq_zero
    (h : ∀ X : FGComoduleCat.{u, u, u} k H, HasLeftDual X)
    (M : FGComoduleCat.{u, u, u} k H) (φ : Module.Dual k M) (m : M)
    (hm : antipode k (Comodule.matrixCoefficient (C := H) φ m) = 0) :
    Comodule.matrixCoefficient (C := H) φ m = 0 := by
  let p := Comodule.matrixCoefficientHom (C := H) (M := Module.Dual k M) (Module.Dual.eval k M m)
  have hp (ψ : dual k H M) : p ψ = antipode k (Comodule.matrixCoefficient (C := H) ψ m) :=
    (Comodule.matrixCoefficientHom_apply _ _).trans (Comodule.matrixCoefficient_dual_eval ψ m)
  have : Module.Finite k p.ker := p.ker.finite
  let K := of (R := k) (C := H) p.ker
  let i : K ⟶ dual k H M := ObjectProperty.homMk p.ker.subtype
  have hi (y : p.ker) : i y = y.val := p.ker.subtype_apply y
  let L := (h K).leftDual
  let e : dual k H L ≅ K := rightDualIso (instExactPairingDual k H L) (h K).exact
  let f := e.hom ≫ i
  let g := leftMate (instExactPairingDual k H L) (instExactPairingDual k H M) f
  -- Every functional in the kernel vanishes on m, so the transpose kills m.
  have hg : g m = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro ψ
    refine (apply_leftMate_dual f ψ m).trans ?_
    have hz : p (f ψ) = 0 := by
      rw [ConcreteCategory.comp_apply, hi]
      exact Comodule.Hom.mem_ker.mp (e.hom ψ : p.ker).property
    rw [Comodule.matrixCoefficientHom_apply] at hz
    exact (Comodule.counit_matrixCoefficient (C := H) (Module.Dual.eval k M m) (f ψ)).symm.trans
      ((congrArg (Coalgebra.counit (R := k) (A := H)) hz).trans (map_zero _))
  -- The original functional factors through the transpose, since it belongs to the kernel.
  let y : p.ker := ⟨φ, Comodule.Hom.mem_ker.mpr ((hp φ).trans hm)⟩
  let ψ : Module.Dual k L := e.inv y
  have hφ : φ = ψ.comp g.hom.toLinearMap := by
    ext x
    have hy : f ψ = φ := by
      rw [ConcreteCategory.comp_apply, e.inv_hom_id_apply]
      exact hi y
    exact (congrArg (fun l : Module.Dual k M ↦ l x) hy.symm).trans
      (apply_leftMate_dual f ψ x).symm
  rw [hφ, ← Comodule.matrixCoefficient_map]
  exact (congrArg (Comodule.matrixCoefficient (C := H) ψ) hg).trans
    (Comodule.matrixCoefficient_zero ψ)

/-- If every finite-dimensional right comodule has a left dual, the antipode is bijective.
The Hopf algebra itself may be infinite-dimensional. -/
theorem antipode_bijective_of_hasLeftDual
    (h : ∀ X : FGComoduleCat.{u, u, u} k H, HasLeftDual X) :
    Function.Bijective (antipode k : H →ₗ[k] H) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro a ha
    obtain ⟨M, φ, m, rfl⟩ := exists_matrixCoefficient_eq (K := k) a
    exact matrixCoefficient_eq_zero_of_antipode_eq_zero h M φ m ha
  · intro a
    obtain ⟨M, φ, m, rfl⟩ := exists_matrixCoefficient_eq (K := k) a
    have ha := Comodule.matrixCoefficient_mem_submodule (C := H) φ m
    rw [(h M).exact.matrixCoefficientSubmodule_right] at ha
    obtain ⟨b, _, hb⟩ := Submodule.mem_map.mp ha
    exact ⟨b, hb⟩

end TauCeti.FGComoduleCat
