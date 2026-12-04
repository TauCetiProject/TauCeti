/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Simple
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.Semisimple.Burnside

/-!
# The semisimple quotient of a cellular algebra

The action on the nonzero heads of the cell modules identifies the quotient of a
finite cellular algebra by its Jacobson radical with the product of their full
endomorphism algebras over the coefficient field. No algebraic closure or
nondegeneracy of the cell forms is required. Thus the construction applies to
singular parameters as well as to semisimple cellular algebras.

The kernel calculation uses the classification of simple modules, while
surjectivity uses density and the scalar endomorphisms of the cell heads.

## References

* J. J. Graham and G. I. Lehrer, *Cellular algebras*, Invent. Math. 123 (1996),
  1–34, Section 3.
-/

public section

namespace TauCeti.CellularBasis

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
  (c : CellularBasis K A M)

/-- The action on all nonzero cell heads, with a factor for exactly the cells
whose canonical bilinear form is nonzero. -/
noncomputable def cellHeadRepPi :
    A →ₐ[K] ∀ μ : {μ // c.cellForm μ ≠ 0},
      Module.End K (c.CellModule μ.val ⧸ c.cellRadical μ.val) :=
  AlgHom.pi fun μ ↦ Algebra.lsmul K K (c.CellModule μ.val ⧸ c.cellRadical μ.val)

/-- The component of `cellHeadRepPi` is the given action on the cell head. -/
@[simp]
theorem cellHeadRepPi_apply (a : A) (μ : {μ // c.cellForm μ ≠ 0})
    (x : c.CellModule μ.val ⧸ c.cellRadical μ.val) :
    c.cellHeadRepPi a μ x = a • x :=
  (rfl)

section WellFounded

variable [WellFoundedLT Λ]

/-- An element belongs to the Jacobson radical exactly when it annihilates all
nonzero cell heads. -/
theorem mem_jacobson_iff_cellHead_smul_eq_zero (a : A) :
    a ∈ Ring.jacobson A ↔ ∀ μ : {μ // c.cellForm μ ≠ 0},
      ∀ x : c.CellModule μ.val ⧸ c.cellRadical μ.val, a • x = 0 := by
  constructor
  · intro ha μ x
    have : IsSimpleModule A (c.CellModule μ.val ⧸ c.cellRadical μ.val) :=
      (c.isSimpleModule_cellModule_quotient_iff μ.val).mpr μ.property
    exact Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator
      A (c.CellModule μ.val ⧸ c.cellRadical μ.val) ha) x
  · intro ha
    rw [Ring.jacobson_eq_sInf_isMaximal]
    refine Ideal.mem_sInf.mpr fun I hI ↦ ?_
    have : IsSimpleModule A (A ⧸ I) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hI)
    obtain ⟨μ, hμ, ⟨e⟩⟩ := c.exists_cellForm_ne_zero_and_nonempty_linearEquiv (A ⧸ I)
    have hzero : a • (Submodule.Quotient.mk (1 : A) : A ⧸ I) = 0 := by
      obtain ⟨x, hx⟩ := e.surjective (Submodule.Quotient.mk (1 : A))
      rw [← hx, ← map_smul, ha ⟨μ, hμ⟩ x, map_zero]
    simpa using (Submodule.Quotient.mk_eq_zero I).mp hzero

/-- The common action on the nonzero cell heads has exactly the Jacobson radical
as its kernel, including when cell forms are degenerate. -/
@[simp]
theorem ker_cellHeadRepPi : RingHom.ker c.cellHeadRepPi = Ring.jacobson A := by
  ext a
  rw [RingHom.mem_ker, c.mem_jacobson_iff_cellHead_smul_eq_zero]
  constructor
  · intro h μ x
    exact congrArg (fun f ↦ f μ x) h
  · intro h
    funext μ
    exact LinearMap.ext (h μ)

end WellFounded

/-- Simultaneous density on the cell heads: every family of linear endomorphisms
of the nonzero heads is induced by a single algebra element. -/
theorem cellHeadRepPi_surjective [Finite Λ] : Function.Surjective c.cellHeadRepPi := by
  classical
  let Q (μ : {μ // c.cellForm μ ≠ 0}) := c.CellModule μ.val ⧸ c.cellRadical μ.val
  have (μ : {μ // c.cellForm μ ≠ 0}) : IsSimpleModule A (Q μ) :=
    (c.isSimpleModule_cellModule_quotient_iff μ.val).mpr μ.property
  intro f
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_lsmul_eq_of_forall_end_eq_smul
    (T := Q)
    (fun μ ν h ↦ c.isEmpty_cellModule_quotient_linearEquiv_of_ne μ.property
      (fun hval ↦ h (Subtype.ext hval)))
    (fun μ g ↦ ⟨c.endCellModuleQuotientAlgEquiv μ.property g,
      fun x ↦ (c.endCellModuleQuotientAlgEquiv_smul μ.property g x).symm⟩) f
  exact ⟨a, funext ha⟩

/-- The semisimple quotient of a finite cellular algebra is canonically the
product of the full endomorphism algebras of its nonzero cell heads. -/
noncomputable def quotientJacobsonAlgEquiv [Finite Λ] :
    (A ⧸ Ring.jacobson A) ≃ₐ[K] ∀ μ : {μ // c.cellForm μ ≠ 0},
      Module.End K (c.CellModule μ.val ⧸ c.cellRadical μ.val) :=
  (Ideal.quotientEquivAlgOfEq K c.ker_cellHeadRepPi.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective c.cellHeadRepPi_surjective)

/-- The quotient equivalence sends the class of an algebra element to its action
on each nonzero cell head. -/
@[simp]
theorem quotientJacobsonAlgEquiv_mk [Finite Λ] (a : A) :
    c.quotientJacobsonAlgEquiv (Ideal.Quotient.mk (Ring.jacobson A) a) =
      c.cellHeadRepPi a := by
  simp [quotientJacobsonAlgEquiv, Ideal.quotientKerAlgEquivOfSurjective_mk]

end TauCeti.CellularBasis
