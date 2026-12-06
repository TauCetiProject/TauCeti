/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Simple
public import TauCeti.RingTheory.Semisimple.Burnside

/-!
# The Jacobson radical of a cellular algebra

Let `B` be a cellular algebra over a field `K` with finitely many cells. The simple modules of `B`
are the heads `D^μ = W(μ) / rad W(μ)` of the cell modules whose bilinear form is nonzero
(Graham–Lehrer Theorem 3.4,
`TauCeti.CellularBasis.existsUnique_cellForm_ne_zero_and_nonempty_linearEquiv`), and each of them
is absolutely simple. This file computes the semisimple quotient of `B` from
these heads, without assuming that `B` is semisimple or that `K` is algebraically closed:

`B ⧸ Ring.jacobson B ≃ₐ[K] ∏_(μ, φ_μ ≠ 0) End_K(D^μ)`.

The map is the product `TauCeti.CellularBasis.headRepPiAlgHom` of the actions of `B` on the heads.
Its kernel is the Jacobson radical, because every simple module is a head and the radical is the
set of elements acting by zero on every simple module. It is surjective by the density theorem
for pairwise non-isomorphic simple modules with scalar endomorphisms
(`IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective`). Thus the simple factors of the
semisimple quotient are indexed by the cells with nonzero form, which are the cells with nonzero
head (`TauCeti.CellularBasis.cellRadical_eq_top_iff`), and the factor of `μ` is a
full matrix algebra over `K` of size `dim D^μ`. When every cell form is nondegenerate the radical
vanishes and this recovers the split Wedderburn decomposition of
`TauCeti.Algebra.Cellular.Semisimple`; at the opposite extreme it describes, for instance, the
semisimple quotients of Hecke algebras at roots of unity.

## Main definitions

* `TauCeti.CellularBasis.headRepPiAlgHom`: the product of the actions of `B` on the heads `D^μ`
  of the cells with nonzero form.
* `TauCeti.CellularBasis.quotientJacobsonAlgEquiv`: the `K`-algebra isomorphism
  `B ⧸ Ring.jacobson B ≃ₐ[K] ∏_(μ, φ_μ ≠ 0) End_K(D^μ)`.

## Main results

* `TauCeti.CellularBasis.lsmul_cellModule_quotient_surjective`: `B` maps onto `End_K(D^μ)`.
* `TauCeti.CellularBasis.mem_jacobson_iff_forall_smul_eq_zero`: an element lies in the Jacobson
  radical exactly when it acts by zero on every head.
* `TauCeti.CellularBasis.ker_headRepPiAlgHom`, `TauCeti.CellularBasis.headRepPiAlgHom_surjective`:
  the kernel and the image of the product of the head representations.
* `TauCeti.CellularBasis.finrank_quotient_jacobson`: `dim (B ⧸ Ring.jacobson B)` is the sum of
  the squares of the dimensions of the heads.

## References

* J. J. Graham and G. I. Lehrer, *Cellular algebras*, Invent. Math. 123 (1996), 1–34,
  Theorem 3.4.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 2.
-/

public section

open Module

namespace TauCeti.CellularBasis

variable {K B Λ : Type*} [Field K] [Ring B] [Algebra K B] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
  (d : CellularBasis K B M)

/-- **Burnside's theorem for the heads of a cellular algebra.** Over any field `K`, when
`d.cellForm μ ≠ 0`, every `K`-linear endomorphism of the head
`D^μ = d.CellModule μ ⧸ d.cellRadical μ` is the action of an element of `B`. No algebraic closure
of `K` is needed, since `B`-linear endomorphisms of `D^μ` are scalars. -/
theorem lsmul_cellModule_quotient_surjective {μ : Λ} (h : d.cellForm μ ≠ 0) :
    Function.Surjective (Algebra.lsmul K K (d.CellModule μ ⧸ d.cellRadical μ) :
      B →ₐ[K] Module.End K (d.CellModule μ ⧸ d.cellRadical μ)) := by
  have : IsSimpleModule B (d.CellModule μ ⧸ d.cellRadical μ) :=
    (d.isSimpleModule_cellModule_quotient_iff μ).mpr h
  refine Algebra.lsmul_surjective_of_forall_end_eq_smul fun g ↦ ?_
  obtain ⟨c, rfl⟩ := (d.algebraMap_end_cellModule_quotient_bijective h).2 g
  exact ⟨c, fun m ↦ Module.algebraMap_end_apply K B _ c m⟩

/-- The product of the actions of `B` on the heads `D^μ = d.CellModule μ ⧸ d.cellRadical μ` of the
cells `μ` with nonzero form. Its kernel is the Jacobson radical of `B`
(`TauCeti.CellularBasis.ker_headRepPiAlgHom`), and it is surjective when there are finitely many
cells (`TauCeti.CellularBasis.headRepPiAlgHom_surjective`). -/
noncomputable def headRepPiAlgHom :
    B →ₐ[K] ∀ μ : {μ : Λ // d.cellForm μ ≠ 0},
      Module.End K (d.CellModule μ.val ⧸ d.cellRadical μ.val) :=
  AlgHom.pi fun μ ↦ Algebra.lsmul K K (d.CellModule μ.val ⧸ d.cellRadical μ.val)

/-- Each component of `headRepPiAlgHom` is the action of `B` on the head of the cell. -/
@[simp]
theorem headRepPiAlgHom_apply (b : B) (μ : {μ : Λ // d.cellForm μ ≠ 0})
    (x : d.CellModule μ.val ⧸ d.cellRadical μ.val) :
    d.headRepPiAlgHom b μ x = b • x :=
  (rfl)

/-- **Surjectivity of the head representations.** With finitely many cells, every family of
`K`-linear endomorphisms of the heads `D^μ` of the cells with nonzero form is the action of a single
element of `B`. -/
theorem headRepPiAlgHom_surjective [Finite Λ] : Function.Surjective d.headRepPiAlgHom := by
  have : ∀ μ : {μ : Λ // d.cellForm μ ≠ 0},
      IsSimpleModule B (d.CellModule μ.val ⧸ d.cellRadical μ.val) :=
    fun μ ↦ (d.isSimpleModule_cellModule_quotient_iff μ.val).mpr μ.property
  intro f
  obtain ⟨b, hb⟩ := IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective
    (fun μ ν hne ↦
      d.isEmpty_cellModule_quotient_linearEquiv_of_ne μ.property (Subtype.coe_ne_coe.mpr hne))
    (fun μ ↦ d.lsmul_cellModule_quotient_surjective μ.property) f
  exact ⟨b, funext hb⟩

/-- **The Jacobson radical of a cellular algebra.** When `<` on the cells is well-founded (in
particular when there are finitely many cells), an element of `B` lies in the Jacobson radical
exactly when it acts by zero on the head `D^μ = d.CellModule μ ⧸ d.cellRadical μ` of every cell `μ`
with nonzero form. -/
theorem mem_jacobson_iff_forall_smul_eq_zero [WellFoundedLT Λ] {b : B} :
    b ∈ Ring.jacobson B ↔
      ∀ μ, d.cellForm μ ≠ 0 → ∀ x : d.CellModule μ ⧸ d.cellRadical μ, b • x = 0 := by
  refine ⟨fun hb μ hμ x ↦ ?_, fun hb ↦ ?_⟩
  · have : IsSimpleModule B (d.CellModule μ ⧸ d.cellRadical μ) :=
      (d.isSimpleModule_cellModule_quotient_iff μ).mpr hμ
    exact Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator B _ hb) x
  -- Every maximal left ideal `m` gives a simple module `B ⧸ m`, which is a head; `b` kills the
  -- class of `1` there, so `b ∈ m`.
  refine Submodule.mem_sInf.mpr fun m hm ↦ ?_
  have : IsSimpleModule B (B ⧸ m) := (isSimpleModule_iff_isCoatom).mpr hm
  obtain ⟨μ, hμ, ⟨e⟩⟩ := d.exists_cellForm_ne_zero_and_nonempty_linearEquiv (B ⧸ m)
  have h1 : b • (Submodule.Quotient.mk 1 : B ⧸ m) = 0 := by
    rw [← e.apply_symm_apply (Submodule.Quotient.mk 1), ← map_smul, hb μ hμ, map_zero]
  rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero] at h1

/-- **The kernel of the head representations.** When `<` on the cells is well-founded, the kernel
of the product of the actions of `B` on the heads of the cells with nonzero form is the Jacobson
radical of `B`. -/
theorem ker_headRepPiAlgHom [WellFoundedLT Λ] :
    RingHom.ker d.headRepPiAlgHom = Ring.jacobson B := by
  ext b
  rw [RingHom.mem_ker, d.mem_jacobson_iff_forall_smul_eq_zero]
  refine ⟨fun hb μ hμ x ↦ ?_, fun hb ↦ funext fun μ ↦ LinearMap.ext fun x ↦ hb μ.val μ.property x⟩
  exact (d.headRepPiAlgHom_apply b ⟨μ, hμ⟩ x).symm.trans
    (LinearMap.congr_fun (congr_fun hb ⟨μ, hμ⟩) x)

/-- **The semisimple quotient of a cellular algebra.** Over a field `K`, with finitely many cells,
the quotient of `B` by its Jacobson radical is the product, over the cells `μ` with nonzero form,
of the full endomorphism algebras `End_K(D^μ)` of the heads
`D^μ = d.CellModule μ ⧸ d.cellRadical μ`. -/
noncomputable def quotientJacobsonAlgEquiv [Finite Λ] :
    (B ⧸ Ring.jacobson B) ≃ₐ[K] ∀ μ : {μ : Λ // d.cellForm μ ≠ 0},
      Module.End K (d.CellModule μ.val ⧸ d.cellRadical μ.val) :=
  (Ideal.quotientEquivAlgOfEq K d.ker_headRepPiAlgHom.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective d.headRepPiAlgHom_surjective)

/-- `quotientJacobsonAlgEquiv` sends the class of `b` to the family of its actions on the heads. -/
@[simp]
theorem quotientJacobsonAlgEquiv_mk [Finite Λ] (b : B) :
    d.quotientJacobsonAlgEquiv (Ideal.Quotient.mk (Ring.jacobson B) b) = d.headRepPiAlgHom b := by
  simp [quotientJacobsonAlgEquiv]

open scoped Classical in
/-- With finitely many cells, the dimension of the semisimple quotient `B ⧸ Ring.jacobson B` is the
sum of the squares of the dimensions of the heads `D^μ` of the cells with nonzero form. -/
theorem finrank_quotient_jacobson [Fintype Λ] :
    finrank K (B ⧸ Ring.jacobson B) =
      ∑ μ : {μ : Λ // d.cellForm μ ≠ 0},
        finrank K (d.CellModule μ.val ⧸ d.cellRadical μ.val) ^ 2 := by
  rw [d.quotientJacobsonAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [sq]
    exact Module.finrank_linearMap K K _ _

end TauCeti.CellularBasis
