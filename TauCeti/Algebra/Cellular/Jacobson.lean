/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Simple
import TauCeti.RingTheory.Ideal.Primitive
import TauCeti.RingTheory.Semisimple.Burnside
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# The semisimple quotient of a cellular algebra

Let `B` be a `K`-algebra over a field `K` with a cellular basis `d` on a finite preordered set of
cells `Λ`. Graham and Lehrer show that the quotients `L(μ) = d.CellModule μ ⧸ d.cellRadical μ` of
the cell modules by the radicals of their forms, for the cells `μ` with `d.cellForm μ ≠ 0`, are the
simple `B`-modules, pairwise non-isomorphic, each with endomorphism algebra `K`, and every simple
`B`-module is one of them (`TauCeti/Algebra/Cellular/Simple.lean`). This file assembles them into
the Wedderburn decomposition of the semisimple quotient of `B`:

`B ⧸ J(B) ≃ₐ[K] ∏_(μ, d.cellForm μ ≠ 0) End_K(L(μ))`,

where `J(B)` is the Jacobson radical. The map is the action of `B` on the simple heads
(`TauCeti.CellularBasis.cellModuleQuotientPiAlgHom`). It is onto by Jacobson density, since every
`B`-linear endomorphism of `L(μ)` is a scalar and the `L(μ)` are pairwise non-isomorphic; its kernel
is the Jacobson radical, since an element acting by zero on every `L(μ)` acts by zero on every
simple `B`-module. No hypothesis on `K` or on the Gram determinants is needed, so this describes
the semisimple quotient exactly where `B` itself is not semisimple, without passing through any
generic matrix units. For Murphy's cellular basis of the type-A Hecke algebra `H_n(q)`, the factors
are indexed by the partitions `p` of `n` whose Specht module heads `D^p` are nonzero, a proper
subset of the partitions exactly when `[1]_Q [2]_Q ⋯ [n]_Q = 0` with `Q = q²`.

## Main definitions

* `TauCeti.CellularBasis.cellModuleQuotientPiAlgHom`: the action of `B` on the simple heads,
  `B →ₐ[K] ∏_(μ, d.cellForm μ ≠ 0) End_K(L(μ))`.
* `TauCeti.CellularBasis.quotientJacobsonAlgEquiv`: the induced isomorphism
  `B ⧸ Ring.jacobson B ≃ₐ[K] ∏_(μ, d.cellForm μ ≠ 0) End_K(L(μ))`.

## Main results

* `TauCeti.CellularBasis.jacobson_cellModule`: for a cell with nonzero form, the Jacobson radical
  of the cell module is the radical of its form, so `L(μ)` is the head of the cell module.
* `TauCeti.CellularBasis.jacobson_smul_top_le_cellRadical`: the Jacobson radical of `B` carries
  every cell module into its cell radical.
* `TauCeti.CellularBasis.ker_cellModuleQuotientPiAlgHom`: the kernel of the action on the simple
  heads is the Jacobson radical.
* `TauCeti.CellularBasis.mem_jacobson_iff_forall_smul_eq_zero`: an element lies in the Jacobson
  radical exactly when it acts by zero on every simple head.
* `TauCeti.CellularBasis.lsmul_cellModule_quotient_surjective`: `B` maps onto `End_K(L(μ))` for
  every cell with nonzero form.
* `TauCeti.CellularBasis.cellModuleQuotientPiAlgHom_surjective`: the action on the simple heads is
  surjective.
* `TauCeti.CellularBasis.finrank_quotient_jacobson`: `dim_K (B ⧸ J(B))` is the sum of the squares
  of the dimensions of the simple heads.

## References

* J. J. Graham and G. I. Lehrer, *Cellular algebras*, Invent. Math. 123 (1996), 1–34, §3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*, University Lecture
  Series 15, AMS (1999), Chapter 2.
-/

public section

open Module

namespace TauCeti.CellularBasis

variable {K B Λ : Type*} [Field K] [Ring B] [Algebra K B] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
  (d : CellularBasis K B M)

/-- The action of a cellular `K`-algebra `B` on its simple heads
`L(μ) = d.CellModule μ ⧸ d.cellRadical μ`, one for each cell `μ` with `d.cellForm μ ≠ 0`. -/
noncomputable def cellModuleQuotientPiAlgHom :
    B →ₐ[K] ∀ μ : {μ : Λ // d.cellForm μ ≠ 0},
      Module.End K (d.CellModule μ.val ⧸ d.cellRadical μ.val) :=
  AlgHom.pi fun μ ↦ Algebra.lsmul K K (d.CellModule μ.val ⧸ d.cellRadical μ.val)

/-- Each component of `cellModuleQuotientPiAlgHom` is the action on that head. -/
@[simp]
theorem cellModuleQuotientPiAlgHom_apply (a : B) (μ : {μ : Λ // d.cellForm μ ≠ 0})
    (x : d.CellModule μ.val ⧸ d.cellRadical μ.val) :
    d.cellModuleQuotientPiAlgHom a μ x = a • x :=
  (rfl)

/-- **The radical of a cell module with nonzero form is the radical of its form.** The cell radical
`d.cellRadical μ` is the unique maximal submodule of `d.CellModule μ`, so it is the Jacobson
radical of the cell module, and `d.CellModule μ ⧸ d.cellRadical μ` is its head. -/
theorem jacobson_cellModule {μ : Λ} (h : d.cellForm μ ≠ 0) :
    Module.jacobson B (d.CellModule μ) = d.cellRadical μ := by
  refine le_antisymm (sInf_le (d.isCoatom_cellRadical μ h)) (le_sInf fun N hN ↦ ?_)
  -- Every maximal submodule lies in the cell radical, which is proper, so they are equal.
  rcases (d.le_cellRadical_of_ne_top μ N hN.1).eq_or_lt with heq | hlt
  · exact heq.ge
  · exact absurd (hN.2 _ hlt) (d.isCoatom_cellRadical μ h).1

/-- The Jacobson radical of a cellular algebra carries every cell module into its cell radical. -/
theorem jacobson_smul_top_le_cellRadical (μ : Λ) :
    Ring.jacobson B • (⊤ : Submodule B (d.CellModule μ)) ≤ d.cellRadical μ := by
  by_cases h : d.cellForm μ = 0
  · rw [(d.cellRadical_eq_top_iff μ).mpr h]
    exact le_top
  · exact (Ring.jacobson_smul_top_le B _).trans (d.jacobson_cellModule h).le

/-- An element of a cellular algebra lies in the kernel of the action on the simple heads exactly
when it acts by zero on every simple head. -/
theorem cellModuleQuotientPiAlgHom_eq_zero_iff {a : B} :
    d.cellModuleQuotientPiAlgHom a = 0 ↔
      ∀ μ : Λ, d.cellForm μ ≠ 0 → ∀ x : d.CellModule μ ⧸ d.cellRadical μ, a • x = 0 := by
  refine ⟨fun h μ hμ x ↦ ?_, fun h ↦ ?_⟩
  · exact LinearMap.congr_fun (congr_fun h ⟨μ, hμ⟩) x
  · ext μ x
    exact h μ.val μ.property x

/-- **The kernel of the action on the simple heads is the Jacobson radical.** For a cellular
`K`-algebra with well-founded cell order, an element acts by zero on every simple head
`d.CellModule μ ⧸ d.cellRadical μ` exactly when it lies in `Ring.jacobson B`. -/
theorem ker_cellModuleQuotientPiAlgHom [WellFoundedLT Λ] :
    RingHom.ker (RingHomClass.toRingHom d.cellModuleQuotientPiAlgHom) = Ring.jacobson B := by
  ext a
  rw [RingHom.mem_ker, RingHom.coe_coe, cellModuleQuotientPiAlgHom_eq_zero_iff]
  refine ⟨fun h ↦ (TauCeti.Ring.mem_jacobson_iff_forall_mem_isPrimitive B).mpr fun I hI ↦ ?_,
    fun ha μ hμ x ↦ ?_⟩
  · -- A primitive ideal is the annihilator of a simple module, which is one of the heads.
    obtain ⟨S, _, _, _, rfl⟩ := hI.exists_annihilator
    obtain ⟨μ, hμ, ⟨e⟩⟩ := d.exists_cellForm_ne_zero_and_nonempty_linearEquiv S
    refine Module.mem_annihilator.mpr fun s ↦ ?_
    rw [← e.apply_symm_apply s, ← map_smul, h μ hμ, map_zero]
  · have : IsSimpleModule B (d.CellModule μ ⧸ d.cellRadical μ) :=
      (d.isSimpleModule_cellModule_quotient_iff μ).mpr hμ
    exact Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator B _ ha) x

/-- **The Jacobson radical of a cellular algebra.** When `<` on the cells is well-founded (in
particular when there are finitely many cells), an element of `B` lies in the Jacobson radical
exactly when it acts by zero on the head `D^μ = d.CellModule μ ⧸ d.cellRadical μ` of every cell `μ`
with nonzero form. -/
theorem mem_jacobson_iff_forall_smul_eq_zero [WellFoundedLT Λ] {b : B} :
    b ∈ Ring.jacobson B ↔
      ∀ μ, d.cellForm μ ≠ 0 → ∀ x : d.CellModule μ ⧸ d.cellRadical μ, b • x = 0 := by
  rw [← d.ker_cellModuleQuotientPiAlgHom, RingHom.mem_ker, RingHom.coe_coe,
    cellModuleQuotientPiAlgHom_eq_zero_iff]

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

/-- **The simple heads of a cellular algebra are absolutely simple and pairwise non-isomorphic, so
the action on them is surjective.** For a cellular `K`-algebra with finitely many cells, every
family of `K`-linear endomorphisms of the simple heads `d.CellModule μ ⧸ d.cellRadical μ` is the
action of one element of `B`. -/
theorem cellModuleQuotientPiAlgHom_surjective [Finite Λ] :
    Function.Surjective d.cellModuleQuotientPiAlgHom := by
  have hsimple (μ : {μ : Λ // d.cellForm μ ≠ 0}) :
      IsSimpleModule B (d.CellModule μ.val ⧸ d.cellRadical μ.val) :=
    (d.isSimpleModule_cellModule_quotient_iff μ.val).mpr μ.property
  intro f
  obtain ⟨a, ha⟩ := IsSemisimpleModule.exists_forall_lsmul_eq_of_surjective
    (A := B) (T := fun μ : {μ : Λ // d.cellForm μ ≠ 0} ↦ d.CellModule μ.val ⧸ d.cellRadical μ.val)
    (fun μ ν hne ↦
      d.isEmpty_cellModule_quotient_linearEquiv_of_ne μ.property (Subtype.coe_ne_coe.mpr hne))
    (fun μ ↦ d.lsmul_cellModule_quotient_surjective μ.property) f
  exact ⟨a, funext ha⟩

/-- **The semisimple quotient of a cellular algebra.** For a cellular `K`-algebra `B` with finitely
many cells, the action on the simple heads induces an isomorphism from `B ⧸ J(B)` onto the product
of the full endomorphism algebras `End_K(d.CellModule μ ⧸ d.cellRadical μ)`, one for each cell `μ`
with `d.cellForm μ ≠ 0`. -/
noncomputable def quotientJacobsonAlgEquiv [Finite Λ] :
    (B ⧸ Ring.jacobson B) ≃ₐ[K] ∀ μ : {μ : Λ // d.cellForm μ ≠ 0},
      Module.End K (d.CellModule μ.val ⧸ d.cellRadical μ.val) :=
  (Ideal.quotientEquivAlgOfEq K d.ker_cellModuleQuotientPiAlgHom.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective d.cellModuleQuotientPiAlgHom_surjective)

/-- `quotientJacobsonAlgEquiv` sends the class of `a` to the action of `a` on the simple heads. -/
@[simp]
theorem quotientJacobsonAlgEquiv_mk [Finite Λ] (a : B) :
    d.quotientJacobsonAlgEquiv (Ideal.Quotient.mk _ a) = d.cellModuleQuotientPiAlgHom a := by
  simp [quotientJacobsonAlgEquiv]

/-- `quotientJacobsonAlgEquiv` composed with the quotient map is `cellModuleQuotientPiAlgHom`. -/
theorem quotientJacobsonAlgEquiv_comp_mkₐ [Finite Λ] :
    (d.quotientJacobsonAlgEquiv : (B ⧸ Ring.jacobson B) →ₐ[K] _).comp
      (Ideal.Quotient.mkₐ K (Ring.jacobson B)) = d.cellModuleQuotientPiAlgHom :=
  AlgHom.ext d.quotientJacobsonAlgEquiv_mk

/-- `quotientJacobsonAlgEquiv.symm` sends the action of `a` on the simple heads to the class of
`a`. -/
@[simp]
theorem quotientJacobsonAlgEquiv_symm_cellModuleQuotientPiAlgHom [Finite Λ] (a : B) :
    d.quotientJacobsonAlgEquiv.symm (d.cellModuleQuotientPiAlgHom a) = Ideal.Quotient.mk _ a := by
  rw [AlgEquiv.symm_apply_eq, quotientJacobsonAlgEquiv_mk]

/-- **The dimension of the semisimple quotient.** For a cellular `K`-algebra with finitely many
cells, `dim_K (B ⧸ J(B))` is the sum of the squares of the dimensions of the simple heads
`d.CellModule μ ⧸ d.cellRadical μ`, over the cells `μ` with `d.cellForm μ ≠ 0`. -/
theorem finrank_quotient_jacobson [Fintype Λ] [DecidablePred fun μ : Λ ↦ d.cellForm μ ≠ 0] :
    finrank K (B ⧸ Ring.jacobson B) =
      ∑ μ : {μ : Λ // d.cellForm μ ≠ 0},
        finrank K (d.CellModule μ.val ⧸ d.cellRadical μ.val) ^ 2 := by
  rw [d.quotientJacobsonAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_linearMap, sq]

end TauCeti.CellularBasis
