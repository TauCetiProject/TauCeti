/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# The algebraic Hodge decomposition of a complex with a Laplacian

Let `M₁ --P--> M₂ --Q--> M₃` be linear maps, with maps `P' : M₂ → M₁` and `Q' : M₃ → M₂` going
back, and let `Δ = P P' + Q' Q` be the Laplacian at `M₂`. This file isolates the linear algebra
behind the Hodge theory of an elliptic complex, where `P'` and `Q'` are formal adjoints of `P` and
`Q`: the analytic input is that every element of `M₂` is `Δ w + h` for some `w` and some harmonic
`h ∈ ker P' ⊓ ker Q`, that the range of `P` meets `ker P'` trivially and that the range of `Q'`
meets `ker Q` trivially.

From the first assumption alone, expanding `Δ w = P (P' w) + Q' (Q w)` gives the Hodge splitting
`M₂ = range P + (ker P' ⊓ ker Q) + range Q'`
(`LinearMap.range_sup_ker_inf_ker_sup_range_eq_top_of_codisjoint`). When moreover `Q ∘ P = 0`,
the summand `Q' (Q w)` of an element killed by `Q` lies in `range Q' ⊓ ker Q`, so it vanishes:
`ker Q = range P ⊔ (ker P' ⊓ ker Q)`
(`LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint`), and inside `ker Q` this sum is direct
(`LinearMap.isCompl_comap_range_comap_ker_inf_ker_of_codisjoint`). Hence the cohomology
`ker Q ⧸ range P` is isomorphic to the space of harmonic elements
(`LinearMap.kerQuotientRangeEquivOfCodisjoint`), and is finite when that space is
(`LinearMap.finite_ker_quotient_range_of_codisjoint`,
`LinearMap.finrank_ker_quotient_range_of_codisjoint`).

## Main results

* `LinearMap.range_sup_ker_inf_ker_sup_range_eq_top_of_codisjoint`: the Hodge splitting.
* `LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint`: closed elements are exact up to harmonic
  ones.
* `LinearMap.kerQuotientRangeEquivOfCodisjoint`: the cohomology `ker Q ⧸ range P` is isomorphic to
  the space of harmonic elements, with `LinearMap.kerQuotientRangeEquivOfCodisjoint_symm_apply`
  and `LinearMap.sub_kerQuotientRangeEquivOfCodisjoint_mk_mem_range`.
* `LinearMap.finite_ker_quotient_range_of_codisjoint`,
  `LinearMap.finrank_ker_quotient_range_of_codisjoint`: finiteness and dimension of the cohomology.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §7, pp. 520–522 (elliptic complexes, their Laplacians and finite cohomology).
-/

public section

namespace LinearMap

variable {R M₁ M₂ M₃ : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃] {P : M₁ →ₗ[R] M₂} {P' : M₂ →ₗ[R] M₁}
  {Q : M₂ →ₗ[R] M₃} {Q' : M₃ →ₗ[R] M₂}

/-- **The Hodge splitting.** If every element of `M₂` is `(P P' + Q' Q) w + h` with
`h ∈ ker P' ⊓ ker Q`, then `M₂ = range P + (ker P' ⊓ ker Q) + range Q'`. -/
theorem range_sup_ker_inf_ker_sup_range_eq_top_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q)) :
    range P ⊔ (ker P' ⊓ ker Q) ⊔ range Q' = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  -- Write `f = Δ w + h` with `h` harmonic and expand `Δ w = P (P' w) + Q' (Q w)`.
  obtain ⟨_, ⟨w, rfl⟩, h, hh, rfl⟩ :=
    Submodule.mem_sup.1 (codisjoint_iff.1 hΔ ▸ Submodule.mem_top (x := f))
  rw [LinearMap.add_apply, add_right_comm]
  exact add_mem (Submodule.mem_sup_left (Submodule.add_mem_sup ⟨_, rfl⟩ hh))
    (Submodule.mem_sup_right ⟨_, rfl⟩)

/-- **Closed elements are exact up to harmonic ones.** If every element of `M₂` is
`(P P' + Q' Q) w + h` with `h ∈ ker P' ⊓ ker Q`, the range of `Q'` meets `ker Q` trivially and
`Q ∘ P = 0`, then `ker Q = range P ⊔ (ker P' ⊓ ker Q)`. -/
theorem ker_eq_range_sup_ker_inf_ker_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0) :
    ker Q = range P ⊔ (ker P' ⊓ ker Q) := by
  refine le_antisymm (fun f hf ↦ ?_) (sup_le (range_le_ker_iff.2 hQP) inf_le_right)
  obtain ⟨_, ⟨w, rfl⟩, h, hh, hwh⟩ :=
    Submodule.mem_sup.1 (codisjoint_iff.1 hΔ ▸ Submodule.mem_top (x := f))
  -- `Q' (Q w) = f - P (P' w) - h` lies in the range of `Q'` and in `ker Q`, so it vanishes.
  have hQw : Q' (Q w) = 0 := by
    refine Submodule.disjoint_def.1 hQ _ ⟨_, rfl⟩ ?_
    have hQPw : Q (P (P' w)) = 0 := by simpa using LinearMap.congr_fun hQP (P' w)
    have hf' : Q f = 0 := mem_ker.1 hf
    rw [← hwh] at hf'
    simpa [mem_ker, hQPw, mem_ker.1 (Submodule.mem_inf.1 hh).2] using hf'
  rw [← hwh, LinearMap.add_apply, comp_apply, comp_apply, hQw, add_zero]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ hh

/-- Under the hypotheses of `LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint`, if moreover
the range of `P` meets `ker P'` trivially, then inside `ker Q` the range of `P` and the harmonic
elements `ker P' ⊓ ker Q` are complementary. -/
theorem isCompl_comap_range_comap_ker_inf_ker_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0) :
    IsCompl ((range P).comap (ker Q).subtype) ((ker P' ⊓ ker Q).comap (ker Q).subtype) := by
  refine Submodule.isCompl_comap_subtype_iff.2
    ⟨hP.mono inf_le_right (inf_le_right.trans inf_le_left), ?_⟩
  rw [inf_eq_right.2 (range_le_ker_iff.2 hQP), inf_eq_right.2 inf_le_right]
  exact (ker_eq_range_sup_ker_inf_ker_of_codisjoint hΔ hQ hQP).le

/-- **The cohomology is represented by harmonic elements.** Under the hypotheses of
`LinearMap.isCompl_comap_range_comap_ker_inf_ker_of_codisjoint`, the cohomology `ker Q ⧸ range P`
is isomorphic to the space `ker P' ⊓ ker Q` of harmonic elements. The inverse sends a harmonic
element to its class (`LinearMap.kerQuotientRangeEquivOfCodisjoint_symm_apply`). -/
noncomputable def kerQuotientRangeEquivOfCodisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0) :
    (ker Q ⧸ (range P).comap (ker Q).subtype) ≃ₗ[R] ↥(ker P' ⊓ ker Q) :=
  (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_comap_range_comap_ker_inf_ker_of_codisjoint hΔ hP hQ hQP)).trans
    (Submodule.comapSubtypeEquivOfLe inf_le_right)

/-- The isomorphism `LinearMap.kerQuotientRangeEquivOfCodisjoint` sends the class of a harmonic
element to itself: its inverse sends `h ∈ ker P' ⊓ ker Q` to the class of `h` in
`ker Q ⧸ range P`. -/
@[simp]
theorem kerQuotientRangeEquivOfCodisjoint_symm_apply
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0)
    (h : ↥(ker P' ⊓ ker Q)) :
    (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP).symm h =
      Submodule.Quotient.mk ⟨h, (Submodule.mem_inf.1 h.property).2⟩ := by
  rw [kerQuotientRangeEquivOfCodisjoint, LinearEquiv.symm_trans_apply,
    Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.comapSubtypeEquivOfLe_symm_apply]

/-- **The harmonic representative of a cohomology class.** The isomorphism
`LinearMap.kerQuotientRangeEquivOfCodisjoint` sends the class of `f ∈ ker Q` to a harmonic element
differing from `f` by an element of the range of `P`. -/
theorem sub_kerQuotientRangeEquivOfCodisjoint_mk_mem_range
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0)
    (f : ker Q) :
    (f : M₂) - (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP (Submodule.Quotient.mk f) : M₂) ∈
      range P := by
  have h := (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP).symm_apply_apply
    (Submodule.Quotient.mk f)
  rw [kerQuotientRangeEquivOfCodisjoint_symm_apply, eq_comm, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub] at h
  exact h

/-- **The cohomology is finite when the harmonic elements are.** Under the hypotheses of
`LinearMap.isCompl_comap_range_comap_ker_inf_ker_of_codisjoint`, if `ker P' ⊓ ker Q` is a finite
module, so is the cohomology `ker Q ⧸ range P`. -/
theorem finite_ker_quotient_range_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0)
    [Module.Finite R ↥(ker P' ⊓ ker Q)] :
    Module.Finite R (ker Q ⧸ (range P).comap (ker Q).subtype) :=
  .equiv (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP).symm

/-- **The dimension of the cohomology.** Under the hypotheses of
`LinearMap.isCompl_comap_range_comap_ker_inf_ker_of_codisjoint`, the cohomology `ker Q ⧸ range P`
has the dimension of the space `ker P' ⊓ ker Q` of harmonic elements. -/
theorem finrank_ker_quotient_range_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0) :
    Module.finrank R (ker Q ⧸ (range P).comap (ker Q).subtype) =
      Module.finrank R ↥(ker P' ⊓ ker Q) :=
  (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP).finrank_eq

end LinearMap
