/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.VertexOperator
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Fields on quotient modules

A field whose modes preserve a submodule descends to its canonical linear quotient.
Lower truncation follows from the ambient field on a representative of each class.
Mutually local fields descend to mutually local fields of the same order.
This is the field construction used by quotient weak modules, following Popov and
Rastelli's Lean_VOA `YMquotCoeff` and `YMquot` in
`VOA/Modules/ZhuVermaAnArchVModQuot.lean` at revision
faedf8eb9e3fe275d3ac09e645aac694e496e965.
-/

public section
noncomputable section

open scoped VertexOperator

namespace VertexOperator

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {p : Submodule R M}

/-- A field descends to the quotient by a submodule stable under each of its modes. -/
def quotient (A : VertexOperator R M) (hA : ∀ n : ℤ, ∀ x ∈ p, (A[[n]]) x ∈ p) :
    VertexOperator R (M ⧸ p) :=
  of_coeff (fun k ↦ p.mapQ p (A[[-k - 1]]) (hA (-k - 1))) fun q ↦ by
    obtain ⟨x, rfl⟩ := p.mkQ_surjective q
    obtain ⟨K, hK⟩ := A.exists_forall_ncoeff_apply_eq_zero x
    refine ⟨-(K : ℤ), fun k hk ↦ ?_⟩
    by_contra h
    have hn : (K : ℤ) ≤ -k - 1 := by omega
    exact hk (by simp [Submodule.mkQ_apply, Submodule.mapQ_apply, hK _ hn])

/-- A quotient field acts on a projected vector by projecting the ambient mode action. -/
@[simp]
theorem ncoeff_quotient_mk_apply (A : VertexOperator R M)
    (hA : ∀ n : ℤ, ∀ x ∈ p, (A[[n]]) x ∈ p) (n : ℤ) (x : M) :
    ((A.quotient hA)[[n]]) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((A[[n]]) x) := by
  rw [quotient, ncoeff_of_coeff]
  have hi : -(-n - 1) - 1 = n := by omega
  simp only [hi, Submodule.mapQ_apply]

/-- Fields that are mutually local of order `N` descend to quotient fields that are mutually local
of order `N`. -/
theorem IsLocalOfOrder.quotient {A B : VertexOperator R M} {N : ℕ} (h : A.IsLocalOfOrder B N)
    (hA : ∀ n : ℤ, ∀ x ∈ p, (A[[n]]) x ∈ p) (hB : ∀ n : ℤ, ∀ x ∈ p, (B[[n]]) x ∈ p) :
    (A.quotient hA).IsLocalOfOrder (B.quotient hB) N := by
  refine isLocalOfOrder_iff.2 fun m n ↦ p.quot_hom_ext _ _ fun x ↦ ?_
  have h := congrArg p.mkQ (LinearMap.congr_fun (isLocalOfOrder_iff.1 h m n) x)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.zero_apply, map_sum, map_nsmul, map_zsmul, map_sub, map_zero] at h
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, Submodule.mkQ_apply,
    ncoeff_quotient_mk_apply] using h

end VertexOperator
