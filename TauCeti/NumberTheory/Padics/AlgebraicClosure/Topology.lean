/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.FieldTheory.SolvablyClosed
import Mathlib.NumberTheory.Padics.LocalField
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Field.SolvablyClosed
import TauCeti.NumberTheory.LocalField.Prosolvable
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic

/-!
# Continuity of automorphisms of `ℚ_pᵃˡᵍ` and dense subfields of `ℚ_pᵃˡᵍ`

The automorphisms of `ℚ_pᵃˡᵍ = PadicAlgCl p` over `ℚ_p` are continuous, being isometries. An
embedding in `ℚ_pᵃˡᵍ` of a solvably closed field, for instance an algebraically closed field or the
maximal solvable extension of `ℚ`, has dense image: the closure of the image is a solvably closed
field containing `ℚ_p`, and the Galois groups of the finite extensions of `ℚ_p` are solvable.

## Main results

* `PadicAlgCl.denselyNormedField`: the algebraic closure is densely normed.
* `AlgEquiv.continuous_padicAlgCl`: an automorphism of `ℚ_pᵃˡᵍ` over `ℚ_p` is continuous.
* `RingHom.denseRange_padicAlgCl`: an embedding of a solvably closed field in `ℚ_pᵃˡᵍ` has dense
  image.

## References

* J. Neukirch, *Kennzeichnung der endlich-algebraischen Zahlkörper durch die Galoisgruppe der
  maximal auflösbaren Erweiterungen*, J. reine angew. Math. 238 (1969), 135–147, Lemma 5.

## Provenance

`RingHom.denseRange_padicAlgCl` is the counterpart, for any solvably closed field, of
`New.denseRange_emb_padicAlgCl` in leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(`src/Lib/ClassField/Places/DecompositionCompletion.lean`), which descends from grh-lean
(https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

variable {p : ℕ} [Fact p.Prime]

/-- An automorphism of `ℚ_pᵃˡᵍ` over `ℚ_p` is continuous, being an isometry. -/
theorem AlgEquiv.continuous_padicAlgCl (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    Continuous g :=
  (AddMonoidHomClass.isometry_of_norm g (AlgEquiv.norm_apply g)).continuous

/-- A solvably closed subfield stays solvably closed when viewed as an intermediate field. -/
private theorem isSolvablyClosed_toIntermediateField {K L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Subfield L) [TauCeti.IsSolvablyClosed S] (h : ∀ x, algebraMap K L x ∈ S) :
    TauCeti.IsSolvablyClosed (S.toIntermediateField h) := by
  have hmem (x : L) : x ∈ S.toIntermediateField h ↔ x ∈ S := by
    rw [← SetLike.mem_coe, Subfield.coe_toIntermediateField, SetLike.mem_coe]
  let f : S →+* S.toIntermediateField h :=
    S.subtype.codRestrict _ fun x ↦ (hmem x).mpr x.property
  exact .of_ringEquiv (RingEquiv.ofBijective f
    ⟨f.injective, fun y ↦ ⟨⟨y, (hmem y).mp y.property⟩, Subtype.ext rfl⟩⟩)

/-- **An embedding of a solvably closed field in `ℚ_pᵃˡᵍ` has dense image.** In particular this
holds for an algebraically closed field. -/
theorem RingHom.denseRange_padicAlgCl {Ω : Type*} [Field Ω] [TauCeti.IsSolvablyClosed Ω]
    (e : Ω →+* PadicAlgCl p) : DenseRange e := by
  have : TauCeti.IsSolvablyClosed e.fieldRange := .of_ringEquiv e.rangeRestrictFieldEquiv
  have := e.fieldRange.isSolvablyClosed_topologicalClosure
  -- the closure of the image is an intermediate field of `ℚ_pᵃˡᵍ / ℚ_p`, hence everything
  have hS := e.fieldRange.algebraMap_mem_topologicalClosure_padicAlgCl
  have := isSolvablyClosed_toIntermediateField _ hS
  have hC : ⊤ ≤ e.fieldRange.topologicalClosure.toIntermediateField hS :=
    (TauCeti.solvableClosure_eq_top_of_isNonarchimedeanLocalField ℚ_[p] (PadicAlgCl p)).ge.trans
      TauCeti.solvableClosure_le
  intro x
  have hx := hC (IntermediateField.mem_top (x := x))
  rwa [← SetLike.mem_coe, Subfield.coe_toIntermediateField, Subfield.coe_topologicalClosure,
    RingHom.coe_fieldRange] at hx

namespace PadicAlgCl

variable (p)

/-- **`PadicAlgCl p` is densely normed**: as an algebraically closed nontrivially normed field, its
positive norms are dense in `(0, ∞)`. -/
noncomputable instance denselyNormedField : DenselyNormedField (PadicAlgCl p) where
  -- `by` enters a private proof context, keeping `Analysis.Normed.Field.Basic` a private import
  lt_norm_lt _ _ := by exact NormedField.exists_lt_norm_lt_of_isAlgClosed (PadicAlgCl p)

-- Ensure that `DenselyNormedField` induces the existing nontrivially normed field instance on
-- `PadicAlgCl p`.
example :
    (inferInstance : NontriviallyNormedField (PadicAlgCl p)) =
      PadicAlgCl.nontriviallyNormedField p := by
  with_reducible_and_instances rfl

end PadicAlgCl
