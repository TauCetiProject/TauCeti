/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Cohomology
public import TauCeti.GroupTheory.GroupAction.Orbit.Equivariant
public import Mathlib.Algebra.DirectSum.Module

/-!
# Boundary symbols as stabilizer invariants

A boundary symbol is a coefficient-valued equivariant function on the cusps. Evaluation at one
representative of each cusp orbit identifies its module with the product of the invariants of
the cusp stabilizers. For finitely many cusp orbits this is also a direct sum. This describes the
boundary term in the exact sequence relating modular symbols to parabolic cohomology.

`bsymbEvalEquiv` uses an arbitrary family of representatives, with explicit orbit coverage and
separation hypotheses. The inverse sends the cusp `γ cᵢ` to `ρ(γ) vᵢ`. Thus changing `cᵢ` to
`ηᵢ cᵢ` changes its coordinate by `ρ(ηᵢ)`, as recorded by
`bsymbEval_change_representatives`. No finite-index or torsion-invertibility assumption is
needed for the product description.

## References

* G. Wiese, *Computational arithmetic of modular forms*, arXiv:1809.04645v1,
  Lemma 4.13 and Proposition 4.14, pp. 49–50.
* R. Pollack and G. Stevens, *Overconvergent modular symbols and p-adic L-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) 44 (2011), 1–42, §2.1.
-/

public section

open Matrix.SpecialLinearGroup Representation
open scoped MatrixGroups DirectSum

namespace TauCeti.ModularSymbol

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {Γ : Subgroup SL(2, ℤ)} (ρ : Representation R Γ V) (c : ι → OnePoint ℚ)

/-- Evaluate a boundary symbol at chosen cusps. Its value at `c i` is invariant under the cusp
stabilizer `Γ_(c i)`. -/
def bsymbEval : bsymb ρ →ₗ[R] ∀ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype) where
  toFun ψ i := ⟨ψ.val (c i), fun g ↦ by
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [← apply_mapGL_smul ψ.property g.val (c i), mem_cuspStabilizer_iff.mp g.property]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_bsymbEval_apply (ψ : bsymb ρ) (i : ι) :
    (bsymbEval ρ c ψ i : V) = ψ.val (c i) :=
  (rfl)

/-- Values at cusps meeting every orbit determine a boundary symbol. -/
theorem bsymbEval_injective
    (hcover : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = x) :
    Function.Injective (bsymbEval ρ c) := by
  intro ψ χ h
  apply Subtype.ext
  funext x
  obtain ⟨g, i, rfl⟩ := hcover x
  rw [apply_mapGL_smul ψ.property, apply_mapGL_smul χ.property]
  exact congrArg (ρ g) (congrArg Subtype.val (congrFun h i))

/-- Every independently prescribed family of cusp-stabilizer invariants extends to a boundary
symbol when the cusps are exactly one representative of each orbit. -/
theorem bsymbEval_surjective
    (hcover : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = x)
    (hsep : ∀ (g : Γ) (i j : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = c j → i = j) :
    Function.Surjective (bsymbEval ρ c) := by
  let : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
  let : MulAction Γ V := MulAction.compHom V ρ
  intro v
  have hv (i : ι) : (v i : V) ∈ MulAction.fixedPoints (MulAction.stabilizer Γ (c i)) V := by
    intro g
    exact (v i).property ⟨g.val, mem_cuspStabilizer_iff.mpr g.property⟩
  obtain ⟨f, hf⟩ := MulActionHom.evalFixedPoints_surjective (G := Γ) (Y := V) c
    hcover hsep (fun i ↦ ⟨v i, hv i⟩)
  refine ⟨⟨f, mem_bsymb_iff.mpr (fun g x ↦ f.map_smul' g x)⟩, ?_⟩
  funext i
  apply Subtype.ext
  simpa only [coe_bsymbEval_apply, MulActionHom.coe_evalFixedPoints] using
    congrArg (fun w ↦ (w i : V)) hf

/-- Boundary symbols are the product of the cusp-stabilizer invariants, by evaluation at one
representative of every cusp orbit. -/
noncomputable def bsymbEvalEquiv
    (hcover : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = x)
    (hsep : ∀ (g : Γ) (i j : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = c j → i = j) :
    bsymb ρ ≃ₗ[R] ∀ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype) :=
  LinearEquiv.ofBijective (bsymbEval ρ c)
    ⟨bsymbEval_injective ρ c hcover, bsymbEval_surjective ρ c hcover hsep⟩

variable
  (hcover : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = x)
  (hsep : ∀ (g : Γ) (i j : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = c j → i = j)

@[simp]
theorem coe_bsymbEvalEquiv_apply (ψ : bsymb ρ) (i : ι) :
    (bsymbEvalEquiv ρ c hcover hsep ψ i : V) = ψ.val (c i) :=
  (rfl)

/-- The extension of a family of invariants has precisely the prescribed values at the cusps. -/
@[simp]
theorem bsymbEvalEquiv_symm_apply
    (v : ∀ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (i : ι) :
    ((bsymbEvalEquiv ρ c hcover hsep).symm v).val (c i) = v i :=
  congrArg Subtype.val (congrFun ((bsymbEvalEquiv ρ c hcover hsep).apply_symm_apply v) i)

/-- At the translate `γ cᵢ`, the boundary symbol extending `v` takes value `ρ(γ) vᵢ`. -/
theorem bsymbEvalEquiv_symm_apply_smul
    (v : ∀ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (g : Γ) (i : ι) :
    ((bsymbEvalEquiv ρ c hcover hsep).symm v).val (mapGL ℚ (g : SL(2, ℤ)) • c i) =
      ρ g (v i) := by
  rw [apply_mapGL_smul ((bsymbEvalEquiv ρ c hcover hsep).symm v).property,
    bsymbEvalEquiv_symm_apply]

/-- Replacing each representative `c i` by `η i • c i` transports its coordinate by `ρ(η i)`.
The coordinate spaces themselves depend on the representative through its stabilizer. -/
theorem bsymbEval_change_representatives (c' : ι → OnePoint ℚ)
    (η : ι → Γ) (hη : ∀ i, c' i = mapGL ℚ (η i : SL(2, ℤ)) • c i)
    (v : ∀ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (i : ι) :
    (bsymbEval ρ c' ((bsymbEvalEquiv ρ c hcover hsep).symm v) i : V) =
      ρ (η i) (v i) := by
  rw [coe_bsymbEval_apply, hη, bsymbEvalEquiv_symm_apply_smul]

/-- For a finite family of cusp representatives, boundary symbols are the direct sum of the
stabilizer invariants. -/
noncomputable def bsymbEquivDirectSum [Fintype ι] :
    bsymb ρ ≃ₗ[R] ⨁ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype) :=
  (bsymbEvalEquiv ρ c hcover hsep).trans (DirectSum.linearEquivFunOnFintype R ι _).symm

@[simp]
theorem bsymbEquivDirectSum_apply [Fintype ι] (ψ : bsymb ρ) (i : ι) :
    (bsymbEquivDirectSum ρ c hcover hsep ψ i : V) = ψ.val (c i) :=
  (rfl)

/-- The inverse direct-sum description recovers the prescribed cusp values. -/
@[simp]
theorem bsymbEquivDirectSum_symm_apply [Fintype ι]
    (v : ⨁ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (i : ι) :
    ((bsymbEquivDirectSum ρ c hcover hsep).symm v).val (c i) = v i := by
  simpa only [bsymbEquivDirectSum_apply] using
    congrArg (fun w ↦ (w i : V)) ((bsymbEquivDirectSum ρ c hcover hsep).apply_symm_apply v)

/-- The boundary symbol specified by a direct sum of invariants transports each cusp value by
its coefficient action. -/
theorem bsymbEquivDirectSum_symm_apply_smul [Fintype ι]
    (v : ⨁ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (g : Γ) (i : ι) :
    ((bsymbEquivDirectSum ρ c hcover hsep).symm v).val (mapGL ℚ (g : SL(2, ℤ)) • c i) =
      ρ g (v i) := by
  rw [apply_mapGL_smul ((bsymbEquivDirectSum ρ c hcover hsep).symm v).property,
    bsymbEquivDirectSum_symm_apply]

end TauCeti.ModularSymbol
