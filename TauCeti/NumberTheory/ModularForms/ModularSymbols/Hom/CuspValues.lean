/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Cohomology
public import TauCeti.GroupTheory.GroupAction.Hom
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
`coe_bsymbEval_bsymbEvalEquiv_symm_of_eq_smul`.
No finite-index or torsion-invertibility assumption is needed for the product description.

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

section EquivariantMaps

/-- Boundary symbols are equivariant maps for the cusp action and the coefficient action. -/
def bsymbEquivMulActionHom :
    letI : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
    letI : MulAction Γ V := MulAction.compHom V ρ
    bsymb ρ ≃ (OnePoint ℚ →[Γ] V) := by
  letI : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
  letI : MulAction Γ V := MulAction.compHom V ρ
  exact
    { toFun := fun ψ ↦ ⟨ψ.val, fun g x ↦ by
        simpa only [MulAction.compHom_smul_def, MonoidHom.comp_apply, Subgroup.coe_subtype,
          Module.End.smul_def, id_eq] using apply_mapGL_smul ψ.property g x⟩
      invFun := fun f ↦ ⟨f, mem_bsymb_iff.mpr fun g x ↦ by
        simpa only [MulAction.compHom_smul_def, MonoidHom.comp_apply, Subgroup.coe_subtype,
          Module.End.smul_def, id_eq] using map_smul f g x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem bsymbEquivMulActionHom_apply (ψ : bsymb ρ) (x : OnePoint ℚ) :
    bsymbEquivMulActionHom ρ ψ x = ψ.val x :=
  (rfl)

/-- Values at cusps meeting every orbit determine a boundary symbol. -/
theorem bsymbEval_injective
    (hcover : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = x) :
    Function.Injective (bsymbEval ρ c) := by
  let : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
  let : MulAction Γ V := MulAction.compHom V ρ
  have hcover' : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), g • c i = x := by
    simpa only [MulAction.compHom_smul_def, MonoidHom.comp_apply, Subgroup.coe_subtype]
      using hcover
  intro ψ χ h
  apply (bsymbEquivMulActionHom ρ).injective
  apply MulActionHom.evalFixedPoints_injective c hcover'
  funext i
  apply Subtype.ext
  simpa only [MulActionHom.coe_evalFixedPoints, bsymbEquivMulActionHom_apply,
    coe_bsymbEval_apply] using congrArg Subtype.val (congrFun h i)

/-- Every independently prescribed family of cusp-stabilizer invariants extends to a boundary
symbol when the cusps are exactly one representative of each orbit. -/
theorem bsymbEval_surjective
    (hcover : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = x)
    (hsep : ∀ (g : Γ) (i j : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = c j → i = j) :
    Function.Surjective (bsymbEval ρ c) := by
  let : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
  let : MulAction Γ V := MulAction.compHom V ρ
  have hcover' : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), g • c i = x := by
    simpa only [MulAction.compHom_smul_def, MonoidHom.comp_apply, Subgroup.coe_subtype]
      using hcover
  have hsep' : ∀ (g : Γ) (i j : ι), g • c i = c j → i = j := by
    simpa only [MulAction.compHom_smul_def, MonoidHom.comp_apply, Subgroup.coe_subtype]
      using hsep
  intro v
  have hv (i : ι) : (v i : V) ∈ MulAction.fixedPoints (MulAction.stabilizer Γ (c i)) V := by
    intro g
    have hg : g.val ∈ cuspStabilizer Γ (c i) := by
      simpa only [mem_cuspStabilizer_iff, MulAction.mem_stabilizer_iff,
        MulAction.compHom_smul_def, MonoidHom.comp_apply, Subgroup.coe_subtype]
        using g.property
    simpa only [Subgroup.smul_def, MulAction.compHom_smul_def, MonoidHom.comp_apply,
      Subgroup.coe_subtype, Module.End.smul_def, id_eq] using (v i).property ⟨g.val, hg⟩
  obtain ⟨f, hf⟩ := MulActionHom.evalFixedPoints_surjective (G := Γ) (Y := V) c
    hcover' hsep' (fun i ↦ ⟨v i, hv i⟩)
  obtain ⟨ψ, rfl⟩ := (bsymbEquivMulActionHom ρ).surjective f
  refine ⟨ψ, ?_⟩
  funext i
  apply Subtype.ext
  simpa only [coe_bsymbEval_apply, MulActionHom.coe_evalFixedPoints,
    bsymbEquivMulActionHom_apply] using congrArg (fun w ↦ (w i : V)) hf

end EquivariantMaps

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
theorem coe_bsymbEval_bsymbEvalEquiv_symm_of_eq_smul (c' : ι → OnePoint ℚ)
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
theorem coe_bsymbEquivDirectSum_apply [Fintype ι] (ψ : bsymb ρ) (i : ι) :
    (bsymbEquivDirectSum ρ c hcover hsep ψ i : V) = ψ.val (c i) := by
  have h := (DirectSum.linearEquivFunOnFintype R ι
    (fun i ↦ invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype))).apply_symm_apply
    (bsymbEvalEquiv ρ c hcover hsep ψ)
  simpa only [DirectSum.linearEquivFunOnFintype_apply, bsymbEquivDirectSum,
    LinearEquiv.trans_apply, coe_bsymbEvalEquiv_apply] using congrArg (fun w ↦ (w i : V)) h

/-- The inverse direct-sum description recovers the prescribed cusp values. -/
@[simp]
theorem bsymbEquivDirectSum_symm_apply [Fintype ι]
    (v : ⨁ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (i : ι) :
    ((bsymbEquivDirectSum ρ c hcover hsep).symm v).val (c i) = v i := by
  simpa only [coe_bsymbEquivDirectSum_apply] using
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
