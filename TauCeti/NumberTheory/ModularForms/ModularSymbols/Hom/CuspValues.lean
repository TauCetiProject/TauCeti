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

`bsymbEquivPi` uses an arbitrary family of representatives, with explicit orbit coverage and
separation hypotheses. The inverse sends the cusp `γ cᵢ` to `ρ(γ) vᵢ`. Thus changing `cᵢ` to
`ηᵢ cᵢ` changes its coordinate by `ρ(ηᵢ)`, as recorded by
`coe_bsymbEval_bsymbEquivPi_symm_of_eq_smul`.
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

/-- The coefficient action identifies cusp invariants with stabilizer fixed points. -/
private def cuspFixedPointsEquivInvariants (x : OnePoint ℚ) :
    letI : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
    letI : MulAction Γ V := MulAction.compHom V ρ
    MulAction.fixedPoints (MulAction.stabilizer Γ x) V ≃
      invariants (ρ.comp (cuspStabilizer Γ x).subtype) := by
  letI : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
  letI : MulAction Γ V := MulAction.compHom V ρ
  exact Equiv.subtypeEquivRight fun v ↦ by
    simp only [MulAction.mem_fixedPoints, mem_invariants, Subtype.forall,
      Subgroup.smul_def, MulAction.compHom_smul_def, MonoidHom.comp_apply,
      Subgroup.coe_subtype, Module.End.smul_def, MulAction.mem_stabilizer_iff,
      mem_cuspStabilizer_iff]

private theorem bsymbEval_eq_evalFixedPoints :
    letI : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
    letI : MulAction Γ V := MulAction.compHom V ρ
    ⇑(bsymbEval ρ c) = (Equiv.piCongrRight fun i ↦ cuspFixedPointsEquivInvariants ρ (c i)) ∘
      MulActionHom.evalFixedPoints c ∘ bsymbEquivMulActionHom ρ := by
  let : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
  let : MulAction Γ V := MulAction.compHom V ρ
  funext ψ i
  apply Subtype.ext
  exact ((MulActionHom.coe_evalFixedPoints c (bsymbEquivMulActionHom ρ ψ) i).trans
    (bsymbEquivMulActionHom_apply ρ ψ (c i))).symm

/-- Values at cusps meeting every orbit determine a boundary symbol. -/
theorem bsymbEval_injective
    (hcover : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = x) :
    Function.Injective (bsymbEval ρ c) := by
  let : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
  let : MulAction Γ V := MulAction.compHom V ρ
  rw [bsymbEval_eq_evalFixedPoints]
  exact (Equiv.piCongrRight fun i ↦ cuspFixedPointsEquivInvariants ρ (c i)).injective.comp
    ((MulActionHom.evalFixedPoints_injective c hcover).comp (bsymbEquivMulActionHom ρ).injective)

/-- Boundary symbols are the product of the cusp-stabilizer invariants, by evaluation at one
representative of every cusp orbit. -/
noncomputable def bsymbEquivPi
    (hcover : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = x)
    (hsep : ∀ (g : Γ) (i j : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = c j → i = j) :
    bsymb ρ ≃ₗ[R] ∀ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype) := by
  letI : MulAction Γ (OnePoint ℚ) := MulAction.compHom _ ((mapGL ℚ).comp Γ.subtype)
  letI : MulAction Γ V := MulAction.compHom V ρ
  let e := (bsymbEquivMulActionHom ρ).trans
    ((MulActionHom.equivPiFixedPoints c hcover hsep).trans
      (Equiv.piCongrRight fun i ↦ cuspFixedPointsEquivInvariants ρ (c i)))
  have heval : ⇑(MulActionHom.equivPiFixedPoints (Y := V) c hcover hsep) =
      MulActionHom.evalFixedPoints c := by
    funext f i
    apply Subtype.ext
    exact (MulActionHom.coe_equivPiFixedPoints_apply c hcover hsep f i).trans
      (MulActionHom.coe_evalFixedPoints c f i).symm
  have he : ⇑e = bsymbEval ρ c := by
    simpa only [e, Equiv.coe_trans, heval, Function.comp_assoc]
      using (bsymbEval_eq_evalFixedPoints ρ c).symm
  exact
    { toFun := bsymbEval ρ c
      invFun := e.symm
      left_inv := fun ψ ↦ by rw [← he]; exact e.symm_apply_apply ψ
      right_inv := fun v ↦ by rw [← he]; exact e.apply_symm_apply v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Every independently prescribed family of cusp-stabilizer invariants extends to a boundary
symbol when the cusps are exactly one representative of each orbit. -/
theorem bsymbEval_surjective
    (hcover : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = x)
    (hsep : ∀ (g : Γ) (i j : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = c j → i = j) :
    Function.Surjective (bsymbEval ρ c) :=
  (bsymbEquivPi ρ c hcover hsep).surjective

variable
  (hcover : ∀ x : OnePoint ℚ, ∃ (g : Γ) (i : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = x)
  (hsep : ∀ (g : Γ) (i j : ι), mapGL ℚ (g : SL(2, ℤ)) • c i = c j → i = j)

@[simp]
theorem coe_bsymbEquivPi_apply (ψ : bsymb ρ) (i : ι) :
    (bsymbEquivPi ρ c hcover hsep ψ i : V) = ψ.val (c i) :=
  (rfl)

/-- The extension of a family of invariants has precisely the prescribed values at the cusps. -/
@[simp]
theorem bsymbEquivPi_symm_apply
    (v : ∀ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (i : ι) :
    ((bsymbEquivPi ρ c hcover hsep).symm v).val (c i) = v i :=
  congrArg Subtype.val (congrFun ((bsymbEquivPi ρ c hcover hsep).apply_symm_apply v) i)

/-- At the translate `γ cᵢ`, the boundary symbol extending `v` takes value `ρ(γ) vᵢ`. -/
theorem bsymbEquivPi_symm_apply_smul
    (v : ∀ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (g : Γ) (i : ι) :
    ((bsymbEquivPi ρ c hcover hsep).symm v).val (mapGL ℚ (g : SL(2, ℤ)) • c i) =
      ρ g (v i) := by
  rw [apply_mapGL_smul ((bsymbEquivPi ρ c hcover hsep).symm v).property,
    bsymbEquivPi_symm_apply]

/-- Replacing each representative `c i` by `η i • c i` transports its coordinate by `ρ(η i)`.
The coordinate spaces themselves depend on the representative through its stabilizer. -/
theorem coe_bsymbEval_bsymbEquivPi_symm_of_eq_smul (c' : ι → OnePoint ℚ)
    (η : ι → Γ) (hη : ∀ i, c' i = mapGL ℚ (η i : SL(2, ℤ)) • c i)
    (v : ∀ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (i : ι) :
    (bsymbEval ρ c' ((bsymbEquivPi ρ c hcover hsep).symm v) i : V) =
      ρ (η i) (v i) := by
  rw [coe_bsymbEval_apply, hη, bsymbEquivPi_symm_apply_smul]

/-- For a finite family of cusp representatives, boundary symbols are the direct sum of the
stabilizer invariants. -/
noncomputable def bsymbEquivDirectSum [Fintype ι] :
    bsymb ρ ≃ₗ[R] ⨁ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype) :=
  (bsymbEquivPi ρ c hcover hsep).trans (DirectSum.linearEquivFunOnFintype R ι _).symm

@[simp]
theorem coe_bsymbEquivDirectSum_apply [Fintype ι] (ψ : bsymb ρ) (i : ι) :
    (bsymbEquivDirectSum ρ c hcover hsep ψ i : V) = ψ.val (c i) := by
  rw [bsymbEquivDirectSum, LinearEquiv.trans_apply]
  have h := congrFun ((DirectSum.linearEquivFunOnFintype R ι _).apply_symm_apply
    (bsymbEquivPi ρ c hcover hsep ψ)) i
  simpa only [DirectSum.linearEquivFunOnFintype_apply, coe_bsymbEquivPi_apply]
    using congrArg Subtype.val h

/-- The inverse direct-sum description recovers the prescribed cusp values. -/
@[simp]
theorem bsymbEquivDirectSum_symm_apply [Fintype ι]
    (v : ⨁ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (i : ι) :
    ((bsymbEquivDirectSum ρ c hcover hsep).symm v).val (c i) = v i := by
  simp only [bsymbEquivDirectSum, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, bsymbEquivPi_symm_apply,
    DirectSum.linearEquivFunOnFintype_apply]

/-- The boundary symbol specified by a direct sum of invariants transports each cusp value by
its coefficient action. -/
theorem bsymbEquivDirectSum_symm_apply_smul [Fintype ι]
    (v : ⨁ i, invariants (ρ.comp (cuspStabilizer Γ (c i)).subtype)) (g : Γ) (i : ι) :
    ((bsymbEquivDirectSum ρ c hcover hsep).symm v).val (mapGL ℚ (g : SL(2, ℤ)) • c i) =
      ρ g (v i) := by
  simp only [bsymbEquivDirectSum, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, bsymbEquivPi_symm_apply_smul,
    DirectSum.linearEquivFunOnFintype_apply]

end TauCeti.ModularSymbol
