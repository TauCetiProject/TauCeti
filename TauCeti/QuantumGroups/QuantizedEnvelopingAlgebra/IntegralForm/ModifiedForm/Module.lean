/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ModifiedForm.Basic
public import TauCeti.RingTheory.Idempotented.LeftAction
import TauCeti.RingTheory.Idempotents.LocalUnits

/-!
# Modules over the modified form

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra, `U_R` the specialization of Lusztig's integral form
and `H = ⨁_μ U_R 1_μ` its modified form. This file proves that a `U_R`-module with a weight grading
is the same as a nondegenerate `H`-module, that is, one in which every element is fixed by a finite
sum of the `1_μ`. As in `TauCeti.IsNondegenerate`, an `H`-module is a module over the unitization
`R ⊕ H`.

In one direction, `H` acts by `(u 1_μ) m = u m_μ`. In the other, `u ∈ U_R` acts on `n` as `u e ∈ H`
for any `e ∈ H` with `e n = n`, and the elements of degree `μ` are those fixed by `1_μ`. The two
constructions are inverse to each other. The homomorphisms are the same too: an additive map is
`U_R`-linear exactly when it commutes with the action of `H`, and then it preserves the degrees.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.module`: the `H`-module of a weight grading.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.weightGrading`: the grading of a nondegenerate
  `H`-module. The action of `U_R` is `TauCeti.IsNondegenerate.moduleOfLeftAction`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.isNondegenerate`: the `H`-module of a weight
  grading is nondegenerate.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.isWeightGrading_weightGrading`: the grading of a
  nondegenerate `H`-module is a weight grading.
* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.moduleOfLeftAction_module`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.weightGrading_module`: from a weight grading
  to an `H`-module and back gives the same `U_R`-module and the same grading.
* `TauCeti.QuantizedEnvelopingAlgebra.ModifiedForm.module_weightGrading`: from a nondegenerate
  `H`-module to a weight grading and back gives the same `H`-module.
* `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.map_smul_iff_map_act`: the comparison of the
  homomorphisms.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §23.1.4.
-/

public section

open DirectSum LaurentPolynomial
open scoped Pointwise

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-! ### From weight gradings to nondegenerate modules -/

namespace IsWeightGrading

variable {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M] {G : InternalGrading R M X}

/-- The action of the modified form on a module with a weight grading, as a homomorphism of
nonunital algebras. -/
noncomputable def actAlgHom (hG : IsWeightGrading D G) :
    ModifiedForm D R →ₙₐ[R] Module.End R M where
  toFun x :=
    { toFun := fun m => hG.act m x
      map_add' := fun m m' => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun r m => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  map_smul' r x := LinearMap.ext fun m => LinearMap.map_smul_of_tower (hG.act m) r x
  map_zero' := LinearMap.ext fun m => map_zero (hG.act m)
  map_add' x y := LinearMap.ext fun m => map_add (hG.act m) x y
  map_mul' x y := LinearMap.ext fun m => hG.act_mul m x y

@[simp]
theorem actAlgHom_apply (hG : IsWeightGrading D G) (x : ModifiedForm D R) (m : M) :
    hG.actAlgHom x m = hG.act m x := (rfl)

/-- The module over the modified form attached to a weight grading. -/
@[implicit_reducible]
noncomputable def module (hG : IsWeightGrading D G) : Module (Unitization R (ModifiedForm D R)) M :=
  Module.compHom M (Unitization.lift hG.actAlgHom).toRingHom

/-- `r + x` acts by `r m + x m`. -/
theorem module_smul (hG : IsWeightGrading D G) (z : Unitization R (ModifiedForm D R)) (m : M) :
    letI := hG.module
    z • m = z.fst • m + hG.act m z.snd := by
  -- the action of `Module.compHom` is by definition that of the image of `z`
  change Unitization.lift hG.actAlgHom z m = _
  rw [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, LinearMap.add_apply,
    Module.algebraMap_end_apply, actAlgHom_apply]

/-- `x ∈ H` acts by the action of the modified form. -/
theorem module_inr_smul (hG : IsWeightGrading D G) (x : ModifiedForm D R) (m : M) :
    letI := hG.module
    (x : Unitization R (ModifiedForm D R)) • m = hG.act m x := by
  rw [module_smul, Unitization.fst_inr, Unitization.snd_inr, zero_smul, zero_add]

/-- The action of `R` on `M` is the one through the unitization. -/
theorem isScalarTower_module (hG : IsWeightGrading D G) :
    letI := hG.module
    IsScalarTower R (Unitization R (ModifiedForm D R)) M := by
  let _ := hG.module
  refine ⟨fun r z m => ?_⟩
  rw [module_smul, module_smul, Unitization.fst_smul, Unitization.snd_smul, smul_add, smul_assoc,
    LinearMap.map_smul_of_tower]

/-- An element has degree `μ` exactly when `1_μ` fixes it. -/
theorem mem_piece_iff_act_idem (hG : IsWeightGrading D G) {μ : X} {m : M} :
    m ∈ G.piece μ ↔ hG.act m (ModifiedForm.idem D R μ) = m := by
  rw [act_idem]
  exact ⟨fun h => decompose_of_mem_same _ h, fun h => h ▸ (decompose G.piece m μ).property⟩

/-- The sum of the `1_μ` over the degrees of the components of `m` fixes `m`. -/
theorem act_sum_idem (hG : IsWeightGrading D G) (m : M) [∀ (μ) (x : G.piece μ), Decidable (x ≠ 0)] :
    hG.act m (∑ μ ∈ (decompose G.piece m).support, ModifiedForm.idem D R μ) = m := by
  simp only [map_sum, act_idem, sum_support_decompose]

/-- The module over the modified form attached to a weight grading is nondegenerate. -/
theorem isNondegenerate (hG : IsWeightGrading D G) :
    letI := hG.module
    IsNondegenerate R (ModifiedForm D R) M := by
  classical
  let _ := hG.module
  refine isNondegenerate_iff_nondegeneratePart_eq_top.2 (eq_top_iff.2 fun m _ => ?_)
  rw [← hG.act_sum_idem m, ← module_inr_smul]
  exact inr_smul_mem_nondegeneratePart _ _

/-- The action of `U_R` on a module with a weight grading is recovered from the action of the
modified form. -/
theorem moduleOfLeftAction_module (hG : IsWeightGrading D G) :
    letI := hG.module
    hG.isNondegenerate.moduleOfLeftAction (IntegralFormBaseChange D R) =
      (inferInstance : Module (IntegralFormBaseChange D R) M) := by
  let _ := hG.module
  refine hG.isNondegenerate.moduleOfLeftAction_eq _ fun u x m => ?_
  rw [module_inr_smul, module_inr_smul, map_smul]

/-! ### Homomorphisms -/

variable {M' : Type*} [AddCommGroup M'] [Module R M'] [Module (IntegralFormBaseChange D R) M']
  [IsScalarTower R (IntegralFormBaseChange D R) M'] {G' : InternalGrading R M' X}

/-- A `U_R`-linear map between modules with weight gradings commutes with the action of the modified
form. -/
theorem map_act (hG : IsWeightGrading D G) (hG' : IsWeightGrading D G')
    (f : M →ₗ[IntegralFormBaseChange D R] M') (m : M) (x : ModifiedForm D R) :
    f (hG.act m x) = hG'.act (f m) x := by
  have h : f ∘ₗ hG.act m = hG'.act (f m) := by
    ext μ
    rw [LinearMap.comp_apply, act_idem, act_idem]
    exact DirectSum.map_decompose_shift G.piece G'.piece f.toAddMonoidHom id
      Function.injective_id (fun _ _ hm => hG.map_mem_piece hG' f hm) μ m
  exact LinearMap.congr_fun h x

/-- **Homomorphisms of weight modules are homomorphisms over the modified form.** An additive map
between modules with weight gradings is `U_R`-linear exactly when it commutes with the action of the
modified form. By `TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.map_mem_piece`, it then
preserves the degrees. -/
theorem map_smul_iff_map_act (hG : IsWeightGrading D G) (hG' : IsWeightGrading D G')
    (f : M →+ M') :
    (∀ (u : IntegralFormBaseChange D R) (m : M), f (u • m) = u • f m) ↔
      ∀ (x : ModifiedForm D R) (m : M), f (hG.act m x) = hG'.act (f m) x := by
  classical
  refine ⟨fun h x m => hG.map_act hG' { f with map_smul' := h } m x, fun h u m => ?_⟩
  have hm := hG.act_sum_idem m
  set e := ∑ μ ∈ (decompose G.piece m).support, ModifiedForm.idem D R μ
  rw [← hm, ← map_smul, h, map_smul, ← h, hm]

end IsWeightGrading

/-! ### From nondegenerate modules to weight gradings -/

namespace ModifiedForm

variable (D R) in
/-- The `1_μ` are orthogonal idempotents of the unitization of the modified form. -/
theorem orthogonalIdempotents_inr_idem :
    OrthogonalIdempotents fun μ => (idem D R μ : Unitization R (ModifiedForm D R)) where
  idem μ := Unitization.IsIdempotentElem.inr R (idem_mul_idem_self μ)
  ortho μ ν h := by
    -- `Pairwise` states the product through a composition of functions
    change (idem D R μ : Unitization R (ModifiedForm D R)) * idem D R ν = 0
    rw [← Unitization.inr_mul, idem_mul_idem_of_ne h, Unitization.inr_zero]

variable {N : Type*} [AddCommGroup N] [Module (Unitization R (ModifiedForm D R)) N]

/-- Every element of a nondegenerate module is fixed by a finite sum of the `1_μ`. -/
theorem exists_finset_sum_idem_smul (hN : IsNondegenerate R (ModifiedForm D R) N) (n : N) :
    ∃ S : Finset X, ∑ μ ∈ S, (idem D R μ : Unitization R (ModifiedForm D R)) • n = n := by
  obtain ⟨e, -, he⟩ := isNondegenerate_iff.1 hN n
  obtain ⟨S, hS⟩ := exists_finset_sum_idem_mul e
  refine ⟨S, ?_⟩
  rw [← Finset.sum_smul, ← Unitization.inr_sum]
  exact inr_smul_eq_of_mul_eq he (hS S subset_rfl).1

/-- The map `x ↦ x n` from the modified form to a nondegenerate module, for the action of `U_R`. -/
private noncomputable def smulRightHom (hN : IsNondegenerate R (ModifiedForm D R) N) (n : N) :
    letI := hN.moduleOfLeftAction (IntegralFormBaseChange D R)
    ModifiedForm D R →ₗ[IntegralFormBaseChange D R] N :=
  letI := hN.moduleOfLeftAction (IntegralFormBaseChange D R)
  { toFun := fun x => (x : Unitization R (ModifiedForm D R)) • n
    map_add' := fun x y => by rw [Unitization.inr_add, add_smul]
    map_smul' := fun u x => (hN.moduleOfLeftAction_smul_inr_smul u x n).symm }

private theorem smulRightHom_apply (hN : IsNondegenerate R (ModifiedForm D R) N) (n : N)
    (x : ModifiedForm D R) :
    letI := hN.moduleOfLeftAction (IntegralFormBaseChange D R)
    smulRightHom hN n x = (x : Unitization R (ModifiedForm D R)) • n := rfl

variable [Module R N] [IsScalarTower R (Unitization R (ModifiedForm D R)) N]

/-- The grading of a nondegenerate module over the modified form. Degree `μ` is `1_μ N`, the set of
elements fixed by `1_μ`. -/
noncomputable def weightGrading (hN : IsNondegenerate R (ModifiedForm D R) N) :
    InternalGrading R N X where
  piece μ := (idem D R μ : Unitization R (ModifiedForm D R)) • (⊤ : Submodule R N)
  isInternal := (isInternal_smul_top_iff (orthogonalIdempotents_inr_idem D R)).2
    (exists_finset_sum_idem_smul hN)

@[simp]
theorem mem_weightGrading_piece (hN : IsNondegenerate R (ModifiedForm D R) N) {μ : X} {n : N} :
    n ∈ (weightGrading hN).piece μ ↔ (idem D R μ : Unitization R (ModifiedForm D R)) • n = n :=
  ((orthogonalIdempotents_inr_idem D R).idem μ).mem_smul_top_iff_smul_eq_self

/-- The component of degree `μ` of `n` is `1_μ n`. -/
theorem coe_decompose_weightGrading (hN : IsNondegenerate R (ModifiedForm D R) N) (n : N) (μ : X) :
    (decompose (weightGrading hN).piece n μ : N) =
      (idem D R μ : Unitization R (ModifiedForm D R)) • n := by
  -- the pieces of `weightGrading hN` are by definition the `1_μ N`
  let _ : Decomposition fun μ =>
      (idem D R μ : Unitization R (ModifiedForm D R)) • (⊤ : Submodule R N) :=
    (inferInstance : Decomposition (weightGrading hN).piece)
  exact coe_decompose_smul_top (orthogonalIdempotents_inr_idem D R) n μ

/-- The grading of a nondegenerate module over the modified form is a weight grading, for the action
of `U_R` of `TauCeti.IsNondegenerate.moduleOfLeftAction`. -/
theorem isWeightGrading_weightGrading (hN : IsNondegenerate R (ModifiedForm D R) N) :
    letI := hN.moduleOfLeftAction (IntegralFormBaseChange D R)
    haveI := hN.isScalarTower_moduleOfLeftAction (U := IntegralFormBaseChange D R)
    IsWeightGrading D (weightGrading hN) := by
  let _ := hN.moduleOfLeftAction (IntegralFormBaseChange D R)
  have := hN.isScalarTower_moduleOfLeftAction (U := IntegralFormBaseChange D R)
  refine ⟨fun ν n hn => ?_⟩
  rw [mem_weightGrading_piece, ← smulRightHom_apply hN] at hn
  rw [← hn]
  exact (smulRightHom hN n).map_mem_toralWeightSpace
    ((isWeightGrading_grading D R).piece_le ν (idem_mem_grading ν))

/-- The action of the modified form on a nondegenerate module is recovered from the weight
grading. -/
theorem act_weightGrading (hN : IsNondegenerate R (ModifiedForm D R) N) (x : ModifiedForm D R)
    (n : N) :
    letI := hN.moduleOfLeftAction (IntegralFormBaseChange D R)
    haveI := hN.isScalarTower_moduleOfLeftAction (U := IntegralFormBaseChange D R)
    (isWeightGrading_weightGrading hN).act n x =
      (x : Unitization R (ModifiedForm D R)) • n := by
  let _ := hN.moduleOfLeftAction (IntegralFormBaseChange D R)
  have := hN.isScalarTower_moduleOfLeftAction (U := IntegralFormBaseChange D R)
  have h : (isWeightGrading_weightGrading hN).act n = smulRightHom hN n := by
    ext μ
    rw [IsWeightGrading.act_idem, coe_decompose_weightGrading, smulRightHom_apply]
  rw [h, smulRightHom_apply]

/-- **From a nondegenerate module to a weight grading and back** gives the same module over the
modified form. -/
theorem module_weightGrading (hN : IsNondegenerate R (ModifiedForm D R) N) :
    letI := hN.moduleOfLeftAction (IntegralFormBaseChange D R)
    haveI := hN.isScalarTower_moduleOfLeftAction (U := IntegralFormBaseChange D R)
    (isWeightGrading_weightGrading hN).module =
      (inferInstance : Module (Unitization R (ModifiedForm D R)) N) := by
  let _ := hN.moduleOfLeftAction (IntegralFormBaseChange D R)
  have := hN.isScalarTower_moduleOfLeftAction (U := IntegralFormBaseChange D R)
  refine Module.ext' _ _ fun z n => ?_
  rw [IsWeightGrading.module_smul, act_weightGrading,
    ← IsScalarTower.algebraMap_smul (Unitization R (ModifiedForm D R)) z.fst n, ← add_smul,
    Unitization.algebraMap_eq_inl, Unitization.inl_fst_add_inr_snd_eq]

end ModifiedForm

/-- **From a weight grading to a nondegenerate module and back** gives the same grading. The action
of `U_R` is the same by
`TauCeti.QuantizedEnvelopingAlgebra.IsWeightGrading.moduleOfLeftAction_module`. -/
theorem IsWeightGrading.weightGrading_module {M : Type*} [AddCommGroup M] [Module R M]
    [Module (IntegralFormBaseChange D R) M] [IsScalarTower R (IntegralFormBaseChange D R) M]
    {G : InternalGrading R M X} (hG : IsWeightGrading D G) :
    letI := hG.module
    haveI := hG.isScalarTower_module
    ModifiedForm.weightGrading hG.isNondegenerate = G := by
  let _ := hG.module
  have := hG.isScalarTower_module
  refine InternalGrading.ext fun μ => Submodule.ext fun m => ?_
  rw [ModifiedForm.mem_weightGrading_piece, hG.module_inr_smul, hG.mem_piece_iff_act_idem]

end TauCeti.QuantizedEnvelopingAlgebra
