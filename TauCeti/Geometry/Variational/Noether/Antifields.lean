/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Geometry.Variational.Noether.Elimination
public import TauCeti.RingTheory.KoszulComplex.Tensor

/-!
# The antifield basis and the Koszul splitting

Read the projections of the equation column as degree-one generators. The dual of
the adapted coordinates replaces precisely the dependent generators by the rows
of the prolonged transpose. If the identities vanish, the new generators are cycles.
The tensor comparison is an isomorphism of complexes over the original coefficient
ring. Its homogeneous maps agree with a single algebra equivalence for the graded
tensor product, including the signs in multiplication.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace TauCeti.Noether

/-- The odd generators are the coordinate functionals on equation columns. -/
abbrev Antifields (σ S : Type*) [CommSemiring S] := Module.Dual S (σ → S)

variable {ι γ δ : Type} {S : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
  [Fintype γ] [Fintype δ] (t : ι) (q : ℕ) (C : (ι → ℕ) → Coefficients ι γ δ S)

/-- Express the adapted antifields in the original basis. -/
def antifieldEquiv :
    (Antifields (Kept t γ δ q) S × Antifields (Removed t γ δ q) S) ≃ₗ[S]
      Antifields (Slot ι γ δ q) S :=
  (Module.dualProdDualEquivDual S _ _).trans (adapted t q C).dualMap

theorem antifieldEquiv_apply (η : Antifields (Kept t γ δ q) S)
    (z : Antifields (Removed t γ δ q) S) (w : Slot ι γ δ q → S) :
    antifieldEquiv t q C (η, z) w = η (adapted t q C w).1 + z (adapted t q C w).2 :=
  (rfl)

/-- The independent generators are unchanged. -/
theorem antifieldEquiv_kept (i : Kept t γ δ q) :
    antifieldEquiv t q C (LinearMap.proj i, 0) = LinearMap.proj i.val := by
  ext w
  rw [antifieldEquiv_apply, LinearMap.zero_apply, add_zero, LinearMap.proj_apply, adapted_fst,
    LinearMap.proj_apply]

/-- The generator indexed by `(a,J)` is the actual prolonged row, as a linear form on
arbitrary columns, before imposing the identities. -/
theorem antifieldEquiv_removed (a : γ) (J : ι → ℕ) (hJ : ∑ i, J i < q) :
    antifieldEquiv t q C (0, LinearMap.proj (dependentEquiv t γ δ q (a, ⟨J, hJ⟩))) =
      -LinearMap.proj (.inl a, raiseIndex t J hJ) + correction q C a J := by
  ext w
  rw [antifieldEquiv_apply, LinearMap.zero_apply, zero_add, LinearMap.proj_apply,
    adapted_snd, dependentEquiv_apply, normalForm_dependent, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.proj_apply]

variable (v : Slot ι γ δ q → S) (h : ∀ s, ¬Independent t s → normalForm t q C v s = 0)

include h in
/-- The differential on the adapted generators is evaluation on the independent
equations, extended by zero on the relation generators. -/
theorem eval_comp_antifieldEquiv :
    Module.Dual.eval S _ v ∘ₗ (antifieldEquiv t q C).toLinearMap =
      (Module.Dual.eval S _ (fun i : Kept t γ δ q ↦ v i.val)).coprod
        (0 : Module.Dual S (Antifields (Removed t γ δ q) S)) := by
  have hv : (adapted t q C v).2 = 0 :=
    funext fun j ↦ (adapted_snd t q C v j).trans (h _ j.property)
  have hu : (adapted t q C v).1 = fun i ↦ v i.val := funext (adapted_fst t q C v)
  refine LinearMap.ext fun ⟨η, z⟩ ↦ ?_
  change antifieldEquiv t q C (η, z) v = _
  rw [antifieldEquiv_apply, hu, hv, map_zero, LinearMap.coprod_apply]
  rfl

include h in
/-- A transformed relation generator is a cycle in degree one of the equation complex. -/
theorem antifield_cycle (j : Removed t γ δ q) :
    koszulDifferential (Module.Dual.eval S _ v) 0
      ((exteriorPower.oneEquiv S _).symm (antifieldEquiv t q C (0, LinearMap.proj j))) = 0 := by
  rw [koszulDifferential_zero_oneEquiv_symm, Module.Dual.eval_apply, antifieldEquiv_apply,
    LinearMap.zero_apply, zero_add, LinearMap.proj_apply, adapted_snd, h _ j.property, zero_smul]

/-- The Koszul complex of the retained equations tensored with an exterior algebra with
zero differential, mapped isomorphically to the full equation complex. -/
def koszulSplit (h : ∀ s, ¬Independent t s → normalForm t q C v s = 0) :
    koszulComplex (Module.Dual.eval S _ (fun i : Kept t γ δ q ↦ v i.val)) ⊗
      koszulComplex (0 : Module.Dual S (Antifields (Removed t γ δ q) S)) ≅
      koszulComplex (Module.Dual.eval S _ v) :=
  koszulComplex.tensorIso _ _ ≪≫
    koszulComplex.mapIso (antifieldEquiv t q C) (eval_comp_antifieldEquiv t q C v h)

/-- The same change of generators on the whole graded algebra. -/
def exteriorSplit :
    ((fun i : ℕ ↦ ⋀[S]^i (Antifields (Kept t γ δ q) S)) ᵍ⊗[S]
      (fun i : ℕ ↦ ⋀[S]^i (Antifields (Removed t γ δ q) S))) ≃ₐ[S]
      ExteriorAlgebra S (Antifields (Slot ι γ δ q) S) :=
  let e := antifieldEquiv t q C
  (ExteriorAlgebra.prodEquivTensor S _ _).symm.trans
    (AlgEquiv.ofAlgHom (ExteriorAlgebra.map e.toLinearMap)
      (ExteriorAlgebra.map e.symm.toLinearMap)
      (by rw [ExteriorAlgebra.map_comp_map, e.comp_symm, ExteriorAlgebra.map_id])
      (by rw [ExteriorAlgebra.map_comp_map, e.symm_comp, ExteriorAlgebra.map_id]))

/-- On any homogeneous pure tensor the chain isomorphism is the graded algebra
isomorphism. The odd factors multiply with the graded tensor product sign. -/
theorem koszulSplit_tmul (h : ∀ s, ¬Independent t s → normalForm t q C v s = 0)
    (p r n : ℕ) (hn : p + r = n) (a : ⋀[S]^p (Antifields (Kept t γ δ q) S))
    (b : ⋀[S]^r (Antifields (Removed t γ δ q) S)) :
    (⋀[S]^n (Antifields (Slot ι γ δ q) S)).subtype (((koszulSplit t q C v h).hom.f n).hom
      ((ιTensorObj (koszulComplex (Module.Dual.eval S _ (fun i : Kept t γ δ q ↦ v i.val)))
        (koszulComplex (0 : Module.Dual S (Antifields (Removed t γ δ q) S))) p r n hn).hom
        (a ⊗ₜ[S] b))) =
      exteriorSplit t q C ((a : ExteriorAlgebra S _) ᵍ⊗ₜ[S] (b : ExteriorAlgebra S _)) := by
  rw [koszulSplit, Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, koszulComplex.mapIso_hom, koszulComplex.map_f]
  exact (exteriorPower.coe_map _ _).trans (congrArg (ExteriorAlgebra.map _)
    (koszulComplex.subtype_tensorIso_hom_f_ιTensorObj_tmul _ _ p r n hn a b))

end TauCeti.Noether
