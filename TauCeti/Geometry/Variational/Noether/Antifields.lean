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

## References

G. Barnich, F. Brandt and M. Henneaux, *Local BRST cohomology in gauge theories*,
Phys. Rep. 338 (2000), [§5.2, Theorem 5.1](https://arxiv.org/abs/hep-th/0002245),
use antifields and contracting pairs to analyze the Koszul–Tate differential. Here
we construct the change of generators and the splitting of the equation complex.
We do not claim acyclicity of the retained complex.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace TauCeti.Noether

/-- The odd generators are all linear functionals on equation columns. For finite `σ`
they form a free module with the coordinate projections as a basis. -/
abbrev Antifields (σ S : Type*) [CommSemiring S] := Module.Dual S (σ → S)

section

variable {ι γ δ S : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
  [Fintype γ] [Fintype δ] (t : ι) (q : ℕ) (C : CoefficientIndex ι q → Coefficients ι γ δ S)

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
@[simp] theorem antifieldEquiv_kept (i : Kept t γ δ q) :
    antifieldEquiv t q C (LinearMap.proj i, 0) = LinearMap.proj i.val := by
  ext w
  rw [antifieldEquiv_apply, LinearMap.zero_apply, add_zero, LinearMap.proj_apply, adapted_fst,
    LinearMap.proj_apply]

/-- The generator indexed by `(a,J)` is the actual prolonged row, as a linear form on
arbitrary columns, before imposing the identities. -/
theorem antifieldEquiv_removed (a : γ) (J : ι → ℕ) (hJ : ∑ i, J i < q) :
    antifieldEquiv t q C (0, LinearMap.proj (dependentEquiv t γ δ q (a, ⟨J, hJ⟩))) =
      -LinearMap.proj (.inl a, raiseIndex t J hJ) + correction q C a ⟨J, hJ⟩ := by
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
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Dual.eval_apply,
    antifieldEquiv_apply, hu, hv, map_zero, LinearMap.coprod_apply, Module.Dual.eval_apply,
    LinearMap.zero_apply]

include h in
/-- A transformed relation generator is a cycle in degree one of the equation complex. -/
theorem koszulDifferential_antifieldEquiv_removed (j : Removed t γ δ q) :
    koszulDifferential (Module.Dual.eval S _ v) 0
      ((exteriorPower.oneEquiv S _).symm (antifieldEquiv t q C (0, LinearMap.proj j))) = 0 := by
  rw [koszulDifferential_zero_oneEquiv_symm, Module.Dual.eval_apply, antifieldEquiv_apply,
    LinearMap.zero_apply, zero_add, LinearMap.proj_apply, adapted_snd, h _ j.property, zero_smul]

/-- The change of generators on the whole graded algebra. -/
def exteriorSplit :
    ((fun i : ℕ ↦ ⋀[S]^i (Antifields (Kept t γ δ q) S)) ᵍ⊗[S]
      (fun i : ℕ ↦ ⋀[S]^i (Antifields (Removed t γ δ q) S))) ≃ₐ[S]
      ExteriorAlgebra S (Antifields (Slot ι γ δ q) S) :=
  (ExteriorAlgebra.prodEquivTensor S _ _).symm.trans
    (CliffordAlgebra.equivOfIsometry (Q₁ := 0) (Q₂ := 0)
      { antifieldEquiv t q C with map_app' := fun _ ↦ rfl })

/-- Multiply the images of the two exterior factors in their original order. -/
theorem exteriorSplit_tmul (a : ExteriorAlgebra S (Antifields (Kept t γ δ q) S))
    (b : ExteriorAlgebra S (Antifields (Removed t γ δ q) S)) :
    exteriorSplit t q C (a ᵍ⊗ₜ[S] b) =
      ExteriorAlgebra.map ((antifieldEquiv t q C).toLinearMap ∘ₗ LinearMap.inl S _ _) a *
      ExteriorAlgebra.map ((antifieldEquiv t q C).toLinearMap ∘ₗ LinearMap.inr S _ _) b := by
  let e := (antifieldEquiv t q C).toLinearMap
  -- For the zero quadratic form, the induced Clifford algebra map is the exterior map.
  change ExteriorAlgebra.map e ((ExteriorAlgebra.prodEquivTensor S _ _).symm _) = _
  rw [ExteriorAlgebra.prodEquivTensor_symm_tmul, map_mul,
    ← ExteriorAlgebra.map_comp_map, ← ExteriorAlgebra.map_comp_map,
    AlgHom.comp_apply, AlgHom.comp_apply]

@[simp] theorem exteriorSplit_ι_tmul_one (η : Antifields (Kept t γ δ q) S) :
    exteriorSplit t q C (ExteriorAlgebra.ι S η ᵍ⊗ₜ[S] 1) =
      ExteriorAlgebra.ι S (antifieldEquiv t q C (η, 0)) := by
  simp [exteriorSplit_tmul]

@[simp] theorem exteriorSplit_one_tmul_ι (z : Antifields (Removed t γ δ q) S) :
    exteriorSplit t q C (1 ᵍ⊗ₜ[S] ExteriorAlgebra.ι S z) =
      ExteriorAlgebra.ι S (antifieldEquiv t q C (0, z)) := by
  simp [exteriorSplit_tmul]

end

-- The monoidal comparison in koszulComplex.tensorIso uses modules in the same
-- universe as the coefficient ring. Small index types keep both duals in that universe.
variable {ι γ δ : Type} {S : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
  [Fintype γ] [Fintype δ] (t : ι) (q : ℕ) (C : CoefficientIndex ι q → Coefficients ι γ δ S)
  (v : Slot ι γ δ q → S)

/-- The Koszul complex of the retained equations tensored with an exterior algebra with
zero differential, mapped isomorphically to the full equation complex. -/
def koszulSplit (h : ∀ s, ¬Independent t s → normalForm t q C v s = 0) :
    koszulComplex (Module.Dual.eval S _ (fun i : Kept t γ δ q ↦ v i.val)) ⊗
      koszulComplex (0 : Module.Dual S (Antifields (Removed t γ δ q) S)) ≅
      koszulComplex (Module.Dual.eval S _ v) :=
  koszulComplex.tensorIso _ _ ≪≫
    koszulComplex.mapIso (antifieldEquiv t q C) (eval_comp_antifieldEquiv t q C v h)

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
