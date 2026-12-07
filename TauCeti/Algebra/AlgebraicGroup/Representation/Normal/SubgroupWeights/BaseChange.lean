/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.SubgroupWeights
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange

/-!
# Fixed vectors of a closed subgroup under base change

Let `N` be the closed subgroup of `G = Spec H` cut out by a Hopf ideal `I`, and `V` a
representation of `G` over `k`. The vectors fixed by `N` form the weight space of the trivial
character of `N` (`TauCeti.HopfIdeal.weightSpace`); this is the scheme-theoretic notion, tested on
the restricted coaction rather than on rational points. Along a faithfully flat `K / k`, for
instance a field extension, the base change `N_K` (`TauCeti.CommHopfAlgCat.baseChangeHopfIdeal`)
fixes `1 ⊗ v ∈ K ⊗[k] V` exactly when `N` fixes `v`. No flatness of `V` is needed.

Fixed vectors are detected by the universal point of `N`, the quotient map `H → H ⧸ I`. The
universal point of `N_K`, restricted to `H`, factors through `H ⧸ I`. After identifying
`(K ⊗[k] H) ⧸ I_K` with `K ⊗[k] (H ⧸ I)`, tensoring the factorization with `V` becomes
`x ↦ 1 ⊗ x` on `V ⊗[k] (H ⧸ I)`, which is injective by faithful flatness of `K`.

## Main declarations

* `TauCeti.HopfIdeal.one_tmul_mem_baseChangeHopfIdeal_weightSpace_one_iff`: `N_K` fixes `1 ⊗ v`
  exactly when `N` fixes `v`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.e.
-/

public section

open scoped TensorProduct
open TauCeti TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u v w x

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]
variable {H : _root_.CommHopfAlgCat.{v} k}
variable {V : Type x} [AddCommGroup V] [Module k V] [Comodule k H V]

attribute [local instance] Comodule.baseChange

/-- The identification `(K ⊗[k] H) ⧸ I_K ≅ K ⊗[k] (H ⧸ I)` sends the class of `1 ⊗ h` to
`1 ⊗` the class of `h`, read through the underlying linear map. -/
private theorem quotientBaseChangeIso_hom_hom_mk_one_tmul (I : HopfIdeal k H) (h : H) :
    (quotientBaseChangeIso (K := K) I).hom.hom.toLinearMap
        (Ideal.Quotient.mk (baseChangeHopfIdeal (K := K) I).toIdeal ((1 : K) ⊗ₜ[k] h)) =
      (1 : K) ⊗ₜ[k] Ideal.Quotient.mk I.toIdeal h :=
  -- The lemma applies the isomorphism through the categorical coercion, which agrees with the
  -- underlying linear map only up to unfolding, so it is used through `Eq.trans`.
  (quotientBaseChangeIso_hom_apply (K := K) I _).trans (by
    rw [baseChangeMap_apply_tmul, _root_.CommHopfAlgCat.mkQuotient_apply,
      Ideal.Quotient.mkₐ_eq_mk])

omit [Comodule k H V] in
/-- A `k`-linear map `H ⧸ I → (K ⊗[k] H) ⧸ I_K` sending the class of `h` to the class of `1 ⊗ h`
stays injective after tensoring with any `V`, when `K` is faithfully flat over `k`: up to the
identification `(K ⊗[k] H) ⧸ I_K ≅ K ⊗[k] (H ⧸ I)` it becomes `x ↦ 1 ⊗ x`. -/
private theorem lTensor_injective_of_apply_mk [Module.FaithfullyFlat k K] (I : HopfIdeal k H)
    (g : H ⧸ I.toIdeal →ₗ[k] K ⊗[k] H ⧸ (baseChangeHopfIdeal (K := K) I).toIdeal)
    (hg : ∀ h, g (Ideal.Quotient.mk I.toIdeal h) =
      Ideal.Quotient.mk (baseChangeHopfIdeal (K := K) I).toIdeal ((1 : K) ⊗ₜ[k] h)) :
    Function.Injective (g.lTensor V) := by
  let ι := ((quotientBaseChangeIso (K := K) I).hom.hom.toLinearMap).restrictScalars k
  have hι (x : V ⊗[k] (H ⧸ I.toIdeal)) :
      TensorProduct.leftComm k V K _ (ι.lTensor V (g.lTensor V x)) = 1 ⊗ₜ x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add]
    | tmul w y =>
      obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hg, LinearMap.restrictScalars_apply,
        quotientBaseChangeIso_hom_hom_mk_one_tmul, TensorProduct.leftComm_tmul]
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦
    (Module.FaithfullyFlat.one_tmul_eq_zero_iff k _ (A := K) x).mp ?_
  rw [← hι x, hx, map_zero, map_zero]

/-- **Fixed vectors under faithfully flat base change.** For a faithfully flat `K / k`, such as a
field extension, the closed subgroup cut out by `I` fixes `v` exactly when its base change fixes
`1 ⊗ v`. -/
@[simp↓ high]
theorem one_tmul_mem_baseChangeHopfIdeal_weightSpace_one_iff [Module.FaithfullyFlat k K]
    (I : HopfIdeal k H) (v : V) :
    (1 : K) ⊗ₜ[k] v ∈ (baseChangeHopfIdeal (K := K) I).weightSpace (K ⊗[k] V) 1 ↔
      v ∈ I.weightSpace V 1 := by
  let IK := baseChangeHopfIdeal (K := K) I
  -- The universal point of the base-changed subgroup, restricted to `H`.
  let f : H →ₐ[k] K ⊗[k] H ⧸ IK.toIdeal :=
    ((Ideal.Quotient.mkₐ K IK.toIdeal).restrictScalars k).comp
      Algebra.TensorProduct.includeRight
  have hf : AlgHom.liftEquiv k K H _ f = Ideal.Quotient.mkₐ K IK.toIdeal :=
    (AlgHom.liftEquiv k K H _).apply_symm_apply _
  -- It factors through `H ⧸ I`, by a map that stays injective after tensoring with `V`.
  let g : H ⧸ I.toIdeal →ₐ[k] K ⊗[k] H ⧸ IK.toIdeal :=
    Ideal.Quotient.liftₐ I.toIdeal f fun h hh ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (one_tmul_mem_baseChangeHopfIdeal hh)
  have hfg : f = g.comp (Ideal.Quotient.mkₐ k I.toIdeal) :=
    (Ideal.Quotient.liftₐ_comp I.toIdeal f _).symm
  have hg : Function.Injective (g.toLinearMap.lTensor V) :=
    lTensor_injective_of_apply_mk I g.toLinearMap fun h ↦ by
      rw [AlgHom.toLinearMap_apply, ← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, ← hfg]
      simp [f, IK]
  -- Cancel the base change to compare the two actions on `(K ⊗[k] H ⧸ IK) ⊗[k] V`.
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange k K (K ⊗[k] H ⧸ IK.toIdeal)
    (K ⊗[k] H ⧸ IK.toIdeal) V
  simp only [mem_weightSpace_iff_endOfPoint, GroupLike.val_one]
  rw [← e.injective.eq_iff, ← hf, Comodule.cancelBaseChange_endOfPoint_liftEquiv]
  simp only [e, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
    Comodule.endOfPoint_one_tmul_eq_iff]
  -- Both sides compare a coaction with `v ⊗ 1`; the left one is the right one followed by `g`.
  conv_rhs => rw [← hg.eq_iff]
  simp only [hfg, AlgHom.comp_toLinearMap, LinearMap.lTensor_comp_apply, LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply, map_one]

end TauCeti.HopfIdeal
