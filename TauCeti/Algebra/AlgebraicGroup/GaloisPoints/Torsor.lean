/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Cofree
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.ContinuousDescent
public import TauCeti.FieldTheory.Galois.Algebra.Form
import TauCeti.Algebra.HopfAlgebra.UnitFiber
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# The torsor of a Galois cocycle

Let `L / k` be a Galois extension, possibly of infinite degree, and let `G` be an affine group over
`k` with coordinate Hopf algebra `H`. A continuous 1-cocycle `c` of `Gal(L/k)` with values in `G(L)`
twists the descent action on the trivial right torsor `G_L` to `x ↦ c_σ σ(x)`. The twisted maps
satisfy `T_σ(xg) = T_σ(x) σ(g)`. Thus the invariants of the twisted action on `L ⊗[k] H` form the
coordinate algebra of a right `G`-torsor over `k`. This torsor becomes trivial over `L`.

The group `G` need not be commutative, smooth or of finite type.

## Main definitions

* `TauCeti.NonabelianH1.Cocycle.torsorTwistedAction`: the action of `Gal(L/k)` on `L ⊗[k] H`
  twisted by a cocycle.
* `TauCeti.NonabelianH1.Cocycle.torsorAlgebra`: its algebra of invariants, the coordinate algebra
  of the torsor of the cocycle, with its coaction of `H`.

## Main results

* `TauCeti.NonabelianH1.Cocycle.productMap_torsorTwistedAction`: on the points in `G(L)` the
  twisted action is `x ↦ c_σ σ(x)`.
  `TauCeti.NonabelianH1.Cocycle.productMap_mapValue_mul_torsorTwistedAction` is the version for
  points with values in an extension of `L`.
* `TauCeti.NonabelianH1.Cocycle.isTorsor_torsorAlgebra`: the invariants are a torsor over `k`.
* `TauCeti.NonabelianH1.Cocycle.coact_torsorTwistedAction_baseChangeEquiv`: the trivialization
  over `L` commutes with the coactions.
* `TauCeti.GaloisH1.baseChange_mk_eq_one_iff`: the class of a cocycle becomes trivial over an
  extension field `K` if and only if its torsor has a point over `K`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 3.50.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.1.
-/

public section

open scoped TensorProduct AlgEquiv
open WithConv

namespace TauCeti

open ComoduleAlgebra

variable {k L H : Type*} [Field k] [Field L] [Algebra k L] [Semiring H] [_root_.HopfAlgebra k H]

-- The coaction of `H` on the coordinate algebra `L ⊗[k] H` of the trivial torsor `G_L`.
attribute [local instance] ComoduleAlgebra.cofree

namespace NonabelianH1.Cocycle

-- Translation on functions uses the inverse point because pullback reverses composition.
private noncomputable def leftTranslation :
    GaloisPoints k H L →ₜ* (L ⊗[k] H ≃ₐ[L] L ⊗[k] H) where
  toFun g := ((GaloisPoints.equiv k H L).symm g⁻¹).ofConv.translationAlgEquiv
  map_one' := by
    apply AlgEquiv.ext
    intro x
    rw [inv_one, _root_.map_one, AlgHom.translationAlgEquiv_apply, toConv_ofConv,
      translate_one, Algebra.TensorProduct.map_id, AlgHom.id_apply, AlgEquiv.one_apply]
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    simp only [AlgEquiv.mul_apply, AlgHom.translationAlgEquiv_apply, toConv_ofConv,
      translate_translate, AlgHom.id_comp, AlgHom.mapValue_id, MonoidHom.id_apply,
      mul_inv_rev, _root_.map_mul]
  continuous_toFun := continuous_of_discreteTopology

private theorem leftTranslation_apply (g : GaloisPoints k H L) (x : L ⊗[k] H) :
    leftTranslation g x = translate (AlgHom.id k L) ((GaloisPoints.equiv k H L).symm g⁻¹) x :=
  AlgHom.translationAlgEquiv_apply _ x

private theorem leftTranslation_smul (g : GaloisPoints k H L) (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    leftTranslation g (σ • x) = translate σ.toAlgHom ((GaloisPoints.equiv k H L).symm g⁻¹) x := by
  rw [leftTranslation_apply, ← ScalarAut.algebraTensorProductMap_eq_smul, ← translate_one,
    translate_translate, AlgHom.id_comp, _root_.map_one, one_mul]

private theorem leftTranslation_equivariant (σ : L ≃ₐ[k] L) (g : GaloisPoints k H L) :
    leftTranslation (σ • g) = σ • leftTranslation g := by
  apply AlgEquiv.ext
  intro x
  rw [AlgEquiv.scalarConj_smul_apply, leftTranslation_apply g,
    ← ScalarAut.algebraTensorProductMap_eq_smul σ, ← translate_one,
    translate_translate, AlgHom.comp_id, mul_one]
  rw [← GaloisPoints.equiv_symm_smul, smul_inv', ← leftTranslation_smul,
    ScalarAut.smul_inv_smul_tensor]

section Integral

variable (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) [Algebra.IsIntegral k L]

/-- The action of `Gal(L/k)` on the coordinate algebra `L ⊗[k] H` of `G_L`, twisted by
a continuous cocycle `c` with values in `G(L)`. On points it is `x ↦ c_σ σ(x)`. -/
noncomputable def torsorTwistedAction : ContinuousSemilinearAction k L (L ⊗[k] H) :=
  (c.map (.id _) leftTranslation
    (fun σ g ↦ leftTranslation_equivariant σ g)).twistedAction

-- Keep the pure tensor formula as the simp rule.
/-- On functions, the twist translates by the inverse cocycle value over the scalar action. -/
theorem torsorTwistedAction_ρ_apply (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    c.torsorTwistedAction.ρ σ x =
      translate σ.toAlgHom ((GaloisPoints.equiv k H L).symm (c σ)⁻¹) x := by
  rw [torsorTwistedAction, twistedAction_ρ_apply]
  have h := Cocycle.map_apply (ContinuousMonoidHom.id (L ≃ₐ[k] L)) leftTranslation
    (fun τ g ↦ leftTranslation_equivariant τ g) c σ
  exact (congrArg (fun e : L ⊗[k] H ≃ₐ[L] L ⊗[k] H ↦ e (σ • x)) h).trans
    (leftTranslation_smul (c σ) σ x)

/-- At a group element where the cocycle is trivial, only the scalar factor changes. -/
theorem torsorTwistedAction_ρ_eq_smul {σ : L ≃ₐ[k] L} (hσ : c σ = 1) (x : L ⊗[k] H) :
    c.torsorTwistedAction.ρ σ x = σ • x := by
  rw [torsorTwistedAction_ρ_apply, hσ, inv_one, _root_.map_one, translate_one,
    ScalarAut.algebraTensorProductMap_eq_smul]

/-- The trivial cocycle gives the ordinary scalar action. -/
@[simp]
theorem one_torsorTwistedAction_ρ_apply (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    (1 : Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)).torsorTwistedAction.ρ σ x = σ • x :=
  torsorTwistedAction_ρ_eq_smul (1 : Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) (one_apply σ) x

/-- The twisted action on pure tensors is `a ⊗ h ↦ σ a • (c_σ⁻¹ ⊗ id) (Δ h)`. -/
@[simp]
theorem torsorTwistedAction_ρ_tmul (σ : L ≃ₐ[k] L) (a : L) (h : H) :
    c.torsorTwistedAction.ρ σ (a ⊗ₜ h) =
      σ a • Algebra.TensorProduct.map ((GaloisPoints.equiv k H L).symm (c σ)⁻¹).ofConv
        (AlgHom.id k H) (Coalgebra.comul (R := k) h) := by
  rw [torsorTwistedAction_ρ_apply, translate_tmul, AlgHom.translatedAlgHom_apply,
    Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, AlgEquiv.toAlgHom_apply,
    Algebra.algebraMap_self_apply]

/-- **The twisted action on points with values in an extension.** Let `τ : L →ₐ[k] M` intertwine
`σ` with an endomorphism `ψ` of `M`. The function `ρ_σ f` has the value `ψ (f x)` at the point
`τ(c_σ) ψ(x)`, for `f` in `L ⊗[k] H` and `x` in `G(M)`. -/
theorem productMap_mapValue_mul_torsorTwistedAction {M : Type*} [CommSemiring M] [Algebra k M]
    {τ : L →ₐ[k] M} {σ : L ≃ₐ[k] L} {ψ : M →ₐ[k] M} (h : ψ.comp τ = τ.comp σ.toAlgHom)
    (x : WithConv (H →ₐ[k] M)) (f : L ⊗[k] H) :
    Algebra.TensorProduct.productMap τ
        (AlgHom.mapValue τ ((GaloisPoints.equiv k H L).symm (c σ)) * AlgHom.mapValue ψ x).ofConv
        (c.torsorTwistedAction.ρ σ f) =
      ψ (Algebra.TensorProduct.productMap τ x.ofConv f) := by
  have key := lift_comp_translate τ
    (AlgHom.mapValue τ ((GaloisPoints.equiv k H L).symm (c σ)) * AlgHom.mapValue ψ x)
    σ.toAlgHom ((GaloisPoints.equiv k H L).symm (c σ)⁻¹)
  rw [← mul_assoc, ← _root_.map_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one,
    _root_.map_one, one_mul, ← Algebra.TensorProduct.productMap_eq_lift,
    ← Algebra.TensorProduct.productMap_eq_lift, ← h, AlgHom.mapValue_apply ψ x, ofConv_toConv,
    ← Algebra.TensorProduct.comp_productMap] at key
  rw [torsorTwistedAction_ρ_apply, AlgHom.mapValue_apply ψ x]
  exact DFunLike.congr_fun key f

/-- **The twisted action on points.** The function `ρ_σ f` has the value `σ (f x)` at the point
`c_σ σ(x)`, for `f` in `L ⊗[k] H` and `x` in `G(L)`. -/
theorem productMap_torsorTwistedAction (σ : L ≃ₐ[k] L) (x : GaloisPoints k H L) (f : L ⊗[k] H) :
    Algebra.TensorProduct.productMap (AlgHom.id k L)
        ((GaloisPoints.equiv k H L).symm (c σ * σ • x)).ofConv
        (c.torsorTwistedAction.ρ σ f) =
      σ (Algebra.TensorProduct.productMap (AlgHom.id k L) ((GaloisPoints.equiv k H L).symm x).ofConv
        f) := by
  simpa [GaloisPoints.equiv_symm_smul] using c.productMap_mapValue_mul_torsorTwistedAction
    (τ := AlgHom.id k L) (ψ := σ.toAlgHom) (by rw [AlgHom.comp_id, AlgHom.id_comp])
    ((GaloisPoints.equiv k H L).symm x) f

/-- The twisted action commutes with the coaction by right translation. -/
theorem coact_torsorTwistedAction (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    Comodule.coact (R := k) (C := H) (c.torsorTwistedAction.ρ σ x) =
      (c.torsorTwistedAction.toRepresentation σ).rTensor H
        (Comodule.coact (R := k) (C := H) x) := by
  have ht : c.torsorTwistedAction.toRepresentation σ = (translate σ.toAlgHom
      ((GaloisPoints.equiv k H L).symm (c σ)⁻¹)).toLinearMap :=
    LinearMap.ext fun y ↦ (c.torsorTwistedAction.toRepresentation_apply σ y).trans
      (c.torsorTwistedAction_ρ_apply σ y)
  rw [ht, torsorTwistedAction_ρ_apply, coact_translate,
    Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id, LinearMap.rTensor_def]

-- The descent lemmas take the invariant subalgebra itself, so keep this name reducible.
/-- The invariants of the twisted action on `L ⊗[k] H`. For a Galois extension these form
the coordinate algebra of a right `G`-torsor over `k`. -/
noncomputable abbrev torsorAlgebra : Subalgebra k (L ⊗[k] H) :=
  c.torsorTwistedAction.invariants

/-- The right coaction of `H` restricted to the twisted invariants. -/
noncomputable instance torsorComoduleAlgebra : ComoduleAlgebra k H c.torsorAlgebra :=
  c.torsorTwistedAction.invariantsComoduleAlgebra c.coact_torsorTwistedAction

end Integral

variable {B : Type*} [CommSemiring B] [_root_.HopfAlgebra k B]
  (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k B L)) [IsGalois k L]

/-- The trivialization over `L` of the torsor of a cocycle is an isomorphism of comodule algebras,
hence of right torsors. -/
theorem coact_torsorTwistedAction_baseChangeEquiv (x : L ⊗[k] c.torsorAlgebra) :
    letI := baseChange L fun r ↦ (coinvariants k B c.torsorAlgebra).algebraMap_mem r
    Comodule.coact (R := k) (C := B) (c.torsorTwistedAction.baseChangeEquiv x) =
      Algebra.TensorProduct.map (c.torsorTwistedAction.baseChangeEquiv.toAlgHom.restrictScalars k)
        (AlgHom.id k B) (Comodule.coact (R := k) (C := B) x) :=
  c.torsorTwistedAction.coact_baseChangeEquiv c.coact_torsorTwistedAction
    (algebraMap_mem_coinvariants_cofree k B L) x

/-- **The torsor of a Galois cocycle.** The invariants of the twisted action are the coordinate
algebra of a right `G`-torsor over `k`. -/
theorem isTorsor_torsorAlgebra : IsTorsor k B k c.torsorAlgebra := by
  let := (algebraMap k B).commSemiringToCommRing
  exact c.torsorTwistedAction.isTorsor_invariants c.coact_torsorTwistedAction
    (isTorsor_cofree k B L)

end NonabelianH1.Cocycle

namespace GaloisH1

variable {k B : Type*} [Field k] [CommSemiring B] [_root_.HopfAlgebra k B] (K : Type*) [Field K]
  [Algebra k K]
  (c : NonabelianH1.Cocycle (AbsoluteGaloisGroup k) (GaloisPoints k B (SeparableClosure k)))
  (τ : SeparableClosure k →ₐ[k] SeparableClosure K)

/-- The class of `c` becomes trivial over `K` exactly when there is a point `y` of `G` over the
separable closure of `K` with `τ(c_σ) g(y) = y` for every `g` in the Galois group of `K`, where `σ`
is the restriction of `g` along `τ`. -/
private theorem baseChange_mk_eq_one_iff_exists_mul_eq :
    baseChange k B K (.mk c) = 1 ↔ ∃ y : WithConv (B →ₐ[k] SeparableClosure K),
      ∀ g : AbsoluteGaloisGroup K,
        AlgHom.mapValue τ ((GaloisPoints.equiv k B _).symm (c (absoluteGaloisGroupMap τ g))) *
          AlgHom.mapValue (g.toAlgHom.restrictScalars k) y = y := by
  let E : WithConv (B →ₐ[k] SeparableClosure K) ≃*
      GaloisPoints K (K ⊗[k] B) (SeparableClosure K) :=
    AlgHom.baseChangePointsMulEquiv.trans (GaloisPoints.equiv K (K ⊗[k] B) _)
  have hE (g : AbsoluteGaloisGroup K) (y : WithConv (B →ₐ[k] SeparableClosure K)) :
      E (AlgHom.mapValue (g.toAlgHom.restrictScalars k) y) = g • E y :=
    GaloisPoints.ext_one_tmul K fun b ↦ by simp [E]
  rw [baseChange_mk K τ, NonabelianH1.mk_eq_one_iff,
    (E.toEquiv.trans (Equiv.inv _)).surjective.exists]
  refine exists_congr fun y ↦ forall_congr' fun g ↦ ?_
  rw [← E.injective.eq_iff, _root_.map_mul, hE, NonabelianH1.Cocycle.map_apply,
    GaloisPoints.baseChange_apply]
  simp only [Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Equiv.inv_apply,
    inv_inv, smul_inv', eq_mul_inv_iff_mul_eq]
  -- `E` is the composite in `GaloisPoints.baseChange_apply`
  exact Iff.rfl

/-- A point of the torsor of `c` over `K` gives a point `y` of `G` over the separable closure of `K`
at which the functions invariant under the twisted action take values in `K`. Evaluation at `y` is
then equivariant for the twisted action. -/
private theorem exists_productMap_torsorTwistedAction_eq (p : c.torsorAlgebra →ₐ[k] K) :
    ∃ y : WithConv (B →ₐ[k] SeparableClosure K), ∀ (g : AbsoluteGaloisGroup K)
      (f : SeparableClosure k ⊗[k] B),
        Algebra.TensorProduct.productMap τ y.ofConv
          (c.torsorTwistedAction.ρ (absoluteGaloisGroupMap τ g) f) =
            g (Algebra.TensorProduct.productMap τ y.ofConv f) := by
  let Q : SeparableClosure k ⊗[k] B →ₐ[k] SeparableClosure K :=
    (Algebra.TensorProduct.productMap τ ((IsScalarTower.toAlgHom k K _).comp p)).comp
      (c.torsorTwistedAction.baseChangeEquiv.symm.toAlgHom.restrictScalars k)
  have hQ (s : SeparableClosure k) (b : c.torsorAlgebra) :
      Q (c.torsorTwistedAction.baseChangeEquiv (s ⊗ₜ b)) =
        τ s * algebraMap K (SeparableClosure K) (p b) := by
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply,
      AlgEquiv.symm_apply_apply, Algebra.TensorProduct.productMap_apply_tmul,
      AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]
  have hQy : Algebra.TensorProduct.productMap τ
      (Q.comp Algebra.TensorProduct.includeRight) = Q := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun s ↦ ?_) (AlgHom.ext fun b ↦ by simp)
    have h := hQ s 1
    rw [c.torsorTwistedAction.baseChangeEquiv_tmul, OneMemClass.coe_one, _root_.map_one,
      _root_.map_one, mul_one, ← Algebra.algebraMap_eq_smul_one] at h
    simpa using h.symm
  refine ⟨toConv (Q.comp Algebra.TensorProduct.includeRight), fun g f ↦ ?_⟩
  rw [ofConv_toConv, hQy]
  obtain ⟨x, rfl⟩ := c.torsorTwistedAction.baseChangeEquiv.surjective f
  rw [c.torsorTwistedAction.ρ_baseChangeEquiv]
  induction x with
  | add x y hx hy => simp only [smul_add, _root_.map_add, hx, hy]
  | tmul s b =>
    rw [ScalarAut.smul_tmul, hQ, hQ, _root_.map_mul, absoluteGaloisGroupMap_commutes,
      AlgEquiv.commutes]

/-- **A Galois cohomology class becomes trivial over `K` exactly when its torsor has a `K`-point.**
Here `K` is any extension field of `k`, and the torsor of the class of a cocycle `c` has the
coordinate algebra `c.torsorAlgebra`. -/
theorem baseChange_mk_eq_one_iff :
    baseChange k B K (.mk c) = 1 ↔ Nonempty (c.torsorAlgebra →ₐ[k] K) := by
  let τ : SeparableClosure k →ₐ[k] SeparableClosure K := IsSepClosed.lift
  have key (g : AbsoluteGaloisGroup K) := c.productMap_mapValue_mul_torsorTwistedAction
    (τ := τ) (σ := absoluteGaloisGroupMap τ g) (ψ := g.toAlgHom.restrictScalars k)
    (AlgHom.ext fun x ↦ (absoluteGaloisGroupMap_commutes τ g x).symm)
  rw [baseChange_mk_eq_one_iff_exists_mul_eq K c τ]
  constructor
  · -- The values of invariant functions at `y` are fixed by the Galois group of `K`.
    rintro ⟨y, hy⟩
    let P := (Algebra.TensorProduct.productMap τ y.ofConv).comp c.torsorAlgebra.val
    have hP (b : c.torsorAlgebra) :
        P b ∈ (IsScalarTower.toAlgHom k K (SeparableClosure K)).range := by
      refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (P b)).2 fun g ↦ ?_
      have h := key g y b
      rw [hy g, c.torsorTwistedAction.ρ_coe_invariants] at h
      exact h.symm
    exact ⟨(AlgEquiv.ofInjective _ (algebraMap K (SeparableClosure K)).injective).symm.toAlgHom.comp
      (P.codRestrict _ hP)⟩
  · -- Both sides give the same homomorphism on `kˢ ⊗ B`, as `ρ_σ` is surjective.
    rintro ⟨p⟩
    obtain ⟨y, hy⟩ := exists_productMap_torsorTwistedAction_eq K c τ p
    refine ⟨y, fun g ↦ WithConv.ext (AlgHom.ext fun b ↦ ?_)⟩
    obtain ⟨f, hf⟩ := (c.torsorTwistedAction.ρ (absoluteGaloisGroupMap τ g)).surjective (1 ⊗ₜ b)
    have h := (key g y f).trans (hy g f).symm
    rw [hf] at h
    simpa using h

end GaloisH1

end TauCeti
