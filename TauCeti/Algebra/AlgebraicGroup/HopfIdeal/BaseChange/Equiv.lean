/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange

/-!
# Transport of base-changed Hopf ideals along scalar equivalences

Given a `k`-algebra equivalence `e : K₁ ≃ₐ[k] K₂`, this file transports Hopf ideals of `K₁ ⊗[k] H`
to Hopf ideals of `K₂ ⊗[k] H` via `TauCeti.CommHopfAlgCat.mapBaseChangeHopfIdeal`. The intermediate
`K₁`-algebra structure on `K₂` is introduced locally inside the definition, so specializing to an
automorphism `σ : L ≃ₐ[k] L` (such as a Galois automorphism) produces no `Algebra L L` instance
diamond.

## Main declarations

* `TauCeti.CommHopfAlgCat.mapBaseChangeHopfIdeal`: transport of a Hopf ideal of `K₁ ⊗[k] H` to
  `K₂ ⊗[k] H` along a `k`-algebra equivalence `e : K₁ ≃ₐ[k] K₂`, without introducing a global
  `Algebra K₁ K₂` instance.
* `TauCeti.CommHopfAlgCat.mem_mapBaseChangeHopfIdeal_iff`: membership in the transported Hopf
  ideal is tested by applying `e.symm ⊗ id`.
* `TauCeti.CommHopfAlgCat.mapBaseChangeHopfIdealOrderIso`: transport of Hopf ideals along a
  `k`-algebra equivalence as an order isomorphism.
* `TauCeti.CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal`: transport carries the base
  change of a Hopf ideal `J` of `H` to its base change in the target scalar ring.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d, 2.a.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w x y

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k}

/-- Transport a Hopf ideal of `K₁ ⊗[k] H` to `K₂ ⊗[k] H` along a `k`-algebra equivalence
`e : K₁ ≃ₐ[k] K₂`.

The intermediate `K₁`-algebra structure on `K₂` is introduced locally inside the definition, so
specializing to an automorphism `σ : L ≃ₐ[k] L` produces no `Algebra L L` instance diamond. -/
noncomputable def mapBaseChangeHopfIdeal
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    HopfIdeal K₂ (baseChange (K := K₂) H) :=
  letI : Algebra K₁ K₂ := e.toRingHom.toAlgebra
  letI : IsScalarTower k K₁ K₂ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  (baseChangeHopfIdeal (K := K₂) I).comapOfSurjective
    (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K₁ H K₂).symm.toBialgHom
    (by
      simpa only [BialgEquiv.coe_toBialgHom] using
        EquivLike.surjective
          (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K₁ H K₂).symm)

/-- When `K₂` already carries a compatible `K₁`-algebra structure agreeing with `e : K₁ ≃ₐ[k] K₂`,
`mapBaseChangeHopfIdeal e I` is the pullback of `baseChangeHopfIdeal I` along the inverse
bialgebra tower comparison. -/
theorem mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerBialgEquiv
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂]
    [Algebra k K₁] [Algebra k K₂] [alg : Algebra K₁ K₂] [IsScalarTower k K₁ K₂]
    (e : K₁ ≃ₐ[k] K₂) (he : ∀ s : K₁, algebraMap K₁ K₂ s = e s)
    (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    mapBaseChangeHopfIdeal e I =
      (baseChangeHopfIdeal (K := K₂) I).comapOfSurjective
        (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K₁ H K₂).symm.toBialgHom
        (by
          simpa only [BialgEquiv.coe_toBialgHom] using
            EquivLike.surjective
              (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K₁ H K₂).symm) := by
  have halg : alg = e.toRingHom.toAlgebra := Algebra.algebra_ext _ _ he
  subst halg
  ext y
  rfl

/-- The underlying ideal of `mapBaseChangeHopfIdeal e I` is the ideal-theoretic image of `I`
under `e ⊗ id`. -/
@[simp]
theorem mapBaseChangeHopfIdeal_toIdeal
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    (mapBaseChangeHopfIdeal e I).toIdeal =
      I.toIdeal.map (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := k) (A₁ := H)) :
        K₁ ⊗[k] H →ₐ[k] K₂ ⊗[k] H) := by
  let _ : Algebra K₁ K₂ := e.toRingHom.toAlgebra
  let _ : IsScalarTower k K₁ K₂ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  let t := TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k K₁ H K₂
  let f : baseChange (K := K₂) (baseChange (K := K₁) H) ≃+* baseChange (K := K₂) H :=
    t.toAlgEquiv.toRingEquiv
  have hsymm :
      (t.symm.toBialgHom :
          baseChange (K := K₂) H →+* baseChange (K := K₂) (baseChange (K := K₁) H)) =
        (f.symm :
          baseChange (K := K₂) H →+* baseChange (K := K₂) (baseChange (K := K₁) H)) :=
    RingHom.ext fun _ ↦ rfl
  have hcomp :
      (f : baseChange (K := K₂) (baseChange (K := K₁) H) →+* baseChange (K := K₂) H).comp
          ((Algebra.TensorProduct.includeRight :
            K₁ ⊗[k] H →ₐ[K₁] K₂ ⊗[K₁] (K₁ ⊗[k] H)) :
            K₁ ⊗[k] H →+* K₂ ⊗[K₁] (K₁ ⊗[k] H)) =
        ((Algebra.TensorProduct.congr e (AlgEquiv.refl (R := k) (A₁ := H)) :
          K₁ ⊗[k] H →ₐ[k] K₂ ⊗[k] H) : K₁ ⊗[k] H →+* K₂ ⊗[k] H) := by
    refine RingHom.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [f, t, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    | add x y hx hy =>
      simpa only [RingHom.comp_apply, RingHom.coe_coe, map_add] using
        congrArg₂ (· + ·) hx hy
  calc
    (mapBaseChangeHopfIdeal e I).toIdeal
        = Ideal.map f (baseChangeHopfIdeal (K := K₂) I).toIdeal := by
          rw [mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerBialgEquiv e
              (fun _ ↦ rfl),
            HopfIdeal.comapOfSurjective_toIdeal, hsymm, Ideal.comap_symm]
    _ = I.toIdeal.map (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := k) (A₁ := H)) :
          K₁ ⊗[k] H →ₐ[k] K₂ ⊗[k] H) := by
          rw [baseChangeHopfIdeal_toIdeal]
          simpa only [RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
            hcomp] using
            I.toIdeal.map_map
              (Algebra.TensorProduct.includeRight :
                K₁ ⊗[k] H →ₐ[K₁] K₂ ⊗[K₁] (K₁ ⊗[k] H)).toRingHom
              f.toRingHom

/-- An element `e ⊗ id` applied to `x ∈ K₁ ⊗[k] H` lies in `mapBaseChangeHopfIdeal e I` exactly
when `x ∈ I`. -/
@[simp high]
theorem mem_mapBaseChangeHopfIdeal_map_iff
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (baseChange (K := K₁) H)) (x : K₁ ⊗[k] H) :
    TensorProduct.map e.toLinearMap LinearMap.id x ∈ mapBaseChangeHopfIdeal e I ↔ x ∈ I := by
  rw [← HopfIdeal.mem_toIdeal, mapBaseChangeHopfIdeal_toIdeal, ← HopfIdeal.mem_toIdeal]
  exact Ideal.apply_mem_of_equiv_iff
    (f := (Algebra.TensorProduct.congr e
      (AlgEquiv.refl (R := k) (A₁ := H))).toRingEquiv)

/-- Membership in `mapBaseChangeHopfIdeal e I` is tested by applying `e.symm ⊗ id`. -/
@[simp]
theorem mem_mapBaseChangeHopfIdeal_iff
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (baseChange (K := K₁) H)) (y : K₂ ⊗[k] H) :
    y ∈ mapBaseChangeHopfIdeal e I ↔
      TensorProduct.map e.symm.toLinearMap LinearMap.id y ∈ I := by
  rw [← HopfIdeal.mem_toIdeal, mapBaseChangeHopfIdeal_toIdeal, ← HopfIdeal.mem_toIdeal]
  exact (Ideal.symm_apply_mem_of_equiv_iff
    (f := (Algebra.TensorProduct.congr e
      (AlgEquiv.refl (R := k) (A₁ := H))).toRingEquiv)).symm

/-- When `K₂` already carries a compatible `K₁`-algebra structure agreeing with `e : K₁ ≃ₐ[k] K₂`,
`mapBaseChangeHopfIdeal e I` is the pullback of `baseChangeHopfIdeal I` along the inverse
categorical tower comparison. -/
theorem mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso
    {K₁ : Type v} {K₂ : Type w} [CommRing K₁] [CommRing K₂]
    [Algebra k K₁] [Algebra k K₂] [Algebra K₁ K₂] [IsScalarTower k K₁ K₂]
    (e : K₁ ≃ₐ[k] K₂) (he : ∀ s : K₁, algebraMap K₁ K₂ s = e s)
    (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    mapBaseChangeHopfIdeal e I =
      (baseChangeHopfIdeal (K := K₂) I).comapOfSurjective
        (baseChangeTowerIso (E := K₁) k K₂ H).inv.hom
        (ConcreteCategory.bijective_of_isIso
          (baseChangeTowerIso (E := K₁) k K₂ H).inv).2 := by
  rw [mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerBialgEquiv e he]
  ext y
  rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_comapOfSurjective, hom_baseChangeTowerIso_inv]

/-- Transporting Hopf ideals along an algebra equivalence is monotone. -/
theorem mapBaseChangeHopfIdeal_mono
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) {I₁ I₂ : HopfIdeal K₁ (baseChange (K := K₁) H)} (h : I₁ ≤ I₂) :
    mapBaseChangeHopfIdeal e I₁ ≤ mapBaseChangeHopfIdeal e I₂ := by
  rw [← HopfIdeal.toIdeal_le_toIdeal, mapBaseChangeHopfIdeal_toIdeal,
    mapBaseChangeHopfIdeal_toIdeal]
  exact Ideal.map_mono (HopfIdeal.toIdeal_le_toIdeal.mpr h)

/-- Transport along the identity equivalence fixes every Hopf ideal. -/
@[simp]
theorem mapBaseChangeHopfIdeal_refl
    {K : Type w} [CommRing K] [Algebra k K]
    (I : HopfIdeal K (baseChange (K := K) H)) :
    mapBaseChangeHopfIdeal (AlgEquiv.refl (R := k) (A₁ := K)) I = I := by
  refine HopfIdeal.ext fun y ↦ ?_
  rw [← HopfIdeal.mem_toIdeal, mapBaseChangeHopfIdeal_toIdeal,
    Algebra.TensorProduct.congr_refl, AlgEquiv.refl_toAlgHom, AlgHom.id_toRingHom, Ideal.map_id,
    HopfIdeal.mem_toIdeal]

/-- Transport along a composite algebra equivalence is the composition of transports. -/
@[simp]
theorem mapBaseChangeHopfIdeal_trans
    {K₁ : Type w} {K₂ : Type x} {K₃ : Type y} [CommRing K₁] [CommRing K₂] [CommRing K₃]
    [Algebra k K₁] [Algebra k K₂] [Algebra k K₃]
    (e₁ : K₁ ≃ₐ[k] K₂) (e₂ : K₂ ≃ₐ[k] K₃) (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    mapBaseChangeHopfIdeal (e₁.trans e₂) I =
      mapBaseChangeHopfIdeal e₂ (mapBaseChangeHopfIdeal e₁ I) := by
  have hrefl :
      (AlgEquiv.refl (R := k) (A₁ := H)).trans (AlgEquiv.refl (R := k) (A₁ := H)) =
        AlgEquiv.refl := by
    ext x
    rfl
  have h : (mapBaseChangeHopfIdeal (e₁.trans e₂) I).toIdeal =
      (mapBaseChangeHopfIdeal e₂ (mapBaseChangeHopfIdeal e₁ I)).toIdeal := by
    rw [mapBaseChangeHopfIdeal_toIdeal, mapBaseChangeHopfIdeal_toIdeal,
      mapBaseChangeHopfIdeal_toIdeal, Ideal.map_mapₐ, ← hrefl,
      Algebra.TensorProduct.congr_trans]
    rfl
  exact HopfIdeal.ext fun y ↦ by rw [← HopfIdeal.mem_toIdeal, h, HopfIdeal.mem_toIdeal]

/-- Transport along `e` followed by transport along `e.symm` recovers the original Hopf ideal. -/
@[simp]
theorem mapBaseChangeHopfIdeal_symm_mapBaseChangeHopfIdeal
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    mapBaseChangeHopfIdeal e.symm (mapBaseChangeHopfIdeal e I) = I := by
  rw [← mapBaseChangeHopfIdeal_trans, AlgEquiv.self_trans_symm, mapBaseChangeHopfIdeal_refl]

/-- Transport along `e.symm` followed by transport along `e` recovers the original Hopf ideal. -/
@[simp]
theorem mapBaseChangeHopfIdeal_mapBaseChangeHopfIdeal_symm
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₂ (baseChange (K := K₂) H)) :
    mapBaseChangeHopfIdeal e (mapBaseChangeHopfIdeal e.symm I) = I := by
  rw [← mapBaseChangeHopfIdeal_trans, AlgEquiv.symm_trans_self, mapBaseChangeHopfIdeal_refl]

/-- Transport of Hopf ideals along a `k`-algebra equivalence `e : K₁ ≃ₐ[k] K₂` as an order
isomorphism. -/
noncomputable def mapBaseChangeHopfIdealOrderIso
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) :
    HopfIdeal K₁ (baseChange (K := K₁) H) ≃o HopfIdeal K₂ (baseChange (K := K₂) H) :=
  Equiv.toOrderIso
    { toFun := mapBaseChangeHopfIdeal e
      invFun := mapBaseChangeHopfIdeal e.symm
      left_inv := mapBaseChangeHopfIdeal_symm_mapBaseChangeHopfIdeal e
      right_inv := mapBaseChangeHopfIdeal_mapBaseChangeHopfIdeal_symm e }
    (fun _ _ h ↦ mapBaseChangeHopfIdeal_mono e h)
    (fun _ _ h ↦ mapBaseChangeHopfIdeal_mono e.symm h)

/-- Applying `mapBaseChangeHopfIdealOrderIso` is `mapBaseChangeHopfIdeal`. -/
@[simp]
theorem mapBaseChangeHopfIdealOrderIso_apply
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    mapBaseChangeHopfIdealOrderIso (H := H) e I = mapBaseChangeHopfIdeal e I := by
  rfl

/-- Transport along a `k`-algebra equivalence preserves and reflects containment of Hopf ideals. -/
@[simp]
theorem mapBaseChangeHopfIdeal_le_mapBaseChangeHopfIdeal_iff
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I J : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    mapBaseChangeHopfIdeal e I ≤ mapBaseChangeHopfIdeal e J ↔ I ≤ J :=
  (mapBaseChangeHopfIdealOrderIso (H := H) e).le_iff_le

/-- Transport along a `k`-algebra equivalence preserves suprema of Hopf ideals, that is,
intersections of closed subgroups. -/
@[simp]
theorem mapBaseChangeHopfIdeal_sup
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (I J : HopfIdeal K₁ (baseChange (K := K₁) H)) :
    mapBaseChangeHopfIdeal e (I ⊔ J) = mapBaseChangeHopfIdeal e I ⊔ mapBaseChangeHopfIdeal e J :=
  (mapBaseChangeHopfIdealOrderIso (H := H) e).map_sup I J

/-- The inverse of `mapBaseChangeHopfIdealOrderIso` is transport along `e.symm`. -/
@[simp]
theorem mapBaseChangeHopfIdealOrderIso_symm
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) :
    (mapBaseChangeHopfIdealOrderIso (H := H) e).symm =
      mapBaseChangeHopfIdealOrderIso e.symm := by
  rfl

/-- The order isomorphism induced by `AlgEquiv.refl` is `OrderIso.refl`. -/
@[simp]
theorem mapBaseChangeHopfIdealOrderIso_refl
    {K : Type w} [CommRing K] [Algebra k K] :
    mapBaseChangeHopfIdealOrderIso (H := H) (AlgEquiv.refl (R := k) (A₁ := K)) =
      OrderIso.refl _ := by
  refine OrderIso.ext (funext fun I ↦ ?_)
  rw [OrderIso.coe_refl, id_eq, mapBaseChangeHopfIdealOrderIso_apply,
    mapBaseChangeHopfIdeal_refl]

/-- The order isomorphism respects composition of algebra equivalences. -/
@[simp]
theorem mapBaseChangeHopfIdealOrderIso_trans
    {K₁ : Type w} {K₂ : Type x} {K₃ : Type y} [CommRing K₁] [CommRing K₂] [CommRing K₃]
    [Algebra k K₁] [Algebra k K₂] [Algebra k K₃]
    (e₁ : K₁ ≃ₐ[k] K₂) (e₂ : K₂ ≃ₐ[k] K₃) :
    mapBaseChangeHopfIdealOrderIso (H := H) (e₁.trans e₂) =
      (mapBaseChangeHopfIdealOrderIso e₁).trans (mapBaseChangeHopfIdealOrderIso e₂) := by
  refine OrderIso.ext (funext fun I ↦ ?_)
  rw [OrderIso.trans_apply, mapBaseChangeHopfIdealOrderIso_apply,
    mapBaseChangeHopfIdealOrderIso_apply, mapBaseChangeHopfIdealOrderIso_apply,
    mapBaseChangeHopfIdeal_trans]

/-- Transport carries the base change of a Hopf ideal `J` of `H` to its base change in the
target scalar ring. -/
@[simp]
theorem mapBaseChangeHopfIdeal_baseChangeHopfIdeal
    {K₁ : Type w} {K₂ : Type x} [CommRing K₁] [CommRing K₂] [Algebra k K₁] [Algebra k K₂]
    (e : K₁ ≃ₐ[k] K₂) (J : HopfIdeal k H) :
    mapBaseChangeHopfIdeal e (baseChangeHopfIdeal (K := K₁) J) =
      baseChangeHopfIdeal (K := K₂) J := by
  ext y
  rw [mem_mapBaseChangeHopfIdeal_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ map_mem_baseChangeHopfIdeal J e.symm.toAlgHom hy⟩
  have h := map_mem_baseChangeHopfIdeal J e.toAlgHom hy
  have hcomp : e.toAlgHom.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun a ↦ e.apply_symm_apply a
  rwa [← LinearMap.comp_apply, ← TensorProduct.map_comp, hcomp, LinearMap.id_comp,
    TensorProduct.map_id, LinearMap.id_apply] at h

end TauCeti.CommHopfAlgCat
