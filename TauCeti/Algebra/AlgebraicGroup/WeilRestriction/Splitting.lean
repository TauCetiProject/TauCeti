/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
public import TauCeti.RingTheory.TotallySplit
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso

/-!
# The splitting of the Weil restriction of an affine group

Let `B` be a finite projective algebra over a commutative ring `K`, and let `Ω` be a field over `K`
such that `Ω ⊗[K] B` is a finite product of copies of `Ω`. For instance, `B / K` is a finite
separable field extension and `Ω` is a separably closed field containing `K`. For an affine group
`G` over `B`, with coordinate Hopf algebra `H`, this file proves that
`(Res_{B/K} G)_Ω ≅ ∏ τ, G_τ` as affine groups over `Ω`. Here `τ` runs through the `K`-algebra
homomorphisms `B → Ω` and `G_τ` is the conjugate of `G` along `τ`, that is, its base change along
`τ`.

The projection to the factor `τ` is the base change of the universal point
`H → B ⊗[K] WeilRestriction K B H` along `τ`, hence a homomorphism of groups. On points with
values in an `Ω`-algebra `T` the projections together are the decomposition
`TauCeti.Algebra.IsFiniteSplit.algHomTensorProductEquivPi` of the maps `H → B ⊗[K] T`, hence a
bijection, and the isomorphism follows by the Yoneda lemma. The isomorphism of underlying algebras,
in terms of `PiTensorProduct`, is `TauCeti.Algebra.WeilRestriction.baseChangeSplittingAlgEquiv`.

## Main definitions

* `TauCeti.CommHopfAlgCat.conjugate`: the conjugate of an affine group along an embedding.
* `TauCeti.CommHopfAlgCat.conjugateInclude`: the inclusion of the coordinate algebra of a group into
  that of its conjugate.
* `TauCeti.CommHopfAlgCat.baseChangeWeilRestrictionIso`: the splitting of a Weil restriction.

## Main results

* `TauCeti.CommHopfAlgCat.baseChangeWeilRestrictionIso_inv_includeFactor_conjugateInclude`: the
  projections to the conjugates in terms of the universal point.
* `iteratedTensorProductPointsMulEquiv_mapDomain_baseChangeWeilRestrictionIso_inv`, in the same
  namespace: the splitting on points.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. II*, Publ. Math. IHÉS 60 (1984),
  §1.5.
-/

public section

open CategoryTheory WithConv
open CommHopfAlgCat (iteratedTensorProduct includeFactor iteratedTensorProductDesc
  iteratedTensorProductPointsMulEquiv)
open scoped TensorProduct

universe u v w x

namespace TauCeti.CommHopfAlgCat

section Conjugate

variable {K : Type u} {B : Type w} {Ω : Type x} [CommRing K] [CommRing B] [CommRing Ω]
  [Algebra K B] [Algebra K Ω]

/-- The coordinate Hopf algebra `Ω ⊗[B] H` of the **conjugate** of an affine group over `B` along a
homomorphism `τ : B → Ω`: its base change to `Ω`, where `Ω` is a `B`-algebra through `τ`. -/
noncomputable abbrev conjugate (τ : B →ₐ[K] Ω) (H : _root_.CommHopfAlgCat.{v} B) :
    _root_.CommHopfAlgCat.{max x v} Ω :=
  letI := (τ : B →+* Ω).toAlgebra
  baseChange (K := Ω) H

/-- The inclusion `H → Ω ⊗[B] H`, `h ↦ 1 ⊗ h`, of the coordinate algebra of an affine group into
that of its conjugate along `τ`. It is semilinear along `τ`. -/
noncomputable def conjugateInclude (τ : B →ₐ[K] Ω) (H : _root_.CommHopfAlgCat.{v} B) :
    H →+* conjugate τ H :=
  letI := (τ : B →+* Ω).toAlgebra
  (Algebra.TensorProduct.includeRight : H →ₐ[B] Ω ⊗[B] H).toRingHom

/-- The inclusion into the conjugate in terms of the tensor product. -/
theorem conjugateInclude_apply (τ : B →ₐ[K] Ω) (H : _root_.CommHopfAlgCat.{v} B) (h : H) :
    letI := (τ : B →+* Ω).toAlgebra
    conjugateInclude τ H h = (1 : Ω) ⊗ₜ[B] h :=
  (rfl)

/-- The inclusion into the conjugate sends a scalar `b` to the scalar `τ b`. -/
@[simp]
theorem conjugateInclude_algebraMap (τ : B →ₐ[K] Ω) (H : _root_.CommHopfAlgCat.{v} B) (b : B) :
    conjugateInclude τ H (algebraMap B H b) = algebraMap Ω (conjugate τ H) (τ b) :=
  letI := (τ : B →+* Ω).toAlgebra
  (Algebra.TensorProduct.includeRight : H →ₐ[B] Ω ⊗[B] H).commutes b

/-- Two algebra maps out of a conjugate are equal if they agree on the image of `H`. -/
theorem conjugate_algHom_ext {τ : B →ₐ[K] Ω} {H : _root_.CommHopfAlgCat.{v} B} {T : Type*}
    [Semiring T] [Algebra Ω T] {f g : conjugate τ H →ₐ[Ω] T}
    (h : ∀ x, f (conjugateInclude τ H x) = g (conjugateInclude τ H x)) : f = g := by
  let _ := (τ : B →+* Ω).toAlgebra
  let _ : Algebra B T := Algebra.compHom T (algebraMap B Ω)
  have : IsScalarTower B Ω T := .of_algebraMap_eq' rfl
  exact Algebra.TensorProduct.ext_ring (AlgHom.ext h)

end Conjugate

variable (K : Type u) (B : Type w) (Ω : Type u) [CommRing K] [CommRing B]
  [Algebra K B] [Module.Finite K B] [Module.Projective K B] [Field Ω] [Algebra K Ω]
  (H : _root_.CommHopfAlgCat.{u} B)

/-- The coordinate map of the projection `(Res_{B/K} G)_Ω → G_τ`: the base change along `τ` of the
universal point of the Weil restriction. -/
private noncomputable def conjugateProjection (τ : B →ₐ[K] Ω) :
    conjugate τ H ⟶ baseChange (K := Ω) (.of K (Algebra.WeilRestriction K B H)) :=
  letI := (τ : B →+* Ω).toAlgebra
  haveI : IsScalarTower K B Ω := .of_algebraMap_eq fun x ↦ (τ.commutes x).symm
  _root_.CommHopfAlgCat.ofHom <|
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv K B
      (Algebra.WeilRestriction K B H) Ω).toBialgHom.comp
      (_root_.Bialgebra.TensorProduct.map (.id Ω Ω)
        (Algebra.WeilRestriction.universalPointBialgHom K B H))

private theorem conjugateProjection_conjugateInclude (τ : B →ₐ[K] Ω) (h : H) :
    (conjugateProjection K B Ω H τ).hom (conjugateInclude τ H h) =
      Algebra.TensorProduct.map τ (.id K _) (Algebra.WeilRestriction.universalPoint K B H h) := by
  let _ := (τ : B →+* Ω).toAlgebra
  have : IsScalarTower K B Ω := .of_algebraMap_eq fun x ↦ (τ.commutes x).symm
  have hτ : IsScalarTower.toAlgHom K B Ω = τ := AlgHom.ext fun _ ↦ rfl
  rw [conjugateInclude_apply]
  simp [conjugateProjection, hτ]

variable [_root_.Algebra.IsFiniteSplit Ω (Ω ⊗[K] B)]

/-- The product of the projections of `(Res_{B/K} G)_Ω` to the conjugates of `G`. -/
private noncomputable def splittingHom :
    haveI := Algebra.IsFiniteSplit.finite_algHom K Ω B
    iteratedTensorProduct Ω (fun τ : B →ₐ[K] Ω ↦ conjugate τ H) ⟶
      baseChange (K := Ω) (.of K (Algebra.WeilRestriction K B H)) :=
  haveI := Algebra.IsFiniteSplit.finite_algHom K Ω B
  iteratedTensorProductDesc Ω _ (conjugateProjection K B Ω H)

private theorem iteratedTensorProductPointsMulEquiv_mapDomain_splittingHom {T : Type v}
    [CommRing T] [Algebra K T] [Algebra Ω T] [IsScalarTower K Ω T]
    (p : WithConv (Ω ⊗[K] Algebra.WeilRestriction K B H →ₐ[Ω] T)) (τ : B →ₐ[K] Ω) (h : H) :
    haveI := Algebra.IsFiniteSplit.finite_algHom K Ω B
    (iteratedTensorProductPointsMulEquiv Ω (.of Ω T) (fun τ : B →ₐ[K] Ω ↦ conjugate τ H)
        (BialgHom.mapDomain (splittingHom K B Ω H).hom p) τ).ofConv (conjugateInclude τ H h) =
      (Algebra.IsFiniteSplit.algHomTensorProductEquivPi K Ω B H T
        (Algebra.WeilRestriction.homEquiv K B H T
          ((p.ofConv.restrictScalars K).comp Algebra.TensorProduct.includeRight)) τ : H →+* T)
        h := by
  have := Algebra.IsFiniteSplit.finite_algHom K Ω B
  let _ := (τ : B →+* Ω).toAlgebra
  refine (DFunLike.congr_fun (congrArg ofConv <|
    CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_mapDomain_iteratedTensorProductDesc
      Ω (.of Ω T) _ (conjugateProjection K B Ω H) p τ) _).trans <|
    (BialgHom.mapDomain_apply_apply (conjugateProjection K B Ω H τ).hom p _).trans ?_
  rw [conjugateProjection_conjugateInclude, Algebra.IsFiniteSplit.algHomTensorProductEquivPi_apply,
    Algebra.WeilRestriction.homEquiv_apply, AlgHom.comp_apply]
  induction Algebra.WeilRestriction.universalPoint K B H h with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b r =>
    simpa [TensorProduct.smul_tmul', Algebra.smul_def] using map_smul p.ofConv (τ b) (1 ⊗ₜ r)

private theorem bijective_mapDomain_splittingHom (A : CommAlgCat.{u} Ω) :
    Function.Bijective (BialgHom.mapDomain (A := A) (splittingHom K B Ω H).hom) := by
  have := Algebra.IsFiniteSplit.finite_algHom K Ω B
  let e := iteratedTensorProductPointsMulEquiv Ω A (fun τ : B →ₐ[K] Ω ↦ conjugate τ H)
  refine (e.bijective.of_comp_iff' _).mp ?_
  let _ : Algebra K A := Algebra.compHom A (algebraMap K Ω)
  have : IsScalarTower K Ω A := .of_algebraMap_eq' rfl
  have he := iteratedTensorProductPointsMulEquiv_mapDomain_splittingHom K B Ω H (T := A)
  let E := Algebra.IsFiniteSplit.algHomTensorProductEquivPi K Ω B H A
  refine ⟨fun p q hpq ↦ ?_, fun g ↦ ?_⟩
  · -- A point of the extended Weil restriction is determined by its restriction to the Weil
    -- restriction, hence by the family of its components.
    refine WithConv.ext (Algebra.TensorProduct.ext_ring ?_)
    refine (Algebra.WeilRestriction.homEquiv K B H A).injective <| E.injective <|
      funext fun τ ↦ Subtype.ext <| RingHom.ext fun h ↦ ?_
    exact (he p τ h).symm.trans <|
      (DFunLike.congr_fun (congrArg ofConv (congrFun hpq τ)) _).trans (he q τ h)
  · -- Restrict every component to a ring homomorphism on `H` and assemble the family.
    let c (τ : B →ₐ[K] Ω) :
        {c : H →+* A // c.comp (algebraMap B H) = (algebraMap Ω A).comp τ} :=
      ⟨(g τ).ofConv.toRingHom.comp (conjugateInclude τ H), RingHom.ext fun b ↦
        (congrArg (g τ).ofConv (conjugateInclude_algebraMap τ H b)).trans
          ((g τ).ofConv.commutes (τ b))⟩
    let r := (Algebra.WeilRestriction.homEquiv K B H A).symm (E.symm c)
    refine ⟨toConv (AlgHom.liftEquiv K Ω _ A r), funext fun τ ↦ ?_⟩
    refine WithConv.ext (conjugate_algHom_ext fun h ↦ (he _ τ h).trans ?_)
    have hr : ((AlgHom.liftEquiv K Ω _ A r).restrictScalars K).comp
        Algebra.TensorProduct.includeRight = r := (AlgHom.liftEquiv K Ω _ A).symm_apply_apply r
    rw [ofConv_toConv, hr, Equiv.apply_symm_apply]
    exact congrArg (fun c ↦ (c τ : H →+* A) h) (E.apply_symm_apply c)

private theorem isIso_splittingHom : IsIso (splittingHom K B Ω H) :=
  isIso_of_bijective_points _ fun A _ _ ↦ by
    simpa only [← BialgHom.mapDomain_apply] using
      bijective_mapDomain_splittingHom K B Ω H (.of Ω A)

/-- **The splitting of a Weil restriction.** If `Ω ⊗[K] B` is a finite product of copies of the
field `Ω`, then the Weil restriction `Res_{B/K} G` of an affine group `G` over `B` becomes over `Ω`
the product of the conjugates of `G` along the `K`-algebra homomorphisms `B → Ω`. -/
noncomputable def baseChangeWeilRestrictionIso :
    haveI := Algebra.IsFiniteSplit.finite_algHom K Ω B
    baseChange (K := Ω) (.of K (Algebra.WeilRestriction K B H)) ≅
      iteratedTensorProduct Ω (fun τ : B →ₐ[K] Ω ↦ conjugate τ H) :=
  haveI := isIso_splittingHom K B Ω H
  (asIso (splittingHom K B Ω H)).symm

/-- The projection of `(Res_{B/K} G)_Ω` to the conjugate `G_τ` sends a function `h` on `G` to the
image of its value `universalPoint K B H h` under `τ`. -/
@[simp↓]
theorem baseChangeWeilRestrictionIso_inv_includeFactor_conjugateInclude (τ : B →ₐ[K] Ω) (h : H) :
    haveI := Algebra.IsFiniteSplit.finite_algHom K Ω B
    (baseChangeWeilRestrictionIso K B Ω H).inv.hom
        ((includeFactor Ω (fun τ : B →ₐ[K] Ω ↦ conjugate τ H) τ).hom (conjugateInclude τ H h)) =
      Algebra.TensorProduct.map τ (.id K _)
        (Algebra.WeilRestriction.universalPoint K B H h) := by
  have := Algebra.IsFiniteSplit.finite_algHom K Ω B
  rw [← conjugateProjection_conjugateInclude]
  exact congr($(CommHopfAlgCat.includeFactor_iteratedTensorProductDesc Ω _
    (conjugateProjection K B Ω H) τ).hom _)

/-- **The splitting on points.** Let `T` be an algebra over `Ω`. A `T`-valued point `p` of
`Res_{B/K} G` is a map `H → B ⊗[K] T`. The component of `p` at `τ` is the composite of this map
with `B ⊗[K] T → T`, `b ⊗ t ↦ τ b * t`. -/
@[simp↓]
theorem iteratedTensorProductPointsMulEquiv_mapDomain_baseChangeWeilRestrictionIso_inv {T : Type v}
    [CommRing T] [Algebra K T] [Algebra Ω T] [IsScalarTower K Ω T]
    (p : WithConv (Ω ⊗[K] Algebra.WeilRestriction K B H →ₐ[Ω] T)) (τ : B →ₐ[K] Ω) (h : H) :
    haveI := Algebra.IsFiniteSplit.finite_algHom K Ω B
    (iteratedTensorProductPointsMulEquiv Ω (.of Ω T) (fun τ : B →ₐ[K] Ω ↦ conjugate τ H)
        (BialgHom.mapDomain (baseChangeWeilRestrictionIso K B Ω H).inv.hom p) τ).ofConv
          (conjugateInclude τ H h) =
      (Algebra.IsFiniteSplit.algHomTensorProductEquivPi K Ω B H T
        (Algebra.WeilRestriction.homEquiv K B H T
          ((p.ofConv.restrictScalars K).comp Algebra.TensorProduct.includeRight)) τ : H →+* T) h :=
  iteratedTensorProductPointsMulEquiv_mapDomain_splittingHom K B Ω H p τ h

end TauCeti.CommHopfAlgCat
