/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.LocallyConstant
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Connected
import TauCeti.Topology.LocallyConstant.Connected

/-!
# Points of the semidirect product with a finite constant group in an arbitrary algebra

Let a finite group `Γ` act on a commutative Hopf algebra `H` over `R` by `ρ : Γ →* Aut H`, and let
`J = Spec H ⋊ Γ_R`. The points of the constant group `Γ_R` in an `R`-algebra `A` are the locally
constant maps from `Spec A` to `Γ`. So the points of `J` in `A` are the pairs of a point of `Spec H`
in `A` and a locally constant map `Spec A → Γ`, and such a map acts on `H(A)` by a different element
of `Γ` on each piece of `Spec A` on which it is constant. This file gives the resulting isomorphism
`J(A) ≃* H(A) ⋊ LocallyConstant (Spec A) Γ` for every `A`, natural in `A`.

The abstract semidirect product `H(A) ⋊ Γ` consists of the points whose locally constant map is
constant. The homomorphism `semidirectPoint` from it to `J(A)` is bijective only if `Spec A` is
connected or `Γ` is trivial. For example, if `H` is the dual group of a reductive group and `Γ` is
the Galois group of a splitting field, then the points of the finite form of the L-group in `A` are
in general not `H(A) ⋊ Γ`.

The projection `J → Γ_R` has the kernel `Spec H`, which is
`TauCeti.GrpObj.Action.ker_mapDomain_coordinateRightHom` on points. If `Spec H` is connected, then
`Γ_R` is the component group of `J`, in the sense that every homomorphism from `J` to a finite
constant group factors uniquely through `Γ_R`.

## Main definitions

* `TauCeti.ConstantGroup.locallyConstantAction`: the action of the locally constant maps from
  `Spec A` to `Γ` on the points of `Spec H` in `A`.
* `TauCeti.ConstantGroup.semidirectPointsEquivLocallyConstant`: the isomorphism of `J(A)` with the
  semidirect product for this action.

## Main results

* `TauCeti.ConstantGroup.ofConv_locallyConstantAction_apply`: the action is the combination of the
  actions of the elements of `Γ` with the idempotents of the fibres.
* `TauCeti.ConstantGroup.mapValue_locallyConstantAction` and
  `TauCeti.ConstantGroup.semidirectPointsEquivLocallyConstant_mapValue`: naturality in `A`.
* `TauCeti.ConstantGroup.semidirectPoint_mk_left_of_right_eq_const`: a point with a constant map to
  `Γ` comes from `H(A) ⋊ Γ`.
* `TauCeti.ConstantGroup.mem_range_semidirectPoint_iff`: the points in the image of `H(A) ⋊ Γ`.
* `TauCeti.ConstantGroup.semidirectPoint_injective_iff`,
  `TauCeti.ConstantGroup.semidirectPoint_surjective_iff` and
  `TauCeti.ConstantGroup.semidirectPoint_bijective_iff`: when `H(A) ⋊ Γ` is all of `J(A)`.
* `TauCeti.ConstantGroup.coordinateRightHom_comp_bijective`: the component group.

## References

* [Stacks Project, Tag 03YW](https://stacks.math.columbia.edu/tag/03YW), for the points of a
  constant group scheme.
* A. Borel, *Automorphic L-functions*, §2, for the L-group.
-/

public section

open CategoryTheory Opposite PrimeSpectrum WithConv
open scoped CategoryTheory.MonObj TensorProduct

namespace TauCeti.ConstantGroup

open TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] {Γ : Type u} [Finite Γ] [Group Γ]
variable {H : _root_.CommHopfAlgCat.{u} R} (ρ : Γ →* Aut H)
variable (A : Type u) [CommRing A] [Algebra R A]

/-- **The action of locally constant maps.** The locally constant maps from `Spec A` to `Γ` are the
points of `Γ_R` in `A`, and act on the points of `Spec H` in `A` by the action of the constant group
scheme `Γ_R` on `Spec H`. -/
def locallyConstantAction :
    LocallyConstant (PrimeSpectrum A) Γ →* MulAut (WithConv (H →ₐ[R] A)) :=
  (MulAut.congr (CommHopfAlgCat.grpObjPointsMulEquiv H (op (.of R A)))).toMonoidHom.comp <|
    ((action ρ).toMulAutHom (op (.of R A))).comp <|
      ((CommHopfAlgCat.grpObjPointsMulEquiv (.of R (coordinateRing R Γ))
        (op (.of R A))).trans pointsEquivLocallyConstant).symm.toMonoidHom

variable {A}

/-- A locally constant map acts through the coaction `H → O(Γ_R) ⊗ H`. -/
theorem ofConv_locallyConstantAction (c : LocallyConstant (PrimeSpectrum A) Γ)
    (n : WithConv (H →ₐ[R] A)) :
    (locallyConstantAction ρ A c n).ofConv =
      (Algebra.TensorProduct.productMap ((pointsEquivLocallyConstant (R := R)).symm c).ofConv
        n.ofConv).comp (coaction ρ) := by
  have h : locallyConstantAction ρ A c n =
      CommHopfAlgCat.grpObjPointsMulEquiv H (op (.of R A)) ((action ρ).act
        ((CommHopfAlgCat.grpObjPointsMulEquiv (.of R (coordinateRing R Γ)) (op (.of R A))).symm
          ((pointsEquivLocallyConstant (R := R)).symm c))
        ((CommHopfAlgCat.grpObjPointsMulEquiv H (op (.of R A))).symm n)) := by
    simp [locallyConstantAction]
  rw [h, CommHopfAlgCat.grpObjPointsMulEquiv_apply, action_act_unop_hom,
    CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply,
    CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply, opEquiv_symm_apply, opEquiv_symm_apply]
  simp only [Quiver.Hom.unop_op, CommAlgCat.hom_ofHom]

/-- A locally constant map `c` acts as `γ` on the piece of `Spec A` on which `c` has the value `γ`.
The idempotents of `A` that belong to these pieces are the fibre idempotents of `c`. -/
theorem ofConv_locallyConstantAction_apply [Fintype Γ] (c : LocallyConstant (PrimeSpectrum A) Γ)
    (n : WithConv (H →ₐ[R] A)) (h : H) :
    (locallyConstantAction ρ A c n).ofConv h =
      ∑ γ, fiberIdempotent c.isLocallyConstant γ * (pointsAction ρ A γ n).ofConv h := by
  rw [ofConv_locallyConstantAction, AlgHom.comp_apply, Algebra.TensorProduct.productMap_eq_lift,
    lift_eq_sum_left]
  simp

/-- The action of locally constant maps is natural in the algebra of values. -/
theorem mapValue_locallyConstantAction {B : Type u} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (c : LocallyConstant (PrimeSpectrum A) Γ) (n : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue φ (locallyConstantAction ρ A c n) =
      locallyConstantAction ρ B (c.comap ⟨comap φ.toRingHom, continuous_comap _⟩)
        (AlgHom.mapValue φ n) := by
  classical
  have := Fintype.ofFinite Γ
  ext h
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    ofConv_locallyConstantAction_apply, ofConv_locallyConstantAction_apply, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_mul, ← map_fiberIdempotent_comap, ← mapValue_pointsAction]
  simp

/-- A constant map acts as its value. -/
@[simp]
theorem locallyConstantAction_const (γ : Γ) :
    locallyConstantAction ρ A (.const _ γ) = pointsAction ρ A γ := by
  classical
  have := Fintype.ofFinite Γ
  ext n h
  have h1 : fiberIdempotent (LocallyConstant.const (PrimeSpectrum A) γ).isLocallyConstant γ = 1 :=
    (fiberIdempotent_eq_one_iff _).mpr fun _ ↦ rfl
  have h0 (γ' : Γ) (hne : γ' ≠ γ) :
      fiberIdempotent (LocallyConstant.const (PrimeSpectrum A) γ).isLocallyConstant γ' = 0 :=
    (fiberIdempotent_eq_zero_iff _).mpr fun ⟨_, hp⟩ ↦ hne hp.symm
  rw [ofConv_locallyConstantAction_apply, Finset.sum_eq_single γ (fun γ' _ hne ↦ by
    rw [h0 γ' hne, zero_mul]) (by simp), h1, one_mul]

variable (A) in
/-- **The points of the semidirect product in an arbitrary algebra.** The points of `Spec H ⋊ Γ_R`
in `A` are the semidirect product of the points of `Spec H` in `A` and the locally constant maps
from `Spec A` to `Γ`. -/
def semidirectPointsEquivLocallyConstant :
    WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A) ≃*
      WithConv (H →ₐ[R] A) ⋊[locallyConstantAction ρ A] LocallyConstant (PrimeSpectrum A) Γ :=
  letI := (action ρ).semidirectProductGrpObj
  ((CommHopfAlgCat.grpObjPointsMulEquiv (action ρ).coordinateHopfAlgebra
      (op (CommAlgCat.of R A))).symm.trans
    ((action ρ).pointMulEquiv (op (CommAlgCat.of R A)))).trans <|
  SemidirectProduct.congr (CommHopfAlgCat.grpObjPointsMulEquiv H (op (.of R A)))
    ((CommHopfAlgCat.grpObjPointsMulEquiv (.of R (coordinateRing R Γ))
      (op (.of R A))).trans pointsEquivLocallyConstant) fun g ↦ by
    ext1 n
    simp [locallyConstantAction]

-- The lemmas on `semidirectPointsEquivLocallyConstant` are not `@[simp]`, for the reason given at
-- `semidirectPoint`: `simp` rewrites the carrier of `(action ρ).coordinateHopfAlgebra`.
/-- The locally constant map of a point is its image under the projection to `Γ_R`. -/
theorem semidirectPointsEquivLocallyConstant_right
    (p : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A)) :
    (semidirectPointsEquivLocallyConstant ρ A p).right =
      pointsEquivLocallyConstant (BialgHom.mapDomain (action ρ).coordinateRightHom.hom p) := by
  have h := (action ρ).rightHom_pointMulEquiv (.of R A) p
  rw [MulEquiv.eq_symm_apply] at h
  rw [semidirectPointsEquivLocallyConstant, MulEquiv.trans_apply,
    SemidirectProduct.congr_apply_right, MulEquiv.trans_apply, ← h,
    SemidirectProduct.rightHom_eq_right]

/-- The inclusion of the normal factor, on points. -/
theorem semidirectPointsEquivLocallyConstant_mapDomain_coordinateInl (n : WithConv (H →ₐ[R] A)) :
    semidirectPointsEquivLocallyConstant ρ A
      (BialgHom.mapDomain (action ρ).coordinateInl.hom n) = SemidirectProduct.inl n := by
  rw [semidirectPointsEquivLocallyConstant, MulEquiv.trans_apply]
  refine (congrArg _ ((action ρ).pointMulEquiv_mapDomain_coordinateInl (.of R A) n)).trans ?_
  ext <;> simp

/-- The inclusion of the acting factor, on points. -/
theorem semidirectPointsEquivLocallyConstant_mapDomain_coordinateInr
    (g : WithConv (coordinateRing R Γ →ₐ[R] A)) :
    semidirectPointsEquivLocallyConstant ρ A
      (BialgHom.mapDomain (action ρ).coordinateInr.hom g) =
        SemidirectProduct.inr (pointsEquivLocallyConstant g) := by
  rw [semidirectPointsEquivLocallyConstant, MulEquiv.trans_apply]
  refine (congrArg _ ((action ρ).pointMulEquiv_mapDomain_coordinateInr (.of R A) g)).trans ?_
  ext <;> simp

/-- The value of the point with components `n` and `c` at a function from `Γ` to `H`: on the piece
of `Spec A` on which `c` has the value `γ`, it is the value of `n` at the `γ`-component. -/
theorem ofConv_semidirectPointsEquivLocallyConstant_symm_apply [Fintype Γ]
    (x : WithConv (H →ₐ[R] A) ⋊[locallyConstantAction ρ A] LocallyConstant (PrimeSpectrum A) Γ)
    (f : (action ρ).coordinateHopfAlgebra) :
    ((semidirectPointsEquivLocallyConstant ρ A).symm x).ofConv f =
      ∑ γ, fiberIdempotent x.right.isLocallyConstant γ *
        x.left.ofConv (semidirectProductAlgEquiv ρ f γ) := by
  have h := (action ρ).ofConv_pointMulEquiv_symm (.of R A)
    ⟨(CommHopfAlgCat.grpObjPointsMulEquiv H (op (.of R A))).symm x.left,
      (CommHopfAlgCat.grpObjPointsMulEquiv (.of R (coordinateRing R Γ)) (op (.of R A))).symm
        ((pointsEquivLocallyConstant (R := R)).symm x.right)⟩
  have h' := DFunLike.congr_fun h f
  rw [AlgHom.comp_apply, lift_eq_sum] at h'
  refine Eq.trans (congrArg
    (fun p : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A) ↦ p.ofConv f) ?_) (h'.trans ?_)
  · rw [semidirectPointsEquivLocallyConstant, MulEquiv.symm_trans_apply]
    refine congrArg _ (SemidirectProduct.ext ?_ ?_) <;> simp
  · refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply,
      CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply, opEquiv_symm_apply, opEquiv_symm_apply,
      semidirectProductAlgEquiv_apply]
    simp only [Quiver.Hom.unop_op, CommAlgCat.hom_ofHom,
      LocallyConstant.ofConv_pointsEquivLocallyConstant_symm_delta, AlgEquiv.toAlgHom_apply]

/-- The component in `H(A)` of a point is its restriction to the constant functions from `Γ` to `H`.
-/
theorem ofConv_semidirectPointsEquivLocallyConstant_left_apply
    (p : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A)) (h : H) :
    (semidirectPointsEquivLocallyConstant ρ A p).left.ofConv h =
      p.ofConv ((semidirectProductAlgEquiv ρ).symm fun _ ↦ h) := by
  have := Fintype.ofFinite Γ
  obtain ⟨x, rfl⟩ := (semidirectPointsEquivLocallyConstant ρ A).symm.surjective p
  rw [MulEquiv.apply_symm_apply, ofConv_semidirectPointsEquivLocallyConstant_symm_apply]
  simp only [AlgEquiv.apply_symm_apply, ← Finset.sum_mul]
  have h1 := (completeOrthogonalIdempotents_comp_delta
    ((pointsEquivLocallyConstant (R := R)).symm x.right).ofConv).complete
  simp only [Function.comp_apply,
    LocallyConstant.ofConv_pointsEquivLocallyConstant_symm_delta] at h1
  rw [h1, one_mul]

/-- The description of the points of the semidirect product is natural in the algebra of values. -/
theorem semidirectPointsEquivLocallyConstant_mapValue {B : Type u} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B) (p : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A)) :
    semidirectPointsEquivLocallyConstant ρ B (AlgHom.mapValue φ p) =
      ⟨AlgHom.mapValue φ (semidirectPointsEquivLocallyConstant ρ A p).left,
        (semidirectPointsEquivLocallyConstant ρ A p).right.comap
          ⟨comap φ.toRingHom, continuous_comap _⟩⟩ := by
  refine SemidirectProduct.ext ?_ ?_
  · ext h
    simp only [ofConv_semidirectPointsEquivLocallyConstant_left_apply, AlgHom.mapValue_apply,
      ofConv_toConv, AlgHom.comp_apply]
  · ext q
    rw [semidirectPointsEquivLocallyConstant_right, semidirectPointsEquivLocallyConstant_right,
      BialgHom.mapDomain_mapValue_apply, AlgHom.mapValue_apply,
      AlgHom.pointsEquivLocallyConstant_comp, LocallyConstant.coe_comap_apply,
      ContinuousMap.coe_mk]

/-- The points that come from `H(A) ⋊ Γ` have constant maps to `Γ`. -/
theorem semidirectPointsEquivLocallyConstant_semidirectPoint
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Γ) :
    semidirectPointsEquivLocallyConstant ρ A (semidirectPoint ρ A x) =
      ⟨x.left, .const _ x.right⟩ := by
  refine SemidirectProduct.ext ?_ ?_
  · ext h
    rw [ofConv_semidirectPointsEquivLocallyConstant_left_apply, ofConv_semidirectPoint_apply,
      AlgEquiv.apply_symm_apply]
  · rw [semidirectPointsEquivLocallyConstant_right, mapDomain_coordinateRightHom_semidirectPoint,
      pointsEquivLocallyConstant_const]

/-- A point whose locally constant map is the constant `γ` comes from the pair of its component in
`H(A)` and `γ`. -/
theorem semidirectPoint_mk_left_of_right_eq_const
    {p : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A)} {γ : Γ}
    (h : (semidirectPointsEquivLocallyConstant ρ A p).right = .const _ γ) :
    semidirectPoint ρ A ⟨(semidirectPointsEquivLocallyConstant ρ A p).left, γ⟩ = p := by
  apply (semidirectPointsEquivLocallyConstant ρ A).injective
  rw [semidirectPointsEquivLocallyConstant_semidirectPoint]
  exact SemidirectProduct.ext rfl h.symm

/-- A point of the semidirect product comes from `H(A) ⋊ Γ` exactly when its image in `Γ_R` is a
constant map from `Spec A` to `Γ`. -/
theorem mem_range_semidirectPoint_iff {p : WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] A)} :
    p ∈ (semidirectPoint ρ A).range ↔
      ∃ γ, pointsEquivLocallyConstant (BialgHom.mapDomain (action ρ).coordinateRightHom.hom p) =
        .const _ γ := by
  rw [← semidirectPointsEquivLocallyConstant_right]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.right, by rw [semidirectPointsEquivLocallyConstant_semidirectPoint]⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨_, semidirectPoint_mk_left_of_right_eq_const ρ hγ⟩

/-- The homomorphism from `H(A) ⋊ Γ` to the points of `Spec H ⋊ Γ_R` in `A` is injective exactly
when `A` is nonzero or `Γ` is trivial. -/
theorem semidirectPoint_injective_iff :
    Function.Injective (semidirectPoint ρ A) ↔ Nontrivial A ∨ Subsingleton Γ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · refine (subsingleton_or_nontrivial A).symm.imp_right fun (hA : Subsingleton A) ↦ ⟨fun γ γ' ↦ ?_⟩
    exact SemidirectProduct.inr_injective <| h <| ofConv_injective <|
      AlgHom.ext fun _ ↦ Subsingleton.elim _ _
  · rintro (_ | _)
    · exact semidirectPoint_injective ρ
    · exact fun x y h ↦ SemidirectProduct.ext (left_eq_of_semidirectPoint_eq ρ h)
        (Subsingleton.elim _ _)

/-- The homomorphism from `H(A) ⋊ Γ` to the points of `Spec H ⋊ Γ_R` in `A` is surjective exactly
when the spectrum of `A` is connected or empty, or `Γ` is trivial. -/
theorem semidirectPoint_surjective_iff :
    Function.Surjective (semidirectPoint ρ A) ↔
      PreconnectedSpace (PrimeSpectrum A) ∨ Subsingleton Γ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · refine (subsingleton_or_nontrivial Γ).symm.imp_left fun (_ : Nontrivial Γ) ↦ ?_
    refine (LocallyConstant.const_surjective_iff (Y := Γ)).mp fun c ↦ ?_
    obtain ⟨γ, hγ⟩ := (mem_range_semidirectPoint_iff ρ).mp
      (h ((semidirectPointsEquivLocallyConstant ρ A).symm ⟨1, c⟩))
    refine ⟨γ, hγ.symm.trans ?_⟩
    rw [← semidirectPointsEquivLocallyConstant_right, MulEquiv.apply_symm_apply]
  · rintro (_ | _)
    · exact semidirectPoint_surjective ρ
    · exact fun p ↦ (mem_range_semidirectPoint_iff ρ).mpr ⟨1, by ext; exact Subsingleton.elim _ _⟩

/-- **The points of the semidirect product in `A` are `H(A) ⋊ Γ`** exactly when the spectrum of `A`
is connected or `Γ` is trivial. -/
theorem semidirectPoint_bijective_iff :
    Function.Bijective (semidirectPoint ρ A) ↔
      ConnectedSpace (PrimeSpectrum A) ∨ Subsingleton Γ := by
  rw [Function.Bijective, semidirectPoint_injective_iff, semidirectPoint_surjective_iff,
    ← and_or_right, ← PrimeSpectrum.nonempty_iff_nontrivial]
  exact or_congr_left ⟨fun ⟨h, _⟩ ↦ { toNonempty := h }, fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- **The component group of the semidirect product.** Let `0` be the only idempotent of `H` with
counit `0`, for example let `Spec H` be connected. Then every homomorphism from `Spec H ⋊ Γ_R` to a
finite constant group factors uniquely through the projection to `Γ_R`. -/
theorem coordinateRightHom_comp_bijective
    (hH : ∀ e : H, IsIdempotentElem e → Coalgebra.counit (R := R) e = 0 → e = 0)
    (Δ : Type*) [Monoid Δ] [Finite Δ] :
    Function.Bijective fun ψ : coordinateRing R Δ →ₐc[R] coordinateRing R Γ ↦
      (action ρ).coordinateRightHom.hom.comp ψ := by
  refine ⟨fun ψ ψ' h ↦ BialgHom.ext fun x ↦ (action ρ).coordinateRightHom_injective
    (DFunLike.congr_fun h x), fun φ ↦ ⟨(action ρ).coordinateInr.hom.comp φ, ?_⟩⟩
  exact (action ρ).coordinateRightHom_comp_coordinateInr_comp
    (bialgHom_eq_unit_comp_counit Δ hH _)

end

end TauCeti.ConstantGroup
