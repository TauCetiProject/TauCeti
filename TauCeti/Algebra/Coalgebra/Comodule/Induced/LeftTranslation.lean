/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.LeftRegular
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Points
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Points

/-!
# Induced comodules as functions under left translation

Let `H` be a commutative Hopf algebra over a commutative ring `R`, flat over `R`, let
`f : H →ₗc[R] D` be a morphism of coalgebras and let `M` be a right `D`-comodule. The induced
comodule `TauCeti.Comodule.induced f M = M □_D H` is the cotensor product: the `M`-valued
functions `F` on the group `G` of points of `H` on which the coaction of `M` and the left
`D`-coaction on `H` through `f`, `(f ⊗ id) ∘ Δ`, agree, acted on by right translation,
`(a • F)(g) = F(g a)`. When `f`
is moreover a morphism of commutative Hopf algebras, so that `D` has a group of points `K` and
`f` induces a map `K → G`, this condition reads `F(h g) = h F(g)` for points `h` of `K`.
Inverting the argument, `f'(g) = F(g⁻¹)`, gives the convention in which the induced modules of a
reductive group are usually written (Jantzen, I.3.3):

```text
f'(g h) = h⁻¹ f'(g),        (a • f')(g) = f'(a⁻¹ g),
```

where the first condition again presupposes that `f` is a morphism of Hopf algebras; for a
general coalgebra map it is the cotensor condition on `(id ⊗ S) f'`.

This file realizes this second model as a comodule. The functions under left translation form
the comodule `TauCeti.Comodule.leftTranslationCofree R H M` on `M ⊗[R] H`, and the functions
`f'` are its subcomodule `CoalgHom.leftInduced f M`, the inverse image of `Ind_f M` under
the antipode `f' ↦ (id ⊗ S) f'`. Since the antipode of a commutative Hopf algebra is an
involution, it gives mutually inverse comodule morphisms between `Ind_f M` and `leftInduced f M`
(`CoalgHom.inducedLeftTranslationHom` and `CoalgHom.leftTranslationInducedHom`).

Frobenius reciprocity transports along this isomorphism
(`CoalgHom.leftInducedEquiv`): comodule morphisms `N → leftInduced f M` correspond to
morphisms of `D`-comodules `N → M`. The forward map is still evaluation at the identity, the
counit projection `TauCeti.Comodule.cofreeCounit`, because inversion fixes the identity
(`CoalgHom.cofreeCounit_inducedLeftTranslationHom`). The inverse sends `u` to
`n ↦ ∑ u(n₀) ⊗ S(n₁)`, the function `g ↦ u(g⁻¹ n)`
(`CoalgHom.coe_leftInducedLift_apply`).

On points, a point `a` acts on the functions of `leftInduced f M` by `(a • f')(g) = f'(a⁻¹ g)`
(`CoalgHom.liftBaseChange_pointCochain_comp_endOfPoint_leftInduced`). When `f` is a
morphism of commutative Hopf algebras, the membership condition is `f'(g h) = h⁻¹ f'(g)` for
points with values in every commutative algebra
(`BialgHom.mem_leftInduced_iff_forall_pointCochain`).

No finiteness or flatness is imposed on `M`, and `f` need not be surjective. The left
translation model, its comparison `CoalgHom.leftTranslationInducedHom` to `Ind_f M`,
evaluation at the identity, the action of points and functoriality only need `H` to be a Hopf
algebra flat over `R`, not commutativity of `H`; commutativity is used for the inverse comparison
and what depends on it. For a group-like
coefficient, the character case, the same comparison is
`TauCeti.Comodule.inducedGroupLikeLeftRegularHom`, with the functions realized inside `H`.

## Main declarations

* `CoalgHom.leftInduced`: the functions `f'` with `(id ⊗ S) f' ∈ Ind_f M`, as a
  subcomodule of the left translation comodule `M ⊗[R] H`.
* `CoalgHom.inducedLeftTranslationHom` and
  `CoalgHom.leftTranslationInducedHom`: the mutually inverse comparisons `id ⊗ S`.
* `CoalgHom.cofreeCounit_inducedLeftTranslationHom`: they preserve evaluation at the
  identity.
* `CoalgHom.liftBaseChange_pointCochain_comp_endOfPoint_leftInduced`: points act by left
  translation by the inverse.
* `BialgHom.mem_leftInduced_iff_forall_pointCochain`: for a morphism of commutative Hopf
  algebras, membership is the condition `f'(g h) = h⁻¹ f'(g)` on points.
* `CoalgHom.leftInducedLift` and `CoalgHom.leftInducedEquiv`: Frobenius
  reciprocity for the left translation model, natural in both arguments, and its compatibility
  with `TauCeti.Comodule.inducedEquiv`
  (`CoalgHom.leftInducedEquiv_comp_inducedLeftTranslationHom`).
* `CoalgHom.leftInducedMap`: functoriality in the coefficient comodule.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3–I.3.4.
-/

public section

open scoped TensorProduct
open TensorProduct LinearMap
open TauCeti TauCeti.Comodule

namespace CoalgHom

universe u v w x y

noncomputable section

variable {R : Type u} {H : Type v} {D : Type w}
variable [CommRing R] [AddCommMonoid D] [Module R D] [Coalgebra R D]

attribute [local instance] cofree

section Semiring

variable [Semiring H] [HopfAlgebra R H] [Module.Flat R H]
variable (f : H →ₗc[R] D)
variable (M : Type x) [AddCommMonoid M] [Module R M] [Comodule R D M]

/-! ### The subcomodule of functions under left translation -/

/-- **The induced comodule under left translation.** The `M`-valued functions `f'` whose
inversion `F = (id ⊗ S) f'`, with `F(g) = f'(g⁻¹)`, lies in the induced comodule `Ind_f M`.
They form a subcomodule of `M ⊗[R] H` under left translation, `(a • f')(g) = f'(a⁻¹ g)`
(`TauCeti.Comodule.leftTranslationCofree`). When `H` is commutative and `f` is a morphism of
commutative Hopf algebras, on points these are the functions with `f'(g h) = h⁻¹ f'(g)`. -/
def leftInduced : letI := leftTranslationCofree R H M; Subcomodule R H (M ⊗[R] H) :=
  @Subcomodule.comap R H (M ⊗[R] H) (M ⊗[R] H) _ _ _ _ _ _ _ (leftTranslationCofree R H M) _ _
    (cofree R H M) (induced f M) (leftTranslationCofreeAntipode R H M)

/-- A function lies in `leftInduced f M` exactly when its inversion lies in `Ind_f M`. -/
theorem mem_leftInduced_iff {t : M ⊗[R] H} :
    t ∈ leftInduced f M ↔ (HopfAlgebra.antipode R).lTensor M t ∈ induced f M := by
  simp only [leftInduced, Subcomodule.mem_comap, leftTranslationCofreeAntipode_apply]

/-! ### The comparison with the induced comodule -/

/-- **Inversion of the argument**, from the left translation model to the induced comodule:
`f' ↦ (id ⊗ S) f'`. For commutative `H` it is inverse to
`CoalgHom.inducedLeftTranslationHom`. -/
def leftTranslationInducedHom : Hom R H (leftInduced f M) (induced f M) :=
  (@Hom.comp R H _ _ _ _ _ _ _ _ _ _ _ (leftTranslationCofree R H M) _ _ _ _
      (leftTranslationCofreeAntipode R H M)
      (@Subcomodule.subtype R H _ _ _ _ _ _ _ _ (leftTranslationCofree R H M)
        (leftInduced f M))).codRestrict
    (induced f M) fun t ↦ by
      simp only [Hom.comp_apply, Subcomodule.subtype_apply, leftTranslationCofreeAntipode_apply]
      exact (mem_leftInduced_iff f M).mp t.property

/-- The comparison `leftTranslationInducedHom` applies the antipode to the second factor. -/
@[simp]
theorem coe_leftTranslationInducedHom_apply (t : leftInduced f M) :
    (leftTranslationInducedHom f M t : M ⊗[R] H) =
      (HopfAlgebra.antipode R).lTensor M (t : M ⊗[R] H) := by
  simp only [leftTranslationInducedHom, Hom.codRestrict_apply, Hom.comp_apply,
    Subcomodule.subtype_apply, leftTranslationCofreeAntipode_apply]

/-- Evaluation at the identity of `leftTranslationInducedHom` is the counit projection. -/
theorem inducedEval_leftTranslationInducedHom (t : leftInduced f M) :
    letI := Corestrict (M := induced f M) f
    inducedEval f (leftTranslationInducedHom f M t) = cofreeCounit R H M (t : M ⊗[R] H) := by
  rw [inducedEval_apply, coe_leftTranslationInducedHom_apply, cofreeCounit_lTensor_antipode]

/-- **Left translation on points.** A point `a` acts on the functions `f'` of the left
translation model by left translation by its inverse: evaluating `a • f'` at a point `g` is
evaluating `f'` at `a⁻¹ g`, for points with values in every commutative `R`-algebra. -/
theorem liftBaseChange_pointCochain_comp_endOfPoint_leftInduced {A : Type*} [CommSemiring A]
    [Algebra R A] (g a : WithConv (H →ₐ[R] A)) :
    (pointCochain M g.ofConv ∘ₗ SMulMemClass.subtype (leftInduced f M)).liftBaseChange A ∘ₗ
        endOfPoint (leftInduced f M) a.ofConv =
      (pointCochain M (a⁻¹ * g).ofConv ∘ₗ
        SMulMemClass.subtype (leftInduced f M)).liftBaseChange A := by
  -- Read through `leftTranslationInducedHom`, evaluating at `p` is evaluating at `p⁻¹`.
  have e (p : WithConv (H →ₐ[R] A)) : pointCochain M p.ofConv ∘ₗ
      ((Subcomodule.subtype (induced f M)).comp (leftTranslationInducedHom f M)).toLinearMap =
        pointCochain M (p⁻¹).ofConv ∘ₗ SMulMemClass.subtype (leftInduced f M) :=
    LinearMap.ext fun t ↦ by simp
  have h := ((Subcomodule.subtype (induced f M)).comp
    (leftTranslationInducedHom f M)).liftBaseChange_pointCochain_comp_endOfPoint g⁻¹ a
  rwa [e, e, inv_inv, mul_inv_rev, inv_inv] at h

/-! ### Evaluation at the identity -/

/-- **Evaluation at the identity** on the left translation model, as a morphism of
`D`-comodules after corestriction along `f`: the counit projection `f' ↦ (id ⊗ ε) f'`. -/
def leftInducedEval :
    letI := Corestrict (M := leftInduced f M) f
    Hom R D (leftInduced f M) M :=
  letI := Corestrict (M := leftInduced f M) f
  letI := Corestrict (M := induced f M) f
  (inducedEval f).comp (corestrictHom f (leftTranslationInducedHom f M))

/-- Evaluation at the identity applies the counit to the second factor. -/
@[simp]
theorem leftInducedEval_apply (t : leftInduced f M) :
    letI := Corestrict (M := leftInduced f M) f
    leftInducedEval f M t = cofreeCounit R H M (t : M ⊗[R] H) := by
  simp [leftInducedEval]

/-! ### Functoriality -/

variable {M} {M' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R D M']

/-- **Functoriality** of the left translation model in the coefficient comodule: a morphism of
`D`-comodules `h : M → M'` acts as `h ⊗ id` (`CoalgHom.coe_leftInducedMap_apply`), the
restriction of `LinearMap.leftTranslationCofreeMap`. -/
def leftInducedMap (h : Hom R D M M') : Hom R H (leftInduced f M) (leftInduced f M') :=
  @Hom.codRestrict R H _ _ _ _ _ _ _ _ _ _ _ _ (leftTranslationCofree R H M')
    (@Hom.comp R H _ _ _ _ _ _ _ _ _ _ _ (leftTranslationCofree R H M) _ _ _
      (leftTranslationCofree R H M') h.toLinearMap.leftTranslationCofreeMap
      (@Subcomodule.subtype R H _ _ _ _ _ _ _ _ (leftTranslationCofree R H M)
        (leftInduced f M)))
    (leftInduced f M') fun t ↦ by
      simp only [Hom.comp_apply, Subcomodule.subtype_apply, leftTranslationCofreeMap_apply]
      rw [mem_leftInduced_iff, LinearMap.lTensor_rTensor_comm,
        ← coe_inducedMap_apply f h ⟨_, (mem_leftInduced_iff f M).mp t.property⟩]
      exact Subtype.property _

/-- The left translation model acts on morphisms as `h ⊗ id`. -/
@[simp]
theorem coe_leftInducedMap_apply (h : Hom R D M M') (t : leftInduced f M) :
    (leftInducedMap f h t : M' ⊗[R] H) = h.toLinearMap.rTensor H t := by
  simp only [leftInducedMap, Hom.codRestrict_apply, Hom.comp_apply, Subcomodule.subtype_apply,
    leftTranslationCofreeMap_apply]

/-- The left translation model preserves identities. -/
-- Simplify before `ComoduleCat.ofHom_id` rewrites the identity in categorical form.
@[simp↓]
theorem leftInducedMap_id : leftInducedMap f (Hom.id R D M) = Hom.id R H (leftInduced f M) :=
  Hom.ext fun t ↦ Subtype.ext <| by
    rw [coe_leftInducedMap_apply, Hom.id_toLinearMap, LinearMap.rTensor_id_apply, Hom.id_apply]

/-- The left translation model preserves composition. -/
@[simp]
theorem leftInducedMap_comp {M'' : Type*} [AddCommMonoid M''] [Module R M''] [Comodule R D M'']
    (h' : Hom R D M' M'') (h : Hom R D M M') :
    leftInducedMap f (h'.comp h) = (leftInducedMap f h').comp (leftInducedMap f h) :=
  Hom.ext fun t ↦ Subtype.ext <| by simp [LinearMap.rTensor_comp]

end Semiring

section Commutative

variable [CommSemiring H] [HopfAlgebra R H] [Module.Flat R H]
variable (f : H →ₗc[R] D)
variable (M : Type x) [AddCommMonoid M] [Module R M] [Comodule R D M]
variable {N : Type y} [AddCommMonoid N] [Module R N] [Comodule R H N]

/-- The inversion of a function lies in `leftInduced f M` exactly when the function lies in
`Ind_f M`. -/
theorem lTensor_antipode_mem_leftInduced_iff {t : M ⊗[R] H} :
    (HopfAlgebra.antipode R).lTensor M t ∈ leftInduced f M ↔ t ∈ induced f M := by
  rw [mem_leftInduced_iff, TauCeti.HopfAlgebra.lTensor_antipode_lTensor_antipode]

/-- **Inversion of the argument**, from the induced comodule to its left translation model:
`F ↦ (id ⊗ S) F`, with `(id ⊗ S) F (g) = F(g⁻¹)`. -/
def inducedLeftTranslationHom : Hom R H (induced f M) (leftInduced f M) :=
  @Hom.codRestrict R H _ _ _ _ _ _ _ _ _ _ _ _ (leftTranslationCofree R H M)
    (@Hom.comp R H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (leftTranslationCofree R H M)
      (cofreeLeftTranslationAntipode R H M) (Subcomodule.subtype (induced f M)))
    (leftInduced f M) fun t ↦ by
      simp only [Hom.comp_apply, Subcomodule.subtype_apply, cofreeLeftTranslationAntipode_apply]
      exact (lTensor_antipode_mem_leftInduced_iff f M).mpr t.property

/-- The comparison `inducedLeftTranslationHom` applies the antipode to the second factor. -/
@[simp]
theorem coe_inducedLeftTranslationHom_apply (t : induced f M) :
    (inducedLeftTranslationHom f M t : M ⊗[R] H) =
      (HopfAlgebra.antipode R).lTensor M (t : M ⊗[R] H) := by
  simp only [inducedLeftTranslationHom, Hom.codRestrict_apply, Hom.comp_apply,
    Subcomodule.subtype_apply, cofreeLeftTranslationAntipode_apply]

/-- The two comparisons are inverse on the induced comodule. -/
@[simp]
theorem leftTranslationInducedHom_inducedLeftTranslationHom (t : induced f M) :
    leftTranslationInducedHom f M (inducedLeftTranslationHom f M t) = t :=
  Subtype.ext <| by simp

/-- The two comparisons are inverse on the left translation model. -/
@[simp]
theorem inducedLeftTranslationHom_leftTranslationInducedHom (t : leftInduced f M) :
    inducedLeftTranslationHom f M (leftTranslationInducedHom f M t) = t :=
  Subtype.ext <| by simp

/-- The comparison from the induced comodule to its left translation model is bijective. -/
theorem inducedLeftTranslationHom_bijective :
    Function.Bijective (inducedLeftTranslationHom f M) :=
  Function.bijective_iff_has_inverse.mpr ⟨leftTranslationInducedHom f M,
    leftTranslationInducedHom_inducedLeftTranslationHom f M,
    inducedLeftTranslationHom_leftTranslationInducedHom f M⟩

/-- **Evaluation at the identity.** Inversion fixes the identity point, so evaluating the
left translation model at the identity, by the counit projection, is the counit of Frobenius
reciprocity `TauCeti.Comodule.inducedEval`. -/
theorem cofreeCounit_inducedLeftTranslationHom (t : induced f M) :
    letI := Corestrict (M := induced f M) f
    cofreeCounit R H M (inducedLeftTranslationHom f M t) = inducedEval f t := by
  rw [coe_inducedLeftTranslationHom_apply, cofreeCounit_lTensor_antipode, inducedEval_apply]

/-! ### Frobenius reciprocity -/

/-- The morphism into the left translation model attached to a morphism of `D`-comodules
`u : N → M`: the vector `n` goes to the function `g ↦ u(g⁻¹ n)`, the tensor
`∑ u(n₀) ⊗ S(n₁)`. -/
def leftInducedLift (u : letI := Corestrict (M := N) f; Hom R D N M) :
    Hom R H N (leftInduced f M) :=
  (inducedLeftTranslationHom f M).comp (inducedLift f u)

/-- The lift of `u` sends `n` to `∑ u(n₀) ⊗ S(n₁)`. -/
@[simp]
theorem coe_leftInducedLift_apply (u : letI := Corestrict (M := N) f; Hom R D N M) (n : N) :
    letI := Corestrict (M := N) f
    (leftInducedLift f M u n : M ⊗[R] H) =
      TensorProduct.map u.toLinearMap (HopfAlgebra.antipode R)
        (coact (R := R) (C := H) (M := N) n) := by
  rw [leftInducedLift, Hom.comp_apply, coe_inducedLeftTranslationHom_apply, coe_inducedLift_apply,
    ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]

/-- **Frobenius reciprocity for the left translation model.** Comodule morphisms from `N` into
`leftInduced f M` are exactly morphisms of `D`-comodules from the corestriction of `N` to `M`.
The forward map composes with evaluation at the identity (`CoalgHom.leftInducedEval`),
and the inverse is `CoalgHom.leftInducedLift`. -/
def leftInducedEquiv :
    Hom R H N (leftInduced f M) ≃ₗ[R] (letI := Corestrict (M := N) f; Hom R D N M) :=
  letI := Corestrict (M := N) f
  letI := Corestrict (M := leftInduced f M) f
  { toFun φ := (leftInducedEval f M).comp (corestrictHom f φ)
    map_add' φ ψ := Hom.ext fun n ↦ by simp
    map_smul' r φ := Hom.ext fun n ↦ by simp
    invFun := leftInducedLift f M
    left_inv φ := Hom.ext fun n ↦ by
      have e : (leftInducedEval f M).comp (corestrictHom f φ) =
          inducedEquiv f ((leftTranslationInducedHom f M).comp φ) :=
        Hom.ext fun _ ↦ by simp [leftInducedEval]
      beta_reduce
      rw [e, leftInducedLift,
        Hom.comp_apply, ← inducedEquiv_symm_apply,
        LinearEquiv.symm_apply_apply, Hom.comp_apply,
        inducedLeftTranslationHom_leftTranslationInducedHom]
    right_inv u := Hom.ext fun n ↦ by
      have h := congrArg (fun k ↦ k n) ((inducedEquiv f).apply_symm_apply u)
      simpa [leftInducedLift] using h }

/-- The forward map of Frobenius reciprocity composes with evaluation at the identity. -/
@[simp]
theorem leftInducedEquiv_apply (φ : Hom R H N (leftInduced f M)) :
    letI := Corestrict (M := N) f
    letI := Corestrict (M := leftInduced f M) f
    leftInducedEquiv f M φ = (leftInducedEval f M).comp (corestrictHom f φ) :=
  (rfl)

/-- The inverse map of Frobenius reciprocity is `CoalgHom.leftInducedLift`. -/
@[simp]
theorem leftInducedEquiv_symm_apply (u : letI := Corestrict (M := N) f; Hom R D N M) :
    (leftInducedEquiv f M).symm u = leftInducedLift f M u :=
  (rfl)

/-- The comparison `inducedLeftTranslationHom` carries Frobenius reciprocity for the induced
comodule to Frobenius reciprocity for its left translation model. -/
theorem leftInducedEquiv_comp_inducedLeftTranslationHom (φ : Hom R H N (induced f M)) :
    leftInducedEquiv f M ((inducedLeftTranslationHom f M).comp φ) = inducedEquiv f φ :=
  letI := Corestrict (M := N) f
  Hom.ext fun n ↦ by simp

/-- **Naturality of Frobenius reciprocity in the source.** -/
theorem leftInducedEquiv_comp {P : Type*} [AddCommMonoid P] [Module R P] [Comodule R H P]
    (φ : Hom R H N (leftInduced f M)) (g : Hom R H P N) :
    letI := Corestrict (M := N) f
    letI := Corestrict (M := P) f
    leftInducedEquiv f M (φ.comp g) = (leftInducedEquiv f M φ).comp (corestrictHom f g) :=
  letI := Corestrict (M := N) f
  letI := Corestrict (M := P) f
  Hom.ext fun p ↦ by simp

variable {M} {M' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R D M']

/-- **Naturality of Frobenius reciprocity in the coefficient comodule.** -/
theorem leftInducedEquiv_leftInducedMap_comp (h : Hom R D M M')
    (φ : Hom R H N (leftInduced f M)) :
    letI := Corestrict (M := N) f
    leftInducedEquiv f M' ((leftInducedMap f h).comp φ) = h.comp (leftInducedEquiv f M φ) :=
  letI := Corestrict (M := N) f
  Hom.ext fun n ↦ by
    simpa using LinearMap.congr_fun (cofreeCounit_comp_rTensor (C := H) h.toLinearMap)
      (φ n : M ⊗[R] H)

/-- The comparison with the induced comodule is natural in the coefficient comodule. -/
theorem inducedLeftTranslationHom_inducedMap (h : Hom R D M M') (t : induced f M) :
    inducedLeftTranslationHom f M' (inducedMap f h t) =
      leftInducedMap f h (inducedLeftTranslationHom f M t) :=
  Subtype.ext <| by simp [LinearMap.lTensor_rTensor_comm]

end Commutative

end

end CoalgHom

namespace BialgHom

universe u v w x y

variable {R : Type u} {H : Type v} {D : Type w} [CommRing R]
variable [CommSemiring H] [HopfAlgebra R H] [Module.Flat R H] [CommSemiring D] [HopfAlgebra R D]
variable (f : H →ₐc[R] D) (M : Type x) [AddCommMonoid M] [Module R M] [Comodule R D M]

/-- **The left translation model on points.** For a morphism `f` of commutative Hopf algebras, a
function `t` lies in `leftInduced f M` exactly when `t(g h) = h⁻¹ • t(g)` for every point `g` of
`H` and every point `h` of `D` with values in every commutative algebra, where `h` acts on the
points of `H` through `f`. -/
theorem mem_leftInduced_iff_forall_pointCochain {t : M ⊗[R] H} :
    t ∈ f.toCoalgHom.leftInduced M ↔
      ∀ (A : Type max v w y) [CommSemiring A] [Algebra R A] (h : WithConv (D →ₐ[R] A))
        (g : WithConv (H →ₐ[R] A)),
        pointCochain M (g * f.mapDomain h).ofConv t =
          endOfPoint M (h⁻¹).ofConv (pointCochain M g.ofConv t) := by
  rw [CoalgHom.mem_leftInduced_iff]
  refine (mem_induced_iff_forall_pointCochain_lTensor_antipode.{u, v, w, x, y} f).trans ?_
  simp only [TauCeti.HopfAlgebra.lTensor_antipode_lTensor_antipode]

end BialgHom
