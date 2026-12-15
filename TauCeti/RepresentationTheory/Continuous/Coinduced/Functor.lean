/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import TauCeti.RepresentationTheory.Continuous.Intertwining

/-!
# Continuous coinduction: functoriality, evaluation at `1` and Frobenius reciprocity

For a continuous homomorphism `φ : G →ₜ* H` and a continuous representation `π` of `G` on `V`,
Mathlib's `ContRepresentation.coind φ π` is the representation of `H`, by right translation, on the
continuous functions `f : H → V` with `f (φ g * h) = π g (f h)`, with the compact-open topology.
This file supplies the structure maps of this continuous coinduction.

* **Evaluation at `1`.** The map `f ↦ f 1` is a continuous `G`-equivariant linear map from the
  restriction along `φ` of `π.coind φ` to `π`: equivariance is the defining condition
  `f (φ g * h) = π g (f h)` at `h = 1`. This is the counit of coinduction, and composed with
  restriction along `φ` it is the map that Shapiro's lemma for continuous coinduction asserts to
  be an isomorphism on continuous cohomology.
* **Functoriality in the coefficients.** A continuous intertwining map `f : π →ⁱL π'` induces
  postcomposition `F ↦ f ∘ F` from `π.coind φ` to `π'.coind φ`, compatibly with identities,
  composition and evaluation at `1`. At the level of `TopRep` this is the coinduction functor,
  and evaluation at `1` is a natural transformation to the identity from coinduction followed by
  restriction.
* **Frobenius reciprocity.** An intertwining map `F : σ →ⁱL π.coind φ` from a representation `σ`
  of `H` is determined by its values at `1`, since `F w h = F (σ h w) 1`. Conversely a
  `G`-equivariant map `f` from the restriction of `σ` to `π` spreads to `w ↦ (h ↦ f (σ h w))`
  as soon as this formula is jointly continuous in `w` and `h`. When the action map of `σ` is
  jointly continuous this is a bijection between intertwining maps `σ →ⁱL π.coind φ` and
  `σ.restrict φ →ⁱL π`.
* **Coinduction along the identity.** If the action map of `π` is jointly continuous,
  evaluation at `1` is an equivalence from `π.coind (ContinuousMonoidHom.id G)` to `π`, with
  inverse `v ↦ (h ↦ π h v)`.

Joint continuity enters only through the compact-open topology: the function `h ↦ π h v` is
continuous in `h`, and depends continuously on `v`, when `(h, v) ↦ π h v` is jointly continuous,
which a `ContRepresentation` does not require.

## Main definitions

* `ContRepresentation.coindEvalOne`: evaluation at `1`, from the restriction along `φ` of
  `π.coind φ` to `π`.
* `ContRepresentation.coindMap`: the map `π.coind φ →ⁱL π'.coind φ` induced by `π →ⁱL π'`.
* `ContRepresentation.coindLift`: the intertwining map into `π.coind φ` spread from a
  `G`-equivariant map out of a restricted representation.
* `ContRepresentation.coindHomEquiv`: Frobenius reciprocity for jointly continuous `σ`.
* `ContRepresentation.coindIdEquiv`: coinduction along the identity is the representation itself.
* `TopRep.coindFunctor` and `TopRep.coindEvalOne`: the coinduction functor and its counit.

## Main results

* `ContRepresentation.coindEvalOne_comp_coindMap`: evaluation at `1` is natural in `π`.
* `ContIntertwiningMap.coind_ext`: intertwining maps into `π.coind φ` agreeing at `1` are equal.
* `ContRepresentation.coindEvalOne_comp_coindLift`: the spread map evaluates at `1` to `f`.
* `ContRepresentation.bijective_coindEvalOne_id`: along the identity, evaluation at `1` is
  bijective.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, §5 (coinduction and its universal property).
* P. Fust, *Continuous group cohomology and Ext-groups*, Münster J. Math. 15 (2022), Lemma 2.1 and
  §2, for the conventions of continuous induction.
-/

public section

open CategoryTheory

namespace ContRepresentation

variable {R G H V W U : Type*} [Ring R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul R V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [AddCommGroup U] [Module R U] [TopologicalSpace U] [IsTopologicalAddGroup U]

section EvalOne

variable (φ : G →ₜ* H) (π : ContRepresentation R G V)

/-- **Evaluation at `1`** on the continuous coinduction along `φ : G →ₜ* H`: the continuous
`G`-equivariant linear map `f ↦ f 1` from the restriction along `φ` of `π.coind φ` to `π`.
Equivariance is the membership condition `f (φ g * h) = π g (f h)` of `π.coindV φ` at `h = 1`.
It is the counit of coinduction. -/
def coindEvalOne : (π.coind φ).restrict (φ : G →* H) →ⁱL π where
  toFun f := (f : C(H, V)) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const 1).comp continuous_subtypeVal
  isIntertwining' g := by
    ext f
    simpa using f.property g 1

variable {φ π} in
/-- Evaluation at `1` on the coinduced representation is evaluation of the function at `1`. -/
@[simp]
theorem coindEvalOne_apply (f : π.coindV φ) : coindEvalOne φ π f = (f : C(H, V)) 1 :=
  (rfl)

end EvalOne

section Map

variable [ContinuousSMul R W] [ContinuousSMul R U] (φ : G →ₜ* H) {π : ContRepresentation R G V}
  {π' : ContRepresentation R G W} {π'' : ContRepresentation R G U}

/-- **Functoriality of continuous coinduction in the coefficients.** A continuous intertwining
map `f : π →ⁱL π'` induces postcomposition `F ↦ f ∘ F` from `π.coind φ` to `π'.coind φ`. -/
def coindMap (f : π →ⁱL π') : π.coind φ →ⁱL π'.coind φ where
  toFun F := ⟨f.toContinuousLinearMap.toContinuousMap.comp (F : C(H, V)), fun g h => by
    simp [F.property g h, f.isIntertwining]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  cont := continuous_induced_rng.2 <|
    (ContinuousMap.continuous_postcomp _).comp continuous_subtypeVal
  isIntertwining' _ := by ext; simp

/-- The coinduced map postcomposes with `f`. -/
@[simp]
theorem coindMap_apply_coe_apply (f : π →ⁱL π') (F : π.coindV φ) (h : H) :
    (coindMap φ f F : C(H, W)) h = f ((F : C(H, V)) h) :=
  (rfl)

/-- Coinduction sends the identity to the identity. -/
@[simp]
theorem coindMap_id : coindMap φ (ContIntertwiningMap.id : π →ⁱL π) = .id :=
  (rfl)

/-- Coinduction preserves composition. -/
theorem coindMap_comp (f : π →ⁱL π') (f' : π' →ⁱL π'') :
    coindMap φ (f'.comp f) = (coindMap φ f').comp (coindMap φ f) :=
  (rfl)

/-- **Naturality of evaluation at `1`.** Evaluating at `1` after postcomposing with `f` is
applying `f` after evaluating at `1`. -/
theorem coindEvalOne_comp_coindMap (f : π →ⁱL π') :
    (coindEvalOne φ π').comp ((coindMap φ f).restrict (φ : G →* H)) =
      f.comp (coindEvalOne φ π) :=
  (rfl)

end Map

section Lift

variable (φ : G →ₜ* H) {π : ContRepresentation R G V} {σ : ContRepresentation R H W}

/-- **Frobenius reciprocity for continuous coinduction, the lift.** A continuous
`G`-equivariant linear map `f` from the restriction of `σ` along `φ` to `π` spreads to the
intertwining map `w ↦ (h ↦ f (σ h w))` from `σ` into `π.coind φ`. The hypothesis is that this
formula is jointly continuous in `w` and `h`; it holds when the action map of `σ` is jointly
continuous. The lift evaluates at `1` to `f` (`ContRepresentation.coindEvalOne_comp_coindLift`),
and an intertwining map into `π.coind φ` is determined by its values at `1`
(`ContIntertwiningMap.coind_ext`). -/
def coindLift (f : σ.restrict (φ : G →* H) →ⁱL π)
    (hf : Continuous fun p : W × H => f (σ p.2 p.1)) : σ →ⁱL π.coind φ where
  toFun w := ⟨(ContinuousMap.mk _ hf).curry w, fun g h => by
    simpa using f.isIntertwining g (σ h w)⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  cont := (ContinuousMap.mk _ hf).curry.continuous.subtype_mk _
  isIntertwining' _ := by ext; simp

/-- The lift of `f` sends `w` to the function `h ↦ f (σ h w)`. -/
@[simp]
theorem coindLift_apply_coe_apply (f : σ.restrict (φ : G →* H) →ⁱL π)
    (hf : Continuous fun p : W × H => f (σ p.2 p.1)) (w : W) (h : H) :
    (coindLift φ f hf w : C(H, V)) h = f (σ h w) :=
  (rfl)

/-- The lift of `f` evaluates at `1` to `f`. -/
theorem coindEvalOne_comp_coindLift (f : σ.restrict (φ : G →* H) →ⁱL π)
    (hf : Continuous fun p : W × H => f (σ p.2 p.1)) :
    (coindEvalOne φ π).comp ((coindLift φ f hf).restrict (φ : G →* H)) = f := by
  ext w
  simp

end Lift

end ContRepresentation

namespace ContIntertwiningMap

open ContRepresentation

variable {R G H V W : Type*} [Ring R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul R V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {φ : G →ₜ* H} {π : ContRepresentation R G V} {σ : ContRepresentation R H W}

/-- An intertwining map into a coinduced representation is recovered from its values at `1`:
`F w h = F (σ h w) 1`. -/
theorem coind_apply_coe_apply (F : σ →ⁱL π.coind φ) (w : W) (h : H) :
    (F w : C(H, V)) h = (F (σ h w) : C(H, V)) 1 := by
  rw [F.isIntertwining, ContRepresentation.coind_apply_coe_apply, one_mul]

/-- **Frobenius reciprocity for continuous coinduction, uniqueness.** Two intertwining maps into
a coinduced representation that agree after evaluation at `1` are equal. -/
theorem coind_ext {F₁ F₂ : σ →ⁱL π.coind φ}
    (h : ∀ w, (F₁ w : C(H, V)) 1 = (F₂ w : C(H, V)) 1) : F₁ = F₂ := by
  ext w x
  rw [toContinuousLinearMap_apply, toContinuousLinearMap_apply, coind_apply_coe_apply,
    coind_apply_coe_apply F₂, h]

end ContIntertwiningMap

namespace ContRepresentation

variable {R G H V W : Type*} [Ring R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul R V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]

section Reciprocity

variable (φ : G →ₜ* H) {π : ContRepresentation R G V} {σ : ContRepresentation R H W}

/-- **Frobenius reciprocity for continuous coinduction.** If the action map of `σ` is jointly
continuous, an intertwining map `F : σ →ⁱL π.coind φ` corresponds to the `G`-equivariant map
`w ↦ F w 1` from the restriction of `σ` along `φ` to `π`; the inverse spreads `f` to
`w ↦ (h ↦ f (σ h w))`. -/
def coindHomEquiv (hσ : Continuous fun p : H × W => σ p.1 p.2) :
    (σ →ⁱL π.coind φ) ≃ (σ.restrict (φ : G →* H) →ⁱL π) where
  toFun F := (coindEvalOne φ π).comp (F.restrict (φ : G →* H))
  invFun f := coindLift φ f (f.cont.comp (hσ.comp continuous_swap))
  left_inv F := ContIntertwiningMap.coind_ext fun _ => by simp
  right_inv f := coindEvalOne_comp_coindLift φ f _

variable {φ}

/-- Frobenius reciprocity sends `F` to evaluation at `1` after `F`. -/
@[simp]
theorem coindHomEquiv_apply (hσ : Continuous fun p : H × W => σ p.1 p.2)
    (F : σ →ⁱL π.coind φ) (w : W) :
    coindHomEquiv φ hσ F w = (F w : C(H, V)) 1 :=
  (rfl)

/-- The inverse of Frobenius reciprocity sends `f` to the function `h ↦ f (σ h w)`. -/
@[simp]
theorem coindHomEquiv_symm_apply_coe_apply (hσ : Continuous fun p : H × W => σ p.1 p.2)
    (f : σ.restrict (φ : G →* H) →ⁱL π) (w : W) (h : H) :
    ((coindHomEquiv φ hσ).symm f w : C(H, V)) h = f (σ h w) :=
  (rfl)

end Reciprocity

section Identity

variable (π : ContRepresentation R H V)

/-- **Coinduction along the identity.** If the action map of `π` is jointly continuous,
evaluation at `1` is an equivalence from the coinduction of `π` along the identity of `H` to `π`.
The inverse sends `v` to the orbit map `h ↦ π h v`. -/
def coindIdEquiv (hπ : Continuous fun p : H × V => π p.1 p.2) :
    (π.coind (ContinuousMonoidHom.id H)).Equiv π :=
  let orbit : C(V, C(H, V)) := (ContinuousMap.mk _ (hπ.comp continuous_swap)).curry
  .mk
    { toFun f := (f : C(H, V)) 1
      invFun v := ⟨orbit v, fun g h => by simp [orbit]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv f := by
        ext h
        simpa [orbit] using (f.property h 1).symm
      right_inv v := by simp [orbit]
      continuous_toFun := (continuous_eval_const 1).comp continuous_subtypeVal
      continuous_invFun := orbit.continuous.subtype_mk _ }
    fun g => by
      ext f
      simpa using f.property g 1

variable {π} {hπ : Continuous fun p : H × V => π p.1 p.2}

/-- Coinduction along the identity is identified with `π` by evaluation at `1`. -/
@[simp]
theorem coindIdEquiv_apply (f : π.coindV (ContinuousMonoidHom.id H)) :
    coindIdEquiv π hπ f = (f : C(H, V)) 1 :=
  (rfl)

/-- The inverse of `coindIdEquiv` sends `v` to its orbit map `h ↦ π h v`. -/
@[simp]
theorem coindIdEquiv_symm_apply_coe_apply (v : V) (h : H) :
    ((coindIdEquiv π hπ).symm v : C(H, V)) h = π h v :=
  (rfl)

variable (π) in
/-- If the action map of `π` is jointly continuous, evaluation at `1` on the coinduction of `π`
along the identity is bijective. -/
theorem bijective_coindEvalOne_id (hπ : Continuous fun p : H × V => π p.1 p.2) :
    Function.Bijective (coindEvalOne (ContinuousMonoidHom.id H) π) :=
  (coindIdEquiv π hπ).toContinuousLinearEquiv.bijective

end Identity

end ContRepresentation

namespace TopRep

universe u v₁ v₂ w

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v₁} {H : Type v₂}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The continuous coinduction of a topological representation along `φ : G →ₜ* H`. -/
abbrev coind (φ : G →ₜ* H) (X : TopRep.{w} R G) : TopRep R H :=
  of (X.ρ.coind φ)

variable (φ : G →ₜ* H)

/-- The **coinduction functor** along `φ : G →ₜ* H`, sending a continuous intertwining map to
postcomposition with it. -/
abbrev coindFunctor : TopRep.{max v₂ w} R G ⥤ TopRep.{max v₂ w} R H where
  obj X := coind φ X
  map f := ofHom (ContRepresentation.coindMap φ f.hom)

instance : (coindFunctor.{u, v₁, v₂, w} (R := R) φ).Additive where
  map_add := (rfl)

/-- **Evaluation at `1`** as a natural transformation from coinduction along `φ` followed by
restriction along `φ` to the identity: the counit of coinduction. Its component at `X` is
`ContRepresentation.coindEvalOne φ X.ρ`. -/
def coindEvalOne :
    coindFunctor φ ⋙ resFunctor (φ : G →* H) ⟶ 𝟭 (TopRep.{max v₂ w} R G) where
  app X := ofHom (X.ρ.coindEvalOne φ)
  naturality _ _ f := hom_ext (ContRepresentation.coindEvalOne_comp_coindMap φ f.hom).symm

/-- The component of the counit at `X` is evaluation at `1`. -/
@[simp]
theorem hom_coindEvalOne_app (X : TopRep.{max v₂ w} R G) :
    ((coindEvalOne φ).app X).hom = X.ρ.coindEvalOne φ :=
  (rfl)

end TopRep
