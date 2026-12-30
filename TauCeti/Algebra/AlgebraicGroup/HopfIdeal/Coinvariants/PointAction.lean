/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Translation
import TauCeti.Algebra.Algebra.Hom.CodRestrictOfInjective
import TauCeti.RingTheory.TensorProduct.Injective

/-!
# The action of an affine group on the spectrum of its coinvariants

Let `G = Spec H` be an affine group over a commutative ring `R`, flat over `R`, and let `N` be the
closed subgroup cut out by a Hopf ideal `I`. The functions on `G` invariant under right translation
by `N` form a left coideal subalgebra `B = H^{co H/I}` of `H`, so the comultiplication of `H`
restricts to an algebra map `B → H ⊗ B`. On points it is a left action of `G` on `Spec B`, with
values in every commutative `R`-algebra `A`, for which the projection `G → Spec B` is equivariant.
When `Spec B` represents the homogeneous quotient `G/N`, this is the action `x · gN = xgN`.

`TauCeti.HopfIdeal.coinvariantsLeftTranslation` is the action of the points with values in `R`.
Here the acting points have values in the same algebra `A` as the points acted on, so the action
is a morphism of schemes `G × Spec B → Spec B`. The subgroup `N` need not be normal.

## Main declarations

* `TauCeti.HopfIdeal.coinvariantsCoact`: the algebra map `B → H ⊗ B`.
* `TauCeti.HopfIdeal.coinvariantsCoact_eq_iff`: its values are determined in `H ⊗ H`.
* `TauCeti.HopfIdeal.coinvariantsPointAct`: the action of an `A`-point of `G` on an `A`-point of
  `Spec B`.
* `TauCeti.HopfIdeal.coinvariantsPointAct_comp_val`: the projection `G → Spec B` is equivariant.
* `TauCeti.HopfIdeal.coinvariantsPointAct_one`, `TauCeti.HopfIdeal.coinvariantsPointAct_mul`: the
  laws of a left action.
* `TauCeti.HopfIdeal.comp_coinvariantsPointAct`: the action is natural in the algebra of values.
* `TauCeti.HopfIdeal.coinvariantsPointAct_mapValue_ofId`: the points with values in `R` act through
  `TauCeti.HopfIdeal.coinvariantsLeftTranslation`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} [Module.Flat R H]
  (I : HopfIdeal R H)

/-- The comultiplication of `H` restricted to the coinvariants `B`, as an algebra map `B → H ⊗ B`.
It is the left action of `G = Spec H` on `Spec B`. -/
noncomputable def coinvariantsCoact : I.coinvariants →ₐ[R] H ⊗[R] I.coinvariants :=
  ((Bialgebra.comulAlgHom R H).comp I.coinvariants.val).codRestrictOfInjective
    (Algebra.TensorProduct.map (AlgHom.id R H) I.coinvariants.val)
    (Algebra.TensorProduct.map_id_left_injective _ Subtype.val_injective) fun b ↦ by
      obtain ⟨y, hy⟩ := comul_mem_range_lTensor_of_mem_coinvariants b.property
      exact ⟨y, (AlgHom.lTensor_toLinearMap_apply H I.coinvariants.val y).symm.trans hy⟩

/-- The coaction on the coinvariants followed by the inclusion `H ⊗ B → H ⊗ H` is the
comultiplication of `H` restricted to the coinvariants. -/
theorem map_id_val_comp_coinvariantsCoact :
    (Algebra.TensorProduct.map (AlgHom.id R H) I.coinvariants.val).comp I.coinvariantsCoact =
      (Bialgebra.comulAlgHom R H).comp I.coinvariants.val :=
  AlgHom.codRestrictOfInjective_comp ..

/-- The coaction on the coinvariants is the restriction of the comultiplication. -/
@[simp]
theorem map_id_val_coinvariantsCoact (b : I.coinvariants) :
    Algebra.TensorProduct.map (AlgHom.id R H) I.coinvariants.val (I.coinvariantsCoact b) =
      Coalgebra.comul (R := R) (b : H) :=
  AlgHom.congr_fun I.map_id_val_comp_coinvariantsCoact b

/-- An element of `H ⊗ B` is the coaction of `b` if its image in `H ⊗ H` is the comultiplication
of `b`. -/
theorem coinvariantsCoact_eq_iff {b : I.coinvariants} {t : H ⊗[R] I.coinvariants} :
    I.coinvariantsCoact b = t ↔
      Algebra.TensorProduct.map (AlgHom.id R H) I.coinvariants.val t =
        Coalgebra.comul (R := R) (b : H) := by
  rw [← map_id_val_coinvariantsCoact,
    (Algebra.TensorProduct.map_id_left_injective _ Subtype.val_injective).eq_iff, eq_comm]

section Points

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The left action of a point `g` of `G = Spec H` on a point `x` of the spectrum of the
coinvariants, both with values in `A`. -/
noncomputable def coinvariantsPointAct (g : WithConv (H →ₐ[R] A)) (x : I.coinvariants →ₐ[R] A) :
    I.coinvariants →ₐ[R] A :=
  (Algebra.TensorProduct.lift g.ofConv x fun _ _ ↦ .all _ _).comp I.coinvariantsCoact

theorem coinvariantsPointAct_def (g : WithConv (H →ₐ[R] A)) (x : I.coinvariants →ₐ[R] A) :
    I.coinvariantsPointAct g x =
      (Algebra.TensorProduct.lift g.ofConv x fun _ _ ↦ .all _ _).comp I.coinvariantsCoact :=
  (rfl)

theorem coinvariantsPointAct_apply (g : WithConv (H →ₐ[R] A)) (x : I.coinvariants →ₐ[R] A)
    (b : I.coinvariants) :
    I.coinvariantsPointAct g x b =
      Algebra.TensorProduct.lift g.ofConv x (fun _ _ ↦ .all _ _) (I.coinvariantsCoact b) := by
  rw [coinvariantsPointAct_def, AlgHom.comp_apply]

/-- **The projection is equivariant.** A point `g` of `G` takes the image of a point `h` of `G` in
the spectrum of the coinvariants to the image of `g * h`. -/
@[simp]
theorem coinvariantsPointAct_comp_val (g h : WithConv (H →ₐ[R] A)) :
    I.coinvariantsPointAct g (h.ofConv.comp I.coinvariants.val) =
      (g * h).ofConv.comp I.coinvariants.val := by
  ext b
  have hlift : Algebra.TensorProduct.lift g.ofConv (h.ofConv.comp I.coinvariants.val)
      (fun _ _ ↦ .all _ _) = (Algebra.TensorProduct.lift g.ofConv h.ofConv fun _ _ ↦ .all _ _).comp
        (Algebra.TensorProduct.map (AlgHom.id R H) I.coinvariants.val) := by
    ext <;> simp
  rw [coinvariantsPointAct_apply, hlift, AlgHom.comp_apply, map_id_val_coinvariantsCoact,
    AlgHom.comp_apply, Subalgebra.coe_val, AlgHom.convMul_apply]

/-- The action on the spectrum of the coinvariants is natural in the algebra of values. -/
theorem comp_coinvariantsPointAct {A' : Type*} [CommRing A'] [Algebra R A'] (f : A →ₐ[R] A')
    (g : WithConv (H →ₐ[R] A)) (x : I.coinvariants →ₐ[R] A) :
    f.comp (I.coinvariantsPointAct g x) =
      I.coinvariantsPointAct (AlgHom.mapValue f g) (f.comp x) := by
  rw [coinvariantsPointAct_def, coinvariantsPointAct_def, ← AlgHom.comp_assoc]
  congr 1
  ext <;> simp

/-- The unit point of `G` acts trivially on the spectrum of the coinvariants. -/
@[simp]
theorem coinvariantsPointAct_one (x : I.coinvariants →ₐ[R] A) :
    I.coinvariantsPointAct 1 x = x := by
  -- It is enough to treat the universal point, which embeds into a point of `G`.
  have h : I.coinvariantsPointAct 1 (AlgHom.id R I.coinvariants) = AlgHom.id R _ := by
    refine (AlgHom.cancel_left (f := I.coinvariants.val) Subtype.val_injective).mp ?_
    have := I.coinvariantsPointAct_comp_val 1 (toConv (AlgHom.id R H))
    rwa [one_mul, ofConv_toConv, AlgHom.id_comp, ← AlgHom.comp_id I.coinvariants.val,
      ← map_one (AlgHom.mapValue (H := H) I.coinvariants.val), ← comp_coinvariantsPointAct] at this
  simpa only [comp_coinvariantsPointAct, map_one, AlgHom.comp_id] using congrArg x.comp h

/-- A point `g` of `G` with values in `R` acts through the left translation of the coinvariants
by `g`. -/
theorem coinvariantsPointAct_mapValue_ofId (g : WithConv (H →ₐ[R] R)) (x : I.coinvariants →ₐ[R] A) :
    I.coinvariantsPointAct (AlgHom.mapValue (Algebra.ofId R A) g) x =
      x.comp (I.coinvariantsLeftTranslation g).toAlgHom := by
  -- As for the unit, it is enough to treat the universal point.
  have h : I.coinvariantsPointAct (AlgHom.mapValue (Algebra.ofId R _) g)
      (AlgHom.id R I.coinvariants) = (I.coinvariantsLeftTranslation g).toAlgHom := by
    refine (AlgHom.cancel_left (f := I.coinvariants.val) Subtype.val_injective).mp ?_
    have := I.comp_coinvariantsLeftTranslation g (toConv (AlgHom.id R H))
    rw [← coinvariantsPointAct_comp_val, ofConv_toConv, AlgHom.id_comp] at this
    rw [this, comp_coinvariantsPointAct, AlgHom.comp_id, AlgHom.mapValue_mapValue_ofId]
  have := congrArg x.comp h
  rwa [comp_coinvariantsPointAct, AlgHom.comp_id, AlgHom.mapValue_mapValue_ofId] at this

/-- The product law for the images under `f` of points `g₀`, `h₀`, `x₀` with values in `A₀`, if `x₀`
becomes the image of a point of `G` after an injective extension of `A₀`. -/
private theorem coinvariantsPointAct_mul_of_comp_eq {A₀ A' : Type*} [CommRing A₀] [Algebra R A₀]
    [CommRing A'] [Algebra R A'] (ι : A₀ →ₐ[R] A') (hι : Function.Injective ι) (f : A₀ →ₐ[R] A)
    {g₀ h₀ : H →ₐ[R] A₀} {x₀ : I.coinvariants →ₐ[R] A₀} {p : WithConv (H →ₐ[R] A')}
    (hp : ι.comp x₀ = p.ofConv.comp I.coinvariants.val) {g h : WithConv (H →ₐ[R] A)}
    {x : I.coinvariants →ₐ[R] A} (hg : f.comp g₀ = g.ofConv) (hh : f.comp h₀ = h.ofConv)
    (hx : f.comp x₀ = x) :
    I.coinvariantsPointAct (g * h) x = I.coinvariantsPointAct g (I.coinvariantsPointAct h x) := by
  have huniv : I.coinvariantsPointAct (toConv g₀ * toConv h₀) x₀ =
      I.coinvariantsPointAct (toConv g₀) (I.coinvariantsPointAct (toConv h₀) x₀) := by
    refine (AlgHom.cancel_left hι).mp ?_
    simp only [comp_coinvariantsPointAct, map_mul, hp, coinvariantsPointAct_comp_val, mul_assoc]
  have hg' : AlgHom.mapValue f (toConv g₀) = g := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, hg, toConv_ofConv]
  have hh' : AlgHom.mapValue f (toConv h₀) = h := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, hh, toConv_ofConv]
  rw [← hg', ← hh', ← hx, ← map_mul, ← comp_coinvariantsPointAct, ← comp_coinvariantsPointAct,
    ← comp_coinvariantsPointAct, huniv]

/-- The product of two points of `G` acts as the composite of their actions. -/
theorem coinvariantsPointAct_mul (g h : WithConv (H →ₐ[R] A)) (x : I.coinvariants →ₐ[R] A) :
    I.coinvariantsPointAct (g * h) x = I.coinvariantsPointAct g (I.coinvariantsPointAct h x) := by
  -- `(g, h, x)` is an image of the universal triple, with values in `H ⊗ (H ⊗ B)`, and the
  -- embedding into `H ⊗ (H ⊗ H)` takes the universal point of `Spec B` to the image of a point
  -- of `G`.
  refine I.coinvariantsPointAct_mul_of_comp_eq
    (A₀ := H ⊗[R] (H ⊗[R] I.coinvariants)) (A' := H ⊗[R] (H ⊗[R] H))
    (Algebra.TensorProduct.map (AlgHom.id R H)
      (Algebra.TensorProduct.map (AlgHom.id R H) I.coinvariants.val))
    (Algebra.TensorProduct.map_id_left_injective _
      (Algebra.TensorProduct.map_id_left_injective _ Subtype.val_injective))
    (Algebra.TensorProduct.lift g.ofConv
      (Algebra.TensorProduct.lift h.ofConv x fun _ _ ↦ .all _ _) fun _ _ ↦ .all _ _)
    (g₀ := Algebra.TensorProduct.includeLeft)
    (h₀ := Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
    (x₀ := Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
    (p := toConv (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight))
    (AlgHom.ext fun b ↦ ?_) ?_ ?_ ?_
  · simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul, map_one, Subalgebra.coe_val]
  all_goals ext; simp

end Points

end TauCeti.HopfIdeal
