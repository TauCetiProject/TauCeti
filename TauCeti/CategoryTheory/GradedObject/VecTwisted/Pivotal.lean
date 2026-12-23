/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.MonoidalAut
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The canonical pivotal structure on `Vec^ω_G`

Let `R` be a commutative ring, `G` a group and `c` a normalized three-cocycle `ω` on `G` with values
in `Rˣ`. An object `X` of `VecTwisted R G c` has finite projective components, so each `X i` is
canonically isomorphic to its double dual, and `Xᘁᘁ` has the double dual of `X i` in degree `i`.
These isomorphisms may be scaled by any function `u` from the degrees to `Rˣ`, and the result
`VecTwisted.doubleRightDualNatIso u` is a natural isomorphism from the identity to the double right
dual functor. The associator is twisted, so it need not be monoidal for `u = 1`: it is monoidal
exactly when `u` satisfies the identity
`u(z) ω(y⁻¹, x⁻¹, z) ω(x⁻¹, x, y)⁻¹ = u(x) u(y) ω(x, y, z⁻¹) ω(y, y⁻¹, x⁻¹)⁻¹` for all `x`, `y` and
`z = xy` (`VecTwisted.isMonoidal_doubleRightDualNatIso_iff`).

By the cocycle identity the function `u(g) = ω(g, g⁻¹, g)` is a solution, over every commutative
ring and for every group. This is the canonical pivotal structure of `Vec^ω_G`. All others are its
twists by the characters `G →* Rˣ` (`VecTwisted.existsUnique_character_smul_eq`).

Monoidality is checked on elements: a morphism into `Xᘁᘁ` is determined by the bilinear forms
`VecTwisted.homForm` obtained by pairing it with `Xᘁ`, and both sides of the monoidality equation
pair with `φ ⊗ ψ` in `Yᘁ ⊗ Xᘁ` to a multiple of `ψ(x) φ(y)`.

## Main declarations

* `TauCeti.VecTwisted.doubleRightDualNatIso`: the comparison with the double dual scaled by a
  function of the degree, whose components `TauCeti.VecTwisted.doubleRightDualIso` are
  characterized by `TauCeti.VecTwisted.homForm_doubleRightDualIso_hom`.
* `TauCeti.VecTwisted.isMonoidal_doubleRightDualNatIso_iff`: the criterion for it to be monoidal.
* `TauCeti.VecTwisted.canonicalPivotalCategory`: the canonical pivotal structure.
* `TauCeti.VecTwisted.characterMonoidalAut_smul_canonicalPivotalCategory_pivotalIso`: the
  components of the twist of the canonical structure by a character.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.7
* V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories I*,
  Selecta Math. **16** (2010), Proposition 2.3
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R] [Group G] {c : GradedObject.TwistingCocycle (Additive G) R}

/-- The component `X n ≅ Xᘁᘁ n` of the comparison with the double dual: `X n` and the component
of `Xᘁᘁ` in degree `- -n` are both right duals of the component of `Xᘁ` in degree `-n`, the first
through the braiding of modules. -/
private def bidualIsoApp (X : VecTwisted R G c) (n : Additive G) :
    X.obj n ≅ (rightDual (rightDual X)).obj n :=
  rightDualIso (BraidedCategory.exactPairing_swap (X.obj n) ((rightDual X).obj (-n)))
      (exactPairingObjRightDualObj (rightDual X) (-n)) ≪≫
    eqToIso (congrArg (rightDual (rightDual X)).obj (neg_neg n))

/-- Evaluating the double dual of `x` at `φ` is evaluating `φ` at `x`. -/
private theorem bidualIsoApp_evaluation (X : VecTwisted R G c) (n : Additive G)
    (x : X.obj n) (φ : (rightDual X).obj (-n)) :
    (ε_ ((rightDual X).obj (-n)) ((rightDual (rightDual X)).obj (- -n))).hom
      ((eqToHom (congrArg (rightDual (rightDual X)).obj (neg_neg n).symm)).hom
        ((bidualIsoApp X n).hom.hom x) ⊗ₜ φ) =
      (ε_ (X.obj n) ((rightDual X).obj (-n))).hom (φ ⊗ₜ x) := by
  have h : (bidualIsoApp X n).hom ≫
      eqToHom (congrArg (rightDual (rightDual X)).obj (neg_neg n).symm) =
        (rightDualIso (BraidedCategory.exactPairing_swap (X.obj n) ((rightDual X).obj (-n)))
          (exactPairingObjRightDualObj (rightDual X) (-n))).hom := by
    simp [bidualIsoApp]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, h]
  exact congr(($(ExactPairing.rightDualIso_hom_whiskerRight_evaluation
    (BraidedCategory.exactPairing_swap (X.obj n) ((rightDual X).obj (-n)))
    (exactPairingObjRightDualObj (rightDual X) (-n)))).hom (x ⊗ₜ φ))

variable [DecidableEq G]

/-- The comparison `X ≅ Xᘁᘁ` of an object of `Vec^ω_G` with its double dual, scaled by a cochain
`u`: in degree `i` it is `u i` times the comparison of the module `X i` with its double dual. It is
characterized by `VecTwisted.homForm_doubleRightDualIso_hom`. -/
def doubleRightDualIso (u : Additive G → Rˣ) (X : VecTwisted R G c) : X ≅ (Xᘁ)ᘁ :=
  ObjectProperty.isoMk _ <| CategoryTheory.GradedObject.isoMk _ _ fun n ↦
    { hom := (u n : R) • (bidualIsoApp X n).hom
      inv := (((u n)⁻¹ : Rˣ) : R) • (bidualIsoApp X n).inv
      hom_inv_id := by simp [Linear.comp_smul, smul_smul, ← Units.val_mul]
      inv_hom_id := by simp [Linear.comp_smul, smul_smul, ← Units.val_mul] }

private theorem doubleRightDualIso_hom_hom (u : Additive G → Rˣ) (X : VecTwisted R G c)
    (n : Additive G) :
    (doubleRightDualIso u X).hom.hom n = (u n : R) • (bidualIsoApp X n).hom :=
  -- Both `ObjectProperty.isoMk` and `GradedObject.isoMk` keep the given components by definition.
  (rfl)

/-- The scaled comparison with the double dual turns the pairing of `Xᘁ` with `Xᘁᘁ` into the
pairing of `X` with `Xᘁ`: on `x` of degree `i`, evaluation at `φ` is `u i * φ(x)`. -/
theorem homForm_doubleRightDualIso_hom (u : Additive G → Rˣ) (X : VecTwisted R G c)
    {i j : Additive G} (h : i + j = 0) (h' : j + i = 0) (x : X.obj i) (φ : (Xᘁ).obj j) :
    homForm (ε_ (Xᘁ) ((Xᘁ)ᘁ)) h (((doubleRightDualIso u X).hom.hom i).hom x) φ =
      u i * homForm (ε_ X (Xᘁ)) h' φ x := by
  obtain rfl : j = -i := eq_neg_of_add_eq_zero_right h
  rw [doubleRightDualIso_hom_hom, ModuleCat.hom_smul, LinearMap.smul_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  refine congrArg _ ((homForm_rightDual_evaluation (Xᘁ) h _ φ).trans
    ((bidualIsoApp_evaluation X i x φ).trans ?_))
  rw [homForm_rightDual_evaluation]
  simp

/-- Scaling the comparison with the double dual by a product of cochains. -/
theorem doubleRightDualIso_mul_hom_hom (u v : Additive G → Rˣ) (X : VecTwisted R G c)
    (n : Additive G) :
    (doubleRightDualIso (fun i ↦ u i * v i) X).hom.hom n =
      (u n : R) • (doubleRightDualIso v X).hom.hom n := by
  rw [doubleRightDualIso_hom_hom, doubleRightDualIso_hom_hom, smul_smul, Units.val_mul]

/-- The scaled comparison with the double dual is natural. -/
theorem doubleRightDualIso_hom_naturality (u : Additive G → Rˣ) {X Y : VecTwisted R G c}
    (f : X ⟶ Y) :
    f ≫ (doubleRightDualIso u Y).hom = (doubleRightDualIso u X).hom ≫ fᘁᘁ := by
  refine ExactPairing.rightHom_ext (X := Yᘁ) (homForm_ext fun i j h x φ ↦ ?_)
  have h' : j + i = 0 := by rw [eq_neg_of_add_eq_zero_right h, neg_add_cancel]
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc]
  refine (homForm_whiskerRight_comp f _ h x φ).trans <|
    (homForm_whiskerRight_comp (doubleRightDualIso u Y).hom _ h _ φ).trans <|
    (homForm_doubleRightDualIso_hom u Y h h' _ φ).trans <| Eq.symm <|
    (homForm_whiskerLeft_comp (fᘁ) _ h x φ).trans <|
    (homForm_whiskerRight_comp (doubleRightDualIso u X).hom _ h x _).trans <|
    (homForm_doubleRightDualIso_hom u X h h' x _).trans (congrArg _ ?_)
  refine (homForm_whiskerRight_comp (fᘁ) _ h' φ x).symm.trans ?_
  rw [rightAdjointMate_comp_evaluation]
  exact homForm_whiskerLeft_comp f _ h' φ x

/-- The natural isomorphism from the identity to the double right dual functor of `Vec^ω_G` which
in degree `i` is `u i` times the comparison of modules with their double duals. -/
def doubleRightDualNatIso (u : Additive G → Rˣ) :
    𝟭 (VecTwisted R G c) ≅ doubleRightDualFunctor (VecTwisted R G c) :=
  NatIso.ofComponents (doubleRightDualIso u) (doubleRightDualIso_hom_naturality u)

/-- The components of `VecTwisted.doubleRightDualNatIso` are the scaled comparisons
`VecTwisted.doubleRightDualIso`. -/
@[simp]
theorem doubleRightDualNatIso_hom_app (u : Additive G → Rˣ) (X : VecTwisted R G c) :
    (doubleRightDualNatIso u).hom.app X = (doubleRightDualIso u X).hom :=
  (rfl)

/-- The components of the inverse of `VecTwisted.doubleRightDualNatIso` are the inverses of the
scaled comparisons `VecTwisted.doubleRightDualIso`. -/
@[simp]
theorem doubleRightDualNatIso_inv_app (u : Additive G → Rˣ) (X : VecTwisted R G c) :
    (doubleRightDualNatIso u).inv.app X = (doubleRightDualIso u X).inv :=
  (rfl)

section Tensor

variable (u : Additive G → Rˣ) (X Y : VecTwisted R G c)

/-- The comparison of `X ⊗ Y` with its double dual, evaluated through `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. -/
private theorem homForm_doubleRightDualIso_tensor {p q : Additive G} (h : p + q = 0)
    (h' : q + p = 0) (z : (X ⊗ Y).obj p) (w : (Yᘁ ⊗ Xᘁ).obj q) :
    homForm (ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ)) h (((doubleRightDualIso u (X ⊗ Y)).hom.hom p).hom z)
        (((rightDualTensorIso X Y).inv.hom q).hom w) =
      u p * homForm (ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)) h' w z := by
  rw [homForm_doubleRightDualIso_hom u (X ⊗ Y) h h', ← homForm_whiskerRight_comp,
    rightDualTensorIso_inv_whiskerRight_evaluation]

/-- The tensor comparison of the double dual, evaluated through `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, is the
tensor product pairing of the double duals. -/
private theorem homForm_doubleRightDualFunctor_μ {p q : Additive G} (h : p + q = 0)
    (z : ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ : VecTwisted R G c).obj p) (w : (Yᘁ ⊗ Xᘁ).obj q) :
    homForm (ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ)) h
        (((Functor.LaxMonoidal.μ (doubleRightDualFunctor (VecTwisted R G c)) X Y).hom p).hom z)
        (((rightDualTensorIso X Y).inv.hom q).hom w) =
      homForm (ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ)) h z w := by
  have hμ : Functor.LaxMonoidal.μ (doubleRightDualFunctor (VecTwisted R G c)) X Y ▷ (X ⊗ Y)ᘁ ≫
      ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ) =
        ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) ◁ (rightDualTensorIso X Y).hom ≫
          ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) := by
    -- The type of `f` presents the objects of the double dual functor as iterated duals.
    refine (congrArg (fun f : (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ ⟶ ((X ⊗ Y)ᘁ)ᘁ ↦ f ▷ (X ⊗ Y)ᘁ ≫ ε_ _ _)
      (doubleRightDualFunctor_μ _ X Y)).trans ?_
    rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc, rightDualTensorIso_inv_whiskerRight_evaluation]
  refine (homForm_whiskerRight_comp _ _ h z _).symm.trans ?_
  refine (congrArg (fun f ↦ homForm f h z (((rightDualTensorIso X Y).inv.hom q).hom w)) hμ).trans ?_
  refine (homForm_whiskerLeft_comp _ _ h z w).symm.trans ?_
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

variable {X Y} in
/-- The comparison of `X ⊗ Y` with its double dual, evaluated on homogeneous elements `x`, `y` and
functionals `φ`, `ψ` of matching degrees: `ψ(x) φ(y)`, scaled by `u` and by the associators in the
tensor product pairing. -/
private theorem homForm_tensor_matching {i j : Additive G} (x : X.obj i) (y : Y.obj j)
    (φ : (Yᘁ).obj (-j)) (ψ : (Xᘁ).obj (-i)) (h : (i + j) + (-j + -i) = 0) :
    homForm (ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ)) h
        (((doubleRightDualIso u (X ⊗ Y)).hom.hom (i + j)).hom (tmul X Y rfl x y))
        (((rightDualTensorIso X Y).inv.hom (-j + -i)).hom (tmul Yᘁ Xᘁ rfl φ ψ)) =
      ((u (i + j) * (c.ω (-j) (-i) (i + j) * (c.ω (-i) i j)⁻¹) : Rˣ) : R) *
        (homForm (ε_ X Xᘁ) (neg_add_cancel i) ψ x *
          homForm (ε_ Y Yᘁ) (neg_add_cancel j) φ y) := by
  have h' : (-j + -i) + (i + j) = 0 := by rw [← neg_add_rev, neg_add_cancel]
  rw [homForm_doubleRightDualIso_tensor u X Y h h', homForm_tensor_evaluation rfl rfl h'
    (neg_add_cancel i) (neg_add_cancel j)]
  simp only [Units.val_mul]
  ring

variable {X Y} in
/-- The other side of `homForm_tensor_matching`: the tensor product of the comparisons of `X` and
`Y` with their double duals, evaluated on homogeneous elements of matching degrees. -/
private theorem homForm_tensorHom_matching {i j : Additive G} (x : X.obj i) (y : Y.obj j)
    (φ : (Yᘁ).obj (-j)) (ψ : (Xᘁ).obj (-i)) (h : (i + j) + (-j + -i) = 0) :
    homForm (ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ)) h
        (((Functor.LaxMonoidal.μ (doubleRightDualFunctor (VecTwisted R G c)) X Y).hom
          (i + j)).hom (tmul (Xᘁ)ᘁ (Yᘁ)ᘁ rfl (((doubleRightDualIso u X).hom.hom i).hom x)
            (((doubleRightDualIso u Y).hom.hom j).hom y)))
        (((rightDualTensorIso X Y).inv.hom (-j + -i)).hom (tmul Yᘁ Xᘁ rfl φ ψ)) =
      ((u i * u j * (c.ω i j (-j + -i) * (c.ω j (-j) (-i))⁻¹) : Rˣ) : R) *
        (homForm (ε_ X Xᘁ) (neg_add_cancel i) ψ x *
          homForm (ε_ Y Yᘁ) (neg_add_cancel j) φ y) := by
  rw [homForm_doubleRightDualFunctor_μ X Y h, homForm_tensor_evaluation rfl rfl h
      (add_neg_cancel j) (add_neg_cancel i),
    homForm_doubleRightDualIso_hom u X (add_neg_cancel i) (neg_add_cancel i),
    homForm_doubleRightDualIso_hom u Y (add_neg_cancel j) (neg_add_cancel j)]
  simp only [Units.val_mul]
  ring

private theorem tensorHom_comp_apply_tmul {i j p : Additive G} (hij : i + j = p) (x : X.obj i)
    (y : Y.obj j) :
    ((((doubleRightDualIso u X).hom ⊗ₘ (doubleRightDualIso u Y).hom) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor (VecTwisted R G c)) X Y).hom p).hom
          (tmul X Y hij x y) =
      ((Functor.LaxMonoidal.μ (doubleRightDualFunctor (VecTwisted R G c)) X Y).hom p).hom
        (tmul (Xᘁ)ᘁ (Yᘁ)ᘁ hij (((doubleRightDualIso u X).hom.hom i).hom x)
          (((doubleRightDualIso u Y).hom.hom j).hom y)) :=
  congrArg ((Functor.LaxMonoidal.μ (doubleRightDualFunctor (VecTwisted R G c)) X Y).hom p).hom
    (tensorHom_hom_tmul _ _ hij x y)

/-- Two morphisms into `(X ⊗ Y)ᘁᘁ` agree as soon as their pairings with tensor products of
homogeneous elements of `Yᘁ` and `Xᘁ` do. -/
private theorem hom_ext_tensor {a b : X ⊗ Y ⟶ ((X ⊗ Y)ᘁ)ᘁ}
    (H : ∀ (i j k l p q : Additive G) (hij : i + j = p) (hkl : k + l = q) (h : p + q = 0)
      (x : X.obj i) (y : Y.obj j) (φ : (Yᘁ).obj k) (ψ : (Xᘁ).obj l),
      homForm (ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ)) h ((a.hom p).hom (tmul X Y hij x y))
          (((rightDualTensorIso X Y).inv.hom q).hom (tmul Yᘁ Xᘁ hkl φ ψ)) =
        homForm (ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ)) h ((b.hom p).hom (tmul X Y hij x y))
          (((rightDualTensorIso X Y).inv.hom q).hom (tmul Yᘁ Xᘁ hkl φ ψ))) : a = b := by
  refine ExactPairing.rightHom_ext (X := (X ⊗ Y)ᘁ) ?_
  rw [← cancel_epi ((X ⊗ Y) ◁ (rightDualTensorIso X Y).inv)]
  refine homForm_ext fun p q h z w ↦ ?_
  refine (homForm_whiskerLeft_comp _ _ h z w).trans <|
    (homForm_whiskerRight_comp _ _ h z _).trans <| Eq.symm <|
    (homForm_whiskerLeft_comp _ _ h z w).trans <|
    (homForm_whiskerRight_comp _ _ h z _).trans <| Eq.symm ?_
  -- Both sides are bilinear in `z` and `w`, so tensor products of homogeneous elements suffice.
  let B (a : X ⊗ Y ⟶ ((X ⊗ Y)ᘁ)ᘁ) : (X ⊗ Y).obj p →ₗ[R] (Yᘁ ⊗ Xᘁ).obj q →ₗ[R] R :=
    ((homForm (ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ)) h).comp (a.hom p).hom).compl₂
      ((rightDualTensorIso X Y).inv.hom q).hom
  have hB : B a = B b := linearMap_ext_tmul fun i j hij x y ↦
    linearMap_ext_tmul fun k l hkl φ ψ ↦ H i j k l p q hij hkl h x y φ ψ
  exact congr($hB z w)

/-- The comparison with the double dual is compatible with the tensor product of `X` and `Y` when
the scalars satisfy the pivotal cochain identity. -/
private theorem doubleRightDualIso_tensor_hom
    (hu : ∀ i j : Additive G,
      u (i + j) * (c.ω (-j) (-i) (i + j) * (c.ω (-i) i j)⁻¹) =
        u i * u j * (c.ω i j (-j + -i) * (c.ω j (-j) (-i))⁻¹)) :
    (doubleRightDualIso u (X ⊗ Y)).hom =
      ((doubleRightDualIso u X).hom ⊗ₘ (doubleRightDualIso u Y).hom) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor (VecTwisted R G c)) X Y := by
  refine hom_ext_tensor X Y fun i j k l p q hij hkl h x y φ ψ ↦ ?_
  refine Eq.trans ?_ (congrArg (fun w ↦ homForm (ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ)) h w
    (((rightDualTensorIso X Y).inv.hom q).hom (tmul Yᘁ Xᘁ hkl φ ψ)))
    (tensorHom_comp_apply_tmul u X Y hij x y).symm)
  have hsum : k + (l + i) + j = 0 := by
    rw [← add_assoc, hkl, add_assoc, hij, eq_neg_of_add_eq_zero_right h, neg_add_cancel]
  by_cases hli : l + i = 0
  · obtain rfl : k = -j := eq_neg_of_add_eq_zero_left (by rwa [hli, add_zero] at hsum)
    obtain rfl : l = -i := eq_neg_of_add_eq_zero_left hli
    subst hij hkl
    rw [homForm_tensor_matching u x y φ ψ h, homForm_tensorHom_matching u x y φ ψ h, hu]
  · have hjk : j + k ≠ 0 := fun h₀ ↦ hli <| by
      rw [eq_neg_of_add_eq_zero_right h₀, add_assoc, neg_add_eq_zero] at hsum
      exact add_eq_right.1 hsum.symm
    have h' : q + p = 0 := by rw [eq_neg_of_add_eq_zero_right h, neg_add_cancel]
    rw [homForm_doubleRightDualIso_tensor u X Y h h', homForm_doubleRightDualFunctor_μ X Y h,
      homForm_tensor_evaluation_of_ne hkl hij h' hli, homForm_tensor_evaluation_of_ne hij hkl h hjk,
      mul_zero]

/-- **Monoidality of the scaled comparison with the double dual.** Scaling by `u` in each degree
gives a monoidal natural isomorphism from the identity to the double right dual functor of
`Vec^ω_G` if and only if, for all `x` and `y` with product `z = xy`,
`u(z) ω(y⁻¹, x⁻¹, z) ω(x⁻¹, x, y)⁻¹ = u(x) u(y) ω(x, y, z⁻¹) ω(y, y⁻¹, x⁻¹)⁻¹`. The grading is
written additively here. -/
theorem isMonoidal_doubleRightDualNatIso_iff :
    NatTrans.IsMonoidal (doubleRightDualNatIso (c := c) u).hom ↔
      ∀ i j : Additive G,
        u (i + j) * (c.ω (-j) (-i) (i + j) * (c.ω (-i) i j)⁻¹) =
          u i * u j * (c.ω i j (-j + -i) * (c.ω j (-j) (-i))⁻¹) := by
  refine ⟨fun hm i j ↦ ?_, fun hu ↦ NatTrans.IsMonoidal.of_tensor _ fun X Y ↦
    (Category.id_comp _).trans (doubleRightDualIso_tensor_hom u X Y hu)⟩
  -- Evaluate monoidality at `δ_i ⊗ δ_j` on the elements corresponding to `1` and dual functionals.
  let X : VecTwisted R G c := delta i.toMul
  let Y : VecTwisted R G c := delta j.toMul
  let eX : X.obj i ≅ ModuleCat.of R R := deltaObjIso i.toMul i rfl
  let eY : Y.obj j ≅ ModuleCat.of R R := deltaObjIso j.toMul j rfl
  obtain ⟨ψ, hψ⟩ := exists_homForm_rightDual_evaluation_eq X i eX.hom.hom
  obtain ⟨φ, hφ⟩ := exists_homForm_rightDual_evaluation_eq Y j eY.hom.hom
  have hψ₁ : homForm (ε_ X Xᘁ) (neg_add_cancel i) ψ (eX.inv.hom 1) = 1 :=
    (hψ _).trans (eX.inv_hom_id_apply 1)
  have hφ₁ : homForm (ε_ Y Yᘁ) (neg_add_cancel j) φ (eY.inv.hom 1) = 1 :=
    (hφ _).trans (eY.inv_hom_id_apply 1)
  have h : (i + j) + (-j + -i) = 0 := by rw [← neg_add_rev, add_neg_cancel]
  have hXY : (doubleRightDualIso u (X ⊗ Y)).hom =
      ((doubleRightDualIso u X).hom ⊗ₘ (doubleRightDualIso u Y).hom) ≫
        Functor.LaxMonoidal.μ (doubleRightDualFunctor (VecTwisted R G c)) X Y :=
    (Category.id_comp _).symm.trans (hm.tensor X Y)
  have h₁ := homForm_tensor_matching u (eX.inv.hom 1) (eY.inv.hom 1) φ ψ h
  have h₂ := homForm_tensorHom_matching u (eX.inv.hom 1) (eY.inv.hom 1) φ ψ h
  rw [hψ₁, hφ₁, mul_one, mul_one] at h₁ h₂
  refine Units.ext (h₁.symm.trans (Eq.trans ?_ h₂))
  rw [hXY]
  exact congrArg (fun w ↦ homForm (ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ)) h w
    (((rightDualTensorIso X Y).inv.hom (-j + -i)).hom (tmul Yᘁ Xᘁ rfl φ ψ)))
    (tensorHom_comp_apply_tmul u X Y rfl _ _)

end Tensor

variable (c) in
/-- **The canonical pivotal structure on `Vec^ω_G`**, over any commutative ring and for any group
`G`: its component at `δ_g` is the comparison of a module with its double dual multiplied by
`ω(g, g⁻¹, g)`. It is not an instance, since `Vec^ω_G` has one pivotal structure for each character
of `G`. -/
@[instance_reducible]
def canonicalPivotalCategory : PivotalCategory (VecTwisted R G c) where
  pivotalIso := doubleRightDualNatIso fun i ↦ c.ω i (-i) i
  pivotalIso_isMonoidal := (isMonoidal_doubleRightDualNatIso_iff _).2 c.ω_add_neg_add_mul

variable (c) in
/-- The pivotal isomorphism of the canonical pivotal structure is the comparison with the double
dual scaled by `ω(g, g⁻¹, g)` in degree `g`. -/
@[simp]
theorem canonicalPivotalCategory_pivotalIso :
    (canonicalPivotalCategory c).pivotalIso =
      doubleRightDualNatIso fun i ↦ c.ω i (-i) i :=
  (rfl)

/-- The pivotal isomorphism of the twist of the canonical pivotal structure by a character `χ` is
the comparison with the double dual scaled by `χ(g) ω(g, g⁻¹, g)` in degree `g`. By
`VecTwisted.existsUnique_character_smul_eq` every pivotal structure on `Vec^ω_G` is of this form,
for a unique `χ`. -/
theorem characterMonoidalAut_smul_canonicalPivotalCategory_pivotalIso (χ : G →* Rˣ) :
    (characterMonoidalAut (c := c) χ • canonicalPivotalCategory c).pivotalIso =
      doubleRightDualNatIso fun i ↦ χ i.toMul * c.ω i (-i) i := by
  ext X : 3
  refine ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun n ↦ ?_)
  exact (characterMonoidalAut_smul_pivotalIso_hom_app_hom χ _ X n).trans
    (doubleRightDualIso_mul_hom_hom (fun i ↦ χ i.toMul) (fun i ↦ c.ω i (-i) i) X n).symm

end TauCeti.VecTwisted
