/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Rigid
public import TauCeti.Algebra.TemperleyLieb.Category.UniversalProperty
public import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# The `R`-linear universal property of the Temperley–Lieb category

Let `C` be an `R`-linear monoidal category, in which the tensor product is `R`-bilinear. A
self-duality `ExactPairing V V` of an object `V` of `C` whose closed circle is `δ`,
`η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)`, determines an `R`-linear strong monoidal functor
`TauCeti.TLCat.lift R δ V hδ : TLCat R δ ⥤ C` sending a single boundary point to `V`, the cup to
the coevaluation and the cap to the evaluation. It is unique up to a monoidal natural isomorphism
compatible with the identifications of the images of the boundary point with `V`
(`TauCeti.TLCat.lift_unique`). Conversely, every `R`-linear strong monoidal functor out of
`TLCat R δ` sends the self-duality of a single boundary point to a self-duality with closed circle
`δ` (`TauCeti.TLCat.coevaluation_comp_evaluation_of_sendsSelfDuality`). So the additive `R`-linear
strong monoidal functors out of `TLCat R δ` correspond to the self-dualities with closed circle
`δ`.

This is the form of the universal property used to build representations of `TLCat R δ`, such as
the evaluation representations on tensor powers of a free module of rank two. No centrality
hypothesis on the closed circle is needed, unlike for the diagram category
`TauCeti.TLDiagCat`: in an `R`-linear monoidal category the scalar `δ • 𝟙 (𝟙_ C)` acts by
`δ • 𝟙 X` on both sides of every object `X` (`TauCeti.circlesCommuteAt_smul_id`).

## Main definitions

* `TauCeti.TLCat.lift`: the `R`-linear strong monoidal functor determined by a self-duality with
  closed circle `δ`.
* `TauCeti.TLCat.liftObjIso`: the image of a single boundary point under `lift R δ V hδ` is `V`.

## Main results

* `TauCeti.TLDiagCat.lift_map_mk_succ`: the functor out of `TLDiagCat` determined by a
  self-duality with closed circle `δ` evaluates each closed circle of a diagram to `δ`.
* `TauCeti.TLCat.lift_sendsSelfDuality`: `lift R δ V hδ` sends the self-duality of a single
  boundary point to that of `V`.
* `TauCeti.SendsSelfDuality.exists_iso`: two additive `R`-linear strong monoidal functors that send
  the self-duality of a single boundary point to that of `V` are monoidally isomorphic.
* `TauCeti.TLCat.lift_unique`: every additive `R`-linear strong monoidal functor with this property
  is monoidally isomorphic to `lift R δ V hδ`.
* `TauCeti.TLCat.coevaluation_comp_evaluation_of_sendsSelfDuality`: the closed circle of a
  self-duality reached by an `R`-linear strong monoidal functor out of `TLCat R δ` is `δ`.

## Implementation notes

The functor `lift R δ V hδ` is the `R`-linear extension `TauCeti.TLCat.liftDiag` of the functor
`TauCeti.TLDiagCat.lift` out of the diagram category given by the universal property of `TLDiagCat`.
That functor evaluates each closed circle to `δ`, because adding a closed circle to a diagram
composes it with the scalar action of the circle on its target
(`TauCeti.TLDiagCat.mk_succ_eq_comp_scalarRightHom`). Uniqueness restricts a competing functor along
the linearization `TauCeti.TLCat.linearize R δ` and applies uniqueness for `TLDiagCat`: a natural
isomorphism between the restrictions of two additive `R`-linear functors out of `TLCat R δ` extends
to one between the functors (`TauCeti.TLCat.functorIsoOfLinearizeIso`).

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u w

namespace TauCeti

/-! ### Closed circles evaluate to `δ` -/

namespace TLDiagCat

variable {R : Type w} [Semiring R] {δ : R}
  {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear R C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C]

/-- **Closed circles evaluate to `δ`**: if the closed circle of a self-duality of `V` in an
`R`-linear monoidal category is `δ`, the functor out of `TLDiagCat` determined by `V` sends a
diagram with one more closed circle to `δ` times the image of the diagram. -/
theorem lift_map_mk_succ {V : C} [ExactPairing V V] (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V)
    (hδ : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) {n m : ℕ} (x : PlanarMatching (n + m)) (c : ℕ) :
    (lift V hc).map (Hom.mk ⟨x, c + 1⟩ : of n ⟶ of m) =
      δ • (lift V hc).map (Hom.mk ⟨x, c⟩ : of n ⟶ of m) := by
  have hcircle : ε (lift V hc) ≫ (lift V hc).map circle ≫ η (lift V hc) = δ • 𝟙 (𝟙_ C) := by
    rw [← hδ, ← (lift_sendsSelfDuality V hc).coevaluation_comp_evaluation, coevaluation_one,
      evaluation_one, cup_comp_cap]
  rw [mk_succ_eq_comp_scalarRightHom, Functor.map_comp, Functor.map_scalarRightHom]
  -- Remove the projection `(End.of _).asHom` of the anonymous endomorphism.
  dsimp only
  rw [hcircle, scalarRightHom_apply_asHom]
  simp

end TLDiagCat

namespace TLCat

/-! ### The functor determined by a self-duality with closed circle `δ` -/

variable (R : Type w) [CommRing R] (δ : R)
  {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear R C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear R C] (V : C) [ExactPairing V V]
  (hδ : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C))

/-- **The `R`-linear universal property of the Temperley–Lieb category**: a self-duality of an
object `V` of an `R`-linear monoidal category with closed circle `δ` determines a functor out of
`TLCat R δ`, sending a single boundary point to `V`, the cup to the coevaluation and the cap to
the evaluation (`TauCeti.TLCat.lift_sendsSelfDuality`). It is `R`-linear and strong monoidal.

Marked `@[expose]` so that `(lift R δ V hδ).obj X` reduces to the image of `TLDiagCat.of X.as`
under the functor out of `TLDiagCat` determined by `V`, as for `TauCeti.TLCat.liftDiag`. -/
@[expose]
noncomputable def lift : TLCat R δ ⥤ C :=
  liftDiag (TLDiagCat.lift V (hδ ▸ circlesCommuteAt_smul_id δ V))
    (TLDiagCat.lift_map_mk_succ _ hδ)

noncomputable instance : (lift R δ V hδ).Monoidal :=
  inferInstanceAs (liftDiag _ (TLDiagCat.lift_map_mk_succ _ hδ)).Monoidal

instance : (lift R δ V hδ).Additive :=
  inferInstanceAs (liftDiag _ (TLDiagCat.lift_map_mk_succ _ hδ)).Additive

instance : (lift R δ V hδ).Linear R :=
  inferInstanceAs ((liftDiag _ (TLDiagCat.lift_map_mk_succ _ hδ)).Linear R)

/-- On the image of a diagram under linearization, `lift R δ V hδ` is the functor out of the
diagram category determined by `V`, for any proof `hc` that the closed circle of `V` is central
at `V`. -/
theorem lift_map_linearize_map (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V) {X Y : TLDiagCat}
    (f : X ⟶ Y) : (lift R δ V hδ).map ((linearize R δ).map f) = (TLDiagCat.lift V hc).map f :=
  liftDiag_map_linearize_map _ (TLDiagCat.lift_map_mk_succ _ hδ) f

/-- The image of a single boundary point under `lift R δ V hδ` is `V`. -/
noncomputable def liftObjIso : (lift R δ V hδ).obj (of 1) ≅ V :=
  TLDiagCat.liftObjIso V _

/-- The functor `lift R δ V hδ` sends the self-duality of a single boundary point, by the cup and
the cap, to the self-duality of `V`. -/
theorem lift_sendsSelfDuality : SendsSelfDuality (lift R δ V hδ) V (liftObjIso R δ V hδ) :=
  liftDiag_sendsSelfDuality _ (TLDiagCat.lift_map_mk_succ _ hδ)
    (TLDiagCat.lift_sendsSelfDuality V _)

/-! ### Uniqueness -/

variable {R δ V} in
omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- **Two interpretations with the same self-duality are isomorphic**: if two additive `R`-linear
strong monoidal functors out of `TLCat R δ` send the self-duality of a single boundary point to that
of `V`, then they are monoidally naturally isomorphic, compatibly with the identifications of the
images of the boundary point with `V`. The tensor product of `C` need not be additive. -/
theorem _root_.TauCeti.SendsSelfDuality.exists_iso {G G' : TLCat R δ ⥤ C} [G.Monoidal] [G.Additive]
    [G.Linear R] [G'.Monoidal] [G'.Additive] [G'.Linear R] {e : G.obj (of 1) ≅ V}
    {e' : G'.obj (of 1) ≅ V} (he : SendsSelfDuality G V e) (he' : SendsSelfDuality G' V e') :
    ∃ i : G ≅ G', NatTrans.IsMonoidal i.hom ∧ i.hom.app (of 1) = e.hom ≫ e'.inv := by
  -- Restrict both along linearization and compare them there with the functor out of `TLDiagCat`.
  have hG := (linearize_sendsSelfDuality (R := R) (δ := δ) (TLDiagCat.of 1)).comp he
  have hG' := (linearize_sendsSelfDuality (R := R) (δ := δ) (TLDiagCat.of 1)).comp he'
  have hc := TLDiagCat.circlesCommuteAt_of_sendsSelfDuality _ hG
  obtain ⟨i, hi, hi'⟩ := TLDiagCat.lift_unique V hc _ _ hG
  obtain ⟨j, hj, hj'⟩ := TLDiagCat.lift_unique V hc _ _ hG'
  let α := i ≪≫ j.symm
  have : NatTrans.IsMonoidal α.hom := by
    dsimp only [α, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  refine ⟨functorIsoOfLinearizeIso α, isMonoidal_functorIsoOfLinearizeIso_hom α, ?_⟩
  -- The identifications in `hi'` and `hj'` start with the image of an identity. It is the identity
  -- of `G.obj ((linearize R δ).obj (TLDiagCat.of 1))`, which is `G.obj (of 1)` only up to unfolding
  -- `linearize`, so `simp` cannot remove it.
  have hi₁ : i.hom.app (TLDiagCat.of 1) = e.hom ≫ (TLDiagCat.liftObjIso V hc).inv :=
    hi'.trans (congrArg (· ≫ (TLDiagCat.liftObjIso V hc).inv)
      ((congrArg (· ≫ e.hom) (G.map_id _)).trans (Category.id_comp _)))
  have hj₁ : j.hom.app (TLDiagCat.of 1) = e'.hom ≫ (TLDiagCat.liftObjIso V hc).inv :=
    hj'.trans (congrArg (· ≫ (TLDiagCat.liftObjIso V hc).inv)
      ((congrArg (· ≫ e'.hom) (G'.map_id _)).trans (Category.id_comp _)))
  have key : e.hom ≫ (TLDiagCat.liftObjIso V hc).inv =
      (e.hom ≫ e'.inv) ≫ e'.hom ≫ (TLDiagCat.liftObjIso V hc).inv := by
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact (functorIsoOfLinearizeIso_hom_app α (of 1)).trans ((Iso.comp_inv_eq (j.app _)).mpr
    (hi₁.trans (key.trans (congrArg ((e.hom ≫ e'.inv) ≫ ·) hj₁.symm))))

/-- **Uniqueness of the interpretation**: an additive `R`-linear strong monoidal functor out of
`TLCat R δ` sending the self-duality of a single boundary point to that of `V` is monoidally
naturally isomorphic to `lift R δ V hδ`, compatibly with the identifications of the images of the
boundary point with `V`. -/
theorem lift_unique (G : TLCat R δ ⥤ C) [G.Monoidal] [G.Additive] [G.Linear R]
    (e : G.obj (of 1) ≅ V) (he : SendsSelfDuality G V e) :
    ∃ i : G ≅ lift R δ V hδ, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (of 1) = e.hom ≫ (liftObjIso R δ V hδ).inv :=
  he.exists_iso (lift_sendsSelfDuality R δ V hδ)

/-! ### Necessity of the closed circle `δ` -/

variable {R δ V} in
omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- **The closed circle of an interpretation of `TLCat R δ` is `δ`**: if an `R`-linear strong
monoidal functor out of `TLCat R δ` sends the self-duality of a single boundary point to the
self-duality of `V`, then the closed circle of `V` is `δ` times the identity of the unit. -/
theorem coevaluation_comp_evaluation_of_sendsSelfDuality (G : TLCat R δ ⥤ C) [G.Monoidal]
    [G.Linear R] {e : G.obj (of 1) ≅ V} (he : SendsSelfDuality G V e) :
    η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C) := by
  rw [← he.coevaluation_comp_evaluation, coevaluation_comp_evaluation_one, Functor.map_smul,
    CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.ε_η]

end TLCat

end TauCeti
