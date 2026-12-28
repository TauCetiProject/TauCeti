/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.AlgebraicGeometry.Over.Opens
public import TauCeti.CategoryTheory.Comma.Over.FiberProduct
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Preimages of opens in fibre products

Let `X` and `T` be schemes over `B`. For an open subscheme `V` of `X`, the preimage of `V` in
`T ×_B X` is `T ×_B V`.

## Main declarations

* `TauCeti.AlgebraicGeometry.preimageSndIso`: the isomorphism between the preimage of `V` and
  `T ×_B V`;
* `TauCeti.AlgebraicGeometry.preimageSndIso_hom_comp_map`,
  `TauCeti.AlgebraicGeometry.preimageSndIso_hom_comp_fiberProduct_map_app`: it is compatible with
  the morphisms to `T ×_B X`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {B : Scheme.{u}} {X : Over B} (T : Over B)

/-- For an open subscheme `V` of `X`, the preimage of `V` in `T ×_B X` is `T ×_B V`. -/
noncomputable def preimageSndIso (V : X.left.Opens) :
    (pullback.snd T.hom X.hom ⁻¹ᵁ V).toScheme ≅ pullback T.hom (V.ι ≫ X.hom) :=
  (isPullback_morphismRestrict (pullback.snd T.hom X.hom) V).flip.isoIsPullback _ _
    (isPullback_mapSnd_snd V.ι X.hom rfl T.hom)

/-- The identification of the preimage of `V` with `T ×_B V` is compatible with the morphisms to
`T ×_B X`. -/
@[reassoc (attr := simp)]
lemma preimageSndIso_hom_comp_map (V : X.left.Opens) :
    (preimageSndIso T V).hom ≫
        pullback.map T.hom (V.ι ≫ X.hom) T.hom X.hom (𝟙 _) V.ι (𝟙 _) (by simp) (by simp) =
      (pullback.snd T.hom X.hom ⁻¹ᵁ V).ι := by
  rw [← pullback.mapSnd_def T.hom X.hom (V.ι ≫ X.hom) V.ι rfl]
  exact (isPullback_morphismRestrict (pullback.snd T.hom X.hom) V).flip.isoIsPullback_hom_fst _ _
    (isPullback_mapSnd_snd V.ι X.hom rfl T.hom)

/-- `preimageSndIso_hom_comp_map` in terms of `Over.fiberProduct`. This is not a `simp` lemma,
because `simp` rewrites the second morphism to `pullback.map` first (`Over.fiberProduct_map_app`).
-/
@[reassoc]
lemma preimageSndIso_hom_comp_fiberProduct_map_app (V : X.left.Opens) :
    (preimageSndIso T V).hom ≫ ((Over.fiberProduct B).map (Scheme.overOpensι X V)).app T =
      (pullback.snd T.hom X.hom ⁻¹ᵁ V).ι := by
  rw [Over.fiberProduct_map_app]
  exact preimageSndIso_hom_comp_map T V

end TauCeti.AlgebraicGeometry
