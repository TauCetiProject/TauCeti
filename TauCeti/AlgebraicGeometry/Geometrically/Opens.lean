/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-!
# Base change of open subschemes that are geometrically connected, irreducible or integral

Let `f : W ⟶ S` be a morphism of schemes, `C` an open subscheme of `W`, and `t : T ⟶ S` a
morphism. Write `W_T` for the fibre product `W ×_S T` and `pr : W_T ⟶ W` for its first projection.
The base change `C ×_S T` of `C` is the open subscheme `pr⁻¹(C)` of `W_T`: the square formed by
`pr ∣_ C : pr⁻¹(C) ⟶ C`, the inclusions and the structure morphisms to `S` and `T` is a pullback
square. Consequently, if `C` is geometrically connected, geometrically irreducible or
geometrically integral over `S` and `T = Spec K` for a field `K`, then `pr⁻¹(C)` is connected,
irreducible or integral.

When `C` is moreover closed in `W` and geometrically connected over `S`, and `T = Spec K`, the
open and closed connected subset `pr⁻¹(C)` is therefore the connected component of `W_T` through
each of its points (`IsPreconnected.eq_connectedComponent_of_isClopen`): a component of `W` that is
geometrically connected does not split after extending the field. When `pr⁻¹(C)` is irreducible
and `t` is surjective, every nonempty open subset of `C` pulls back to a nonempty, hence dense,
open subset of `pr⁻¹(C)`.

This is how properties of a connected component of a scheme over a field `k`, such as the marked
component of a Kronecker graph pulled back along an étale chart, are transported to the base
change along a field extension `K / k`.

## Main results

* `TauCeti.AlgebraicGeometry.isPullback_pullback_fst_preimage`: `pr⁻¹(C)` is the base change of
  `C` along `t`.
* `TauCeti.AlgebraicGeometry.connectedSpace_pullback_fst_preimage`,
  `TauCeti.AlgebraicGeometry.irreducibleSpace_pullback_fst_preimage`,
  `TauCeti.AlgebraicGeometry.isIntegral_pullback_fst_preimage`: for `T = Spec K`, `pr⁻¹(C)` is
  connected, irreducible or integral when `C ⟶ S` is geometrically so.
* `TauCeti.AlgebraicGeometry.dense_morphismRestrict_preimage`: for `pr⁻¹(C)` irreducible and `t`
  surjective, a nonempty open subset of `C` has dense preimage in `pr⁻¹(C)`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

variable {W S T : Scheme.{u}} (f : W ⟶ S) (C : W.Opens)

/-- The preimage of an open subscheme `C` of `W` under the first projection
`pr : W ×_S T ⟶ W` is the base change of `C` along `t : T ⟶ S`: the square with `pr ∣_ C`, the
inclusion of `pr⁻¹(C)` followed by the second projection, the inclusion of `C` followed by `f`,
and `t` is a pullback square. -/
theorem isPullback_pullback_fst_preimage (t : T ⟶ S) :
    IsPullback (pullback.fst f t ∣_ C) ((pullback.fst f t ⁻¹ᵁ C).ι ≫ pullback.snd f t)
      (C.ι ≫ f) t :=
  (isPullback_morphismRestrict _ C).paste_vert (.of_hasPullback f t)

/-- If an open subscheme `C` of `W` is geometrically connected over `S`, then its base change
`pr⁻¹(C) ⊆ W ×_S Spec K` along a field-valued point of `S` is connected. -/
instance connectedSpace_pullback_fst_preimage {K : Type u} [Field K] (t : Spec (.of K) ⟶ S)
    [GeometricallyConnected (C.ι ≫ f)] :
    ConnectedSpace (pullback.fst f t ⁻¹ᵁ C).toScheme :=
  GeometricallyConnected.geometrically_connectedSpace t _ _
    (isPullback_pullback_fst_preimage f C t)

/-- If an open subscheme `C` of `W` is geometrically irreducible over `S`, then its base change
`pr⁻¹(C) ⊆ W ×_S Spec K` along a field-valued point of `S` is irreducible. -/
instance irreducibleSpace_pullback_fst_preimage {K : Type u} [Field K] (t : Spec (.of K) ⟶ S)
    [GeometricallyIrreducible (C.ι ≫ f)] :
    IrreducibleSpace (pullback.fst f t ⁻¹ᵁ C).toScheme :=
  GeometricallyIrreducible.geometrically_irreducibleSpace t _ _
    (isPullback_pullback_fst_preimage f C t)

/-- If an open subscheme `C` of `W` is geometrically integral over `S`, then its base change
`pr⁻¹(C) ⊆ W ×_S Spec K` along a field-valued point of `S` is integral. -/
instance isIntegral_pullback_fst_preimage {K : Type u} [Field K] (t : Spec (.of K) ⟶ S)
    [GeometricallyIntegral (C.ι ≫ f)] :
    IsIntegral (pullback.fst f t ⁻¹ᵁ C).toScheme :=
  GeometricallyIntegral.geometrically_isIntegral t _ _ (isPullback_pullback_fst_preimage f C t)

variable {f C} {t : T ⟶ S}

/-- If `t : T ⟶ S` is surjective and the preimage of an open subscheme `C` of `W` under the first
projection `W ×_S T ⟶ W` is irreducible, for instance because `C` is geometrically irreducible over
`S` and `T = Spec K` for a field `K` (`irreducibleSpace_pullback_fst_preimage`), then every
nonempty open subset `V` of `C` has nonempty, hence dense, preimage in it. -/
theorem dense_morphismRestrict_preimage [IrreducibleSpace (pullback.fst f t ⁻¹ᵁ C).toScheme]
    [Surjective t] {V : Set C} (hV : IsOpen V) (hne : V.Nonempty) :
    Dense ((pullback.fst f t ∣_ C) ⁻¹' V) :=
  have : Surjective (pullback.fst f t ∣_ C) :=
    IsZariskiLocalAtTarget.restrict (P := @Surjective) inferInstance C
  (hV.preimage (pullback.fst f t ∣_ C).continuous).dense
    (hne.preimage (pullback.fst f t ∣_ C).surjective)

end AlgebraicGeometry

end TauCeti
