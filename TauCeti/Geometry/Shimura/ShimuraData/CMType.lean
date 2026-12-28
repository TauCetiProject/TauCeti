/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Cocharacter
public import TauCeti.Geometry.Shimura.ShimuraData.Torus
public import TauCeti.NumberTheory.NumberField.CMType.DeligneTorus.Cocharacter
public import TauCeti.RingTheory.Etale.Reduced

/-!
# The Shimura datum of a CM type

Let `E` be a finite reduced `ℚ`-algebra, such as a finite product of CM fields, and let `Φ` be a CM
type on `E`. The torus `Res_{E/ℚ} 𝔾ₘ` with the homomorphism `h_Φ` from the Deligne torus is a pure
Shimura datum, the *CM torus datum* of `(E, Φ)`. Its class consists of the single homomorphism
`h_Φ`, and its cocharacter is the cocharacter `μ_Φ` of the CM type.

## Main declarations

* `TauCeti.CMType.shimuraDatum`: the pure Shimura datum `(Res_{E/ℚ} 𝔾ₘ, h_Φ)`.
* `TauCeti.CMType.cocharacter_shimuraDatum`: its cocharacter is `μ_Φ`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §12, Example 12.4(b).
-/

public section

open TauCeti.Algebra.WeilRestriction TauCeti.Shimura

namespace TauCeti.CMType

variable {E : Type} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E] [IsReduced E] (Φ : CMType E)

/-- **The CM torus datum** `(Res_{E/ℚ} 𝔾ₘ, h_Φ)` of a CM type `Φ` on `E`. -/
noncomputable abbrev shimuraDatum : PureDatum :=
  haveI : Algebra.Etale ℚ E :=
    algebraEtale_iff_finite_and_isReduced.mpr ⟨inferInstance, inferInstance⟩
  .ofTorus (multiplicativeGroupTorus ℚ E) Φ.deligneHom

/-- **The cocharacter of the CM torus datum is `μ_Φ`.** This is not a `simp` lemma: the types of the
two sides agree only after unfolding the group of the datum, so `simp` gets stuck on the result. -/
theorem cocharacter_shimuraDatum (h : Φ.shimuraDatum.Point) :
    PureDatum.cocharacter h = CommHopfAlgCat.ofHom Φ.cocharacter := by
  rw [PureDatum.cocharacter_def, PureDatum.coe_point_ofTorus, ofHom_cocharacter]
  -- the coordinate algebra of the datum of a torus reduces to that of the torus
  rfl

end TauCeti.CMType
