/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.WedgeCircles
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.CircleMappingTorus.Basic

/-!
# The cellular boundary of the circle model is the twisted cellular differential

The finite Bott model of a Morse–Bott function with critical circles,
`TauCeti.BottChainData.circleMappingTorus`, carries on each critical circle the cellular chains
`R × R` of the circle with one vertex `v` and one edge `e`, with coefficients in a rank-one local
system of monodromy `u = ±1`, and the boundary `TauCeti.circleCellBoundary R u`, which sends the
edge to `(u - 1) v`. This file identifies that formula with the actual cellular differential of
the circle with local coefficients.

Let `S¹` be the circle with one vertex, the base point `b`, and one edge, the loop `g` going once
around it (`TauCeti.WedgeSum.circleCWComplex` for a single circle), and let `L` be a local
coefficient system on it whose fibre at `b` is framed by `ε : L(b) ≅ R` and whose monodromy around
`g` is `u` in this frame. Read the coefficients of the edge at its head, through the transport
`T⁻¹` backwards around the loop. Then the cellular differential
`H₁(X¹, X⁰; L) ⟶ H₀(X⁰, X⁻¹; L)` of `TauCeti.twistedCellularChainComplex`, read in the frames of
the edge and of the vertex, is multiplication by `T⁻¹ - 1 = u - 1`
(`TauCeti.WedgeSum.circleFramedDifferential_eq`), since `u⁻¹ = u` for `u = ±1`; so it is the
nonzero component of `TauCeti.circleCellBoundary R u`
(`TauCeti.WedgeSum.circleCellBoundary_eq_circleFramedDifferential`). For the sign local system,
`u = -1`, this is the cellular boundary `-2` of the sign circle, which the Bott grading shift of
`TauCeti.BottChainData.circleMappingTorus` turns into `+2`.

## Main definitions

* `TauCeti.WedgeSum.circleFramedDifferential`: the cellular differential of the circle with local
  coefficients, read in a frame `ε : L(b) ≅ R` of the edge and of the vertex.

## Main results

* `TauCeti.WedgeSum.circleFramedDifferential_eq`: it is multiplication by `u - 1`.
* `TauCeti.WedgeSum.circleCellBoundary_eq_circleFramedDifferential`: the cellular boundary of the
  Bott model is the cellular differential with local coefficients.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4 (the Morse–Bott complex with coefficients in the
  orientation lines of the negative normal bundles).
* A. Hatcher, *Algebraic Topology*, Section 3.H (homology with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe u

namespace TauCeti

namespace WedgeSum

variable {S : Type} [Unique S] {R : Type u} [Ring R]
  (L : LocalCoefficientSystem.{u, 0, u} R
    (TopCat.of (univ : Set (WedgeSum fun _ : S ↦ (1 : Circle)))))
  (ε : L.obj (FundamentalGroupoid.mk circleBase) ≅ ModuleCat.of R R)

/-- **The cellular differential of the circle in a frame.** For a frame `ε : L(b) ≅ R` of the
fibre at the base point, the cellular differential `H₁(X¹, X⁰; L) ⟶ H₀(X⁰, X⁻¹; L)` read with the
coefficient of the edge taken at its head and both chain groups identified with `R` through `ε`. -/
def circleFramedDifferential : ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ε.inv ≫ L.map (inv (circleLoop default)) ≫ circleOneChain L default ≫
    twistedCellularDifferential _ L 0 ≫ inv (circleZeroChain L) ≫ ε.hom

/-- Unfold `TauCeti.WedgeSum.circleFramedDifferential` to the framed composite. -/
lemma circleFramedDifferential_def :
    circleFramedDifferential L ε =
      ε.inv ≫ L.map (inv (circleLoop default)) ≫ circleOneChain L default ≫
        twistedCellularDifferential _ L 0 ≫ inv (circleZeroChain L) ≫ ε.hom :=
  (rfl)

/-- **The framed cellular differential of the circle is `u - 1`** when the monodromy of `L` around
the circle is `u = ±1` in the frame `ε`. -/
theorem circleFramedDifferential_eq (v : ℤˣ)
    (hv : ε.inv ≫ L.map (circleLoop default) ≫ ε.hom = (v : ℤ) • 𝟙 _) :
    circleFramedDifferential L ε = ((v : ℤ) - 1) • 𝟙 _ := by
  -- In the frame, the backward monodromy is the inverse of `v`, which is `v` again.
  have hinv : ε.inv ≫ L.map (inv (circleLoop default)) ≫ ε.hom = (v : ℤ) • 𝟙 _ := by
    have h : ε.inv ≫ L.map (inv (circleLoop default)) ≫ ε.hom =
        inv (ε.inv ≫ L.map (circleLoop default) ≫ ε.hom) := by
      simp [Functor.map_inv]
    rw [h]
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [hv, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rw [circleFramedDifferential_def,
    map_inv_circleLoop_comp_circleOneChain_comp_twistedCellularDifferential_zero_assoc,
    IsIso.hom_inv_id_assoc, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Iso.inv_hom_id, hinv, sub_smul, one_smul]

/-- **The cellular boundary of the Bott model is the twisted cellular differential of the
circle.** If `L` has monodromy `u = ±1` around the circle in the frame `ε`, then
`TauCeti.circleCellBoundary R u` sends `(a, b)` to `(d b, 0)` for the framed cellular differential
`d` of the circle with coefficients in `L`. -/
theorem circleCellBoundary_eq_circleFramedDifferential (v : ℤˣ)
    (hv : ε.inv ≫ L.map (circleLoop default) ≫ ε.hom = (v : ℤ) • 𝟙 _) :
    circleCellBoundary R v =
      LinearMap.inl R R R ∘ₗ (circleFramedDifferential L ε).hom ∘ₗ LinearMap.snd R R R := by
  ext <;> simp [circleFramedDifferential_eq L ε v hv]

end WedgeSum

end TauCeti
