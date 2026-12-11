/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.KummerSequence
public import TauCeti.RingTheory.RootsOfUnity.TateModule.RatChar

/-!
# The Tate module functor of the units is the limit of the roots of unity

For a functor `ι : C ⥤ CommRingCat`, the Tate module functor
`𝕋 = (ι ⋙ CommRingCat.additiveUnits).tateFunctor` has value `Hom(ℚ/ℤ, (ι.obj c)ˣ)` at `c`: the
homomorphisms `χ : ℚ → (ι.obj c)ˣ` with `χ 1 = 1`, written additively. This file identifies it
with the inverse limit `lim_{n ≥ 1} μ_n(ι.obj c) = TauCeti.PrimeToPTateModule 1 (ι.obj c)` of the
groups of roots of unity over all `n ≥ 1`, through `χ ↦ (χ (1 / n))_n`, naturally in `c`.

## Main definitions

* `CategoryTheory.Functor.tateFunctorEquivPrimeToPTateModule ι c`: the isomorphism
  `𝕋(c) ≃+ lim_{n ≥ 1} μ_n(ι.obj c)`, written additively on the right.

## Main results

* `CategoryTheory.Functor.coe_proj_tateFunctorEquivPrimeToPTateModule_apply`: the level-`n`
  component of the image of `χ` is `χ (1 / n)`.
* `CategoryTheory.Functor.tateFunctorEquivPrimeToPTateModule_symm_apply_val`: the inverse sends
  a point `ζ` to its character of rational exponents `TauCeti.PrimeToPTateModule.ratChar`.
* `CategoryTheory.Functor.tateFunctorEquivPrimeToPTateModule_map`: the isomorphism is natural
  in `c`, the limits of the roots of unity being functorial through
  `TauCeti.PrimeToPTateModule.map`.

## References

* [ShortProof]: the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, as cited by the References of
  `TauCeti.Algebra.Category.Grp.KummerSequence`, the module of
  `CategoryTheory.Functor.tateFunctor`.
-/

public section

noncomputable section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (ι : C ⥤ CommRingCat.{w})

/-- **The Tate module of the units is the limit of the roots of unity.** The value
`Hom(ℚ/ℤ, (ι.obj c)ˣ)` at `c` of the Tate module functor of the units is isomorphic to the
inverse limit `lim_{n ≥ 1} μ_n(ι.obj c)` of the groups of roots of unity over all `n ≥ 1`: `χ`
corresponds to the point `(χ (1 / n))_n`. -/
def tateFunctorEquivPrimeToPTateModule (c : C) :
    (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c ≃+
      _root_.Additive (TauCeti.PrimeToPTateModule 1 (ι.obj c)) :=
  (ι.tateFunctorAdditiveUnitsEquiv c).trans
    (TauCeti.PrimeToPTateModule.ratCharEquiv (ι.obj c)).symm.toAdditive

/-- The level-`n` component of the point attached to `χ` is the value at `1 / n` of the unit
homomorphism `ι.tateFunctorAdditiveUnitsEquiv c χ`. -/
private theorem coe_proj_tateFunctorEquivPrimeToPTateModule_apply_eq {c : C}
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c)
    (n : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}) :
    (TauCeti.PrimeToPTateModule.proj n (ι.tateFunctorEquivPrimeToPTateModule c χ).toMul :
      (ι.obj c)ˣ) =
      (ι.tateFunctorAdditiveUnitsEquiv c χ).toMul.val (Multiplicative.ofAdd ((n : ℕ) : ℚ)⁻¹) := by
  rw [tateFunctorEquivPrimeToPTateModule, AddEquiv.trans_apply, MulEquiv.toAdditive_apply_apply,
    toMul_ofMul, TauCeti.PrimeToPTateModule.coe_proj_ratCharEquiv_symm_apply]

/-- The level-`n` component of the point of `lim_n μ_n(ι.obj c)` attached to `χ` is
`χ (1 / n)`. -/
@[simp]
theorem coe_proj_tateFunctorEquivPrimeToPTateModule_apply {c : C}
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c)
    (n : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}) :
    (TauCeti.PrimeToPTateModule.proj n (ι.tateFunctorEquivPrimeToPTateModule c χ).toMul :
      (ι.obj c)ˣ) = _root_.Additive.toMul (χ.val ((n : ℕ) : ℚ)⁻¹) := by
  rw [coe_proj_tateFunctorEquivPrimeToPTateModule_apply_eq,
    tateFunctorAdditiveUnitsEquiv_apply_val]
  exact AddMonoidHom.toMultiplicativeLeft_apply_apply (β := (ι.obj c)ˣ) _ _

/-- The homomorphism `ℚ →+ Additive (ι.obj c)ˣ` attached to a point `ζ` of
`lim_n μ_n(ι.obj c)` is the character of rational exponents of `ζ`, written additively. -/
@[simp]
theorem tateFunctorEquivPrimeToPTateModule_symm_apply_val {c : C}
    (ζ : _root_.Additive (TauCeti.PrimeToPTateModule 1 (ι.obj c))) :
    ((ι.tateFunctorEquivPrimeToPTateModule c).symm ζ).val =
      (TauCeti.PrimeToPTateModule.ratChar (ι.obj c) ζ.toMul).toAdditiveRight := by
  rw [tateFunctorEquivPrimeToPTateModule, AddEquiv.symm_trans_apply,
    tateFunctorAdditiveUnitsEquiv_symm_apply_val, MulEquiv.toAdditive_apply_symm_apply,
    MulEquiv.symm_symm, toMul_ofMul, TauCeti.PrimeToPTateModule.coe_ratCharEquiv_apply]

/-- The isomorphism `𝕋(c) ≃+ lim_n μ_n(ι.obj c)` is natural in `c`: on the limits of the roots of
unity, a morphism `f : c ⟶ d` acts through the ring map `ι.map f`. -/
theorem tateFunctorEquivPrimeToPTateModule_map {c d : C} (f : c ⟶ d)
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c) :
    ι.tateFunctorEquivPrimeToPTateModule d ((ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f χ) =
      _root_.Additive.ofMul (TauCeti.PrimeToPTateModule.map (ι.map f).hom.toMonoidHom
        (ι.tateFunctorEquivPrimeToPTateModule c χ).toMul) := by
  refine _root_.Additive.toMul.injective <| TauCeti.PrimeToPTateModule.ext fun n ↦
    Subtype.ext <| Units.ext ?_
  rw [toMul_ofMul, TauCeti.PrimeToPTateModule.proj_map, restrictRootsOfUnity_coe_apply,
    coe_proj_tateFunctorEquivPrimeToPTateModule_apply_eq,
    coe_proj_tateFunctorEquivPrimeToPTateModule_apply_eq, tateFunctorAdditiveUnitsEquiv_map_val,
    MonoidHom.comp_apply, Units.coe_map]

end CategoryTheory.Functor
