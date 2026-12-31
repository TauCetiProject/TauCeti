/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Linearization
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExteriorPower
public import TauCeti.LinearAlgebra.ExteriorPower.Semilinear
import TauCeti.Algebra.Category.FiniteIsocrystal.Classification.Basic
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.RingTheory.Isocrystal.DecentBasis.ExteriorPower

/-!
# Exterior powers of finite isocrystals

The `n`-th exterior power of a finite isocrystal `D` over `(L, σ)` is the `L`-vector space `⋀ⁿ D`
with the Frobenius `x₁ ∧ ⋯ ∧ xₙ ↦ Φ x₁ ∧ ⋯ ∧ Φ xₙ`. This file defines the exterior power functor
and decomposes the exterior powers of the standard block `D(s, r)`.

Let `σ` fix `π ≠ 0` and have elements of every minimal period, and write `k s / r = a / b` in lowest
terms with `b > 0`. The `r`-th iterate of the Frobenius of `⋀ᵏ D(s, r)` multiplies each wedge of
basis vectors by `π ^ (k s)`. So `⋀ᵏ D(s, r)` has the constant Newton slope `a / b`, and it is a
direct sum of copies of `D(a, b)`. As its rank is `r.choose k`, there are `r.choose k / b` copies.

For example, `⋀² D(1, 4)` is the direct sum of three copies of `D(1, 2)`, although the
Frobenius permutes the six wedges `e_i ∧ e_j` with `i < j`, up to scalars, in one orbit of length
four and one of length two.

## Main definitions

* `TauCeti.FiniteIsocrystal.exteriorPower σ n`: the `n`-th exterior power functor on finite
  isocrystals over `(L, σ)`.
* `TauCeti.FiniteIsocrystal.exteriorPowerLinearizationIso σ n`: linearization carries this functor
  to `TauCeti.FrobeniusModuleCat.exteriorPower σ n`.

## Main results

* `TauCeti.FiniteIsocrystal.nonempty_iso_exteriorPower_standardBlock`: let `σ` fix `π ≠ 0` and have
  elements of every minimal period. If `a / b = k s / r` in lowest terms with `b > 0`, then
  `⋀ᵏ D(s, r)` is isomorphic to the direct sum of `r.choose k / b` copies of `D(a, b)`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Example II.2.11, where the exterior powers of the bundle `𝒪(λ)` are direct sums
  of copies of `𝒪(kλ)`.
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), Lemma 4.1.2 and
  Proposition 4.6.3, for powers of standard modules and slopes of exterior powers.
-/

public section

open CategoryTheory Function

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L]

/-- The `n`-th exterior power functor on finite isocrystals. It sends `D` to `⋀ⁿ D` with the
Frobenius `x₁ ∧ ⋯ ∧ xₙ ↦ Φ x₁ ∧ ⋯ ∧ Φ xₙ`, and a morphism `f` to `⋀ⁿ f`. The body is exposed so
that the carrier of `(exteriorPower σ n).obj D` reduces to `⋀[L]^n D` in the statements below. -/
@[expose]
noncomputable def exteriorPower (σ : L ≃ₐ[E] L) (n : ℕ) :
    FiniteIsocrystal.{u} σ ⥤ FiniteIsocrystal.{u} σ where
  obj D := of σ (⋀[L]^n D) (_root_.exteriorPower.semilinearMap n D.frobenius)
    (by
      simpa only [funext (_root_.exteriorPower.semilinearEquiv_apply n D.frobeniusEquiv),
        toLinearMap_frobeniusEquiv] using
        (_root_.exteriorPower.semilinearEquiv n D.frobeniusEquiv).bijective)
  map {D D'} f := ofHom (_root_.exteriorPower.map n f.hom) fun x ↦ by
    have h : f.hom ∘ₛₗ D.frobenius = D'.frobenius ∘ₛₗ f.hom := LinearMap.ext f.hom_frobenius
    simpa only [LinearMap.comp_apply, _root_.exteriorPower.semilinearMap_comp,
      _root_.exteriorPower.semilinearMap_linearMap] using
      LinearMap.congr_fun (congrArg (_root_.exteriorPower.semilinearMap n) h) x
  map_id D := hom_ext _root_.exteriorPower.map_id
  map_comp f g := hom_ext (_root_.exteriorPower.map_comp f.hom g.hom)

variable {σ : L ≃ₐ[E] L}

/-- The underlying vector space of the `n`-th exterior power of `D` is `⋀[L]^n D`. -/
@[simp]
theorem exteriorPower_obj_toModuleCat (n : ℕ) (D : FiniteIsocrystal.{u} σ) :
    ((exteriorPower σ n).obj D).toModuleCat = ModuleCat.of L (⋀[L]^n D) :=
  (rfl)

/-- The Frobenius of the `n`-th exterior power of `D` is induced by the Frobenius of `D`. -/
@[simp]
theorem exteriorPower_obj_frobenius (n : ℕ) (D : FiniteIsocrystal.{u} σ) :
    ((exteriorPower σ n).obj D).frobenius =
      _root_.exteriorPower.semilinearMap n D.frobenius :=
  (rfl)

/-- The exterior power functor acts on morphisms by `exteriorPower.map`. -/
@[simp]
theorem exteriorPower_map_hom (n : ℕ) {D D' : FiniteIsocrystal.{u} σ} (f : D ⟶ D') :
    ((exteriorPower σ n).map f).hom = _root_.exteriorPower.map n f.hom :=
  (rfl)

/-- The linearization of `⋀ⁿ D` and the `n`-th exterior power of the linearization of `D` have the
same Frobenius. -/
private theorem toFrobeniusModuleCat_exteriorPower_frobenius (n : ℕ) (D : FiniteIsocrystal.{u} σ) :
    _root_.exteriorPower.semilinearMap n D.frobenius =
      ((FrobeniusModuleCat.exteriorPower (σ : L →+* L) n).obj D.toFrobeniusModuleCat).frobenius :=
  LinearMap.ext_on_range (_root_.exteriorPower.ιMulti_span L n D) fun m ↦ by
    have h := FrobeniusModuleCat.exteriorPower_frobenius_mk D.toFrobeniusModuleCat n m
    rw [toFrobeniusModuleCat_frobenius] at h
    exact (_root_.exteriorPower.semilinearMap_ιMulti n D.frobenius m).trans h.symm

variable (σ) in
/-- Linearization commutes with exterior powers: it carries the exterior power functor on finite
isocrystals to the one on linearized Frobenius modules. The components are the identity on
`⋀[L]^n D`. -/
noncomputable def exteriorPowerLinearizationIso (n : ℕ) :
    exteriorPower σ n ⋙ linearizationFunctor σ ≅
      linearizationFunctor σ ⋙ FrobeniusModuleCat.exteriorPower (σ : L →+* L) n :=
  NatIso.ofComponents
    (fun D ↦ FrobeniusModuleCat.isoMkOfFrobenius (Iso.refl (ModuleCat.of L (⋀[L]^n D))) fun x ↦
      (DFunLike.congr_fun (toFrobeniusModuleCat_frobenius ((exteriorPower σ n).obj D)) x).trans
        (DFunLike.congr_fun (toFrobeniusModuleCat_exteriorPower_frobenius n D) x))
    fun {D D'} f ↦ FrobeniusModuleCat.isoMkOfFrobenius_hom_naturality _ _ _ _ _ _ <| by
      -- both functors send `f` to the map `⋀ⁿ f`
      have h := FrobeniusModuleCat.exteriorPower_map_hom_f ((linearizationFunctor σ).map f) n
      rw [linearizationFunctor_map_hom_f] at h
      exact (Category.comp_id _).trans
        (((linearizationFunctor_map_hom_f σ ((exteriorPower σ n).map f)).trans h.symm).trans
          (Category.id_comp _).symm)

/-- The comparison `exteriorPowerLinearizationIso` is the identity on underlying spaces. -/
@[simp]
theorem exteriorPowerLinearizationIso_hom_app_hom_f (n : ℕ) (D : FiniteIsocrystal.{u} σ) :
    ((exteriorPowerLinearizationIso σ n).hom.app D).hom.f = 𝟙 (ModuleCat.of L (⋀[L]^n D)) :=
  FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f _ _

/-- The inverse of `exteriorPowerLinearizationIso` is the identity on underlying spaces. -/
@[simp]
theorem exteriorPowerLinearizationIso_inv_app_hom_f (n : ℕ) (D : FiniteIsocrystal.{u} σ) :
    ((exteriorPowerLinearizationIso σ n).inv.app D).hom.f = 𝟙 (ModuleCat.of L (⋀[L]^n D)) :=
  FrobeniusModuleCat.isoMkOfFrobenius_inv_hom_f _ _

/-- **Exterior powers of a standard block.** Let `σ` fix `π ≠ 0` and have elements of every minimal
period `m ≥ 1`. If `a / b = k s / r` with `b > 0` and `a` and `b` coprime, then the `k`-th exterior
power of `D(s, r)` is isomorphic to the direct sum of `r.choose k / b` copies of `D(a, b)`. -/
theorem nonempty_iso_exteriorPower_standardBlock {π : L} {hπ : π ≠ 0} (hσπ : σ π = π)
    (hσ : ∀ m ≠ 0, ∃ c, minimalPeriod σ c = m) {s a : ℤ} {r b k : ℕ} (hb : 0 < b)
    (hab : a.natAbs.Coprime b) (h : (a : ℚ) / b = k * (s / r)) :
    Nonempty ((exteriorPower σ k).obj (standardBlock σ hπ s r) ≅
      pi fun _ : Fin (r.choose k / b) ↦ standardBlock σ hπ a b) := by
  rw [nonempty_iso_pi_standardBlock_iff (fun _ ↦ hb) (fun _ ↦ hab), Multiset.map_const',
    Finset.card_val, Finset.card_univ, Fintype.card_fin, h, exteriorPower_obj_frobenius]
  have hden : ((k : ℚ) * (s / r)).den = b := by
    rw [← h]
    exact_mod_cast Rat.den_div_eq_of_coprime (Int.natCast_pos.2 hb) hab
  have hr : ((s : ℚ) / r).den ∣ Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    exact Dvd.intro_left _ (Rat.natCast_div_den_mul_den s r)
  have hs : (standardBlock σ hπ s r).frobenius.HasNewtonSlopes π fun _ : Fin r ↦ (s : ℚ) / r :=
    TauCeti.hasNewtonSlopes_standardBlockFrobenius hσπ s r
  have hk := hs.hasBlockSlopes_exteriorPower hπ hσπ hσ hr k
  rw [Fintype.card_fin, hden] at hk
  exact hk

end TauCeti.FiniteIsocrystal
