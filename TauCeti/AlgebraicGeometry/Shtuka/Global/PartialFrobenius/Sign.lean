/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.Basic
public import TauCeti.AlgebraicGeometry.Shtuka.Global.Sign
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Graph

/-!
# Partial Frobenius and the signs of the legs

The partial Frobenius of a global shtuka `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1}` is the shtuka
`E₁ ⤳ ⋯ ⤳ E_{m + 1} ⤳ E₁^τ`, whose last modification is the Frobenius twist of the first
modification `E₀ ⤳ E₁`. If the modification at the leg `x_i` is an elementary modification of sign
`μ_i`, so is the modification of the partial Frobenius at the corresponding leg: this is `x_i`, or
`Frob_S ≫ x_i` for a leg in the first block. So the partial Frobenius acts on shtukas with given
signs, and each leg keeps its sign while the blocks are rotated. For the last modification this
uses the base change of elementary modifications along graphs, so `X` is assumed to be separated.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.isElementaryOfSign.partialFrobenius`: for separated `X`,
  the partial Frobenius preserves the signs of the legs.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 3.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (IsElementaryOfSign)

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I I' : Type*} [Fintype I] [Fintype I'] {m n : ℕ} {ha : Nat.card k = p ^ a}
  {c : I → Fin (m + 1)} {x : I → (S ⟶ Over.mk f)} {c' : I' → Fin (m + 1)}
  {x' : I' → (S ⟶ Over.mk f)} (h : IsPartialFrobeniusAdmissible ha c x c' x')
  {E : GlobalShtuka ha c n x} {μ : ℤˣ}

/-- If the step `j + 1` of a shtuka is an elementary modification of sign `μ`, so is the step `j` of
its partial Frobenius. -/
theorem isElementaryOfSign_partialFrobenius_modification_castSucc
    {γ : S.left ⟶ pullback S.hom f} {j : Fin m}
    (hE : IsElementaryOfSign γ μ (E.chain.modification j.succ)) :
    IsElementaryOfSign γ μ
      (((GlobalShtuka.partialFrobenius h).obj E).chain.modification j.castSucc) :=
  -- The step `j + 1` of `E` starts at the bundle with index `j.succ.castSucc`, which is the target
  -- index `j.castSucc.succ` of `partialFrobeniusCastSuccIso` by definition (`Fin.succ_castSucc`).
  (FiniteLocallyFreeSheaf.isElementaryOfSign_iff_of_iso (partialFrobeniusCastSuccIso h E j.castSucc)
    (partialFrobeniusCastSuccIso h E j.succ)
    (partialFrobenius_obj_modification_castSucc h E j)).mpr
    (hE.restrictOpenHom (h.castSucc_le j) (e' := asIso _) (asIso_hom _))

/-- Let `X` be separated over `k`. If the first step of a shtuka is an elementary modification of
sign `μ` along the graph of `y`, the last step of its partial Frobenius is one along the graph of
`Frob_S ≫ y`. -/
theorem isElementaryOfSign_partialFrobenius_modification_last [IsSeparated f]
    {y y' : S ⟶ Over.mk f} (hy : qPowerFrobeniusOver k a ha S ≫ y = y')
    (hE : IsElementaryOfSign (graphSection y) μ (E.chain.modification 0)) :
    IsElementaryOfSign (graphSection y') μ
      (((GlobalShtuka.partialFrobenius h).obj E).chain.modification (Fin.last m)) := by
  subst hy
  have : Flat (graphSection y ≫ pullback.fst S.hom f) := by
    rw [graphSection_fst]
    infer_instance
  have hF := partialFrobenius_eq_baseChangeMap ha S (f := f)
  -- The twist of the first step, from `E₀^τ` to `E₁^τ`.
  have h₁ := hE.pullbackOpenHom (hF ▸ isPullback_baseChangeMap f _)
    (hF ▸ (isPullback_graphSection _ y).flip) h.last_le
    (e' := asIso (Scheme.Hom.pullbackOpenHom _ h.last_le (E.chain.modification 0).hom))
    (asIso_hom _)
  -- The first step joins the bundles with indices `Fin.castSucc 0` and `Fin.succ 0`, which are the
  -- indices `0` and `1` of `frobeniusIso` and `closingIso` by definition.
  have h₂ : IsElementaryOfSign (graphSection (qPowerFrobeniusOver k a ha S ≫ y)) μ
      (E.closingIso h.last_le) :=
    (FiniteLocallyFreeSheaf.isElementaryOfSign_iff_of_iso E.frobeniusIso (Iso.refl _)
      (by simp [closingIso_hom, ← Functor.map_comp_assoc])).mp h₁
  exact (FiniteLocallyFreeSheaf.isElementaryOfSign_iff_of_iso
    (partialFrobeniusCastSuccIso h E (Fin.last m)) (partialFrobeniusLastIso h E)
    (partialFrobenius_obj_modification_last h E)).mpr h₂

/-- **The partial Frobenius preserves the signs of the legs.** Let `X` be separated over `k`. If a
shtuka is elementary of sign `μ`, so is its partial Frobenius, with the legs `rotateLegs`: each leg
keeps its sign. -/
theorem isElementaryOfSign.partialFrobenius [IsSeparated f] {μ : I → ℤˣ}
    (hE : isElementaryOfSign ha c n x μ E) :
    isElementaryOfSign ha (rotateLegs ha (c, x)).1 n (rotateLegs ha (c, x)).2 μ
      ((GlobalShtuka.partialFrobenius (isPartialFrobeniusAdmissible_rotateLegs (c, x))).obj E) := by
  refine isElementaryOfSign_iff.mpr fun i ↦ ?_
  have hi := isElementaryOfSign_iff.mp hE i
  obtain h₀ | ⟨j, hj⟩ := Fin.eq_zero_or_eq_succ (c i)
  · have h₁ : (rotateLegs ha (c, x)).1 i = Fin.last m := by
      simp only [rotateLegs_fst, h₀, sub_eq_iff_eq_add, Fin.last_add_one]
    rw [h₀] at hi
    rw [h₁]
    exact isElementaryOfSign_partialFrobenius_modification_last _ (by simp [h₀]) hi
  · have h₁ : (rotateLegs ha (c, x)).1 i = j.castSucc := by
      simp only [rotateLegs_fst, hj, sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
    have h₂ : (rotateLegs ha (c, x)).2 i = x i := by simp [hj]
    rw [hj] at hi
    rw [h₁, h₂]
    exact isElementaryOfSign_partialFrobenius_modification_castSucc _ hi

end TauCeti.AlgebraicGeometry.GlobalShtuka
