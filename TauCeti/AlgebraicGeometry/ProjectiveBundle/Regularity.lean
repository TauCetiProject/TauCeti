/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Projective.Bundle
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
import TauCeti.AlgebraicGeometry.ProjectiveBundle.KoszulComplex
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic

/-!
# Castelnuovo–Mumford regularity on a projective bundle

Let `E` be a quasi-coherent module on a scheme `S` and `π : P(E) ⟶ S` its projective bundle, which
parametrizes line bundle quotients of `E`. For an integer `m`, a sheaf of modules `F` on `P(E)` is
`m`-regular in the sense of Mumford if

`R^q π_*(F ⊗ 𝒪(m - q)) = 0` for every `q ≥ 1`.

The main result is that, for a vector bundle `E` and quasi-coherent `F`, an `m`-regular `F` is
`k`-regular for every `k ≥ m`. Equivalently, `R^q π_*(F ⊗ 𝒪(n)) = 0` whenever `q ≥ 1` and
`m ≤ n + q`. The scheme `S` is arbitrary, and the rank of `E` may vary and may be unbounded.

For the proof, put `G = F ⊗ 𝒪(m + 1 - q)` and tensor `G` with the Koszul complex

`⋯ ⟶ π^*(⋀² E) ⊗ 𝒪(-2) ⟶ π^* E ⊗ 𝒪(-1) ⟶ 𝒪 ⟶ 0`.

Its cycles `Zᵢ` are vector bundles, so the sequences
`0 ⟶ G ⊗ Zᵢ₊₁ ⟶ G ⊗ π^*(⋀ⁱ⁺¹ E) ⊗ 𝒪(-i-1) ⟶ G ⊗ Zᵢ ⟶ 0` are exact. By the projection formula and
`m`-regularity, `R^{q+i} π_*` kills the middle term, so the vanishing of `R^{q+i} π_*(G ⊗ Zᵢ)`
follows from that of `R^{q+i+1} π_*(G ⊗ Zᵢ₊₁)`. Over an affine open of `S` on which `E` is free of
rank `r`, the latter vanishes once `q + i + 1 ≥ r`, and `Z₀ ≅ 𝒪`.

## Main definitions

* `projectiveBundle.isMumfordRegular E m`: the property of being `m`-regular.

## Main results

* `projectiveBundle.isMumfordRegular_of_le`: if `m ≤ k`, then `m`-regular sheaves are `k`-regular;
* `projectiveBundle.isZero_higherDirectImage_tensor_twistingSheaf_of_isMumfordRegular`: the
  vanishing of `R^q π_*(F ⊗ 𝒪(n))` for `q ≥ 1` and `m ≤ n + q`;
* `projectiveBundle.isMumfordRegular_tensor_twistingSheaf_iff`: `F ⊗ 𝒪(n)` is `m`-regular exactly
  when `F` is `(m + n)`-regular;
* `projectiveBundle.isClosedUnderExtensions_isMumfordRegular`,
  `projectiveBundle.isMumfordRegular_X₃_of_shortExact` and
  `projectiveBundle.isMumfordRegular_X₁_of_shortExact`: regularity of the middle, the last and the
  first term of a short exact sequence;
* `projectiveBundle.isMumfordRegular_pullback_tensor`: regularity is preserved by tensoring with
  the pullback of a vector bundle on `S`;
* `projectiveBundle.isMumfordRegular_twistingSheaf` and
  `projectiveBundle.isMumfordRegular_pullback_tensor_twistingSheaf`: `𝒪(n)` and `π^* V ⊗ 𝒪(n)`, for
  a vector bundle `V` on `S`, are `m`-regular if `0 ≤ m + n`;
* `projectiveBundle.isMumfordRegular_of_rank_le_one`: if `E` has rank at most one, then every
  quasi-coherent sheaf is `m`-regular for every `m`.

## References

* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  4.7.0, Lemma 4.7.1 and Lemma 4.7.2(a).
* C. A. Weibel, *The K-book*, II.8.7.1–II.8.7.3.
* D. Quillen, *Higher algebraic K-theory: I*, §8.
* D. Mumford, *Lectures on curves on an algebraic surface*, Lecture 14.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}}

section Definition

/-- **Castelnuovo–Mumford regularity on a projective bundle.** A sheaf of modules `F` on
`π : P(E) ⟶ S` is `m`-regular if `R^q π_*(F ⊗ 𝒪(m - q)) = 0` for every `q ≥ 1`. -/
def isMumfordRegular (E : S.Modules) [E.IsQuasicoherent] (m : ℤ) :
    ObjectProperty (projectiveBundle S E).Modules := fun F ↦
  ∀ q : ℕ, q ≠ 0 →
    IsZero (((projection S E).higherDirectImage q).obj (F ⊗ (twistingSheaf S E (m - q)).obj))

variable {E : S.Modules} [E.IsQuasicoherent] {m : ℤ} {F : (projectiveBundle S E).Modules}

/-- The definition of `m`-regularity: `R^q π_*(F ⊗ 𝒪(m - q)) = 0` for every `q ≥ 1`. -/
theorem isMumfordRegular_iff :
    isMumfordRegular E m F ↔ ∀ q : ℕ, q ≠ 0 →
      IsZero (((projection S E).higherDirectImage q).obj (F ⊗ (twistingSheaf S E (m - q)).obj)) :=
  Iff.rfl

/-- If `F` is `m`-regular, then `R^q π_*(F ⊗ 𝒪(n)) = 0` for `q ≥ 1` and `n + q = m`. -/
theorem isZero_higherDirectImage_of_isMumfordRegular_of_add_eq (hF : isMumfordRegular E m F)
    {q : ℕ} (hq : q ≠ 0) {n : ℤ} (hn : n + q = m) :
    IsZero (((projection S E).higherDirectImage q).obj (F ⊗ (twistingSheaf S E n).obj)) := by
  obtain rfl : n = m - q := by omega
  exact hF q hq

instance isClosedUnderIsomorphisms_isMumfordRegular :
    (isMumfordRegular E m).IsClosedUnderIsomorphisms where
  of_iso e hF q hq := (hF q hq).of_iso
    (((projection S E).higherDirectImage q).mapIso (whiskerRightIso e.symm _))

open scoped ZeroObject in
instance containsZero_isMumfordRegular : (isMumfordRegular E m).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun q _ ↦
    ((tensorRight _) ⋙ (projection S E).higherDirectImage q).map_isZero (isZero_zero _)⟩

/-- **Regularity of a twist.** The sheaf `F ⊗ 𝒪(n)` is `m`-regular if and only if `F` is
`(m + n)`-regular. -/
theorem isMumfordRegular_tensor_twistingSheaf_iff {n : ℤ} :
    isMumfordRegular E m (F ⊗ (twistingSheaf S E n).obj) ↔ isMumfordRegular E (m + n) F :=
  forall₂_congr fun q _ ↦ (((projection S E).higherDirectImage q).mapIso
    (tensorTwistingSheafIso S E F (by ring))).isZero_iff

end Definition

/-! ### Short exact sequences -/

section ShortExact

variable {E : S.Modules} [E.IsQuasicoherent] {m : ℤ}
  {T : ShortComplex (projectiveBundle S E).Modules} (hT : T.ShortExact)

include hT in
private theorem shortExact_map_tensorRight_twistingSheaf (n : ℤ) :
    (T.map (tensorRight (twistingSheaf S E n).obj)).ShortExact := by
  have : (tensorRight (twistingSheaf S E n).obj).IsEquivalence := by
    rw [← InvertibleSheaf.tensorRightDualEquivalence_inverse]
    infer_instance
  exact hT.map_of_exact _

/-- Extensions of `m`-regular sheaves are `m`-regular. -/
instance isClosedUnderExtensions_isMumfordRegular :
    (isMumfordRegular E m).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hT h₁ h₃ q hq := by
    have := (Scheme.Modules.pushforward (projection S E)).additive_of_preserves_binary_products
    exact ((Scheme.Modules.pushforward (projection S E)).rightDerived_exact₂
      (shortExact_map_tensorRight_twistingSheaf hT _) q).isZero_X₂
        ((h₁ q hq).eq_of_src _ _) ((h₃ q hq).eq_of_tgt _ _)

include hT in
/-- **Regularity of a quotient.** In a short exact sequence `0 → F → G → H → 0` with `F`
`(m + 1)`-regular and `G` `m`-regular, `H` is `m`-regular. -/
theorem isMumfordRegular_X₃_of_shortExact (h₁ : isMumfordRegular E (m + 1) T.X₁)
    (h₂ : isMumfordRegular E m T.X₂) : isMumfordRegular E m T.X₃ := fun q hq ↦ by
  have := (Scheme.Modules.pushforward (projection S E)).additive_of_preserves_binary_products
  exact ((Scheme.Modules.pushforward (projection S E)).rightDerived_exact₃
    (shortExact_map_tensorRight_twistingSheaf hT _) q (q + 1) rfl).isZero_X₂
      ((h₂ q hq).eq_of_src _ _)
      ((isZero_higherDirectImage_of_isMumfordRegular_of_add_eq h₁ q.succ_ne_zero
        (by push_cast; ring)).eq_of_tgt _ _)

include hT in
/-- **Regularity of a kernel.** In a short exact sequence `0 → F → G → H → 0` with `G` `m`-regular
and `H` `(m - 1)`-regular, `F` is `m`-regular if `π_*(G ⊗ 𝒪(m - 1)) ⟶ π_*(H ⊗ 𝒪(m - 1))` is an
epimorphism. -/
theorem isMumfordRegular_X₁_of_shortExact (h₂ : isMumfordRegular E m T.X₂)
    (h₃ : isMumfordRegular E (m - 1) T.X₃)
    (hg : Epi ((Scheme.Modules.pushforward (projection S E)).map
      (T.g ▷ (twistingSheaf S E (m - 1)).obj))) :
    isMumfordRegular E m T.X₁ := fun q hq ↦ by
  let P := Scheme.Modules.pushforward (projection S E)
  have : P.Additive := P.additive_of_preserves_binary_products
  suffices ∀ n : ℤ, n + q = m → IsZero ((P.rightDerived q).obj (T.X₁ ⊗ (twistingSheaf S E n).obj))
    from this _ (by ring)
  intro n hn
  have h₂' := isZero_higherDirectImage_of_isMumfordRegular_of_add_eq h₂ hq hn
  have hT' := shortExact_map_tensorRight_twistingSheaf hT n
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  refine (P.rightDerived_exact₁ hT' q (q + 1) rfl).isZero_X₂ ?_ (h₂'.eq_of_tgt _ _)
  cases q with
  | zero =>
    -- The connecting map into `R¹ π_*` vanishes, since it is zero on the image of `π_*(G(m - 1))`.
    obtain rfl : n = m - 1 := by push_cast at hn; linarith
    have : Epi ((P.rightDerived 0).map (T.g ▷ (twistingSheaf S E (m - 1)).obj)) := by
      have : Epi (P.map (T.g ▷ (twistingSheaf S E (m - 1)).obj)) := hg
      rw [← NatIso.naturality_2 P.rightDerivedZeroIsoSelf]
      infer_instance
    exact (cancel_epi ((P.rightDerived 0).map (T.g ▷ (twistingSheaf S E (m - 1)).obj))).1
      ((P.comp_rightDerivedδ hT' 0 1 rfl).trans comp_zero.symm)
  | succ q =>
    exact (isZero_higherDirectImage_of_isMumfordRegular_of_add_eq h₃ q.succ_ne_zero
      (by push_cast at hn ⊢; linarith)).eq_of_src _ _

end ShortExact

/-! ### Pullbacks, twisting sheaves and rank one -/

/-- Tensoring with the pullback of a vector bundle on `S` preserves `m`-regularity, by the
projection formula. -/
theorem isMumfordRegular_pullback_tensor {E : S.Modules} [E.IsQuasicoherent] {m : ℤ}
    {F : (projectiveBundle S E).Modules} (V : FiniteLocallyFreeSheaf S)
    (hF : isMumfordRegular E m F) :
    isMumfordRegular E m ((Scheme.Modules.pullback (projection S E)).obj V.obj ⊗ F) :=
  fun q hq ↦ by
    rw [← FiniteLocallyFreeSheaf.pullback_obj_obj (projection S E) V]
    exact ((tensorLeft V.obj).map_isZero (hF q hq)).of_iso <|
      ((projection S E).higherDirectImage q).mapIso (α_ _ _ _) ≪≫
        ((V.higherDirectImageTensorLeftIso (projection S E) q).app _).symm

section VectorBundle

variable (E : FiniteLocallyFreeSheaf S) {m : ℤ}

/-- If the vector bundle `E` has rank at most one, then every quasi-coherent sheaf on `P(E)` is
`m`-regular for every `m`. -/
theorem isMumfordRegular_of_rank_le_one (hE : ∀ x, E.rank x ≤ 1) (m : ℤ)
    (F : (projectiveBundle S E.obj).Modules) [F.IsQuasicoherent] : isMumfordRegular E.obj m F :=
  fun _ hq ↦ isZero_higherDirectImage_projection_of_rank_le E _
    fun x ↦ (hE x).trans (Nat.one_le_iff_ne_zero.2 hq)

/-- The twisting sheaf `𝒪(n)` on the projective bundle of a vector bundle is `m`-regular if
`0 ≤ m + n`. -/
theorem isMumfordRegular_twistingSheaf {n : ℤ} (h : 0 ≤ m + n) :
    isMumfordRegular E.obj m (twistingSheaf S E.obj n).obj := fun q hq ↦
  (isZero_higherDirectImage_twistingSheaf E hq (n := n + (m - q))
    fun x hx ↦ by rw [hx]; push_cast; linarith).of_iso
      (((projection S E.obj).higherDirectImage q).mapIso (twistingSheafObjTensorIso S E.obj rfl))

/-- For a vector bundle `V` on `S`, the sheaf `π^* V ⊗ 𝒪(n)` is `m`-regular if `0 ≤ m + n`. -/
theorem isMumfordRegular_pullback_tensor_twistingSheaf (V : FiniteLocallyFreeSheaf S) {n : ℤ}
    (h : 0 ≤ m + n) :
    isMumfordRegular E.obj m ((Scheme.Modules.pullback (projection S E.obj)).obj V.obj ⊗
      (twistingSheaf S E.obj n).obj) :=
  isMumfordRegular_pullback_tensor V (isMumfordRegular_twistingSheaf E h)

/-! ### Regularity in larger degrees -/

variable {E} {F : (projectiveBundle S E.obj).Modules}

/-- If `F` is `m`-regular, then `R^q π_*` kills the term `F ⊗ 𝒪(n) ⊗ ⋀ⁱ(π^* E ⊗ 𝒪(-1))` of the
twisted Koszul complex for `q ≥ 1` and `n + q = m + i`: this term is `π^*(⋀ⁱ E) ⊗ F ⊗ 𝒪(n - i)`. -/
private theorem isZero_higherDirectImage_tensor_koszulComplex_X (hF : isMumfordRegular E.obj m F)
    {q : ℕ} (hq : q ≠ 0) (i : ℕ) {n : ℤ} (hn : n + q = m + i) :
    IsZero (((projection S E.obj).higherDirectImage q).obj
      ((F ⊗ (twistingSheaf S E.obj n).obj) ⊗
        (Scheme.Modules.koszulComplex (twistedUniversalQuotient S E.obj)).X i)) := by
  have hV := isMumfordRegular_pullback_tensor ((FiniteLocallyFreeSheaf.exteriorPower S i).obj E) hF
  rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj] at hV
  refine (isZero_higherDirectImage_of_isMumfordRegular_of_add_eq hV hq (n := n - i)
    (by linarith)).of_iso (((projection S E.obj).higherDirectImage q).mapIso ?_)
  exact whiskerLeftIso _ (exteriorPowerTensorTwistingSheafIso E.obj i ≪≫ β_ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
      whiskerRightIso (tensorTwistingSheafIso S E.obj F (k := n - i) (by ring)) _ ≪≫
        β_ _ _ ≪≫ (α_ _ _ _).symm

/-- The case `k = m + 1` of `isMumfordRegular_of_le`. -/
private theorem isMumfordRegular_add_one [F.IsQuasicoherent] (hF : isMumfordRegular E.obj m F) :
    isMumfordRegular E.obj (m + 1) F := fun q hq ↦ by
  let P := Scheme.Modules.pushforward (projection S E.obj)
  have : P.Additive := P.additive_of_preserves_binary_products
  let φ := twistedUniversalQuotient S E.obj
  have hM := isFiniteLocallyFree_pullback_tensor_twistingSheaf E.obj E (-1)
  let G := F ⊗ (twistingSheaf S E.obj (m + 1 - q)).obj
  -- The vanishing is local on `S`, so restrict to the members `U x` of an affine open cover over
  -- which `E` is free; the modules vanishing on `U x` form a Serre class `Q`.
  obtain ⟨U, hU, hcover, hb⟩ := E.exists_isAffineOpen_iSup_eq_top_basis_sections
  refine (Scheme.Modules.isZero_iff_of_iSup_eq_top U hcover _).2 fun x ↦ ?_
  let Q : ObjectProperty S.Modules :=
    ObjectProperty.inverseImage IsZero (Scheme.Modules.restrictFunctor (U x).ι)
  -- Shift degrees along the cycles `Zᵢ` of the Koszul complex, by induction on a bound `j` for the
  -- number of steps left until `q + i` reaches the rank of `E` on `U x`.
  have key (j : ℕ) : ∀ i, E.rank x ≤ q + i + j →
      Q ((P.rightDerived (q + i)).obj (G ⊗ (Scheme.Modules.koszulComplex φ).cycles i)) := by
    induction j with
    | zero =>
      intro i hi
      have := isQuasicoherent_of_isFiniteLocallyFree _
        (isFiniteLocallyFree_cycles_koszulComplex φ hM i)
      exact isZero_restrict_higherDirectImage_projection_of_card_le (hU x) (hb x).some
        (hb x).some.span_eq _ (by simpa using hi)
    | succ j ih =>
      intro i hi
      exact Q.prop_X₂_of_exact (P.rightDerived_exact₃
        (shortExact_map_tensorLeft_cycles_koszulComplex φ hM G i) (q + i) (q + i + 1) rfl)
        ((Scheme.Modules.restrictFunctor (U x).ι).map_isZero
          (isZero_higherDirectImage_tensor_koszulComplex_X hF (by omega) (i + 1)
            (by push_cast; ring)))
        (ih (i + 1) (by omega))
  exact Q.prop_of_iso ((P.rightDerived q).mapIso
    (whiskerLeftIso G (cyclesKoszulComplexZeroIso φ) ≪≫ ρ_ G)) (key (E.rank x) 0 (by omega))

/-- **Regularity in larger degrees.** Let `E` be a vector bundle on `S`. If a quasi-coherent sheaf
`F` on `P(E)` is `m`-regular, then it is `k`-regular for every `k ≥ m`. -/
theorem isMumfordRegular_of_le [F.IsQuasicoherent] {k : ℤ} (hmk : m ≤ k)
    (hF : isMumfordRegular E.obj m F) : isMumfordRegular E.obj k F := by
  obtain ⟨n, rfl⟩ := Int.exists_add_of_le hmk
  induction n with
  | zero => simpa using hF
  | succ n ih => simpa [add_assoc] using isMumfordRegular_add_one (ih (by omega))

/-- Let `E` be a vector bundle on `S`. If a quasi-coherent sheaf `F` on `P(E)` is `m`-regular, then
`R^q π_*(F ⊗ 𝒪(n)) = 0` for every `q ≥ 1` and `n ≥ m - q`. In particular `R^q π_* F = 0` for `q ≥ 1`
if `F` is `0`-regular. -/
theorem isZero_higherDirectImage_tensor_twistingSheaf_of_isMumfordRegular [F.IsQuasicoherent]
    (hF : isMumfordRegular E.obj m F) {q : ℕ} (hq : q ≠ 0) {n : ℤ} (hn : m ≤ n + q) :
    IsZero (((projection S E.obj).higherDirectImage q).obj
      (F ⊗ (twistingSheaf S E.obj n).obj)) :=
  isZero_higherDirectImage_of_isMumfordRegular_of_add_eq (isMumfordRegular_of_le hn hF) hq rfl

end VectorBundle

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
