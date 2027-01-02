/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Functoriality
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
public import TauCeti.RingTheory.MilnorK.Transfer.Norm
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.FieldTheory.MilnorK.SymbolGenerators
import TauCeti.RepresentationTheory.Homological.ContCohomology.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.ProjectionFormula
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# Corestriction of the Galois symbol

Let `L/K` be a finite extension embedded in a separable closure `Kˢ` of `K` by
`σ : L →ₐ[K] Kˢ`, and let `n` be invertible in `K`. This file proves that corestriction
`H^{h+1}(G_L, μₙ^{⊗(h+1)}) → H^{h+1}(G_K, μₙ^{⊗(h+1)})` carries the Galois symbol of a Milnor
symbol whose first `h` entries come from `K` to the Galois symbol of the symbol with the last entry
replaced by its norm:

```text
cor_{L/K} h_L{a₁, …, a_h, b} = h_K{a₁, …, a_h, N_{L/K} b}    (aᵢ ∈ Kˣ, b ∈ Lˣ).
```

For `L = K⟮α⟯` the right-hand side is the Galois symbol of the Bass–Tate simple transfer
`N_{α/K}{a₁, …, a_h, b}` (`TauCeti.MilnorK.simpleTransfer_symbol_snoc`), so on these symbols
the Galois symbol is compatible with the Milnor transfer and Galois corestriction.

Corestriction with coefficients `μₙ^{⊗h}` (`TauCeti.kummerTensorCor`) is the transport along
`G_L ≃ Gal(Kˢ/σ(L))`, with the identification of `μₙ(Lˢ)` with `μₙ(Kˢ)` in every tensor factor
(`TauCeti.kummerTensorCoeffMapSymm`), followed by corestriction from the open subgroup
`Gal(Kˢ/σ(L))` of `G_K`. The proof has three steps.

* The change of field from `K` to `L`, transported to `Gal(Kˢ/σ(L))`, is restriction
  (`TauCeti.resMap_kummerTensorBaseChange`), so the transported symbol `h_L{a₁, …, a_h}` is the
  restriction of `h_K{a₁, …, a_h}` (`TauCeti.resMap_kummerCupProduct_eq_res`).
* The projection formula `cor (res x ⌣ y) = x ⌣ cor y`
  (`TauCeti.ContinuousCohomology.corestriction_cup_res`) moves `h_K{a₁, …, a_h}` out of the
  corestriction.
* Corestriction of the Kummer class of `b` is the Kummer class of `N_{L/K} b`
  (`TauCeti.corestriction_resMap_kummerMapCanonical`).

Both `h_K ∘ N_{α/K}` and `cor ∘ h_{K⟮α⟯}` are additive, so they agree on the subgroup spanned by
these symbols, or equivalently, by graded commutativity, by the symbols `{y, a₁, …, a_h}` with
`y ∈ K⟮α⟯ˣ` and `aᵢ ∈ Kˣ`. They also agree on the image of `K_hᴹ(K)`, where both are multiplication
by `[K⟮α⟯ : K]`, and so in degree zero. The symbols `{y, a₁, …, a_h}` generate `K_{h+1}ᴹ(K⟮α⟯)`
when every polynomial over `K` of degree less than `[K⟮α⟯ : K]` splits
(`TauCeti.MilnorK.degree_succ_eq_span_symbol_cons_of_splits`), and the Galois symbol is then
compatible with the simple transfer on all of `K_*ᴹ(K⟮α⟯)`. This holds when `[K⟮α⟯ : K] = 2`, and
when `[K⟮α⟯ : K] = p` for a field `K` whose irreducible polynomials all have `p`-power degree
(Weibel, Exercise III.7.6).

The compatibility on all of `K_hᴹ(L)` for an arbitrary finite extension is not proved here;
Gille–Szamuely deduce it from a residue comparison (Corollary 7.5.4 and Proposition 7.5.5).

## Main definitions

* `TauCeti.kummerTensorCoeffMapSymm`: the identification `μₙ(Lˢ)^{⊗h} → μₙ(Kˢ)^{⊗h}` along `σ`.
* `TauCeti.kummerTensorCor`: corestriction `H^q(G_L, μₙ^{⊗h}) → H^q(G_K, μₙ^{⊗h})` along `σ`.

## Main results

* `TauCeti.resMap_kummerTensorBaseChange`: the change of field `TauCeti.kummerTensorBaseChange`,
  transported to `Gal(Kˢ/σ(L))`, is restriction.
* `TauCeti.kummerTensorCor_kummerTensorBaseChange`: change of field followed by corestriction is
  multiplication by `[L : K]`.
* `TauCeti.kummerTensorBaseChange_eq_zero_iff_res_eq_zero`: a class dies over `L` if and only if its
  restriction to `Gal(Kˢ/σ(L))` is zero.
* `TauCeti.exists_kummerTensorBaseChange_eq_zero`: every class of positive degree dies over a finite
  subextension of `Kˢ / K`.
* `TauCeti.kummerTensorBaseChange_injective`: change of field
  `H^q(G_K, μₙ^{⊗h}) → H^q(G_L, μₙ^{⊗h})` is injective for `h ≥ 1` when `L/K` is
  separable and `[L : K]` is prime to `n`.
* `TauCeti.resMap_kummerCupProduct_eq_res`: the transported cup product of the Kummer classes of
  elements of `K` is the restriction of their cup product over `K`.
* `TauCeti.kummerTensorCor_kummerCupProduct_snoc`: corestriction of `(a₁) ⌣ ⋯ ⌣ (a_h) ⌣ (b)` is
  `(a₁) ⌣ ⋯ ⌣ (a_h) ⌣ (N_{L/K} b)`.
* `TauCeti.kummerTensorCor_kummerCupProduct_algebraMap`: corestriction of the cup product over `L`
  of the Kummer classes of `a₁, …, a_h ∈ Kˣ` is `[L : K]` times their cup product over `K`.
* `TauCeti.kummerTensorCor_galoisSymbol_symbol_snoc`: the same statement as
  `TauCeti.kummerTensorCor_kummerCupProduct_snoc` for the Galois symbol.
* `TauCeti.galoisSymbol_simpleTransfer_symbol_snoc`: for `L = K⟮α⟯`, the Galois symbol of the
  simple transfer of `{a₁, …, a_h, b}` is the corestriction of its Galois symbol.
* `TauCeti.kummerTensorCor_galoisSymbol_degreeMap_algebraMap`:
  `cor_{L/K} h_L(res x) = [L : K] h_K(x)` for `x ∈ K_hᴹ(K)`.
* `TauCeti.galoisSymbol_simpleTransfer_zero`: compatibility with the simple transfer in degree zero.
* `TauCeti.galoisSymbol_simpleTransfer_of_mem_span`: compatibility with the simple transfer on the
  span of the symbols `{y, a₁, …, a_h}` with `y ∈ K⟮α⟯ˣ` and `aᵢ ∈ Kˣ`.
* `TauCeti.galoisSymbol_simpleTransfer_of_splits`: compatibility with the simple transfer on all of
  `K_*ᴹ(K⟮α⟯)` when every polynomial over `K` of degree less than `[K⟮α⟯ : K]` splits.
* `TauCeti.galoisSymbol_simpleTransfer_of_finrank_eq_two`,
  `TauCeti.galoisSymbol_simpleTransfer_of_finrank_eq`: the cases of a quadratic extension, and of an
  extension of degree `p` of a field whose irreducible polynomials have `p`-power degree.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, first edition,
  Cambridge University Press (2006), §7.5, Proposition 7.5.5, proved here on the span of the
  symbols with at most one entry outside the base field, and on all of `K_*ᴹ(K⟮α⟯)` when every
  polynomial over `K` of degree less than `[K⟮α⟯ : K]` splits.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Lemma 6.1.4 and Exercise 7.6, for the generation of the
  Milnor K-groups by symbols with one entry outside the base field.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter I, §5, (1.5.3)(iv), for the projection formula.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory ContCohomology DiagonalTensorPower
open scoped IntermediateField

universe u

variable (K : Type u) [Field K] (n : ℕ) (L : Type u) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- The Galois module `μₙ^{⊗h}` of a field `F` as a discrete representation of `G_F`. -/
local notation "μ⊗" F:max h:max =>
  ofDiscreteModule ℤ (AbsoluteGaloisGroup F)
    (DiagonalTensorPower (AbsoluteGaloisGroup F) (KummerCoeff F n) h)

/-! ### Coefficients -/

/-- **The identification `μₙ(Lˢ)^{⊗h} → μₙ(Kˢ)^{⊗h}`** along a `K`-embedding `σ : L →ₐ[K] Kˢ`: the
tensor power of `TauCeti.kummerCoeffMapSymm`, the coefficient leg of corestriction with
coefficients `μₙ^{⊗h}`. -/
def kummerTensorCoeffMapSymm (h : ℕ) :
    DiagonalTensorPower (AbsoluteGaloisGroup L) (KummerCoeff L n) h →+
      DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h :=
  DiagonalTensorPower.map _ _ h (kummerCoeffMapSymm K n L σ)

/-- `TauCeti.kummerTensorCoeffMapSymm` applies `TauCeti.kummerCoeffMapSymm` in every factor of a
pure tensor. -/
@[simp]
theorem kummerTensorCoeffMapSymm_tprod {h : ℕ} (x : Fin h → KummerCoeff L n) :
    kummerTensorCoeffMapSymm K n L σ h (tprod x) =
      tprod fun i ↦ kummerCoeffMapSymm K n L σ (x i) :=
  map_tprod _ x

/-- `TauCeti.kummerTensorCoeffMapSymm` is equivariant along
`absoluteGaloisGroupEquivFixingSubgroup K L σ : G_L ≃ₜ* Gal(Kˢ/σ(L))`. -/
@[simp↓]
theorem kummerTensorCoeffMapSymm_smul {h : ℕ} (k : σ.fieldRange.fixingSubgroup)
    (t : DiagonalTensorPower (AbsoluteGaloisGroup L) (KummerCoeff L n) h) :
    kummerTensorCoeffMapSymm K n L σ h
        ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm.toContinuousMonoidHom k • t) =
      k • kummerTensorCoeffMapSymm K n L σ h t :=
  map_smul_of_equivariant (ψ := σ.fieldRange.fixingSubgroup.subtype)
    (fun k y ↦ kummerCoeffMapSymm_smul K n L σ k y) k t

/-- `TauCeti.kummerTensorCoeffMapSymm` commutes with appending a factor. -/
@[simp]
theorem kummerTensorCoeffMapSymm_snocPairing {h : ℕ}
    (t : DiagonalTensorPower (AbsoluteGaloisGroup L) (KummerCoeff L n) h) (y : KummerCoeff L n) :
    kummerTensorCoeffMapSymm K n L σ (h + 1) (snocPairing _ _ h t y) =
      snocPairing _ _ h (kummerTensorCoeffMapSymm K n L σ h t) (kummerCoeffMapSymm K n L σ y) :=
  map_snocPairing _ t y

-- The compatible pairs of the transport from `G_L` to `Gal(Kˢ/σ(L))` with coefficients `μₙ^{⊗h}`
-- and `μₙ`. The source and target types are given and the group homomorphism is left to
-- unification: elaborating it from the coercion of `ψ` below, or as a named definition, does not
-- terminate in time.
/-- The transport of `μₙ(Lˢ)^{⊗h}` to `μₙ(Kˢ)^{⊗h}` as a compatible pair. -/
local notation "pairT" h:max =>
  ofDiscreteModulePair (R := ℤ) (H := IntermediateField.fixingSubgroup (AlgHom.fieldRange σ))
    (N := DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h) _
    (AddMonoidHom.toIntLinearMap (kummerTensorCoeffMapSymm K n L σ h))
    (fun k t ↦ kummerTensorCoeffMapSymm_smul K n L σ k t)

/-- The transport of `μₙ(Lˢ)` to `μₙ(Kˢ)` as a compatible pair. -/
local notation "pair1" =>
  ofDiscreteModulePair (R := ℤ) (H := IntermediateField.fixingSubgroup (AlgHom.fieldRange σ))
    (N := KummerCoeff K n) _ (AddMonoidHom.toIntLinearMap (kummerCoeffMapSymm K n L σ))
    (fun k y ↦ kummerCoeffMapSymm_smul K n L σ k y)

/-- The identification `Gal(Kˢ/σ(L)) ≃ G_L`, as a continuous homomorphism. -/
local notation "ψ" => ContinuousMulEquiv.toContinuousMonoidHom
  (ContinuousMulEquiv.symm (absoluteGaloisGroupEquivFixingSubgroup K L σ))

-- Written as notation like `pairT`, so that it elaborates in place against the expected
-- coefficient types of the cup products it is used with.
/-- Appending a factor `μₙ(Kˢ)^{⊗h} × μₙ(Kˢ) → μₙ(Kˢ)^{⊗(h+1)}`, as a pairing of discrete
`Gal(Kˢ/σ(L))`-modules. -/
local notation "pairQ" h:max =>
  ofDiscreteModulePairing (G := IntermediateField.fixingSubgroup (AlgHom.fieldRange σ))
    (snocPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) h)
    fun u t y ↦ smul_snocPairing (u : AbsoluteGaloisGroup K) t y

/-! ### Restriction -/

/-- `TauCeti.kummerTensorCoeffMapSymm` commutes with appending a factor, read on the pairings of
discrete modules: the compatibility of the transport with the cup products. -/
private theorem pairT_snocTopPairing_bil {h : ℕ}
    (t : DiagonalTensorPower (AbsoluteGaloisGroup L) (KummerCoeff L n) h) (y : KummerCoeff L n) :
    (pairT (h + 1)).hom ((snocTopPairing (AbsoluteGaloisGroup L) (KummerCoeff L n) h).bil t y) =
      (pairQ h).bil ((pairT h).hom t) ((pair1).hom y) := by
  -- a chain of equalities rather than `rw`: the carriers of the coefficient objects only agree
  -- with `DiagonalTensorPower` and `KummerCoeff` up to unfolding `ofDiscreteModule`
  refine (ofDiscreteModulePair_hom_apply (R := ℤ) _
    (kummerTensorCoeffMapSymm K n L σ (h + 1)).toIntLinearMap _ _).trans ?_
  refine (congrArg (kummerTensorCoeffMapSymm K n L σ (h + 1)) (snocTopPairing_bil t y)).trans ?_
  refine (kummerTensorCoeffMapSymm_snocPairing K n L σ t y).trans ?_
  refine ((ofDiscreteModulePairing_bil_apply (G := σ.fieldRange.fixingSubgroup) _ _ _ _).trans
    ?_).symm
  exact congrArg₂ (snocPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) h · ·)
    (ofDiscreteModulePair_hom_apply (R := ℤ) _
    (kummerTensorCoeffMapSymm K n L σ h).toIntLinearMap _ t)
    (ofDiscreteModulePair_hom_apply (R := ℤ) _ (kummerCoeffMapSymm K n L σ).toIntLinearMap _ y)

/-- The transport from `G_L` to `Gal(Kˢ/σ(L))` is compatible with the cup products along
appending a factor over `L` and over `K`. -/
private theorem resMap_cup_snocTopPairing {h : ℕ}
    (x : continuousCohomology.{0, u, u} h (ofDiscreteModule ℤ (AbsoluteGaloisGroup L)
      (DiagonalTensorPower (AbsoluteGaloisGroup L) (KummerCoeff L n) h)))
    (y : continuousCohomology 1 (ofDiscreteModule ℤ (AbsoluteGaloisGroup L) (KummerCoeff L n))) :
    _root_.ContinuousCohomology.resMap ψ (pairT (h + 1)) (h + 1)
        ((snocTopPairing (AbsoluteGaloisGroup L) (KummerCoeff L n) h).cup h 1 x y) =
      (pairQ h).cup h 1 (_root_.ContinuousCohomology.resMap ψ (pairT h) h x)
        (_root_.ContinuousCohomology.resMap ψ pair1 1 y) :=
  (snocTopPairing _ _ h).cup_map.{0, u, u} (pairQ h) ψ (pairT h) pair1 (pairT (h + 1))
    (pairT_snocTopPairing_bil K n L σ) h 1 x y

/-- **Transport of a Kummer class of the base**: for `a ∈ Kˣ`, the Kummer class of the image of
`a` in `L`, transported to `Gal(Kˢ/σ(L))`, is the restriction of the Kummer class of `a`. -/
theorem resMap_kummerMapCanonical (hn : IsUnit (n : K)) (a : Kˣ) :
    _root_.ContinuousCohomology.resMap ψ pair1 1
        (kummerMapCanonical L n (by simpa using hn.map (algebraMap K L))
          (Units.map (algebraMap K L).toMonoidHom a)).toAdd =
      ContinuousCohomology.res (G := AbsoluteGaloisGroup K) σ.fieldRange.fixingSubgroup _ 1
        (kummerMapCanonical K n hn a).toAdd := by
  rw [explicitIso_kummerMap, explicitIso_kummerMap, explicitH1AddEquivContinuousCohomology_map,
    explicitH1AddEquivContinuousCohomology_res, ← kummerRes_kummerMap K n L σ hn a, toAdd_kummerRes]
  congr 1
  -- transporting to `G_L` and back is pullback along the identity compatible pair
  rw [explicitMap1_explicitMap1_of_comp_eq (φ' := ContinuousMonoidHom.id _)
    (f' := AddMonoidHom.id _) (ψ' := ContinuousMonoidHom.id _) (q' := AddMonoidHom.id _)
    (hf' := continuous_id) (hq' := continuous_id) (hequiv' := fun _ _ ↦ rfl)
    (hequivq' := fun _ _ ↦ rfl) (hφ := ContinuousMonoidHom.ext fun k ↦ by simp)
    (hqf := AddMonoidHom.ext fun y ↦ by simp)]
  rw [explicitMap1_id (G := σ.fieldRange.fixingSubgroup) (M := KummerCoeff K n)]
  rfl

/-- **Change of field is restriction**: for a class `x ∈ H^q(G_K, μₙ^{⊗h})`, its image in
`H^q(G_L, μₙ^{⊗h})`, transported to the subgroup `Gal(Kˢ/σ(L))` of `G_K`, is the restriction
of `x` to that subgroup. -/
theorem resMap_kummerTensorBaseChange (h q : ℕ)
    (x : continuousCohomology.{0, u, u} q (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))) :
    _root_.ContinuousCohomology.resMap ψ (pairT h) q (kummerTensorBaseChange K L n h q x) =
      ContinuousCohomology.res (G := AbsoluteGaloisGroup K) σ.fieldRange.fixingSubgroup _ q x := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := separableClosureAlgEquiv K L σ
  rw [kummerTensorBaseChange_eq_resMap n h q τ, DiagonalTensorPower.resMap_def,
    ContinuousCohomology.res_def]
  -- the composite of the two compatible pairs is the inclusion of the subgroup, with the identity
  -- of the coefficients
  have hcomp := _root_.ContinuousCohomology.resMap_comp (absoluteGaloisGroupMap τ) ψ
    (mapPair (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
      (kummerCoeffBaseChange_smul n τ) h) (pairT h) q
  refine ConcreteCategory.congr_hom (hcomp.symm.trans <|
    ContinuousCohomology.map_congr_of_hom_apply (ContinuousMonoidHom.ext fun k ↦ ?_) _ _
      (fun t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h ↦ ?_) q) x
  · simp [τ, absoluteGaloisGroupMap_separableClosureAlgEquiv]
  · have hcoeff : (kummerCoeffMapSymm K n L σ).comp (kummerCoeffBaseChange n τ) = .id _ :=
      AddMonoidHom.ext fun y ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <| by simp [τ]
    -- a composite of morphisms of topological representations evaluates as the composite of the
    -- underlying maps; `TopRep.comp_apply` does not match through `TopRep.res`
    change (pairT h).hom ((mapPair _ _ _ h).hom t) = t
    rw [mapPair_hom_apply]
    refine (ofDiscreteModulePair_hom_apply (R := ℤ) _
      (kummerTensorCoeffMapSymm K n L σ h).toIntLinearMap _ _).trans ?_
    refine (DFunLike.congr_fun (DiagonalTensorPower.map_comp (G := AbsoluteGaloisGroup K)
      (H := AbsoluteGaloisGroup L) (J := AbsoluteGaloisGroup K)
      (kummerCoeffMapSymm K n L σ) (kummerCoeffBaseChange n τ)) t).symm.trans ?_
    rw [hcoeff, DiagonalTensorPower.map_id, AddMonoidHom.id_apply]

/-- **A class dies over `L` if and only if its restriction to `Gal(Kˢ/σ(L))` is zero**, for
`x ∈ H^q(G_K, μₙ^{⊗h})` and an arbitrary algebraic separable extension `L/K`, embedded by `σ`. -/
theorem kummerTensorBaseChange_eq_zero_iff_res_eq_zero {h q : ℕ}
    {x : continuousCohomology.{0, u, u} q (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))} :
    kummerTensorBaseChange K L n h q x = 0 ↔
      ContinuousCohomology.res (G := AbsoluteGaloisGroup K) σ.fieldRange.fixingSubgroup _ q x =
        0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← resMap_kummerTensorBaseChange, hx]
    exact map_zero _
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := separableClosureAlgEquiv K L σ
  let φ := (ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup).comp
    (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom
  have hτ : absoluteGaloisGroupMap τ = φ := absoluteGaloisGroupMap_separableClosureAlgEquiv K L σ
  rw [kummerTensorBaseChange_eq_resMap n h q τ, DiagonalTensorPower.resMap_congr _ h hτ rfl,
    DiagonalTensorPower.resMap_def]
  -- the change of field is the restriction followed by the map of a compatible pair
  have hcomp := _root_.ContinuousCohomology.resMap_comp
    (ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup)
    (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom
    (𝟙 (TopRep.res _ (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))))
    (mapPair φ (kummerCoeffBaseChange n τ) (hτ ▸ kummerCoeffBaseChange_smul n τ) h) q
  refine (ConcreteCategory.congr_hom hcomp x).trans ?_
  have hx' : _root_.ContinuousCohomology.resMap
      (ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup) (𝟙 (TopRep.res _
        (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
          (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)))) q x = 0 := by
    rw [ContinuousCohomology.res_def] at hx
    exact hx
  rw [ConcreteCategory.comp_apply, hx']
  exact map_zero _

omit L [Field L] [Algebra K L] σ in
/-- **Classes of positive degree are split by finite separable extensions**: every class of
`H^{q+1}(G_K, μₙ^{⊗h})` dies over some finite subextension of `Kˢ / K`. -/
theorem exists_kummerTensorBaseChange_eq_zero {h q : ℕ}
    (x : continuousCohomology.{0, u, u} (q + 1) (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))) :
    ∃ L : IntermediateField K (SeparableClosure K), FiniteDimensional K L ∧
      kummerTensorBaseChange K L n h (q + 1) x = 0 := by
  obtain ⟨V, hV⟩ := ContinuousCohomology.exists_openSubgroup_res_eq_zero
    (ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K) _) x
  let L := IntermediateField.fixedField (V : Subgroup (AbsoluteGaloisGroup K))
  have hL : L.fixingSubgroup = V :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨(V : Subgroup (AbsoluteGaloisGroup K)), V.isClosed⟩
  refine ⟨L, (InfiniteGalois.isOpen_iff_finite L).1 (by rw [hL]; exact V.isOpen), ?_⟩
  rw [kummerTensorBaseChange_eq_zero_iff_res_eq_zero K n L L.val, IntermediateField.fieldRange_val,
    hL]
  exact hV

/-- **Transport of a cup product of Kummer classes of the base**: for `a₁, …, a_h ∈ Kˣ`, the cup
product `(a₁) ⌣ ⋯ ⌣ (a_h)` over `L` of the images in `L`, transported to `Gal(Kˢ/σ(L))`, is the
restriction of `(a₁) ⌣ ⋯ ⌣ (a_h)` over `K`. -/
theorem resMap_kummerCupProduct_eq_res (hn : IsUnit (n : K)) {h : ℕ} (a : Fin h → Kˣ) :
    _root_.ContinuousCohomology.resMap ψ (pairT h) h
        (kummerCupProduct L n (by simpa using hn.map (algebraMap K L))
          fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)) =
      ContinuousCohomology.res (G := AbsoluteGaloisGroup K) σ.fieldRange.fixingSubgroup _ h
        (kummerCupProduct K n hn a) := by
  rw [← resMap_kummerTensorBaseChange, kummerTensorBaseChange_kummerCupProduct hn L a]
  simp only [Function.comp_def, RingHom.toMonoidHom_eq_coe]

/-! ### Corestriction -/

section Finite

variable [FiniteDimensional K L]

/-- **Corestriction `H^q(G_L, μₙ^{⊗h}) → H^q(G_K, μₙ^{⊗h})`** along a `K`-embedding
`σ : L →ₐ[K] Kˢ` of a finite extension: the transport along
`absoluteGaloisGroupEquivFixingSubgroup K L σ : G_L ≃ₜ* Gal(Kˢ/σ(L))` with the coefficient
identification `TauCeti.kummerTensorCoeffMapSymm`, followed by corestriction from the open subgroup
`Gal(Kˢ/σ(L))` of `G_K`. -/
def kummerTensorCor (h q : ℕ) :
    continuousCohomology.{0, u, u} q (μ⊗ L h) ⟶ continuousCohomology q (μ⊗ K h) :=
  _root_.ContinuousCohomology.resMap ψ (pairT h) q ≫
    ContinuousCohomology.corestriction (G := AbsoluteGaloisGroup K) σ.fieldRange.fixingSubgroup
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)
      (isOpen_fixingSubgroup_fieldRange K L σ) q

/-- The definition of `TauCeti.kummerTensorCor` as transport followed by corestriction. -/
theorem kummerTensorCor_def (h q : ℕ) :
    kummerTensorCor K n L σ h q =
      _root_.ContinuousCohomology.resMap ψ (pairT h) q ≫
        ContinuousCohomology.corestriction (G := AbsoluteGaloisGroup K)
          σ.fieldRange.fixingSubgroup
          (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)
          (isOpen_fixingSubgroup_fieldRange K L σ) q :=
  (rfl)

/-- **Corestriction of a Kummer class is the Kummer class of the norm**, read on continuous
cohomology: for `b ∈ Lˣ`, the Kummer class of `b`, transported to `Gal(Kˢ/σ(L))` and corestricted
to `G_K`, is the Kummer class of `N_{L/K} b`. -/
theorem corestriction_resMap_kummerMapCanonical (hn : IsUnit (n : L)) (b : Lˣ) :
    ContinuousCohomology.corestriction (G := AbsoluteGaloisGroup K) σ.fieldRange.fixingSubgroup
        (KummerCoeff K n) (isOpen_fixingSubgroup_fieldRange K L σ) 1
      (_root_.ContinuousCohomology.resMap ψ pair1 1 (kummerMapCanonical L n hn b).toAdd) =
      (kummerMapCanonical K n (isUnit_natCast_of_isUnit_natCast (algebraMap K L) hn)
        (Algebra.normUnits K b)).toAdd := by
  rw [explicitIso_kummerMap, explicitIso_kummerMap, explicitH1AddEquivContinuousCohomology_map,
    ContinuousCohomology.explicitH1AddEquivContinuousCohomology_corestriction,
    ← kummerCor_kummerMap K n L σ hn b, toAdd_kummerCor]

/-- **Corestriction of a cup product of Kummer classes** (the case of Gille–Szamuely, Proposition
7.5.5, of symbols whose first entries come from the base): for `a₁, …, a_h ∈ Kˣ` and `b ∈ Lˣ`,
`cor_{L/K} ((a₁) ⌣ ⋯ ⌣ (a_h) ⌣ (b)) = (a₁) ⌣ ⋯ ⌣ (a_h) ⌣ (N_{L/K} b)`, the cup product on the left
being over `L` of the images of the `aᵢ` in `L`. -/
theorem kummerTensorCor_kummerCupProduct_snoc (hn : IsUnit (n : K)) {h : ℕ} (a : Fin h → Kˣ)
    (b : Lˣ) :
    kummerTensorCor K n L σ (h + 1) (h + 1)
        (kummerCupProduct L n (by simpa using hn.map (algebraMap K L))
          (Fin.snoc (fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)) b)) =
      kummerCupProduct K n hn (Fin.snoc a (Algebra.normUnits K b)) := by
  have hnL : IsUnit (n : L) := by simpa using hn.map (algebraMap K L)
  rw [kummerTensorCor, kummerCupProduct_succ, kummerCupProduct_succ, Fin.init_snoc,
    Fin.snoc_last, Fin.init_snoc, Fin.snoc_last, ConcreteCategory.comp_apply]
  have hmap := resMap_cup_snocTopPairing K n L σ
    (kummerCupProduct L n hnL fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i))
    (kummerMapCanonical L n hnL b).toAdd
  have hproj := ContinuousCohomology.corestriction_cup_res (G := AbsoluteGaloisGroup K)
    σ.fieldRange.fixingSubgroup (isOpen_fixingSubgroup_fieldRange K L σ)
    (snocPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) h) smul_snocPairing h 1
    (kummerCupProduct K n hn a)
    (_root_.ContinuousCohomology.resMap ψ pair1 1 (kummerMapCanonical L n hnL b).toAdd)
  -- transport, then the projection formula, then corestriction of the Kummer class of `b`
  rw [hmap, resMap_kummerCupProduct_eq_res K n L σ hn a]
  refine hproj.trans ?_
  rw [corestriction_resMap_kummerMapCanonical K n L σ hnL b, snocTopPairing_def]

/-- **Change of field followed by corestriction is multiplication by the degree**:
`cor_{L/K} (res x) = [L : K] x` for `x ∈ H^q(G_K, μₙ^{⊗h})`. -/
@[simp]
theorem kummerTensorCor_kummerTensorBaseChange {h q : ℕ}
    (x : continuousCohomology.{0, u, u} q (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))) :
    kummerTensorCor K n L σ h q (kummerTensorBaseChange K L n h q x) = Module.finrank K L • x := by
  rw [kummerTensorCor_def, ConcreteCategory.comp_apply, resMap_kummerTensorBaseChange,
    ← galoisSubgroup_index K L σ, galoisSubgroup_toSubgroup]
  exact ContinuousCohomology.corestriction_res (G := AbsoluteGaloisGroup K)
    σ.fieldRange.fixingSubgroup
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)
    (isOpen_fixingSubgroup_fieldRange K L σ) q x

omit [FiniteDimensional K L] in
/-- **Change of field is injective in degree prime to `n`**: if `L/K` is separable and `[L : K]` is
prime to `n`, then `H^q(G_K, μₙ^{⊗h}) → H^q(G_L, μₙ^{⊗h})` is injective for `h ≥ 1` and every
`q`. -/
theorem kummerTensorBaseChange_injective [Algebra.IsSeparable K L] {h : ℕ} (hh : h ≠ 0) (q : ℕ)
    (hL : n.Coprime (Module.finrank K L)) :
    Function.Injective (kummerTensorBaseChange K L n h q) := by
  -- `[L : K]` acts bijectively on a group killed by `n`, and it factors through the change of field
  have hd := (nsmul_kummerTensor_bijective_of_coprime (K := K) hh q hL.symm).injective
  -- an extension of infinite degree is only allowed for `n = 1`, where the source vanishes
  obtain h0 | h0 := eq_or_ne (Module.finrank K L) 0
  · exact fun x y _ ↦ hd (by simp only [h0, zero_smul])
  have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h0)
  refine Function.Injective.of_comp (f := kummerTensorCor K n L IsSepClosed.lift h q) ?_
  simpa only [Function.comp_def, kummerTensorCor_kummerTensorBaseChange] using hd

/-- **Corestriction of a cup product of Kummer classes of the base**: for `a₁, …, a_h ∈ Kˣ`,
`cor_{L/K} ((a₁) ⌣ ⋯ ⌣ (a_h)) = [L : K] ((a₁) ⌣ ⋯ ⌣ (a_h))`, the cup product on the left being over
`L` of the images of the `aᵢ` in `L`. -/
theorem kummerTensorCor_kummerCupProduct_algebraMap (hn : IsUnit (n : K)) {h : ℕ}
    (a : Fin h → Kˣ) :
    kummerTensorCor K n L σ h h (kummerCupProduct L n (by simpa using hn.map (algebraMap K L))
        fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)) =
      Module.finrank K L • kummerCupProduct K n hn a := by
  rw [← kummerTensorCor_kummerTensorBaseChange K n L σ,
    kummerTensorBaseChange_kummerCupProduct hn L a]
  simp only [Function.comp_def, RingHom.toMonoidHom_eq_coe]

/-- **Corestriction of the Galois symbol of a class from the base**: for `x ∈ K_hᴹ(K)` with image
`res x` in `K_hᴹ(L)`, `cor_{L/K} h_L(res x) = [L : K] h_K(x)`. -/
@[simp]
theorem kummerTensorCor_galoisSymbol_degreeMap_algebraMap (hn : IsUnit (n : K)) {h : ℕ}
    (x : MilnorK.degree K h) :
    kummerTensorCor K n L σ h h (galoisSymbol (by simpa using hn.map (algebraMap K L)) h
        (MilnorK.degreeMap (algebraMap K L) h x)) = Module.finrank K L • galoisSymbol hn h x := by
  rw [← kummerTensorBaseChange_galoisSymbol hn L x, kummerTensorCor_kummerTensorBaseChange]

/-- **Corestriction of the Galois symbol** on symbols whose first entries come from the base:
for `a₁, …, a_h ∈ Kˣ` and `b ∈ Lˣ`,
`cor_{L/K} h_L{a₁, …, a_h, b} = h_K{a₁, …, a_h, N_{L/K} b}`. -/
theorem kummerTensorCor_galoisSymbol_symbol_snoc (hn : IsUnit (n : K)) {h : ℕ} (a : Fin h → Kˣ)
    (b : Lˣ) :
    kummerTensorCor K n L σ (h + 1) (h + 1)
        (galoisSymbol (by simpa using hn.map (algebraMap K L)) (h + 1)
          ⟨MilnorK.symbol (List.ofFn
            (Fin.snoc (fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)) b : Fin (h + 1) → Lˣ)),
            MilnorK.symbol_ofFn_mem_degree _⟩) =
      galoisSymbol hn (h + 1)
        ⟨MilnorK.symbol (List.ofFn (Fin.snoc a (Algebra.normUnits K b) : Fin (h + 1) → Kˣ)),
          MilnorK.symbol_ofFn_mem_degree _⟩ := by
  rw [galoisSymbol_symbol, galoisSymbol_symbol]
  exact kummerTensorCor_kummerCupProduct_snoc K n L σ hn a b

end Finite

/-! ### The simple transfer -/

variable {E : Type u} [Field E] [Algebra K E] {α : E}

/-- **The Galois symbol is compatible with the simple transfer** on symbols whose first entries
come from the base: for `α` integral over `K`, `a₁, …, a_h ∈ Kˣ` and `b ∈ K⟮α⟯ˣ`, the Galois symbol
of the Bass–Tate transfer `N_{α/K}{a₁, …, a_h, b}` is the corestriction of `h_{K⟮α⟯}{a₁, …, a_h, b}`
along any `K`-embedding `τ : K⟮α⟯ →ₐ[K] Kˢ`. -/
theorem galoisSymbol_simpleTransfer_symbol_snoc (hα : IsIntegral K α)
    (τ : K⟮α⟯ →ₐ[K] SeparableClosure K) (hn : IsUnit (n : K)) {h : ℕ} (a : Fin h → Kˣ)
    (b : K⟮α⟯ˣ) :
    haveI := IntermediateField.adjoin.finiteDimensional hα
    galoisSymbol hn (h + 1) (MilnorK.simpleTransfer hα (h + 1)
        ⟨MilnorK.symbol (List.ofFn (Fin.snoc
          (fun i ↦ Units.map (algebraMap K K⟮α⟯ : K →* K⟮α⟯) (a i)) b : Fin (h + 1) → K⟮α⟯ˣ)),
          MilnorK.symbol_ofFn_mem_degree _⟩) =
      kummerTensorCor K n K⟮α⟯ τ (h + 1) (h + 1)
        (galoisSymbol (by simpa using hn.map (algebraMap K K⟮α⟯)) (h + 1)
          ⟨MilnorK.symbol (List.ofFn (Fin.snoc
            (fun i ↦ Units.map (algebraMap K K⟮α⟯ : K →* K⟮α⟯) (a i)) b : Fin (h + 1) → K⟮α⟯ˣ)),
            MilnorK.symbol_ofFn_mem_degree _⟩) := by
  have := IntermediateField.adjoin.finiteDimensional hα
  have hN : Units.map (Algebra.norm K : K⟮α⟯ →* K) b = Algebra.normUnits K b :=
    Units.ext (Algebra.coe_normUnits K b).symm
  rw [MilnorK.simpleTransfer_symbol_snoc]
  simp only [hN]
  exact (kummerTensorCor_galoisSymbol_symbol_snoc K n K⟮α⟯ τ hn a b).symm

/-- **The Galois symbol is compatible with the simple transfer in degree zero**: on
`K_0ᴹ(K⟮α⟯) = ℤ` both `h_K ∘ N_{α/K}` and `cor ∘ h_{K⟮α⟯}` are multiplication by `[K⟮α⟯ : K]`,
for any `K`-embedding `τ : K⟮α⟯ →ₐ[K] Kˢ`. -/
theorem galoisSymbol_simpleTransfer_zero (hα : IsIntegral K α)
    (τ : K⟮α⟯ →ₐ[K] SeparableClosure K) (hn : IsUnit (n : K)) (x : MilnorK.degree K⟮α⟯ 0) :
    haveI := IntermediateField.adjoin.finiteDimensional hα
    galoisSymbol hn 0 (MilnorK.simpleTransfer hα 0 x) =
      kummerTensorCor K n K⟮α⟯ τ 0 0
        (galoisSymbol (by simpa using hn.map (algebraMap K K⟮α⟯)) 0 x) := by
  have := IntermediateField.adjoin.finiteDimensional hα
  -- every class of degree zero comes from `K_0ᴹ(K) = ℤ`
  obtain ⟨m, rfl⟩ := MilnorK.degreeZeroEquiv.surjective x
  rw [← MilnorK.degreeMap_degreeZeroEquiv (algebraMap K K⟮α⟯) m,
    MilnorK.simpleTransfer_degreeMap_algebraMap, map_nsmul,
    kummerTensorCor_galoisSymbol_degreeMap_algebraMap]

/-- **The Galois symbol is compatible with the simple transfer on symbols with one entry outside the
base**: for `α` integral over `K` and `x ∈ K_{h+1}ᴹ(K⟮α⟯)` an integer combination of symbols
`{y, a₁, …, a_h}` with `y ∈ K⟮α⟯ˣ` and every `aᵢ` the image of a unit of `K`, the Galois symbol of
the Bass–Tate transfer `N_{α/K} x` is the corestriction of `h_{K⟮α⟯} x` along any `K`-embedding
`τ : K⟮α⟯ →ₐ[K] Kˢ`. -/
theorem galoisSymbol_simpleTransfer_of_mem_span (hα : IsIntegral K α)
    (τ : K⟮α⟯ →ₐ[K] SeparableClosure K) (hn : IsUnit (n : K)) {h : ℕ}
    {x : MilnorK.degree K⟮α⟯ (h + 1)}
    (hx : (x : MilnorK K⟮α⟯) ∈ Submodule.span ℤ (Set.image2 (fun y l ↦ MilnorK.symbol (y :: l))
      Set.univ {l : List K⟮α⟯ˣ | l.length = h ∧
        ∀ u ∈ l, u ∈ (Units.map (algebraMap K K⟮α⟯ : K →* K⟮α⟯)).range})) :
    haveI := IntermediateField.adjoin.finiteDimensional hα
    galoisSymbol hn (h + 1) (MilnorK.simpleTransfer hα (h + 1) x) =
      kummerTensorCor K n K⟮α⟯ τ (h + 1) (h + 1)
        (galoisSymbol (by simpa using hn.map (algebraMap K K⟮α⟯)) (h + 1) x) := by
  have := IntermediateField.adjoin.finiteDimensional hα
  have hnL : IsUnit (n : K⟮α⟯) := by simpa using hn.map (algebraMap K K⟮α⟯)
  -- both sides are additive in `x`, and they agree on the symbols `{a₁, …, a_h, y}`
  have H := MilnorK.degree_linearMap_apply_eq_of_mem_span_symbol_cons
    (f := ((galoisSymbol hn (h + 1)).comp
      (MilnorK.simpleTransfer hα (h + 1)).toAddMonoidHom).toIntLinearMap)
    (g := ((kummerTensorCor K n K⟮α⟯ τ (h + 1) (h + 1)).hom.toLinearMap.toAddMonoidHom.comp
      (galoisSymbol hnL (h + 1))).toIntLinearMap)
    (fun a y ↦ by
      simpa only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe] using
        galoisSymbol_simpleTransfer_symbol_snoc K n hα τ hn a y) hx
  simpa only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_comp, Function.comp_apply,
    LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe] using H

/-- **The Galois symbol is compatible with the simple transfer when all polynomials of smaller
degree split**: if every polynomial over `K` of degree less than `[K⟮α⟯ : K]` splits, then
`h_K ∘ N_{α/K} = cor ∘ h_{K⟮α⟯}` on all of `K_hᴹ(K⟮α⟯)`, for any `K`-embedding
`τ : K⟮α⟯ →ₐ[K] Kˢ`. -/
theorem galoisSymbol_simpleTransfer_of_splits (hα : IsIntegral K α)
    (τ : K⟮α⟯ →ₐ[K] SeparableClosure K) (hn : IsUnit (n : K))
    (hK : ∀ f : Polynomial K, f.natDegree < Module.finrank K K⟮α⟯ → f.Splits) {h : ℕ}
    (x : MilnorK.degree K⟮α⟯ h) :
    haveI := IntermediateField.adjoin.finiteDimensional hα
    galoisSymbol hn h (MilnorK.simpleTransfer hα h x) =
      kummerTensorCor K n K⟮α⟯ τ h h
        (galoisSymbol (by simpa using hn.map (algebraMap K K⟮α⟯)) h x) := by
  cases h with
  | zero => exact galoisSymbol_simpleTransfer_zero K n hα τ hn x
  | succ h =>
    refine galoisSymbol_simpleTransfer_of_mem_span K n hα τ hn ?_
    rw [← MilnorK.degree_succ_eq_span_symbol_cons_of_splits
      (IntermediateField.adjoin.powerBasis hα) fun f hf ↦ hK f (by rwa [PowerBasis.finrank])]
    exact x.property

/-- **The Galois symbol is compatible with the simple transfer of a quadratic extension**: if
`[K⟮α⟯ : K] = 2`, then `h_K ∘ N_{α/K} = cor ∘ h_{K⟮α⟯}` on all of `K_hᴹ(K⟮α⟯)`, for any
`K`-embedding `τ : K⟮α⟯ →ₐ[K] Kˢ`. -/
theorem galoisSymbol_simpleTransfer_of_finrank_eq_two (hα : IsIntegral K α)
    (τ : K⟮α⟯ →ₐ[K] SeparableClosure K) (hn : IsUnit (n : K))
    (hdeg : Module.finrank K K⟮α⟯ = 2) {h : ℕ} (x : MilnorK.degree K⟮α⟯ h) :
    haveI := IntermediateField.adjoin.finiteDimensional hα
    galoisSymbol hn h (MilnorK.simpleTransfer hα h x) =
      kummerTensorCor K n K⟮α⟯ τ h h
        (galoisSymbol (by simpa using hn.map (algebraMap K K⟮α⟯)) h x) :=
  galoisSymbol_simpleTransfer_of_splits K n hα τ hn
    (fun _ hf ↦ .of_natDegree_le_one (by omega)) x

/-- **The Galois symbol is compatible with the simple transfer of an extension of degree `p` of a
field whose irreducible polynomials have `p`-power degree**, as when `p` is a prime and every finite
extension of `K` has `p`-power degree: if `[K⟮α⟯ : K] = p`, then `h_K ∘ N_{α/K} = cor ∘ h_{K⟮α⟯}`
on all of `K_hᴹ(K⟮α⟯)`, for any `K`-embedding `τ : K⟮α⟯ →ₐ[K] Kˢ`. -/
theorem galoisSymbol_simpleTransfer_of_finrank_eq {p : ℕ}
    (hK : ∀ f : Polynomial K, Irreducible f → ∃ k, f.natDegree = p ^ k) (hα : IsIntegral K α)
    (τ : K⟮α⟯ →ₐ[K] SeparableClosure K) (hn : IsUnit (n : K))
    (hdeg : Module.finrank K K⟮α⟯ = p) {h : ℕ} (x : MilnorK.degree K⟮α⟯ h) :
    haveI := IntermediateField.adjoin.finiteDimensional hα
    galoisSymbol hn h (MilnorK.simpleTransfer hα h x) =
      kummerTensorCor K n K⟮α⟯ τ h h
        (galoisSymbol (by simpa using hn.map (algebraMap K K⟮α⟯)) h x) :=
  galoisSymbol_simpleTransfer_of_splits K n hα τ hn
    (fun _ hf ↦ .of_natDegree_lt_of_forall_irreducible_natDegree_eq_pow hK (hdeg ▸ hf)) x

end TauCeti
