/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
public import TauCeti.RingTheory.MilnorK.Transfer.Norm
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

* Restriction to `Gal(Kˢ/σ(L))` is compatible with cup products, and on Kummer classes it is the
  Kummer class of the image in `L`, so the transported symbol `h_L{a₁, …, a_h}` is the
  restriction of `h_K{a₁, …, a_h}` (`TauCeti.resMap_kummerCupProduct_eq_res`).
* The projection formula `cor (res x ⌣ y) = x ⌣ cor y`
  (`TauCeti.ContinuousCohomology.corestriction_cup_res`) moves `h_K{a₁, …, a_h}` out of the
  corestriction.
* Corestriction of the Kummer class of `b` is the Kummer class of `N_{L/K} b`
  (`TauCeti.corestriction_resMap_kummerMapCanonical`).

The compatibility on all of `K_hᴹ(L)` needs the residue comparison of Gille–Szamuely (Corollary
7.5.4 and Proposition 7.5.5) and is not proved here.

## Main definitions

* `TauCeti.kummerTensorCoeffMapSymm`: the identification `μₙ(Lˢ)^{⊗h} → μₙ(Kˢ)^{⊗h}` along `σ`.
* `TauCeti.kummerTensorCor`: corestriction `Hʰ(G_L, μₙ^{⊗h}) → Hʰ(G_K, μₙ^{⊗h})` along `σ`.

## Main results

* `TauCeti.resMap_kummerCupProduct_eq_res`: the transported cup product of the Kummer classes of
  elements of `K` is the restriction of their cup product over `K`.
* `TauCeti.kummerTensorCor_kummerCupProduct_snoc`: corestriction of `(a₁) ⌣ ⋯ ⌣ (a_h) ⌣ (b)` is
  `(a₁) ⌣ ⋯ ⌣ (a_h) ⌣ (N_{L/K} b)`.
* `TauCeti.kummerTensorCor_galoisSymbol_symbol_snoc`: the same statement for the Galois symbol.
* `TauCeti.galoisSymbol_simpleTransfer_symbol_snoc`: for `L = K⟮α⟯`, the Galois symbol of the
  simple transfer of `{a₁, …, a_h, b}` is the corestriction of its Galois symbol.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, first edition,
  Cambridge University Press (2006), §7.5, Proposition 7.5.5, of which the main results are the
  case of symbols whose first entries come from the base field.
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

/-- The degree-zero case of `TauCeti.resMap_kummerCupProduct_eq_res`: both sides are the class of
the empty tensor. -/
private theorem resMap_kummerCupProduct_eq_res_zero (hn : IsUnit (n : K)) (a : Fin 0 → Kˣ) :
    _root_.ContinuousCohomology.resMap ψ (pairT 0) 0
        (kummerCupProduct L n (by simpa using hn.map (algebraMap K L))
          fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)) =
      ContinuousCohomology.res (G := AbsoluteGaloisGroup K) σ.fieldRange.fixingSubgroup _ 0
        (kummerCupProduct K n hn a) := by
  rw [kummerCupProduct_zero, kummerCupProduct_zero, ContinuousCohomology.res_def]
  have := ContinuousCohomology.map_degreeZeroClass ψ (pairT 0)
    (DiagonalTensorPower.tprod Fin.elim0) fun g ↦ by
      rw [ofDiscreteModule_ρ_apply_apply, DiagonalTensorPower.smul_tprod_elim0]
  have h2 := ContinuousCohomology.map_degreeZeroClass
    (ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup)
    (𝟙 (TopRep.res σ.fieldRange.fixingSubgroup.subtype (μ⊗ K 0)))
    (DiagonalTensorPower.tprod Fin.elim0) fun g ↦ by
      rw [ofDiscreteModule_ρ_apply_apply, DiagonalTensorPower.smul_tprod_elim0]
  -- both sides are the class of the empty tensor
  rw [this, h2]
  refine (ContinuousCohomology.degreeZeroClass_inj _ _).2 ?_
  refine (ofDiscreteModulePair_hom_apply _ _ _ _).trans ?_
  exact (kummerTensorCoeffMapSymm_tprod K n L σ _).trans
    (congrArg DiagonalTensorPower.tprod (Subsingleton.elim _ _))

/-- **Transport of a cup product of Kummer classes of the base**: for `a₁, …, a_h ∈ Kˣ`, the cup
product `(a₁) ⌣ ⋯ ⌣ (a_h)` over `L` of the images in `L`, transported to `Gal(Kˢ/σ(L))`, is the
restriction of `(a₁) ⌣ ⋯ ⌣ (a_h)` over `K`. -/
theorem resMap_kummerCupProduct_eq_res (hn : IsUnit (n : K)) : ∀ {h : ℕ} (a : Fin h → Kˣ),
    _root_.ContinuousCohomology.resMap ψ (pairT h) h
        (kummerCupProduct L n (by simpa using hn.map (algebraMap K L))
          fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)) =
      ContinuousCohomology.res (G := AbsoluteGaloisGroup K) σ.fieldRange.fixingSubgroup _ h
        (kummerCupProduct K n hn a)
  | 0, a => resMap_kummerCupProduct_eq_res_zero K n L σ hn a
  | h + 1, a => by
    rw [kummerCupProduct_succ, kummerCupProduct_succ]
    -- the transport is compatible with the cup products along `snocPairing` over `L` and `K`
    refine (resMap_cup_snocTopPairing K n L σ _ _).trans ?_
    have IH := resMap_kummerCupProduct_eq_res hn (Fin.init a)
    have H1 := resMap_kummerMapCanonical K n L σ hn (a (Fin.last h))
    -- `Fin.init` of the images in `L` is the image of `Fin.init a` by definition
    rw [show (Fin.init fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)) =
      fun i ↦ Units.map (algebraMap K L).toMonoidHom (Fin.init a i) from rfl, IH, H1]
    -- restriction is compatible with the cup product along `snocPairing`
    have hres := (snocTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) h).cup_res
      σ.fieldRange.fixingSubgroup (pairQ h)
      (LinearMap.ext fun t ↦ LinearMap.ext fun y ↦
        (ofDiscreteModulePairing_bil_apply (G := σ.fieldRange.fixingSubgroup)
          (snocPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) h)
          (fun u t y ↦ smul_snocPairing (u : AbsoluteGaloisGroup K) t y)
          (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)
          (y : KummerCoeff K n)).trans (snocTopPairing_bil t y).symm)
      h 1 (kummerCupProduct K n hn (Fin.init a))
      (kummerMapCanonical K n hn (a (Fin.last h))).toAdd
    exact hres.symm

/-! ### Corestriction -/

section Finite

variable [FiniteDimensional K L]

/-- **Corestriction `Hʰ(G_L, μₙ^{⊗h}) → Hʰ(G_K, μₙ^{⊗h})`** along a `K`-embedding
`σ : L →ₐ[K] Kˢ` of a finite extension: the transport along
`absoluteGaloisGroupEquivFixingSubgroup K L σ : G_L ≃ₜ* Gal(Kˢ/σ(L))` with the coefficient
identification `TauCeti.kummerTensorCoeffMapSymm`, followed by corestriction from the open subgroup
`Gal(Kˢ/σ(L))` of `G_K`. -/
def kummerTensorCor (h : ℕ) :
    continuousCohomology.{0, u, u} h (μ⊗ L h) ⟶ continuousCohomology h (μ⊗ K h) :=
  _root_.ContinuousCohomology.resMap ψ (pairT h) h ≫
    ContinuousCohomology.corestriction (G := AbsoluteGaloisGroup K) σ.fieldRange.fixingSubgroup
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)
      (isOpen_fixingSubgroup_fieldRange K L σ) h

/-- The definition of `TauCeti.kummerTensorCor` as transport followed by corestriction. -/
theorem kummerTensorCor_def (h : ℕ) :
    kummerTensorCor K n L σ h =
      _root_.ContinuousCohomology.resMap ψ (pairT h) h ≫
        ContinuousCohomology.corestriction (G := AbsoluteGaloisGroup K)
          σ.fieldRange.fixingSubgroup
          (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)
          (isOpen_fixingSubgroup_fieldRange K L σ) h :=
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
    kummerTensorCor K n L σ (h + 1)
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

/-- **Corestriction of the Galois symbol** on symbols whose first entries come from the base:
for `a₁, …, a_h ∈ Kˣ` and `b ∈ Lˣ`,
`cor_{L/K} h_L{a₁, …, a_h, b} = h_K{a₁, …, a_h, N_{L/K} b}`. -/
theorem kummerTensorCor_galoisSymbol_symbol_snoc (hn : IsUnit (n : K)) {h : ℕ} (a : Fin h → Kˣ)
    (b : Lˣ) :
    kummerTensorCor K n L σ (h + 1)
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
      kummerTensorCor K n K⟮α⟯ τ (h + 1)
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

end TauCeti
