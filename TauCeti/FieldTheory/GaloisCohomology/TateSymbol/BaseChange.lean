/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.TateSymbol.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.FieldTheory.GaloisCohomology.EmbeddingIndependence
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module

/-!
# The adic Tate symbol under change of field

Let `L/K` be an extension of fields, algebraic or not, and `ℓ` a prime. An embedding
`τ : Kˢ → Lˢ` of separable closures over `K` gives a map `G_L → G_K` and a map
`ℤ_ℓ(2) → ℤ_ℓ(2)` of coefficients, hence a map

`H²(G_K, ℤ_ℓ(2)) → H²(G_L, ℤ_ℓ(2))`,

which does not depend on `τ`. For `L/K` separable algebraic it is restriction to a closed subgroup.
This file constructs it, `TauCeti.tateTwistTwoBaseChange`, and proves that it commutes with the adic
Tate symbols of `K` and `L`.

If `L/K` is finite and separable, composition with corestriction is multiplication by `[L : K]`. So
a class that dies in `L` is killed by `[L : K]`, and if `ℓ` does not divide `[L : K]`, then change
of field is injective, because `[L : K]` is a unit of `ℤ_ℓ`.

For any extension `L/K` the map `ℤ_ℓ(2) → ℤ_ℓ(2)` along `τ` is an isomorphism, because `Kˢ`
contains all roots of unity of `Lˢ`. This is used to define corestriction for finite extensions
which need not be separable, in `TauCeti/FieldTheory/GaloisCohomology/TateSymbol/Transfer.lean`.

## Main definitions

* `TauCeti.tateTwistTwoBaseChange ℓ K L`: the map `H²(G_K, ℤ_ℓ(2)) → H²(G_L, ℤ_ℓ(2))`.
* `TauCeti.tateTwistTwoCoeffEquiv ℓ τ`: the isomorphism of coefficients along `τ : Kˢ → Lˢ`.

## Main results

* `TauCeti.tateTwistTwoBaseChange_eq_explicitMap2`: every embedding `Kˢ → Lˢ` computes it.
* `TauCeti.tateTwistTwoBaseChange_self`, `TauCeti.tateTwistTwoBaseChange_tateTwistTwoBaseChange`:
  functoriality.
* `TauCeti.tateTwistTwoBaseChange_adicTateSymbol`: change of field commutes with the adic Tate
  symbol.
* `TauCeti.finrank_nsmul_eq_zero_of_tateTwistTwoBaseChange_eq_zero`,
  `TauCeti.tateTwistTwoBaseChange_injective`: the kernel for a finite separable extension.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5, for
  the maps of compatible pairs and `cor ∘ res`.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

open scoped IntermediateField

universe u v w

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

/-! ### The coefficient map -/

section Coefficients

variable (ℓ) (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-- The map `ℤ_ℓ(2) → ℤ_ℓ(2)` induced by an embedding `τ : Kˢ → Lˢ` of separable closures: the
coefficient leg of change of field on `H²(G_K, ℤ_ℓ(2))`. -/
def tateTwistTwoCoeffBaseChange :
    PadicTateTwistTwo ℓ (SeparableClosure K) →+ PadicTateTwistTwo ℓ (SeparableClosure L) :=
  (PadicTateTwistTwo.map (τ : SeparableClosure K →* SeparableClosure L)).toAddMonoidHom

/-- `tateTwistTwoCoeffBaseChange ℓ τ` is the map that functoriality of `ℤ_ℓ(2)` attaches to `τ`. -/
theorem tateTwistTwoCoeffBaseChange_apply (z : PadicTateTwistTwo ℓ (SeparableClosure K)) :
    tateTwistTwoCoeffBaseChange ℓ τ z =
      PadicTateTwistTwo.map (τ : SeparableClosure K →* SeparableClosure L) z :=
  (rfl)

@[simp]
theorem tateTwistTwoCoeffBaseChange_tmul (x y : PadicTateTwist ℓ (SeparableClosure K)) :
    tateTwistTwoCoeffBaseChange ℓ τ (PadicTateTwistTwo.tmul ℓ _ x y) =
      PadicTateTwistTwo.tmul ℓ _ (TateModule.map (unitsCoeffBaseChange τ) x)
        (TateModule.map (unitsCoeffBaseChange τ) y) := by
  rw [tateTwistTwoCoeffBaseChange_apply, PadicTateTwistTwo.map_tmul, unitsCoeffBaseChange_def]

theorem continuous_tateTwistTwoCoeffBaseChange : Continuous (tateTwistTwoCoeffBaseChange ℓ τ) :=
  (PadicTateTwistTwo.continuous_map (τ : SeparableClosure K →* SeparableClosure L)).congr
    fun z ↦ (tateTwistTwoCoeffBaseChange_apply ℓ τ z).symm

/-- The coefficient map along `τ` is equivariant along `absoluteGaloisGroupMap τ : G_L → G_K`. -/
theorem tateTwistTwoCoeffBaseChange_smul (g : AbsoluteGaloisGroup L)
    (z : PadicTateTwistTwo ℓ (SeparableClosure K)) :
    tateTwistTwoCoeffBaseChange ℓ τ (absoluteGaloisGroupMap τ g • z) =
      g • tateTwistTwoCoeffBaseChange ℓ τ z := by
  simp only [tateTwistTwoCoeffBaseChange_apply]
  exact PadicTateTwistTwo.map_galois_smul (absoluteGaloisGroupMap_commutes τ g) z

/-- The coefficient map along the identity of `Kˢ` is the identity. -/
@[simp]
theorem tateTwistTwoCoeffBaseChange_id :
    tateTwistTwoCoeffBaseChange ℓ (AlgHom.id K (SeparableClosure K)) = .id _ := by
  have hid : ((AlgHom.id K (SeparableClosure K) : SeparableClosure K →ₐ[K] SeparableClosure K) :
      SeparableClosure K →* SeparableClosure K) = .id _ :=
    MonoidHom.ext fun x ↦ by simp
  refine AddMonoidHom.ext fun z ↦ ?_
  rw [tateTwistTwoCoeffBaseChange_apply, hid, PadicTateTwistTwo.map_id, LinearMap.id_apply,
    AddMonoidHom.id_apply]

/-- Precomposing `τ` with an automorphism `h` of `Kˢ` over `K` precomposes the coefficient map with
the action of `h`. -/
theorem tateTwistTwoCoeffBaseChange_comp (h : AbsoluteGaloisGroup K)
    (z : PadicTateTwistTwo ℓ (SeparableClosure K)) :
    tateTwistTwoCoeffBaseChange ℓ (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K)) z =
      tateTwistTwoCoeffBaseChange ℓ τ (h • z) := by
  induction z using PadicTateTwistTwo.induction_on with
  | tmul x y =>
    have hu (x : PadicTateTwist ℓ (SeparableClosure K)) :
        TateModule.map (unitsCoeffBaseChange
          (τ.comp (h : SeparableClosure K →ₐ[K] SeparableClosure K))) x =
          TateModule.map (unitsCoeffBaseChange τ) (h • x) :=
      TateModule.ext fun n ↦ Subtype.ext <| by simp [unitsCoeffBaseChange_comp]
    simp only [tateTwistTwoCoeffBaseChange_tmul, PadicTateTwistTwo.galois_smul_tmul, hu]
  | add z w hz hw => simp only [smul_add, map_add, hz, hw]

/-- In a tower `K → L → M`, the coefficient map along the composite embedding `Kˢ → Lˢ → Mˢ` is the
composite of the two coefficient maps. -/
theorem tateTwistTwoCoeffBaseChange_compSeparableClosure {M : Type*} [Field M] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M] (τ' : SeparableClosure L →ₐ[L] SeparableClosure M)
    (z : PadicTateTwistTwo ℓ (SeparableClosure K)) :
    tateTwistTwoCoeffBaseChange ℓ (compSeparableClosure τ τ') z =
      tateTwistTwoCoeffBaseChange ℓ τ' (tateTwistTwoCoeffBaseChange ℓ τ z) := by
  simp only [tateTwistTwoCoeffBaseChange_apply, PadicTateTwistTwo.map_map]
  exact congrArg (PadicTateTwistTwo.map · z)
    (MonoidHom.ext fun x ↦ compSeparableClosure_apply τ τ' x)

/-- The coefficient map along `τ` is bijective: `Kˢ` contains the roots of unity of `Lˢ`. -/
theorem tateTwistTwoCoeffBaseChange_bijective :
    Function.Bijective (tateTwistTwoCoeffBaseChange ℓ τ) := by
  rw [funext (tateTwistTwoCoeffBaseChange_apply ℓ τ)]
  exact PadicTateTwistTwo.map_bijective_of_isSepClosed
    (τ : SeparableClosure K →+* SeparableClosure L)

/-- The isomorphism `ℤ_ℓ(2) ≃ ℤ_ℓ(2)` of topological groups along an embedding `τ : Kˢ → Lˢ` of
separable closures over `K`, for any extension `L / K`. -/
def tateTwistTwoCoeffEquiv :
    PadicTateTwistTwo ℓ (SeparableClosure K) ≃ₜ+ PadicTateTwistTwo ℓ (SeparableClosure L) where
  __ := AddEquiv.ofBijective (tateTwistTwoCoeffBaseChange ℓ τ)
    (tateTwistTwoCoeffBaseChange_bijective ℓ τ)
  continuous_toFun := continuous_tateTwistTwoCoeffBaseChange ℓ τ
  continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := (AddEquiv.ofBijective (tateTwistTwoCoeffBaseChange ℓ τ)
      (tateTwistTwoCoeffBaseChange_bijective ℓ τ)).toEquiv)
    (continuous_tateTwistTwoCoeffBaseChange ℓ τ)

@[simp]
theorem tateTwistTwoCoeffEquiv_apply (z : PadicTateTwistTwo ℓ (SeparableClosure K)) :
    tateTwistTwoCoeffEquiv ℓ τ z = tateTwistTwoCoeffBaseChange ℓ τ z :=
  (rfl)

@[simp]
theorem tateTwistTwoCoeffEquiv_symm_tateTwistTwoCoeffBaseChange
    (z : PadicTateTwistTwo ℓ (SeparableClosure K)) :
    (tateTwistTwoCoeffEquiv ℓ τ).symm (tateTwistTwoCoeffBaseChange ℓ τ z) = z :=
  (tateTwistTwoCoeffEquiv ℓ τ).symm_apply_apply z

@[simp]
theorem tateTwistTwoCoeffBaseChange_tateTwistTwoCoeffEquiv_symm
    (z : PadicTateTwistTwo ℓ (SeparableClosure L)) :
    tateTwistTwoCoeffBaseChange ℓ τ ((tateTwistTwoCoeffEquiv ℓ τ).symm z) = z :=
  (tateTwistTwoCoeffEquiv ℓ τ).apply_symm_apply z

/-- The inverse of the coefficient map along `τ` is equivariant along
`absoluteGaloisGroupMap τ : G_L → G_K`. -/
theorem tateTwistTwoCoeffEquiv_symm_smul (g : AbsoluteGaloisGroup L)
    (z : PadicTateTwistTwo ℓ (SeparableClosure L)) :
    (tateTwistTwoCoeffEquiv ℓ τ).symm (g • z) =
      absoluteGaloisGroupMap τ g • (tateTwistTwoCoeffEquiv ℓ τ).symm z := by
  rw [ContinuousAddEquiv.symm_apply_eq, tateTwistTwoCoeffEquiv_apply,
    tateTwistTwoCoeffBaseChange_smul, tateTwistTwoCoeffBaseChange_tateTwistTwoCoeffEquiv_symm]

end Coefficients

/-! ### Change of field -/

variable (ℓ K L) in
/-- **Change of field on `H²(G_K, ℤ_ℓ(2))`**: for an extension `L/K` of fields, the map
`H²(G_K, ℤ_ℓ(2)) → H²(G_L, ℤ_ℓ(2))` induced by an embedding `Kˢ → Lˢ` over `K`. It does not depend
on the embedding (`TauCeti.tateTwistTwoBaseChange_eq_explicitMap2`). -/
def tateTwistTwoBaseChange :
    H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K)) →+
      H2 (AbsoluteGaloisGroup L) (PadicTateTwistTwo ℓ (SeparableClosure L)) :=
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  explicitMap2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))
    (AbsoluteGaloisGroup L) (PadicTateTwistTwo ℓ (SeparableClosure L)) (absoluteGaloisGroupMap τ)
    (tateTwistTwoCoeffBaseChange ℓ τ) (continuous_tateTwistTwoCoeffBaseChange ℓ τ)
    (tateTwistTwoCoeffBaseChange_smul ℓ τ)

/-- **Every embedding of separable closures computes the change of field.** -/
theorem tateTwistTwoBaseChange_eq_explicitMap2
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    tateTwistTwoBaseChange ℓ K L =
      explicitMap2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))
        (AbsoluteGaloisGroup L) (PadicTateTwistTwo ℓ (SeparableClosure L))
        (absoluteGaloisGroupMap τ) (tateTwistTwoCoeffBaseChange ℓ τ)
        (continuous_tateTwistTwoCoeffBaseChange ℓ τ) (tateTwistTwoCoeffBaseChange_smul ℓ τ) :=
  -- by definition `tateTwistTwoBaseChange ℓ K L` is the pullback along `IsSepClosed.lift`
  explicitMap2_absoluteGaloisGroupMap_eq (tateTwistTwoCoeffBaseChange ℓ)
    (continuous_tateTwistTwoCoeffBaseChange ℓ) (tateTwistTwoCoeffBaseChange_smul ℓ)
    (tateTwistTwoCoeffBaseChange_comp ℓ) _ τ

/-- The change of field along the trivial extension `K/K` is the identity. -/
@[simp]
theorem tateTwistTwoBaseChange_self : tateTwistTwoBaseChange ℓ K K = .id _ := by
  rw [tateTwistTwoBaseChange_eq_explicitMap2 (AlgHom.id K _),
    explicitMap2_absoluteGaloisGroupMap_id _ _ (tateTwistTwoCoeffBaseChange_id ℓ)]

/-- **The change of field is compatible with towers** `K → L → M`. -/
@[simp]
theorem tateTwistTwoBaseChange_tateTwistTwoBaseChange (M : Type w) [Field M] [Algebra K M]
    [Algebra L M] [IsScalarTower K L M]
    (x : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))) :
    tateTwistTwoBaseChange ℓ L M (tateTwistTwoBaseChange ℓ K L x) =
      tateTwistTwoBaseChange ℓ K M x := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let τ' : SeparableClosure L →ₐ[L] SeparableClosure M := IsSepClosed.lift
  rw [tateTwistTwoBaseChange_eq_explicitMap2 τ, tateTwistTwoBaseChange_eq_explicitMap2 τ',
    tateTwistTwoBaseChange_eq_explicitMap2 (compSeparableClosure τ τ')]
  exact explicitMap2_explicitMap2_absoluteGaloisGroupMap τ _ _ τ' _ _
    (tateTwistTwoCoeffBaseChange ℓ) (continuous_tateTwistTwoCoeffBaseChange ℓ)
    (tateTwistTwoCoeffBaseChange_smul ℓ) (tateTwistTwoCoeffBaseChange_comp ℓ)
    (tateTwistTwoCoeffBaseChange_compSeparableClosure ℓ τ τ') _ x

/-! ### Compatibility with the adic Tate symbol -/

/-- The change of field maps `(a) ⌣ (b)` over `K` to `(a) ⌣ (b)` over `L`. -/
@[simp]
theorem tateTwistTwoBaseChange_adicKummerCup (hℓ : IsUnit (ℓ : K)) (a b : Kˣ) :
    tateTwistTwoBaseChange ℓ K L (adicKummerCup ℓ K hℓ a b) =
      adicKummerCup ℓ L (by simpa using hℓ.map (algebraMap K L)) (Units.map (algebraMap K L) a)
        (Units.map (algebraMap K L) b) := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  rw [tateTwistTwoBaseChange_eq_explicitMap2 τ, adicKummerCup_def, adicKummerCup_def,
    ← explicitMap1_padicTateTwistKummerMap τ hℓ, ← explicitMap1_padicTateTwistKummerMap τ hℓ]
  exact explicitMap2_explicitCup11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (tateTwistTwoCoeffBaseChange_tmul ℓ τ) _ _

/-- **The adic Tate symbol commutes with change of field.** -/
@[simp]
theorem tateTwistTwoBaseChange_adicTateSymbol (hℓ : IsUnit (ℓ : K)) (x : SymbolGroup K) :
    tateTwistTwoBaseChange ℓ K L (adicTateSymbol ℓ K hℓ x) =
      adicTateSymbol ℓ L (by simpa using hℓ.map (algebraMap K L))
        (SymbolGroup.map (algebraMap K L) x) := by
  induction x using SymbolGroup.induction_on with
  | symbol a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Finite separable extensions -/

section Finite

/-- **Change of field vanishes exactly where restriction does**: for an algebraic extension `L/K`
embedded in `Kˢ` by `σ`, a class of `H²(G_K, ℤ_ℓ(2))` dies in `H²(G_L, ℤ_ℓ(2))` exactly when its
restriction to the subgroup of `G_K` fixing `σ(L)` vanishes. -/
theorem tateTwistTwoBaseChange_eq_zero_iff (σ : L →ₐ[K] SeparableClosure K)
    {x : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))} :
    tateTwistTwoBaseChange ℓ K L x = 0 ↔
      explicitRes2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))
        σ.fieldRange.fixingSubgroup x = 0 := by
  let e := separableClosureAlgEquiv K L σ
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := e
  -- the coefficient map along the isomorphism `e : Kˢ → Lˢ` is an isomorphism
  let f := (PadicTateTwistTwo.mapEquiv (p := ℓ)
    (e : SeparableClosure K ≃* SeparableClosure L)).toAddEquiv
  have hf (z : PadicTateTwistTwo ℓ (SeparableClosure K)) :
      tateTwistTwoCoeffBaseChange ℓ τ z = f z :=
    (tateTwistTwoCoeffBaseChange_apply ℓ τ z).trans <|
      (PadicTateTwistTwo.mapEquiv_apply (e : SeparableClosure K ≃* SeparableClosure L) z).symm
  have hsmul (g : AbsoluteGaloisGroup L) (z : PadicTateTwistTwo ℓ (SeparableClosure K)) :
      f (absoluteGaloisGroupMap τ g • z) = g • f z := by
    rw [← hf, ← hf, tateTwistTwoCoeffBaseChange_smul]
  have hcont : Continuous f := PadicTateTwistTwo.continuous_mapEquiv _
  have hcont' : Continuous (PadicTateTwistTwo.mapEquiv (p := ℓ)
      (e : SeparableClosure K ≃* SeparableClosure L)).symm := by
    rw [PadicTateTwistTwo.mapEquiv_symm]
    exact PadicTateTwistTwo.continuous_mapEquiv _
  rw [tateTwistTwoBaseChange_eq_explicitMap2 τ,
    explicitMap2_congr_of_eq _ _ _ _ _ _ _ (f : _ →+ _) (hq := hcont) (hψ := hsmul) rfl
      (AddMonoidHom.ext hf)]
  exact explicitMap2_eq_zero_iff_explicitRes2_eq_zero
    (absoluteGaloisGroupEquivFixingSubgroup K L σ)
    (absoluteGaloisGroupMap_separableClosureAlgEquiv K L σ) f hcont hcont' hsmul

variable [Algebra.IsSeparable K L]

/-- **A class that dies in a finite separable extension `L/K` is killed by `[L : K]`.** For an
infinite extension the statement is empty, as `Module.finrank K L = 0`. -/
theorem finrank_nsmul_eq_zero_of_tateTwistTwoBaseChange_eq_zero
    {x : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))}
    (hx : tateTwistTwoBaseChange ℓ K L x = 0) : Module.finrank K L • x = 0 := by
  by_cases hfin : FiniteDimensional K L
  swap; · rw [Module.finrank_of_not_finite hfin, zero_nsmul]
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [← galoisSubgroup_index K L σ, galoisSubgroup_toSubgroup,
    ← explicitCor2_comp_res2 _ _ _ (isOpen_fixingSubgroup_fieldRange K L σ),
    (tateTwistTwoBaseChange_eq_zero_iff σ).1 hx, map_zero]

/-- **Change of field is injective on `H²(G_K, ℤ_ℓ(2))`** for a finite separable extension of degree
prime to `ℓ`. Finiteness is part of the hypothesis on `Module.finrank K L`, which is `0` for an
infinite extension. -/
theorem tateTwistTwoBaseChange_injective (h : ¬ ℓ ∣ Module.finrank K L) :
    Function.Injective (tateTwistTwoBaseChange ℓ K L) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hu : IsUnit (Module.finrank K L : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.2 h
  refine hu.smul_left_cancel.1 ?_
  rw [Nat.cast_smul_eq_nsmul, smul_zero, finrank_nsmul_eq_zero_of_tateTwistTwoBaseChange_eq_zero hx]

end Finite

end TauCeti

end
