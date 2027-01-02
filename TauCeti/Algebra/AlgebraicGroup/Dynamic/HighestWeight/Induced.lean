/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Simple
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Minuscule.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Character
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Induced.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.CoweightCocharacter
import TauCeti.Algebra.Coalgebra.Comodule.Induced.BigCell
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative

/-!
# The highest weight of a representation induced from a character

Let `G = Spec H` be an affine group, `π : H → R[X]` the coordinate map of a homomorphism
`D(X) → G`, and `ψ` a cocharacter of `D(X)`, with `l = π.cocharacter ψ` the resulting cocharacter
of `G`. For a character `χ` of a subgroup `B` of `G`, the induced representation `Ind_B^G χ`
consists of the functions `F` on `G` with `F(b g) = χ(b) F(g)`, on which `G` acts by right
translation. It is the subcomodule `GroupLike.leftWeightSubcomodule` of `H`.

* Let `D(X) → G` factor through `B`, and suppose that pullback along `B × U(l) → G` is injective
  on functions (scheme-theoretic dominance). Every nonzero
  subrepresentation of `Ind_B^G χ` has exactly one highest weight, the restriction of `χ` to `D(X)`
  (`BialgHom.isHighestWeight_iff_of_le_leftWeightSubcomodule_of_ne_bot`). Here `Spec R` is connected
  and `H` is flat over `R`.
* In particular, over a field and for `G` smooth and connected, this holds for a character `χ` of
  the opposite dynamic parabolic `P(-l)`, since the big cell `P(-l) × U(l) → G` is dense
  (`BialgHom.isHighestWeight_iff_eq_of_le_oppositeParabolicInduced_of_ne_bot`).
* Over a field, let `G` be smooth and connected, let the scheme-theoretic image of `D(X)` contain
  the centralizer `Z(l)`, and let `χ` be a character of `P(-l)` with restriction `x` to `D(X)`. A
  simple representation has the highest weight `x` exactly when it embeds into `Ind_{P(-l)}^G χ`
  (`BialgHom.isHighestWeight_iff_exists_injective_hom_oppositeParabolicInduced`).

For a split connected reductive group over a field with a split maximal torus `T = D(X)` and a
cocharacter `ψ` that is positive on the positive roots, `P(-l)` is the Borel subgroup `B⁻` and
`U(l)` is the unipotent radical of `B⁺`. If `∇(x) = Ind_{B⁻}^G x` is nonzero, it has a unique
simple subrepresentation (`GroupLike.existsUnique_isAtom_le_leftWeightSubcomodule`), and by the
results here this is the simple representation of highest weight `x`. Under hypotheses on the
centralizer of `ψ`, the root datum and the Weyl group, which hold in this case,
`BialgHom.oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber` in
`TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Existence` proves that `∇(x)` is nonzero
exactly when `x` is dominant.

All weights `y` of `Ind_{P(-l)}^G χ` satisfy `⟨y, ψ'⟩ ≤ ⟨x, ψ'⟩` for each cocharacter `ψ'` which is
nonnegative on the adjoint weights on which `ψ` is nonnegative
(`BialgHom.pairing_le_of_weightSpace_oppositeParabolicInduced_ne_bot`). For the dual Weyl module of
the weight `ν` this bounds the pairings of its weights with a dominant coweight by those of `w₀ ν`
and `ν` (`BialgHom.toLinearMap_le_of_weightSpace_oppositeParabolicInduced_ne_bot`,
`BialgHom.toLinearMap_longestElement_smul_le_of_weightSpace_oppositeParabolicInduced_ne_bot`). If
the module is nonzero, all weights in the Weyl orbit of `ν` occur
(`BialgHom.weightSpace_oppositeParabolicInduced_ne_bot_of_mem_orbit`), and if `ν` is minuscule, all
weights of the module are minuscule
(`BialgHom.isMinuscule_of_weightSpace_oppositeParabolicInduced_ne_bot`).

Over a field, the matrix coefficients of a linear functional `φ` satisfying
`φ (b m) = χ(b) φ(m)` for `b` in `P(-l)` give a morphism into `Ind_{P(-l)}^G χ`. The morphism is
injective when the representation is simple and the functional is nonzero. Suppose the
scheme-theoretic image of `D(X)` contains `Z(l)` and `χ` restricts to `x` on `D(X)`. If all weights
`y ≠ x` of the representation satisfy `⟨y, ψ⟩ < ⟨x, ψ⟩`, then for each nonzero vector `v` of weight
`x` there is such a functional `φ` with `φ v = 1`
(`BialgHom.exists_mem_semiInvariantFunctionals_apply_eq_one_of_forall_pairing_lt`).

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 22.22 and 22.27.

The socle argument adapts `GroupLike.mem_of_le_leftWeightSubcomodule_of_ne_bot` to dynamic
parabolics, using existence of highest weights to find fixed vectors in subrepresentations.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace BialgHom

/-! ### The highest weight of an induced representation -/

section Weight

variable {R H X D : Type*} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [CommRing H]
  [HopfAlgebra R H] [Module.Flat R H] [CommGroup X]
  {π : H →ₐc[R] MonoidAlgebra R X} {ψ : X →* Multiplicative ℤ}
  {x : X} [AddCommMonoid D] [Module R D] [Coalgebra R D] {χ : GroupLike R D} {f : H →ₗc[R] D}
  {r : D →ₗc[R] MonoidAlgebra R X}

/-- **The weight of a highest weight vector in an induced representation.** Let `Spec R` be
connected and `H` flat over `R`. Let `f : H → D` and `r : D → R[X]` be coalgebra maps with
`r ∘ f = π`, and let `χ` be group-like in `D`. Suppose `(f ⊗ q) ∘ Δ` is injective, where `q` is
restriction to `U(l)` for `l = π.cocharacter ψ`. If a highest weight vector of weight `x` lies in
`χ.leftWeightSubcomodule f`, then `r χ` is the basis vector indexed by `x`.

When the maps come from `D(X) → B → G` for a subgroup `B = Spec D`, this says that the weight
of a highest weight vector in `Ind_B^G χ` is the restriction of `χ` to `D(X)`. -/
theorem IsHighestWeightVector.apply_val_eq_single_of_mem_leftWeightSubcomodule
    (hfg : Function.Injective (TensorProduct.map (f : H →ₗ[R] D)
      (Ideal.Quotient.mkₐ R (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul))
    (hr : r.comp f = π.toCoalgHom) {v : H} (hv : π.IsHighestWeightVector ψ x v)
    (hvχ : v ∈ χ.leftWeightSubcomodule f) : r χ.val = MonoidAlgebra.single x 1 := by
  let q := (Bialgebra.Quotient.mkBialgHom (R := R)
    (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toCoalgHom
  have hq : (q : H →ₗ[R] _) =
      (Ideal.Quotient.mkₐ R (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap :=
    Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap _
  -- A function in `Ind_B^G χ` that is fixed by `U(l)` and vanishes at the identity is zero.
  have hε : Coalgebra.counit (R := R) v ≠ 0 := fun h ↦ hv.ne_zero <|
    GroupLike.eq_zero_of_mem_leftWeightSubcomodule_of_counit_eq_zero (g := q) (ψ := 1)
      (by rwa [hq]) hvχ (by rw [hq, GroupLike.val_one]; exact hv.lTensor_coact_eq_tmul_one) h
  -- Up to the value at the identity, both sides are the restriction of `v` to `D(X)`.
  have h := GroupLike.counit_smul_apply_eq_counit_smul_apply_of_mem_leftWeightSubcomodule
    (g := π.toCoalgHom) (s := CoalgHom.id R _) (ψ := MonoidAlgebra.groupLikeOf R X x)
    (hr.trans (CoalgHom.id_comp _).symm) hvχ
    (by rw [MonoidAlgebra.val_groupLikeOf]
        exact DiagonalizableGroup.mem_weightSpace.mp hv.mem_weightSpace)
  rw [MonoidAlgebra.val_groupLikeOf, CoalgHom.id_apply] at h
  obtain ⟨y, hy, _⟩ :=
    (MonoidAlgebra.isGroupLikeElem_iff_eq_single _).mp (χ.isGroupLikeElem_val.map r)
  rw [hy, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', MonoidAlgebra.smul_single',
    mul_one] at h
  rw [hy, MonoidAlgebra.single_left_injective hε h]

/-- **The highest weight of an induced representation.** Let `Spec R` be connected and
`H` flat over `R`. Let `f : H → D` and `r : D → R[X]` be coalgebra maps with `r ∘ f = π`, and let
`χ` be group-like in `D`. Suppose `(f ⊗ q) ∘ Δ` is injective, where `q` is restriction to `U(l)`
for `l = π.cocharacter ψ`. A nonzero subcomodule of `χ.leftWeightSubcomodule f` has highest
weight `x` if and only if `r χ` is the basis vector indexed by `x`.

When the maps come from `D(X) → B → G` for a subgroup `B = Spec D`, injectivity means that
pullback along `B × U(l) → G` is injective on functions. Each nonzero subrepresentation of
`Ind_B^G χ` then has exactly one highest weight, the restriction of `χ` to `D(X)`. -/
theorem isHighestWeight_iff_of_le_leftWeightSubcomodule_of_ne_bot
    (hfg : Function.Injective (TensorProduct.map (f : H →ₗ[R] D)
      (Ideal.Quotient.mkₐ R (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul))
    (hr : r.comp f = π.toCoalgHom) {W : Subcomodule R H H} (hW : W ≤ χ.leftWeightSubcomodule f)
    (hW₀ : W ≠ ⊥) : π.IsHighestWeight ψ W x ↔ r χ.val = MonoidAlgebra.single x 1 := by
  have h {y : X} (hy : π.IsHighestWeight ψ W y) : r χ.val = MonoidAlgebra.single y 1 := by
    obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hy
    have hv₀ : W.subtype v ≠ 0 := (map_ne_zero_iff _ W.subtype_injective).mpr hv.ne_zero
    refine (hv.map W.subtype hv₀).apply_val_eq_single_of_mem_leftWeightSubcomodule hfg hr ?_
    rw [Subcomodule.subtype_apply]
    exact hW v.property
  refine ⟨h, fun hx ↦ ?_⟩
  have : Nontrivial W :=
    Submodule.nontrivial_iff_ne_bot.mpr (Subcomodule.toSubmodule_eq_bot.not.mpr hW₀)
  obtain ⟨y, hy⟩ := exists_isHighestWeight π ψ W
  let : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  rwa [MonoidAlgebra.single_left_injective one_ne_zero (hx.symm.trans (h hy))]

end Weight

/-! ### Representations induced from the opposite parabolic -/

section Parabolic

universe u

section Restriction

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [Module.Flat k H]
  {X : Type*} [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ}
  {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal)}

variable (π ψ χ) in
/-- The representation `Ind_{P(-l)}^G χ` of `G = Spec H` induced from a character `χ` of the
opposite dynamic parabolic `P(-l)`, for the cocharacter `l` given by `ψ`: the functions `F` on `G`
with `F(b g) = χ(b) F(g)` for `b` in `P(-l)`. If `P(-l)` is a Borel subgroup of a reductive group
and `χ` restricts to a dominant weight `x`, this is the dual Weyl module `∇(x)`. -/
noncomputable abbrev oppositeParabolicInduced : Subcomodule k H H :=
  χ.leftWeightSubcomodule (Bialgebra.Quotient.mkBialgHom (R := k)
    (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toCoalgHom

variable {F : π.oppositeParabolicInduced ψ χ}
  (hF :
    (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap.lTensor
      _ (Comodule.coact F) = F ⊗ₜ[k] 1)

include hF

private theorem lTensor_comul_oppositeParabolicInduced :
    ((Bialgebra.Quotient.mkBialgHom (R := k)
      (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toCoalgHom : H →ₗ[k] _).lTensor H
        (Coalgebra.comul (F : H)) = (F : H) ⊗ₜ[k]
          (1 : GroupLike k (H ⧸ (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal)).val := by
  rw [Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap, GroupLike.val_one]
  simpa only [Subcomodule.subtype_apply, Comodule.instSelf_coact] using
    (π.oppositeParabolicInduced ψ χ).subtype.lTensor_coact_apply_eq_tmul hF

/-- On the big cell, a function in the induced representation fixed by the dynamic
unipotent subgroup is `(p, u) ↦ F(1) χ(p)`. -/
theorem map_comul_oppositeParabolicInduced :
    TensorProduct.map
      (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap
      (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap
      (Coalgebra.comul (F : H)) = Coalgebra.counit (R := k) (F : H) • (χ.val ⊗ₜ[k] 1) := by
  rw [← Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap,
    ← Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap]
  exact GroupLike.map_comul_eq_counit_smul_tmul_of_mem_leftWeightSubcomodule
    (ψ := 1) F.property (lTensor_comul_oppositeParabolicInduced hF)

variable (hbig : Function.Injective (TensorProduct.map
      (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap
      (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul))

include hbig

/-- If restriction to the big cell is injective, evaluation at the identity is nonzero on
nonzero functions in the induced representation fixed by the dynamic unipotent subgroup. -/
theorem counit_ne_zero_oppositeParabolicInduced (hF₀ : F ≠ 0) :
    Coalgebra.counit (R := k) (F : H) ≠ 0 := by
  rw [← Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap,
    ← Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap] at hbig
  exact fun he ↦ hF₀ <| Subtype.ext <|
    GroupLike.eq_zero_of_mem_leftWeightSubcomodule_of_counit_eq_zero hbig F.property
      (lTensor_comul_oppositeParabolicInduced hF) he

end Restriction

section Fixed

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {X : Type*} [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ} {x : X}
  {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal)}

private theorem exists_mem_ne_zero_unipotent_fixed
    (W : Subcomodule k H (π.oppositeParabolicInduced ψ χ)) (hW : W ≠ ⊥) :
    ∃ w ∈ W, w ≠ 0 ∧
    (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap.lTensor
      _ (Comodule.coact w) = w ⊗ₜ[k] 1 := by
  have : Nontrivial W :=
    Submodule.nontrivial_iff_ne_bot.mpr (Subcomodule.toSubmodule_eq_bot.not.mpr hW)
  obtain ⟨y, hy⟩ := exists_isHighestWeight π ψ W
  obtain ⟨w, hw⟩ := isHighestWeight_iff.mp hy
  have hw' := isHighestWeightVector_coe_iff.mpr hw
  exact ⟨w, w.property, hw'.ne_zero, hw'.lTensor_coact_eq_tmul_one⟩

variable {F : π.oppositeParabolicInduced ψ χ}
  (hF :
    (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap.lTensor
      _ (Comodule.coact F) = F ⊗ₜ[k] 1)

variable {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] {v : V}
  (hv :
    (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap.lTensor
      V (Comodule.coact v) = v ⊗ₜ[k] 1)

variable (hbig : Function.Injective (TensorProduct.map
      (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap
      (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul))

include hF hbig in
/-- If restriction to the big cell is injective, a nonzero function fixed by the dynamic
unipotent subgroup generates the simple socle of the induced representation. -/
theorem isLeast_cyclic_oppositeParabolicInduced (hF₀ : F ≠ 0) :
    IsLeast {W : Subcomodule k H (π.oppositeParabolicInduced ψ χ) | W ≠ ⊥}
      (Subcomodule.cyclic k H F) := by
  rw [← Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap,
    ← Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap] at hbig
  exact GroupLike.isLeast_cyclic_leftWeightSubcomodule (ψ := 1) hbig
    exists_mem_ne_zero_unipotent_fixed (lTensor_comul_oppositeParabolicInduced hF) hF₀

variable (hgen : Subcomodule.cyclic k H v = ⊤)

include hv hbig hgen in
/-- Every nonzero morphism out of a module generated by a unipotent-fixed vector into
the induced representation has image its simple socle. -/
theorem isLeast_range_oppositeParabolicInduced
    {f : Comodule.Hom k H V (π.oppositeParabolicInduced ψ χ)} (hf : f ≠ 0) :
    IsLeast {W : Subcomodule k H (π.oppositeParabolicInduced ψ χ) | W ≠ ⊥} f.range := by
  rw [← Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap,
    ← Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap] at hbig
  exact GroupLike.isLeast_range_leftWeightSubcomodule (ψ := 1) hbig
    exists_mem_ne_zero_unipotent_fixed hv hgen hf

end Fixed

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Type*} [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ} {x : X}
  {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal)}

/-- **The highest weight of a representation induced from `P(-l)`.** Let `G` be smooth and connected
over a field, and let `χ` be a character of `P(-l)` with restriction `x` to `D(X)`, for the
cocharacter `l` given by `ψ`. A nonzero subrepresentation of `Ind_{P(-l)}^G χ`, for instance
`Ind_{P(-l)}^G χ` itself if it is nonzero, has the highest weight `x` and no other. -/
theorem isHighestWeight_iff_eq_of_le_oppositeParabolicInduced_of_ne_bot
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single x 1)
    {W : Subcomodule k H H} (hW : W ≤ π.oppositeParabolicInduced ψ χ) (hW₀ : W ≠ ⊥)
    {y : X} : π.IsHighestWeight ψ W y ↔ y = x := by
  have hfg := injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ
  rw [← Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap] at hfg
  rw [isHighestWeight_iff_of_le_leftWeightSubcomodule_of_ne_bot hfg
    (r := (Bialgebra.Quotient.liftBialgHom _ π
      (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)).toCoalgHom)
    (by rw [← comp_toCoalgHom, Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom]) hW hW₀]
  exact ⟨fun h ↦ MonoidAlgebra.single_left_injective one_ne_zero (h.symm.trans hχ),
    fun h ↦ h ▸ hχ⟩

/-- **An upper bound for the weights of a representation induced from `P(-l)`.** Let `G` be smooth
and connected over a field, and let `χ` be a character of `P(-l)` with restriction `x` to `D(X)`,
for the cocharacter `l` given by `ψ`. Let `ψ'` be a cocharacter which is nonnegative on all
nontrivial adjoint weights on which `ψ` is nonnegative. Then all weights `y` of `Ind_{P(-l)}^G χ`
satisfy `⟨y, ψ'⟩ ≤ ⟨x, ψ'⟩`. -/
theorem pairing_le_of_weightSpace_oppositeParabolicInduced_ne_bot {X : Type u} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {ψ ψ' : X →* Multiplicative ℤ} {x y : X}
    {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal)}
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single x 1)
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ pairing α ψ → 0 ≤ pairing α ψ')
    (hy : weightSpace (π.oppositeParabolicInduced ψ χ) π.toCoalgHom y ≠ ⊥) :
    pairing y ψ' ≤ pairing x ψ' := by
  have hfg := injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ
  rw [← Bialgebra.Quotient.mkBialgHom_toCoalgHom_toLinearMap] at hfg
  have hm : (((BialgHom.id k _).cocharacter ψ'⁻¹).comp (Bialgebra.Quotient.liftBialgHom _ π
      (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹))).comp
        (Bialgebra.Quotient.mkBialgHom _) = π.cocharacter ψ'⁻¹ := by
    rw [comp_assoc, Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom, cocharacter_id_comp]
  -- The weights of `ψ'⁻¹` are bounded below, since `U(l)` lies in the dynamic parabolic of `ψ'`.
  have htop := weightFiltration_leftWeightSubcomodule_eq_top _ _ hm _ (fun h hh ↦ ?_) hfg
    (χ := χ) (n := pairing x ψ'⁻¹) ?_
  · have := (π.cocharacter ψ'⁻¹).weightFiltration_eq_top_iff.mp htop (pairing y ψ'⁻¹)
      (ne_bot_of_le_ne_bot hy (weightSpace_le_cocharacterWeightSpace_cocharacter π _ ψ'⁻¹ y))
    simpa only [pairing_inv_right, neg_le_neg_iff] using this
  · rw [cocharacter_inv, oppositeCocharacter_oppositeCocharacter] at hh
    exact Ideal.Quotient.eq_zero_iff_mem.mpr <|
      ((parabolicDefiningHopfIdeal_cocharacter_le_iff (H := .of k H) π ψ ψ').mpr hψ).trans
        (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal _) hh
  · rw [comp_apply, hχ, cocharacter_id_single, pairing_def, LaurentPolynomial.T]

/-- **A coordinate along a vector of highest `ψ`-weight is semi-invariant for `P(-l)`.** Over a
field, let the scheme-theoretic image of `D(X)` contain the centralizer `Z(l)` of the cocharacter
`l` given by `ψ`, and let `χ` be a character of `P(-l)` with restriction `x` to `D(X)`. Let `v` be
a nonzero vector of weight `x` in a representation all of whose other weights `y` satisfy `⟨y, ψ⟩
< ⟨x, ψ⟩`. Then there is a linear functional `φ` with `φ v = 1` and `φ (b m) = χ(b) φ(m)` for `b`
in `P(-l)`. -/
theorem exists_mem_semiInvariantFunctionals_apply_eq_one_of_forall_pairing_lt
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single x 1)
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] {v : V}
    (hv : v ∈ weightSpace V π.toCoalgHom x) (hv₀ : v ≠ 0)
    (hlt : ∀ y, y ≠ x → weightSpace V π.toCoalgHom y ≠ ⊥ → pairing y ψ < pairing x ψ) :
    ∃ φ ∈ (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal
      (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap.semiInvariantFunctionals χ.val V, φ v = 1 := by
  obtain ⟨δ, hδ⟩ := exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero hψ
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective χ.val
  have hπ : π h = MonoidAlgebra.single x 1 := by
    rw [← hχ, ← hh, Bialgebra.Quotient.liftBialgHom_mk]
  have hδx : δ (MonoidAlgebra.single x 1) = χ.val := by
    rw [← hπ, ← mk_conjugationCoeff_zero_eq_val _ hh]
    simpa using LinearMap.congr_fun hδ h
  -- The lowest weight of `V` for `-l` is `⟨x, ψ⁻¹⟩`, and its weight space is that of `x`.
  have htop : (π.cocharacter ψ⁻¹).weightFiltration V (pairing x ψ⁻¹) = ⊤ := by
    refine (π.cocharacter ψ⁻¹).weightFiltration_eq_top_iff.mpr fun n hn ↦ ?_
    obtain ⟨y, rfl, hy⟩ : ∃ y, pairing y ψ⁻¹ = n ∧ weightSpace V π.toCoalgHom y ≠ ⊥ := by
      simpa only [cocharacterWeightSpace_cocharacter, ne_eq, iSup_eq_bot, not_forall,
        exists_prop] using hn
    rw [pairing_inv_right, pairing_inv_right, neg_le_neg_iff]
    rcases eq_or_ne y x with rfl | hyx
    · exact le_rfl
    · exact (hlt y hyx hy).le
  have hspace : (π.cocharacter ψ⁻¹).cocharacterWeightSpace V (pairing x ψ⁻¹) ≤
      weightSpace V π.toCoalgHom x := by
    rw [cocharacterWeightSpace_cocharacter]
    refine iSup₂_le fun y hy ↦ ?_
    rw [pairing_inv_right, pairing_inv_right, neg_inj] at hy
    by_cases hyx : y = x
    · exact hyx ▸ le_rfl
    · exact (not_not.mp fun hy₀ ↦ (hlt y hyx hy₀).ne hy).trans_le bot_le
  obtain ⟨e, he⟩ := Module.Projective.exists_dual_eq_one k hv₀
  refine ⟨_, comp_cocharacterWeightProj_mem_semiInvariantFunctionals _
    (fun h hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hh) htop (fun w hw ↦ ?_) e, ?_⟩
  · rw [lTensor_coact_eq_tmul_of_comp_eq hδ (hspace hw), hδx]
  · rw [LinearMap.comp_apply, cocharacterWeightProj_of_mem _
      (π.weightSpace_le_cocharacterWeightSpace_cocharacter V ψ⁻¹ x hv), he]

/-- A vector of strictly highest pairing admits a morphism to the induced representation
of matching character, normalized to take value one at the identity on that vector. -/
theorem exists_hom_oppositeParabolicInduced_of_forall_pairing_lt
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single x 1)
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] {v : V}
    (hv : v ∈ weightSpace V π.toCoalgHom x) (hv₀ : v ≠ 0)
    (hlt : ∀ y, y ≠ x → weightSpace V π.toCoalgHom y ≠ ⊥ → pairing y ψ < pairing x ψ) :
    ∃ f : Comodule.Hom k H V (π.oppositeParabolicInduced ψ χ),
      Coalgebra.counit (R := k) (f v : H) = 1 := by
  obtain ⟨φ, hφ, hφv⟩ := exists_mem_semiInvariantFunctionals_apply_eq_one_of_forall_pairing_lt
    hψ hχ hv hv₀ hlt
  refine ⟨(Comodule.matrixCoefficientHom φ).codRestrict _ (fun m ↦ ?_), ?_⟩
  · rw [Comodule.matrixCoefficientHom_apply]
    refine GroupLike.matrixCoefficient_mem_leftWeightSubcomodule (fun m ↦ ?_) m
    simpa using LinearMap.mem_semiInvariantFunctionals.mp hφ m
  · rw [Comodule.Hom.codRestrict_apply, Comodule.matrixCoefficientHom_apply,
      Comodule.counit_matrixCoefficient, hφv]

/-- **The simple representation of highest weight `x` is the one that embeds into the induced
representation.** Let `G` be smooth and connected over a field, let the scheme-theoretic image of
`D(X)` contain the centralizer `Z(l)` of the cocharacter `l` given by `ψ`, and let `χ` be a
character of `P(-l)` with restriction `x` to `D(X)`. A simple representation of `G` has the
highest weight `x` exactly when there is an injective morphism from it to `Ind_{P(-l)}^G χ`. -/
theorem isHighestWeight_iff_exists_injective_hom_oppositeParabolicInduced
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single x 1)
    {L : Type*} [AddCommGroup L] [Module k L] [Comodule k H L]
    [IsSimpleOrder (Subcomodule k H L)] :
    π.IsHighestWeight ψ L x ↔
      ∃ φ : Comodule.Hom k H L (π.oppositeParabolicInduced ψ χ), Function.Injective φ := by
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hx
    obtain ⟨f, hf⟩ := exists_hom_oppositeParabolicInduced_of_forall_pairing_lt
      hψ hχ hv.mem_weightSpace hv.ne_zero fun y hyx hy ↦ hx.pairing_lt hψ hyx hy
    refine ⟨f, (Comodule.Hom.injective_or_eq_zero f).resolve_right fun h ↦ ?_⟩
    simp [h] at hf
  · rintro ⟨φ, hφ⟩
    have := Comodule.nontrivial_of_isSimpleOrder k H L
    obtain ⟨y, hy⟩ := exists_isHighestWeight π ψ L
    obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hy
    have hφv := hv.map φ ((map_ne_zero_iff φ hφ).mpr hv.ne_zero)
    have hne := Submodule.nontrivial_iff_ne_bot.mp (nontrivial_of_ne _ _ hφv.ne_zero)
    exact (isHighestWeight_iff_eq_of_le_oppositeParabolicInduced_of_ne_bot hχ le_rfl
      (Subcomodule.toSubmodule_eq_bot.not.mp hne)).mp hφv.isHighestWeight ▸ hy

end Parabolic

/-! ### The weights of dual Weyl modules -/

section RootDatum

universe u

open RootPairing

variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup M] {ι N : Type*} [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  {ψ : Multiplicative M →* Multiplicative ℤ} {ν y : M} {μ : N}
  {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal)}

/-- **The highest weight of a dual Weyl module bounds its weights from above.** Let `G` be smooth
and connected over a field, let `D(M) → G` have all nontrivial adjoint weights among the roots of a
root datum with base `b`, and let the cocharacter `ψ` be positive on the simple roots. Let `χ` be a
character of the opposite Borel subgroup `P(-ψ)` with restriction `ν` to `D(M)`. Then all weights
`y` of the representation induced from `χ` satisfy `⟨y, μ⟩ ≤ ⟨ν, μ⟩` for dominant coweights `μ`. -/
theorem toLinearMap_le_of_weightSpace_oppositeParabolicInduced_ne_bot
    (hroot : ∀ α ∈ Derivation.nontrivialAdjointWeights π, ∃ i, α = .ofAdd (P.root i))
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ)
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single (.ofAdd ν) 1)
    (hμ : μ ∈ dominantChamber P.flip b.flip)
    (hy : weightSpace (π.oppositeParabolicInduced ψ χ) π.toCoalgHom (.ofAdd y) ≠ ⊥) :
    P.toLinearMap y μ ≤ P.toLinearMap ν μ := by
  have := pairing_le_of_weightSpace_oppositeParabolicInduced_ne_bot
    (ψ' := P.coweightCocharacter μ) hχ (fun α hα h ↦ ?_) hy
  · simpa using this
  · obtain ⟨i, hi, rfl⟩ := exists_mem_posRoots_eq_ofAdd_root hroot hψ hα h
    simpa using toLinearMap_apply_nonneg_of_mem_posRootCone
      ((mem_dominantChamber_flip_iff P b μ).mp hμ) (root_mem_posRootCone_of_mem_posRoots P b hi)

/-- **The lowest weight of a dual Weyl module bounds its weights from below.** In the situation of
`toLinearMap_le_of_weightSpace_oppositeParabolicInduced_ne_bot`, let moreover `D(M) → G` be a closed
immersion, let the root datum be reduced, and let its simple reflections be induced by elements of
the Weyl group of `D(M)` in `G`. Then all weights `y` of the representation induced from `χ` satisfy
`⟨w₀ ν, μ⟩ ≤ ⟨y, μ⟩` for dominant coweights `μ`, where `w₀` is the longest element. -/
theorem toLinearMap_longestElement_smul_le_of_weightSpace_oppositeParabolicInduced_ne_bot
    [Finite ι] [P.IsReduced]
    (hroot : ∀ α ∈ Derivation.nontrivialAdjointWeights π, ∃ i, α = .ofAdd (P.root i))
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ)
    (hπ : Function.Surjective π)
    (hW : ∀ i ∈ b.support, ∃ σ ∈ weylGroup π hπ, ∀ x : M, σ (.ofAdd x) = .ofAdd (P.reflection i x))
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single (.ofAdd ν) 1)
    (hμ : μ ∈ dominantChamber P.flip b.flip)
    (hy : weightSpace (π.oppositeParabolicInduced ψ χ) π.toCoalgHom (.ofAdd y) ≠ ⊥) :
    P.toLinearMap (longestElement P b • ν) μ ≤ P.toLinearMap y μ := by
  have := b.flip.isReduced
  have := b.flip.flip.isReduced
  let w₀ := longestElement P b
  -- The weight `w₀ y` satisfies the upper bound for the coweight `-w₀ μ`.
  have hy' := (weightSpace_ofAdd_smul_eq_bot_iff π hπ b hW w₀ y).not.mpr hy
  let B : M →ₗ[ℤ] N →ₗ[ℤ] ℤ := -(P.toLinearMap ∘ₗ DistribSMul.toLinearMap ℤ M w₀)
  have := pairing_le_of_weightSpace_oppositeParabolicInduced_ne_bot
    (ψ' := B.coweightCocharacter μ) hχ (fun α hα h ↦ ?_) hy'
  · simpa [B, w₀, smul_smul_longestElement] using this
  · obtain ⟨i, hi, rfl⟩ := exists_mem_posRoots_eq_ofAdd_root hroot hψ hα h
    have hneg := mapsTo_posRoots_negRoots_longestElement P b hi
    rw [← negRoots_flip] at hneg
    simpa [B, w₀, P.weylGroup_apply_root, RootPairing.root'] using
      coroot'_nonpos_of_mem_negRoots P.flip b.flip hμ hneg

/-- **The extremal weights of a dual Weyl module.** Let `G` be smooth and connected over a field,
let `D(M) → G` be a closed immersion, and let the simple reflections of the root datum be induced by
elements of the Weyl group of `D(M)` in `G`. Let `χ` be a character of `P(-ψ)` with restriction `ν`
to `D(M)`. If the representation induced from `χ` is not zero, then all weights in the Weyl orbit of
`ν` occur in it. -/
theorem weightSpace_oppositeParabolicInduced_ne_bot_of_mem_orbit [Finite ι]
    (hπ : Function.Surjective π)
    (hW : ∀ i ∈ b.support, ∃ σ ∈ weylGroup π hπ, ∀ x : M, σ (.ofAdd x) = .ofAdd (P.reflection i x))
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single (.ofAdd ν) 1)
    (hne : π.oppositeParabolicInduced ψ χ ≠ ⊥) (hy : y ∈ MulAction.orbit P.weylGroup ν) :
    weightSpace (π.oppositeParabolicInduced ψ χ) π.toCoalgHom (.ofAdd y) ≠ ⊥ := by
  obtain ⟨w, rfl⟩ := hy
  obtain ⟨v, hv⟩ := isHighestWeight_iff.mp
    ((isHighestWeight_iff_eq_of_le_oppositeParabolicInduced_of_ne_bot hχ le_rfl hne).mpr rfl)
  exact (weightSpace_ofAdd_smul_eq_bot_iff π hπ b hW w ν).not.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨v, hv.mem_weightSpace, hv.ne_zero⟩)

/-- **The weights of the dual Weyl module of a minuscule weight are minuscule.** Let `G` be smooth
and connected over a field, let `D(M) → G` be a closed immersion with all nontrivial adjoint weights
among the roots of a finite root datum with base `b`, let the cocharacter `ψ` be positive on the
simple roots, and let the simple reflections be induced by elements of the Weyl group of `D(M)` in
`G`. Let `χ` be a character of the opposite Borel subgroup `P(-ψ)` with minuscule restriction `ν` to
`D(M)`. Then `|⟨y, α^∨⟩| ≤ 1` for all roots `α` and all weights `y` of the representation induced
from `χ`. -/
theorem isMinuscule_of_weightSpace_oppositeParabolicInduced_ne_bot [Finite ι]
    (hroot : ∀ α ∈ Derivation.nontrivialAdjointWeights π, ∃ i, α = .ofAdd (P.root i))
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ)
    (hπ : Function.Surjective π)
    (hW : ∀ i ∈ b.support, ∃ σ ∈ weylGroup π hπ, ∀ x : M, σ (.ofAdd x) = .ofAdd (P.reflection i x))
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single (.ofAdd ν) 1)
    (hν : P.IsMinuscule ν)
    (hy : weightSpace (π.oppositeParabolicInduced ψ χ) π.toCoalgHom (.ofAdd y) ≠ ⊥) :
    P.IsMinuscule y := by
  have := b.isReduced
  have := b.flip.isReduced
  have key (i : ι) : P.coroot' i y ≤ 1 := by
    -- Move the coroot to the dominant chamber, where the weight `ν` bounds the pairing.
    obtain ⟨w', hw⟩ := P.flip.dominantRepresentative_mem_orbit b.flip (P.coroot i)
    obtain ⟨w, rfl⟩ := (weylGroupFlipEquiv P).surjective w'
    have hw' : weylGroupFlipEquiv P w • P.coroot i =
        P.coroot (P.flip.weylGroupToPerm (weylGroupFlipEquiv P w) i) :=
      P.flip.weylGroup_apply_root (weylGroupFlipEquiv P w) i
    have hc := P.flip.dominantRepresentative_mem_dominantChamber b.flip (P.coroot i)
    rw [← hw] at hc
    have hle := toLinearMap_le_of_weightSpace_oppositeParabolicInduced_ne_bot hroot hψ hχ hc
      ((weightSpace_ofAdd_smul_eq_bot_iff π hπ b hW w y).not.mpr hy)
    beta_reduce at hle
    rw [toLinearMap_smul_weylGroupFlipEquiv_smul, hw'] at hle
    exact hle.trans (abs_le.mp (isMinuscule_iff.mp hν _)).2
  refine isMinuscule_iff.mpr fun i ↦ abs_le.mpr ⟨?_, key i⟩
  -- The lower bound for `α^∨` is the upper bound for `-α^∨`.
  exact neg_le.mp (by simpa using key (P.reflectionPerm i i))

end RootDatum

end BialgHom
