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
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Character
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.Coalgebra.Comodule.Induced.BigCell
import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.LinearAlgebra.RootSystem.Indivisible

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
  (`BialgHom.isHighestWeight_iff_eq_of_le_leftWeightSubcomodule_parabolic_of_ne_bot`).
* Over a field, let `G` be smooth and connected, let the scheme-theoretic image of `D(X)` contain
  the centralizer `Z(l)`, and let `χ` be a character of `P(-l)` with restriction `x` to `D(X)`. A
  simple representation has the highest weight `x` exactly when it embeds into `Ind_{P(-l)}^G χ`
  (`BialgHom.isHighestWeight_iff_exists_injective_hom_leftWeightSubcomodule`).

For a split connected reductive group over a field with a split maximal torus `T = D(X)` and a
cocharacter `ψ` that is positive on the positive roots, `P(-l)` is the Borel subgroup `B⁻` and
`U(l)` is the unipotent radical of `B⁺`. If `∇(x) = Ind_{B⁻}^G x` is nonzero, it has a unique
simple subrepresentation (`GroupLike.existsUnique_isAtom_le_leftWeightSubcomodule`), and by the
results here this is the simple representation of highest weight `x`. This file does not decide
for which `x` the representation `∇(x)` is nonzero.

All weights `y` of `Ind_{P(-l)}^G χ` satisfy `⟨y, ψ'⟩ ≤ ⟨x, ψ'⟩` for each cocharacter `ψ'` which is
nonnegative on the adjoint weights on which `ψ` is nonnegative
(`BialgHom.pairing_le_of_weightSpace_oppositeParabolicInduced_ne_bot`). For the dual Weyl module of
the weight `ν` this bounds the pairings of its weights with a dominant coweight by those of `w₀ ν`
and `ν` (`BialgHom.toLinearMap_le_of_weightSpace_oppositeParabolicInduced_ne_bot`,
`BialgHom.toLinearMap_longestElement_smul_le_of_weightSpace_oppositeParabolicInduced_ne_bot`).

Over a field, the matrix coefficients of a linear functional `φ` satisfying
`φ (b m) = χ(b) φ(m)` for `b` in `P(-l)` give a morphism into `Ind_{P(-l)}^G χ`. The morphism is
injective when the representation is simple and the functional is nonzero. Suppose the
scheme-theoretic image of `D(X)` contains `Z(l)` and `χ` restricts to `x` on `D(X)`. If all weights
`y ≠ x` of the representation satisfy `⟨y, ψ⟩ < ⟨x, ψ⟩`, then for each nonzero vector `v` of weight
`x` there is such a functional `φ` with `φ v = 1`
(`BialgHom.exists_mem_semiInvariantFunctionals_apply_eq_one_of_forall_pairing_lt`).

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 22.22 and 22.27.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace BialgHom

/-- The projection to the quotient by a Hopf ideal, as a map of coalgebras, is the quotient map. -/
private theorem coe_mkBialgHom_toCoalgHom {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (I : HopfIdeal R H) :
    ((Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal).toCoalgHom : H →ₗ[R] _) =
      (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap :=
  CommHopfAlgCat.mkQuotient_toLinearMap (_root_.CommHopfAlgCat.of R H) _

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
    coe_mkBialgHom_toCoalgHom _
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

section WeightBound

variable {R H X D : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X} {ψ ψ' : X →* Multiplicative ℤ} {x y : X}
  [AddCommMonoid D] [Module R D] [Coalgebra R D] {χ : GroupLike R D} {f : H →ₗc[R] D}
  {r : D →ₗc[R] MonoidAlgebra R X}

/-- **The conjugation weight of a weight vector in an induced representation.** Let `f : H → D` and
`r : D → R[X]` be coalgebra maps with `r ∘ f = π`, and let `χ` be group-like in `D` with image `x`.
A function `v` in `χ.leftWeightSubcomodule f` satisfies `v(t g) = x(t) v(g)` for `t` in `D(X)`. If
`v` also has weight `y`, that is `v(g t) = y(t) v(g)`, then the cocharacter of `ψ'` acts on `v`
through conjugation with the weight `⟨x, ψ'⟩ - ⟨y, ψ'⟩`. -/
theorem conjugationCoeff_of_mem_leftWeightSubcomodule_of_mem_weightSpace
    (hr : r.comp f = π.toCoalgHom) (hx : r χ.val = MonoidAlgebra.single x 1) {v : H}
    (hv : v ∈ χ.leftWeightSubcomodule f) (hvy : v ∈ weightSpace H π.toCoalgHom y) :
    conjugationCoeff (π.cocharacter ψ') (pairing x ψ' - pairing y ψ') v = v := by
  have h := conjugationCoeff_matrixCoefficient_of_mem_cocharacterWeightSpace (π.cocharacter ψ')
    (Coalgebra.counit (R := R) (A := H))
    (weightSpace_le_cocharacterWeightSpace_cocharacter π H ψ' y hvy) (pairing x ψ' - pairing y ψ')
  rw [add_sub_cancel, Comodule.matrixCoefficient_counit_self] at h
  -- The coefficient of `T ^ ⟨x, ψ'⟩` in the restriction to the cocharacter, as a functional.
  let c : MonoidAlgebra R X →ₗ[R] R := LaurentPolynomial.lcoeff R (pairing x ψ') ∘ₗ
    ((BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ' : MonoidAlgebra R X →ₗ[R] _)
  have hc : c (r χ.val) = 1 := by
    simp [c, hx, pairing_def]
  have hproj : Coalgebra.counit (R := R) (A := H) ∘ₗ
      (π.cocharacter ψ').cocharacterWeightProj H (pairing x ψ') =
        c ∘ₗ (r : D →ₗ[R] _) ∘ₗ (f : H →ₗ[R] D) := by
    have key (g : H →ₗ[R] R) (t : TensorProduct R H H) :
        Coalgebra.counit (R := R) (LinearMap.tensorComponent g t) =
          g (TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H t)) := by
      induction t with
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a b => simp [mul_comm]
    ext w
    have hw : r (f w) = π w := congr($hr w)
    have hl : (BialgHom.id R (MonoidAlgebra R X)).cocharacter ψ' (π w) = π.cocharacter ψ' w := by
      rw [← cocharacter_id_comp π, comp_apply]
    simp [cocharacterWeightProj_apply, key, hw, c, hl]
  rw [h, Comodule.matrixCoefficient_def, hproj]
  have hv' := GroupLike.mem_leftWeightSubcomodule.mp hv
  rw [← LinearMap.rTensor_def, ← LinearMap.comp_assoc, LinearMap.rTensor_comp_apply,
    Comodule.instSelf_coact, hv']
  simp [hc]

/-- **An upper bound for the weights of an induced representation.** Let `f : H → D` and
`r : D → R[X]` be coalgebra maps with `r ∘ f = π`, and let `χ` be group-like in `D` with image `x`.
Suppose that `(f ⊗ q) ∘ Δ` is injective, where `q` is restriction to `U(l)` for
`l = π.cocharacter ψ`. If `U(l)` lies in the dynamic parabolic subgroup of `ψ'`, then all weights
`y` of `χ.leftWeightSubcomodule f` satisfy `⟨y, ψ'⟩ ≤ ⟨x, ψ'⟩`.

Otherwise a vector of weight `y` has negative weight for conjugation by `ψ'`. Hence it vanishes on
the dynamic parabolic subgroup of `ψ'`, in particular on `U(l)`, and so it is zero. -/
theorem pairing_le_of_weightSpace_leftWeightSubcomodule_ne_bot
    (hfg : Function.Injective (TensorProduct.map (f : H →ₗ[R] D)
      (Ideal.Quotient.mkₐ R (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul))
    (hr : r.comp f = π.toCoalgHom) (hx : r χ.val = MonoidAlgebra.single x 1)
    (hψ : parabolicDefiningHopfIdeal (π.cocharacter ψ') ≤
      unipotentDefiningHopfIdeal (π.cocharacter ψ))
    (hy : weightSpace (χ.leftWeightSubcomodule f) π.toCoalgHom y ≠ ⊥) :
    pairing y ψ' ≤ pairing x ψ' := by
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp hy
  by_contra! hlt
  refine hv₀ (Subtype.ext (hfg ?_))
  have h := conjugationCoeff_of_mem_leftWeightSubcomodule_of_mem_weightSpace (ψ' := ψ') hr hx
    v.property (by simpa only [Subcomodule.subtype_apply] using
      map_mem_weightSpace π.toCoalgHom (χ.leftWeightSubcomodule f).subtype hv)
  have hvU : (v : H) ∈ (unipotentDefiningHopfIdeal (π.cocharacter ψ)).toIdeal := by
    rw [← h]
    refine hψ ?_
    rw [mem_parabolicDefiningHopfIdeal, conjugationCoeff_apply]
    exact Ideal.subset_span ⟨_, _, sub_neg.mpr hlt, rfl⟩
  have hv' := GroupLike.mem_leftWeightSubcomodule.mp v.property
  rw [LinearMap.comp_apply, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hv',
    LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hvU]
  simp

end WeightBound

/-! ### Representations induced from the opposite parabolic -/

section Parabolic

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Type*} [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ} {x : X}
  {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal)}

variable (π ψ χ) in
/-- The representation `Ind_{P(-l)}^G χ` of `G = Spec H` induced from a character `χ` of the
opposite dynamic parabolic `P(-l)`, for the cocharacter `l` given by `ψ`: the functions `F` on `G`
with `F(b g) = χ(b) F(g)` for `b` in `P(-l)`. If `P(-l)` is a Borel subgroup of a reductive group
and `χ` restricts to a dominant weight `x`, this is the dual Weyl module `∇(x)`. -/
noncomputable abbrev oppositeParabolicInduced : Subcomodule k H H :=
  χ.leftWeightSubcomodule (Bialgebra.Quotient.mkBialgHom (R := k)
    (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toCoalgHom

/-- **The highest weight of a representation induced from `P(-l)`.** Let `G` be smooth and connected
over a field, and let `χ` be a character of `P(-l)` with restriction `x` to `D(X)`, for the
cocharacter `l` given by `ψ`. A nonzero subrepresentation of `Ind_{P(-l)}^G χ`, for instance
`Ind_{P(-l)}^G χ` itself if it is nonzero, has the highest weight `x` and no other. -/
theorem isHighestWeight_iff_eq_of_le_leftWeightSubcomodule_parabolic_of_ne_bot
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single x 1)
    {W : Subcomodule k H H} (hW : W ≤ π.oppositeParabolicInduced ψ χ) (hW₀ : W ≠ ⊥)
    {y : X} : π.IsHighestWeight ψ W y ↔ y = x := by
  have hfg := injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ
  rw [← coe_mkBialgHom_toCoalgHom] at hfg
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
  rw [← coe_mkBialgHom_toCoalgHom] at hfg
  exact pairing_le_of_weightSpace_leftWeightSubcomodule_ne_bot hfg
    (r := (Bialgebra.Quotient.liftBialgHom _ π
      (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)).toCoalgHom)
    (by rw [← comp_toCoalgHom, Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom]) hχ
    (((parabolicDefiningHopfIdeal_cocharacter_le_iff (H := .of k H) π ψ ψ').mpr hψ).trans
      (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal _)) hy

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

/-- **The simple representation of highest weight `x` is the one that embeds into the induced
representation.** Let `G` be smooth and connected over a field, let the scheme-theoretic image of
`D(X)` contain the centralizer `Z(l)` of the cocharacter `l` given by `ψ`, and let `χ` be a
character of `P(-l)` with restriction `x` to `D(X)`. A simple representation of `G` has the
highest weight `x` exactly when there is an injective morphism from it to `Ind_{P(-l)}^G χ`. -/
theorem isHighestWeight_iff_exists_injective_hom_leftWeightSubcomodule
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
    obtain ⟨φ, hφ, hφv⟩ := exists_mem_semiInvariantFunctionals_apply_eq_one_of_forall_pairing_lt
      hψ hχ hv.mem_weightSpace hv.ne_zero fun y hyx hy ↦ hx.pairing_lt hψ hyx hy
    have hc : Comodule.matrixCoefficientHom (C := H) φ ≠ 0 := fun h ↦ zero_ne_one (α := k) <| by
      rw [← hφv, ← φ.counit_comp_matrixCoefficientHom (C := H), h]
      simp
    refine ⟨(Comodule.matrixCoefficientHom φ).codRestrict _ fun m ↦ ?_, fun m m' h ↦
      (Comodule.Hom.injective_or_eq_zero _).resolve_right hc ?_⟩
    · rw [Comodule.matrixCoefficientHom_apply]
      refine GroupLike.matrixCoefficient_mem_leftWeightSubcomodule (fun m ↦ ?_) m
      simpa using LinearMap.mem_semiInvariantFunctionals.mp hφ m
    · simpa using congrArg Subtype.val h
  · rintro ⟨φ, hφ⟩
    have := Comodule.nontrivial_of_isSimpleOrder k H L
    obtain ⟨y, hy⟩ := exists_isHighestWeight π ψ L
    obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hy
    have hφv := hv.map φ ((map_ne_zero_iff φ hφ).mpr hv.ne_zero)
    have hne := Submodule.nontrivial_iff_ne_bot.mp (nontrivial_of_ne _ _ hφv.ne_zero)
    exact (isHighestWeight_iff_eq_of_le_leftWeightSubcomodule_parabolic_of_ne_bot hχ le_rfl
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

omit [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- If `ψ` is positive on the simple roots and nonnegative on a root, then this root is positive. -/
private theorem mem_posRoots_of_pairing_nonneg
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) {i : ι}
    (hi : 0 ≤ pairing (.ofAdd (P.root i)) ψ) : i ∈ posRoots P b := by
  by_contra h
  have h' := (reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b i).mpr
    ((not_mem_posRoots_iff_mem_negRoots P b i).mp h)
  let f : M →+ ℤ := AddMonoidHom.toMultiplicative.symm ψ
  have hf (x : M) : f x = pairing (.ofAdd x) ψ := (pairing_def _ _).symm
  have := P.map_lt_map_of_rootLE_of_ne b f (fun j hj ↦ hf _ ▸ hψ j hj)
    ((P.rootLE_zero_left_iff b _).mpr (root_mem_posRootCone_of_mem_posRoots P b h'))
    (P.ne_zero _).symm
  rw [map_zero, P.root_reflectionPerm_self, map_neg, hf] at this
  lia

/-- **The highest weight of a dual Weyl module bounds its weights from above.** Let `G` be smooth
and connected over a field, let `D(M) → G` have all nontrivial adjoint weights among the roots of a
root datum with base `b`, and let the cocharacter `ψ` be positive on the simple roots. Let `χ` be a
character of the opposite Borel subgroup `P(-ψ)` with restriction `ν` to `D(M)`. Then all weights
`y` of the representation induced from `χ` satisfy `⟨y, μ⟩ ≤ ⟨ν, μ⟩` for dominant coweights `μ`. -/
theorem toLinearMap_le_of_weightSpace_oppositeParabolicInduced_ne_bot [Finite ι]
    (hroot : ∀ α ∈ Derivation.nontrivialAdjointWeights π, ∃ i, α = .ofAdd (P.root i))
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ)
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single (.ofAdd ν) 1)
    (hμ : μ ∈ dominantChamber P.flip b.flip)
    (hy : weightSpace (π.oppositeParabolicInduced ψ χ) π.toCoalgHom (.ofAdd y) ≠ ⊥) :
    P.toLinearMap y μ ≤ P.toLinearMap ν μ := by
  have := b.isReduced
  have := b.flip.isReduced
  have := b.flip.flip.isReduced
  have := pairing_le_of_weightSpace_oppositeParabolicInduced_ne_bot
    (ψ' := P.toLinearMap.coweightCocharacter μ) hχ (fun α hα h ↦ ?_) hy
  · simpa using this
  · obtain ⟨i, rfl⟩ := hroot α hα
    simpa using coroot'_nonneg_of_mem_posRoots P.flip b.flip hμ
      ((posRoots_flip P b).symm ▸ mem_posRoots_of_pairing_nonneg hψ h)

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
  obtain ⟨σ, hσ, hσx⟩ := exists_mem_weylGroup_forall_ofAdd_smul π hπ b hW w₀
  have hy' := (weightSpace_apply_eq_bot_iff_of_mem_weylGroup π hπ hσ _).not.mpr hy
  rw [hσx] at hy'
  let B : M →ₗ[ℤ] N →ₗ[ℤ] ℤ := -(P.toLinearMap ∘ₗ DistribSMul.toLinearMap ℤ M w₀)
  have := pairing_le_of_weightSpace_oppositeParabolicInduced_ne_bot
    (ψ' := B.coweightCocharacter μ) hχ (fun α hα h ↦ ?_) hy'
  · simpa [B, w₀, smul_smul_longestElement] using this
  · obtain ⟨i, rfl⟩ := hroot α hα
    have hneg := mapsTo_posRoots_negRoots_longestElement P b (mem_posRoots_of_pairing_nonneg hψ h)
    rw [← negRoots_flip] at hneg
    simpa [B, w₀, P.weylGroup_apply_root] using coroot'_nonpos_of_mem_negRoots P.flip b.flip hμ hneg

end RootDatum

end BialgHom
