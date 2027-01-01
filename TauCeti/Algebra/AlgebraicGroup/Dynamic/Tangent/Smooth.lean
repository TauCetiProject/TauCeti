/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Center.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Unipotent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Smooth
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth

/-!
# Adjoint weights detect the dynamic subgroups of a smooth connected group

Let `G` be a smooth geometrically connected affine group of finite type over a field `k` of any
characteristic, and let `λ : 𝔾ₘ → G` be a cocharacter, with dynamic parabolic `P(λ)` and dynamic
Levi subgroup `Z(λ)`. This file proves that

* `P(λ) = G` exactly when `λ` has no negative adjoint weights, and
* `Z(λ) = G`, that is, `λ` is central, exactly when `λ` has no nontrivial adjoint weights.

The subgroup `P(λ)` is smooth because `G` is, its Lie algebra is the sum of the nonnegative weight
spaces, and a smooth closed subgroup of a geometrically connected group with the full Lie algebra is
the whole group. The second statement is the case of a cocharacter of the criterion for
homomorphisms from diagonalizable groups in
`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight`, which does not need
`G` to be smooth. No hypothesis on the characteristic or on the field is needed. In characteristic
zero every affine group of finite type is smooth by Cartier's theorem
(`TauCeti.smoothCommHopfAlgProperty_of_charZero`), so there the smoothness hypothesis is
automatic.

When `λ` is the cocharacter of a homomorphism `ψ` through a diagonalizable subgroup `D(X) → G`,
for instance a split maximal torus, the two criteria read: `P(λ) = G` exactly when `⟨χ, ψ⟩ ≥ 0` for
every nontrivial adjoint weight `χ` of `D(X)`, and `Z(λ) = G` exactly when `⟨χ, ψ⟩ = 0` for every
such `χ`.

If instead `⟨χ, ψ⟩ ≠ 0` for every nontrivial adjoint weight `χ`, then `ψ` is called regular, and the
Lie algebra of `Z(λ)` is the zero weight space `𝔤_1` of `D(X)`. Hence `Z(λ)` is the centralizer of
`D(X)`, and it is equal to `D(X)` if `D(X)` is a smooth closed subgroup whose Lie algebra contains
`𝔤_1`. A split torus has a regular cocharacter, and `Z(λ)` contains every central subgroup of `G`,
so a split torus whose Lie algebra contains `𝔤_1` contains every central subgroup of `G`.

## Main declarations

* `BialgHom.parabolicDefiningHopfIdeal_eq_bot_iff_forall_neg_adjointWeightSpace_eq_bot`: `P(λ) = G`
  if and only if `λ` has no negative adjoint weights.
* `BialgHom.leviDefiningHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty`: `Z(λ) = G` if and
  only if `λ` has no nontrivial adjoint weights.
* `BialgHom.parabolicDefiningHopfIdeal_cocharacter_eq_bot_iff` and
  `BialgHom.leviDefiningHopfIdeal_cocharacter_eq_bot_iff`: the same criteria for a cocharacter
  of a diagonalizable subgroup, in terms of the pairing with its adjoint weights.
* `BialgHom.parabolicDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff`: a smooth connected
  subgroup containing the diagonalizable subgroup lies in the dynamic parabolic subgroup of `ψ` if
  and only if `ψ` pairs nonnegatively with its adjoint weights.
* `BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff`: the inclusion between the dynamic
  parabolic subgroups of two cocharacters, in terms of the adjoint weights.
* `BialgHom.le_unipotentDefiningHopfIdeal_cocharacter_of_adjointWeightSpace_le`: a smooth subgroup
  containing the image of `D(X)` contains the dynamic unipotent subgroup of `ψ` if its Lie algebra
  contains the weight spaces that pair positively with `ψ`.
* `BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_unipotentDefiningHopfIdeal_cocharacter`: a
  criterion for the dynamic unipotent subgroup of one cocharacter to lie in the dynamic parabolic
  subgroup of another.
* `BialgHom.le_parabolicDefiningHopfIdeal_cocharacter_of_adjointWeightSpace_le`: a smooth subgroup
  containing the diagonalizable subgroup contains the dynamic parabolic subgroup of `ψ` if its Lie
  algebra contains the weight spaces on which `ψ` is nonnegative.
* `BialgHom.leviDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff`: a connected closed subgroup
  lies in the centralizer of a cocharacter `ψ` if and only if `ψ` kills its adjoint weights.
* `BialgHom.leviDefiningHopfIdeal_cocharacter_le_iff`: the inclusion between the centralizers of two
  cocharacters, in terms of the adjoint weights that they kill.
* `BialgHom.parabolicDefiningHopfIdeal_cocharacter_prod_eq` and
  `BialgHom.leviDefiningHopfIdeal_cocharacter_prod_eq`: if the cocharacters in a nonempty finite
  family of cocharacters of one diagonalizable group `D(X)` with a homomorphism `D(X) → G` all have
  the same dynamic parabolic subgroup of `G` (and the same centralizer), then so has their product.
* `BialgHom.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal`: for regular `ψ`, `Z(λ)` is
  the centralizer of `D(X)`.
* `BialgHom.leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective`: for regular `ψ`, `Z(λ) = D(X)` if
  the Lie algebra of `D(X)` contains the zero weight space.
* `TauCeti.SplitMaximalTorus.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_mem`: the
  case of a split maximal torus.
* `BialgHom.kerOfSurjective_le_of_isCentral`: a split torus whose Lie algebra contains the zero
  weight space contains every central subgroup.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u w

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-! ### The dynamic Levi subgroup -/

/-- **A cocharacter of a geometrically connected affine group of finite type over a field
is central exactly when it acts trivially on the Lie algebra**: its dynamic Levi subgroup is the
whole group if and only if it has no nontrivial adjoint weights. The field and its characteristic
are arbitrary, and the group need not be smooth. -/
theorem leviDefiningHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (l : H →ₐc[k] LaurentPolynomial k) :
    leviDefiningHopfIdeal l = ⊥ ↔ Derivation.nontrivialAdjointWeights
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l) = ∅ := by
  have := hH.connectedSpace
  rw [leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty]

/-- A cocharacter `ψ` of a diagonalizable subgroup `D(X)` of a geometrically connected
affine group of finite type over a field is central exactly when `ψ` pairs to zero with every
nontrivial adjoint weight of `D(X)`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_bot_iff {X : Type w} [CommGroup X]
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) (π : H →ₐc[k] MonoidAlgebra k X)
    (ψ : X →* Multiplicative ℤ) :
    leviDefiningHopfIdeal (π.cocharacter ψ) = ⊥ ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ = 0 := by
  rw [leviDefiningHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty hH,
    Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h χ hχ ↦ by_contra fun hne ↦ ?_, fun h α hα ↦ ?_⟩
  · refine h (Multiplicative.ofAdd (DiagonalizableGroup.pairing χ ψ))
      (Derivation.mem_nontrivialAdjointWeights.mpr ⟨by simpa using hne, fun hbot ↦ ?_⟩)
    exact (π.adjointWeightSpace_cocharacter_eq_bot_iff ψ hne).mp hbot χ hχ rfl
  · obtain ⟨hα₁, hα₂⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
    have hn : α.toAdd ≠ 0 := fun h0 ↦ hα₁ (by rw [← ofAdd_toAdd α, h0, ofAdd_zero])
    exact hα₂ ((π.adjointWeightSpace_cocharacter_eq_bot_iff ψ hn).mpr
      fun χ hχ hpair ↦ hn (hpair ▸ h χ hχ))

/-- **A connected subgroup centralizes a cocharacter exactly when the cocharacter kills its adjoint
weights.** Let `N = Spec (H ⧸ I)` be a geometrically connected closed subgroup of an affine group
`G = Spec H` of finite type over a field, and let `π` present a homomorphism `D(X) → N`. Then `N`
lies in the centralizer in `G` of the cocharacter of `ψ` exactly when `⟨χ, ψ⟩ = 0` for every
nontrivial weight `χ` of `D(X)` on the Lie algebra of `N`. -/
theorem leviDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff {X : Type w} [CommGroup X]
    (I : HopfIdeal k H)
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H.obj I))
    (π : H ⧸ I.toIdeal →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ) :
    leviDefiningHopfIdeal
        ((π.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal)).cocharacter ψ) ≤ I ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ = 0 := by
  have hsurj := Bialgebra.Quotient.mkBialgHom_surjective (R := k) I.toIdeal
  rw [← leviDefiningHopfIdeal_cocharacter_eq_bot_iff
    (H := FiniteTypeCommHopfAlgCat.quotient H I) hI π ψ,
    leviDefiningHopfIdeal_eq_map_of_surjective _ hsurj, cocharacter_comp]
  exact (HopfIdeal.map_eq_bot_iff_le_ker _ _ hsurj).trans
    (by rw [HopfIdeal.kerOfSurjective_mkBialgHom]) |>.symm

/-! ### The dynamic unipotent subgroup -/

/-- **A smooth subgroup contains a dynamic unipotent subgroup as soon as its Lie algebra does.** Let
`I` cut out a smooth closed subgroup `Q` of an affine group `G` of finite type over a field of any
characteristic, let `D(X) → Q` be a homomorphism and let `ψ` be a cocharacter of `D(X)`. If
`Lie Q` contains the weight spaces of `D(X)` on `Lie G` for all characters `χ` with `⟨χ, ψ⟩ > 0`,
then `Q` contains the dynamic unipotent subgroup of `ψ`. Neither `G` nor `Q` has to be connected,
and `G` need not be smooth. -/
theorem le_unipotentDefiningHopfIdeal_cocharacter_of_adjointWeightSpace_le
    {X : Type w} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {I : HopfIdeal k H}
    [Algebra.Smooth k (H ⧸ I.toIdeal)]
    (hI : I.toIdeal ≤ RingHom.ker (π : H →ₐ[k] MonoidAlgebra k X).toRingHom)
    {ψ : X →* Multiplicative ℤ}
    (h : ∀ χ, 0 < DiagonalizableGroup.pairing χ ψ →
      (Derivation.adjointWeightSpace π χ).map
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤
          (I.lieSubalgebra (B := k)).toSubmodule) :
    I ≤ (π.cocharacter ψ).unipotentDefiningHopfIdeal := by
  have hker : I.toIdeal ≤ RingHom.ker (π.cocharacter ψ).toAlgHom.toRingHom := fun x hx ↦ by
    rw [← cocharacter_id_comp]
    exact (congrArg ((BialgHom.id k (MonoidAlgebra k X)).cocharacter ψ) (hI hx)).trans (map_zero _)
  -- `I ∩ U(ψ)` is the dynamic unipotent subgroup of `ψ` in `I`, so it is smooth.
  have : Algebra.Smooth k (H ⧸ ((π.cocharacter ψ).unipotentDefiningHopfIdeal ⊔ I).toIdeal) := by
    rw [sup_comm]
    exact (smoothCommHopfAlgProperty_iff _).mp <|
      smoothCommHopfAlgProperty_quotient_sup_unipotentDefiningHopfIdeal hker <|
        (smoothCommHopfAlgProperty_iff _).mpr inferInstance
  refine HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected_of_smooth
    (K := _root_.CommHopfAlgCat.of k H)
    (geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal _) ?_
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
    lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule]
  simpa only [Submodule.map_iSup, iSup_le_iff] using h

/-- **A dynamic unipotent subgroup inside a dynamic parabolic subgroup.** Let `ψ` and `ψ'` be
cocharacters of a diagonalizable group `D(X)` with a homomorphism `D(X) → G`, for an affine group
`G` of finite type over a field, and suppose that the dynamic parabolic subgroup of `ψ'` is smooth,
as it is for smooth `G`. If `⟨χ, ψ'⟩ ≥ 0` for every nontrivial adjoint weight `χ` with
`⟨χ, ψ⟩ > 0`, then the dynamic unipotent subgroup of `ψ` lies in the dynamic parabolic subgroup of
`ψ'`. -/
theorem parabolicDefiningHopfIdeal_cocharacter_le_unipotentDefiningHopfIdeal_cocharacter
    {X : Type w} [CommGroup X] (π : H →ₐc[k] MonoidAlgebra k X) {ψ ψ' : X →* Multiplicative ℤ}
    [Algebra.Smooth k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ')).toIdeal)]
    (h : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 < DiagonalizableGroup.pairing χ ψ →
      0 ≤ DiagonalizableGroup.pairing χ ψ') :
    parabolicDefiningHopfIdeal (π.cocharacter ψ') ≤
      (π.cocharacter ψ).unipotentDefiningHopfIdeal := by
  refine le_unipotentDefiningHopfIdeal_cocharacter_of_adjointWeightSpace_le
    (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ') fun χ hχ ↦ ?_
  refine (Submodule.map_mono ?_).trans
    (lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule π ψ').ge
  by_cases hbot : Derivation.adjointWeightSpace π χ = ⊥
  · exact hbot ▸ bot_le
  · have hχ1 : χ ≠ 1 := by rintro rfl; simp at hχ
    exact le_iSup₂_of_le χ (h χ (Derivation.mem_nontrivialAdjointWeights.mpr ⟨hχ1, hbot⟩) hχ) le_rfl

/-! ### The dynamic parabolic subgroup -/

variable [Algebra.Smooth k H]

/-- **The dynamic parabolic of a cocharacter of a smooth geometrically connected affine group of
finite type over a field is the whole group exactly when the cocharacter has no negative adjoint
weights.** The field and its characteristic are arbitrary. -/
theorem parabolicDefiningHopfIdeal_eq_bot_iff_forall_neg_adjointWeightSpace_eq_bot
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (l : H →ₐc[k] LaurentPolynomial k) :
    parabolicDefiningHopfIdeal l = ⊥ ↔ ∀ n : ℤ, n < 0 →
      Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n) = ⊥ := by
  rw [← lieSubalgebra_parabolicDefiningHopfIdeal_eq_top_iff]
  exact ⟨fun h ↦ by rw [h, HopfIdeal.lieSubalgebra_bot],
    HopfIdeal.eq_bot_of_lieSubalgebra_eq_top hH _⟩

variable {X : Type w} [CommGroup X]

/-- The dynamic parabolic of a cocharacter `ψ` of a diagonalizable subgroup `D(X)` of a smooth
geometrically connected affine group of finite type over a field is the whole group exactly when
`ψ` pairs nonnegatively with every nontrivial adjoint weight of `D(X)`. -/
theorem parabolicDefiningHopfIdeal_cocharacter_eq_bot_iff
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) (π : H →ₐc[k] MonoidAlgebra k X)
    (ψ : X →* Multiplicative ℤ) :
    parabolicDefiningHopfIdeal (π.cocharacter ψ) = ⊥ ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ DiagonalizableGroup.pairing χ ψ := by
  rw [parabolicDefiningHopfIdeal_eq_bot_iff_forall_neg_adjointWeightSpace_eq_bot hH]
  refine ⟨fun h χ hχ ↦ not_lt.mp fun hlt ↦ ?_, fun h n hn ↦ ?_⟩
  · exact (π.adjointWeightSpace_cocharacter_eq_bot_iff ψ hlt.ne).mp (h _ hlt) χ hχ rfl
  · exact (π.adjointWeightSpace_cocharacter_eq_bot_iff ψ hn.ne).mpr
      fun χ hχ hpair ↦ (hpair ▸ h χ hχ).not_gt hn

omit [Algebra.Smooth k H] in
/-- **A smooth connected subgroup lies in a dynamic parabolic subgroup exactly when the cocharacter
pairs nonnegatively with its adjoint weights.** Let `B = Spec (H ⧸ I)` be a smooth geometrically
connected closed subgroup of an affine group `G = Spec H` of finite type over a field, and let `π`
present a homomorphism `D(X) → B`. Then `B` lies in the dynamic parabolic subgroup of `G` for a
cocharacter `ψ` of `D(X)` exactly when `⟨χ, ψ⟩ ≥ 0` for every nontrivial weight `χ` of `D(X)` on
the Lie algebra of `B`. No smoothness or connectedness of `G` is needed. -/
theorem parabolicDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff (I : HopfIdeal k H)
    [Algebra.Smooth k (H ⧸ I.toIdeal)]
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H.obj I))
    (π : H ⧸ I.toIdeal →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ) :
    parabolicDefiningHopfIdeal
        ((π.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal)).cocharacter ψ) ≤ I ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ DiagonalizableGroup.pairing χ ψ := by
  have hsurj := Bialgebra.Quotient.mkBialgHom_surjective (R := k) I.toIdeal
  rw [← parabolicDefiningHopfIdeal_cocharacter_eq_bot_iff
    (H := FiniteTypeCommHopfAlgCat.quotient H I) hI π ψ,
    parabolicDefiningHopfIdeal_eq_map_of_surjective _ hsurj, cocharacter_comp]
  exact (HopfIdeal.map_eq_bot_iff_le_ker _ _ hsurj).trans
    (by rw [HopfIdeal.kerOfSurjective_mkBialgHom]) |>.symm

/-- **Inclusion of dynamic parabolic subgroups.** Let `ψ` and `ψ'` be cocharacters of a
diagonalizable group `D(X)` with a homomorphism `D(X) → G`, for a smooth connected affine group `G`
over a field. The dynamic parabolic subgroup of `ψ` lies in that of `ψ'` exactly when `⟨χ, ψ'⟩ ≥ 0`
for every nontrivial adjoint weight `χ` with `⟨χ, ψ⟩ ≥ 0`, that is, for every nontrivial weight of
`D(X)` on the Lie algebra of the dynamic parabolic subgroup of `ψ`. -/
theorem parabolicDefiningHopfIdeal_cocharacter_le_iff {X : Type u} [CommGroup X]
    [ConnectedSpace (PrimeSpectrum H)] (π : H →ₐc[k] MonoidAlgebra k X)
    (ψ ψ' : X →* Multiplicative ℤ) :
    parabolicDefiningHopfIdeal (π.cocharacter ψ') ≤ parabolicDefiningHopfIdeal (π.cocharacter ψ) ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ DiagonalizableGroup.pairing χ ψ →
        0 ≤ DiagonalizableGroup.pairing χ ψ' := by
  set I := parabolicDefiningHopfIdeal (π.cocharacter ψ)
  let πI := Bialgebra.Quotient.liftBialgHom I.toIdeal π
    (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ)
  have h := parabolicDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff I
    (π.cocharacter ψ).geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
    πI ψ'
  rw [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] at h
  rw [h]
  simp_rw [πI, I, π.mem_nontrivialAdjointWeights_liftBialgHom_parabolicDefiningHopfIdeal_iff ψ,
    and_imp]

/-- **A smooth subgroup contains a dynamic parabolic subgroup as soon as its Lie algebra does.** Let
`I` cut out a smooth closed subgroup `Q` of a smooth connected affine group `G` over a field of any
characteristic, let `D(X) → Q` be a homomorphism and let `ψ` be a cocharacter of `D(X)`. If `Lie Q`
contains the weight spaces of `D(X)` on `Lie G` for all characters `χ` with `⟨χ, ψ⟩ ≥ 0`, then `Q`
contains the dynamic parabolic subgroup of `ψ`. The subgroup `Q` need not be connected. -/
theorem le_parabolicDefiningHopfIdeal_cocharacter_of_adjointWeightSpace_le
    [ConnectedSpace (PrimeSpectrum H)] {π : H →ₐc[k] MonoidAlgebra k X}
    {I : HopfIdeal k H} [Algebra.Smooth k (H ⧸ I.toIdeal)]
    (hI : I.toIdeal ≤ RingHom.ker (π : H →ₐ[k] MonoidAlgebra k X).toRingHom)
    {ψ : X →* Multiplicative ℤ}
    (h : ∀ χ, 0 ≤ DiagonalizableGroup.pairing χ ψ →
      (Derivation.adjointWeightSpace π χ).map
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤
          (I.lieSubalgebra (B := k)).toSubmodule) :
    I ≤ parabolicDefiningHopfIdeal (π.cocharacter ψ) := by
  let f := CommHopfAlgCat.mkQuotient H.obj I
  have hf : Function.Surjective f.hom := CommHopfAlgCat.mkQuotient_surjective H.obj I
  have hfI : f.hom = Bialgebra.Quotient.mkBialgHom I.toIdeal := CommHopfAlgCat.hom_mkQuotient ..
  let πI := Bialgebra.Quotient.liftBialgHom I.toIdeal π hI
  have hπ : πI.comp f.hom = π := hfI ▸ Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..
  -- `I ∩ P(ψ)` is the dynamic parabolic subgroup of `ψ` in `I`, so it is smooth.
  have hsup : (parabolicDefiningHopfIdeal (πI.cocharacter ψ)).comapOfSurjective f.hom hf =
      parabolicDefiningHopfIdeal (π.cocharacter ψ) ⊔ I := by
    rw [comapOfSurjective_parabolicDefiningHopfIdeal, cocharacter_comp, hπ]
    simp only [hfI, HopfIdeal.kerOfSurjective_mkBialgHom]
  have : Algebra.Smooth k
      (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ) ⊔ I).toIdeal) := by
    rw [← hsup]
    exact (f.smooth_quotient_comapOfSurjective_iff hf _).mpr
      (smooth_quotient_parabolicDefiningHopfIdeal _)
  refine HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected_of_smooth
    (K := _root_.CommHopfAlgCat.of k H) (π.cocharacter ψ
      |>.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal) ?_
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
    lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter_toSubmodule]
  simpa only [Submodule.map_iSup, iSup_le_iff] using h

/-! ### Centralizers of cocharacters of a diagonalizable subgroup -/

section Centralizer

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **The inclusion between the centralizers of two cocharacters of a diagonalizable subgroup.** Let
`ψ` and `ψ'` be cocharacters of a diagonalizable group `D(X)` with a homomorphism `D(X) → G`, for a
smooth connected affine group `G` over a field. The centralizer of the cocharacter of `ψ` is
contained in that of `ψ'` exactly when `ψ'` kills every nontrivial adjoint weight killed by `ψ`.
Hopf ideals reverse inclusions of closed subgroups. -/
theorem leviDefiningHopfIdeal_cocharacter_le_iff {X : Type u} [CommGroup X]
    (π : H →ₐc[k] MonoidAlgebra k X) (ψ ψ' : X →* Multiplicative ℤ) :
    leviDefiningHopfIdeal (π.cocharacter ψ') ≤ leviDefiningHopfIdeal (π.cocharacter ψ) ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ = 0 →
        DiagonalizableGroup.pairing χ ψ' = 0 := by
  refine ⟨fun hle χ hχ hψ ↦ by_contra fun hψ' ↦ ?_, fun h ↦ ?_⟩
  · -- The weight space of `χ` lies in the sum of the weight spaces on which `ψ'` vanishes.
    have hle := LieSubalgebra.toSubmodule_le_toSubmodule _ _ |>.mpr
      (HopfIdeal.lieSubalgebra_antitone (B := k) hle)
    rw [lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule,
      lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule,
      Submodule.map_le_map_iff_of_injective (LinearEquiv.injective _)] at hle
    classical
    have hdisj := (Derivation.isInternal_adjointWeightSpace π).submodule_iSupIndep.disjoint_biSup
      (y := {χ | DiagonalizableGroup.pairing χ ψ' = 0}) hψ'
    exact (Derivation.mem_nontrivialAdjointWeights.mp hχ).2
      (hdisj.eq_bot_of_le ((le_iSup₂_of_le χ hψ le_rfl).trans hle))
  · -- The centralizer `Z(ψ)` lies in `Z(φ)` exactly when `φ` is central in `Z(ψ)`.
    set I := leviDefiningHopfIdeal (π.cocharacter ψ)
    let πI := Bialgebra.Quotient.liftBialgHom I.toIdeal π
      (π.leviDefiningHopfIdeal_cocharacter_le_ker ψ)
    have hπ : πI.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal) = π :=
      Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
    have key := leviDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff (H := .of k H) I
      (geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _) πI
    have hsub := nontrivialAdjointWeights_subset_comp_of_injOn
      (Bialgebra.Quotient.mkBialgHom I.toIdeal) πI
      fun _ _ ↦ (dualCotangentMap_injective_of_surjective _
        (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal)).injOn
    rw [hπ] at hsub key
    exact (key ψ').mpr fun χ hχ ↦ h χ (hsub hχ) ((key ψ).mp le_rfl χ hχ)

/-- **The centralizer of a regular cocharacter is the centralizer of the diagonalizable group**, for
a smooth connected affine group over a field: if `⟨χ, ψ⟩ ≠ 0` for every nontrivial adjoint weight
`χ` of `D(X)`, then the centralizer of the cocharacter of `ψ` is the centralizer of `D(X)`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal {X : Type u} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ 0) :
    leviDefiningHopfIdeal (π.cocharacter ψ) = centralizerHopfIdeal π := by
  -- The centralizer of `D(X)` is smooth, that of the cocharacter is connected, and both have the
  -- trivial weight space as Lie algebra.
  have hZ : Algebra.Smooth k (H ⧸ (centralizerHopfIdeal π).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp <|
      smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal
        (H := FiniteTypeCommHopfAlgCat.of k H) π
  have hLie := (lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule_of_pairing_ne_zero π
    hψ).trans (lieSubalgebra_centralizerHopfIdeal_toSubmodule π).symm
  refine HopfIdeal.eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected
    (K := _root_.CommHopfAlgCat.of k H)
    (geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _) ?_
    (LieSubalgebra.toSubmodule_le_toSubmodule _ _ |>.mp hLie.le)
  rw [leviDefiningHopfIdeal_eq_centralizerHopfIdeal, toMultiplicativeBialgEquiv_comp_cocharacter]
  exact centralizerHopfIdeal_comp_le _ _

/-- **The centralizer of a regular cocharacter of a diagonalizable subgroup.** Let `D(X)` be a
smooth closed subgroup of a smooth connected affine group over a field, and suppose that the zero
weight space of `D(X)` on the Lie algebra is contained in the Lie algebra of `D(X)`. If
`⟨χ, ψ⟩ ≠ 0` for every nontrivial adjoint weight `χ` of `D(X)`, then the centralizer of the
cocharacter of `ψ` is `D(X)`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective {X : Type u} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π)
    [Algebra.Smooth k (H ⧸ (HopfIdeal.kerOfSurjective π hπ).toIdeal)]
    (h₁ : ∀ x ∈ Derivation.adjointWeightSpace π 1, Derivation.cotangentLinearEquiv (B := k) x ∈
      (HopfIdeal.kerOfSurjective π hπ).lieSubalgebra (B := k))
    {ψ : X →* Multiplicative ℤ}
    (hψ : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≠ 0) :
    leviDefiningHopfIdeal (π.cocharacter ψ) = HopfIdeal.kerOfSurjective π hπ := by
  refine HopfIdeal.eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected
    (K := _root_.CommHopfAlgCat.of k H)
    (π.cocharacter ψ).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
    (fun x hx ↦ (HopfIdeal.mem_kerOfSurjective π hπ).mpr <| mem_ker_toAlgHom_toRingHom.mp <|
      π.leviDefiningHopfIdeal_cocharacter_le_ker ψ (HopfIdeal.mem_toIdeal.mpr hx)) ?_
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
    lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule_of_pairing_ne_zero π hψ,
    Submodule.map_le_iff_le_comap]
  exact h₁

/-- **A split torus containing its infinitesimal centralizer contains every central subgroup.** Let
`T` be a split torus in a smooth connected affine group over a field. If the zero weight space of
`T` on the Lie algebra is contained in the Lie algebra of `T`, then `T` contains every central
closed subgroup, so the Hopf ideal of `T` is contained in that of the central subgroup. -/
theorem kerOfSurjective_le_of_isCentral {σ : Type u}
    {π : H →ₐc[k] MonoidAlgebra k (Multiplicative (σ →₀ ℤ))} (hπ : Function.Surjective π)
    (h₁ : ∀ x ∈ Derivation.adjointWeightSpace π 1, Derivation.cotangentLinearEquiv (B := k) x ∈
      (HopfIdeal.kerOfSurjective π hπ).lieSubalgebra (B := k))
    {I : HopfIdeal k H} (hI : I.IsCentral) : HopfIdeal.kerOfSurjective π hπ ≤ I := by
  -- The torus is a closed subgroup of a group of finite type, so its character group is
  -- finitely generated.
  have : Algebra.FiniteType k (MonoidAlgebra k (Multiplicative (σ →₀ ℤ))) :=
    .of_surjective (π : H →ₐ[k] _) hπ
  have : AddGroup.FG (σ →₀ ℤ) :=
    isMulFG_multiplicative_iff.mp (MonoidAlgebra.fg_of_finiteType (R := k))
  have : Algebra.Smooth k (H ⧸ (HopfIdeal.kerOfSurjective π hπ).toIdeal) :=
    .of_equiv (HopfIdeal.kerLiftBialgEquiv π hπ).toAlgEquiv.symm
  obtain ⟨ψ, hψ⟩ := π.exists_forall_nontrivialAdjointWeights_pairing_ne_zero
  rw [← leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective hπ h₁ hψ,
    leviDefiningHopfIdeal_eq_centralizerHopfIdeal]
  -- The centralizer of a homomorphism contains the centre, which contains every central subgroup.
  have h := centralizerHopfIdeal_comp_le (BialgHom.id k H)
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp (π.cocharacter ψ))
  rw [BialgHom.comp_id,
    ← _root_.CommHopfAlgCat.centerDefiningIdeal_eq_centralizerHopfIdeal (.of k H)] at h
  exact h.trans ((CommHopfAlgCat.centerDefiningIdeal_le_iff (.of k H) I).mpr hI)

end Centralizer

/-! ### Products of cocharacters with the same dynamic parabolic subgroup -/

section Prod

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}
  {ι : Type*} {s : Finset ι} {ψ : ι → X →* Multiplicative ℤ} {I : HopfIdeal k H}

/-- If the cocharacters `ψ i` have the same dynamic parabolic subgroup, then their pairings with a
nontrivial adjoint weight are all nonnegative or all negative. -/
private theorem forall_pairing_nonneg_or_forall_pairing_neg
    (h : ∀ i ∈ s, parabolicDefiningHopfIdeal (π.cocharacter (ψ i)) = I) {χ : X}
    (hχ : χ ∈ Derivation.nontrivialAdjointWeights π) :
    (∀ i ∈ s, 0 ≤ DiagonalizableGroup.pairing χ (ψ i)) ∨
      ∀ i ∈ s, DiagonalizableGroup.pairing χ (ψ i) < 0 := by
  by_contra! ⟨⟨i, hi, hneg⟩, j, hj, hpos⟩
  exact hneg.not_ge ((parabolicDefiningHopfIdeal_cocharacter_le_iff π (ψ j) (ψ i)).mp
    ((h i hi).trans (h j hj).symm).le χ hχ hpos)

/-- **The dynamic parabolic subgroup of a product of cocharacters.** Let `ψ i`, for `i` in a
nonempty finite set, be cocharacters of a diagonalizable group `D(X)` with a homomorphism
`D(X) → G`, for a smooth connected affine group `G` over a field. If they all have the same dynamic
parabolic subgroup, then this is also the dynamic parabolic subgroup of their product. -/
theorem parabolicDefiningHopfIdeal_cocharacter_prod_eq (hs : s.Nonempty)
    (h : ∀ i ∈ s, parabolicDefiningHopfIdeal (π.cocharacter (ψ i)) = I) :
    parabolicDefiningHopfIdeal (π.cocharacter (∏ i ∈ s, ψ i)) = I := by
  obtain ⟨i, hi⟩ := hs
  have key (χ) (hχ : χ ∈ Derivation.nontrivialAdjointWeights π) :
      0 ≤ DiagonalizableGroup.pairing χ (∏ i ∈ s, ψ i) ↔
        0 ≤ DiagonalizableGroup.pairing χ (ψ i) := by
    rw [DiagonalizableGroup.pairing_prod_right]
    obtain hsign | hsign := forall_pairing_nonneg_or_forall_pairing_neg h hχ
    · exact iff_of_true (Finset.sum_nonneg hsign) (hsign i hi)
    · exact iff_of_false (Finset.sum_neg hsign ⟨i, hi⟩).not_ge (hsign i hi).not_ge
  rw [← h i hi]
  exact le_antisymm
    ((parabolicDefiningHopfIdeal_cocharacter_le_iff ..).mpr fun χ hχ ↦ (key χ hχ).mpr)
    ((parabolicDefiningHopfIdeal_cocharacter_le_iff ..).mpr fun χ hχ ↦ (key χ hχ).mp)

/-- **The centralizer of a product of cocharacters.** Let `ψ i`, for `i` in a nonempty finite set,
be cocharacters of a diagonalizable group `D(X)` with a homomorphism `D(X) → G`, for a smooth
connected affine group `G` over a field. If they all have the same dynamic parabolic subgroup and
the same centralizer, then this is also the centralizer of their product. Equality of the
centralizers does not suffice: the product of a cocharacter and its inverse is trivial. -/
theorem leviDefiningHopfIdeal_cocharacter_prod_eq (hs : s.Nonempty)
    (h : ∀ i ∈ s, parabolicDefiningHopfIdeal (π.cocharacter (ψ i)) = I) {M : HopfIdeal k H}
    (hM : ∀ i ∈ s, leviDefiningHopfIdeal (π.cocharacter (ψ i)) = M) :
    leviDefiningHopfIdeal (π.cocharacter (∏ i ∈ s, ψ i)) = M := by
  obtain ⟨i, hi⟩ := hs
  rw [← hM i hi]
  refine le_antisymm ?_ ?_ <;> rw [leviDefiningHopfIdeal_cocharacter_le_iff] <;>
    intro χ hχ h0
  · rw [DiagonalizableGroup.pairing_prod_right]
    exact Finset.sum_eq_zero fun j hj ↦ (leviDefiningHopfIdeal_cocharacter_le_iff π (ψ i) (ψ j)).mp
      ((hM j hj).trans (hM i hi).symm).le χ hχ h0
  · -- All the pairings `⟨χ, ψ j⟩` have the same sign, so their sum vanishes only if they do.
    rw [DiagonalizableGroup.pairing_prod_right] at h0
    obtain hsign | hsign := forall_pairing_nonneg_or_forall_pairing_neg h hχ
    · exact (Finset.sum_eq_zero_iff_of_nonneg hsign).mp h0 i hi
    · exact absurd h0 (Finset.sum_neg hsign ⟨i, hi⟩).ne

end Prod

end BialgHom

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {r : ℕ}

/-- **The centralizer of a regular cocharacter is the maximal torus**, if the zero weight space of
the torus on the Lie algebra is the Lie algebra of the torus. This holds for a torus with root
groups (`TauCeti.SplitMaximalTorus.RootGroups.mem_adjointWeightSpace_one_iff`) and for reductive
groups in characteristic zero (`TauCeti.SplitMaximalTorus.mem_adjointWeightSpace_one_iff`). -/
theorem leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_mem
    (T : SplitMaximalTorus k H r)
    (h₁ : ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1,
      Derivation.cotangentLinearEquiv (B := k) x ∈ T.definingIdeal.lieSubalgebra (B := k))
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
      DiagonalizableGroup.pairing α ψ ≠ 0) :
    leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal := by
  have : Algebra.Smooth k (H ⧸ (HopfIdeal.kerOfSurjective _ T.surjective).toIdeal) := by
    rw [← T.definingIdeal_eq_kerOfSurjective]
    exact (smoothCommHopfAlgProperty_iff _).mp (T.splitTorus_quotient.torus k _).smooth
  rw [T.definingIdeal_eq_kerOfSurjective] at h₁ ⊢
  exact BialgHom.leviDefiningHopfIdeal_cocharacter_eq_kerOfSurjective T.surjective h₁ hψ

end TauCeti.SplitMaximalTorus
