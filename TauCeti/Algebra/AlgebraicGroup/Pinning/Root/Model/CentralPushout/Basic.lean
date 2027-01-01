/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.ShortExact
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.RestrictTwoWeylVector
public import TauCeti.LinearAlgebra.RootSystem.CentralExtension
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.FiberProduct
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.OfReflections
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The root datum of `(G' × 𝔾ₘ) / μ₂`

Let `P` be a root datum on lattices `X` and `Y`, with a base, and let `G'` be a reductive group over
a field of characteristic zero with a root model over the dual root datum `P.flip`, so that `X` is
the cocharacter lattice of its split maximal torus `T`. Let `μ ∈ X` be such that the restriction of
the cocharacter `μ` to `μ₂` is central in `G'`, and put
```text
E = (G' × 𝔾ₘ) / μ₂.
```
Let `dᵢ` be integers with `2 dᵢ = ⟨μ, αᵢ∨⟩` for each coroot `αᵢ∨` of `P`. They exist, because the
character `αᵢ∨` is trivial on the image of `μ₂`. This file proves that `E` is a reductive group
whose root datum is dual to the extension `RootPairing.extendCoroot` of `P` by a central rank-one
torus, with roots `(αᵢ, 0)` and coroots `(αᵢ∨, dᵢ)` in `X × ℤ` and `Y × ℤ`.

For the sum `μ = 2ρ` of the positive roots of `P`, this is the group that defines the C-group of
Buzzard and Gee.

The character `(y, j)` of the torus `(T × 𝔾ₘ) / μ₂` of `E` restricts to the character
`(y, 2 j - ⟨μ, y⟩)` of `T × 𝔾ₘ`. So `(0, 1)` is the character `[(t, z)] ↦ z²`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.pushoutTorus`: the split maximal torus of `E`.
* `TauCeti.SplitMaximalTorus.RootModel.pushoutBorel`: the Borel subgroup of `E`.
* `TauCeti.SplitMaximalTorus.RootModel.pushoutRootModel`: **the root model of `E`** over the dual of
  the extension of `P`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.pushoutCharacterHom_apply`: the restriction of characters
  from `(T × 𝔾ₘ) / μ₂` to `T × 𝔾ₘ`.
* `TauCeti.SplitMaximalTorus.RootModel.pushoutTorusMap_comp_toDiagonalizable`: the homomorphism
  `[(g, z)] ↦ z²` from `E` to `𝔾ₘ` is the character `(0, 1)`.
* `TauCeti.SplitMaximalTorus.RootModel.adjointWeightSpace_pushoutTorusMap`: the root spaces of `E`
  are the images of those of `G'`.
* `TauCeti.SplitMaximalTorus.RootModel.range_extendCoroot_coroot_eq`: the roots of `E`.
* `TauCeti.SplitMaximalTorus.RootModel.exists_conjugatesBy_extendCoroot_coreflection`: the
  reflections of `E` are conjugations by rational points.
* `TauCeti.SplitMaximalTorus.RootModel.reductive_pushout` and
  `TauCeti.SplitMaximalTorus.RootModel.isBorel_pushoutBorel`: `E` is reductive, with the given Borel
  subgroup.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, Proposition 5.3.1, Proposition 5.3.3 and their proofs.
-/

public section

noncomputable section

open CategoryTheory WithConv RootPairing TauCeti.DiagonalizableGroup
open TauCeti.RootsOfUnityGroup hiding pointsMulEquiv

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (N : T.RootModel B b.flip) {μ : X} {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}
  (hμ : (N.cocharacter μ).restrictToRootsOfUnityGroup 2 = ε)
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))

/-- **The character lattice `Y × ℤ` of the torus of `E`** in coordinates. The first `r` coordinates
are those of the torus of `G'`, and the last one is the factor `ℤ`. -/
def extendCharacterEquiv : (Y × ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin (r + 1)) →₀ ℤ) :=
  ((N.characterEquiv.prodCongr (Finsupp.uniqueLinearEquiv ℤ ℤ ()).symm).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp ℤ).symm).trans
      (Finsupp.domLCongr ((Equiv.ulift.sumCongr finOneEquiv.symm).trans
        (finSumFinEquiv.trans Equiv.ulift.symm)))

variable (μ) in
/-- The restriction of a character of the torus of `E` to `T × 𝔾ₘ`. It sends `(y, j)` to
`(y, 2 j - ⟨μ, y⟩)`. -/
def pushoutCharacterHom : Multiplicative (ULift.{u} (Fin (r + 1)) →₀ ℤ) →*
    Multiplicative (ULift.{u} (Fin r) →₀ ℤ) × Multiplicative ℤ :=
  ((N.characterEquiv.toLinearMap ∘ₗ .fst ℤ Y ℤ) ∘ₗ
    N.extendCharacterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative.prod
  (((2 : ℤ) • LinearMap.snd ℤ Y ℤ - P.toLinearMap μ ∘ₗ .fst ℤ Y ℤ) ∘ₗ
    N.extendCharacterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative

/-- The restriction of `(y, j)` to `T × 𝔾ₘ` is `(y, 2 j - ⟨μ, y⟩)`. -/
theorem pushoutCharacterHom_apply (x : Y × ℤ) :
    N.pushoutCharacterHom μ (.ofAdd (N.extendCharacterEquiv x)) =
      (.ofAdd (N.characterEquiv x.1), .ofAdd (2 * x.2 - P.toLinearMap μ x.1)) := by
  simp [pushoutCharacterHom]

/-- A character of the torus of `E` is determined by its restriction to `T × 𝔾ₘ`. -/
theorem pushoutCharacterHom_injective : Function.Injective (N.pushoutCharacterHom μ) := by
  rw [injective_iff_map_eq_one]
  intro n hn
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective n
  obtain ⟨⟨x, j⟩, rfl⟩ := N.extendCharacterEquiv.surjective n
  rw [pushoutCharacterHom_apply, Prod.mk_eq_one, ofAdd_eq_one, ofAdd_eq_one,
    LinearEquiv.map_eq_zero_iff] at hn
  obtain ⟨rfl, hj⟩ := hn
  obtain rfl : j = 0 := by simpa using hj
  exact congrArg _ (map_zero _)

variable (μ) in
/-- The restriction of a character of `T` to `μ₂`, along the cocharacter `μ`. -/
private def restrictCharacter :
    Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative (ZMod 2) :=
  (toMultiplicativeZMod 2).comp (N.cocharacterEquiv μ).toAddMonoidHom.toMultiplicative

private theorem restrictCharacter_apply (x : Y) :
    N.restrictCharacter μ (.ofAdd (N.characterEquiv x)) =
      toMultiplicativeZMod 2 (.ofAdd (P.toLinearMap μ x)) := by
  simp [restrictCharacter]

include hμ in
private theorem mapDomainBialgHom_restrictCharacter_comp :
    (MonoidAlgebra.mapDomainBialgHom k (N.restrictCharacter μ)).comp T.coordinateMap.hom = ε := by
  rw [← hμ, BialgHom.restrictToRootsOfUnityGroup_def, N.cocharacter_def,
    BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter, restrictCharacter,
    MonoidAlgebra.mapDomainBialgHom_comp, BialgHom.comp_assoc]

private theorem mem_range_pushoutCharacterHom
    (z : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) × Multiplicative ℤ)
    (hz : N.restrictCharacter μ z.1 = toMultiplicativeZMod 2 z.2) :
    z ∈ (N.pushoutCharacterHom μ).range := by
  obtain ⟨x, m⟩ := z
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective m
  obtain ⟨x, rfl⟩ := N.characterEquiv.surjective x
  rw [restrictCharacter_apply, toMultiplicativeZMod_ofAdd, toMultiplicativeZMod_ofAdd,
    Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_eq_intCast_iff_dvd_sub] at hz
  obtain ⟨j, hj⟩ := hz
  refine ⟨.ofAdd (N.extendCharacterEquiv (x, j + P.toLinearMap μ x)), ?_⟩
  rw [pushoutCharacterHom_apply]
  congr 2
  push_cast at hj
  linarith

private theorem restrictCharacter_pushoutCharacterHom
    (n : Multiplicative (ULift.{u} (Fin (r + 1)) →₀ ℤ)) :
    N.restrictCharacter μ (N.pushoutCharacterHom μ n).1 =
      toMultiplicativeZMod 2 (N.pushoutCharacterHom μ n).2 := by
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective n
  obtain ⟨x, rfl⟩ := N.extendCharacterEquiv.surjective n
  rw [pushoutCharacterHom_apply, restrictCharacter_apply, toMultiplicativeZMod_ofAdd,
    toMultiplicativeZMod_ofAdd, Multiplicative.ofAdd.injective.eq_iff,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨x.2 - P.toLinearMap μ x.1, by push_cast; ring⟩

/-- **The homomorphism from the torus with character lattice `Y × ℤ` to `E = (G' × 𝔾ₘ) / μ₂`.** Its
image is the image of `T × 𝔾ₘ`. -/
def pushoutTorusMap :
    centralPushout hε (toMultiplicativeZMod_surjective 2) →ₐc[k]
      MonoidAlgebra k (Multiplicative (ULift.{u} (Fin (r + 1)) →₀ ℤ)) :=
  CentralPushout.ofFiberProduct hε (toMultiplicativeZMod_surjective 2) T.coordinateMap.hom
    (N.mapDomainBialgHom_restrictCharacter_comp hμ) N.pushoutCharacterHom_injective
    N.mem_range_pushoutCharacterHom

/-- The torus with character lattice `Y × ℤ` is a closed subgroup of `E`. -/
theorem pushoutTorusMap_surjective : Function.Surjective (N.pushoutTorusMap hμ hε) :=
  CentralPushout.ofFiberProduct_surjective hε _ T.coordinateMap.hom _ _ _ T.surjective
    N.restrictCharacter_pushoutCharacterHom

/-- On points, the homomorphism from the torus sends the image of `(s, t)`, for `s` in `T` and `t`
in `𝔾ₘ`, to the class of `(s, t)`. -/
theorem mapDomain_pushoutTorusMap {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) × Multiplicative ℤ →* Aˣ) :
    BialgHom.mapDomain (N.pushoutTorusMap hμ hε)
        (pointsMulEquiv.symm (χ.comp (N.pushoutCharacterHom μ))) =
      CentralPushout.mk hε (toMultiplicativeZMod_surjective 2)
        (BialgHom.mapDomain T.coordinateMap.hom (pointsMulEquiv.symm (χ.comp (.inl _ _))),
          χ.comp (.inr _ _)) :=
  CentralPushout.mapDomain_ofFiberProduct ..

/-- **The character `d` of `E`.** The homomorphism `E → 𝔾ₘ`, `[(g, z)] ↦ z²`, restricts to the
character `(0, 1)` of the torus. -/
theorem pushoutTorusMap_comp_toDiagonalizable :
    (N.pushoutTorusMap hμ hε).comp (CentralPushout.toDiagonalizable hε
        (toMultiplicativeZMod_surjective 2) (toMultiplicativeZMod_comp_powMonoidHom 2)) =
      MonoidAlgebra.mapDomainBialgHom k
        (N.extendCharacterEquiv.toLinearMap ∘ₗ .inr ℤ Y ℤ).toAddMonoidHom.toMultiplicative :=
  CentralPushout.ofFiberProduct_comp_toDiagonalizable hε _ _ _ _ _ _ (MonoidHom.ext fun n ↦
    (N.pushoutCharacterHom_apply (0, n.toAdd)).trans <|
      Prod.ext (by simp) (Multiplicative.toAdd.injective (by simp)))

omit [Algebra.FiniteType k H] in
/-- Over an algebraically closed field, every point of `E` is the class of a pair. -/
private theorem exists_mk_eq {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K]
    (q : WithConv (centralPushout hε (toMultiplicativeZMod_surjective 2) →ₐ[k] K)) :
    ∃ x, CentralPushout.mk hε (toMultiplicativeZMod_surjective 2) x = q := by
  -- Every homomorphism `ℤ → Kˣ` is a square, because `K` contains square roots.
  have hsq (ψ : Multiplicative ℤ →* Kˣ) : ∃ χ : Multiplicative ℤ →* Kˣ,
      ψ = χ.comp (powMonoidHom 2) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ψ (.ofAdd 1) : K) two_pos
    have hz₀ : z ≠ 0 := by
      rintro rfl
      exact (ψ (.ofAdd 1)).ne_zero (hz.symm.trans (zero_pow two_ne_zero))
    exact ⟨zpowersHom _ (Units.mk0 z hz₀), MonoidHom.ext_mint (Units.ext (by
      simp [← hz, ← ofAdd_nsmul]))⟩
  exact (CentralPushout.exists_mk_eq_iff hε _ (j := powMonoidHom 2)
    (toMultiplicativeZMod_comp_powMonoidHom 2) (ker_toMultiplicativeZMod_eq_range 2).le).mpr
      (hsq _)

section Torus

variable [CharZero k] (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))

include hH in
/-- Over an algebraically closed field, a point of `E` that centralizes the torus is in the torus,
because its component in `G'` centralizes `T`. -/
private theorem mem_range_mapDomain_pushoutTorusMap (K : Type u) [Field K] [Algebra k K]
    [IsAlgClosed K]
    (q : WithConv (centralPushout hε (toMultiplicativeZMod_surjective 2) →ₐ[k] K))
    (hq : ∀ t : WithConv
      (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin (r + 1)) →₀ ℤ)) →ₐ[k] K),
        Commute (BialgHom.mapDomain (N.pushoutTorusMap hμ hε) t) q) :
    ∃ t, BialgHom.mapDomain (N.pushoutTorusMap hμ hε) t = q := by
  obtain ⟨⟨g, χ⟩, rfl⟩ := exists_mk_eq hε q
  have hg : g ∈ (BialgHom.mapDomain (A := K) T.coordinateMap.hom).range := by
    refine (T.mem_range_mapDomain_coordinateMap_iff_forall_commute hH).mpr fun t ↦ ?_
    obtain ⟨t, rfl⟩ := (pointsMulEquiv (R := k)).symm.surjective t
    have h := hq (pointsMulEquiv.symm ((t.comp (.fst _ _)).comp (N.pushoutCharacterHom μ)))
    have hz := CentralPushout.isCentralPoint_mk_one hε (toMultiplicativeZMod_surjective 2) χ
    have hgχ : CentralPushout.mk hε (toMultiplicativeZMod_surjective 2) (g, χ) =
        CentralPushout.mk hε _ (g, 1) * CentralPushout.mk hε _ (1, χ) := by
      rw [← map_mul, Prod.mk_mul_mk, mul_one]
      exact congrArg _ (Prod.ext rfl (MonoidHom.ext fun _ ↦ (one_mul _).symm))
    rw [mapDomain_pushoutTorusMap, MonoidHom.comp_assoc, MonoidHom.comp_assoc,
      MonoidHom.fst_comp_inl, MonoidHom.fst_comp_inr, MonoidHom.comp_id, MonoidHom.comp_one, hgχ,
      ← CentralPushout.mapDomain_inl, ← CentralPushout.mapDomain_inl] at h
    have h' := h.mul_right (hz.commute _).symm.inv_right
    rw [mul_inv_cancel_right] at h'
    exact h'.of_map (BialgHom.mapDomain_injective_of_surjective _
      (CentralPushout.inl_surjective hε _))
  obtain ⟨s, rfl⟩ := hg
  obtain ⟨s, rfl⟩ := (pointsMulEquiv (R := k)).symm.surjective s
  refine ⟨pointsMulEquiv.symm ((s.coprod χ).comp (N.pushoutCharacterHom μ)), ?_⟩
  rw [mapDomain_pushoutTorusMap, MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr]

/-- **The split maximal torus `(T × 𝔾ₘ) / μ₂` of `E = (G' × 𝔾ₘ) / μ₂`**, for a reductive group `G'`
in characteristic zero. Its rank is one more than that of `T`. -/
def pushoutTorus :
    SplitMaximalTorus k (centralPushout hε (toMultiplicativeZMod_surjective 2)) (r + 1) :=
  .ofCentralizer (_root_.CommHopfAlgCat.ofHom (N.pushoutTorusMap hμ hε))
    (N.pushoutTorusMap_surjective hμ hε) (N.mem_range_mapDomain_pushoutTorusMap hμ hε hH)

/-- The coordinate map of the split maximal torus of `E`. -/
@[simp]
theorem pushoutTorus_coordinateMap : (N.pushoutTorus hμ hε hH).coordinateMap =
    _root_.CommHopfAlgCat.ofHom (N.pushoutTorusMap hμ hε) :=
  ofCentralizer_coordinateMap ..

end Torus

section Weights

open TauCeti.CommHopfAlgCat

omit [Algebra.FiniteType k H] in
/-- The extension `1 → G' → E → 𝔾ₘ → 1`, where the second homomorphism is `[(g, z)] ↦ z²`. -/
theorem isShortExact_pushout : IsShortExact
    (_root_.CommHopfAlgCat.ofHom (CentralPushout.toDiagonalizable hε
      (toMultiplicativeZMod_surjective 2) (toMultiplicativeZMod_comp_powMonoidHom 2)))
    (_root_.CommHopfAlgCat.ofHom (CentralPushout.inl hε (toMultiplicativeZMod_surjective 2)) :
      centralPushout hε (toMultiplicativeZMod_surjective 2) ⟶ .of k H) :=
  CentralPushout.isShortExact_toDiagonalizable_inl hε _ (pow_left_injective two_ne_zero)
    (ker_toMultiplicativeZMod_eq_range 2).symm

/-- **The root spaces of `E`.** If `x ≠ 0` and `2 j = ⟨μ, x⟩`, then the weight space of `(x, j)` on
`Lie E` is the image of the weight space of `x` on `Lie G'`. -/
theorem adjointWeightSpace_pushoutTorusMap {x : Y} {j : ℤ} (hx : x ≠ 0)
    (hj : 2 * j = P.toLinearMap μ x) :
    Derivation.adjointWeightSpace (N.pushoutTorusMap hμ hε)
        (.ofAdd (N.extendCharacterEquiv (x, j))) =
      (Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (N.characterEquiv x))).map
        (Derivation.dualCotangentMap
          (CentralPushout.inl hε (toMultiplicativeZMod_surjective 2))) := by
  refine (CentralPushout.adjointWeightSpace_ofFiberProduct hε _ _ _ _ _
    (by rw [pushoutCharacterHom_apply]; simp [hj])).trans ?_
  rw [pushoutCharacterHom_apply]
  exact ((isShortExact_pushout hε).map_dualCotangentMap_adjointWeightSpace _
    (ofAdd_eq_one.not.mpr (N.characterEquiv.map_ne_zero_iff.mpr hx))).symm

/-- If `2 j ≠ ⟨μ, x⟩`, then `(x, j)` is not a weight of the torus on `Lie E`. -/
theorem adjointWeightSpace_pushoutTorusMap_eq_bot {x : Y} {j : ℤ}
    (hj : 2 * j ≠ P.toLinearMap μ x) :
    Derivation.adjointWeightSpace (N.pushoutTorusMap hμ hε)
        (.ofAdd (N.extendCharacterEquiv (x, j))) = ⊥ :=
  CentralPushout.adjointWeightSpace_ofFiberProduct_eq_bot hε _ _ _ _ _
    (by rw [pushoutCharacterHom_apply]; exact ofAdd_eq_one.not.mpr (sub_ne_zero.mpr hj))

variable {d : ι → ℤ} (hd : ∀ i, 2 * d i = P.toLinearMap μ (P.coroot i))

/-- **The roots of `E`** are the coroots `(αᵢ∨, dᵢ)` of the extension of `P`, where
`2 dᵢ = ⟨μ, αᵢ∨⟩`. -/
theorem range_extendCoroot_coroot_eq :
    Set.range (fun i ↦
        Multiplicative.ofAdd (N.extendCharacterEquiv ((P.extendCoroot _ d hd).coroot i))) =
      Derivation.nontrivialAdjointWeights (N.pushoutTorusMap hμ hε) := by
  ext n
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective n
  obtain ⟨⟨x, j⟩, rfl⟩ := N.extendCharacterEquiv.surjective n
  simp only [Set.mem_range, Multiplicative.ofAdd.injective.eq_iff,
    N.extendCharacterEquiv.injective.eq_iff, extendCoroot_coroot, Prod.mk.injEq]
  rw [Derivation.mem_nontrivialAdjointWeights]
  have hinj := (CentralPushout.inl hε
    (toMultiplicativeZMod_surjective 2)).dualCotangentMap_injective_of_surjective
      (CentralPushout.inl_surjective hε _)
  have hne (i : ι) : P.coroot i ≠ 0 := P.flip.ne_zero i
  constructor
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨fun h ↦ hne i (Prod.ext_iff.mp
      (N.extendCharacterEquiv.map_eq_zero_iff.mp (ofAdd_eq_one.mp h))).1, ?_⟩
    rw [N.adjointWeightSpace_pushoutTorusMap hμ hε (hne i) (hd i),
      (Submodule.map_injective_of_injective hinj).ne_iff' (Submodule.map_bot _)]
    exact (Derivation.mem_nontrivialAdjointWeights.mp (N.root_mem_nontrivialAdjointWeights i)).2
  · rintro ⟨h₁, h₂⟩
    by_cases hj : 2 * j = P.toLinearMap μ x
    · have hx : x ≠ 0 := by
        rintro rfl
        obtain rfl : j = 0 := by simpa using hj
        exact h₁ (congrArg _ (map_zero _))
      rw [N.adjointWeightSpace_pushoutTorusMap hμ hε hx hj,
        (Submodule.map_injective_of_injective hinj).ne_iff' (Submodule.map_bot _)] at h₂
      obtain ⟨i, hi⟩ := (N.mem_nontrivialAdjointWeights_iff _).mp
        (Derivation.mem_nontrivialAdjointWeights.mpr
          ⟨ofAdd_eq_one.not.mpr (N.characterEquiv.map_ne_zero_iff.mpr hx), h₂⟩)
      obtain rfl := N.characterEquiv.injective (Multiplicative.ofAdd.injective hi)
      exact ⟨i, rfl, by have h : 2 * j = P.toLinearMap μ (P.coroot i) := hj; have := hd i; omega⟩
    · exact absurd (N.adjointWeightSpace_pushoutTorusMap_eq_bot hμ hε hj) h₂

/-- **The reflections of `E`.** Each coreflection of the extension of `P` is the conjugation by a
rational point of `E` that normalizes the torus. -/
theorem exists_conjugatesBy_extendCoroot_coreflection (i : ι) :
    ∃ n : WithConv (centralPushout hε (toMultiplicativeZMod_surjective 2) →ₐ[k] k),
      (N.pushoutTorusMap hμ hε).ConjugatesBy n (AddMonoidHom.toMultiplicative
        (N.extendCharacterEquiv.symm.trans (((P.extendCoroot _ d hd).flip.reflection i).trans
          N.extendCharacterEquiv)).toAddMonoidHom) := by
  obtain ⟨g, hg⟩ := N.exists_normalizerCharacterHom_apply_eq_reflection i
  have hconj := BialgHom.conjugatesBy_normalizerCharacterHom T.surjective g⁻¹
  rw [inv_inv] at hconj
  refine ⟨_, CentralPushout.conjugatesBy_ofFiberProduct hε _ _ _ _ _ hconj
    (MonoidHom.ext fun n ↦ ?_)⟩
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective n
  obtain ⟨⟨x, j⟩, rfl⟩ := N.extendCharacterEquiv.surjective n
  have hr : (P.extendCoroot _ d hd).flip.reflection i (x, j) =
      (P.flip.reflection i x, j - P.toLinearMap (P.root i) x * d i) := by
    simp [RootPairing.reflection_apply, RootPairing.root']
  have hr' : P.flip.reflection i x = x - P.toLinearMap (P.root i) x • P.coroot i := by
    simp [RootPairing.reflection_apply, RootPairing.root']
  refine Eq.trans (congrArg (fun m ↦ N.pushoutCharacterHom μ (.ofAdd (N.extendCharacterEquiv
    ((P.extendCoroot _ d hd).flip.reflection i m))))
      (N.extendCharacterEquiv.symm_apply_apply (x, j))) ?_
  rw [hr, pushoutCharacterHom_apply, MonoidHom.comp_apply, pushoutCharacterHom_apply]
  refine Prod.ext (hg x).symm (congrArg Multiplicative.ofAdd
    (?_ : _ = 2 * j - P.toLinearMap μ x))
  rw [hr', map_sub, map_smul, smul_eq_mul]
  linear_combination (-P.toLinearMap (P.root i) x) * hd i

end Weights

section Borel

open TauCeti.Cocharacter

variable [Finite ι] {d : ι → ℤ} (hd : ∀ i, 2 * d i = P.toLinearMap μ (P.coroot i))

/-- **The Borel subgroup of `E = (G' × 𝔾ₘ) / μ₂`.** It is the parabolic subgroup of the cocharacter
of `G' → E` given by the sum `2ρ` of the positive roots of `P`. -/
def pushoutBorel :
    HopfIdeal k (centralPushout hε (toMultiplicativeZMod_surjective 2)) :=
  parabolicDefiningHopfIdeal ((N.cocharacter (twoWeylVector P b)).comp
    (CentralPushout.inl hε (toMultiplicativeZMod_surjective 2)))

/-- The definition of `pushoutBorel`: the parabolic subgroup of the cocharacter `2ρ` of `G' → E`. -/
theorem pushoutBorel_def : N.pushoutBorel hε =
    parabolicDefiningHopfIdeal ((N.cocharacter (twoWeylVector P b)).comp
      (CentralPushout.inl hε (toMultiplicativeZMod_surjective 2))) :=
  (rfl)

/-- The pairing of the characters of the torus of `E` with the cocharacter `2ρ`. -/
private def pushoutTwoWeylCocharacter :
    Multiplicative (ULift.{u} (Fin (r + 1)) →₀ ℤ) →* Multiplicative ℤ :=
  (N.cocharacterEquiv (twoWeylVector P b)).toAddMonoidHom.toMultiplicative.comp
    ((MonoidHom.fst _ _).comp (N.pushoutCharacterHom μ))

private theorem pushoutBorel_eq : N.pushoutBorel hε =
    parabolicDefiningHopfIdeal ((N.pushoutTorusMap hμ hε).cocharacter
      (N.pushoutTwoWeylCocharacter (μ := μ))) := by
  rw [pushoutBorel, N.cocharacter_def, BialgHom.cocharacter_comp, pushoutTwoWeylCocharacter,
    ← BialgHom.cocharacter_comp_of_comp_eq (σ := .id k _) (π := T.coordinateMap.hom.comp
      (CentralPushout.inl hε (toMultiplicativeZMod_surjective 2))), BialgHom.comp_id]
  exact (CentralPushout.fst_comp_ofFiberProduct ..).symm

private theorem pairing_pushoutTwoWeylCocharacter (i : ι) :
    DiagonalizableGroup.pairing
      (.ofAdd (N.extendCharacterEquiv ((P.extendCoroot _ d hd).coroot i)))
      (N.pushoutTwoWeylCocharacter (μ := μ)) = 2 * b.flip.height i := by
  have := b.isReduced
  have h := coroot'_twoWeylVector_eq_two_mul_height_flip P b i
  rw [DiagonalizableGroup.pairing_def, pushoutTwoWeylCocharacter, MonoidHom.comp_apply,
    MonoidHom.comp_apply, pushoutCharacterHom_apply]
  simpa [RootPairing.coroot'] using h

variable (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))

include hH in
/-- If `G'` is reductive, then so is `E = (G' × 𝔾ₘ) / μ₂`. -/
theorem reductive_pushout : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k
    (centralPushout hε (toMultiplicativeZMod_surjective 2))) :=
  CentralPushout.reductive hε _ (pow_left_injective two_ne_zero)
    (ker_toMultiplicativeZMod_eq_range 2).symm hH

include hd in
private theorem pairing_pushoutTwoWeylCocharacter_ne_zero :
    ∀ α ∈ Derivation.nontrivialAdjointWeights (N.pushoutTorusMap hμ hε),
      DiagonalizableGroup.pairing α (N.pushoutTwoWeylCocharacter (μ := μ)) ≠ 0 := by
  intro α hα
  rw [← N.range_extendCoroot_coroot_eq hμ hε hd] at hα
  obtain ⟨i, rfl⟩ := hα
  rw [pairing_pushoutTwoWeylCocharacter]
  exact mul_ne_zero two_ne_zero (b.flip.height_ne_zero i)

variable [CharZero k]

/-- **The positive roots of `E`** for its Borel subgroup are those of the extension of `P`. -/
theorem isPositiveRoot_pushoutBorel_iff (i : ι) :
    (N.pushoutTorus hμ hε hH).IsPositiveRoot (N.pushoutBorel hε)
      (N.extendCharacterEquiv ((P.extendCoroot _ d hd).coroot i)) ↔
        (b.extendCoroot _ d hd).flip.IsPos i := by
  have h := (N.pushoutTorus hμ hε hH).isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff
    (N.pushoutTwoWeylCocharacter (μ := μ))
      (α := N.extendCharacterEquiv ((P.extendCoroot _ d hd).coroot i))
  rw [pushoutTorus_coordinateMap, _root_.CommHopfAlgCat.hom_ofHom] at h
  rw [N.pushoutBorel_eq hμ hε, h, pairing_pushoutTwoWeylCocharacter,
    and_iff_right ((N.range_extendCoroot_coroot_eq hμ hε hd).le ⟨i, rfl⟩), Base.isPos_iff',
    Base.height_flip_extendCoroot]
  omega

include hμ hd hH in
/-- The Borel subgroup of `E` is a Borel subgroup. -/
theorem isBorel_pushoutBorel : (N.pushoutBorel hε).IsBorel k := by
  have := (N.pushoutTorus hμ hε hH).isBorel_parabolicDefiningHopfIdeal_cocharacter
    (reductive_pushout hε hH) (ψ := N.pushoutTwoWeylCocharacter (μ := μ)) (by
      rw [pushoutTorus_coordinateMap]
      exact N.pairing_pushoutTwoWeylCocharacter_ne_zero hμ hε hd)
  rw [pushoutTorus_coordinateMap] at this
  rw [N.pushoutBorel_eq hμ hε]
  exact this

/-- The Borel subgroup of `E` contains the split maximal torus `(T × 𝔾ₘ) / μ₂`. -/
theorem pushoutBorel_le_definingIdeal :
    N.pushoutBorel hε ≤ (N.pushoutTorus hμ hε hH).definingIdeal := by
  have := (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
    ((N.pushoutTorus hμ hε hH).leviDefiningHopfIdeal_cocharacter_le_definingIdeal
      (N.pushoutTwoWeylCocharacter (μ := μ)))
  rw [pushoutTorus_coordinateMap] at this
  rw [N.pushoutBorel_eq hμ hε]
  exact this

/-- **The root model of `E = (G' × 𝔾ₘ) / μ₂`.** Let the torus of `G'` have cocharacter lattice `X`,
and let `μ₂ → G'` be the restriction of the cocharacter `μ`. Then the root datum of `E` is dual to
the extension of `P` by a central rank-one torus that is given by `μ`. -/
def pushoutRootModel : (N.pushoutTorus hμ hε hH).RootModel (N.pushoutBorel hε)
    (b.extendCoroot _ d hd).flip :=
  have := (reductive_pushout hε hH).smooth
  have := (reductive_pushout hε hH).geometricallyConnected.connectedSpace
  ofReflections N.extendCharacterEquiv
    (by rw [pushoutTorus_coordinateMap]; exact N.range_extendCoroot_coroot_eq hμ hε hd)
    (N.isPositiveRoot_pushoutBorel_iff hμ hε hd hH)
    (by rw [pushoutTorus_coordinateMap]
        exact N.exists_conjugatesBy_extendCoroot_coreflection hμ hε hd)

/-- The characters of the torus of `E` are `Y × ℤ`. -/
@[simp]
theorem pushoutRootModel_characterEquiv :
    (N.pushoutRootModel hμ hε hd hH).characterEquiv = N.extendCharacterEquiv :=
  have := (reductive_pushout hε hH).smooth
  have := (reductive_pushout hε hH).geometricallyConnected.connectedSpace
  ofReflections_characterEquiv ..

end Borel

end TauCeti.SplitMaximalTorus.RootModel
