/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coefficients.TensorPower
import TauCeti.Algebra.Group.Exponent
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Change of field and change of level on the cohomology of `μₙ^{⊗h}`

Let `K` be a field, `Kˢ` a separable closure and `G_K = Gal(Kˢ/K)`. For natural numbers `n` and `h`
let `μₙ^{⊗h}` be the `h`-th tensor power over `ℤ` of the `n`-th roots of unity in `Kˢ`, with the
diagonal action of `G_K` (`TauCeti.DiagonalTensorPower` of `TauCeti.KummerCoeff K n`). This file
constructs the two natural maps between the continuous cohomology groups `H^q(G_K, μₙ^{⊗h})`.

**Change of field.** For an extension `L/K` of fields, algebraic or not, a `K`-embedding
`τ : Kˢ → Lˢ` of separable closures gives a map `G_L → G_K` (`TauCeti.absoluteGaloisGroupMap`) and a
map of coefficients `μₙ(Kˢ) → μₙ(Lˢ)` (`TauCeti.kummerCoeffBaseChange`), and hence a map

```text
H^q(G_K, μₙ^{⊗h}) → H^q(G_L, μₙ^{⊗h}).
```

Two embeddings differ by an element of `G_K`, which acts trivially on the cohomology of `G_K`, so
this map does not depend on `τ`. It is `TauCeti.kummerTensorBaseChange K L n h q`; it is the
identity for `L = K` and compatible with towers `K → L → M`. In classical terms, it is restriction
to the closed subgroup `G_L` of `G_K` when `L/K` is separable algebraic, and localization at `v`
when `L = K_v` is a completion of a number field `K`.

**Change of level.** For `m ∣ n` the power map `μₙ → μₘ`, `ζ ↦ ζ ^ (n / m)`
(`TauCeti.kummerCoeffPow`), induces `H^q(G_K, μₙ^{⊗h}) → H^q(G_K, μₘ^{⊗h})`, which is
`TauCeti.kummerTensorPow`. When `n` is invertible in `K` and `h ≥ 1`, it is the reduction
`ℤ/n(h) → ℤ/m(h)` of Tate twists. It commutes with change of field.

Both maps are multiplicative for the cup products along `μₙ^{⊗i} × μₙ^{⊗j} → μₙ^{⊗(i + j)}`. No
invertibility of `n` in `K` is needed for any of this.

## Main definitions

* `TauCeti.kummerTensorBaseChange`: the map `H^q(G_K, μₙ^{⊗h}) → H^q(G_L, μₙ^{⊗h})` of a field
  extension `L/K`.
* `TauCeti.kummerTensorPow`: the map `H^q(G_K, μₙ^{⊗h}) → H^q(G_K, μₘ^{⊗h})` for `m ∣ n`.

## Main results

* `TauCeti.nsmul_kummerTensor_eq_zero`: `n` kills `H^q(G_K, μₙ^{⊗h})` for `h ≥ 1`.
* `TauCeti.kummerTensorBaseChange_eq_resMap`: every embedding `Kˢ → Lˢ` computes the change of
  field.
* `TauCeti.kummerTensorBaseChange_self`, `TauCeti.kummerTensorBaseChange_comp`,
  `TauCeti.kummerTensorPow_refl`, `TauCeti.kummerTensorPow_comp`: functoriality.
* `TauCeti.kummerTensorPow_comp_kummerTensorBaseChange`: the two maps commute.
* `TauCeti.kummerTensorPow_explicitH2AddEquivContinuousCohomology`: on explicit `H²`, the change of
  level is the coefficient map of `μₙ^{⊗h} → μₘ^{⊗h}`.
* `TauCeti.kummerTensorBaseChange_cup_mulTopPairing`, `TauCeti.kummerTensorPow_cup_mulTopPairing`:
  the two maps are multiplicative.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter I, §5, for the maps of compatible pairs, and Proposition (1.4.2) for the cup product.
-/

public section

namespace TauCeti

open CategoryTheory ContCohomology DiagonalTensorPower

universe u

/-- The coefficient object `μₙ^{⊗h}` over `K`, the `h`-th tensor power of the roots of unity with
the diagonal action of `G_K`. -/
local notation "μ⊗[" K ", " n ", " h "]" =>
  ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)

/-! ### The exponent -/

section Exponent

variable {K : Type u} [Field K] {n h : ℕ}

/-- **`n` kills `H^q(G_K, μₙ^{⊗h})`** for `h ≥ 1`, in every degree `q`. -/
theorem nsmul_kummerTensor_eq_zero (hh : h ≠ 0) (q : ℕ)
    (x : continuousCohomology.{0, u, u} q μ⊗[K, n, h]) : n • x = 0 :=
  ContinuousCohomology.nsmul_continuousCohomology_eq_zero
    (nsmul_eq_zero (nsmul_additive_rootsOfUnity_eq_zero n) hh) q x

/-- Multiplication by a number `d` prime to `n` is bijective on `H^q(G_K, μₙ^{⊗h})` for `h ≥ 1`. -/
theorem nsmul_kummerTensor_bijective_of_coprime (hh : h ≠ 0) (q : ℕ) {d : ℕ} (hd : d.Coprime n) :
    Function.Bijective fun x : continuousCohomology.{0, u, u} q μ⊗[K, n, h] ↦ d • x :=
  nsmul_right_bijective_of_coprime (nsmul_kummerTensor_eq_zero hh q) hd

end Exponent

/-! ### Change of field -/

section BaseChange

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- **Independence of the embedding of separable closures**: two `K`-embeddings `τ, τ' : Kˢ → Lˢ`
induce the same map `H^q(G_K, μₙ^{⊗h}) → H^q(G_L, μₙ^{⊗h})`. -/
private theorem resMap_kummerCoeffBaseChange_eq (n h q : ℕ)
    (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L) :
    -- here and below the groups are given explicitly: unifying them is slow
    resMap (G := AbsoluteGaloisGroup K) (H := AbsoluteGaloisGroup L) (absoluteGaloisGroupMap τ')
        (kummerCoeffBaseChange n τ') (kummerCoeffBaseChange_smul n τ') h q =
      resMap (G := AbsoluteGaloisGroup K) (H := AbsoluteGaloisGroup L) (absoluteGaloisGroupMap τ)
        (kummerCoeffBaseChange n τ) (kummerCoeffBaseChange_smul n τ) h q := by
  obtain ⟨g, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  exact resMap_eq_of_conj _ _ _ _ _ _ _ g (absoluteGaloisGroupMap_comp τ g)
    (kummerCoeffBaseChange_comp n τ g) q

variable (K L) in
/-- **Change of field on the cohomology of `μₙ^{⊗h}`**: for an extension `L/K` of fields, the map
`H^q(G_K, μₙ^{⊗h}) → H^q(G_L, μₙ^{⊗h})` induced by an embedding `Kˢ → Lˢ` over `K`. It does not
depend on the embedding (`TauCeti.kummerTensorBaseChange_eq_resMap`). -/
noncomputable def kummerTensorBaseChange (n h q : ℕ) :
    continuousCohomology.{0, u, u} q μ⊗[K, n, h] ⟶ continuousCohomology.{0, u, u} q μ⊗[L, n, h] :=
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  resMap (G := AbsoluteGaloisGroup K) (H := AbsoluteGaloisGroup L) (absoluteGaloisGroupMap τ)
    (kummerCoeffBaseChange n τ) (kummerCoeffBaseChange_smul n τ) h q

/-- **Every embedding of separable closures computes the change of field.** -/
theorem kummerTensorBaseChange_eq_resMap (n h q : ℕ)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    kummerTensorBaseChange K L n h q =
      resMap (G := AbsoluteGaloisGroup K) (H := AbsoluteGaloisGroup L) (absoluteGaloisGroupMap τ)
        (kummerCoeffBaseChange n τ) (kummerCoeffBaseChange_smul n τ) h q :=
  resMap_kummerCoeffBaseChange_eq n h q τ _

variable (K) in
/-- The change of field along the trivial extension `K/K` is the identity. -/
@[simp]
theorem kummerTensorBaseChange_self (n h q : ℕ) : kummerTensorBaseChange K K n h q = 𝟙 _ := by
  rw [kummerTensorBaseChange_eq_resMap n h q (AlgHom.id K _)]
  refine resMap_eq_id (fun g ↦ ?_) (fun x ↦ ?_) _ h q
  · exact (absoluteGaloisGroupMap_eq_iff _).2 fun _ ↦ by simp only [AlgHom.id_apply]
  · exact DFunLike.congr_fun (kummerCoeffBaseChange_id n) x

variable (K L) in
/-- **The change of field is compatible with towers** `K → L → M`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem kummerTensorBaseChange_comp (M : Type u) [Field M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] (n h q : ℕ) :
    kummerTensorBaseChange K L n h q ≫ kummerTensorBaseChange L M n h q =
      kummerTensorBaseChange K M n h q := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let τ' : SeparableClosure L →ₐ[L] SeparableClosure M := IsSepClosed.lift
  rw [kummerTensorBaseChange_eq_resMap n h q τ, kummerTensorBaseChange_eq_resMap n h q τ',
    kummerTensorBaseChange_eq_resMap n h q (compSeparableClosure τ τ'), ← resMap_comp]
  exact resMap_congr _ h
    (ContinuousMonoidHom.ext fun g ↦ (absoluteGaloisGroupMap_compSeparableClosure τ τ' g).symm)
    (kummerCoeffBaseChange_compSeparableClosure n τ τ').symm q

/-- **The change of field is multiplicative** for the cup products
`H^p(G_K, μₙ^{⊗i}) × H^q(G_K, μₙ^{⊗j}) → H^{p+q}(G_K, μₙ^{⊗(i + j)})`. -/
theorem kummerTensorBaseChange_cup_mulTopPairing {n i j : ℕ} (p q : ℕ)
    (x : continuousCohomology.{0, u, u} p μ⊗[K, n, i])
    (y : continuousCohomology.{0, u, u} q μ⊗[K, n, j]) :
    kummerTensorBaseChange K L n (i + j) (p + q)
        ((mulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) i j).cup p q x y) =
      (mulTopPairing (AbsoluteGaloisGroup L) (KummerCoeff L n) i j).cup p q
        (kummerTensorBaseChange K L n i p x) (kummerTensorBaseChange K L n j q y) := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  rw [kummerTensorBaseChange_eq_resMap n _ _ τ, kummerTensorBaseChange_eq_resMap n _ _ τ,
    kummerTensorBaseChange_eq_resMap n _ _ τ, resMap_cup_mulTopPairing]

end BaseChange

/-! ### Change of level -/

section Level

variable (K : Type u) [Field K] {n m : ℕ} (hmn : m ∣ n)

/-- **Change of level on the cohomology of `μₙ^{⊗h}`**: for `m ∣ n`, the map
`H^q(G_K, μₙ^{⊗h}) → H^q(G_K, μₘ^{⊗h})` induced by the power map `μₙ → μₘ`, `ζ ↦ ζ ^ (n / m)`, in
every factor. -/
noncomputable def kummerTensorPow (h q : ℕ) :
    continuousCohomology.{0, u, u} q μ⊗[K, n, h] ⟶ continuousCohomology.{0, u, u} q μ⊗[K, m, h] :=
  resMap (ContinuousMonoidHom.id _) (kummerCoeffPow K hmn : KummerCoeff K n →+ KummerCoeff K m)
    (kummerCoeffPow_id_smul hmn) h q

/-- The change of level is the map of the compatible pair consisting of the identity of `G_K` and
the power map `μₙ → μₘ`. -/
theorem kummerTensorPow_def (h q : ℕ) :
    kummerTensorPow K hmn h q =
      resMap (ContinuousMonoidHom.id _) (kummerCoeffPow K hmn : KummerCoeff K n →+ KummerCoeff K m)
        (kummerCoeffPow_id_smul hmn) h q :=
  (rfl)

/-- The change of level is the map induced by the morphism of discrete `G_K`-modules
`μₙ^{⊗h} → μₘ^{⊗h}`. -/
theorem kummerTensorPow_eq_continuousCohomologyFunctor_map (h q : ℕ) :
    kummerTensorPow K hmn h q = (continuousCohomologyFunctor.{0, u, u} _ _ q).map
      (ofDiscreteModuleMap (DiagonalTensorPower.map (AbsoluteGaloisGroup K)
        (AbsoluteGaloisGroup K) h
        (kummerCoeffPow K hmn : KummerCoeff K n →+ KummerCoeff K m)).toIntLinearMap
        (DiagonalTensorPower.map_smul id _ (kummerCoeffPow_id_smul hmn))) := by
  rw [kummerTensorPow_def, resMap_def, continuousCohomologyFunctor_map]
  refine ContinuousCohomology.map_congr_of_hom_apply rfl _ _
    (fun t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h ↦ ?_) q
  exact (mapPair_hom_apply _ _ _ h t).trans (ofDiscreteModuleMap_hom_apply
    (DiagonalTensorPower.map (AbsoluteGaloisGroup K) (AbsoluteGaloisGroup K) h
      (kummerCoeffPow K hmn : KummerCoeff K n →+ KummerCoeff K m)).toIntLinearMap _ t).symm

/-- On explicit `H²`, the change of level is the coefficient map of the equivariant map
`μₙ^{⊗h} → μₘ^{⊗h}`. -/
theorem kummerTensorPow_explicitH2AddEquivContinuousCohomology (h : ℕ)
    (x : H2 (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)) :
    kummerTensorPow K hmn h 2 (explicitH2AddEquivContinuousCohomology _ _ x) =
      explicitH2AddEquivContinuousCohomology _ _ (explicitCoeff2 _ _
        (mapDistribMulActionHom h (kummerCoeffPow K hmn)) continuous_of_discreteTopology x) := by
  -- `kummerTensorPow` is the map on cohomology of the equivariant map `μₙ^{⊗h} → μₘ^{⊗h}`
  have hmap : kummerTensorPow K hmn h 2 = (continuousCohomologyFunctor _ _ 2).map
      (ofDiscreteModuleMap
        (mapDistribMulActionHom h (kummerCoeffPow K hmn)).toAddMonoidHom.toIntLinearMap
        fun g t ↦ map_smul (mapDistribMulActionHom h (kummerCoeffPow K hmn)) g t) := by
    rw [kummerTensorPow_eq_continuousCohomologyFunctor_map]
    congr 1
    ext t
    -- the coefficient object `ofDiscreteModule` has the tensor power as its carrier
    exact (ofDiscreteModuleMap_hom_apply (M := DiagonalTensorPower (AbsoluteGaloisGroup K)
      (KummerCoeff K n) h) _ _ t).trans ((mapDistribMulActionHom_apply _ _).symm.trans
        (ofDiscreteModuleMap_hom_apply
          (mapDistribMulActionHom h (kummerCoeffPow K hmn)).toAddMonoidHom.toIntLinearMap _ t).symm)
  rw [hmap]
  exact explicitH2AddEquivContinuousCohomology_coeffMap _ _ _ _ x

variable (n) in
/-- For `n ≠ 0` the change of level from `n` to `n` is the identity. -/
@[simp]
theorem kummerTensorPow_refl [NeZero n] (h q : ℕ) : kummerTensorPow K (dvd_refl n) h q = 𝟙 _ :=
  resMap_eq_id (fun _ ↦ rfl) kummerCoeffPow_self _ h q

/-- The changes of level from `n` to `m` and from `m` to `k` compose to the one from `n` to `k`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem kummerTensorPow_comp {k : ℕ} (hkm : k ∣ m) (h q : ℕ) :
    kummerTensorPow K hmn h q ≫ kummerTensorPow K hkm h q =
      kummerTensorPow K (hkm.trans hmn) h q := by
  rw [kummerTensorPow, kummerTensorPow, ← resMap_comp]
  exact resMap_congr _ h rfl (AddMonoidHom.ext (kummerCoeffPow_kummerCoeffPow hkm hmn)) q

/-- **Change of level commutes with change of field.** -/
@[reassoc, elementwise]
theorem kummerTensorPow_comp_kummerTensorBaseChange (L : Type u) [Field L] [Algebra K L]
    (h q : ℕ) :
    kummerTensorPow K hmn h q ≫ kummerTensorBaseChange K L m h q =
      kummerTensorBaseChange K L n h q ≫ kummerTensorPow L hmn h q := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  rw [kummerTensorBaseChange_eq_resMap m h q τ, kummerTensorBaseChange_eq_resMap n h q τ,
    kummerTensorPow, kummerTensorPow, ← resMap_comp, ← resMap_comp]
  exact resMap_congr _ h rfl (AddMonoidHom.ext (kummerCoeffBaseChange_kummerCoeffPow τ hmn)) q

variable {K} in
/-- **The change of level is multiplicative** for the cup products
`H^p(G_K, μₙ^{⊗i}) × H^q(G_K, μₙ^{⊗j}) → H^{p+q}(G_K, μₙ^{⊗(i + j)})`. -/
theorem kummerTensorPow_cup_mulTopPairing {i j : ℕ} (p q : ℕ)
    (x : continuousCohomology.{0, u, u} p μ⊗[K, n, i])
    (y : continuousCohomology.{0, u, u} q μ⊗[K, n, j]) :
    kummerTensorPow K hmn (i + j) (p + q)
        ((mulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) i j).cup p q x y) =
      (mulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K m) i j).cup p q
        (kummerTensorPow K hmn i p x) (kummerTensorPow K hmn j q y) := by
  rw [kummerTensorPow_def, kummerTensorPow_def, kummerTensorPow_def, resMap_cup_mulTopPairing]

end Level

end TauCeti
