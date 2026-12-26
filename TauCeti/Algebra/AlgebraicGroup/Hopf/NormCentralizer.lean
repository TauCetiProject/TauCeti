/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
public import TauCeti.RingTheory.Etale.Torsor.GaloisMap
import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Twisted centralizers and centralizers of Frobenius norms

Let `G₀` be an affine group scheme over a commutative ring `R`, with coordinate ring `H`, and let
`S` be a commutative `R`-algebra with an automorphism `σ` over `R`. For a point `δ : G₀(S)` the
*twisted centralizer* is the functor

`I_δ : A ↦ {x ∈ G₀(A ⊗[R] S) | δ * σ x = x * δ}`

on commutative `R`-algebras `A`, where `σ` acts on `G₀(A ⊗[R] S)` through the factor `S`, and `δ`
stands for its image in `G₀(A ⊗[R] S)`. In this file `I_δ(A)` is the fixed subgroup
(`TauCeti.fixedSubgroup`) of the inner twist `x ↦ δ * σ x * δ⁻¹` (`AlgHom.innerTwist`), and
`AlgHom.mem_fixedSubgroup_innerTwist_iff` is the equation above. If `σ ^ r = 1`, the
*Frobenius norm* of `δ` is `γ = δ * σ δ * ⋯ * σ^(r - 1) δ` (`MonoidHom.twistedNorm`).

The twisted equation, applied `r` times, shows that `I_δ(A)` centralizes `γ`. The main result says
that nothing else remains over `S`. Let `S` be a finite étale torsor over `R` under a cyclic group
with generator `σ` of order `r`, for instance a cyclic Galois extension of fields of degree `r`.
Then for every `S`-algebra `A` the multiplication `A ⊗[R] S → A` induces an isomorphism from
`I_δ(A)` to the centralizer of `γ` in `G₀(A)`, natural in `A`. So `I_δ` is a form of the centralizer
of `γ`: it becomes isomorphic to it after base change to `S`.

Let `S → S'` be an equivariant map to a torsor under a cyclic group with a generator `σ'` of order
`r * n`. Over `S'` the norm of `δ` has `r * n` factors and is `γ ^ n`. So the twisted centralizer of
`δ` formed with `S'` in place of `S` becomes the centralizer of `γ ^ n` over `S'`, and the map from
`I_δ` to it becomes the inclusion of the centralizer of `γ` in that of `γ ^ n`. The norm of `δ ^ n`
does not enter.

For an unramified extension `S / R` of degree `r` of local fields with Frobenius `σ`, this compares
the twisted centralizer of `δ` with the centralizer of the element `γ` that is attached to `δ`.

The proof splits `A ⊗[R] S` as a product of copies of `A` indexed by the powers of `σ`
(`TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMapBaseChange`). On the group of points, `σ` becomes the
cyclic shift, and `MonoidHom.fixedSubgroupConjCompEquivCentralizer` applies.

`H` need not be commutative. The statements on iterates, norms and evaluations that do not use
inverses of points are stated for a bialgebra `H` and for the action of a monoid.

## Main definitions

* `AlgHom.innerTwist`: the endomorphism `x ↦ δ * σ x * δ⁻¹` of `G₀(A ⊗[R] S)`, for any endomorphism
  `σ` of `S`.
* `TauCeti.HopfAlgebra.tensorFixedSubgroupEquivCentralizer`: the isomorphism from `I_δ(A)` to the
  centralizer of `γ` in `G₀(A)`, for an algebra `A` over a cyclic finite étale torsor `S`.
* `TauCeti.HopfAlgebra.tensorFixedSubgroupEquivCentralizerPow`: the isomorphism from the
  twisted centralizer over `S'` to the centralizer of `γ ^ n`.

## Main results

* `AlgHom.mapValue_map_comp_innerTwist`: functoriality of the inner twist in `A` and `S`.
* `TauCeti.HopfAlgebra.fixedSubgroup_innerTwist_le_centralizer`: `I_δ(A)` centralizes `γ`,
  for every `R`-algebra `A`.
* `TauCeti.HopfAlgebra.iterate_innerTwist_apply_eq_self_iff`: the inner twist
  `x ↦ δ * σ x * δ⁻¹` has period `r` exactly on the centralizer of `γ` in `G₀(A ⊗[R] S)`.
* `AlgHom.mapValue_tensorFixedSubgroupEquivCentralizer`: naturality in `A`.
* `TauCeti.HopfAlgebra.twistedNorm_mapValue_eq_mapValue_twistedNorm_pow`: the norm with `r * n`
  factors of the image of `δ` is the `n`-th power of the image of `γ`.
* `TauCeti.HopfAlgebra.tensorFixedSubgroupEquivCentralizerPow_fixedSubgroupMap`: compatibility of
  the two isomorphisms with `S → S'`.

## References

* M. Kisin, *Mod p points on Shimura varieties of abelian type*, J. Amer. Math. Soc. 30 (2017),
  §2.1.2.
* R. E. Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982),
  785–806.
-/

public section

open Algebra.TensorProduct WithConv
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

open AlgHom (mapValue mapValue_mapValue)

variable {R H S G : Type*}

/-- The action of `g` on the points with values in `S`. -/
local notation "act[" R ", " S ", " g "]" => mapValue (H := H) (MulSemiringAction.toAlgHom R S g)

/-- The action of `g` on the points with values in `A ⊗ S`, through the factor `S`. -/
local notation "act[" R ", " S ", " A ", " g "]" =>
  mapValue (H := H) (map (AlgHom.id R A) (MulSemiringAction.toAlgHom R S g))

/-- The map from the points with values in `S` to those with values in `A ⊗ S`. -/
local notation "incl[" R ", " S ", " A "]" => mapValue (H := H) (includeRight : S →ₐ[R] A ⊗[R] S)

/-- The map from the points with values in `S` to those with values in an `S`-algebra `A`. -/
local notation "base[" R ", " S ", " A "]" => mapValue (H := H) (IsScalarTower.toAlgHom R S A)

/-- The map from the points with values in `A ⊗ S` to those with values in `A` that is induced by
the multiplication, for an `S`-algebra `A`. -/
local notation "eval[" R ", " S ", " A "]" =>
  mapValue (H := H) (productMap (AlgHom.id R A) (IsScalarTower.toAlgHom R S A))

section InnerTwist

variable [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring S] [Algebra R S]

/-- **The inner twist of `σ` by `δ`.** For a point `δ ∈ G₀(S)` this is the endomorphism
`x ↦ δ * σ x * δ⁻¹` of `G₀(A ⊗[R] S)`, where `σ` acts through `id ⊗ σ` and `δ` is regarded as a
point of `G₀(A ⊗[R] S)` through the map `S → A ⊗[R] S`. -/
noncomputable def _root_.AlgHom.innerTwist (σ : S →ₐ[R] S) (A : Type*) [CommSemiring A]
    [Algebra R A] (δ : WithConv (H →ₐ[R] S)) :
    WithConv (H →ₐ[R] A ⊗[R] S) →* WithConv (H →ₐ[R] A ⊗[R] S) :=
  (MulAut.conj (incl[R, S, A] δ) : _ →* _).comp (mapValue (map (.id R A) σ))

variable {A : Type*} [CommSemiring A] [Algebra R A]

/-- The inner twist is the composite of `σ` with the conjugation by `δ`. -/
theorem _root_.AlgHom.innerTwist_def (σ : S →ₐ[R] S) (δ : WithConv (H →ₐ[R] S)) :
    σ.innerTwist A δ =
      (MulAut.conj (incl[R, S, A] δ) : _ →* _).comp (mapValue (map (.id R A) σ)) := (rfl)

/-- The inner twist of `σ` by `δ` sends `x` to `δ * σ x * δ⁻¹`. -/
theorem _root_.AlgHom.innerTwist_apply (σ : S →ₐ[R] S) (δ : WithConv (H →ₐ[R] S))
    (x : WithConv (H →ₐ[R] A ⊗[R] S)) :
    σ.innerTwist A δ x =
      incl[R, S, A] δ * mapValue (map (.id R A) σ) x * (incl[R, S, A] δ)⁻¹ := (rfl)

/-- A point `x` is fixed by the inner twist of `σ` by `δ` if and only if `δ * σ x = x * δ`. -/
theorem _root_.AlgHom.mem_fixedSubgroup_innerTwist_iff {σ : S →ₐ[R] S} {δ : WithConv (H →ₐ[R] S)}
    {x : WithConv (H →ₐ[R] A ⊗[R] S)} :
    x ∈ fixedSubgroup (σ.innerTwist A δ) ↔
      incl[R, S, A] δ * mapValue (map (.id R A) σ) x = x * incl[R, S, A] δ :=
  MonoidHom.mem_fixedSubgroup_conj_comp_iff_mul_eq_mul _ _ _

variable {B S' : Type*} [CommSemiring B] [Algebra R B] [CommSemiring S'] [Algebra R S']

/-- **Functoriality of the inner twists.** Let `φ : A → B` be any homomorphism of `R`-algebras and
let `ψ : S → S'` intertwine the endomorphisms `σ` and `σ'`. Then `G₀(A ⊗[R] S) → G₀(B ⊗[R] S')`
intertwines the inner twist of `σ` by `δ` with the inner twist of `σ'` by the image of `δ`. By
`MonoidHom.fixedSubgroupMap` it restricts to the twisted centralizers. -/
theorem _root_.AlgHom.mapValue_map_comp_innerTwist (φ : A →ₐ[R] B) {ψ : S →ₐ[R] S'}
    {σ : S →ₐ[R] S} {σ' : S' →ₐ[R] S'} (hψ : ψ.comp σ = σ'.comp ψ) (δ : WithConv (H →ₐ[R] S)) :
    (mapValue (H := H) (map φ ψ)).comp (σ.innerTwist A δ) =
      (σ'.innerTwist B (mapValue ψ δ)).comp (mapValue (map φ ψ)) := by
  have hδ : mapValue (map φ ψ) (incl[R, S, A] δ) = incl[R, S', B] (mapValue ψ δ) := by
    rw [mapValue_mapValue, mapValue_mapValue, map_comp_includeRight]
  rw [AlgHom.innerTwist_def, AlgHom.innerTwist_def, ← hδ]
  refine MonoidHom.comp_conj_comp_of_comp_eq _ ?_ _
  rw [← AlgHom.mapValue_comp, ← AlgHom.mapValue_comp, ← map_comp, ← map_comp, hψ, AlgHom.comp_id,
    AlgHom.id_comp]

/-- **Functoriality of the inner twist in the value algebra.** For every homomorphism `φ : A → B` of
`R`-algebras, `G₀(A ⊗[R] S) → G₀(B ⊗[R] S)` commutes with the inner twists of `σ` by `δ`. -/
theorem _root_.AlgHom.mapValue_map_id_comp_innerTwist (φ : A →ₐ[R] B) (σ : S →ₐ[R] S)
    (δ : WithConv (H →ₐ[R] S)) :
    (mapValue (H := H) (map φ (.id R S))).comp (σ.innerTwist A δ) =
      (σ.innerTwist B δ).comp (mapValue (map φ (.id R S))) := by
  simpa only [AlgHom.mapValue_id, MonoidHom.id_apply] using
    AlgHom.mapValue_map_comp_innerTwist φ (ψ := .id R S) (σ := σ) (σ' := σ)
      ((AlgHom.id_comp σ).trans (AlgHom.comp_id σ).symm) δ

end InnerTwist

/-- The inner twist of the action of `g` by `δ`, on the points with values in `A ⊗ S`. -/
local notation "twist[" R ", " S ", " A ", " g ", " δ "]" =>
  AlgHom.innerTwist (H := H) (MulSemiringAction.toAlgHom R S g) A δ

section Bialgebra

variable [CommSemiring R] [Semiring H] [_root_.Bialgebra R H] [CommSemiring S] [Algebra R S]

section Iterate

variable [Monoid G] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The iterates of the action of `σ` on the points with values in `S` are the actions of the powers
of `σ`. -/
theorem iterate_mapValue_toAlgHom (σ : G) (n : ℕ) (y : WithConv (H →ₐ[R] S)) :
    (⇑act[R, S, σ])^[n] y = act[R, S, σ ^ n] y := by
  have h : MulSemiringAction.toAlgHom R S σ ^ n = MulSemiringAction.toAlgHom R S (σ ^ n) := by
    ext s
    rw [AlgHom.coe_pow, funext (MulSemiringAction.toAlgHom_apply R S σ), smul_iterate_apply,
      MulSemiringAction.toAlgHom_apply]
  rw [AlgHom.iterate_mapValue, h]

/-- If `σ ^ n = 1`, the `n`-th iterate of the action of `σ` on the points with values in `S` is the
identity. -/
theorem iterate_mapValue_toAlgHom_of_pow_eq_one {σ : G} {n : ℕ} (hσ : σ ^ n = 1)
    (y : WithConv (H →ₐ[R] S)) : (⇑act[R, S, σ])^[n] y = y := by
  rw [iterate_mapValue_toAlgHom, hσ, MulSemiringAction.toAlgHom_one, AlgHom.mapValue_id,
    MonoidHom.id_apply]

variable (A : Type*) [CommSemiring A] [Algebra R A]

/-- The iterates of the action of `σ` on the points with values in `A ⊗[R] S` are the actions of
the powers of `σ`. -/
theorem iterate_mapValue_map_toAlgHom (σ : G) (n : ℕ) (y : WithConv (H →ₐ[R] A ⊗[R] S)) :
    (⇑act[R, S, A, σ])^[n] y = act[R, S, A, σ ^ n] y := by
  let := rightMulSemiringAction (K := R) A S G
  have : SMulCommClass G R (A ⊗[R] S) := ⟨fun g r z ↦ by
    simp only [rightMulSemiringAction_smul_def, AlgHom.map_smul_of_tower]⟩
  -- The action through the factor `S` is an action on the algebra `A ⊗[R] S`.
  have h (g : G) : map (.id R A) (MulSemiringAction.toAlgHom R S g) =
      MulSemiringAction.toAlgHom R (A ⊗[R] S) g := by
    ext <;> simp
  simpa only [h] using iterate_mapValue_toAlgHom σ n y

/-- If `σ ^ n = 1`, the `n`-th iterate of the action of `σ` on the points with values in
`A ⊗[R] S` is the identity. -/
theorem iterate_mapValue_map_toAlgHom_of_pow_eq_one {σ : G} {n : ℕ} (hσ : σ ^ n = 1)
    (y : WithConv (H →ₐ[R] A ⊗[R] S)) : (⇑act[R, S, A, σ])^[n] y = y := by
  rw [iterate_mapValue_map_toAlgHom, hσ, MulSemiringAction.toAlgHom_one, map_id,
    AlgHom.mapValue_id, MonoidHom.id_apply]

/-- The map `G₀(S) → G₀(A ⊗[R] S)` commutes with twisted norms along `σ`. -/
theorem mapValue_includeRight_twistedNorm (σ : G) (n : ℕ) (δ : WithConv (H →ₐ[R] S)) :
    incl[R, S, A] (act[R, S, σ].twistedNorm n δ) =
      act[R, S, A, σ].twistedNorm n (incl[R, S, A] δ) := by
  refine MonoidHom.map_twistedNorm _ (fun x ↦ ?_) n δ
  rw [mapValue_mapValue, mapValue_mapValue, map_comp_includeRight]

end Iterate

section Norm

variable {S' G' : Type*} [CommSemiring S'] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S']
  [Monoid G] [MulSemiringAction G S] [SMulCommClass G R S] [Monoid G'] [MulSemiringAction G' S']
  [SMulCommClass G' R S'] {σ : G} {σ' : G'}

/-- **The norm over an extension of coefficients.** Let `S → S'` intertwine `σ` and `σ'`, and let
`σ ^ r = 1`. The twisted norm along `σ'` of length `r * n` of the image of `δ : G₀(S)` is the `n`-th
power of the image of the twisted norm of `δ` of length `r`. -/
theorem twistedNorm_mapValue_eq_mapValue_twistedNorm_pow
    (hσσ' : ∀ s, algebraMap S S' (σ • s) = σ' • algebraMap S S' s) {r : ℕ} (hr : σ ^ r = 1) (n : ℕ)
    (δ : WithConv (H →ₐ[R] S)) :
    act[R, S', σ'].twistedNorm (r * n) (base[R, S, S'] δ) =
      base[R, S, S'] (act[R, S, σ].twistedNorm r δ) ^ n := by
  have hbase (y : WithConv (H →ₐ[R] S)) :
      base[R, S, S'] (act[R, S, σ] y) = act[R, S', σ'] (base[R, S, S'] y) := by
    rw [mapValue_mapValue, mapValue_mapValue]
    congr 2
    ext s
    simp [hσσ']
  rw [← MonoidHom.map_twistedNorm _ hbase, MonoidHom.twistedNorm_mul_eq_pow _
    (iterate_mapValue_toAlgHom_of_pow_eq_one hr δ), map_pow]

end Norm

section Evaluation

variable (A : Type*) [CommSemiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- The composite `G₀(S) → G₀(A ⊗[R] S) → G₀(A)` is induced by the structure map `S → A`. -/
theorem mapValue_productMap_includeRight (δ : WithConv (H →ₐ[R] S)) :
    eval[R, S, A] (incl[R, S, A] δ) = base[R, S, A] δ := by
  rw [mapValue_mapValue, productMap_right]

variable {A} in
/-- The map `G₀(A ⊗[R] S) → G₀(A)` induced by the multiplication is natural in the pair `(S, A)`. -/
theorem mapValue_productMap_mapValue_map {B S' : Type*} [CommSemiring B]
    [Algebra R B] [CommSemiring S'] [Algebra R S'] [Algebra S' B] [IsScalarTower R S' B]
    {φ : A →ₐ[R] B} {ψ : S →ₐ[R] S'}
    (h : ∀ s, φ (algebraMap S A s) = algebraMap S' B (ψ s)) (y : WithConv (H →ₐ[R] A ⊗[R] S)) :
    eval[R, S', B] (mapValue (map φ ψ) y) = mapValue φ (eval[R, S, A] y) := by
  rw [mapValue_mapValue, mapValue_mapValue]
  congr 2
  ext <;> simp [h]

variable [Monoid G] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The evaluation of the `n`-th translate of a point `y` of `G₀(A ⊗[R] S)` is the value of `y`
under `a ⊗ s ↦ a * σ^n s`. -/
theorem mapValue_productMap_iterate (σ : G) (n : ℕ) (y : WithConv (H →ₐ[R] A ⊗[R] S)) :
    eval[R, S, A] ((⇑act[R, S, A, σ])^[n] y) =
      mapValue (productMap (.id R A)
        ((IsScalarTower.toAlgHom R S A).comp (MulSemiringAction.toAlgHom R S (σ ^ n)))) y := by
  rw [iterate_mapValue_map_toAlgHom, mapValue_mapValue]
  congr 2
  ext <;> simp

end Evaluation

end Bialgebra

section HopfAlgebra

variable [CommSemiring R] [Semiring H] [_root_.HopfAlgebra R H] [CommSemiring S] [Algebra R S]
  [Monoid G] [MulSemiringAction G S] [SMulCommClass G R S]

section Periodic

variable (A : Type*) [CommSemiring A] [Algebra R A]

/-- **The inner twist by `δ` has period `n` on the centralizer of the norm.** Let `σ ^ n = 1`. The
points of `G₀(A ⊗[R] S)` fixed by the `n`-th iterate of `x ↦ δ * σ x * δ⁻¹` are the points that
commute with the Frobenius norm `δ * σ δ * ⋯ * σ^(n - 1) δ`. -/
theorem iterate_innerTwist_apply_eq_self_iff {σ : G} {n : ℕ} (hσ : σ ^ n = 1)
    (δ : WithConv (H →ₐ[R] S)) (x : WithConv (H →ₐ[R] A ⊗[R] S)) :
    (⇑twist[R, S, A, σ, δ])^[n] x = x ↔
      x ∈ Subgroup.centralizer {incl[R, S, A] (act[R, S, σ].twistedNorm n δ)} := by
  rw [mapValue_includeRight_twistedNorm, AlgHom.innerTwist_def]
  exact MonoidHom.iterate_conj_comp_apply_eq_self_iff act[R, S, A, σ]
    (iterate_mapValue_map_toAlgHom_of_pow_eq_one A hσ) _ x

/-- **The twisted centralizer centralizes the norm.** Let `σ ^ n = 1`. For every `R`-algebra `A`, a
point `x` of `G₀(A ⊗[R] S)` with `δ * σ x * δ⁻¹ = x` commutes with the Frobenius norm
`δ * σ δ * ⋯ * σ^(n - 1) δ`. -/
theorem fixedSubgroup_innerTwist_le_centralizer {σ : G} {n : ℕ} (hσ : σ ^ n = 1)
    (δ : WithConv (H →ₐ[R] S)) :
    fixedSubgroup twist[R, S, A, σ, δ] ≤
      Subgroup.centralizer {incl[R, S, A] (act[R, S, σ].twistedNorm n δ)} := by
  rw [mapValue_includeRight_twistedNorm, AlgHom.innerTwist_def]
  exact MonoidHom.fixedSubgroup_conj_comp_le_centralizer act[R, S, A, σ]
    (iterate_mapValue_map_toAlgHom_of_pow_eq_one A hσ) _

end Periodic

end HopfAlgebra

section Torsor

variable [CommRing R] [Semiring H] [CommRing S] [Algebra R S] [Group G] [MulSemiringAction G S]
  [SMulCommClass G R S] [Finite G] [Algebra.IsFiniteEtaleTorsor G R S] {σ : G}
  (A : Type*) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- Let `S` be a finite étale torsor over `R` under a cyclic group with generator `σ` of order `r`,
and let `A` be an `S`-algebra. A point `y` of `G₀(A ⊗[R] S)` is the same as the family of the
evaluations in `G₀(A)` of the points `y, σ y, …, σ^(r - 1) y`, and this family is arbitrary. -/
theorem bijective_mapValue_productMap_iterate [_root_.Bialgebra R H]
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    Function.Bijective fun (y : WithConv (H →ₐ[R] A ⊗[R] S)) (i : Fin (orderOf σ)) ↦
      eval[R, S, A] ((⇑act[R, S, A, σ])^[i] y) := by
  let r : Fin (orderOf σ) ≃ G :=
    (finEquivZPowers (isOfFinOrder_of_finite σ)).trans (Equiv.subtypeUnivEquiv hσ)
  let e := (Algebra.IsFiniteEtaleTorsor.galoisMapBaseChange G R S A).restrictScalars R
  let E := (e.mapValueMulEquiv (H := H)).trans AlgHom.piValueMulEquiv
  -- The coordinate of `E y` at `g` is the value of `y` under `a ⊗ s ↦ a * g • s`.
  have hE (g : G) : productMap (.id R A)
      ((IsScalarTower.toAlgHom R S A).comp (MulSemiringAction.toAlgHom R S g)) =
      (Pi.evalAlgHom R (fun _ : G ↦ A) g).comp e.toAlgHom := by
    ext <;> simp [e]
  convert (r.arrowCongr (.refl _)).symm.bijective.comp E.bijective using 1
  ext y i h
  rw [mapValue_productMap_iterate, hE]
  simp [E, r, finEquivZPowers_apply]

variable [_root_.HopfAlgebra R H]

/-- **Twisted centralizers become centralizers of norms.** Let `S` be a finite étale torsor over `R`
under a cyclic group with generator `σ` of order `r`, for instance a cyclic Galois extension of
fields of degree `r`. For `δ : G₀(S)` and an `S`-algebra `A`, the multiplication `A ⊗[R] S → A`
induces an isomorphism from the twisted centralizer
`{x ∈ G₀(A ⊗[R] S) | δ * σ x * δ⁻¹ = x}` to the centralizer in `G₀(A)` of the Frobenius norm
`δ * σ δ * ⋯ * σ^(r - 1) δ`. -/
noncomputable def tensorFixedSubgroupEquivCentralizer (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (δ : WithConv (H →ₐ[R] S)) :
    ↥(fixedSubgroup twist[R, S, A, σ, δ]) ≃*
      ↥(Subgroup.centralizer {base[R, S, A] (act[R, S, σ].twistedNorm (orderOf σ) δ)}) :=
  (MulEquiv.subgroupCongr (congrArg fixedSubgroup (AlgHom.innerTwist_def _ δ))).trans <|
    (MonoidHom.fixedSubgroupConjCompEquivCentralizer _ eval[R, S, A] (orderOf_pos σ).ne'
      (iterate_mapValue_map_toAlgHom_of_pow_eq_one A (pow_orderOf_eq_one σ))
      (bijective_mapValue_productMap_iterate A hσ) (incl[R, S, A] δ)).trans <|
    .subgroupCongr <| by
      rw [← mapValue_includeRight_twistedNorm, mapValue_productMap_includeRight]

/-- The isomorphism from the twisted centralizer to the centralizer of the norm is the evaluation
`G₀(A ⊗[R] S) → G₀(A)`. -/
@[simp]
theorem coe_tensorFixedSubgroupEquivCentralizer_apply (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (δ : WithConv (H →ₐ[R] S))
    (x : fixedSubgroup twist[R, S, A, σ, δ]) :
    (tensorFixedSubgroupEquivCentralizer A hσ δ x : WithConv (H →ₐ[R] A)) =
      eval[R, S, A] x := by
  rw [tensorFixedSubgroupEquivCentralizer, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.coe_fixedSubgroupConjCompEquivCentralizer_apply,
    MulEquiv.subgroupCongr_apply]

/-- The point `x` of the twisted centralizer that corresponds to `h` in the centralizer of the norm.
Its value under `a ⊗ s ↦ a * σ^n s` is the conjugate of `h` by the inverse of the twisted norm of
`δ` of length `n`. For `n = 0, …, r - 1` these values determine `x`. -/
theorem mapValue_tensorFixedSubgroupEquivCentralizer_symm_apply
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (δ : WithConv (H →ₐ[R] S))
    (h : Subgroup.centralizer {base[R, S, A] (act[R, S, σ].twistedNorm (orderOf σ) δ)}) (n : ℕ) :
    mapValue (productMap (.id R A)
        ((IsScalarTower.toAlgHom R S A).comp (MulSemiringAction.toAlgHom R S (σ ^ n))))
      ((tensorFixedSubgroupEquivCentralizer A hσ δ).symm h : WithConv (H →ₐ[R] A ⊗[R] S)) =
      (base[R, S, A] (act[R, S, σ].twistedNorm n δ))⁻¹ * h *
        base[R, S, A] (act[R, S, σ].twistedNorm n δ) := by
  rw [← mapValue_productMap_iterate, tensorFixedSubgroupEquivCentralizer,
    MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply,
    MonoidHom.apply_iterate_fixedSubgroupConjCompEquivCentralizer_symm_apply,
    ← mapValue_includeRight_twistedNorm, mapValue_productMap_includeRight,
    MulEquiv.subgroupCongr_symm_apply]

variable {A} in
/-- **Naturality in the value algebra.** For a homomorphism `φ : A → B` of `S`-algebras, the
isomorphisms from the twisted centralizers to the centralizers of the norm commute with the maps
induced by `φ`. -/
theorem _root_.AlgHom.mapValue_tensorFixedSubgroupEquivCentralizer {B : Type*} [CommRing B]
    [Algebra R B] [Algebra S B] [IsScalarTower R S B] (φ : A →ₐ[S] B)
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (δ : WithConv (H →ₐ[R] S))
    (x : fixedSubgroup twist[R, S, A, σ, δ]) :
    mapValue (φ.restrictScalars R) (tensorFixedSubgroupEquivCentralizer A hσ δ x) =
      (tensorFixedSubgroupEquivCentralizer B hσ δ
        (MonoidHom.fixedSubgroupMap _
          (AlgHom.mapValue_map_id_comp_innerTwist (φ.restrictScalars R)
            (MulSemiringAction.toAlgHom R S σ) δ) x) :
        WithConv (H →ₐ[R] B)) := by
  rw [coe_tensorFixedSubgroupEquivCentralizer_apply,
    coe_tensorFixedSubgroupEquivCentralizer_apply,
    MonoidHom.coe_fixedSubgroupMap_apply, mapValue_productMap_mapValue_map]
  simp

end Torsor

section Pow

variable {S' G' : Type*} [CommRing R] [Semiring H] [_root_.HopfAlgebra R H] [CommRing S]
  [Algebra R S] [CommRing S'] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S'] [Group G']
  [MulSemiringAction G' S'] [SMulCommClass G' R S'] [Finite G']
  [Algebra.IsFiniteEtaleTorsor G' R S'] {σ' : G'} {n : ℕ} (A : Type*) [CommRing A] [Algebra R A]
  [Algebra S A] [IsScalarTower R S A] [Algebra S' A] [IsScalarTower R S' A] [IsScalarTower S S' A]

section Monoid

variable [Monoid G] [MulSemiringAction G S] [SMulCommClass G R S] {σ : G} {r : ℕ}

/-- **Twisted centralizers over an extension of coefficients.** Let `S'` be a finite étale torsor
over `R` under a cyclic group with generator `σ'` of order `r * n`, and let `S → S'` intertwine an
automorphism `σ` with `σ ^ r = 1` and `σ'`. For `δ : G₀(S)` with norm
`γ = δ * σ δ * ⋯ * σ^(r - 1) δ` and an `S'`-algebra `A`, the twisted centralizer of `δ` in
`G₀(A ⊗[R] S')` is isomorphic to the centralizer of `γ ^ n` in `G₀(A)`. -/
noncomputable def tensorFixedSubgroupEquivCentralizerPow (hσ' : ∀ g, g ∈ Subgroup.zpowers σ')
    (hσσ' : ∀ s, algebraMap S S' (σ • s) = σ' • algebraMap S S' s) (hr : σ ^ r = 1)
    (hn : orderOf σ' = r * n) (δ : WithConv (H →ₐ[R] S)) :
    ↥(fixedSubgroup twist[R, S', A, σ', base[R, S, S'] δ]) ≃*
      ↥(Subgroup.centralizer {base[R, S, A] (act[R, S, σ].twistedNorm r δ) ^ n}) :=
  (tensorFixedSubgroupEquivCentralizer A hσ' (base[R, S, S'] δ)).trans <| .subgroupCongr <| by
    have h : (IsScalarTower.toAlgHom R S' A).comp (IsScalarTower.toAlgHom R S S') =
        IsScalarTower.toAlgHom R S A := by
      ext s
      simpa using (IsScalarTower.algebraMap_apply S S' A s).symm
    rw [hn, twistedNorm_mapValue_eq_mapValue_twistedNorm_pow hσσ' hr, map_pow, mapValue_mapValue, h]

/-- The isomorphism from the twisted centralizer over `S'` to the centralizer of `γ ^ n` is the
evaluation `G₀(A ⊗[R] S') → G₀(A)`. -/
@[simp]
theorem coe_tensorFixedSubgroupEquivCentralizerPow_apply (hσ' : ∀ g, g ∈ Subgroup.zpowers σ')
    (hσσ' : ∀ s, algebraMap S S' (σ • s) = σ' • algebraMap S S' s) (hr : σ ^ r = 1)
    (hn : orderOf σ' = r * n) (δ : WithConv (H →ₐ[R] S))
    (x : fixedSubgroup twist[R, S', A, σ', base[R, S, S'] δ]) :
    (tensorFixedSubgroupEquivCentralizerPow A hσ' hσσ' hr hn δ x : WithConv (H →ₐ[R] A)) =
      eval[R, S', A] x := by
  rw [tensorFixedSubgroupEquivCentralizerPow, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_tensorFixedSubgroupEquivCentralizer_apply]

end Monoid

/-- **Compatibility with the extension of coefficients.** Let `S` and `S'` be finite étale torsors
over `R` under cyclic groups with generators `σ` and `σ'`. Under the isomorphisms with `Z(γ)` and
`Z(γ ^ n)`, the map from the twisted centralizer of `δ` in `G₀(A ⊗[R] S)` to the one in
`G₀(A ⊗[R] S')` becomes the inclusion of `Z(γ)` in `Z(γ ^ n)`. -/
theorem tensorFixedSubgroupEquivCentralizerPow_fixedSubgroupMap [Group G]
    [MulSemiringAction G S] [SMulCommClass G R S] [Finite G] [Algebra.IsFiniteEtaleTorsor G R S]
    {σ : G} (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (hσ' : ∀ g, g ∈ Subgroup.zpowers σ')
    (hσσ' : ∀ s, algebraMap S S' (σ • s) = σ' • algebraMap S S' s)
    (hn : orderOf σ' = orderOf σ * n) (δ : WithConv (H →ₐ[R] S))
    (x : fixedSubgroup twist[R, S, A, σ, δ]) :
    (tensorFixedSubgroupEquivCentralizerPow A hσ' hσσ' (pow_orderOf_eq_one σ) hn δ
        (MonoidHom.fixedSubgroupMap _
          (AlgHom.mapValue_map_comp_innerTwist (.id R A)
            (AlgHom.ext fun s ↦ by simpa using hσσ' s) δ) x) :
        WithConv (H →ₐ[R] A)) =
      tensorFixedSubgroupEquivCentralizer A hσ δ x := by
  rw [coe_tensorFixedSubgroupEquivCentralizerPow_apply,
    coe_tensorFixedSubgroupEquivCentralizer_apply,
    MonoidHom.coe_fixedSubgroupMap_apply, mapValue_productMap_mapValue_map,
    AlgHom.mapValue_id, MonoidHom.id_apply]
  intro s
  rw [AlgHom.id_apply, IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply]

end Pow

end TauCeti.HopfAlgebra
