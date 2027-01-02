/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.OpenCell.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Centralizer
import TauCeti.RingTheory.Ideal.Quotient.Ker.Equiv

/-!
# The open cell of a group with root groups

Let `G` be a smooth affine group over a commutative ring `R` with connected geometric fibres, with a
split maximal torus `T` and a system of root groups `x_i : 𝔾ₐ → G` for a root datum `P`. Let `ψ` be
a cocharacter of `T` with `⟨α_i, ψ⟩ ≠ 0` for every root `α_i`. List the roots that pair negatively
with `ψ` as `f_1, …, f_m`, and those that pair positively as `e_1, …, e_n`, each in any order. This
file proves that multiplication

```text
𝔸ᵐ × T × 𝔸ⁿ → G,  (a, t, b) ↦ x_{f_1}(a_1) ⋯ x_{f_m}(a_m) · t · x_{e_1}(b_1) ⋯ x_{e_n}(b_n)
```

is an open immersion. Its image, the *open cell* `U⁻ × T × U⁺`, depends only on `ψ` and not on the
two orders. The cocharacter `2ρ^∨` of a base of `P` gives the open cell of the base, in which `e`
lists the positive roots and `f` the negative roots.

By `TauCeti.SplitMaximalTorus.RootGroups.unipotentAlgEquiv` the two outer factors are the subgroups
`U(-ψ)` and `U(ψ)`, and by
`leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_connectedSpace`, in the namespace
`TauCeti.SplitMaximalTorus.RootGroups`, the middle factor is the centralizer of `ψ`. So the open
cell is the dynamic big cell
`U(-ψ) × Z(ψ) × U(ψ)`, whose multiplication map is an open immersion. The identification
with the dynamic big cell does not need smoothness, only that the cotangent space at the identity is
projective. The uniqueness of the factorization and the description of the points of the open cell
need neither smoothness nor connectedness.

## Main declarations

* `TauCeti.SplitMaximalTorus.RootGroups.openCellCoordinateMap`: the homomorphism of coordinate rings
  of the multiplication map.
* `TauCeti.SplitMaximalTorus.RootGroups.toConv_comp_openCellCoordinateMap`: its value on points.
* `TauCeti.SplitMaximalTorus.RootGroups.baseChange_openCellCoordinateMap`: its compatibility with
  base change.
* `TauCeti.SplitMaximalTorus.RootGroups.rootProd_mul_mapDomain_mul_rootProd_inj`: the factors of a
  point of the open cell are unique.
* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mul_mapDomain_mul_rootPoints_inj`: the case of
  the three factors in `U₋ᵢ T Uᵢ` for one root.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_comp_openCellCoordinateMap_eq_iff`: the points of the
  open cell are the products of points of `U(-ψ)`, `T` and `U(ψ)`.
* `TauCeti.SplitMaximalTorus.RootGroups.isOpenImmersion_specMap_openCellCoordinateMap`: the
  multiplication map is an open immersion.
* `TauCeti.SplitMaximalTorus.RootGroups.range_specMap_openCellCoordinateMap`: its image does not
  depend on the orders.
* `TauCeti.SplitMaximalTorus.RootGroups.isOpenImmersion_specMap_openCellCoordinateMap_of_base`: the
  open cell of a base of the root datum.

## References

* B. Conrad, *Reductive group schemes*, Theorem 4.1.7 and Theorem 5.1.13.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Proposition 4.1.2 and
  Théorème 5.5.1.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Cocharacter WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {A : Type*} [CommRing A] [Algebra R A]
variable {m n : ℕ} {f : Fin m → ι} {e : Fin n → ι}
  {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}

/-! ### The multiplication map -/

variable (R r m n) in
/-- The coordinate ring of `𝔸ᵐ × T × 𝔸ⁿ`, for a split torus `T` of rank `r`. -/
abbrev OpenCellRing : Type u :=
  (MvPolynomial (Fin m) R ⊗[R]
    (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj) ⊗[R]
      MvPolynomial (Fin n) R

section FiniteType

variable [Algebra.FiniteType R H] {T : SplitMaximalTorus R H r} (D : T.RootGroups P)

variable (f e) in
/-- **The coordinate map of the open cell**: the homomorphism of coordinate rings of the map
`𝔸ᵐ × T × 𝔸ⁿ → G` that sends `(a, t, b)` to `x_{f 0}(a_0) x_{f 1}(a_1) ⋯ t x_{e 0}(b_0) ⋯`. -/
noncomputable def openCellCoordinateMap : H →ₐ[R] OpenCellRing R r m n :=
  (Algebra.TensorProduct.map ((Algebra.TensorProduct.map (D.rootProdCoordinateMap f)
    T.coordinateMap.hom.toAlgHom).comp (Bialgebra.comulAlgHom R H))
      (D.rootProdCoordinateMap e)).comp (Bialgebra.comulAlgHom R H)

/-- The coordinate map of the open cell is comultiplication, then comultiplication on the left
factor, followed by restriction to the three factors. -/
theorem openCellCoordinateMap_apply (h : H) :
    D.openCellCoordinateMap f e h =
      Algebra.TensorProduct.map ((Algebra.TensorProduct.map (D.rootProdCoordinateMap f)
        T.coordinateMap.hom.toAlgHom).comp (Bialgebra.comulAlgHom R H)) (D.rootProdCoordinateMap e)
          (Coalgebra.comul (R := R) h) := (rfl)

/-- **The open cell on points.** Composing a point `φ` of `𝔸ᵐ × T × 𝔸ⁿ` with the coordinate map of
the open cell multiplies, in the point group of `G`, the ordered products of root group points at
the two affine factors of `φ` and the point of `T` given by its middle factor. -/
theorem toConv_comp_openCellCoordinateMap (φ : OpenCellRing R r m n →ₐ[R] A) :
    toConv (φ.comp (D.openCellCoordinateMap f e)) =
      D.rootProd f (fun k ↦ φ ((.X k ⊗ₜ 1) ⊗ₜ 1)) *
        T.coordinateMap.hom.mapDomain (toConv ((φ.comp Algebra.TensorProduct.includeLeft).comp
          Algebra.TensorProduct.includeRight)) *
        D.rootProd e (fun k ↦ φ (1 ⊗ₜ .X k)) := by
  rw [openCellCoordinateMap, AlgHom.toConv_comp_map_comp_comulAlgHom,
    AlgHom.toConv_comp_map_comp_comulAlgHom, toConv_comp_rootProdCoordinateMap,
    toConv_comp_rootProdCoordinateMap, BialgHom.mapDomain_apply]
  simp only [Function.comp_def, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply]

/-! ### Base change -/

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

variable (R r m n) in
/-- The homomorphism from the coordinate ring of `𝔸ᵐ × T × 𝔸ⁿ` over `R` to that over an `R`-algebra
`S` that maps the coefficients of functions along `R → S`. -/
noncomputable def openCellRingMap : OpenCellRing R r m n →ₐ[R] OpenCellRing S r m n :=
  (Algebra.TensorProduct.mapOfCompatibleSMul S R R _ _).comp <| Algebra.TensorProduct.map
    ((Algebra.TensorProduct.mapOfCompatibleSMul S R R _ _).comp <| Algebra.TensorProduct.map
      (MvPolynomial.mapAlgHom (Algebra.ofId R S)) (MonoidAlgebra.mapAlgHom _ (Algebra.ofId R S)))
    (MvPolynomial.mapAlgHom (Algebra.ofId R S))

/-- On a product of functions on the three factors of `𝔸ᵐ × T × 𝔸ⁿ`, `openCellRingMap` maps the
coefficients of each factor. -/
-- Not `@[simp]`: `simp` does not find the left-hand side, because the carrier of the coordinate
-- ring of `T` is a projection of a bundled Hopf algebra. Use `rw`.
theorem openCellRingMap_tmul (p : MvPolynomial (Fin m) R)
    (t : (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj) (q : MvPolynomial (Fin n) R) :
    openCellRingMap R r m n S ((p ⊗ₜ t) ⊗ₜ q) =
      (MvPolynomial.map (algebraMap R S) p ⊗ₜ MonoidAlgebra.mapAlgHom _ (Algebra.ofId R S) t) ⊗ₜ
        MvPolynomial.map (algebraMap R S) q := by
  simp [openCellRingMap]

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The coordinate map of the open cell commutes with base change** `R → S`: for the root groups
of `G_S` it is the scalar extension of the coordinate map for `G`. -/
@[simp]
theorem baseChange_openCellCoordinateMap (s : S) (h : H) :
    (D.baseChange S).openCellCoordinateMap f e (s ⊗ₜ[R] h) =
      s • openCellRingMap R r m n S (D.openCellCoordinateMap f e h) := by
  -- At every point `φ` of the cell of `G_S` both sides are the product of the same three points.
  suffices key : ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
      (φ : OpenCellRing S r m n →ₐ[S] A),
      φ ((D.baseChange S).openCellCoordinateMap f e (s ⊗ₜ[R] h)) =
        s • φ (openCellRingMap R r m n S (D.openCellCoordinateMap f e h)) from
    key (OpenCellRing S r m n) (.id S _)
  intro A _ _ _ _ φ
  let φ' := (φ.restrictScalars R).comp (openCellRingMap R r m n S)
  have hφ' x : φ' x = φ (openCellRingMap R r m n S x) := by simp [φ']
  have hf k : φ' ((.X k ⊗ₜ 1) ⊗ₜ 1) = φ ((.X k ⊗ₜ 1) ⊗ₜ 1) := by
    rw [hφ', openCellRingMap_tmul]
    simp
  have he k : φ' (1 ⊗ₜ .X k) = φ (1 ⊗ₜ .X k) := by
    rw [hφ', Algebra.TensorProduct.one_def, openCellRingMap_tmul]
    simp [Algebra.TensorProduct.one_def]
  have ht : (T.baseChange S).coordinateMap.hom.mapDomain (toConv ((φ.comp
      Algebra.TensorProduct.includeLeft).comp Algebra.TensorProduct.includeRight)) =
      AlgHom.baseChangePointsMulEquiv (K := S) (T.coordinateMap.hom.mapDomain
        (toConv ((φ'.comp Algebra.TensorProduct.includeLeft).comp
          Algebra.TensorProduct.includeRight))) := by
    ext x
    have hx : φ' ((1 ⊗ₜ T.coordinateMap.hom x) ⊗ₜ 1) = _ :=
      (hφ' _).trans (congrArg φ (openCellRingMap_tmul S _ _ _))
    simp [hx, BialgHom.mapDomain_apply]
  have h₁ := (D.baseChange S).toConv_comp_openCellCoordinateMap (f := f) (e := e) φ
  have h₂ := D.toConv_comp_openCellCoordinateMap (f := f) (e := e) φ'
  simp only [hf, he] at h₂
  rw [ht, baseChange_rootProd, baseChange_rootProd, ← map_mul, ← map_mul, ← h₂] at h₁
  simpa [hφ'] using congr(($h₁).ofConv (s ⊗ₜ h))

end BaseChange

/-! ### Points -/

/-- **The factorization of a point of the open cell is unique.** Let the roots `α_{f k}` be distinct
and pair negatively with `ψ`, and let the roots `α_{e k}` be distinct and pair positively with `ψ`.
Then a product of root group points for `f`, a point of `T` and root group points for `e` determines
the parameters of the root group points and the point of `T`. -/
theorem rootProd_mul_mapDomain_mul_rootProd_inj (hf : Function.Injective f)
    (hneg : ∀ k, DiagonalizableGroup.pairing (.ofAdd (P.root (f k))) ψ < 0)
    (he : Function.Injective e)
    (hpos : ∀ k, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ)
    {a a' : Fin m → A} {b b' : Fin n → A}
    {t t' : WithConv ((DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj →ₐ[R] A)} :
    D.rootProd f a * T.coordinateMap.hom.mapDomain t * D.rootProd e b =
      D.rootProd f a' * T.coordinateMap.hom.mapDomain t' * D.rootProd e b' ↔
        a = a' ∧ t = t' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have hneg' k : 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (f k))) ψ⁻¹ := by
    simpa [DiagonalizableGroup.pairing_inv_right] using hneg k
  have hv a := D.rootProd_mem_unipotent hneg' (A := A) a
  rw [BialgHom.cocharacter_inv] at hv
  obtain ⟨h₁, h₂, h₃⟩ := eq_of_unipotent_mul_levi_mul_unipotent_eq (hv a) (hv a')
    (T.coordinateMap.hom.mapDomain_mem_levi_cocharacter ψ t)
    (T.coordinateMap.hom.mapDomain_mem_levi_cocharacter ψ t')
    (D.rootProd_mem_unipotent hpos b) (D.rootProd_mem_unipotent hpos b') h
  exact ⟨D.rootProd_injective hf hneg' h₁,
    BialgHom.mapDomain_injective_of_surjective _ T.surjective h₂, D.rootProd_injective he hpos h₃⟩

/-- **The factors of a product in `U₋ᵢ T Uᵢ` are unique**: the point `x_{-i}(b) t x_i(a)` determines
`a`, `b` and the point `t` of the torus. This is the uniqueness of the factorization for the coroot
of `i`, with one root on each side. -/
theorem rootPoints_mul_mapDomain_mul_rootPoints_inj (i : ι) {a a' b b' : A}
    {t t' : WithConv ((DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj →ₐ[R] A)} :
    D.rootPoints (P.reflectionPerm i i) (.ofAdd b) * T.coordinateMap.hom.mapDomain t *
        D.rootPoints i (.ofAdd a) =
      D.rootPoints (P.reflectionPerm i i) (.ofAdd b') * T.coordinateMap.hom.mapDomain t' *
        D.rootPoints i (.ofAdd a') ↔ b = b' ∧ t = t' ∧ a = a' := by
  have h := D.rootProd_mul_mapDomain_mul_rootProd_inj (f := ![P.reflectionPerm i i]) (e := ![i])
    (ψ := P.toLinearMap.coweightCocharacter (P.coroot i)) (Function.injective_of_subsingleton _)
    (by simp [P.toLinearMap.pairing_coweightCocharacter]) (Function.injective_of_subsingleton _)
    (by simp [P.toLinearMap.pairing_coweightCocharacter]) (a := ![b]) (a' := ![b'])
    (b := ![a]) (b' := ![a']) (t := t) (t' := t')
  simpa [rootProd_def] using h

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- **The points of the open cell**, with values in any `R`-algebra, are the products of a point of
`U(-ψ)`, a point of `T` and a point of `U(ψ)`. Here `f` lists the roots that pair negatively with
`ψ`, and `e` those that pair positively, each once. The description does not depend on the
orders. -/
theorem exists_comp_openCellCoordinateMap_eq_iff
    (hf : Set.BijOn f .univ {i | DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ < 0})
    (he : Set.BijOn e .univ {i | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ})
    {g : H →ₐ[R] A} :
    (∃ φ : OpenCellRing R r m n →ₐ[R] A, φ.comp (D.openCellCoordinateMap f e) = g) ↔
      ∃ v ∈ unipotent A (T.coordinateMap.hom.cocharacter ψ).oppositeCocharacter,
        ∃ t, ∃ u ∈ unipotent A (T.coordinateMap.hom.cocharacter ψ),
          v * T.coordinateMap.hom.mapDomain t * u = toConv g := by
  have hf' : Set.BijOn f .univ {i | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ⁻¹} := by
    simpa [DiagonalizableGroup.pairing_inv_right] using hf
  simp_rw [← BialgHom.cocharacter_inv, D.mem_unipotent_iff_exists_rootProd he,
    D.mem_unipotent_iff_exists_rootProd hf']
  constructor
  · rintro ⟨φ, rfl⟩
    rw [toConv_comp_openCellCoordinateMap]
    exact ⟨_, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, t, _, ⟨b, rfl⟩, h⟩
    refine ⟨Algebra.TensorProduct.lift (Algebra.TensorProduct.lift (MvPolynomial.aeval a) t.ofConv
      fun _ _ ↦ .all _ _) (MvPolynomial.aeval b) fun _ _ ↦ .all _ _, ?_⟩
    rw [← toConv_injective.eq_iff, toConv_comp_openCellCoordinateMap, ← h]
    simp

end FiniteType

/-! ### Comparison with the dynamic big cell -/

section DynamicBigCell

variable [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {T : SplitMaximalTorus R H r} (D : T.RootGroups P)
  (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))

variable (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0)
  (hf : Set.BijOn f .univ {i | DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ < 0})
  (he : Set.BijOn e .univ {i | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ})

/-- **Root coordinates on the dynamic big cell.** For a cocharacter `ψ` of `T` that pairs to a
nonzero integer with every root, `U(-ψ) × Z(ψ) × U(ψ)` is isomorphic to `𝔸ᵐ × T × 𝔸ⁿ` through the
products of root groups in the orders `f` and `e`. -/
noncomputable def openCellAlgEquiv :
    (T.coordinateMap.hom.cocharacter ψ).TripleBigCellRing ≃ₐ[R] OpenCellRing R r m n :=
  Algebra.TensorProduct.congr (Algebra.TensorProduct.congr
    ((Ideal.quotientEquivAlgOfEq R (by rw [BialgHom.cocharacter_inv])).trans
      (D.unipotentAlgEquiv (e := f) (ψ := ψ⁻¹)
        (by simpa [DiagonalizableGroup.pairing_inv_right] using hf)))
    (Ideal.quotientAlgEquivOfKerEq (f := T.coordinateMap.hom.toAlgHom)
      (by simpa using T.surjective) (by
      rw [D.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_connectedSpace hconn hψ,
        T.definingIdeal_eq_kerOfSurjective, HopfIdeal.kerOfSurjective_toIdeal])))
    (D.unipotentAlgEquiv he)

/-- The root coordinates of a product of restrictions of three functions on `G` to the factors
`U(-ψ)`, `Z(ψ)` and `U(ψ)`. -/
@[simp]
theorem openCellAlgEquiv_mk_tmul_mk_tmul_mk (x y z : H) :
    D.openCellAlgEquiv hconn hψ hf he
      ((Ideal.Quotient.mk _ x ⊗ₜ Ideal.Quotient.mk _ y) ⊗ₜ Ideal.Quotient.mk _ z) =
      (D.rootProdCoordinateMap f x ⊗ₜ T.coordinateMap.hom y) ⊗ₜ D.rootProdCoordinateMap e z := by
  simp only [openCellAlgEquiv, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    unipotentAlgEquiv_mk]
  rw [Ideal.quotientAlgEquivOfKerEq_mk, BialgHom.coe_toAlgHom]

/-- The inverse of the root coordinates on the dynamic big cell takes a product of pullbacks of
three functions on `G` to the product of their restrictions. -/
@[simp]
theorem openCellAlgEquiv_symm_tmul (x y z : H) :
    (D.openCellAlgEquiv hconn hψ hf he).symm
      ((D.rootProdCoordinateMap f x ⊗ₜ T.coordinateMap.hom y) ⊗ₜ D.rootProdCoordinateMap e z) =
      (Ideal.Quotient.mk _ x ⊗ₜ Ideal.Quotient.mk _ y) ⊗ₜ Ideal.Quotient.mk _ z := by
  rw [AlgEquiv.symm_apply_eq, openCellAlgEquiv_mk_tmul_mk_tmul_mk]

/-- In root coordinates, the multiplication map of the dynamic big cell is that of the open cell. -/
@[simp]
theorem openCellAlgEquiv_tripleBigCellCoordinateMap (h : H) :
    D.openCellAlgEquiv hconn hψ hf he
      ((T.coordinateMap.hom.cocharacter ψ).tripleBigCellCoordinateMap h) =
      D.openCellCoordinateMap f e h := by
  let E : (T.coordinateMap.hom.cocharacter ψ).TripleBigCellRing →ₐ[R] OpenCellRing R r m n :=
    (D.openCellAlgEquiv hconn hψ hf he).toAlgHom
  suffices E.comp (T.coordinateMap.hom.cocharacter ψ).tripleBigCellCoordinateMap =
    D.openCellCoordinateMap f e from congr($this h)
  -- Both sides are products of three points, which agree on the images of functions on `G`.
  have hE (x y z : H) := D.openCellAlgEquiv_mk_tmul_mk_tmul_mk hconn hψ hf he x y z
  have h₁ := (T.coordinateMap.hom.cocharacter ψ).toConv_comp_tripleBigCellCoordinateMap
    (A := OpenCellRing R r m n) E
  have h₂ := D.toConv_comp_openCellCoordinateMap (A := OpenCellRing R r m n) (f := f) (e := e)
    (.id R _)
  have hf₂ : (fun k ↦ AlgHom.id R (OpenCellRing R r m n) ((MvPolynomial.X k ⊗ₜ 1) ⊗ₜ 1)) =
      (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft :
        _ →ₐ[R] OpenCellRing R r m n) ∘ MvPolynomial.X := by
    ext1 k
    simp
  have he₂ : (fun k ↦ AlgHom.id R (OpenCellRing R r m n) (1 ⊗ₜ MvPolynomial.X k)) =
      (Algebra.TensorProduct.includeRight : _ →ₐ[R] OpenCellRing R r m n) ∘ MvPolynomial.X := by
    ext1 k
    simp
  rw [AlgHom.id_comp, hf₂, he₂, ← toConv_comp_rootProdCoordinateMap,
    ← toConv_comp_rootProdCoordinateMap] at h₂
  refine toConv_injective (h₁.trans (.trans ?_ h₂.symm))
  congr 1
  · congr 1
    · ext x
      simpa [E] using hE x 1 1
    · ext x
      simpa [E] using hE 1 x 1
  · ext x
    simpa [E, Algebra.TensorProduct.one_def] using hE 1 1 x

include hconn hψ hf he

/-- The multiplication map of the open cell is an isomorphism followed by the multiplication map of
the dynamic big cell. -/
private theorem exists_iso_specMap_openCellCoordinateMap :
    ∃ E : Spec (CommRingCat.of (OpenCellRing R r m n)) ≅
        Spec (CommRingCat.of (T.coordinateMap.hom.cocharacter ψ).TripleBigCellRing),
      Spec.map (CommRingCat.ofHom (S := OpenCellRing R r m n)
        (D.openCellCoordinateMap f e).toRingHom) = E.hom ≫
        Spec.map (CommRingCat.ofHom (S := (T.coordinateMap.hom.cocharacter ψ).TripleBigCellRing)
          (T.coordinateMap.hom.cocharacter ψ).tripleBigCellCoordinateMap.toRingHom) := by
  refine ⟨Scheme.Spec.mapIso
    (D.openCellAlgEquiv hconn hψ hf he).toRingEquiv.toCommRingCatIso.op, ?_⟩
  rw [Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op,
    RingEquiv.toCommRingCatIso_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  simp

/-- **The open cell does not depend on the orders of the roots**: its underlying open subset is that
of the dynamic big cell `U(-ψ) × Z(ψ) × U(ψ)` of the cocharacter `ψ`. -/
theorem range_specMap_openCellCoordinateMap :
    Set.range (Spec.map (CommRingCat.ofHom (S := OpenCellRing R r m n)
      (D.openCellCoordinateMap f e).toRingHom)) =
      Set.range (Spec.map (CommRingCat.ofHom
        (S := (T.coordinateMap.hom.cocharacter ψ).TripleBigCellRing)
        (T.coordinateMap.hom.cocharacter ψ).tripleBigCellCoordinateMap.toRingHom)) := by
  obtain ⟨E, hE⟩ := D.exists_iso_specMap_openCellCoordinateMap hconn hψ hf he
  rw [hE, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact E.hom.surjective.range_comp _

end DynamicBigCell

/-! ### The open immersion -/

section OpenImmersion

variable [Algebra.Smooth R H] {T : SplitMaximalTorus R H r} (D : T.RootGroups P)
  (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))

include hconn

/-- **The open cell.** Let `G` be a smooth affine group over a commutative ring `R` with connected
geometric fibres, with root groups `x_i` for a split maximal torus `T`. Let `ψ` be a cocharacter of
`T` that pairs to a nonzero integer with every root. Let `f` list the roots that pair negatively
with `ψ`, and `e` those that pair positively, each once and in any order. Then multiplication
`(a, t, b) ↦ x_{f 0}(a_0) x_{f 1}(a_1) ⋯ t x_{e 0}(b_0) ⋯` is an open immersion
`𝔸ᵐ × T × 𝔸ⁿ → G`. -/
theorem isOpenImmersion_specMap_openCellCoordinateMap
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0)
    (hf : Set.BijOn f .univ {i | DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ < 0})
    (he : Set.BijOn e .univ {i | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ}) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (S := OpenCellRing R r m n)
      (D.openCellCoordinateMap f e).toRingHom)) := by
  obtain ⟨E, hE⟩ := D.exists_iso_specMap_openCellCoordinateMap hconn hψ hf he
  have := (T.coordinateMap.hom.cocharacter ψ).isOpenImmersion_specMap_tripleBigCellCoordinateMap
  rw [hE]
  infer_instance

/-- **The open cell of a base.** Let `G` be a smooth affine group over a commutative ring `R` with
connected geometric fibres, with root groups `x_i` for a split maximal torus `T` and a root datum
`P`. Let `f` list the negative roots and `e` the positive roots for a base of `P`, each once and in
any order. Then multiplication `U⁻ × T × U⁺ → G`, in the coordinates given by the products of root
groups in these orders, is an open immersion. -/
theorem isOpenImmersion_specMap_openCellCoordinateMap_of_base (b : P.Base)
    (hf : Set.BijOn f .univ (negRoots P b))
    (he : Set.BijOn e .univ (posRoots P b)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (S := OpenCellRing R r m n)
      (D.openCellCoordinateMap f e).toRingHom)) := by
  -- The two sequences exhaust the roots, so there are finitely many.
  have : Finite ι := Set.finite_univ_iff.mp <| ((Set.finite_univ.image e).union
    (Set.finite_univ.image f)).subset fun i _ ↦ by
      rw [he.image_eq, hf.image_eq]
      exact mem_posRoots_or_mem_negRoots P b i
  refine D.isOpenImmersion_specMap_openCellCoordinateMap hconn (ψ := P.twoWeylCocharacter b)
    (P.pairing_ofAdd_root_twoWeylCocharacter_ne_zero b) ?_ ?_
  · simpa only [P.pairing_ofAdd_root_twoWeylCocharacter_neg_iff b, Set.ofPred_mem_eq] using hf
  · simpa only [P.pairing_ofAdd_root_twoWeylCocharacter_pos_iff b, Set.ofPred_mem_eq] using he

end OpenImmersion

end TauCeti.SplitMaximalTorus.RootGroups
