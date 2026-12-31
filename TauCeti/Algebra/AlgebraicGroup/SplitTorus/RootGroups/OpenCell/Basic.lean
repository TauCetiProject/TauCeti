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
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RegularCocharacter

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
`TauCeti.SplitMaximalTorus.RootGroups.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal` the
middle factor is the centralizer of `ψ`. So the open cell is the dynamic big cell
`U(-ψ) × Z(ψ) × U(ψ)`, whose multiplication map is an open immersion. The uniqueness of the
factorization and the description of the points of the open cell need neither smoothness nor
connectedness.

## Main declarations

* `TauCeti.SplitMaximalTorus.RootGroups.openCellCoordinateMap`: the homomorphism of coordinate rings
  of the multiplication map.
* `TauCeti.SplitMaximalTorus.RootGroups.toConv_comp_openCellCoordinateMap`: its value on points.
* `TauCeti.SplitMaximalTorus.RootGroups.rootProd_mul_mapDomain_mul_rootProd_inj`: the factors of a
  point of the open cell are unique.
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
  rw [openCellCoordinateMap, ← AlgHom.comp_assoc, AlgHom.toConv_comp_comulAlgHom]
  simp only [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight]
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, AlgHom.toConv_comp_comulAlgHom]
  simp only [AlgHom.comp_assoc, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight]
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc φ,
    toConv_comp_rootProdCoordinateMap, toConv_comp_rootProdCoordinateMap,
    BialgHom.mapDomain_apply, ofConv_toConv]
  simp only [AlgHom.comp_assoc]
  -- Both sides evaluate `φ` at the same elements of the tensor product.
  rfl

/-! ### Points -/

section Points

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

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

end Points

end FiniteType

/-! ### The open immersion -/

section OpenImmersion

variable [Algebra.Smooth R H] {T : SplitMaximalTorus R H r} (D : T.RootGroups P)
  (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))

section Cocharacter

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
    ((Ideal.quotientEquivAlgOfEq R (by
        rw [D.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hconn hψ,
          T.definingIdeal_eq_kerOfSurjective, HopfIdeal.kerOfSurjective_toIdeal])).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := T.coordinateMap.hom.toAlgHom) T.surjective)))
    (D.unipotentAlgEquiv he)

/-- In root coordinates, the multiplication map of the dynamic big cell is that of the open cell. -/
@[simp]
theorem openCellAlgEquiv_tripleBigCellCoordinateMap (h : H) :
    D.openCellAlgEquiv hconn hψ hf he
      ((T.coordinateMap.hom.cocharacter ψ).tripleBigCellCoordinateMap h) =
      D.openCellCoordinateMap f e h := by
  rw [← AlgHom.toLinearMap_apply, BialgHom.tripleBigCellCoordinateMap_toLinearMap,
    LinearMap.comp_apply, openCellCoordinateMap_apply]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, LinearMap.comp_apply,
      AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, openCellAlgEquiv,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    congr 1
    · induction Coalgebra.comul (R := R) x using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | tmul x y => exact congrArg (· ⊗ₜ T.coordinateMap.hom y) (D.unipotentAlgEquiv_mk _ x)
    · exact D.unipotentAlgEquiv_mk he y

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
  refine Eq.trans ?_ (Spec.map_comp _ _)
  congr 1
  ext x
  exact (D.openCellAlgEquiv_tripleBigCellCoordinateMap hconn hψ hf he x).symm

/-- **The open cell.** Let `G` be a smooth affine group over a commutative ring `R` with connected
geometric fibres, with root groups `x_i` for a split maximal torus `T`. Let `ψ` be a cocharacter of
`T` that pairs to a nonzero integer with every root. Let `f` list the roots that pair negatively
with `ψ`, and `e` those that pair positively, each once and in any order. Then multiplication
`(a, t, b) ↦ x_{f 0}(a_0) x_{f 1}(a_1) ⋯ t x_{e 0}(b_0) ⋯` is an open immersion
`𝔸ᵐ × T × 𝔸ⁿ → G`. -/
theorem isOpenImmersion_specMap_openCellCoordinateMap :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (S := OpenCellRing R r m n)
      (D.openCellCoordinateMap f e).toRingHom)) := by
  obtain ⟨E, hE⟩ := D.exists_iso_specMap_openCellCoordinateMap hconn hψ hf he
  have := (T.coordinateMap.hom.cocharacter ψ).isOpenImmersion_specMap_tripleBigCellCoordinateMap
  rw [hE]
  infer_instance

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

end Cocharacter

include hconn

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
