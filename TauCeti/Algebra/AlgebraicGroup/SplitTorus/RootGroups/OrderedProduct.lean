/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.BigOperators.Group.List.OfFn
import TauCeti.RingTheory.MvPolynomial.DualNumber

/-!
# Ordered products of root groups

Let `x_i : 𝔾ₐ → G` be a system of root groups for a split maximal torus `T` of an affine group `G`
over a commutative ring `R`. For a finite sequence `e_1, …, e_n` of indices of roots, the product
map

```text
𝔸ⁿ → G,  (a_1, …, a_n) ↦ x_{e_1}(a_1) ⋯ x_{e_n}(a_n)
```

is a morphism of schemes, in general not a homomorphism. This file defines it on points and on
coordinate rings, and computes its value and its differential at the origin: the linear part of the
pullback of a function `h` is given by the values of the root vectors `X_{e_k}` at `h`.

## Main declarations

* `TauCeti.SplitMaximalTorus.RootGroups.rootProd`: the ordered product of root group points.
* `TauCeti.SplitMaximalTorus.RootGroups.rootProd_inr`: the differential of the ordered product.
* `TauCeti.SplitMaximalTorus.RootGroups.mapDomain_mul_rootProd`: the torus acts on an ordered
  product through the roots.
* `TauCeti.SplitMaximalTorus.RootGroups.rootProdCoordinateMap`: the homomorphism of coordinate rings
  `R[G] → R[X_1, …, X_n]` of the product map.
* `TauCeti.SplitMaximalTorus.RootGroups.toConv_comp_rootProdCoordinateMap`: on points this
  homomorphism is the ordered product.
* `TauCeti.SplitMaximalTorus.RootGroups.coeff_single_rootProdCoordinateMap`: the linear coefficients
  of the pullback of a function.
* `TauCeti.SplitMaximalTorus.RootGroups.baseChange_rootProd` and
  `TauCeti.SplitMaximalTorus.RootGroups.baseChange_rootProdCoordinateMap`: compatibility with base
  change, on points and on coordinate rings.

## References

* B. Conrad, *Reductive group schemes*, §5.1.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §5.5.
-/

public section

open TauCeti.AdditiveGroup WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {A : Type*} [CommRing A] [Algebra R A] {n : ℕ} (e : Fin n → ι)

/-- **The ordered product of root group points** `x_{e 0}(a 0) x_{e 1}(a 1) ⋯`, for a finite
sequence `e` of indices of roots. -/
noncomputable def rootProd (a : Fin n → A) : WithConv (H →ₐ[R] A) :=
  (List.ofFn fun k ↦ D.rootPoints (e k) (.ofAdd (a k))).prod

/-- The ordered product of root group points as the product of a list. -/
theorem rootProd_def (a : Fin n → A) :
    D.rootProd e a = (List.ofFn fun k ↦ D.rootPoints (e k) (.ofAdd (a k))).prod := (rfl)

/-- The first factor of an ordered product of root group points can be split off. -/
theorem rootProd_succ (e : Fin (n + 1) → ι) (a : Fin (n + 1) → A) :
    D.rootProd e a =
      D.rootPoints (e 0) (.ofAdd (a 0)) * D.rootProd (fun k ↦ e k.succ) fun k ↦ a k.succ := by
  rw [rootProd_def, List.ofFn_succ, List.prod_cons, rootProd_def]

/-- The ordered product for a concatenation of two sequences is the product of the two ordered
products. -/
@[simp]
theorem rootProd_append {m : ℕ} (e : Fin m → ι) (f : Fin n → ι) (a : Fin m → A) (b : Fin n → A) :
    D.rootProd (Fin.append e f) (Fin.append a b) = D.rootProd e a * D.rootProd f b := by
  have h : (fun k ↦ D.rootPoints (Fin.append e f k) (.ofAdd (Fin.append a b k))) =
      Fin.append (fun k ↦ D.rootPoints (e k) (.ofAdd (a k)))
        fun k ↦ D.rootPoints (f k) (.ofAdd (b k)) :=
    funext <| Fin.addCases (by simp) (by simp)
  rw [rootProd_def, h, List.ofFn_fin_append, List.prod_append, rootProd_def, rootProd_def]

/-- **The differential of the ordered product**: with parameters `ε v_k` the ordered product is the
dual-number point `1 + ε ∑ v_k X_{e k}`. -/
theorem rootProd_inr (v : Fin n → R) :
    D.rootProd e (fun k ↦ (TrivSqZeroExt.inr (v k) : DualNumber R)) =
      (∑ k, v k • D.rootVector (e k)).dualNumberPoint := by
  rw [← List.sum_ofFn, List.dualNumberPoint_sum, List.map_ofFn, rootProd_def]
  simp only [Function.comp_def, dualNumberPoint_smul_rootVector]

/-- **The torus acts on an ordered product of root groups through the roots**:
`t x_{e 0}(a_0) x_{e 1}(a_1) ⋯ = x_{e 0}(α_{e 0}(t) a_0) x_{e 1}(α_{e 1}(t) a_1) ⋯ t`. -/
theorem mapDomain_mul_rootProd
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A))
    (a : Fin n → A) :
    T.coordinateMap.hom.mapDomain t * D.rootProd e a =
      D.rootProd e (fun k ↦ t.ofConv (MonoidAlgebra.single (.ofAdd (P.root (e k))) 1) * a k) *
        T.coordinateMap.hom.mapDomain t := by
  induction n with
  | zero => simp [rootProd_def]
  | succ n ih =>
    rw [rootProd_succ, rootProd_succ, ← mul_assoc, mapDomain_mul_rootPoints, mul_assoc, ih,
      mul_assoc]

/-- Ordered products of root group points are natural in the ring of values. -/
theorem mapValue_rootProd {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (a : Fin n → A) :
    AlgHom.mapValue φ (D.rootProd e a) = D.rootProd e (φ ∘ a) := by
  simp only [rootProd_def, map_list_prod, List.map_ofFn, Function.comp_def, mapValue_rootPoints]

/-- The ordered product at the origin is the identity. -/
@[simp]
theorem rootProd_zero : D.rootProd e (0 : Fin n → A) = 1 := by
  simp [rootProd_def]

/-- The restriction of the ordered product to a coordinate axis is the root group of this axis. -/
@[simp]
theorem rootProd_single (k : Fin n) (a : A) :
    D.rootProd e (Pi.single k a) = D.rootPoints (e k) (.ofAdd a) := by
  have h : (fun l ↦ D.rootPoints (e l) (.ofAdd ((Pi.single k a : Fin n → A) l))) =
      Pi.mulSingle k (D.rootPoints (e k) (.ofAdd a)) := by
    funext l
    obtain rfl | hl := eq_or_ne l k <;> simp [*]
  rw [rootProd_def, h, List.prod_ofFn_mulSingle]

/-- **Ordered products of root groups commute with base change** `R → S`, under the identification
of the points of `G` and of `G_S` with values in an `S`-algebra. -/
theorem baseChange_rootProd [Module.Projective R (Bialgebra.CotangentSpace R H)] (S : Type u)
    [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A] (a : Fin n → A) :
    (D.baseChange S).rootProd e a =
      AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (D.rootProd e a) := by
  rw [rootProd_def, rootProd_def, map_list_prod, List.map_ofFn]
  congr 2
  exact funext fun k ↦ D.baseChange_rootPoints S (e k) _

/-- **The coordinate map of an ordered product of root groups**: the homomorphism from the
coordinate ring of `G` to `R[X_0, …, X_{n-1}]` that corresponds to the map
`(a_k) ↦ x_{e 0}(a_0) x_{e 1}(a_1) ⋯`. -/
noncomputable def rootProdCoordinateMap : H →ₐ[R] MvPolynomial (Fin n) R :=
  (D.rootProd e MvPolynomial.X).ofConv

/-- The coordinate map of the ordered product is its value at the universal point. -/
theorem toConv_rootProdCoordinateMap :
    toConv (D.rootProdCoordinateMap e) = D.rootProd e MvPolynomial.X := (rfl)

/-- Composing a point `f` of affine space with the coordinate map of the ordered product gives the
ordered product at the coordinates of `f`. -/
theorem toConv_comp_rootProdCoordinateMap (f : MvPolynomial (Fin n) R →ₐ[R] A) :
    toConv (f.comp (D.rootProdCoordinateMap e)) = D.rootProd e (f ∘ MvPolynomial.X) := by
  rw [← mapValue_rootProd, AlgHom.mapValue_apply, rootProdCoordinateMap]

/-- **The coordinate map of an ordered product commutes with base change** `R → S`: for the root
groups of `G_S` it is the scalar extension of the coordinate map for `G`. -/
@[simp]
theorem baseChange_rootProdCoordinateMap [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (S : Type u) [CommRing S] [Algebra R S] (s : S) (h : H) :
    (D.baseChange S).rootProdCoordinateMap e (s ⊗ₜ[R] h) =
      s • MvPolynomial.map (algebraMap R S) (D.rootProdCoordinateMap e h) := by
  have h₁ := D.toConv_comp_rootProdCoordinateMap e (MvPolynomial.mapAlgHom (Algebra.ofId R S))
  have hX : MvPolynomial.mapAlgHom (Algebra.ofId R S) ∘ MvPolynomial.X =
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) S) := by
    ext1 k
    simp
  have h₂ := D.baseChange_rootProd e S (MvPolynomial.X (R := S))
  rw [← toConv_rootProdCoordinateMap, ← hX, ← h₁] at h₂
  simpa using congr(($h₂).ofConv (s ⊗ₜ h))

/-- The value at the origin of the pullback of a function `h` on `G` is the value of `h` at the
identity. -/
@[simp]
theorem constantCoeff_rootProdCoordinateMap (h : H) :
    MvPolynomial.constantCoeff (D.rootProdCoordinateMap e h) = Coalgebra.counit (R := R) h := by
  have := congr(($(D.toConv_comp_rootProdCoordinateMap e
    (MvPolynomial.aeval (0 : Fin n → R)))).ofConv h)
  simpa [Function.comp_def, MvPolynomial.aeval_zero, ← Pi.zero_def] using this

/-- **The linear part of an ordered product of root groups.** The coefficient of `X_k` in the
pullback of a function `h` on `G` is the linear coefficient of `h ∘ x_{e k}`, which is the value of
the root vector `X_{e k}` at `h`. -/
@[simp]
theorem coeff_single_rootProdCoordinateMap (k : Fin n) (h : H) :
    (D.rootProdCoordinateMap e h).coeff (Finsupp.single k 1) =
      coeff R 1 ((D.rootHom (e k)).hom h) := by
  -- Evaluate at the point of the `k`-th axis with coordinate `ε` in the dual numbers.
  have hX : (MvPolynomial.aeval (R := R) (Pi.single k (DualNumber.eps : DualNumber R))) ∘
      MvPolynomial.X = Pi.single k DualNumber.eps := by
    ext1 l
    simp
  have hε : D.rootPoints (e k) (.ofAdd (DualNumber.eps : DualNumber R)) =
      (D.rootVector (e k)).dualNumberPoint := by
    rw [DualNumber.eps, ← dualNumberPoint_smul_rootVector, one_smul]
  have h₁ := D.toConv_comp_rootProdCoordinateMap e
    (MvPolynomial.aeval (Pi.single k (DualNumber.eps : DualNumber R)))
  rw [hX, rootProd_single, hε] at h₁
  have h₂ := congr(TrivSqZeroExt.snd (($h₁).ofConv h))
  rw [← D.cotangentLinearEquiv_symm_rootVector_apply_cotangentMap,
    ← Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]
  refine .trans ?_ (TrivSqZeroExt.snd_inr R _)
  simpa [MvPolynomial.aeval_single_eps, TrivSqZeroExt.algebraMap_eq_inl',
    Derivation.dualNumberPoint_apply] using h₂

end TauCeti.SplitMaximalTorus.RootGroups
