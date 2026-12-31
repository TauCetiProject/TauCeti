/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.AlgebraicGroup.NormTorus.Basic
public import TauCeti.RingTheory.Norm.CharP

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Points
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Coordinates on the Weil restriction of the multiplicative group

Let `B` be a commutative `A`-algebra with a finite basis `b`. A point of `Res_{B/A} 𝔾ₘ` over a
commutative `A`-algebra `R` is a unit `∑ᵢ bᵢ ⊗ xᵢ` of `B ⊗[A] R`
(`TauCeti.Algebra.WeilRestriction.multiplicativeGroupPoints`). An element of `B ⊗[A] R` is a unit
exactly when its norm over `R` is (`Algebra.isUnit_norm_iff`), and this norm is the norm form
`N = Norm(∑ᵢ Xᵢ ⊗ bᵢ) ∈ A[X]` of `B` evaluated at the coordinates `x`. Hence `Res_{B/A} 𝔾ₘ` is the
open complement of the hypersurface `N = 0` in the affine space of `B`:

```text
Res_{B/A} 𝔾ₘ ≅ Spec A[X][1 / N],
```

where `A[X]` is the polynomial ring on the coordinates `Xᵢ`. The isomorphism sends the `i`-th
coefficient of the universal point to `Xᵢ`, and the norm morphism `Res_{B/A} 𝔾ₘ → 𝔾ₘ` becomes `N`
in these coordinates.

Let `k` be a field of characteristic `p` and `B` an algebra with power basis
`1, α, …, α ^ (p - 1)` such that `α ^ p = a ∈ k`, for instance the purely inseparable extension
`K = k(a ^ (1 / p))` when `a` is not a `p`-th power. Then the norm form is the diagonal form
`N = ∑ᵢ aⁱ Xᵢ ^ p` (`PowerBasis.norm_sum_X_tmul_gen_pow`), so

```text
Res_{K/k} 𝔾ₘ ≅ Spec k[X₀, …, X_{p-1}][1 / ∑ᵢ aⁱ Xᵢ ^ p],
```

and the points over `R` are the tuples `x` for which `∑ᵢ aⁱ xᵢ ^ p` is a unit of `R`. Moreover the
`p`-th power of every point is the image of its norm under the diagonal `𝔾ₘ → Res_{K/k} 𝔾ₘ`: the
`p`-th power endomorphism of `Res_{K/k} 𝔾ₘ` factors through the norm to `𝔾ₘ`. The statements
allow any exponential characteristic `p`; in characteristic zero they concern only `B = k`.

## Main declarations

In the namespace `TauCeti.Algebra.WeilRestriction`:

* `isUnit_sum_tmul_iff`: `∑ᵢ bᵢ ⊗ xᵢ` is a unit exactly when `N(x)` is.
* `multiplicativeGroupUnitEquiv`: the coordinate algebra of the Weil restriction
  is the unit-group localization at the generic norm.
* `multiplicativeGroupPoints_comp_multiplicativeGroupUnitEquiv`: this isomorphism
  preserves the unit classified by a point.
* `eq_of_forall_algHom_apply_eq`, `algHom_ext_basePoints`, `bialgHom_ext_of_forall_mapDomain_eq`:
  over an infinite field, the rational points of `Res_{B/A} 𝔾ₘ` separate functions, so they
  determine the homomorphisms out of it.
* `multiplicativeGroupAlgEquiv`: **`Res_{B/A} 𝔾ₘ ≅ Spec A[X][1 / N]`**, for every localization of
  `A[X]` away from the norm form `N`.
* `multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquiv`: the point attached to a
  homomorphism `g` out of `A[X][1 / N]` is the unit `∑ᵢ bᵢ ⊗ g(Xᵢ)`.
* `multiplicativeGroupAlgEquiv_universalCoefficient`: the `i`-th coefficient of the universal point
  is sent to `Xᵢ`.
* `multiplicativeGroupAlgEquiv_normHom`: the norm morphism `Res_{B/A} 𝔾ₘ → 𝔾ₘ` is the norm form in
  these coordinates.
* `multiplicativeGroupAlgEquivOfPowerBasis`: **`Res_{K/k} 𝔾ₘ ≅ Spec k[X][1 / ∑ᵢ aⁱ Xᵢ ^ p]`**
  for `K = k(a ^ (1 / p))`, characterized by
  `multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquivOfPowerBasis`,
  `multiplicativeGroupAlgEquivOfPowerBasis_universalCoefficient` and
  `multiplicativeGroupAlgEquivOfPowerBasis_symm_algebraMap_X`.
* `multiplicativeGroupAlgEquivOfPowerBasis_normHom`: in these coordinates the norm morphism is
  `∑ᵢ aⁱ Xᵢ ^ p`.

In the namespace `PowerBasis`:

* `isUnit_sum_gen_pow_tmul_iff`: for `α ^ p = a` in characteristic `p`, `∑ᵢ αⁱ ⊗ xᵢ` is a unit
  exactly when `∑ᵢ aⁱ xᵢ ^ p` is.
* `pow_char_eq_unitsMap_norm`: in this situation the `p`-th power of a point is the diagonal
  image of its norm.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §1.1 and §A.5.
* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open MvPolynomial WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.Algebra.WeilRestriction

section UnitGroup

variable {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B] [Finite ι] (b : Module.Basis ι A B)

open TauCeti.UnitGroup

/-- The point `f` of `Res_{B/A} 𝔾ₘ` is the image under `f` of the universal unit. -/
private theorem map_multiplicativeGroupPoints_id {R : Type*} [CommRing R] [Algebra A R]
    (f : WeilRestriction A B B[T;T⁻¹] →ₐ[A] R) :
    Units.map (Algebra.TensorProduct.map (.id A B) f : B ⊗[A] _ →* B ⊗[A] R)
      (multiplicativeGroupPoints A B _ (toConv (.id A _))) =
        multiplicativeGroupPoints A B R (toConv f) := by
  have h := multiplicativeGroupPoints_naturality f (toConv (.id A (WeilRestriction A B B[T;T⁻¹])))
  rw [ofConv_toConv, AlgHom.comp_id] at h
  -- `B ⊗[A] f` as a map of `A`-algebras and as a map of `B`-algebras are the same function
  exact h.symm

private theorem bijective_map_multiplicativeGroupPoints_id (R : Type*) [CommRing R] [Algebra A R] :
    Function.Bijective fun f : WeilRestriction A B B[T;T⁻¹] →ₐ[A] R ↦
      Units.map (Algebra.TensorProduct.map (.id A B) f : B ⊗[A] _ →* B ⊗[A] R)
        (multiplicativeGroupPoints A B _ (toConv (.id A _))) := by
  simp only [map_multiplicativeGroupPoints_id]
  exact (multiplicativeGroupPoints A B R).bijective.comp (WithConv.equiv _).symm.bijective

/-- The coordinate algebra of `Res_{B/A} 𝔾ₘ` is isomorphic as an `A`-algebra to the
coordinate ring `A[X][1 / N]` of the unit group in the basis `b`, where `N` is its norm form. -/
noncomputable def multiplicativeGroupUnitEquiv :
    WeilRestriction A B B[T;T⁻¹] ≃ₐ[A] CoordinateRing b :=
  algEquivOfUniversalUnit b (multiplicativeGroupPoints A B _ (toConv (.id A _)))
    (bijective_map_multiplicativeGroupPoints_id _).1
    (bijective_map_multiplicativeGroupPoints_id _).2

/-- Pullback along the coordinate comparison preserves the unit classified by a point. -/
theorem multiplicativeGroupPoints_comp_multiplicativeGroupUnitEquiv
    {R : Type*} [CommRing R] [Algebra A R] (f : CoordinateRing b →ₐ[A] R) :
    multiplicativeGroupPoints A B R
      (toConv (f.comp (multiplicativeGroupUnitEquiv b).toAlgHom)) = pointsEquiv b R f := by
  rw [← map_multiplicativeGroupPoints_id, multiplicativeGroupUnitEquiv,
    map_comp_algEquivOfUniversalUnit]

/-- **Rational points of `Res_{B/K} 𝔾ₘ` separate functions.** For a finite commutative algebra `B`
over an infinite field `K`, two functions on `Res_{B/K} 𝔾ₘ` with the same value at every rational
point are equal. -/
theorem eq_of_forall_algHom_apply_eq {K B : Type*} [Field K] [Infinite K] [CommRing B]
    [Algebra K B] [Module.Finite K B] {x y : WeilRestriction K B B[T;T⁻¹]}
    (h : ∀ g : WeilRestriction K B B[T;T⁻¹] →ₐ[K] K, g x = g y) : x = y := by
  let b := Module.Free.chooseBasis K B
  exact (multiplicativeGroupUnitEquiv b).injective <|
    eq_of_forall_algHom_apply_eq_of_away b.normForm fun g ↦
      h (g.comp (multiplicativeGroupUnitEquiv b).toAlgHom)

/-- **Maps out of `Res_{B/K} 𝔾ₘ` are determined by the rational points.** For a finite commutative
algebra `B` over an infinite field `K`, two `K`-algebra homomorphisms into the coordinate algebra
of `Res_{B/K} 𝔾ₘ` are equal if they agree after evaluation at the rational point of every unit `u`
of `B`. -/
theorem algHom_ext_basePoints {K B H : Type*} [Field K] [Infinite K] [CommRing B]
    [Algebra K B] [Module.Finite K B] [Semiring H] [Algebra K H]
    {f g : H →ₐ[K] WeilRestriction K B B[T;T⁻¹]}
    (h : ∀ u : Bˣ, ((basePointsMulEquiv K B B[T;T⁻¹]).symm (toConv (laurentEval u))).ofConv.comp f =
      ((basePointsMulEquiv K B B[T;T⁻¹]).symm (toConv (laurentEval u))).ofConv.comp g) :
    f = g := by
  refine AlgHom.ext fun x ↦ eq_of_forall_algHom_apply_eq fun p ↦ ?_
  obtain ⟨u, hu⟩ := MultiplicativeGroup.pointsMulEquiv.symm.surjective
    (basePointsMulEquiv K B B[T;T⁻¹] (toConv p))
  rw [MultiplicativeGroup.pointsMulEquiv_symm_apply] at hu
  have h := DFunLike.congr_fun (h u) x
  rwa [hu, MulEquiv.symm_apply_apply] at h

/-- **A homomorphism from `Res_{B/K} 𝔾ₘ` is determined by its effect on rational points**, for a
finite commutative algebra `B` over an infinite field `K`. -/
theorem bialgHom_ext_of_forall_mapDomain_eq {K B H : Type*} [Field K] [Infinite K] [CommRing B]
    [Algebra K B] [Module.Finite K B] [Semiring H] [Bialgebra K H]
    {f g : H →ₐc[K] WeilRestriction K B B[T;T⁻¹]}
    (h : ∀ p : WithConv (WeilRestriction K B B[T;T⁻¹] →ₐ[K] K),
      BialgHom.mapDomain f p = BialgHom.mapDomain g p) : f = g :=
  BialgHom.ext fun x ↦ eq_of_forall_algHom_apply_eq fun p ↦ by
    simpa using congrArg (fun q ↦ q.ofConv x) (h (toConv p))

end UnitGroup

section Coordinates

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B]
  [Module.Finite A B] {ι : Type*} [Fintype ι] (b : Module.Basis ι A B)

variable {A B}

variable (A B) in
/-- **The points of `Res_{B/A} 𝔾ₘ` in coordinates.** For a commutative `A`-algebra `R`, the element
`∑ⱼ bⱼ ⊗ xⱼ` of `B ⊗[A] R` is a unit exactly when the norm form `N = Norm(∑ᵢ Xᵢ ⊗ bᵢ)` of `B` in the
basis `b` takes a unit value `N(x)` of `R`. -/
theorem isUnit_sum_tmul_iff {R : Type*} [CommRing R] [Algebra A R] (x : ι → R) :
    IsUnit (∑ j, b j ⊗ₜ[A] x j) ↔ IsUnit (aeval x
      (Algebra.norm (MvPolynomial ι A) (∑ i, (X i : MvPolynomial ι A) ⊗ₜ[A] b i))) := by
  rw [← b.norm_sum_tmul_eq_aeval, Algebra.isUnit_norm_iff]
  exact ⟨fun h ↦ by simpa using h.map (Algebra.TensorProduct.comm A B R),
    fun h ↦ by simpa using h.map (Algebra.TensorProduct.comm A R B)⟩

variable (L : Type*) [CommRing L] [Algebra A L] [Algebra (MvPolynomial ι A) L]
  [IsScalarTower A (MvPolynomial ι A) L]
  [IsLocalization.Away
    (Algebra.norm (MvPolynomial ι A) (∑ i, (X i : MvPolynomial ι A) ⊗ₜ[A] b i)) L]

omit [Module.Free A B] [Module.Finite A B] [Algebra A L] [IsScalarTower A (MvPolynomial ι A) L] in
private theorem normForm_isLocalizationAway : IsLocalization.Away b.normForm L := by
  rw [b.normForm_def]
  infer_instance

variable (A B)

/-- **The Weil restriction of `𝔾ₘ` in coordinates.** For a commutative `A`-algebra `B` with a finite
basis `b`, `Res_{B/A} 𝔾ₘ` is the open subscheme `Spec A[X][1 / N]` of the affine space of `B`, where
`N = Norm(∑ᵢ Xᵢ ⊗ bᵢ)` is the norm form of `B` in the basis `b`. Here `L` is any localization of
`A[X]` away from `N`. The isomorphism sends the `i`-th universal coefficient of the universal point
to `Xᵢ` (`multiplicativeGroupAlgEquiv_universalCoefficient`). -/
noncomputable def multiplicativeGroupAlgEquiv : WeilRestriction A B B[T;T⁻¹] ≃ₐ[A] L := by
  letI := normForm_isLocalizationAway b L
  exact (multiplicativeGroupUnitEquiv b).trans
    ((IsLocalization.algEquiv (Submonoid.powers b.normForm)
        (UnitGroup.CoordinateRing b) L).restrictScalars A)

private theorem multiplicativeGroupAlgEquiv_toAlgHom :
    let := normForm_isLocalizationAway b L
    (multiplicativeGroupAlgEquiv A B b L).toAlgHom =
      ((IsLocalization.algEquiv (Submonoid.powers b.normForm)
        (UnitGroup.CoordinateRing b) L).restrictScalars A).toAlgHom.comp
        (multiplicativeGroupUnitEquiv b).toAlgHom := by
  rw [multiplicativeGroupAlgEquiv]
  apply AlgHom.ext
  intro x
  simp only [AlgEquiv.toAlgHom_apply, AlgEquiv.trans_apply, AlgHom.comp_apply]

/-- The point of `Res_{B/A} 𝔾ₘ` over `A[X][1 / N]` classified by `multiplicativeGroupAlgEquiv` is
the unit `∑ᵢ bᵢ ⊗ Xᵢ`. -/
theorem multiplicativeGroupPoints_multiplicativeGroupAlgEquiv :
    (multiplicativeGroupPoints A B L (toConv (multiplicativeGroupAlgEquiv A B b L).toAlgHom) :
      B ⊗[A] L) = ∑ i, b i ⊗ₜ[A] algebraMap (MvPolynomial ι A) L (X i) := by
  let := normForm_isLocalizationAway b L
  let e := IsLocalization.algEquiv (Submonoid.powers b.normForm) (UnitGroup.CoordinateRing b) L
  rw [multiplicativeGroupAlgEquiv_toAlgHom]
  refine (congrArg Units.val (multiplicativeGroupPoints_comp_multiplicativeGroupUnitEquiv b
    (e.restrictScalars A).toAlgHom)).trans ?_
  simp only [UnitGroup.coe_pointsEquiv, AlgEquiv.toAlgHom_apply, AlgEquiv.restrictScalars_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ b i ⊗ₜ[A] x) (e.commutes (X i))

/-- The point of `Res_{B/A} 𝔾ₘ` attached to an `A`-algebra map `g : A[X][1 / N] →ₐ[A] R` is the unit
`∑ᵢ bᵢ ⊗ g(Xᵢ)` of `B ⊗[A] R`. -/
theorem multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquiv {R : Type*} [CommRing R]
    [Algebra A R] (g : L →ₐ[A] R) :
    (multiplicativeGroupPoints A B R
        (toConv (g.comp (multiplicativeGroupAlgEquiv A B b L).toAlgHom)) : B ⊗[A] R) =
      ∑ i, b i ⊗ₜ[A] g (algebraMap (MvPolynomial ι A) L (X i)) := by
  have h := multiplicativeGroupPoints_naturality g
    (toConv (multiplicativeGroupAlgEquiv A B b L).toAlgHom)
  rw [ofConv_toConv] at h
  rw [h, Units.coe_map, MonoidHom.coe_ofClass,
    multiplicativeGroupPoints_multiplicativeGroupAlgEquiv]
  simp

/-- The inverse of `multiplicativeGroupAlgEquiv` sends the variable `Xᵢ` to the `i`-th universal
coefficient of the universal point. -/
@[simp]
theorem multiplicativeGroupAlgEquiv_symm_algebraMap_X (i : ι) :
    (multiplicativeGroupAlgEquiv A B b L).symm (algebraMap (MvPolynomial ι A) L (X i)) =
      universalCoefficient (b.coord i) (LaurentPolynomial.T 1 : B[T;T⁻¹]) := by
  apply (multiplicativeGroupAlgEquiv A B b L).injective
  rw [AlgEquiv.apply_symm_apply]
  symm
  rw [← AlgEquiv.toAlgHom_apply, map_universalCoefficient, ← multiplicativeGroupPoints_apply,
    multiplicativeGroupPoints_multiplicativeGroupAlgEquiv, map_sum]
  simpa only [TensorProduct.comm_tmul] using b.tensorComponent_coord_sum_tmul _ i

/-- `multiplicativeGroupAlgEquiv` sends the `i`-th universal coefficient of the universal point to
the variable `Xᵢ`. -/
@[simp]
theorem multiplicativeGroupAlgEquiv_universalCoefficient (i : ι) :
    multiplicativeGroupAlgEquiv A B b L
        (universalCoefficient (b.coord i) (LaurentPolynomial.T 1 : B[T;T⁻¹])) =
      algebraMap (MvPolynomial ι A) L (X i) := by
  rw [← multiplicativeGroupAlgEquiv_symm_algebraMap_X A B b L, AlgEquiv.apply_symm_apply]

/-- **The norm morphism in coordinates.** Under `multiplicativeGroupAlgEquiv`, the norm morphism
`Res_{B/A} 𝔾ₘ → 𝔾ₘ` sends the coordinate `T` of `𝔾ₘ` to the norm form
`N = Norm(∑ᵢ Xᵢ ⊗ bᵢ)`. -/
theorem multiplicativeGroupAlgEquiv_normHom :
    multiplicativeGroupAlgEquiv A B b L (NormTorus.normHom A B (LaurentPolynomial.T 1)) =
      algebraMap (MvPolynomial ι A) L
        (Algebra.norm (MvPolynomial ι A) (∑ i, (X i : MvPolynomial ι A) ⊗ₜ[A] b i)) := by
  -- on points, the norm morphism composed with the coordinate isomorphism is the norm of
  -- `∑ᵢ bᵢ ⊗ Xᵢ`, which is the norm form evaluated at the variables
  have h := congrArg Units.val (NormTorus.pointsMulEquiv_comp_normHom (R := L)
    (toConv (multiplicativeGroupAlgEquiv A B b L).toAlgHom))
  rw [NormTorus.coe_norm, multiplicativeGroupPoints_multiplicativeGroupAlgEquiv, map_sum] at h
  simp only [MultiplicativeGroup.pointsMulEquiv_apply, laurentEvalEquiv_symm_apply,
    AlgHom.comp_apply, Algebra.TensorProduct.comm_tmul] at h
  refine h.trans ?_
  rw [b.norm_sum_tmul_eq_aeval]
  have : (aeval fun i ↦ algebraMap (MvPolynomial ι A) L (X i)) =
      IsScalarTower.toAlgHom A (MvPolynomial ι A) L := MvPolynomial.algHom_ext fun i ↦ by simp
  rw [this, IsScalarTower.coe_toAlgHom']

end Coordinates

section PowerBasis

variable (k B : Type*) [Field k] [CommRing B] [Algebra k B] (pb : PowerBasis k B)
  {p : ℕ} [ExpChar k p] {a : k}

/-- The localization away from `∑ᵢ aⁱ Xᵢ ^ p` is a localization away from the norm form. -/
private theorem isLocalizationAway_norm_of_powerBasis (hdim : pb.dim = p)
    (hgen : pb.gen ^ p = algebraMap k B a) (L : Type*) [CommRing L]
    [Algebra (MvPolynomial (Fin pb.dim) k) L]
    [IsLocalization.Away (∑ i : Fin pb.dim, a ^ (i : ℕ) • (X i : MvPolynomial (Fin pb.dim) k) ^ p)
      L] :
    IsLocalization.Away (Algebra.norm (MvPolynomial (Fin pb.dim) k)
      (∑ i, (X i : MvPolynomial (Fin pb.dim) k) ⊗ₜ[k] pb.basis i)) L := by
  simp only [pb.coe_basis]
  rwa [pb.norm_sum_X_tmul_gen_pow hdim hgen]

/-- **`Res_{K/k} 𝔾ₘ` in coordinates for `K = k(a ^ (1 / p))`.** If `α ^ p = a` for the generator `α`
of a power basis of rank `p` over a field `k` of exponential characteristic `p`, then
`Res_{B/k} 𝔾ₘ ≅ Spec k[X₀, …, X_{p-1}][1 / ∑ᵢ aⁱ Xᵢ ^ p]`. Here `L` is any localization of the
polynomial ring away from `∑ᵢ aⁱ Xᵢ ^ p`; the variable `Xᵢ` is the coordinate of `αⁱ`
(`multiplicativeGroupAlgEquivOfPowerBasis_universalCoefficient`). -/
noncomputable def multiplicativeGroupAlgEquivOfPowerBasis [Module.Finite k B] (hdim : pb.dim = p)
    (hgen : pb.gen ^ p = algebraMap k B a)
    (L : Type*) [CommRing L] [Algebra k L] [Algebra (MvPolynomial (Fin pb.dim) k) L]
    [IsScalarTower k (MvPolynomial (Fin pb.dim) k) L]
    [IsLocalization.Away (∑ i : Fin pb.dim, a ^ (i : ℕ) • (X i : MvPolynomial (Fin pb.dim) k) ^ p)
      L] :
    WeilRestriction k B B[T;T⁻¹] ≃ₐ[k] L :=
  have : Module.Free k B := .of_basis pb.basis
  have := isLocalizationAway_norm_of_powerBasis k B pb hdim hgen L
  multiplicativeGroupAlgEquiv k B pb.basis L

variable [Module.Finite k B] (hdim : pb.dim = p) (hgen : pb.gen ^ p = algebraMap k B a)
  (L : Type*) [CommRing L] [Algebra k L] [Algebra (MvPolynomial (Fin pb.dim) k) L]
  [IsScalarTower k (MvPolynomial (Fin pb.dim) k) L]
  [IsLocalization.Away (∑ i : Fin pb.dim, a ^ (i : ℕ) • (X i : MvPolynomial (Fin pb.dim) k) ^ p) L]

/-- The point of `Res_{B/k} 𝔾ₘ` attached to an algebra map `g : L →ₐ[k] R` out of
`k[X][1 / ∑ᵢ aⁱ Xᵢ ^ p]` is the unit `∑ᵢ αⁱ ⊗ g(Xᵢ)` of `B ⊗[k] R`. -/
theorem multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquivOfPowerBasis {R : Type*}
    [CommRing R] [Algebra k R] (g : L →ₐ[k] R) :
    (multiplicativeGroupPoints k B R
        (toConv (g.comp (multiplicativeGroupAlgEquivOfPowerBasis k B pb hdim hgen L).toAlgHom)) :
        B ⊗[k] R) =
      ∑ i : Fin pb.dim,
        (pb.gen ^ (i : ℕ)) ⊗ₜ[k] g (algebraMap (MvPolynomial (Fin pb.dim) k) L (X i)) := by
  have := isLocalizationAway_norm_of_powerBasis k B pb hdim hgen L
  have h := multiplicativeGroupPoints_comp_multiplicativeGroupAlgEquiv k B pb.basis L g
  simp only [pb.coe_basis] at h
  exact h

/-- The inverse of `multiplicativeGroupAlgEquivOfPowerBasis` sends the variable `Xᵢ` to the
coefficient of `αⁱ` in the universal point. -/
@[simp]
theorem multiplicativeGroupAlgEquivOfPowerBasis_symm_algebraMap_X (i : Fin pb.dim) :
    (multiplicativeGroupAlgEquivOfPowerBasis k B pb hdim hgen L).symm
        (algebraMap (MvPolynomial (Fin pb.dim) k) L (X i)) =
      universalCoefficient (pb.basis.coord i) (LaurentPolynomial.T 1 : B[T;T⁻¹]) :=
  have := isLocalizationAway_norm_of_powerBasis k B pb hdim hgen L
  multiplicativeGroupAlgEquiv_symm_algebraMap_X k B pb.basis L i

/-- `multiplicativeGroupAlgEquivOfPowerBasis` sends the coefficient of `αⁱ` in the universal point
to the variable `Xᵢ`. -/
@[simp]
theorem multiplicativeGroupAlgEquivOfPowerBasis_universalCoefficient (i : Fin pb.dim) :
    multiplicativeGroupAlgEquivOfPowerBasis k B pb hdim hgen L
        (universalCoefficient (pb.basis.coord i) (LaurentPolynomial.T 1 : B[T;T⁻¹])) =
      algebraMap (MvPolynomial (Fin pb.dim) k) L (X i) :=
  have := isLocalizationAway_norm_of_powerBasis k B pb hdim hgen L
  multiplicativeGroupAlgEquiv_universalCoefficient k B pb.basis L i

/-- **The norm morphism in coordinates for `K = k(a ^ (1 / p))`.** Under
`multiplicativeGroupAlgEquivOfPowerBasis`, the norm morphism `Res_{B/k} 𝔾ₘ → 𝔾ₘ` sends the
coordinate `T` of `𝔾ₘ` to `∑ᵢ aⁱ Xᵢ ^ p`. -/
theorem multiplicativeGroupAlgEquivOfPowerBasis_normHom :
    multiplicativeGroupAlgEquivOfPowerBasis k B pb hdim hgen L
        (NormTorus.normHom k B (LaurentPolynomial.T 1)) =
      algebraMap (MvPolynomial (Fin pb.dim) k) L
        (∑ i : Fin pb.dim, a ^ (i : ℕ) • (X i : MvPolynomial (Fin pb.dim) k) ^ p) := by
  have := isLocalizationAway_norm_of_powerBasis k B pb hdim hgen L
  have h := multiplicativeGroupAlgEquiv_normHom k B pb.basis L
  simp only [pb.coe_basis] at h
  rwa [pb.norm_sum_X_tmul_gen_pow hdim hgen] at h

end PowerBasis

end TauCeti.Algebra.WeilRestriction

namespace PowerBasis

open TauCeti.Algebra.WeilRestriction

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] (pb : PowerBasis k B)
  {p : ℕ} [ExpChar k p] {a : k}

/-- **The points of `Res_{K/k} 𝔾ₘ` for `K = k(a ^ (1 / p))`.** If `α ^ p = a` for the generator `α`
of a power basis of rank `p` over a field of exponential characteristic `p`, then over every
commutative `k`-algebra `R` the element `∑ᵢ αⁱ ⊗ xᵢ` of `B ⊗[k] R` is a unit exactly when
`∑ᵢ aⁱ xᵢ ^ p` is a unit of `R`. -/
theorem isUnit_sum_gen_pow_tmul_iff (hdim : pb.dim = p) (hgen : pb.gen ^ p = algebraMap k B a)
    {R : Type*} [CommRing R] [Algebra k R] (x : Fin pb.dim → R) :
    IsUnit (∑ i : Fin pb.dim, (pb.gen ^ (i : ℕ)) ⊗ₜ[k] x i) ↔
      IsUnit (∑ i : Fin pb.dim, a ^ (i : ℕ) • x i ^ p) := by
  have : Module.Free k B := .of_basis pb.basis
  have : Module.Finite k B := .of_basis pb.basis
  have h := isUnit_sum_tmul_iff k B pb.basis x
  simp only [pb.coe_basis] at h
  rw [h, pb.norm_sum_X_tmul_gen_pow hdim hgen]
  simp

/-- **The `p`-th power factors through the norm.** If `α ^ p = a` for the generator `α` of a power
basis of rank `p` over a field of exponential characteristic `p`, then the `p`-th power of every
point `u` of `Res_{B/k} 𝔾ₘ` over a commutative `k`-algebra `R` is the image `1 ⊗ Nm(u)` of its
norm under the diagonal `𝔾ₘ → Res_{B/k} 𝔾ₘ`. -/
theorem pow_char_eq_unitsMap_norm (hdim : pb.dim = p) (hgen : pb.gen ^ p = algebraMap k B a)
    {R : Type*} [CommRing R] [Algebra k R] (u : (B ⊗[k] R)ˣ) :
    u ^ p = Units.map (Algebra.TensorProduct.includeRight : R →ₐ[k] B ⊗[k] R)
      (TauCeti.NormTorus.norm k B R u) := by
  have : Module.Free k B := .of_basis pb.basis
  have : Module.Finite k B := .of_basis pb.basis
  ext
  apply (Algebra.TensorProduct.comm k B R).injective
  -- in `R ⊗[k] B` the `p`-th power is the norm, viewed as a scalar
  simp [pb.pow_char_eq_algebraMap_norm hdim hgen, TauCeti.NormTorus.coe_norm]

end PowerBasis
