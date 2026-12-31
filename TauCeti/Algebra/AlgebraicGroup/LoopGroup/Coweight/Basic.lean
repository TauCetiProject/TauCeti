/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

/-!
# The loops `t^λ` of cocharacters

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`, and let
`λ : 𝔾ₘ → G` be a cocharacter, presented as a bialgebra map `l : H →ₐc[k] k[T;T⁻¹]`. For a
commutative `k`-algebra `R`, the point

  `t^λ = λ(t) ∈ G(R⸨t⸩) = LG(R)`

is the image under `λ` of the unit `t` of `R⸨t⸩`. These loops index the orbits of the positive
loop group on the loop Grassmannian. This file defines them and computes them for diagonalizable
groups and split tori. Here `R⸨t⸩` carries its coefficientwise `k`-algebra structure, as for
`TauCeti.HopfAlgebra.loopGroup`.

* `t^λ` is natural in `R`, it is the polynomial loop `λ(t) ∈ G(R[t, t⁻¹])` viewed as a formal
  loop, and a group homomorphism `φ : G → G'` sends `t^λ` to `t^(φ ∘ λ)`.
* For a group morphism `π : D(M) → G` from the diagonalizable group of a commutative group `M`,
  `ψ ↦ t^(π ∘ ψ)` is a group homomorphism from the cocharacters of `D(M)` to `LG(R)`. On
  `D(M)` itself the character `m` takes the value `t^⟨m, ψ⟩` on `t^ψ`, so for nontrivial `R`
  the map `ψ ↦ t^ψ` is injective.
* Over a nontrivial ring `R`, a loop of `D(M)` is `t^ψ g` for at most one cocharacter `ψ` and one
  positive loop `g`. Over an integral domain every loop has this form; this is proved in
  `TauCeti.Algebra.AlgebraicGroup.LoopGroup.DiagonalizableGroup`.

## Main definitions

* `TauCeti.Cocharacter.loopPoint R l`: the loop `t^λ` of a cocharacter `l` over `R`.
* `BialgHom.cocharacterLoopHom π R`: the homomorphism `ψ ↦ t^(π ∘ ψ)` from the cocharacters of
  `D(M)`.

## Main results

* `TauCeti.Cocharacter.mapValue_loopPoint` and `TauCeti.Cocharacter.loopGroup_map_loopPoint`:
  naturality in `R`.
* `TauCeti.Cocharacter.extendLoop_loopPoint`: the extension of the loop `t^λ` over `k` to `A` is
  `t^λ` over `A`.
* `TauCeti.Cocharacter.polynomialLoopToLoop_app_genericPoint`: `t^λ` is the polynomial loop
  `λ(t)`.
* `TauCeti.Cocharacter.mapDomain_loopPoint`: functoriality in the group.
* `BialgHom.mapDomain_loopPoint_cocharacter_id`: a homomorphism `D(M) → G` sends the loop `t^ψ` of
  `D(M)` to `t^(π ∘ ψ)`.
* `TauCeti.DiagonalizableGroup.pointsMulEquiv_loopPoint`: the character `m` of `D(M)` takes the
  value `t^⟨m, ψ⟩` on `t^ψ`, and `TauCeti.DiagonalizableGroup.loopPoint_injective`.
* `TauCeti.DiagonalizableGroup.loopPoint_apply_single`: the values of `t^ψ` on the group algebra.
* `TauCeti.DiagonalizableGroup.loopPoint_mul_eq_loopPoint_mul_iff`: uniqueness of the decomposition
  `g = t^ψ g⁺` of a loop of `D(M)`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, in
  *Geometry of Moduli Spaces and Representation Theory*, IAS/Park City Math. Ser. 24 (2017),
  display (2.1.2) and §2.1.
-/

public section

open CategoryTheory WithConv
open scoped LaurentPolynomial LaurentSeries PowerSeries

universe u v w x

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

namespace Cocharacter

section Bialgebra

variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [Bialgebra k H]

variable (R : Type w) [CommSemiring R] [Algebra k R]

/-- The loop `t^λ = λ(t)` of a cocharacter `λ`, presented by `l : H →ₐc[k] k[T;T⁻¹]`: the image
under `λ` of the unit `t` of `R⸨t⸩`, a point of `G(R⸨t⸩) = LG(R)`. -/
noncomputable def loopPoint (l : H →ₐc[k] k[T;T⁻¹]) : WithConv (H →ₐ[k] R⸨X⸩) :=
  pointsHom R⸨X⸩ l LaurentSeries.unitX

/-- `t^λ` is the image of the unit `t` under the map `pointsHom` of the cocharacter. -/
theorem loopPoint_def (l : H →ₐc[k] k[T;T⁻¹]) :
    loopPoint R l = pointsHom R⸨X⸩ l LaurentSeries.unitX :=
  (rfl)

variable {R} {S : Type x} [CommSemiring S] [Algebra k S]

/-- **`t^λ` is natural in `R`.** Applying an algebra map `f : R →ₐ[k] S` to the coefficients of
`t^λ` over `R` gives `t^λ` over `S`. -/
theorem mapValue_loopPoint (f : R →ₐ[k] S) (l : H →ₐc[k] k[T;T⁻¹]) :
    AlgHom.mapValue (HahnSeries.mapAlgHom f) (loopPoint R l) = loopPoint S l := by
  rw [loopPoint, loopPoint, mapValue_pointsHom]
  congr 1
  exact Units.ext (by simp)

variable (R)

/-- **`t^λ` is a polynomial loop.** Viewing the coefficients of the point `λ(t)` of
`G(R[t, t⁻¹])`, the generic point of the cocharacter, as Laurent series gives `t^λ`. -/
theorem mapValue_toLaurentSeriesAlgHom_genericPoint (l : H →ₐc[k] k[T;T⁻¹]) :
    AlgHom.mapValue (LaurentPolynomial.toLaurentSeriesAlgHom k) (genericPoint R l) =
      loopPoint R l := by
  rw [genericPoint_eq_pointsHom, mapValue_pointsHom, loopPoint]
  congr 1
  exact Units.ext (by simp [LaurentPolynomial.genericUnit_val,
    LaurentPolynomial.toLaurentSeries_T])

/-- **`t^λ` under a group homomorphism.** A homomorphism `φ : G → G'`, presented by
`φ : K →ₐc[k] H`, sends `t^λ` to `t^(φ ∘ λ)`. -/
theorem mapDomain_loopPoint {K : Type*} [Semiring K] [Bialgebra k K] (φ : K →ₐc[k] H)
    (l : H →ₐc[k] k[T;T⁻¹]) :
    BialgHom.mapDomain φ (loopPoint R l) = loopPoint R (l.comp φ) := by
  rw [loopPoint, loopPoint, pointsHom_apply, pointsHom_apply, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp]

/-- **The loops of the multiplicative group.** For `𝔾ₘ` and its cocharacter `t ↦ tⁿ`, the
`n`-th power of the identity, the loop `t^λ` is the unit `tⁿ` of `R⸨t⸩`. -/
theorem _root_.TauCeti.MultiplicativeGroup.pointsMulEquiv_loopPoint_powCocharacter (n : ℤ) :
    MultiplicativeGroup.pointsMulEquiv
        (loopPoint R ((BialgHom.id k k[T;T⁻¹]).powCocharacter n)) =
      LaurentSeries.unitX ^ n := by
  rw [loopPoint, BialgHom.pointsHom_powCocharacter, pointsHom_apply, BialgHom.mapDomain_id]
  simp

end Bialgebra

section HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [HopfAlgebra k H]

/-- **`t^λ` is natural in `R`**, as a section of the loop group functor. -/
theorem loopGroup_map_loopPoint {R S : CommAlgCat.{w} k} (f : R ⟶ S) (l : H →ₐc[k] k[T;T⁻¹]) :
    (HopfAlgebra.loopGroup k H).map f (loopPoint R l) = loopPoint S l :=
  (HopfAlgebra.loopGroup_map_apply k H f _).trans (mapValue_loopPoint f.hom l)

/-- For the loop `t^λ` over `k` of a cocharacter `λ`, the extension to `A` is the loop `t^λ`
over `A`. -/
@[simp]
theorem extendLoop_loopPoint (A : CommAlgCat.{w} k) (l : H →ₐc[k] k[T;T⁻¹]) :
    dsimp% HopfAlgebra.extendLoop A (loopPoint k l) = loopPoint A l :=
  (HopfAlgebra.extendLoop_apply A _).trans (mapValue_loopPoint _ l)

/-- **`t^λ` is a polynomial loop.** It is the image in `G(R⸨t⸩)` of the point `λ(t)` of
`G(R[t, t⁻¹])`, the generic point of the cocharacter. -/
theorem polynomialLoopToLoop_app_genericPoint (R : CommAlgCat.{w} k) (l : H →ₐc[k] k[T;T⁻¹]) :
    (HopfAlgebra.polynomialLoopToLoop k H).app R (genericPoint R l) = loopPoint R l :=
  (DFunLike.congr_fun (HopfAlgebra.polynomialLoopToLoop_app_hom k H R) _).trans
    (mapValue_toLaurentSeriesAlgHom_genericPoint R l)

end HopfAlgebra

end Cocharacter

end TauCeti

namespace BialgHom

open TauCeti TauCeti.Cocharacter

section Diagonalizable

variable {k : Type u} {H : Type v} {M : Type w} [CommRing k] [CommRing H] [CommGroup M]
  (R : Type x) [CommRing R] [Algebra k R]

section Bialgebra

variable [Bialgebra k H] (π : H →ₐc[k] MonoidAlgebra k M)

/-- The homomorphism `D(M) → G` presented by `π` sends the loop `t^ψ` of a cocharacter `ψ` of `D(M)`
to the loop `t^(π ∘ ψ)` of `G`. -/
theorem mapDomain_loopPoint_cocharacter_id (ψ : M →* Multiplicative ℤ) :
    BialgHom.mapDomain π (loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)) =
      loopPoint R (π.cocharacter ψ) := by
  rw [mapDomain_loopPoint, cocharacter_id_comp]

/-- The loop of the product of two cocharacters of `D(M)` is the product of their loops. -/
theorem loopPoint_cocharacter_mul (ψ ψ' : M →* Multiplicative ℤ) :
    loopPoint R (π.cocharacter (ψ * ψ')) =
      loopPoint R (π.cocharacter ψ) * loopPoint R (π.cocharacter ψ') :=
  pointsHom_cocharacter_mul π ψ ψ' _

/-- The loop of the trivial cocharacter is `1`. -/
@[simp]
theorem loopPoint_cocharacter_one : loopPoint R (π.cocharacter 1) = 1 :=
  pointsHom_cocharacter_one π _

/-- The homomorphism `ψ ↦ t^(π ∘ ψ)` from the cocharacters of the diagonalizable group `D(M)` to
the loops `G(R⸨t⸩)`, where `π` presents a group morphism `D(M) → G`. -/
noncomputable def cocharacterLoopHom :
    (M →* Multiplicative ℤ) →* WithConv (H →ₐ[k] R⸨X⸩) where
  toFun ψ := loopPoint R (π.cocharacter ψ)
  map_one' := loopPoint_cocharacter_one R π
  map_mul' := loopPoint_cocharacter_mul R π

/-- The homomorphism `cocharacterLoopHom` sends a cocharacter `ψ` of `D(M)` to `t^(π ∘ ψ)`. -/
@[simp]
theorem cocharacterLoopHom_apply (ψ : M →* Multiplicative ℤ) :
    cocharacterLoopHom R π ψ = loopPoint R (π.cocharacter ψ) :=
  (rfl)

end Bialgebra

end Diagonalizable

end BialgHom

namespace TauCeti

open Cocharacter

namespace DiagonalizableGroup

variable {k : Type u} {M : Type w} [CommRing k] [CommGroup M]
  (R : Type x) [CommRing R] [Algebra k R]

/-- **Characters on the loops of cocharacters.** The character `m` of `D(M)` takes the value
`t^⟨m, ψ⟩` on the loop `t^ψ` of a cocharacter `ψ`. -/
-- Not `@[simp]`: `pointsMulEquiv_apply` already simplifies the left-hand side.
theorem pointsMulEquiv_loopPoint (ψ : M →* Multiplicative ℤ) (m : M) :
    pointsMulEquiv (loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)) m =
      LaurentSeries.unitX ^ pairing m ψ := by
  rw [loopPoint, BialgHom.pointsHom_cocharacter, BialgHom.mapDomain_id, MonoidHom.id_apply,
    pointsMulEquiv_cocharPoints_symm_zpowersHom]

/-- The loop `t^ψ` of `D(M)`, as a homomorphism on the group algebra, sends `m` to `t^⟨m, ψ⟩`. -/
theorem loopPoint_apply_single (ψ : M →* Multiplicative ℤ) (m : M) :
    (loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ)).ofConv
        (MonoidAlgebra.single m 1) = HahnSeries.single (pairing m ψ) 1 := by
  rw [← charOfPoint_apply_coe, ← pointsMulEquiv_apply, pointsMulEquiv_loopPoint,
    LaurentSeries.val_unitX_zpow]

/-- Over a nontrivial ring `R`, the loop `t^ψ` of `D(M)` determines the cocharacter `ψ`. -/
theorem loopPoint_injective [Nontrivial R] :
    Function.Injective fun ψ : M →* Multiplicative ℤ ↦
      loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ) := by
  intro ψ ψ' h
  refine MonoidHom.ext fun m ↦ Multiplicative.toAdd.injective ?_
  have hm := congrArg (fun g ↦ pointsMulEquiv g m) h
  simp only [pointsMulEquiv_loopPoint, pairing_def] at hm
  exact LaurentSeries.unitX_zpow_injective hm

/-- The character `m` takes on a positive loop of `D(M)`, viewed as a loop, the image in `R⸨t⸩` of
its value on the positive loop. -/
theorem pointsMulEquiv_mapValue_ofPowerSeriesAlg {k : Type u} {M : Type w} [CommSemiring k]
    [CommGroup M] (R : Type x) [CommSemiring R] [Algebra k R]
    (p : WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧)) (m : M) :
    pointsMulEquiv (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p) m =
      Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) (pointsMulEquiv p m) :=
  DFunLike.congr_fun (pointsMulEquiv_mapValue _ p) m

/-- **Uniqueness of the decomposition `t^ψ g`.** Over a nontrivial ring, the products `t^ψ g` of
the loop of a cocharacter `ψ` of `D(M)` and a positive loop `g` determine `ψ` and `g`: for each
character, `t ^ n` is the image of a unit of `R⟦t⟧` only for `n = 0`. -/
theorem loopPoint_mul_eq_loopPoint_mul_iff [Nontrivial R] {ψ ψ' : M →* Multiplicative ℤ}
    {p p' : WithConv (MonoidAlgebra k M →ₐ[k] R⟦X⟧)} :
    loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ) *
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p =
      loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ') *
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p' ↔ ψ = ψ' ∧ p = p' := by
  refine ⟨fun h ↦ ?_, fun ⟨hψ, hp⟩ ↦ hψ ▸ hp ▸ rfl⟩
  -- For each character `t ^ (ψ m - ψ' m)` is the image of the unit power series `p' m / p m`.
  have key (m : M) := (LaurentSeries.unitX_zpow_eq_map_ofPowerSeries_iff (R := R)
    (n := pairing m ψ - pairing m ψ')
    (v := pointsMulEquiv p' m / pointsMulEquiv p m)).1 <| by
      have hm := DFunLike.congr_fun (congrArg pointsMulEquiv h) m
      simp only [map_mul, mul_apply, pointsMulEquiv_loopPoint,
        pointsMulEquiv_mapValue_ofPowerSeriesAlg] at hm
      rw [zpow_sub, map_div, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
      exact hm.trans (mul_comm _ _)
  constructor
  · refine MonoidHom.ext fun m ↦ Multiplicative.toAdd.injective ?_
    simpa only [pairing_def] using sub_eq_zero.1 (key m).1
  · exact pointsMulEquiv.injective (MonoidHom.ext fun m ↦ (div_eq_one.1 (key m).2).symm)

end DiagonalizableGroup

namespace SplitTorus

variable {k : Type u} [CommRing k] {σ : Type v}

section Points

variable (R : Type w) [CommRing R] [Algebra k R]

/-- The coordinates of the loop `t^ψ` of a cocharacter `ψ` of the split torus are the powers
`t ^ ψᵢ` of `t`, for the coordinates `ψᵢ = cocharEquiv ψ i` of `ψ`. -/
@[simp]
theorem pointsMulEquiv_loopPoint (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (i : σ) :
    pointsMulEquiv (loopPoint R ((BialgHom.id k _).cocharacter ψ)) i =
      LaurentSeries.unitX ^ cocharEquiv ψ i := by
  rw [pointsMulEquiv_eq_freeAbelianCharEquiv, freeAbelianCharEquiv_apply,
    DiagonalizableGroup.pointsMulEquiv_loopPoint, DiagonalizableGroup.pairing_def,
    cocharEquiv_apply]

end Points

end SplitTorus

end TauCeti
