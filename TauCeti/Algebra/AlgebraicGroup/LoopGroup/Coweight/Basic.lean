/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial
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
* For the split torus `T` on `σ`, over an integral domain `R` every loop is `t^ψ g` for exactly
  one cocharacter `ψ` and one positive loop `g`; uniqueness holds over every nontrivial ring.
  Hence over a domain the left cosets of `L⁺T(R)` in `LT(R)` are the cocharacter lattice
  (`TauCeti.SplitTorus.cocharacterLoopCosetEquiv`). Existence fails over nonreduced rings: by
  `TauCeti.MultiplicativeGroup.not_exists_eq_single_mul_ofPowerSeries`, for a nonzero nilpotent
  `ε` the loop `1 + ε t⁻¹` of `𝔾ₘ` is no product `t^n g`.

## Main definitions

* `TauCeti.Cocharacter.loopPoint R l`: the loop `t^λ` of a cocharacter `l` over `R`.
* `BialgHom.cocharacterLoopHom π R`: the homomorphism `ψ ↦ t^(π ∘ ψ)` from the cocharacters of
  `D(M)`.
* `TauCeti.SplitTorus.cocharacterLoopCosetEquiv`: over an integral domain, the cocharacters of a
  split torus are the left cosets of its positive loops in its loops.

## Main results

* `TauCeti.Cocharacter.mapValue_loopPoint` and `TauCeti.Cocharacter.loopGroup_map_loopPoint`:
  naturality in `R`.
* `TauCeti.Cocharacter.polynomialLoopToLoop_app_genericPoint`: `t^λ` is the polynomial loop
  `λ(t)`.
* `TauCeti.Cocharacter.mapDomain_loopPoint`: functoriality in the group.
* `TauCeti.DiagonalizableGroup.pointsMulEquiv_loopPoint`: the character `m` of `D(M)` takes the
  value `t^⟨m, ψ⟩` on `t^ψ`, and `TauCeti.DiagonalizableGroup.loopPoint_injective`.
* `TauCeti.SplitTorus.exists_eq_loopPoint_mul` and
  `TauCeti.SplitTorus.loopPoint_mul_eq_loopPoint_mul_iff`: the decomposition `g = t^ψ g⁺` of the
  loops of a split torus.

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
  rw [loopPoint, BialgHom.pointsHom_powCocharacter, pointsHom_apply, BialgHom.mapDomain_id,
    MonoidHom.id_apply, ← MultiplicativeGroup.pointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply]

end Bialgebra

section HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [HopfAlgebra k H]

/-- **`t^λ` is natural in `R`**, as a section of the loop group functor. -/
theorem loopGroup_map_loopPoint {R S : CommAlgCat.{w} k} (f : R ⟶ S) (l : H →ₐc[k] k[T;T⁻¹]) :
    (HopfAlgebra.loopGroup k H).map f (loopPoint R l) = loopPoint S l :=
  (HopfAlgebra.loopGroup_map_apply k H f _).trans (mapValue_loopPoint f.hom l)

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

/-- The loop of the product of two cocharacters of `D(M)` is the product of their loops. -/
theorem loopPoint_cocharacter_mul (ψ ψ' : M →* Multiplicative ℤ) :
    loopPoint R (π.cocharacter (ψ * ψ')) =
      loopPoint R (π.cocharacter ψ) * loopPoint R (π.cocharacter ψ') :=
  pointsHom_cocharacter_mul π ψ ψ' _

/-- The loop of the trivial cocharacter is `1`. -/
@[simp]
theorem loopPoint_cocharacter_one : loopPoint R (π.cocharacter 1) = 1 := by
  rw [loopPoint, pointsHom_cocharacter]
  -- The trivial cocharacter of `D(M)` sends every point of `𝔾ₘ` to the identity of `D(M)`.
  have h1 (f : WithConv (MonoidAlgebra k (Multiplicative ℤ) →ₐ[k] R⸨X⸩)) :
      DiagonalizableGroup.cocharPoints (1 : M →* Multiplicative ℤ) f = 1 :=
    DiagonalizableGroup.pointsMulEquiv.injective <| MonoidHom.ext fun m ↦ by
      rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints, MonoidHom.one_apply, toAdd_one,
        zpow_zero, map_one DiagonalizableGroup.pointsMulEquiv, MonoidHom.one_apply]
  rw [h1, map_one]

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
    pointsMulEquiv_cocharPoints, MulEquiv.apply_symm_apply, zpowersHom_apply, toAdd_ofAdd,
    zpow_one, pairing_def]

/-- Over a nontrivial ring `R`, the loop `t^ψ` of `D(M)` determines the cocharacter `ψ`. -/
theorem loopPoint_injective [Nontrivial R] :
    Function.Injective fun ψ : M →* Multiplicative ℤ ↦
      loopPoint R ((BialgHom.id k (MonoidAlgebra k M)).cocharacter ψ) := by
  intro ψ ψ' h
  refine MonoidHom.ext fun m ↦ Multiplicative.toAdd.injective ?_
  have hm := congrArg (fun g ↦ pointsMulEquiv g m) h
  simp only [pointsMulEquiv_loopPoint, pairing_def] at hm
  exact LaurentSeries.unitX_zpow_injective hm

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

/-- The coordinates of a positive loop of the split torus, viewed as a loop, are the images of
its coordinates in `R⸨t⸩`. -/
theorem pointsMulEquiv_mapValue_ofPowerSeriesAlg
    (p : WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] R⟦X⟧)) (i : σ) :
    pointsMulEquiv (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p) i =
      Units.map (HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) (pointsMulEquiv p i) :=
  pointsMulEquiv_mapValue _ p i

/-- **Loops of a split torus over a domain.** Over an integral domain `R`, every loop of the
split torus is `t^ψ g` for a cocharacter `ψ` and a positive loop `g`: in each coordinate, a unit
of `R⸨t⸩` is `t ^ n` times a unit of `R⟦t⟧`. Over a ring with a nonzero nilpotent this fails
already for `𝔾ₘ`, by `TauCeti.MultiplicativeGroup.not_exists_eq_single_mul_ofPowerSeries`. -/
theorem exists_eq_loopPoint_mul [IsDomain R]
    (g : WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] R⸨X⸩)) :
    ∃ (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)
      (p : WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] R⟦X⟧)),
      g = loopPoint R ((BialgHom.id k _).cocharacter ψ) *
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p := by
  choose v hv using fun i ↦ LaurentSeries.exists_eq_unitX_zpow_mul (pointsMulEquiv g i)
  refine ⟨cocharEquiv.symm fun i ↦ (pointsMulEquiv g i : R⸨X⸩).order, pointsMulEquiv.symm v, ?_⟩
  refine pointsMulEquiv.injective (funext fun i ↦ ?_)
  rw [map_mul, Pi.mul_apply, pointsMulEquiv_loopPoint, Equiv.apply_symm_apply,
    pointsMulEquiv_mapValue_ofPowerSeriesAlg, MulEquiv.apply_symm_apply]
  exact hv i

/-- **Uniqueness of the decomposition `t^ψ g`.** Over a nontrivial ring, the products `t^ψ g` of
the loop of a cocharacter `ψ` of the split torus and a positive loop `g` determine `ψ` and `g`:
in each coordinate, `t ^ n` is the image of a unit of `R⟦t⟧` only for `n = 0`. -/
theorem loopPoint_mul_eq_loopPoint_mul_iff [Nontrivial R]
    {ψ ψ' : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ}
    {p p' : WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] R⟦X⟧)} :
    loopPoint R ((BialgHom.id k _).cocharacter ψ) *
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p =
      loopPoint R ((BialgHom.id k _).cocharacter ψ') *
        AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p' ↔ ψ = ψ' ∧ p = p' := by
  refine ⟨fun h ↦ ?_, fun ⟨hψ, hp⟩ ↦ hψ ▸ hp ▸ rfl⟩
  -- In each coordinate `t ^ (ψᵢ - ψ'ᵢ)` is the image of the unit power series `p'ᵢ / pᵢ`.
  have key (i : σ) := (LaurentSeries.unitX_zpow_eq_map_ofPowerSeries_iff (R := R)
    (n := cocharEquiv ψ i - cocharEquiv ψ' i)
    (v := pointsMulEquiv p' i / pointsMulEquiv p i)).1 <| by
      have hi := congrFun (congrArg pointsMulEquiv h) i
      simp only [map_mul, Pi.mul_apply, pointsMulEquiv_loopPoint,
        pointsMulEquiv_mapValue_ofPowerSeriesAlg] at hi
      rw [zpow_sub, map_div, mul_inv_eq_iff_eq_mul, div_mul_eq_mul_div, eq_div_iff_mul_eq', hi,
        mul_comm]
  refine ⟨cocharEquiv.injective (funext fun i ↦ sub_eq_zero.1 (key i).1), ?_⟩
  exact pointsMulEquiv.injective (funext fun i ↦ (div_eq_one.1 (key i).2).symm)

end Points

open _root_.TauCeti.HopfAlgebra in
/-- **The positive-loop cosets of a split torus over a domain are its cocharacters.** Over an
integral domain `R`, the map sending a cocharacter `ψ` of the split torus `T` to the left coset
of `t^ψ` is a bijection onto `LT(R) / L⁺T(R)`. -/
noncomputable def cocharacterLoopCosetEquiv (R : CommAlgCat.{w} k) [IsDomain R] :
    (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) ≃
      (loopGroup k (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)))).obj R ⧸
        ((positiveLoopToLoop k (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)))).app R).hom.range :=
  Equiv.ofBijective (fun ψ ↦ QuotientGroup.mk (loopPoint R ((BialgHom.id k _).cocharacter ψ))) <| by
    refine ⟨fun ψ ψ' h ↦ ?_, fun q ↦ ?_⟩
    · -- Two cocharacters with the same coset differ by a positive loop, so they are equal.
      obtain ⟨p, hp⟩ := QuotientGroup.eq.1 h
      have hp' : AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) p =
          (loopPoint R ((BialgHom.id k _).cocharacter ψ))⁻¹ *
            loopPoint R ((BialgHom.id k _).cocharacter ψ') :=
        (DFunLike.congr_fun (positiveLoopToLoop_app_hom k _ R) p).symm.trans hp
      refine ((loopPoint_mul_eq_loopPoint_mul_iff (R := R) (p := p) (p' := 1)).1 ?_).1
      rw [hp', map_one, mul_one]
      exact mul_inv_cancel_left
        (G := WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] R⸨X⸩)) _ _
    · -- Every coset contains the loop of a cocharacter, by `exists_eq_loopPoint_mul`.
      induction q using QuotientGroup.induction_on with | H g =>
      obtain ⟨ψ, p, rfl⟩ := exists_eq_loopPoint_mul R g
      exact ⟨ψ, QuotientGroup.eq.2 ⟨p,
        (DFunLike.congr_fun (positiveLoopToLoop_app_hom k _ R) p).trans
          (inv_mul_cancel_left _ _).symm⟩⟩

open _root_.TauCeti.HopfAlgebra in
/-- `cocharacterLoopCosetEquiv` sends a cocharacter `ψ` to the left coset of its loop `t^ψ`. -/
-- Not `@[simp]`: `Functor.comp_obj` already rewrites the type of the left-hand side.
theorem cocharacterLoopCosetEquiv_apply (R : CommAlgCat.{w} k) [IsDomain R]
    (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
    cocharacterLoopCosetEquiv R ψ =
      (QuotientGroup.mk (loopPoint R ((BialgHom.id k _).cocharacter ψ)) :
        (loopGroup k (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)))).obj R ⧸
          ((positiveLoopToLoop k (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)))).app R).hom.range) :=
  (rfl)

end SplitTorus

end TauCeti
