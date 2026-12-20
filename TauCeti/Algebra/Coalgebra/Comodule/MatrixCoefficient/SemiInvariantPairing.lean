/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Product
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap

/-!
# Natural pairings on semi-invariants depend only on the matrix coefficient

Let `C` be a coalgebra over a commutative ring `R`, let `f : C → D` be a linear map, and let `g`
and `h` be elements of `D`. A vector `m` of a comodule `V` is semi-invariant when `(id ⊗ f)(ρ m) =
m ⊗ g`. A functional `φ` on `V` is semi-invariant when `f (c(φ, v)) = φ v • h` for each `v`, where
`c(φ, v)` is the matrix coefficient.

Suppose that each finite comodule `V` has a bilinear pairing of its semi-invariant vectors with its
semi-invariant functionals, with values in a fixed module, and that these pairings are natural in
`V`. This file proves that the value at `(m, φ)` depends only on the matrix coefficient `c(φ, m)`.
It is the value at the pair of `c(φ, m)` and the counit, on a finite subcomodule of `C`.

Excursion operators are the example. There `C` is the coordinate ring of a power of an L-group, the
map `f` restricts functions to the diagonal of the dual group, and `g = h = 1`. The pairing sends an
invariant vector and an invariant functional to the composite of creation, action and annihilation.
The theorem says that the operator depends only on the function of the excursion datum. For `D = 0`
each vector and each functional is semi-invariant.

## Main declarations

* `TauCeti.Comodule.semiInvariants`: the semi-invariant vectors of a comodule.
* `TauCeti.Comodule.semiInvariantFunctionals`: the semi-invariant functionals on a comodule.
* `TauCeti.Comodule.SemiInvariantPairing`: a natural family of pairings on finite comodules.
* `TauCeti.Comodule.SemiInvariantPairing.eq_zero_of_matrixCoefficient_eq_zero` and
  `TauCeti.Comodule.SemiInvariantPairing.eq_of_matrixCoefficient_eq`: the value depends only on the
  matrix coefficient.
* `TauCeti.Comodule.SemiInvariantPairing.apply_eq_range`: the value is that of the matrix
  coefficient itself, in the regular comodule.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.4.2 and the proof of Theorem VIII.4.1.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  Lemma 10.1.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.Comodule

universe u v w

-- The product comodule on `M × N` is not a global instance, as in `Comodule.Product`.
attribute [local instance] Prod

variable {R : Type u} {C : Type v} {D M : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C] [AddCommGroup D] [Module R D]
  [AddCommGroup M] [Module R M]

section Semi

variable (f : C →ₗ[R] D) (g h : D) (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- The semi-invariant vectors of a comodule `V`: the vectors `m` with `(id ⊗ f)(ρ m) = m ⊗ g`. -/
def semiInvariants : Submodule R V :=
  LinearMap.eqLocus (f.lTensor V ∘ₗ coact (R := R) (C := C) (M := V))
    ((TensorProduct.mk R V D).flip g)

/-- The semi-invariant functionals on a comodule `V`: the functionals `φ` for which the matrix
coefficient satisfies `f (c(φ, v)) = φ v • h` for each `v`. -/
def semiInvariantFunctionals : Submodule R (Module.Dual R V) where
  carrier := {φ | ∀ v : V, f (matrixCoefficient (R := R) (C := C) φ v) = φ v • h}
  zero_mem' v := by simp
  add_mem' {φ ψ} hφ hψ v := by simp [hφ v, hψ v, add_smul]
  smul_mem' a φ hφ v := by simp [hφ v, mul_smul]

variable {f g h V}

theorem mem_semiInvariants {m : V} :
    m ∈ semiInvariants f g V ↔ f.lTensor V (coact (R := R) (C := C) m) = m ⊗ₜ[R] g :=
  Iff.rfl

theorem mem_semiInvariantFunctionals {φ : Module.Dual R V} :
    φ ∈ semiInvariantFunctionals f h V ↔
      ∀ v : V, f (matrixCoefficient (R := R) (C := C) φ v) = φ v • h :=
  Iff.rfl

variable {W : Type*} [AddCommMonoid W] [Module R W] [Comodule R C W]

/-- A morphism of comodules takes semi-invariant vectors to semi-invariant vectors. -/
theorem map_mem_semiInvariants (i : Hom R C V W) {m : V} (hm : m ∈ semiInvariants f g V) :
    i m ∈ semiInvariants f g W :=
  i.lTensor_coact_apply_eq_tmul hm

/-- A vector is semi-invariant when its image under an injective morphism is semi-invariant. -/
theorem mem_semiInvariants_of_map [Module.Flat R D] {i : Hom R C V W}
    (hi : Function.Injective i.toLinearMap) {m : V} (hm : i m ∈ semiInvariants f g W) :
    m ∈ semiInvariants f g V := by
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := D) i.toLinearMap hi
  have hm' : f.lTensor W (i.toLinearMap.rTensor C (coact (R := R) (C := C) m)) = i m ⊗ₜ[R] g :=
    (congrArg _ (i.map_coact_apply m)).trans (mem_semiInvariants.1 hm)
  refine Eq.trans ?_ hm'
  exact LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor ..).trans
    (LinearMap.lTensor_comp_rTensor ..).symm) (coact (R := R) (C := C) m)

/-- The pullback of a semi-invariant functional along a morphism of comodules is
semi-invariant. -/
theorem comp_mem_semiInvariantFunctionals (i : Hom R C V W) {φ : Module.Dual R W}
    (hφ : φ ∈ semiInvariantFunctionals f h W) :
    φ ∘ₗ i.toLinearMap ∈ semiInvariantFunctionals f h V := fun v ↦ by
  rw [← matrixCoefficient_map]
  exact hφ (i v)

end Semi

/-- A natural family of bilinear pairings of the semi-invariant vectors of a finite comodule with
its semi-invariant functionals. -/
structure SemiInvariantPairing (f : C →ₗ[R] D) (g h : D) (M : Type*) [AddCommGroup M]
    [Module R M] where
  /-- The pairing on a finite comodule. -/
  pairing (V : FGComoduleCat.{u, v, w} R C) :
    semiInvariants f g V →ₗ[R] semiInvariantFunctionals f h V →ₗ[R] M
  /-- The pairings are natural in the comodule. -/
  naturality {V W : FGComoduleCat.{u, v, w} R C} (i : Hom R C V W) (m : semiInvariants f g V)
    (φ : semiInvariantFunctionals f h W) :
    pairing W ⟨i m, map_mem_semiInvariants i m.property⟩ φ =
      pairing V m ⟨φ ∘ₗ i.toLinearMap, comp_mem_semiInvariantFunctionals i φ.property⟩

namespace SemiInvariantPairing

variable {f : C →ₗ[R] D} {g h : D}

/-- **A natural pairing vanishes when the matrix coefficient is zero.** The vector lies in the
kernel of the matrix coefficient morphism, and the functional is zero on this finite subcomodule. -/
theorem eq_zero_of_matrixCoefficient_eq_zero [IsNoetherianRing R] [Module.Flat R C]
    [Module.Flat R D] (Φ : SemiInvariantPairing.{u, v, w} f g h M)
    {V : FGComoduleCat.{u, v, w} R C}
    (m : semiInvariants f g V) (φ : semiInvariantFunctionals f h V)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val = 0) : Φ.pairing V m φ = 0 := by
  have : IsNoetherian R V :=
    let := Module.addCommMonoidToAddCommGroup R (M := V)
    isNoetherian_of_isNoetherianRing_of_finite R V
  let K := Hom.ker (matrixCoefficientHom (C := C) φ.val)
  have hm : m.val ∈ K := Hom.mem_ker.2 ((matrixCoefficientHom_apply _ _).trans hc)
  let m' : semiInvariants f g K := ⟨⟨m.val, hm⟩, mem_semiInvariants_of_map (i := K.subtype)
    K.subtype_injective (by rw [Subcomodule.subtype_apply]; exact m.property)⟩
  have hi : (⟨K.subtype m'.val, map_mem_semiInvariants _ m'.property⟩ : semiInvariants f g V) = m :=
    Subtype.ext (Subcomodule.subtype_apply _ _)
  have h0 : (⟨φ.val ∘ₗ K.subtype.toLinearMap, comp_mem_semiInvariantFunctionals _ φ.property⟩ :
      semiInvariantFunctionals f h K) = 0 := by
    ext v
    have hv := congrArg (Coalgebra.counit (R := R) (A := C)) (Hom.mem_ker.1 v.property)
    rw [matrixCoefficientHom_apply, counit_matrixCoefficient, map_zero] at hv
    simpa using hv
  have hn := Φ.naturality (V := FGComoduleCat.of (R := R) (C := C) K) (W := V) K.subtype m' φ
  exact (congrArg (fun x ↦ Φ.pairing V x φ) hi).symm.trans
    (hn.trans ((congrArg _ h0).trans (map_zero _)))

/-- **The value of a natural pairing depends only on the matrix coefficient.** -/
theorem eq_of_matrixCoefficient_eq [IsNoetherianRing R] [Module.Flat R C] [Module.Flat R D]
    (Φ : SemiInvariantPairing.{u, v, w} f g h M) {V W : FGComoduleCat.{u, v, w} R C}
    (m : semiInvariants f g V) (φ : semiInvariantFunctionals f h V)
    (n : semiInvariants f g W) (ψ : semiInvariantFunctionals f h W)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val =
      matrixCoefficient (R := R) (C := C) ψ.val n.val) :
    Φ.pairing V m φ = Φ.pairing W n ψ := by
  let P := FGComoduleCat.of (R := R) (C := C) (V × W)
  let i : Hom R C V P := prodInl
  let j : Hom R C W P := prodInr
  let χ : Module.Dual R P := φ.val.coprod (-ψ).val
  have hχi : χ ∘ₗ i.toLinearMap = φ.val := LinearMap.coprod_inl _ _
  have hχj : χ ∘ₗ j.toLinearMap = (-ψ).val := LinearMap.coprod_inr _ _
  have hcoeff (x : P) : matrixCoefficient (R := R) (C := C) χ x =
      matrixCoefficient (R := R) (C := C) φ.val x.1 +
        matrixCoefficient (R := R) (C := C) (-ψ).val x.2 :=
    (matrixCoefficient_prod χ x).trans (by
      rw [show χ ∘ₗ LinearMap.inl R V W = φ.val from hχi,
        show χ ∘ₗ LinearMap.inr R V W = (-ψ).val from hχj])
  have hχ : χ ∈ semiInvariantFunctionals f h P := fun x ↦ by
    rw [hcoeff, map_add, φ.property x.1, (-ψ).property x.2, ← add_smul]
    rfl
  let mi : semiInvariants f g P := ⟨i m, map_mem_semiInvariants i m.property⟩
  let nj : semiInvariants f g P := ⟨j n, map_mem_semiInvariants j n.property⟩
  have h0 : Φ.pairing P (mi + nj) ⟨χ, hχ⟩ = 0 := by
    apply Φ.eq_zero_of_matrixCoefficient_eq_zero
    have hmn : (mi + nj).val = ((m.val, n.val) : V × W) := prodInl_add_prodInr m.val n.val
    rw [hmn]
    refine (hcoeff _).trans ?_
    have hneg := map_neg (matrixCoefficientBilinear (R := R) (C := C) (M := W)) ψ.val
    have hneg' := LinearMap.congr_fun hneg n.val
    refine (congrArg₂ (· + ·) hc hneg').trans ?_
    exact add_neg_cancel _
  have hi := Φ.naturality i m ⟨χ, hχ⟩
  have hj := Φ.naturality j n ⟨χ, hχ⟩
  rw [map_add, LinearMap.add_apply, hi, hj] at h0
  simp only [hχi, hχj, Subtype.coe_eta] at h0
  exact add_neg_eq_zero.1 ((congrArg (_ + ·) (map_neg (Φ.pairing W n) ψ)).symm.trans h0)

/-- The counit is a semi-invariant functional on the range of the matrix coefficient morphism of a
semi-invariant functional. -/
theorem counit_mem_semiInvariantFunctionals [Module.Flat R C] {V : Type*} [AddCommMonoid V]
    [Module R V] [Comodule R C V] {φ : Module.Dual R V}
    (hφ : φ ∈ semiInvariantFunctionals f h V) :
    Coalgebra.counit (R := R) (A := C) ∘ₗ
        (Hom.range (matrixCoefficientHom (C := C) φ)).subtype.toLinearMap ∈
      semiInvariantFunctionals f h (Hom.range (matrixCoefficientHom (C := C) φ)) := by
  rintro ⟨c, hc⟩
  obtain ⟨v, hv⟩ := Hom.mem_range.1 hc
  have hcv : c = matrixCoefficient (R := R) (C := C) φ v :=
    hv.symm.trans (matrixCoefficientHom_apply φ v)
  have hcounit : Coalgebra.counit (R := R) (A := C)
      ((Hom.range (matrixCoefficientHom (C := C) φ)).subtype ⟨c, hc⟩) = φ v := by
    rw [Subcomodule.subtype_apply, ← counit_matrixCoefficient (C := C) φ v, ← hcv]
  rw [← matrixCoefficient_map, matrixCoefficient_counit_self, Subcomodule.subtype_apply]
  refine (congrArg f hcv).trans ((hφ v).trans ?_)
  exact congrArg (· • h) hcounit.symm

/-- **The value of a natural pairing in the regular comodule.** The value at `(m, φ)` is the value
at the matrix coefficient `c(φ, m)` and the counit, on the range of the matrix coefficient morphism
of `φ`. This range is a finite subcomodule of `C`. -/
theorem apply_eq_range [Module.Flat R C] (Φ : SemiInvariantPairing.{u, v, v} f g h M)
    {V : FGComoduleCat.{u, v, v} R C}
    (m : semiInvariants f g V) (φ : semiInvariantFunctionals f h V)
    [Module.Finite R (Hom.range (matrixCoefficientHom (C := C) φ.val))] :
    Φ.pairing V m φ =
      Φ.pairing (FGComoduleCat.of (R := R) (C := C)
          (Hom.range (matrixCoefficientHom (C := C) φ.val)))
        ⟨(matrixCoefficientHom (C := C) φ.val).codRestrict _ (Hom.mem_range_self _) m,
          map_mem_semiInvariants _ m.property⟩
        ⟨_, counit_mem_semiInvariantFunctionals φ.property⟩ := by
  refine Eq.symm ((Φ.naturality (V := V) _ m _).trans (congrArg _ (Subtype.ext ?_)))
  refine LinearMap.ext fun v ↦ ?_
  refine Eq.trans (congrArg (Coalgebra.counit (R := R) (A := C)) ?_)
    (counit_matrixCoefficient (C := C) φ.val v)
  exact (Subcomodule.subtype_apply _ _).trans
    ((Hom.codRestrict_apply _ _ _ v).trans (matrixCoefficientHom_apply _ v))

end SemiInvariantPairing

end TauCeti.Comodule
