/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Product
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Functional
import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap

/-!
# Natural pairings on semi-invariants depend only on the matrix coefficient

Let `C` be a coalgebra over a commutative semiring `R`, let `f : C → D` be a linear map, and let `g`
and `h` be elements of `D`. A vector `m` of a comodule `V` is semi-invariant when `(id ⊗ f)(ρ m) =
m ⊗ g`. A functional `φ` on `V` is semi-invariant when `f (c(φ, v)) = φ v • h` for each `v`, where
`c(φ, v)` is the matrix coefficient.

Suppose that each finite comodule `V` has a bilinear pairing of its semi-invariant vectors with its
semi-invariant functionals, with values in a fixed module, and that these pairings are natural in
`V`. This file proves that the value at `(m, φ)` depends only on the matrix coefficient `c(φ, m)`,
if `R` is a ring and `C` is flat. The proof passes to the quotient of `V` by the kernel of
`v ↦ c(φ, v)`, to which `φ` descends. If the finite comodules are in the universe of `C`, the value
at `(m, φ)` is also the value at the pair of `c(φ, m)` and the counit, on a finite subcomodule of
`C`. The universe of `R` is independent of these.

Excursion operators are the motivation. There `C` is the coordinate ring of a power of an L-group,
the map `f` restricts functions to the diagonal of the dual group, and `g = h = 1`. The composite of
creation, action and annihilation is a pairing of an invariant vector and an invariant functional.
When the excursion construction gives such a natural family, the theorem shows that the operator
depends only on the function of the excursion datum. This file does not construct the operators.

## Main declarations

* `LinearMap.SemiInvariantPairing`: a natural family of pairings on finite comodules.
* `LinearMap.SemiInvariantPairing.pairing_eq_zero_of_matrixCoefficient_eq_zero` and
  `LinearMap.SemiInvariantPairing.pairing_eq_of_matrixCoefficient_eq`: the value depends only on the
  matrix coefficient, over a ring and for flat `C`.
* `LinearMap.SemiInvariantPairing.pairing_eq_pairing_range`: the value is that of the matrix
  coefficient itself, in the regular comodule, for flat `C`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.4.2 and the proof of Theorem VIII.4.1.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  Lemma 10.1.
-/

public section

open CategoryTheory TensorProduct

namespace LinearMap

open TauCeti TauCeti.Comodule

universe u v w

section Semiring

variable {R : Type u} {C : Type v} {D M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [AddCommMonoid D] [Module R D] [AddCommMonoid M] [Module R M]

/-- A natural family of bilinear pairings of the semi-invariant vectors of a finite comodule with
its semi-invariant functionals. -/
@[ext]
structure SemiInvariantPairing (f : C →ₗ[R] D) (g h : D) (M : Type*) [AddCommMonoid M]
    [Module R M] where
  /-- The pairing on a finite comodule. -/
  pairing (V : FGComoduleCat.{u, v, w} R C) :
    f.semiInvariants g V →ₗ[R] f.semiInvariantFunctionals h V →ₗ[R] M
  /-- The pairings are natural in the comodule. -/
  naturality {V W : FGComoduleCat.{u, v, w} R C} (i : Hom R C V W) (m : f.semiInvariants g V)
    (φ : f.semiInvariantFunctionals h W) :
    pairing W ⟨i m, Hom.map_mem_semiInvariants i m.property⟩ φ =
      pairing V m ⟨φ ∘ₗ i.toLinearMap, Hom.comp_mem_semiInvariantFunctionals i φ.property⟩

namespace SemiInvariantPairing

variable {f : C →ₗ[R] D} {g h : D}

/-- **The value of a natural pairing in the regular comodule.** The value at `(m, φ)` is the value
at the matrix coefficient `c(φ, m)` and the counit, on the range of the matrix coefficient morphism
of `φ`. This range is a finite subcomodule of `C`. -/
theorem pairing_eq_pairing_range [Module.Flat R C] (Φ : f.SemiInvariantPairing.{u, v, v} g h M)
    {V : FGComoduleCat.{u, v, v} R C}
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V) :
    Φ.pairing V m φ =
      Φ.pairing (FGComoduleCat.of (R := R) (C := C)
          (Hom.range (matrixCoefficientHom (C := C) φ.val)))
        ⟨(matrixCoefficientHom (C := C) φ.val).codRestrict _ (Hom.mem_range_self _) m,
          Hom.map_mem_semiInvariants _ m.property⟩
        ⟨_, counit_mem_semiInvariantFunctionals φ.property⟩ := by
  refine Eq.symm ((Φ.naturality (V := V) _ m _).trans (congrArg _ (Subtype.ext ?_)))
  refine LinearMap.ext fun v ↦ ?_
  refine Eq.trans (congrArg (Coalgebra.counit (R := R) (A := C)) ?_)
    (counit_matrixCoefficient (C := C) φ.val v)
  exact (Subcomodule.subtype_apply _ _).trans
    ((Hom.codRestrict_apply _ _ _ v).trans (matrixCoefficientHom_apply _ v))

end SemiInvariantPairing

end Semiring

namespace SemiInvariantPairing

-- The product comodule on `M × N` is not a global instance, as in `Comodule.Product`.
attribute [local instance] TauCeti.Comodule.Prod

variable {R : Type u} {C : Type v} {D M : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [Coalgebra R C] [AddCommGroup D] [Module R D]
  [AddCommGroup M] [Module R M] {f : C →ₗ[R] D} {g h : D}

/-- **A natural pairing vanishes when the matrix coefficient is zero**, over a ring and for
flat `C`. -/
theorem pairing_eq_zero_of_matrixCoefficient_eq_zero [Module.Flat R C]
    (Φ : f.SemiInvariantPairing.{u, v, w} g h M) {V : FGComoduleCat.{u, v, w} R C}
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val = 0) : Φ.pairing V m φ = 0 := by
  let := Module.addCommMonoidToAddCommGroup R (M := V)
  -- The functional descends to the quotient by the kernel of the matrix coefficient morphism, and
  -- the image of the vector in this quotient is zero.
  let K := Hom.ker (matrixCoefficientHom (C := C) φ.val)
  have hK : K.toSubmodule ≤ LinearMap.ker φ.val := fun v hv ↦ by
    have hv' := congrArg (Coalgebra.counit (R := R) (A := C))
      (Hom.mem_ker.1 (Subcomodule.mem_toSubmodule.1 hv))
    rwa [matrixCoefficientHom_apply, counit_matrixCoefficient, map_zero] at hv'
  let φ' : Module.Dual R (V ⧸ K.toSubmodule) := K.toSubmodule.liftQ φ.val hK
  have hq : φ' ∘ₗ K.mkQ.toLinearMap = φ.val := Submodule.liftQ_mkQ _ _ _
  have hφ' : φ' ∈ f.semiInvariantFunctionals h (V ⧸ K.toSubmodule) := fun x ↦ by
    obtain ⟨v, rfl⟩ := K.mkQ_surjective x
    rw [matrixCoefficient_map, hq, mem_semiInvariantFunctionals.1 φ.property v]
    exact congrArg (· • h) (LinearMap.congr_fun hq v).symm
  have hm : (⟨K.mkQ m.val, Hom.map_mem_semiInvariants _ m.property⟩ :
      f.semiInvariants g (V ⧸ K.toSubmodule)) = 0 :=
    Subtype.ext ((K.mkQ_eq_zero_iff _).2
      (Hom.mem_ker.2 ((matrixCoefficientHom_apply _ _).trans hc)))
  have hn := Φ.naturality (V := V) (W := FGComoduleCat.of (R := R) (C := C) (V ⧸ K.toSubmodule))
    K.mkQ m ⟨φ', hφ'⟩
  have h0 := congrArg (fun x ↦ Φ.pairing
    (FGComoduleCat.of (R := R) (C := C) (V ⧸ K.toSubmodule)) x ⟨φ', hφ'⟩) hm
  refine (congrArg (Φ.pairing V m) (Subtype.ext hq)).symm.trans (hn.symm.trans (h0.trans ?_))
  rw [map_zero, LinearMap.zero_apply]

/-- **The value of a natural pairing depends only on the matrix coefficient**, over a
ring and for flat `C`. -/
theorem pairing_eq_of_matrixCoefficient_eq [Module.Flat R C]
    (Φ : f.SemiInvariantPairing.{u, v, w} g h M) {V W : FGComoduleCat.{u, v, w} R C}
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (n : f.semiInvariants g W) (ψ : f.semiInvariantFunctionals h W)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val =
      matrixCoefficient (R := R) (C := C) ψ.val n.val) :
    Φ.pairing V m φ = Φ.pairing W n ψ := by
  let P := FGComoduleCat.of (R := R) (C := C) (V × W)
  let i : Hom R C V P := prodInl
  let j : Hom R C W P := prodInr
  let χ : Module.Dual R P := φ.val.coprod (-ψ).val
  have hχl : χ ∘ₗ LinearMap.inl R V W = φ.val := LinearMap.coprod_inl _ _
  have hχr : χ ∘ₗ LinearMap.inr R V W = (-ψ).val := LinearMap.coprod_inr _ _
  have hχi : χ ∘ₗ i.toLinearMap = φ.val := (congrArg (χ ∘ₗ ·) prodInl_toLinearMap).trans hχl
  have hχj : χ ∘ₗ j.toLinearMap = (-ψ).val := (congrArg (χ ∘ₗ ·) prodInr_toLinearMap).trans hχr
  have hcoeff (x : P) : matrixCoefficient (R := R) (C := C) χ x =
      matrixCoefficient (R := R) (C := C) φ.val x.1 +
        matrixCoefficient (R := R) (C := C) (-ψ).val x.2 :=
    (matrixCoefficient_prod χ x).trans (by rw [hχl, hχr])
  have hχ : χ ∈ f.semiInvariantFunctionals h P := mem_semiInvariantFunctionals.2 fun x ↦ by
    rw [hcoeff, map_add, mem_semiInvariantFunctionals.1 φ.property x.1,
      mem_semiInvariantFunctionals.1 (-ψ).property x.2, ← add_smul]
    exact congrArg (· • h) (LinearMap.coprod_apply φ.val (-ψ).val x).symm
  have hneg : matrixCoefficient (R := R) (C := C) (-ψ).val n.val =
      -matrixCoefficient (R := R) (C := C) ψ.val n.val := by
    rw [Submodule.coe_neg, ← matrixCoefficientBilinear_apply_apply, map_neg, LinearMap.neg_apply,
      matrixCoefficientBilinear_apply_apply]
  let mi : f.semiInvariants g P := ⟨i m, Hom.map_mem_semiInvariants i m.property⟩
  let nj : f.semiInvariants g P := ⟨j n, Hom.map_mem_semiInvariants j n.property⟩
  have h0 : Φ.pairing P (mi + nj) ⟨χ, hχ⟩ = 0 := by
    apply Φ.pairing_eq_zero_of_matrixCoefficient_eq_zero
    have hmn : (mi + nj).val = ((m.val, n.val) : V × W) := prodInl_add_prodInr m.val n.val
    rw [hmn]
    refine (hcoeff _).trans ?_
    rw [hneg, hc, add_neg_cancel]
  have hi := Φ.naturality i m ⟨χ, hχ⟩
  have hj := Φ.naturality j n ⟨χ, hχ⟩
  rw [map_add, LinearMap.add_apply, hi, hj] at h0
  simp only [hχi, hχj, Subtype.coe_eta] at h0
  exact add_neg_eq_zero.1 ((congrArg (_ + ·) (map_neg (Φ.pairing W n) ψ)).symm.trans h0)

end SemiInvariantPairing

end LinearMap
