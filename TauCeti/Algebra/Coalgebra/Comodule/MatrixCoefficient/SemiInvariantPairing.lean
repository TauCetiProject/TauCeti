/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Functional
import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# Natural pairings on semi-invariants depend only on the matrix coefficient

Let `C` be a coalgebra over a commutative semiring `R`, let `f : C → D` be a linear map, and let `g`
and `h` be elements of `D`. A vector `m` of a comodule `V` is semi-invariant when `(id ⊗ f)(ρ m) =
m ⊗ g`. A functional `φ` on `V` is semi-invariant when `f (c(φ, v)) = φ v • h` for each `v`, where
`c(φ, v)` is the matrix coefficient.

Suppose that each finite comodule `V` has a bilinear pairing of its semi-invariant vectors with its
semi-invariant functionals, with values in a fixed module, and that these pairings are natural in
`V`. This file proves that the value at `(m, φ)` depends only on the matrix coefficient `c(φ, m)`,
if `C` is flat. The proof maps `V` to the range of `v ↦ c(φ, v)`, on which the counit restricts to a
semi-invariant functional that pulls back to `φ`. If the finite comodules are in the universe of
`C`, the value at `(m, φ)` is also the value at the pair of `c(φ, m)` and the counit, on a finite
subcomodule of `C`. The universe of `R` is independent of these.

Excursion operators are the motivation. There `C` is the coordinate ring of a power of an L-group,
the map `f` restricts functions to the diagonal of the dual group, and `g = h = 1`. The composite of
creation, action and annihilation is a pairing of an invariant vector and an invariant functional.
When the excursion construction gives such a natural family, the theorem shows that the operator
depends only on the function of the excursion datum, for a fixed index set and a fixed action tuple.
This file does not construct the operators.

## Main declarations

* `LinearMap.SemiInvariantPairing`: a natural family of pairings on finite comodules.
* `LinearMap.SemiInvariantPairing.pairing_eq_zero_of_matrixCoefficient_eq_zero` and
  `LinearMap.SemiInvariantPairing.pairing_eq_of_matrixCoefficient_eq`: the value depends only on the
  matrix coefficient, for flat `C`.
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

/-- The counit on the range of a matrix coefficient morphism pulls back to its functional. -/
theorem counit_comp_range_matrixCoefficientHom {V : Type*} [AddCommMonoid V] [Module R V]
    [Comodule R C V] [Module.Flat R C] (φ : Module.Dual R V) :
    Coalgebra.counit (R := R) (A := C) ∘ₗ
        (Hom.range (matrixCoefficientHom (C := C) φ)).subtype.toLinearMap ∘ₗ
          ((matrixCoefficientHom (C := C) φ).codRestrict _ (Hom.mem_range_self _)).toLinearMap =
      φ := by
  refine LinearMap.ext fun v ↦ ?_
  refine Eq.trans (congrArg (Coalgebra.counit (R := R) (A := C)) ?_)
    (counit_matrixCoefficient (C := C) φ v)
  exact (Subcomodule.subtype_apply _ _).trans
    ((Hom.codRestrict_apply _ _ _ v).trans (matrixCoefficientHom_apply _ v))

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
  exact counit_comp_range_matrixCoefficientHom φ.val

/-- If two semi-invariant vectors of one comodule have the same matrix coefficient with `φ`, then
they have the same value with `φ`. -/
private theorem pairing_eq_of_matrixCoefficient_eq_self [Module.Flat R C]
    (Φ : f.SemiInvariantPairing.{u, v, w} g h M) {V : FGComoduleCat.{u, v, w} R C}
    (m n : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val =
      matrixCoefficient (R := R) (C := C) φ.val n.val) : Φ.pairing V m φ = Φ.pairing V n φ := by
  -- The range `E` of the matrix coefficient morphism is in the universe of `C`. It is a quotient of
  -- `V`, so it has a copy in the universe of `V`.
  let E := Hom.range (matrixCoefficientHom (C := C) φ.val)
  let r : Hom R C V E := (matrixCoefficientHom (C := C) φ.val).codRestrict _ (Hom.mem_range_self _)
  have hr (v : V) : (r v : C) = matrixCoefficient (R := R) (C := C) φ.val v :=
    (Hom.codRestrict_apply _ _ _ v).trans (matrixCoefficientHom_apply _ v)
  have : Small.{w} E := small_subset (s := Set.range (matrixCoefficientHom (C := C) φ.val))
    fun _ hx ↦ Hom.mem_range.mp hx
  let e : E ≃ₗ[R] Shrink.{w} E := (Shrink.linearEquiv R E).symm
  let : Comodule R C (Shrink.{w} E) := Transport (R := R) (C := C) e
  have : Module.Finite R (Shrink.{w} E) := Module.Finite.equiv e
  let W := FGComoduleCat.of (R := R) (C := C) (Shrink.{w} E)
  let q : Hom R C V W := (transportToHom (R := R) (C := C) e).comp r
  let ε : f.semiInvariantFunctionals h W :=
    ⟨_, Hom.comp_mem_semiInvariantFunctionals (transportInvHom (R := R) (C := C) e)
      (counit_mem_semiInvariantFunctionals φ.property)⟩
  have hε : ε.val ∘ₗ q.toLinearMap = φ.val := LinearMap.ext fun v ↦ by
    have he : transportInvHom (R := R) (C := C) e (q v) = r v := by simp [q]
    have hp := LinearMap.congr_fun (counit_comp_range_matrixCoefficientHom (C := C) φ.val) v
    exact (congrArg (fun x : E ↦ Coalgebra.counit (R := R) (A := C) (E.subtype x)) he).trans hp
  have hmn : q m = q n := congrArg (transportToHom (R := R) (C := C) e)
    (Subtype.ext ((hr m).trans (hc.trans (hr n).symm)))
  have key (x : f.semiInvariants g V) : Φ.pairing V x φ =
      Φ.pairing W ⟨q x, Hom.map_mem_semiInvariants q x.property⟩ ε :=
    ((Φ.naturality q x ε).trans (congrArg _ (Subtype.ext hε))).symm
  rw [key m, key n]
  exact congrArg (fun x ↦ Φ.pairing W x ε) (Subtype.ext hmn)

/-- **A natural pairing vanishes when the matrix coefficient is zero**, for flat `C`. -/
theorem pairing_eq_zero_of_matrixCoefficient_eq_zero [Module.Flat R C]
    (Φ : f.SemiInvariantPairing.{u, v, w} g h M) {V : FGComoduleCat.{u, v, w} R C}
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val = 0) : Φ.pairing V m φ = 0 := by
  rw [Φ.pairing_eq_of_matrixCoefficient_eq_self m 0 φ (by rw [hc]; simp), map_zero,
    LinearMap.zero_apply]

-- The product comodule on `M × N` is not a global instance, as in `Comodule.Product`.
attribute [local instance] TauCeti.Comodule.Prod

/-- **The value of a natural pairing depends only on the matrix coefficient**, for flat `C`. -/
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
  let χ : Module.Dual R P := φ.val.coprod ψ.val
  have hχl : χ ∘ₗ LinearMap.inl R V W = φ.val := LinearMap.coprod_inl _ _
  have hχr : χ ∘ₗ LinearMap.inr R V W = ψ.val := LinearMap.coprod_inr _ _
  have hχi : χ ∘ₗ i.toLinearMap = φ.val := (congrArg (χ ∘ₗ ·) prodInl_toLinearMap).trans hχl
  have hχj : χ ∘ₗ j.toLinearMap = ψ.val := (congrArg (χ ∘ₗ ·) prodInr_toLinearMap).trans hχr
  have hχ : χ ∈ f.semiInvariantFunctionals h P := by
    have hadd := add_mem (Hom.comp_mem_semiInvariantFunctionals (prodFst : Hom R C P V) φ.property)
      (Hom.comp_mem_semiInvariantFunctionals (prodSnd : Hom R C P W) ψ.property)
    have hsum : φ.val ∘ₗ (prodFst : Hom R C P V).toLinearMap +
        ψ.val ∘ₗ (prodSnd : Hom R C P W).toLinearMap = χ := by
      rw [prodFst_toLinearMap, prodSnd_toLinearMap]
      exact LinearMap.ext fun x ↦ (LinearMap.coprod_apply φ.val ψ.val x).symm
    exact hsum ▸ hadd
  have hi := Φ.naturality i m ⟨χ, hχ⟩
  have hj := Φ.naturality j n ⟨χ, hχ⟩
  simp only [hχi, hχj, Subtype.coe_eta] at hi hj
  refine hi.symm.trans (Eq.trans (Φ.pairing_eq_of_matrixCoefficient_eq_self _ _ _ ?_) hj)
  refine (matrixCoefficient_map i χ m.val).trans
    (Eq.trans ?_ (matrixCoefficient_map j χ n.val).symm)
  rw [hχi, hχj, hc]

end SemiInvariantPairing

end LinearMap
