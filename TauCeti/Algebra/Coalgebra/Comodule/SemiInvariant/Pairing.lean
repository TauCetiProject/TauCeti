/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Functional
import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# Natural pairings on semi-invariants depend only on the matrix coefficient

Let `C` be a coalgebra over a commutative semiring `R`, let `f : C → D` be a linear map, and let `g`
and `h` be elements of `D`. A vector `m` of a comodule `V` is semi-invariant when `(id ⊗ f)(ρ m) =
m ⊗ g`. A functional `φ` on `V` is semi-invariant when `f (c(φ, v)) = φ v • h` for each `v`, where
`c(φ, v)` is the matrix coefficient.

Fix a class `P` of finite comodules, closed under binary products and containing all finite
comodules that embed linearly in `C`. Suppose each `V` in `P` has a bilinear pairing of its
semi-invariant vectors with its semi-invariant functionals, with values in a
fixed module, and that these pairings are natural in
`V`. This file proves that the value at `(m, φ)` depends only on the matrix coefficient `c(φ, m)`,
if `C` is flat. The proof maps `V` to the range of `v ↦ c(φ, v)`, on which the counit restricts to a
semi-invariant functional that pulls back to `φ`. If the finite comodules are in the universe of
`C`, the value at `(m, φ)` is also the value at the pair of `c(φ, m)` and the counit, on a finite
subcomodule of `C`. The universe of `R` is independent of these.

Excursion operators are the motivation. There `C` is the coordinate ring of a power of an L-group,
the map `f` restricts functions to the diagonal of the dual group, and `g = h = 1`. The composite of
creation, action and annihilation is a pairing of an invariant vector and an invariant functional.
Over a principal ideal domain with flat `C`, take `P` to mean finite projective. Products stay
projective, and a finite module embedding in `C` is torsion-free and hence free. In particular
the pairing need only be supplied on finite projective representations in this case. This file
does not construct the operators or prove their naturality.

## Main declarations

* `LinearMap.SemiInvariantPairing`: a natural family on a class of finite comodules.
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
its semi-invariant functionals, defined on the full subcategory selected by `P`. -/
@[ext]
structure SemiInvariantPairing (f : C →ₗ[R] D) (g h : D) (M : Type*) [AddCommMonoid M]
    [Module R M] (P : FGComoduleCat.{u, v, w} R C → Prop) where
  /-- The pairing on a finite comodule. -/
  pairing (V : FGComoduleCat.{u, v, w} R C) (_ : P V) :
    f.semiInvariants g V →ₗ[R] f.semiInvariantFunctionals h V →ₗ[R] M
  /-- The pairings are natural in the comodule. -/
  naturality {V W : FGComoduleCat.{u, v, w} R C}
    (hV : P V) (hW : P W) (i : Hom R C V W) (m : f.semiInvariants g V)
    (φ : f.semiInvariantFunctionals h W) :
    pairing W hW ⟨i m, Hom.map_mem_semiInvariants i m.property⟩ φ =
      pairing V hV m ⟨φ ∘ₗ i.toLinearMap, Hom.comp_mem_semiInvariantFunctionals i φ.property⟩

namespace SemiInvariantPairing

variable {f : C →ₗ[R] D} {g h : D}

/-- **The value of a natural pairing in the regular comodule.** The value at `(m, φ)` is the value
at the matrix coefficient `c(φ, m)` and the counit, on the range of the matrix coefficient morphism
of `φ`. This range is a finite subcomodule of `C`. -/
theorem pairing_eq_pairing_range [Module.Flat R C]
    {P : FGComoduleCat.{u, v, v} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, v} R C) (i : U →ₗ[R] C), Function.Injective i → P U)
    {V : FGComoduleCat.{u, v, v} R C} (hV : P V)
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V) :
    Φ.pairing V hV m φ =
      Φ.pairing (FGComoduleCat.of (R := R) (C := C)
          (Hom.range (matrixCoefficientHom (C := C) φ.val)))
        (hC _ (Hom.range (matrixCoefficientHom (C := C) φ.val)).toSubmodule.subtype
          (Submodule.subtype_injective _))
        ⟨(matrixCoefficientHom (C := C) φ.val).codRestrict _ (Hom.mem_range_self _) m,
          Hom.map_mem_semiInvariants _ m.property⟩
        ⟨_, counit_comp_subtype_mem_semiInvariantFunctionals φ.property⟩ := by
  refine Eq.symm ((Φ.naturality hV _ _ m _).trans (congrArg _ (Subtype.ext ?_)))
  exact TauCeti.Comodule.counit_comp_subtype_comp_codRestrict_matrixCoefficientHom φ.val

/-- If two semi-invariant vectors of one comodule have the same matrix coefficient with `φ`, then
they have the same value with `φ`. -/
private theorem pairing_eq_of_matrixCoefficient_eq_self [Module.Flat R C]
    {P : FGComoduleCat.{u, v, w} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, w} R C) (i : U →ₗ[R] C), Function.Injective i → P U)
    {V : FGComoduleCat.{u, v, w} R C} (hV : P V)
    (m n : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val =
      matrixCoefficient (R := R) (C := C) φ.val n.val) :
    Φ.pairing V hV m φ = Φ.pairing V hV n φ := by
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
  have hW : P W := hC W (E.toSubmodule.subtype ∘ₗ e.symm.toLinearMap)
    (E.toSubmodule.subtype_injective.comp e.symm.injective)
  let q : Hom R C V W := (transportToHom (R := R) (C := C) e).comp r
  let ε : f.semiInvariantFunctionals h W :=
    ⟨_, Hom.comp_mem_semiInvariantFunctionals (transportInvHom (R := R) (C := C) e)
      (counit_comp_subtype_mem_semiInvariantFunctionals φ.property)⟩
  have hε : ε.val ∘ₗ q.toLinearMap = φ.val := LinearMap.ext fun v ↦ by
    have he : transportInvHom (R := R) (C := C) e (q v) = r v := by simp [q]
    have hp := LinearMap.congr_fun
      (TauCeti.Comodule.counit_comp_subtype_comp_codRestrict_matrixCoefficientHom (C := C) φ.val) v
    exact (congrArg (fun x : E ↦ Coalgebra.counit (R := R) (A := C) (E.subtype x)) he).trans hp
  have hmn : q m = q n := congrArg (transportToHom (R := R) (C := C) e)
    (Subtype.ext ((hr m).trans (hc.trans (hr n).symm)))
  have key (x : f.semiInvariants g V) : Φ.pairing V hV x φ =
      Φ.pairing W hW ⟨q x, Hom.map_mem_semiInvariants q x.property⟩ ε :=
    ((Φ.naturality hV hW q x ε).trans (congrArg _ (Subtype.ext hε))).symm
  rw [key m, key n]
  exact congrArg (fun x ↦ Φ.pairing W hW x ε) (Subtype.ext hmn)

/-- **A natural pairing vanishes when the matrix coefficient is zero**, for flat `C`. -/
theorem pairing_eq_zero_of_matrixCoefficient_eq_zero [Module.Flat R C]
    {P : FGComoduleCat.{u, v, w} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, w} R C) (i : U →ₗ[R] C), Function.Injective i → P U)
    {V : FGComoduleCat.{u, v, w} R C} (hV : P V)
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val = 0) :
    Φ.pairing V hV m φ = 0 := by
  rw [Φ.pairing_eq_of_matrixCoefficient_eq_self hC hV m 0 φ (by rw [hc]; simp), map_zero,
    LinearMap.zero_apply]

-- The product comodule on `M × N` is not a global instance, as in `Comodule.Product`.
attribute [local instance] TauCeti.Comodule.Prod

/-- **The value of a natural pairing depends only on the matrix coefficient**, for flat `C`. -/
theorem pairing_eq_of_matrixCoefficient_eq [Module.Flat R C]
    {P : FGComoduleCat.{u, v, w} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, w} R C) (i : U →ₗ[R] C), Function.Injective i → P U)
    (hprod : ∀ (U V : FGComoduleCat.{u, v, w} R C), P U → P V →
      P (FGComoduleCat.of (R := R) (C := C) (U × V)))
    {V W : FGComoduleCat.{u, v, w} R C} (hV : P V) (hW : P W)
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (n : f.semiInvariants g W) (ψ : f.semiInvariantFunctionals h W)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val =
      matrixCoefficient (R := R) (C := C) ψ.val n.val) :
    Φ.pairing V hV m φ = Φ.pairing W hW n ψ := by
  have hVW := hprod V W hV hW
  let VW := FGComoduleCat.of (R := R) (C := C) (V × W)
  let i : Hom R C V VW := prodInl
  let j : Hom R C W VW := prodInr
  let χ : Module.Dual R VW := φ.val.coprod ψ.val
  have hχl : χ ∘ₗ LinearMap.inl R V W = φ.val := LinearMap.coprod_inl _ _
  have hχr : χ ∘ₗ LinearMap.inr R V W = ψ.val := LinearMap.coprod_inr _ _
  have hχi : χ ∘ₗ i.toLinearMap = φ.val := (congrArg (χ ∘ₗ ·) prodInl_toLinearMap).trans hχl
  have hχj : χ ∘ₗ j.toLinearMap = ψ.val := (congrArg (χ ∘ₗ ·) prodInr_toLinearMap).trans hχr
  have hχ : χ ∈ f.semiInvariantFunctionals h VW := by
    have hadd := add_mem (Hom.comp_mem_semiInvariantFunctionals (prodFst : Hom R C VW V) φ.property)
      (Hom.comp_mem_semiInvariantFunctionals (prodSnd : Hom R C VW W) ψ.property)
    have hsum : φ.val ∘ₗ (prodFst : Hom R C VW V).toLinearMap +
        ψ.val ∘ₗ (prodSnd : Hom R C VW W).toLinearMap = χ := by
      rw [prodFst_toLinearMap, prodSnd_toLinearMap]
      exact LinearMap.ext fun x ↦ (LinearMap.coprod_apply φ.val ψ.val x).symm
    exact hsum ▸ hadd
  have hi := Φ.naturality hV hVW i m ⟨χ, hχ⟩
  have hj := Φ.naturality hW hVW j n ⟨χ, hχ⟩
  simp only [hχi, hχj, Subtype.coe_eta] at hi hj
  refine hi.symm.trans
    (Eq.trans (Φ.pairing_eq_of_matrixCoefficient_eq_self hC hVW _ _ _ ?_) hj)
  refine (matrixCoefficient_map i χ m.val).trans
    (Eq.trans ?_ (matrixCoefficient_map j χ n.val).symm)
  rw [hχi, hχj, hc]

end SemiInvariantPairing

end LinearMap
