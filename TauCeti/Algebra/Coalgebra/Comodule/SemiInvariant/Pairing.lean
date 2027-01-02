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

Fix a class `P` of finite comodules containing all finite comodules that embed into the
regular comodule `C`. Suppose each `V` in `P` has a bilinear pairing of its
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
Over a principal ideal domain with flat `C`, take `P` to mean finite projective. A finite module
embedding in `C` is
torsion-free and hence free. In particular
the pairing need only be supplied on finite projective representations in this case. This file
does not construct the operators or prove their naturality.

## Main declarations

* `LinearMap.SemiInvariantPairing`: a natural family on a class of finite comodules.
* `LinearMap.SemiInvariantPairing.pairing_eq_zero_of_matrixCoefficient_eq_zero` and
  `LinearMap.SemiInvariantPairing.pairing_eq_of_matrixCoefficient_eq`: the value depends only on the
  matrix coefficient if `C` is flat and `P` contains every finite comodule that embeds into
  the regular comodule `C`.
* `LinearMap.SemiInvariantPairing.pairing_eq_add_of_matrixCoefficient_eq_add`: under the same
  hypotheses, the value is additive in the matrix coefficient.
* `LinearMap.SemiInvariantPairing.coefficientMap`: under the same hypotheses, the linear map on a
  submodule of matrix coefficients whose value at the coefficient of `(m, φ)` is the pairing. It is
  the only linear map with these values (`LinearMap.SemiInvariantPairing.eq_coefficientMap`).
* `LinearMap.SemiInvariantPairing.pairing_eq_pairing_range`: for flat `C` and `w = v`,
  the value at `(m, φ)` equals the value at the matrix coefficient and the counit on the finite
  range of `matrixCoefficientHom φ` when this subcomodule of `C` belongs to `P`.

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

/-- **Evaluation on the finite range of the matrix coefficient morphism.** Suppose `C` is flat
and the finite comodules have the same universe as `C` (`w = v`). If the range of
`matrixCoefficientHom φ` belongs to `P`, the pairing at `(m, φ)` equals the pairing at
`c(φ, m)` and the counit restricted to this finite subcomodule of `C`. -/
theorem pairing_eq_pairing_range [Module.Flat R C]
    {P : FGComoduleCat.{u, v, v} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    {V : FGComoduleCat.{u, v, v} R C} (hV : P V)
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (hE : P (FGComoduleCat.of (R := R) (C := C)
      (Hom.range (matrixCoefficientHom (C := C) φ.val)))) :
    Φ.pairing V hV m φ =
      Φ.pairing (FGComoduleCat.of (R := R) (C := C)
          (Hom.range (matrixCoefficientHom (C := C) φ.val)))
        hE
        ⟨(matrixCoefficientHom (C := C) φ.val).codRestrict _ (Hom.mem_range_self _) m,
          Hom.map_mem_semiInvariants _ m.property⟩
        ⟨_,
          counit_comp_subtype_range_matrixCoefficientHom_mem_semiInvariantFunctionals
            φ.property⟩ := by
  refine Eq.symm ((Φ.naturality hV _ _ m _).trans (congrArg _ (Subtype.ext ?_)))
  simp only [LinearMap.comp_assoc]
  rw [← Hom.comp_toLinearMap, Hom.subtype_comp_codRestrict,
      Module.Dual.counit_comp_matrixCoefficientHom]

/-- For a semi-invariant functional `χ` on `T`, there exist a finite `U` in `P`
in the same universe, a map `q : T → U` constant on the fibres of the matrix coefficient of `χ`,
and a semi-invariant functional `ε` on `U`. For each `V` in `P` and each morphism `i : V → T`,
the pairing at
`(m, χ ∘ i)` equals its value at `(q (i m), ε)`. -/
private theorem exists_pairing_eq_pairing_of_comp_eq [Module.Flat R C]
    {P : FGComoduleCat.{u, v, w} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, w} R C) (i : Hom R C U C), Function.Injective i → P U)
    (T : FGComoduleCat.{u, v, w} R C) (χ : f.semiInvariantFunctionals h T) :
    ∃ (U : FGComoduleCat.{u, v, w} R C) (hU : P U) (q : Hom R C T U)
      (ε : f.semiInvariantFunctionals h U),
      (∀ x y : T, matrixCoefficient (R := R) (C := C) χ.val x =
        matrixCoefficient (R := R) (C := C) χ.val y → q x = q y) ∧
      ∀ (V : FGComoduleCat.{u, v, w} R C) (hV : P V) (i : Hom R C V T)
        (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V),
        χ.val ∘ₗ i.toLinearMap = φ.val →
        Φ.pairing V hV m φ = Φ.pairing U hU
          ⟨(q.comp i) m, Hom.map_mem_semiInvariants _ m.property⟩ ε := by
  let E := Hom.range (matrixCoefficientHom (C := C) χ.val)
  let r : Hom R C T E := (matrixCoefficientHom (C := C) χ.val).codRestrict _ (Hom.mem_range_self _)
  have hr (v : T) : (r v : C) = matrixCoefficient (R := R) (C := C) χ.val v :=
    (Hom.codRestrict_apply _ _ _ v).trans (matrixCoefficientHom_apply _ v)
  have : Small.{w} E := small_subset (s := Set.range (matrixCoefficientHom (C := C) χ.val))
    fun _ hx ↦ Hom.mem_range.mp hx
  let U := FGComoduleCat.of (R := R) (C := C) (Shrink.{w} E)
  have hU : P U := hC U (E.subtype.comp (ofShrink R C E))
    ((Subcomodule.subtype_injective E).comp (ofShrink_bijective R C E).injective)
  let q : Hom R C T U := (toShrink R C E).comp r
  let ε : f.semiInvariantFunctionals h U :=
    ⟨_, Hom.comp_mem_semiInvariantFunctionals (ofShrink R C E)
      (counit_comp_subtype_range_matrixCoefficientHom_mem_semiInvariantFunctionals χ.property)⟩
  have hε : ε.val ∘ₗ q.toLinearMap = χ.val := by
    simp only [ε, q, Hom.comp_toLinearMap, ofShrink_toLinearMap, toShrink_toLinearMap,
      LinearMap.comp_assoc, LinearEquiv.comp_symm_assoc]
    rw [← Hom.comp_toLinearMap, Hom.subtype_comp_codRestrict,
      Module.Dual.counit_comp_matrixCoefficientHom]
  refine ⟨U, hU, q, ε, ?_, ?_⟩
  · intro x y hxy
    have heq : r x = r y := Subtype.ext (by rw [hr, hr, hxy])
    exact congrArg (toShrink R C E) heq
  · intro V hV i m φ hφ
    have hpull : ε.val ∘ₗ (q.comp i).toLinearMap = φ.val := by
      rw [Hom.comp_toLinearMap, ← LinearMap.comp_assoc, hε, hφ]
    have hi := Φ.naturality hV hU (q.comp i) m ε
    simpa only [hpull, Subtype.coe_eta] using hi.symm

-- The product comodule on `M × N` is not a global instance, as in `Comodule.Product`.
attribute [local instance] TauCeti.Comodule.Prod

/-- **A natural pairing is additive in the matrix coefficient**
if `C` is flat and `P` contains every finite comodule that embeds into the regular comodule `C`.
The three comodules can be different. -/
theorem pairing_eq_add_of_matrixCoefficient_eq_add [Module.Flat R C]
    {P : FGComoduleCat.{u, v, w} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, w} R C) (i : Hom R C U C), Function.Injective i → P U)
    {V W X : FGComoduleCat.{u, v, w} R C} (hV : P V) (hW : P W) (hX : P X)
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (n : f.semiInvariants g W) (ψ : f.semiInvariantFunctionals h W)
    (l : f.semiInvariants g X) (χ : f.semiInvariantFunctionals h X)
    (hc : matrixCoefficient (R := R) (C := C) χ.val l.val =
      matrixCoefficient (R := R) (C := C) φ.val m.val +
        matrixCoefficient (R := R) (C := C) ψ.val n.val) :
    Φ.pairing X hX l χ = Φ.pairing V hV m φ + Φ.pairing W hW n ψ := by
  let VW := FGComoduleCat.of (R := R) (C := C) (V × W)
  let Y := FGComoduleCat.of (R := R) (C := C) (VW × X)
  let i : Hom R C V Y := (prodInl : Hom R C VW (VW × X)).comp (prodInl : Hom R C V (V × W))
  let j : Hom R C W Y := (prodInl : Hom R C VW (VW × X)).comp (prodInr : Hom R C W (V × W))
  let k : Hom R C X Y := (prodInr : Hom R C X (VW × X))
  let φψ : f.semiInvariantFunctionals h VW :=
    ⟨_, coprod_mem_semiInvariantFunctionals φ.property ψ.property⟩
  let ω : f.semiInvariantFunctionals h Y :=
    ⟨_, coprod_mem_semiInvariantFunctionals φψ.property χ.property⟩
  have hl : ω.val ∘ₗ (prodInl : Hom R C VW (VW × X)).toLinearMap = φψ.val :=
    (congrArg (ω.val ∘ₗ ·) prodInl_toLinearMap).trans (LinearMap.coprod_inl _ _)
  have hi : ω.val ∘ₗ i.toLinearMap = φ.val :=
    (congrArg (· ∘ₗ (prodInl : Hom R C V (V × W)).toLinearMap) hl).trans
      ((congrArg (φψ.val ∘ₗ ·) prodInl_toLinearMap).trans (LinearMap.coprod_inl _ _))
  have hj : ω.val ∘ₗ j.toLinearMap = ψ.val :=
    (congrArg (· ∘ₗ (prodInr : Hom R C W (V × W)).toLinearMap) hl).trans
      ((congrArg (φψ.val ∘ₗ ·) prodInr_toLinearMap).trans (LinearMap.coprod_inr _ _))
  have hk : ω.val ∘ₗ k.toLinearMap = χ.val :=
    (congrArg (ω.val ∘ₗ ·) prodInr_toLinearMap).trans (LinearMap.coprod_inr _ _)
  obtain ⟨U, hU, q, ε, hq, hp⟩ := Φ.exists_pairing_eq_pairing_of_comp_eq hC Y ω
  have hqk : (q.comp k) l = (q.comp i) m + (q.comp j) n := by
    simp only [Hom.coe_comp, Function.comp_apply]
    rw [← map_add]
    apply hq
    rw [matrixCoefficient_add, matrixCoefficient_map, matrixCoefficient_map,
      matrixCoefficient_map, hi, hj, hk, hc]
  rw [hp V hV i m φ hi, hp W hW j n ψ hj, hp X hX k l χ hk, ← LinearMap.add_apply, ← map_add]
  exact congrArg (fun x ↦ Φ.pairing U hU x ε) (Subtype.ext hqk)

/-- **The value of a natural pairing depends only on the matrix coefficient**
if `C` is flat and `P` contains every finite comodule that embeds into the regular comodule `C`. -/
theorem pairing_eq_of_matrixCoefficient_eq [Module.Flat R C]
    {P : FGComoduleCat.{u, v, w} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, w} R C) (i : Hom R C U C), Function.Injective i → P U)
    {V W : FGComoduleCat.{u, v, w} R C} (hV : P V) (hW : P W)
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (n : f.semiInvariants g W) (ψ : f.semiInvariantFunctionals h W)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val =
      matrixCoefficient (R := R) (C := C) ψ.val n.val) :
    Φ.pairing V hV m φ = Φ.pairing W hW n ψ := by
  have h := Φ.pairing_eq_add_of_matrixCoefficient_eq_add hC hW hV hV n ψ 0 φ m φ
    (by simpa using hc)
  simpa using h

/-- **A natural pairing vanishes when the matrix coefficient is zero**
if `C` is flat and `P` contains every finite comodule that embeds into the regular comodule `C`. -/
theorem pairing_eq_zero_of_matrixCoefficient_eq_zero [Module.Flat R C]
    {P : FGComoduleCat.{u, v, w} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, w} R C) (i : Hom R C U C), Function.Injective i → P U)
    {V : FGComoduleCat.{u, v, w} R C} (hV : P V)
    (m : f.semiInvariants g V) (φ : f.semiInvariantFunctionals h V)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val = 0) :
    Φ.pairing V hV m φ = 0 := by
  rw [Φ.pairing_eq_of_matrixCoefficient_eq hC hV hV m φ 0 φ (by rw [hc]; simp), map_zero,
    LinearMap.zero_apply]

/-- **The linear map on matrix coefficients given by a natural pairing.** Let `C` be flat, let `P`
contain every finite comodule that embeds into the regular comodule `C`, and let `S` be a
submodule of `C` whose elements are matrix coefficients of semi-invariant data in `P`. The map
sends the matrix coefficient of `(m, φ)` to the pairing of `m` and `φ`. -/
noncomputable def coefficientMap [Module.Flat R C]
    {P : FGComoduleCat.{u, v, w} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, w} R C) (i : Hom R C U C), Function.Injective i → P U)
    (S : Submodule R C)
    (hS : ∀ c ∈ S, ∃ (V : FGComoduleCat.{u, v, w} R C) (_ : P V) (m : f.semiInvariants g V)
      (φ : f.semiInvariantFunctionals h V),
      matrixCoefficient (R := R) (C := C) φ.val m.val = c) :
    S →ₗ[R] M where
  toFun c := Φ.pairing _ (hS c c.property).choose_spec.choose
    (hS c c.property).choose_spec.choose_spec.choose
    (hS c c.property).choose_spec.choose_spec.choose_spec.choose
  map_add' c d := Φ.pairing_eq_add_of_matrixCoefficient_eq_add hC _ _ _ _ _ _ _ _ _ <| by
    rw [(hS c c.property).choose_spec.choose_spec.choose_spec.choose_spec,
      (hS d d.property).choose_spec.choose_spec.choose_spec.choose_spec,
      (hS _ (c + d).property).choose_spec.choose_spec.choose_spec.choose_spec, Submodule.coe_add]
  map_smul' r c := by
    rw [RingHom.id_apply, ← LinearMap.smul_apply, ← map_smul]
    refine Φ.pairing_eq_of_matrixCoefficient_eq hC _ _ _ _ _ _ ?_
    rw [(hS _ (r • c).property).choose_spec.choose_spec.choose_spec.choose_spec]
    exact (congrArg (r • ·)
      (hS c c.property).choose_spec.choose_spec.choose_spec.choose_spec.symm).trans
        (matrixCoefficient_smul _ _ _).symm

/-- The map `coefficientMap` sends each matrix coefficient to the value of the pairing. -/
theorem coefficientMap_apply [Module.Flat R C]
    {P : FGComoduleCat.{u, v, w} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, w} R C) (i : Hom R C U C), Function.Injective i → P U)
    (S : Submodule R C)
    (hS : ∀ c ∈ S, ∃ (V : FGComoduleCat.{u, v, w} R C) (_ : P V) (m : f.semiInvariants g V)
      (φ : f.semiInvariantFunctionals h V),
      matrixCoefficient (R := R) (C := C) φ.val m.val = c)
    {V : FGComoduleCat.{u, v, w} R C} (hV : P V) (m : f.semiInvariants g V)
    (φ : f.semiInvariantFunctionals h V) (c : S)
    (hc : matrixCoefficient (R := R) (C := C) φ.val m.val = c) :
    Φ.coefficientMap hC S hS c = Φ.pairing V hV m φ :=
  Φ.pairing_eq_of_matrixCoefficient_eq hC _ _ _ _ _ _
    ((hS c c.property).choose_spec.choose_spec.choose_spec.choose_spec.trans hc.symm)

/-- A linear map on `S` that sends each matrix coefficient to the value of the pairing is
`coefficientMap`. -/
theorem eq_coefficientMap [Module.Flat R C]
    {P : FGComoduleCat.{u, v, w} R C → Prop} (Φ : f.SemiInvariantPairing g h M P)
    (hC : ∀ (U : FGComoduleCat.{u, v, w} R C) (i : Hom R C U C), Function.Injective i → P U)
    (S : Submodule R C)
    (hS : ∀ c ∈ S, ∃ (V : FGComoduleCat.{u, v, w} R C) (_ : P V) (m : f.semiInvariants g V)
      (φ : f.semiInvariantFunctionals h V),
      matrixCoefficient (R := R) (C := C) φ.val m.val = c)
    (F : S →ₗ[R] M)
    (hF : ∀ (V : FGComoduleCat.{u, v, w} R C) (hV : P V) (m : f.semiInvariants g V)
      (φ : f.semiInvariantFunctionals h V) (c : S),
      matrixCoefficient (R := R) (C := C) φ.val m.val = c → F c = Φ.pairing V hV m φ) :
    F = Φ.coefficientMap hC S hS := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨V, hV, m, φ, hc⟩ := hS c c.property
  rw [hF V hV m φ c hc, Φ.coefficientMap_apply hC S hS hV m φ c hc]

end SemiInvariantPairing

end LinearMap
