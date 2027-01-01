/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Cohomology.CochainValues

/-!
# Change of the coefficient ring in singular cohomology

A homomorphism `f : R →+* k` of commutative rings turns an `R`-valued cochain `φ` into the
`k`-valued cochain `σ ↦ f (φ σ)`. This file defines the induced map on singular cohomology

`TopCat.singularCohomologyRingCoefficientMap f n : Hⁿ(X; R) → Hⁿ(X; k)`,

which is semilinear along `f` and natural in the space `X`. For `f : ℤ →+* ℚ` it reads an integral
class, such as a Chern class, in rational cohomology. In each degree the composite of the
changes along `ℚ → ℝ` and `ℝ → ℂ` agrees with the direct change along `ℚ → ℂ`.

Here `Hⁿ(X; R)` is computed from singular chains over `R` and `Hⁿ(X; k)` from singular chains over
`k`, both with unit coefficients, as in the cohomology ring of
`TauCeti.AlgebraicTopology.Cohomology.Cup.Ring`. The comparison goes through the cohomology of
chains over `R` with values in `k`: an `R`-valued cochain gives a cochain with values in `k` by
composing with `f`, and `TopCat.restrictScalarsCohomologyMap` identifies the cohomology of the
`k`-valued cochains over `R` with `Hⁿ(X; k)`. The first step is
`TopCat.singularCohomologyValueMap`, and the equation characterizing the map is
`TopCat.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap`.

## Main definitions and results

* `TopCat.singularCohomologyRingCoefficientMap`: the map `Hⁿ(X; R) → Hⁿ(X; k)`, semilinear
  along `f : R →+* k`.
* `TopCat.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap`: restricted to chains
  over `R`, the image of a class is that class with its values changed along `f`.
* `TopCat.singularCohomologyRestrictScalarsIso`: the cohomology `Hⁿ(X; k)`, restricted along `f`, is
  the cohomology of chains over `R` with values in `k`, naturally in `X`; through it,
  `TopCat.singularCohomologyRingCoefficientMap` is the change of values along `f`
  (`TopCat.singularCohomologyRestrictScalarsIso_ringCoefficientMap`).
* `TopCat.singularCohomologyRingCoefficientMap_naturality`: change of coefficients commutes with
  pullback along continuous maps.
* `TopCat.exists_cocycle_singularCohomologyRingCoefficientMap`: a representative is obtained
  by applying the ring homomorphism to the value on each simplex.
* `TopCat.singularCohomologyRingCoefficientMap_id` and
  `TopCat.singularCohomologyRingCoefficientMap_comp`: identity and composition in each degree.

## References

* [HodgeConjecture, Filtration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L822-L851),
  by the HodgeConjecture contributors, for the comparison of rational, real and complex
  coefficient maps in the Hodge filtration.

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (cohomology with coefficients) and Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Simplicial HomologicalComplex AlgebraicTopology

universe w

namespace TopCat

variable (X : TopCat.{w}) {R k : Type w} [CommRing R] [CommRing k] (f : R →+* k)

/-- `TopCat.singularCohomologyRingCoefficientMap` as an `R`-linear map into the restriction of
scalars. -/
private def singularCohomologyRingCoefficientMapHom (n : ℕ) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n ⟶
      (ModuleCat.restrictScalars f).obj
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) :=
  X.singularCohomologyValueMap R (ModuleCat.unitToRestrictScalars f) n ≫
    X.singularCohomologyChainCoefficientMap R _
      (ModuleCat.ofHom (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toLinearMap) n ≫
    inv (X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n)

/-- **Change of the coefficient ring** along `f : R →+* k`, as a map `Hⁿ(X; R) → Hⁿ(X; k)` that is
semilinear along `f`: the class of an `R`-valued cocycle `φ` goes to that of `σ ↦ f (φ σ)`. -/
def singularCohomologyRingCoefficientMap (n : ℕ) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n →ₛₗ[f]
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n where
  toFun a := X.singularCohomologyRingCoefficientMapHom f n a
  map_add' a b := map_add (X.singularCohomologyRingCoefficientMapHom f n).hom a b
  map_smul' r a := map_smul (X.singularCohomologyRingCoefficientMapHom f n).hom r a

/-- **Characterization of the change of coefficients.** Restricted to chains over `R`, the image of
`a ∈ Hⁿ(X; R)` in `Hⁿ(X; k)` is the class `a` with its values changed along `f`. The two sides are
classes of chains with coefficients in `ULift R` and in `R`, compared along `ULift R ≅ R`. -/
theorem restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n
        (X.singularCohomologyRingCoefficientMap f n a) =
      X.singularCohomologyChainCoefficientMap R _
        (ModuleCat.ofHom (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toLinearMap) n
        (X.singularCohomologyValueMap R (ModuleCat.unitToRestrictScalars f) n a) := by
  have h : X.singularCohomologyRingCoefficientMapHom f n ≫
      X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n =
      X.singularCohomologyValueMap R (ModuleCat.unitToRestrictScalars f) n ≫
        X.singularCohomologyChainCoefficientMap R _
          (ModuleCat.ofHom (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toLinearMap) n := by
    simp only [singularCohomologyRingCoefficientMapHom, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    -- The sides differ only in the unit objects, written `𝟙_ (ModuleCat R)` and `𝟙_ (ModuleCat k)`
    -- in the statement and `ModuleCat.of R R` and `ModuleCat.of k k` in the unfolded composite,
    -- which is how the monoidal structure of `ModuleCat` defines its unit, and in reaching the
    -- module structure of `ULift R` through `CommRing.toCommSemiring` or `CommRing.toRing`.
    rfl
  exact ConcreteCategory.congr_hom h a

/-- **Naturality of the change of coefficients**: it commutes with the pullback along a continuous
map. -/
theorem singularCohomologyRingCoefficientMap_naturality {X Y : TopCat.{w}} (g : X ⟶ Y) (n : ℕ)
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.singularCohomologyRingCoefficientMap f n (TopCat.singularCohomologyMap g n a) =
      TopCat.singularCohomologyMap g n (Y.singularCohomologyRingCoefficientMap f n a) := by
  have h : TopCat.singularCohomologyMap g n ≫ X.singularCohomologyRingCoefficientMapHom f n =
      Y.singularCohomologyRingCoefficientMapHom f n ≫
        (ModuleCat.restrictScalars f).map (TopCat.singularCohomologyMap g n) := by
    rw [← cancel_mono (X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n)]
    simp only [singularCohomologyRingCoefficientMapHom, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, restrictScalarsCohomologyMap_naturality, IsIso.inv_hom_id_assoc]
    rw [singularCohomologyValueMap_naturality_assoc,
      singularCohomologyChainCoefficientMap_naturality]
    -- As in `TopCat.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap`, the sides
    -- differ only in writing the unit objects as `𝟙_ (ModuleCat R)` or `ModuleCat.of R R`, which
    -- agree by the definition of the monoidal structure of `ModuleCat`, and in the instance path to
    -- the module structure of `ULift R`.
    rfl
  exact ConcreteCategory.congr_hom h a

/-- The cohomology `Hⁿ(X; k)` of chains over `k`, restricted along `f : R →+* k`, is the cohomology
of the chains over `R` with values in `k`. -/
def singularCohomologyRestrictScalarsIso (n : ℕ) :
    (ModuleCat.restrictScalars f).obj
        (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) ≅
      X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k))) n :=
  asIso (X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n) ≪≫
    (X.singularCohomologyChainCoefficientIso (R := ModuleCat.of R R) R
      ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))
      (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toModuleIso n).symm

/-- The isomorphism `TopCat.singularCohomologyRestrictScalarsIso` reads a `k`-valued cochain on
chains over `k` as one on chains over `R`, with coefficients in `ULift R`, and then on chains with
coefficients in `R`. -/
theorem singularCohomologyRestrictScalarsIso_hom (n : ℕ) :
    (X.singularCohomologyRestrictScalarsIso f n).hom =
      X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n ≫
        (X.singularCohomologyChainCoefficientIso (R := ModuleCat.of R R) R
          ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))
          (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toModuleIso n).inv :=
  (rfl)

/-- The change of the coefficient ring along `f` is the change of the values along `f`. -/
theorem singularCohomologyRestrictScalarsIso_ringCoefficientMap (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    (X.singularCohomologyRestrictScalarsIso f n).hom
        (X.singularCohomologyRingCoefficientMap f n a) =
      X.singularCohomologyValueMap R (ModuleCat.unitToRestrictScalars f) n a := by
  let e := X.singularCohomologyChainCoefficientIso (R := ModuleCat.of R R) R
    ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))
    (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toModuleIso n
  have h : e.hom (X.singularCohomologyValueMap R (ModuleCat.unitToRestrictScalars f) n a) =
      X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n
        (X.singularCohomologyRingCoefficientMap f n a) :=
    (ConcreteCategory.congr_hom (X.singularCohomologyChainCoefficientIso_hom R _ _ n) _).trans
      (X.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap f n a).symm
  exact (congrArg e.inv h).symm.trans (e.hom_inv_id_apply _)

/-- The identification `TopCat.singularCohomologyRestrictScalarsIso` is natural in the space. -/
theorem singularCohomologyRestrictScalarsIso_naturality {X Y : TopCat.{w}} (g : X ⟶ Y)
    (n : ℕ) (a : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n) :
    (X.singularCohomologyRestrictScalarsIso f n).hom (TopCat.singularCohomologyMap g n a) =
      TopCat.singularCohomologyMap g n ((Y.singularCohomologyRestrictScalarsIso f n).hom a) := by
  have h : (ModuleCat.restrictScalars f).map (TopCat.singularCohomologyMap g n) ≫
      (X.singularCohomologyRestrictScalarsIso f n).hom =
      (Y.singularCohomologyRestrictScalarsIso f n).hom ≫ TopCat.singularCohomologyMap g n := by
    simp only [singularCohomologyRestrictScalarsIso, Iso.trans_hom, asIso_hom, Iso.symm_hom,
      singularCohomologyChainCoefficientIso_inv, restrictScalarsCohomologyMap_naturality_assoc,
      singularCohomologyChainCoefficientMap_naturality, Category.assoc]
    -- As in `TopCat.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap`, the sides
    -- differ only in writing the unit objects as `𝟙_ (ModuleCat R)` or `ModuleCat.of R R`, which
    -- agree by the definition of the monoidal structure of `ModuleCat`, and in the instance path to
    -- the module structure of `ULift R`.
    rfl
  exact ConcreteCategory.congr_hom h a

/-- A class killed by the change of the coefficient ring along `f` is killed by the coefficient map
of `f` as a homomorphism of `R`-modules. -/
theorem singularCohomologyValueMap_eq_zero_of_singularCohomologyRingCoefficientMap_eq_zero
    {n : ℕ} {a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n}
    (ha : X.singularCohomologyRingCoefficientMap f n a = 0) :
    X.singularCohomologyValueMap R (ModuleCat.unitToRestrictScalars f) n a = 0 :=
  (X.singularCohomologyRestrictScalarsIso_ringCoefficientMap f n a).symm.trans
    ((congrArg _ ha).trans (map_zero (X.singularCohomologyRestrictScalarsIso f n).hom.hom))

/-- Let `α` be an `R`-valued and `β` a `k`-valued cochain that agree as cochains with values in `k`
on the chains with coefficients in `ULift R`. Then `β(σ) = f (α(σ))` for every simplex `σ`. -/
private theorem cochainValuesEquiv_eq_of_restrictScalars_eq {p : ℕ}
    {α : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} R))).X p ⟶ 𝟙_ (ModuleCat.{w} R)}
    {β : ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).X p ⟶ 𝟙_ (ModuleCat.{w} k)}
    (h : (((SSet.chainComplexFunctor (ModuleCat.{w} R)).map (ModuleCat.ofHom
          (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toLinearMap)).app (toSSet.obj X)).f p ≫
        (α ≫ ModuleCat.unitToRestrictScalars f) =
      (X.restrictScalarsChainMap f (ModuleCat.uliftUnitToRestrictScalars f)).f p ≫
        (ModuleCat.restrictScalars f).map β) (σ : (toSSet.obj X) _⦋p⦌) :
    TauCeti.cochainValuesEquiv k (𝟙_ (ModuleCat.{w} k)) (toSSet.obj X) p β σ =
      f (TauCeti.cochainValuesEquiv R (𝟙_ (ModuleCat.{w} R)) (toSSet.obj X) p α σ) := by
  -- Evaluate both sides of `h`, which are cochains on chains over `ULift R`, on `σ`.
  have h₁ := ConcreteCategory.congr_hom (((toSSet.obj X).ιChainComplex
    (R := ModuleCat.of R (ULift.{w} R)) σ) ≫= h) ⟨1⟩
  have h₂ := ConcreteCategory.congr_hom
    ((toSSet.obj X).ιChainComplex_chainComplexFunctor_map_app_f (ModuleCat.ofHom
      (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toLinearMap) σ =≫
      (α ≫ ModuleCat.unitToRestrictScalars f)) ⟨1⟩
  rw [TauCeti.cochainValuesEquiv_apply, TauCeti.cochainValuesEquiv_apply]
  rw [← Category.assoc] at h₁
  conv at h₁ =>
    rhs
    rw [ModuleCat.comp_apply]
  conv at h₂ =>
    rhs
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.ofHom_apply, LinearEquiv.coe_toLinearMap, ULift.moduleEquiv_apply]
  exact (((restrictScalarsChainMap_uliftUnit_comp_map_apply f β σ).symm.trans h₁.symm).trans
    h₂).trans (ModuleCat.unitToRestrictScalars_apply f _)

/-- **Change of coefficients on cocycles.** For an `R`-valued cocycle `a` there is a `k`-valued
cocycle `b` with `b(σ) = f (a(σ))` for every simplex `σ`, and its class is the image of the class of
`a`. -/
theorem exists_cocycle_singularCohomologyRingCoefficientMap (p : ℕ)
    (a : (X.singularCochainComplex (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R))).cycles p) :
    ∃ b : (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).cycles p,
      (∀ σ : (toSSet.obj X) _⦋p⦌,
        TauCeti.cochainValuesEquiv k (𝟙_ (ModuleCat.{w} k)) (toSSet.obj X) p
            ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k
              (𝟙_ (ModuleCat.{w} k))).iCycles p b) σ =
          f (TauCeti.cochainValuesEquiv R (𝟙_ (ModuleCat.{w} R)) (toSSet.obj X) p
            ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} R)) R
              (𝟙_ (ModuleCat.{w} R))).iCycles p a) σ)) ∧
        (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).homologyπ p b =
          X.singularCohomologyRingCoefficientMap f p
            ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} R)) R
              (𝟙_ (ModuleCat.{w} R))).homologyπ p a) := by
  let v := ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} R))).linearYonedaObjMap R
    (ModuleCat.unitToRestrictScalars f)
  let c := (TauCeti.ChainComplex.linearYonedaFunctor R
    ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))).map
      (((SSet.chainComplexFunctor (ModuleCat.{w} R)).map
        (ModuleCat.ofHom (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toLinearMap)).app
          (toSSet.obj X)).op
  let r := X.restrictScalarsCochainMap f (ModuleCat.uliftUnitToRestrictScalars f)
  let i := (((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k
    (𝟙_ (ModuleCat.{w} k))).sc p).mapCyclesIso (ModuleCat.restrictScalars f))
  let b := i.hom (inv (cyclesMap r p) (cyclesMap c p (cyclesMap v p a)))
  have hb : cyclesMap r p (i.inv b) = cyclesMap c p (cyclesMap v p a) := by
    simp [b]
  -- The source and target of `c` are cochain complexes written with `linearYonedaFunctor`, which
  -- unfold to the `singularCochainComplex` of the lemmas, so the equations are composed as terms.
  refine ⟨b, fun σ ↦ ?_, ?_⟩
  · have h := (congrArg ((X.singularCochainComplex _ R _).iCycles p) hb).symm.trans
      (X.iCycles_cyclesMap_restrictScalarsCochainMap f (ModuleCat.uliftUnitToRestrictScalars f) p b)
    have h' := (congrArg (c.f p) (moduleCat_iCycles_cyclesMap_apply _ p v a)).symm.trans
      ((moduleCat_iCycles_cyclesMap_apply _ p c (cyclesMap v p a)).symm.trans h)
    have h₄ : c.f p (v.f p ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} R)) R
        (𝟙_ (ModuleCat.{w} R))).iCycles p a)) =
        (((SSet.chainComplexFunctor (ModuleCat.{w} R)).map (ModuleCat.ofHom
          (ULift.moduleEquiv.{w, w} (R := R) (M := R)).toLinearMap)).app (toSSet.obj X)).f p ≫
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} R)) R
          (𝟙_ (ModuleCat.{w} R))).iCycles p a ≫ ModuleCat.unitToRestrictScalars f) :=
      (TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply ..).trans
        (congrArg _ (ChainComplex.linearYonedaObjMap_f_hom_apply ..))
    exact X.cochainValuesEquiv_eq_of_restrictScalars_eq f (h₄.symm.trans h') σ
  · apply (ConcreteCategory.bijective_of_isIso
      (X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) p)).1
    rw [restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap]
    have h := ConcreteCategory.congr_hom (X.map_homologyπ_restrictScalarsCohomologyMap f
      (ModuleCat.uliftUnitToRestrictScalars f) p) b
    simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at h
    refine h.trans ((congrArg ((X.singularCochainComplex _ R _).homologyπ p) hb).trans ?_)
    exact (moduleCat_homologyMap_homologyπ c p (cyclesMap v p a)).symm.trans
      (congrArg (homologyMap c p) (moduleCat_homologyMap_homologyπ v p a).symm)

variable {S K : Type w} [CommRing S] [CommRing K]

/-- The identity coefficient change fixes each singular cohomology class. -/
@[simp]
theorem singularCohomologyRingCoefficientMap_id (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.singularCohomologyRingCoefficientMap (RingHom.id R) n a = a := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ a
  obtain ⟨b, hb, hb'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap (RingHom.id R) n a
  have h : b = a := by
    apply singularCocycle_ext
    intro σ
    simpa only [RingHom.id_apply] using hb σ
  rw [h] at hb'
  exact hb'.symm

/-- Successive changes of coefficients agree with change along the composite ring homomorphism. -/
theorem singularCohomologyRingCoefficientMap_comp (f : R →+* S) (g : S →+* K) (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.singularCohomologyRingCoefficientMap (g.comp f) n a =
      X.singularCohomologyRingCoefficientMap g n
        (X.singularCohomologyRingCoefficientMap f n a) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ a
  obtain ⟨b, hb, hb'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap f n a
  obtain ⟨c, hc, hc'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap g n b
  obtain ⟨d, hd, hd'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap (g.comp f) n a
  have h : d = c := by
    apply singularCocycle_ext
    intro σ
    rw [hd, hc, hb, RingHom.comp_apply]
  rw [← hb', ← hc', ← hd', h]

end TopCat
