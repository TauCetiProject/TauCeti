/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Cohomology.CochainValues

/-!
# Change of the coefficient ring and the cup product

For a homomorphism `f : R →+* k` of commutative rings, the change of coefficients
`f_* : Hⁿ(X; R) → Hⁿ(X; k)` (`TopCat.singularCohomologyRingCoefficientMap`) sends the class of a
cocycle `φ` to the class of `σ ↦ f (φ σ)`. This file states this on cocycles
(`TopCat.exists_cocycle_singularCohomologyRingCoefficientMap`) and deduces that `f_*` is compatible
with the cup product and the unit class. So the maps in all degrees form a ring homomorphism

`TopCat.singularCohomologyRingCoefficientHom f : H*(X; R) →+* H*(X; k)`,

natural in `X`. For `f : ℤ →+* ℤ/2` this is the reduction mod `2`, which compares the Chern classes
of a complex vector bundle with Stiefel–Whitney classes.

## Main definitions and results

* `TopCat.singularCohomologyRingCoefficientMap_singularCup`: `f_*(a ⌣ b) = f_* a ⌣ f_* b`.
* `TopCat.singularCohomologyRingCoefficientMap_singularCohomologyZeroOne`: `f_* 1 = 1`.
* `TopCat.singularCohomologyRingCoefficientHom`: the homomorphism of cohomology rings.
* `TopCat.singularCohomologyRingCoefficientHom_apply`: its components are the maps `f_*`.
* `TopCat.singularCohomologyRingCoefficientHom_singularCohomologyAlgHom`: it commutes with
  pullbacks.

The identity and composition laws for coefficient changes support the filtration comparison in
[HodgeConjecture PR #184](https://github.com/Paul-Lez/HodgeConjecture/pull/184). Credit goes to the
HodgeConjecture contributors.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (the cup product with coefficients in a ring).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DirectSum Simplicial HomologicalComplex AlgebraicTopology

universe w

namespace TopCat

variable (X : TopCat.{w}) {R k : Type w} [CommRing R] [CommRing k] (f : R →+* k)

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
    refine h.trans ((congrArg ((X.singularCochainComplex _ R _).homologyπ p) hb).trans ?_)
    exact (moduleCat_homologyMap_homologyπ c p (cyclesMap v p a)).symm.trans
      (congrArg (homologyMap c p) (moduleCat_homologyMap_homologyπ v p a).symm)

/-- **Change of coefficients is multiplicative**: `f_*(a ⌣ b) = f_* a ⌣ f_* b`. -/
theorem singularCohomologyRingCoefficientMap_singularCup {p q n : ℕ} (h : p + q = n)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) p)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) q) :
    X.singularCohomologyRingCoefficientMap f n
        (X.singularCup R (λ_ _).inv (λ_ _).hom p q n h a b) =
      X.singularCup k (λ_ _).inv (λ_ _).hom p q n h
        (X.singularCohomologyRingCoefficientMap f p a)
        (X.singularCohomologyRingCoefficientMap f q b) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ a
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ b
  obtain ⟨a', ha, ha'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap f p a
  obtain ⟨b', hb, hb'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap f q b
  rw [← ha', ← hb', singularCup_homologyπ, singularCup_homologyπ]
  obtain ⟨c, hc, hc'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap f n
    (TauCeti.ChainComplex.cupCycles R (X.alexanderWhitneyDiagonal (λ_ _).inv) (λ_ _).hom
      p q n h a b)
  rw [← hc']
  refine congrArg _ (singularCocycle_ext fun σ ↦ ?_)
  rw [hc, TauCeti.ChainComplex.iCycles_cupCycles, TauCeti.ChainComplex.iCycles_cupCycles]
  refine (congrArg f (X.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal R p q n h _ _
    σ)).trans (Eq.trans ?_ (X.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal k p q n h _ _
    σ).symm)
  rw [map_mul]
  exact (congrArg₂ (· * ·) (ha _) (hb _)).symm

/-- **Change of coefficients preserves the unit class.** -/
@[simp]
theorem singularCohomologyRingCoefficientMap_singularCohomologyZeroOne :
    X.singularCohomologyRingCoefficientMap f 0 X.singularCohomologyZeroOne =
      X.singularCohomologyZeroOne := by
  obtain ⟨c, hc, hc'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap f 0
    (X.constSingularCocycle R (𝟙 (𝟙_ (ModuleCat.{w} R))))
  rw [singularCohomologyZeroOne_def, singularCohomologyZeroOne_def, ← hc']
  refine congrArg _ (singularCocycle_ext fun σ ↦ ?_)
  rw [hc, iCycles_constSingularCocycle, iCycles_constSingularCocycle]
  have h (S : Type w) [CommRing S] : TauCeti.cochainValuesEquiv S (𝟙_ (ModuleCat.{w} S))
      (toSSet.obj X) 0 ((toSSet.obj X).constCochain (𝟙 _)) σ = 1 :=
    (TauCeti.cochainValuesEquiv_apply S (𝟙_ (ModuleCat.{w} S)) (toSSet.obj X) 0 _ σ).trans
      (ConcreteCategory.congr_hom ((toSSet.obj X).ιChainComplex_constCochain
        (𝟙 (𝟙_ (ModuleCat.{w} S))) σ) (1 : S))
  exact (congrArg f (h R)).trans ((map_one f).trans (h k).symm)

/-- **The change of coefficients on cohomology rings**, `H*(X; R) → H*(X; k)`. -/
def singularCohomologyRingCoefficientHom :
    (⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n : Type w)) →+*
      ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) n : Type w) :=
  toSemiring (fun n ↦ (DirectSum.of (fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) n : Type w)) n).comp
        (X.singularCohomologyRingCoefficientMap f n).toAddMonoidHom)
    (by
      rw [singularCohomologyGRing_gOne]
      exact (congrArg (DirectSum.of _ 0)
        (X.singularCohomologyRingCoefficientMap_singularCohomologyZeroOne f)).trans
          (one_singularCohomology X).symm)
    (fun {p q} a b ↦ by
      rw [singularCohomologyGRing_gMul]
      exact (congrArg (DirectSum.of _ (p + q))
        (X.singularCohomologyRingCoefficientMap_singularCup f rfl a b)).trans
          (X.of_singularCup rfl _ _))

/-- The change of coefficients on cohomology rings sends a class `a` of degree `n` to `f_* a`. -/
@[simp]
theorem singularCohomologyRingCoefficientHom_of {n : ℕ}
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.singularCohomologyRingCoefficientHom f (DirectSum.of _ n a) =
      DirectSum.of _ n (X.singularCohomologyRingCoefficientMap f n a) :=
  toSemiring_of (A := fun n ↦ (X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R
    (𝟙_ (ModuleCat.{w} R)) n : Type w)) _ _ _ n a

/-- The component of degree `n` of the change of coefficients of a class `x` of the cohomology ring
is `f_*` of its component of degree `n`. -/
@[simp]
theorem singularCohomologyRingCoefficientHom_apply
    (x : ⨁ n, (X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n : Type w))
    (n : ℕ) :
    X.singularCohomologyRingCoefficientHom f x n =
      X.singularCohomologyRingCoefficientMap f n (x n) := by
  have h : (X.singularCohomologyRingCoefficientHom f).toAddMonoidHom =
      DirectSum.map fun n ↦ (X.singularCohomologyRingCoefficientMap f n).toAddMonoidHom :=
    DirectSum.addHom_ext fun n a ↦ by simp
  exact (congrArg (· n) (DFunLike.congr_fun h x)).trans (DirectSum.map_apply _ n x)

/-- The change of coefficients on cohomology rings commutes with the pullback along a continuous
map. -/
theorem singularCohomologyRingCoefficientHom_singularCohomologyAlgHom {X Y : TopCat.{w}}
    (g : X ⟶ Y)
    (y : ⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n :
      Type w)) :
    X.singularCohomologyRingCoefficientHom f (singularCohomologyAlgHom g y) =
      singularCohomologyAlgHom g (Y.singularCohomologyRingCoefficientHom f y) := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | of n a =>
    simp only [singularCohomologyAlgHom_of, singularCohomologyRingCoefficientHom_of,
      singularCohomologyRingCoefficientMap_naturality]

variable {S K : Type w} [CommRing S] [CommRing K]

/-- Changing coefficients by the identity ring homomorphism fixes every singular cohomology class. -/
@[simp]
theorem singularCohomologyRingCoefficientMap_id (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.singularCohomologyRingCoefficientMap (RingHom.id R) n a = a := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ a
  obtain ⟨b, hb, hb'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap (RingHom.id R) n a
  have h : b = a := by
    apply singularCocycle_ext
    intro σ
    exact hb σ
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
    rw [hd, hc, hb]
    rfl
  rw [← hb', ← hc', ← hd', h]

/-- The identity change of coefficients acts as the identity on the graded cohomology ring. -/
@[simp]
theorem singularCohomologyRingCoefficientHom_id :
    X.singularCohomologyRingCoefficientHom (RingHom.id R) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply DirectSum.ext
  intro n
  simp only [singularCohomologyRingCoefficientHom_apply, singularCohomologyRingCoefficientMap_id,
    RingHom.id_apply]

/-- Composition of changes of coefficients on the graded cohomology ring. -/
theorem singularCohomologyRingCoefficientHom_comp (f : R →+* S) (g : S →+* K) :
    X.singularCohomologyRingCoefficientHom (g.comp f) =
      (X.singularCohomologyRingCoefficientHom g).comp (X.singularCohomologyRingCoefficientHom f) := by
  apply RingHom.ext
  intro x
  apply DirectSum.ext
  intro n
  simp only [singularCohomologyRingCoefficientHom_apply, singularCohomologyRingCoefficientMap_comp,
    RingHom.comp_apply]

end TopCat
