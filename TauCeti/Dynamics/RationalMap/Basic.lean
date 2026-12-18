/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.Dynamics.RationalMap.HomogeneousLift

/-!
# Rational self-maps of the projective line

A rational self-map of `ℙ¹` over a field `K` is a homogeneous lift `F = (F₀, F₁)`
(`TauCeti.HomogeneousLift`) up to scaling by a nonzero constant: `F` and `c • F` define the same
map `[x] ↦ [F₀(x) : F₁(x)]`. This file defines the type `TauCeti.RationalMap K` of such maps as
the quotient of the lifts of all degrees by the action of `Kˣ`. The degree of a map is the common
degree of the forms of its lifts. Maps of degree zero are the constant maps, one for each point
of `ℙ¹(K)`.

Composition of lifts (`TauCeti.HomogeneousLift.comp`) is compatible with scaling, so it makes
`RationalMap K` a monoid, with unit the class of the identity lift `(X₀, X₁)` and with
`deg (f * g) = deg f * deg g`. In this monoid `f ^ n` is the `n`-th iterate of `f` as a map, not
merely on the points of `ℙ¹(K)`. Polynomials embed into it: the class of the lift
`(p.homogenize (natDegree p), X₁ ^ natDegree p)` of `p : K[X]` has degree `natDegree p`, and
composition of polynomials becomes multiplication.

The rational function of a map with lift `F` is `F₀(X, 1) / F₁(X, 1) ∈ K(X)`. It determines the
map among the maps of positive degree. The nonvanishing of the resultant makes `F₀(X, 1)` and
`F₁(X, 1)` coprime, and `F(1, 0) ≠ 0` makes the larger of their degrees equal to the degree of
`F`, so the reduced fraction recovers `F` up to scaling. In degree zero this fails: the constant
maps `0` and `∞` both give the rational function `0`, since `1 / 0 = 0` in `K(X)`.

## Main definitions

* `TauCeti.RationalMap K`: the rational self-maps of `ℙ¹` over `K`.
* `TauCeti.RationalMap.mk F`: the map with homogeneous lift `F`.
* `TauCeti.RationalMap.lift`: a scaling-invariant function of lifts, descended to maps.
* `TauCeti.RationalMap.degree`: the degree of a map.
* The `Monoid` structure given by composition of lifts.
* `TauCeti.RationalMap.ofPolynomial p`: the polynomial map `z ↦ p(z)`.
* `TauCeti.RationalMap.toRatFunc`: the rational function `F₀(X, 1) / F₁(X, 1)` of a map.

## Main results

* `TauCeti.RationalMap.mk_eq_mk_iff`: two lifts of the same degree define the same map exactly
  when they differ by a nonzero constant.
* `TauCeti.RationalMap.exists_mk_eq`: every map has a lift of degree its degree.
* `TauCeti.RationalMap.mk_comp`: the class of a composite of lifts is the product of the classes.
* `TauCeti.RationalMap.degree_mul`, `TauCeti.RationalMap.degree_pow`: the degree is
  multiplicative.
* `TauCeti.RationalMap.ofPolynomial_injective`, `TauCeti.RationalMap.ofPolynomial_inj`: distinct
  polynomials give distinct maps.
* `TauCeti.RationalMap.ofPolynomial_comp`: `ofPolynomial (p.comp q) = ofPolynomial p *
  ofPolynomial q`.
* `TauCeti.RationalMap.injOn_toRatFunc`: a map of positive degree is determined by its rational
  function.

## References

* J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona Winter School (2010), §2.
* J. Milnor, *Geometry and dynamics of quadratic rational maps*, Experiment. Math. 2 (1993),
  Appendix B.
-/

public section

open MvPolynomial
open scoped Polynomial

namespace TauCeti

/-- The **rational self-maps of the projective line** `ℙ¹` over a field `K`: homogeneous lifts
`F = (F₀, F₁)` of any degree (`TauCeti.HomogeneousLift`), up to scaling by a nonzero constant.
The map with lift `F` sends `[x]` to `[F₀(x) : F₁(x)]`. -/
def RationalMap (K : Type*) [Field K] : Type _ :=
  MulAction.orbitRel.Quotient Kˣ (Σ d, HomogeneousLift K d)

namespace RationalMap

variable {K : Type*} [Field K] {d e : ℕ}

/-- The rational map with homogeneous lift `F`. -/
noncomputable def mk (F : HomogeneousLift K d) : RationalMap K :=
  Quotient.mk'' ⟨d, F⟩

/-- Every rational map is the class of a homogeneous lift. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : RationalMap K → Prop} (mk : ∀ d (F : HomogeneousLift K d), motive (mk F))
    (f : RationalMap K) : motive f :=
  Quotient.ind (fun F ↦ mk F.1 F.2) f

/-- The **universal property** of rational maps: a function of homogeneous lifts of all degrees
that is invariant under scaling by `Kˣ` descends to rational maps. -/
noncomputable def lift {α : Sort*} (φ : ∀ d, HomogeneousLift K d → α)
    (h : ∀ d (c : Kˣ) (F : HomogeneousLift K d), φ d (c • F) = φ d F) : RationalMap K → α :=
  Quotient.lift (fun F ↦ φ F.1 F.2) (by rintro _ ⟨d, F⟩ ⟨c, rfl⟩; exact h d c F)

@[simp]
theorem lift_mk {α : Sort*} (φ : ∀ d, HomogeneousLift K d → α)
    (h : ∀ d (c : Kˣ) (F : HomogeneousLift K d), φ d (c • F) = φ d F) (F : HomogeneousLift K d) :
    lift φ h (mk F) = φ d F :=
  (rfl)

/-- Two homogeneous lifts of the same degree define the same rational map exactly when they
differ by a nonzero constant. -/
theorem mk_eq_mk_iff {F G : HomogeneousLift K d} : mk F = mk G ↔ ∃ c : Kˣ, c • F = G := by
  refine Quotient.eq''.trans ?_
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  simp only [Sigma.smul_mk, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨c⁻¹, inv_smul_smul c _⟩

/-- Scaling a lift does not change its rational map. -/
@[simp]
theorem mk_smul (c : Kˣ) (F : HomogeneousLift K d) : mk (c • F) = mk F :=
  (mk_eq_mk_iff.mpr ⟨c⁻¹, inv_smul_smul c F⟩)

/-- Homogeneous lifts with the same forms define the same rational map. Their degrees agree, as
some form is nonzero, but need not be syntactically equal. -/
theorem mk_eq_mk_of_forms_eq {F : HomogeneousLift K d} {G : HomogeneousLift K e}
    (h : F.forms = G.forms) : mk F = mk G := by
  obtain rfl : d = e := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp F.forms_ne_zero
    exact (F.isHomogeneous_forms i).inj_right (h ▸ G.isHomogeneous_forms i) hi
  rw [HomogeneousLift.forms_injective h]

/-! ### Degree -/

/-- The **degree** of a rational map: the common degree of the forms of its lifts. -/
noncomputable def degree : RationalMap K → ℕ :=
  lift (fun d _ ↦ d) fun _ _ _ ↦ rfl

@[simp]
theorem degree_mk (F : HomogeneousLift K d) : (mk F).degree = d :=
  (rfl)

/-- Every rational map `f` has a homogeneous lift of degree `deg f`. -/
theorem exists_mk_eq (f : RationalMap K) : ∃ F : HomogeneousLift K f.degree, mk F = f := by
  induction f with
  | mk d F => exact ⟨F, rfl⟩

/-! ### Composition -/

/-- Composition of rational maps, induced by composition of homogeneous lifts: the lift of
`f * g` substitutes the forms of a lift of `g` into those of a lift of `f`. -/
protected noncomputable def mul (f g : RationalMap K) : RationalMap K :=
  Quotient.map₂ (fun F G ↦ ⟨F.1 * G.1, F.2.comp G.2⟩) (by
    rintro _ ⟨d, F⟩ ⟨c, rfl⟩ _ ⟨e, G⟩ ⟨c', rfl⟩
    refine ⟨c' ^ d * c, ?_⟩
    simp only [Sigma.smul_mk, HomogeneousLift.smul_comp, HomogeneousLift.comp_smul, mul_smul])
    f g

noncomputable instance : Mul (RationalMap K) where
  mul := RationalMap.mul

/-- The identity map of `ℙ¹`, the class of the identity lift `(X₀, X₁)`. -/
noncomputable instance : One (RationalMap K) where
  one := mk (HomogeneousLift.id K)

/-- The class of a composite of lifts is the composite of their classes. -/
@[simp]
theorem mk_comp (F : HomogeneousLift K d) (G : HomogeneousLift K e) :
    mk (F.comp G) = mk F * mk G :=
  (rfl)

@[simp]
theorem mk_id : mk (HomogeneousLift.id K) = 1 :=
  (rfl)

/-- Rational maps of `ℙ¹` form a monoid under composition. -/
noncomputable instance : Monoid (RationalMap K) where
  mul_assoc f g h := by
    induction f with | mk d F => induction g with | mk e G => induction h with | mk k H =>
    simpa only [← mk_comp] using mk_eq_mk_of_forms_eq (F.forms_comp_assoc G H)
  one_mul f := by
    induction f with | mk d F =>
    simpa only [← mk_id, ← mk_comp] using mk_eq_mk_of_forms_eq F.forms_id_comp
  mul_one f := by
    induction f with | mk d F =>
    simpa only [← mk_id, ← mk_comp] using mk_eq_mk_of_forms_eq F.forms_comp_id

/-- The degree of a composite is the product of the degrees. -/
@[simp]
theorem degree_mul (f g : RationalMap K) : (f * g).degree = f.degree * g.degree := by
  induction f with | mk d F => induction g with | mk e G =>
  rw [← mk_comp, degree_mk, degree_mk, degree_mk]

/-- The identity map has degree `1`. -/
@[simp]
theorem degree_one : (1 : RationalMap K).degree = 1 :=
  (rfl)

/-- The degree of the `n`-th iterate is `(deg f) ^ n`. -/
@[simp]
theorem degree_pow (f : RationalMap K) (n : ℕ) : (f ^ n).degree = f.degree ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, degree_mul, ih, pow_succ]

/-! ### Polynomial maps -/

/-- The polynomial map `z ↦ p(z)`, the class of the lift `(p.homogenize n, X₁ ^ n)` with
`n = natDegree p` (`TauCeti.HomogeneousLift.ofPolynomial`). For `p = 0` it is the constant
map `0`. -/
noncomputable def ofPolynomial (p : K[X]) : RationalMap K :=
  mk (HomogeneousLift.ofPolynomial p)

/-- The polynomial map `z ↦ p(z)` is the class of the lift
`TauCeti.HomogeneousLift.ofPolynomial p`. -/
@[simp]
theorem mk_ofPolynomial (p : K[X]) : mk (HomogeneousLift.ofPolynomial p) = ofPolynomial p :=
  (rfl)

/-- The polynomial map `z ↦ p(z)` has degree `natDegree p`. -/
@[simp]
theorem degree_ofPolynomial (p : K[X]) : (ofPolynomial p).degree = p.natDegree :=
  (rfl)

/-- Composition of polynomials is composition of their maps. -/
@[simp]
theorem ofPolynomial_comp (p q : K[X]) :
    ofPolynomial (p.comp q) = ofPolynomial p * ofPolynomial q := by
  rw [ofPolynomial, ofPolynomial, ofPolynomial, ← mk_comp]
  have hq : q.toTupleMvPolynomial = ![q.homogenize q.natDegree, X 1 ^ q.natDegree] :=
    funext (Fin.forall_fin_two.mpr ⟨Polynomial.toTupleMvPolynomial_zero_eq q,
      Polynomial.toTupleMvPolynomial_one_eq q⟩)
  refine mk_eq_mk_of_forms_eq (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
  · simpa [Polynomial.toTupleMvPolynomial_zero_eq, Polynomial.natDegree_comp, hq] using
      Polynomial.homogenize_comp p q le_rfl le_rfl
  · simp [Polynomial.toTupleMvPolynomial_one_eq, Polynomial.natDegree_comp, ← pow_mul, mul_comm]

/-- The polynomial `X` gives the identity map. -/
@[simp]
theorem ofPolynomial_X : ofPolynomial (Polynomial.X : K[X]) = 1 := by
  rw [← mk_id, ofPolynomial]
  refine mk_eq_mk_of_forms_eq (funext fun i ↦ ?_)
  fin_cases i
  · simp [Polynomial.toTupleMvPolynomial_zero_eq, Polynomial.homogenize_X one_ne_zero]
  · simp [Polynomial.toTupleMvPolynomial_one_eq]

/-! ### The rational function of a map -/

/-- The **rational function** `F₀(X, 1) / F₁(X, 1) ∈ K(X)` of a rational map with lift `F`. It
determines maps of positive degree (`TauCeti.RationalMap.injOn_toRatFunc`); the constant map `∞`
gives `1 / 0 = 0`, as does the constant map `0`. -/
noncomputable def toRatFunc : RationalMap K → RatFunc K :=
  lift (fun _ F ↦ RatFunc.mk (aeval ![Polynomial.X, 1] (F.forms 0))
      (aeval ![Polynomial.X, 1] (F.forms 1))) <| by
    intro d c F
    have hc : algebraMap K[X] (RatFunc K) (Polynomial.C (c : K)) ≠ 0 := by simp
    simp only [RatFunc.mk_eq_div, HomogeneousLift.forms_smul,
      Pi.smul_apply, smul_eq_C_mul, map_mul, aeval_C, Polynomial.algebraMap_eq]
    exact mul_div_mul_left _ _ hc

@[simp]
theorem toRatFunc_mk (F : HomogeneousLift K d) :
    (mk F).toRatFunc =
      RatFunc.mk (aeval ![Polynomial.X, 1] (F.forms 0)) (aeval ![Polynomial.X, 1] (F.forms 1)) :=
  (rfl)

/-- The rational function of the polynomial map `z ↦ p(z)` is `p`. -/
@[simp]
theorem toRatFunc_ofPolynomial (p : K[X]) :
    (ofPolynomial p).toRatFunc = algebraMap K[X] (RatFunc K) p := by
  rw [ofPolynomial, toRatFunc_mk, HomogeneousLift.forms_ofPolynomial,
    Polynomial.toTupleMvPolynomial_zero_eq, Polynomial.toTupleMvPolynomial_one_eq,
    Polynomial.aeval_homogenize_X_one p le_rfl]
  simp

/-- Distinct polynomials give distinct maps: `p` is the rational function of `ofPolynomial p`. -/
theorem ofPolynomial_injective : Function.Injective (ofPolynomial (K := K)) := by
  intro p q h
  simpa only [toRatFunc_ofPolynomial, (RatFunc.algebraMap_injective K).eq_iff] using
    congrArg toRatFunc h

/-- Two polynomial maps are equal exactly when their polynomials are. -/
@[simp]
theorem ofPolynomial_inj {p q : K[X]} : ofPolynomial p = ofPolynomial q ↔ p = q :=
  ofPolynomial_injective.eq_iff

/-- If lifts `F` and `G` of positive degree have proportional dehomogenizations,
`F₀(X, 1) G₁(X, 1) = G₀(X, 1) F₁(X, 1)`, then they define the same rational map. -/
theorem mk_eq_mk_of_aeval_X_one_mul_eq {F : HomogeneousLift K d} {G : HomogeneousLift K e}
    (hd : d ≠ 0)
    (h : aeval ![Polynomial.X, 1] (F.forms 0) * aeval ![Polynomial.X, 1] (G.forms 1) =
      (aeval ![Polynomial.X, 1] (G.forms 0) * aeval ![Polynomial.X, 1] (F.forms 1) : K[X])) :
    mk F = mk G := by
  have cF := F.isCoprime_aeval_X_one_forms
  have cG := G.isCoprime_aeval_X_one_forms
  have hf₁ := F.aeval_X_one_forms_one_ne_zero hd
  have dF := F.max_natDegree_aeval_X_one_forms
  have dG := G.max_natDegree_aeval_X_one_forms
  have hF₀ := Polynomial.homogenize_eq_of_isHomogeneous (F.isHomogeneous_forms 0) rfl
  have hF₁ := Polynomial.homogenize_eq_of_isHomogeneous (F.isHomogeneous_forms 1) rfl
  have hG₀ := Polynomial.homogenize_eq_of_isHomogeneous (G.isHomogeneous_forms 0) rfl
  have hG₁ := Polynomial.homogenize_eq_of_isHomogeneous (G.isHomogeneous_forms 1) rfl
  generalize (aeval ![Polynomial.X, 1] (F.forms 0) : K[X]) = f₀ at *
  generalize (aeval ![Polynomial.X, 1] (F.forms 1) : K[X]) = f₁ at *
  generalize (aeval ![Polynomial.X, 1] (G.forms 0) : K[X]) = g₀ at *
  generalize (aeval ![Polynomial.X, 1] (G.forms 1) : K[X]) = g₁ at *
  -- By coprimality, `f₁` and `g₁` divide each other, so they differ by a unit `C c`; then
  -- `f₀ g₁ = g₀ f₁` gives `g₀ = C c * f₀` as well.
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd
    (cF.symm.dvd_of_dvd_mul_left ⟨g₀, by linear_combination h⟩)
    (cG.symm.dvd_of_dvd_mul_left ⟨f₀, by linear_combination -h⟩)
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hg₁ : g₁ = Polynomial.C c * f₁ := by rw [← hu, ← hcu, mul_comm]
  have hg₀ : g₀ = Polynomial.C c * f₀ :=
    mul_right_cancel₀ hf₁ (by linear_combination -h + f₀ * hg₁)
  -- The degrees agree, as both are the larger degree of the dehomogenizations.
  obtain rfl : d = e := by
    rw [← dF, ← dG, hg₀, hg₁, Polynomial.natDegree_C_mul hc.ne_zero,
      Polynomial.natDegree_C_mul hc.ne_zero]
  refine mk_eq_mk_iff.mpr ⟨hc.unit, HomogeneousLift.ext (funext fun i ↦ ?_)⟩
  rw [HomogeneousLift.forms_smul, Pi.smul_apply, IsUnit.unit_spec, smul_eq_C_mul]
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [← hG₀, ← hF₀, hg₀, Polynomial.homogenize_C_mul]
  · rw [← hG₁, ← hF₁, hg₁, Polynomial.homogenize_C_mul]

/-- A rational map of positive degree is determined by its rational function. -/
theorem injOn_toRatFunc : Set.InjOn (toRatFunc (K := K)) {f | f.degree ≠ 0} := by
  intro f hf g hg hfg
  induction f with | mk d F => induction g with | mk e G =>
  replace hf : d ≠ 0 := hf
  replace hg : e ≠ 0 := hg
  exact mk_eq_mk_of_aeval_X_one_mul_eq hf ((RatFunc.mk_eq_mk
    (F.aeval_X_one_forms_one_ne_zero hf) (G.aeval_X_one_forms_one_ne_zero hg)).mp hfg)

end RationalMap

end TauCeti
