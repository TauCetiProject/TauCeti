/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
public import TauCeti.RingTheory.Huber.WeightedEval.Continuous
public import TauCeti.RingTheory.Huber.WeightedEval.Hom
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Polynomial

import TauCeti.RingTheory.Huber.WeightedEval.Perturbation
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PowerBounded

/-!
# The closed polydisc, its classical points and its translations

The *closed polydisc* of dimension `k` over a nonarchimedean ring `A` is the adic spectrum
`Spa (A⟨T₁, …, Tₖ⟩, A⟨T₁, …, Tₖ⟩°)` of the restricted power series ring with its power-bounded
subring as plus ring. For a complete nonarchimedean field this is the closed unit polydisc of rigid
geometry, the affinoid whose points Wedhorn classifies in Example 7.57; the rings of Definition
7.56 are its quotients.

Its first points are the *classical* ones, the "end points" of Wedhorn's picture. A point `x` of
`Spa (A, A°)` and a tuple `a ∈ (A°)ᵏ` give the point `f ↦ x (f (a))`: evaluation at `a` is a
continuous ring homomorphism `A⟨T⟩ → A` (Wedhorn, Proposition 5.50), it carries `A⟨T⟩°` into `A°`
because it retracts the continuous constant embedding `weightedC` — continuous ring homomorphisms
do not preserve power-boundedness in general — and the point is the pullback of `x` along it. When
`x` has trivial support, for instance whenever `A` is a field, distinct tuples give distinct
points.

The evaluation is taken along the identity of `A`, so `A` carries the hypotheses under which
Wedhorn's evaluation converges: complete, Hausdorff, and nonarchimedean as a uniform additive
group. For the polydisc itself, a nonarchimedean ring topology suffices.

Under the same hypotheses, evaluating along the constant embedding `A → A⟨T⟩` at the shifted
variables `Tᵢ + aᵢ` translates the polydisc: `f(T) ↦ f(T + a)` is a continuous ring endomorphism
of `A⟨T⟩`, translations compose additively, and so each one is invertible and preserves `A⟨T⟩°`.
Pulling a point back along a translation recentres it, which is how the Gauss points of discs about
arbitrary centres are obtained from those about the origin. Following Mathlib's `Polynomial.taylor`
and `Polynomial.taylorEquiv` for the same substitution on polynomials, the translations are named
`taylorHom` and `taylorEquiv`.

## Main definitions

* `TauCeti.ValuationSpectrum.closedPolydisc`: the closed polydisc `Spa (A⟨T⟩, A⟨T⟩°)`, with
  `mem_closedPolydisc_iff` as its membership rule.
* `TauCeti.ValuationSpectrum.evalAtHom`: evaluation of restricted power series at `a ∈ (A°)ᵏ`, as a
  ring homomorphism `A⟨T⟩ →+* A`.
* `TauCeti.ValuationSpectrum.evalAtPowerBoundedHom`: evaluation at a bundled tuple
  `a : Fin k → A°` as a ring homomorphism `A⟨T⟩ →+* A` (with continuity
  `TauCeti.ValuationSpectrum.continuous_evalAtPowerBoundedHom` and generator simp lemmas
  `TauCeti.ValuationSpectrum.evalAtPowerBoundedHom_weightedX`,
  `TauCeti.ValuationSpectrum.evalAtPowerBoundedHom_weightedC`, and
  `TauCeti.ValuationSpectrum.evalAtPowerBoundedHom_weightedPolynomialHom`).
* `TauCeti.ValuationSpectrum.evalAtAlgHom`: the same evaluation as an algebra homomorphism
  `A⟨T⟩ →ₐ[A] A`.
* `TauCeti.ValuationSpectrum.classicalPoint`: the classical point of the closed polydisc attached
  to a point of `Spa (A, A°)` and a tuple `a ∈ (A°)ᵏ`.
* `TauCeti.ValuationSpectrum.normClassicalPoint`: over a complete ultrametric normed field `K`,
  the canonical classical point attached to `normSpaPoint K` and `a : Fin k → K°`.
* `TauCeti.ValuationSpectrum.rationalPoints`: the locus of `K`-rational points of
  `closedPolydisc k K`.
* `TauCeti.ValuationSpectrum.taylorHom`: the translation `Tᵢ ↦ Tᵢ + aᵢ` of `A⟨T⟩` by
  `a ∈ (A°)ᵏ`.
* `TauCeti.ValuationSpectrum.taylorEquiv`: the same translation as a ring automorphism, with
  inverse the translation by `-a`.

## Main results

* `TauCeti.ValuationSpectrum.continuous_evalAtHom` and
  `TauCeti.ValuationSpectrum.evalAtHom_mem_powerBoundedSubring`: evaluation at `a` is a morphism
  of Huber pairs `(A⟨T⟩, A⟨T⟩°) → (A, A°)`.
* `TauCeti.ValuationSpectrum.evalAtHom_weightedPolynomialHom`: on polynomials, `evalAtHom` agrees
  with `MvPolynomial.eval`.
* `TauCeti.ValuationSpectrum.evalAtHom_surjective`: evaluation is surjective with closed kernel;
  over a field this kernel is a maximal ideal with residue field finite over the field.
* `TauCeti.ValuationSpectrum.classicalPoint_vle`: the classical point compares `f` and `g` as `x`
  compares `f (a)` and `g (a)`.
* `TauCeti.ValuationSpectrum.classicalPoint_eq_normClassicalPoint`,
  `TauCeti.ValuationSpectrum.normClassicalPoint_mem_basicOpen_iff`,
  `TauCeti.ValuationSpectrum.normClassicalPoint_mem_rationalSubset_iff`,
  `TauCeti.ValuationSpectrum.range_normClassicalPoint_eq_rationalPoints`, and
  `TauCeti.ValuationSpectrum.range_classicalPoint_eq_rationalPoints`: every `x : Spa (K, K°)`
  yields `normClassicalPoint`, its basic-open and rational-subset membership reduces to norm
  inequalities on evaluations, and it sweeps out `rationalPoints k K`.
* `TauCeti.ValuationSpectrum.classicalPoint_injective`: when `x` has trivial support, the
  classical points are parametrised faithfully by `(A°)ᵏ`;
  `TauCeti.ValuationSpectrum.classicalPoint_injective_of_isField` is the case of a field.
* `TauCeti.ValuationSpectrum.ne_classicalPoint_of_supp_eq_bot`: a point with trivial support is
  not classical.
* `TauCeti.ValuationSpectrum.hasSum_taylorHom`: `f(T + a)` is the sum of the translated
  monomials of `f`.
* `TauCeti.ValuationSpectrum.valuation_taylorHom_le`: a continuous valuation that bounds every
  monomial of `f` by `f`, and each shifted variable `Tᵢ + aᵢ` by `Tᵢ`, bounds `f(T + a)` by `f`.
* `TauCeti.ValuationSpectrum.valuation_taylorHom_eq`: a continuous valuation that bounds every
  monomial of every series `g` by `g`, and each shifted variable `Tᵢ + aᵢ` by `Tᵢ`, is invariant
  under translation by `a`.
* `TauCeti.ValuationSpectrum.taylorHom_comp_taylorHom`: translating by `b` and then by `a`
  is translating by `a + b`.
* `TauCeti.ValuationSpectrum.taylorHom_mem_powerBoundedSubring`: translation preserves
  `A⟨T⟩°`.
* `TauCeti.ValuationSpectrum.evalAtHom_comp_taylorHom`: translating by `a` and then evaluating
  at `b` is evaluating at `b + a`; `TauCeti.ValuationSpectrum.comap_taylorHom_classicalPoint`
  is the resulting recentring of classical points.
* `TauCeti.ValuationSpectrum.closedPolydisc_vle_weightedC_iff`: over an ultrametric normed field,
  points of the closed polydisc compare constants by their norms;
  `TauCeti.ValuationSpectrum.closedPolydisc_valuation_weightedC_le_iff` is the same statement for
  the values of a point, and the lemmas following it are its consequences for equal norms, for
  vanishing and for maxima.
* `TauCeti.ValuationSpectrum.valuation_weightedX_sub_weightedC_eq_of_lt` and
  `TauCeti.ValuationSpectrum.norm_sub_le_of_valuation_eq`: comparisons of the values of a point
  on linear polynomials `Tᵢ - b`, through the constant `b₂ - b₁ = (Tᵢ - b₁) - (Tᵢ - b₂)`.
* `TauCeti.ValuationSpectrum.eq_classicalPoint_zero`,
  `TauCeti.ValuationSpectrum.subsingleton_closedPolydisc_zero`, and
  `TauCeti.ValuationSpectrum.range_classicalPoint_zero_eq_univ`: in dimension `0`, every point of
  `closedPolydisc 0 K` is the unique classical point.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition 5.50, Definition 7.56
  and Example 7.57.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber

section Polydisc

variable (k : ℕ) (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- **The closed polydisc of dimension `k` over `A`**: the adic spectrum of the restricted power
series ring `A⟨T₁, …, Tₖ⟩` with its power-bounded subring as plus ring. Over a complete
nonarchimedean field this is the closed unit polydisc (Wedhorn, Example 7.57 at `k = 1`). -/
noncomputable def closedPolydisc :
    Set (Spv (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)) :=
  spa (powerBoundedSubring _)

/-- The set-level characterization of the closed polydisc. `closedPolydisc` is not `@[expose]`d,
so its body is invisible across the module boundary and this equation is how consumers apply
set-level results to it — the same role `spa_def` plays for `spa`, which is likewise unexposed. -/
lemma closedPolydisc_def :
    closedPolydisc k A =
      spa (powerBoundedSubring (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
        isWeightFamily_one_weight)) :=
  (rfl)

/-- Membership in the closed polydisc: a point of `Spv (A⟨T₁, …, Tₖ⟩)` lies on the polydisc
exactly when it is continuous and sub-unit on the power-bounded elements. This is `mem_spa_iff`
specialized to the polydisc, and is the elimination rule consumers use on a point of it. -/
@[simp]
lemma mem_closedPolydisc_iff
    (v : Spv (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)) :
    v ∈ closedPolydisc k A ↔ v.IsContinuous ∧
      ∀ f ∈ powerBoundedSubring (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
        isWeightFamily_one_weight), v.toValuativeRel.vle f 1 := by
  rw [closedPolydisc_def, mem_spa_iff]

variable {k A} in
/-- The pullback of a point of the closed polydisc along the constant embedding `A → A⟨T⟩` is a
point of `Spa (A, A°)`. -/
theorem comap_weightedC_mem_spa (v : closedPolydisc k A) :
    comap (weightedC (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) v.val ∈
      spa (powerBoundedSubring A) :=
  comap_mem_spa (continuous_weightedC isWeightFamily_one_weight)
    (fun _ ha ↦ mem_powerBoundedSubring.mpr
      (isPowerBounded_weightedC _ (mem_powerBoundedSubring.mp ha)))
          (closedPolydisc_def k A ▸ v.property)

variable {k A} in
/-- The preimage of a basic open `R(T/s)` (`rationalSubset`) in the closed polydisc
`closedPolydisc k A` is open. -/
theorem isOpen_val_preimage_rationalSubset_closedPolydisc
    (T : Finset (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight))
    (s : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    IsOpen (Subtype.val ⁻¹' rationalSubset (powerBoundedSubring _) T s :
      Set (closedPolydisc k A)) := by
  have h := isOpen_val_preimage_rationalSubset
    (powerBoundedSubring (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight)) T s
  rw [← closedPolydisc_def] at h
  exact h

end Polydisc

section ClassicalPoints

variable {k : ℕ} {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T3Space A]

/-- **Evaluation at `a ∈ (A°)ᵏ`** as a ring homomorphism `A⟨T₁, …, Tₖ⟩ →+* A`: Wedhorn's
evaluation of restricted power series along the identity of `A`, which converges because the
coordinates of `a` are power-bounded. -/
noncomputable def evalAtHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+* A :=
  weightedEvalHom isWeightFamily_one_weight continuousAt_id
    ((isWeightBounded_one_weight_iff_forall_isPowerBounded (RingHom.id A) a).2 ha)

/-- `evalAtHom` is `TauCeti.Huber.weightedEvalHom` along `RingHom.id A`. -/
theorem evalAtHom_eq_weightedEvalHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    evalAtHom a ha = weightedEvalHom isWeightFamily_one_weight continuousAt_id
      ((isWeightBounded_one_weight_iff_forall_isPowerBounded (RingHom.id A) a).2 ha) :=
  (rfl)

/-- **Evaluation at a bundled power-bounded tuple `a : Fin k → A°`** as a ring homomorphism
`A⟨T₁, …, Tₖ⟩ →+* A`. -/
noncomputable def evalAtPowerBoundedHom (a : Fin k → powerBoundedSubring A) :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+* A :=
  evalAtHom (fun i ↦ (a i : A)) (fun i ↦ mem_powerBoundedSubring.mp (a i).property)

/-- Unfolding `evalAtPowerBoundedHom a` to `evalAtHom` on the coerced tuple. -/
theorem evalAtPowerBoundedHom_apply (a : Fin k → powerBoundedSubring A)
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    evalAtPowerBoundedHom a f =
      evalAtHom (fun i ↦ (a i : A)) (fun i ↦ mem_powerBoundedSubring.mp (a i).property) f :=
  (rfl)

/-- Evaluation at `a` is continuous. -/
theorem continuous_evalAtHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    Continuous (evalAtHom a ha) :=
  continuous_weightedEvalHom _ _ _

/-- Evaluation at a bundled power-bounded tuple `a : Fin k → A°` is continuous. -/
theorem continuous_evalAtPowerBoundedHom (a : Fin k → powerBoundedSubring A) :
    Continuous (evalAtPowerBoundedHom a) :=
  continuous_evalAtHom _ _

/-- Evaluation at `a` sends the variable `Tᵢ` to `aᵢ`. -/
@[simp]
theorem evalAtHom_weightedX (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) (i : Fin k) :
    evalAtHom a ha (weightedX _ isWeightFamily_one_weight i) = a i :=
  weightedEvalHom_weightedX _ _ _ i

/-- Evaluation at `a : Fin k → A°` sends the variable `Tᵢ` to `(a i : A)`. -/
@[simp]
theorem evalAtPowerBoundedHom_weightedX (a : Fin k → powerBoundedSubring A) (i : Fin k) :
    evalAtPowerBoundedHom a (weightedX _ isWeightFamily_one_weight i) = (a i : A) :=
  evalAtHom_weightedX _ _ i

/-- Evaluation at `a` fixes the constants. -/
@[simp]
theorem evalAtHom_weightedC (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) (c : A) :
    evalAtHom a ha (weightedC _ isWeightFamily_one_weight c) = c :=
  weightedEvalHom_weightedC _ _ _ c

/-- Evaluation at `a : Fin k → A°` fixes the constants. -/
@[simp]
theorem evalAtPowerBoundedHom_weightedC (a : Fin k → powerBoundedSubring A) (c : A) :
    evalAtPowerBoundedHom a (weightedC _ isWeightFamily_one_weight c) = c :=
  evalAtHom_weightedC _ _ c

/-- On polynomials, `evalAtHom a ha` agrees with `MvPolynomial.eval a`. -/
@[simp]
theorem evalAtHom_weightedPolynomialHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (p : MvPolynomial (Fin k) A) :
    evalAtHom a ha (weightedPolynomialHom _ isWeightFamily_one_weight p) =
      MvPolynomial.eval a p :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (evalAtHom a ha).comp (weightedPolynomialHom _ isWeightFamily_one_weight))
    (g := MvPolynomial.eval a) (fun _ ↦ by simp) (fun _ ↦ by simp)) p

/-- On polynomials, `evalAtPowerBoundedHom a` agrees with `MvPolynomial.eval` at `(a · : A)`. -/
@[simp]
theorem evalAtPowerBoundedHom_weightedPolynomialHom (a : Fin k → powerBoundedSubring A)
    (p : MvPolynomial (Fin k) A) :
    evalAtPowerBoundedHom a (weightedPolynomialHom _ isWeightFamily_one_weight p) =
      MvPolynomial.eval (fun i ↦ (a i : A)) p :=
  evalAtHom_weightedPolynomialHom _ _ p

/-- Evaluation at `a ∈ (A°)ᵏ` as an `A`-algebra map `A⟨T₁, …, Tₖ⟩ → A`. -/
noncomputable def evalAtAlgHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →ₐ[A] A :=
  { evalAtHom a ha with commutes' := evalAtHom_weightedC a ha }

/-- `evalAtAlgHom` is `evalAtHom` as a function. -/
@[simp]
theorem evalAtAlgHom_apply (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    evalAtAlgHom a ha f = evalAtHom a ha f :=
  (rfl)

/-- Evaluation at `a` is surjective, since it fixes the constants. -/
theorem evalAtHom_surjective (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    Function.Surjective (evalAtHom a ha) :=
  fun c ↦ ⟨weightedC _ isWeightFamily_one_weight c, evalAtHom_weightedC a ha c⟩

/-- The kernel of evaluation at `a` is closed, as the kernel of a continuous map to a Hausdorff
ring. -/
theorem isClosed_ker_evalAtHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    IsClosed (RingHom.ker (evalAtHom a ha) : Set (weightedRestrictedSubring
      (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight)) :=
  isClosed_singleton.preimage (continuous_evalAtHom a ha)

section Field

variable {K : Type*} [Field K] [UniformSpace K] [IsUniformAddGroup K] [NonarchimedeanRing K]
  [CompleteSpace K] [T3Space K]

/-- The kernel of evaluation at `a`, the maximal ideal of the `K`-rational point `a` of the closed
polydisc. -/
instance isMaximal_ker_evalAtHom (a : Fin k → K) (ha : ∀ i, IsPowerBounded (a i)) :
    (RingHom.ker (evalAtHom a ha)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evalAtHom_surjective a ha)

/-- The residue field of `K⟨T₁, …, Tₖ⟩` at the kernel of evaluation at `a` is `K`, so it is finite
over `K`. -/
instance finiteDimensional_quotient_ker_evalAtHom (a : Fin k → K)
    (ha : ∀ i, IsPowerBounded (a i)) :
    FiniteDimensional K (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K))
      isWeightFamily_one_weight ⧸ RingHom.ker (evalAtHom a ha)) :=
  Module.Finite.equiv (Ideal.quotientKerAlgEquivOfSurjective (f := evalAtAlgHom a ha)
    (evalAtHom_surjective a ha)).symm.toLinearEquiv

end Field

/-- Evaluation at `a` carries `A⟨T⟩°` into `A°`. Together with `continuous_evalAtHom` this makes
evaluation a morphism of Huber pairs `(A⟨T⟩, A⟨T⟩°) → (A, A°)`. -/
theorem evalAtHom_mem_powerBoundedSubring (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    {f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight}
    (hf : f ∈ powerBoundedSubring _) : evalAtHom a ha f ∈ powerBoundedSubring A := by
  -- A continuous ring homomorphism need not preserve power-boundedness; this one does because it
  -- retracts `weightedC`, so `IsPowerBounded.map`'s surjectivity-onto-neighbourhoods side condition
  -- holds: every neighbourhood `V` of zero in `A` is hit from the neighbourhood `C⁻¹ V` upstairs.
  refine mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp hf).map (continuous_evalAtHom a ha).continuousAt fun V hV ↦ ?_)
  -- `C⁻¹ V` is a neighbourhood of zero and evaluation maps `C c` back to `c`.
  refine Filter.mem_of_superset
    ((continuous_weightedC isWeightFamily_one_weight).continuousAt.preimage_mem_nhds
      (by rwa [map_zero])) fun c hc ↦ ?_
  exact ⟨_, hc, evalAtHom_weightedC a ha c⟩

/-- **The classical point of the closed polydisc** attached to a point `x` of `Spa (A, A°)` and a
tuple `a ∈ (A°)ᵏ`: the pullback of `x` along evaluation at `a`, the valuation `f ↦ x (f (a))`. -/
noncomputable def classicalPoint (x : spa (powerBoundedSubring A)) (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) : closedPolydisc k A :=
  spaComap (evalAtHom a ha) (continuous_evalAtHom a ha) _ _
    (fun _ hf ↦ evalAtHom_mem_powerBoundedSubring a ha hf) x

/-- The classical point at `a` is the pullback of `x` along evaluation at `a`. -/
theorem classicalPoint_val (x : spa (powerBoundedSubring A)) (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) :
    (classicalPoint x a ha).val = comap (evalAtHom a ha) x.val := by
  rw [classicalPoint, spaComap_val]

/-- The classical point at `a` compares `f` and `g` as `x` compares their values at `a`: the
elimination rule that rewrites a comparison at a classical point into one after `evalAtHom`. -/
@[simp]
theorem classicalPoint_vle (x : spa (powerBoundedSubring A)) (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i))
    (f g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    (classicalPoint x a ha).val.toValuativeRel.vle f g ↔
      x.val.toValuativeRel.vle (evalAtHom a ha f) (evalAtHom a ha g) := by
  rw [classicalPoint, spaComap_val, comap_vle]

/-- **Distinct tuples give distinct classical points** when `x` has trivial support. The
hypothesis is `ValuativeRel.supp = ⊥` for `x`, written out: the valuative relation here is the
term `x.1.toValuativeRel`, not an instance, so `ValuativeRel.supp` is not directly available. -/
theorem classicalPoint_injective (x : spa (powerBoundedSubring A))
    (hx : ∀ c : A, x.val.toValuativeRel.vle c 0 → c = 0) :
    Function.Injective fun a : {a : Fin k → A // ∀ i, IsPowerBounded (a i)} ↦
      classicalPoint x a.val a.property := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  -- The witness separating the tuples is `Tᵢ - bᵢ`: it evaluates to `0` at `b`, and to `aᵢ - bᵢ`
  -- at `a`, so equality of the two points forces `aᵢ - bᵢ` into the support.
  refine Subtype.ext (funext fun i ↦ sub_eq_zero.mp (hx _ ?_))
  have h' := congrArg (fun y : closedPolydisc k A ↦ y.val.toValuativeRel.vle
    (weightedX _ isWeightFamily_one_weight i - weightedC _ isWeightFamily_one_weight (b i)) 0) h
  simp only [classicalPoint_vle, map_sub, map_zero, evalAtHom_weightedX, evalAtHom_weightedC,
    sub_self] at h'
  exact h'.mpr (x.val.toValuativeRel.vle_refl 0)

/-- Over a field every point of `Spa (A, A°)` has trivial support, so the classical points are
parametrised faithfully by `(A°)ᵏ`. -/
theorem classicalPoint_injective_of_isField (hA : IsField A) (x : spa (powerBoundedSubring A)) :
    Function.Injective fun a : {a : Fin k → A // ∀ i, IsPowerBounded (a i)} ↦
      classicalPoint x a.val a.property :=
  classicalPoint_injective x fun c hc ↦ by
    -- Mathlib's `ValuativeRel.vle_zero_iff` says exactly this over a division ring, but wants
    -- `[DivisionRing K]` and the relation as an instance. Installing `hA.toField` routes
    -- `Semiring A` through `Field.toSemifield.toDivisionSemiring.toSemiring`, defeq to but not
    -- syntactically `CommRing.toCommSemiring.toSemiring`, so `x.1.toValuativeRel` stops
    -- typechecking against it. Inverting `c` is shorter than transporting across that diamond.
    by_contra hne
    obtain ⟨d, hd⟩ := hA.mul_inv_cancel hne
    have h := x.val.toValuativeRel.mul_vle_mul_left hc d
    rw [hd, zero_mul] at h
    exact x.val.toValuativeRel.not_vle_one_zero h

/-- **A point with trivial support is not classical**: the classical point at `a` kills
`T₀ - a₀`, which is nonzero. -/
theorem ne_classicalPoint_of_supp_eq_bot [NeZero k] (p : closedPolydisc k A)
    (hp : p.val.supp = ⊥) (x : spa (powerBoundedSubring A)) (a : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) : p ≠ classicalPoint x a ha := by
  -- `Spv A` is empty when `A` is trivial, and `x` is a point of it
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp fun h ↦ IsEmpty.false x.val
  rintro rfl
  have hmem : weightedX (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight 0 -
      weightedC _ isWeightFamily_one_weight (a 0) ∈ (classicalPoint x a ha).val.supp := by
    rw [mem_supp_iff, classicalPoint_vle]
    simp
  rw [hp, Ideal.mem_bot, sub_eq_zero] at hmem
  -- the variable and a constant differ in their coefficient of `T₀`
  have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) (congrArg Subtype.val hmem)
  simp [MvPowerSeries.coeff_X, MvPowerSeries.coeff_C] at hcoeff

end ClassicalPoints

section Translation

variable {k : ℕ} {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [NonarchimedeanRing A] [CompleteSpace A] [T3Space A]

/-- **Translation by `a ∈ (A°)ᵏ`**: the substitution `Tᵢ ↦ Tᵢ + aᵢ`, as a ring endomorphism of
`A⟨T₁, …, Tₖ⟩`. It is Wedhorn's evaluation of restricted power series along the constant
embedding `A → A⟨T⟩`, at the power-bounded tuple `(Tᵢ + aᵢ)ᵢ`, so it is the perturbation
`TauCeti.Huber.perturbX` by the constants `aᵢ`. This is the restricted power series analogue of
Mathlib's `Polynomial.taylor`. -/
noncomputable def taylorHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+*
      weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight :=
  (perturbX (fun i ↦ weightedC _ isWeightFamily_one_weight (a i))
    fun i ↦ isPowerBounded_weightedC _ (ha i)).toRingHom

/-- **The translate of `f` is the sum of its translated monomials**: `f(T + a)` is the sum of the
terms `fν (T + a)ν`, where `fν` is the coefficient of `Tν` in `f`. -/
theorem hasSum_taylorHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    HasSum (fun ν : Fin k →₀ ℕ ↦
        weightedC _ isWeightFamily_one_weight
            (MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A)) *
          ∏ i, (weightedX _ isWeightFamily_one_weight i +
            weightedC _ isWeightFamily_one_weight (a i)) ^ ν i)
      (taylorHom a ha f) :=
  hasSum_perturbX _ _ f

/-- Translation is continuous. -/
theorem continuous_taylorHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    Continuous (taylorHom a ha) :=
  continuous_perturbX _ _

/-- **A continuous valuation bounded on monomials is bounded on translates.** Let `v` be a
continuous valuation on `A⟨T₁, …, Tₖ⟩` with `v (Tᵢ + aᵢ) ≤ v (Tᵢ)` for every `i`. If every
monomial `fν Tν` of `f` has `v (fν Tν) ≤ v f`, then `v (f(T + a)) ≤ v f`: each translated monomial
`fν (T + a)ν` has value at most `v (fν Tν)`, and they sum to `f(T + a)` inside the closed
subgroup `{g | v g ≤ v f}`. -/
theorem valuation_taylorHom_le {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    {v : Valuation (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight) Γ₀} (hv : v.IsContinuous)
    (hX : ∀ i, v (weightedX _ isWeightFamily_one_weight i +
      weightedC _ isWeightFamily_one_weight (a i)) ≤ v (weightedX _ isWeightFamily_one_weight i))
    {f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight}
    (hf : ∀ ν : Fin k →₀ ℕ, v (weightedC _ isWeightFamily_one_weight
        (MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A)) *
      ∏ i, weightedX _ isWeightFamily_one_weight i ^ ν i) ≤ v f) :
    v (taylorHom a ha f) ≤ v f := by
  -- `{g | v g ≤ v f}` is closed: an open subgroup if `v f ≠ 0`, and the support otherwise
  have hclosed : IsClosed (SetLike.coe (v.leAddSubgroup (v f))) := by
    rcases eq_or_ne (v f) 0 with h0 | h0
    · have hsupp : SetLike.coe (v.leAddSubgroup (v f)) = v.supp :=
        Set.ext fun g ↦ by simp [h0]
      exact hsupp ▸ hv.isClosed_supp
    · exact AddSubgroup.isClosed_of_isOpen _ (hv.isOpen_le h0)
  refine hclosed.mem_of_tendsto (hasSum_taylorHom a ha f)
    (Filter.Eventually.of_forall fun _ ↦ (v.leAddSubgroup (v f)).sum_mem fun ν _ ↦ ?_)
  rw [Valuation.mem_leAddSubgroup_iff]
  refine le_trans ?_ (hf ν)
  simp only [map_mul, map_prod, map_pow]
  exact mul_le_mul_right (Finset.prod_le_prod fun i _ ↦ pow_le_pow_left' (hX i) _) _

/-- Translation fixes the constants. -/
@[simp]
theorem taylorHom_weightedC (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) (c : A) :
    taylorHom a ha (weightedC _ isWeightFamily_one_weight c) =
      weightedC _ isWeightFamily_one_weight c :=
  perturbX_weightedC _ _ c

/-- Translation by `a` sends the variable `Tᵢ` to `Tᵢ + aᵢ`. -/
@[simp]
theorem taylorHom_weightedX (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) (i : Fin k) :
    taylorHom a ha (weightedX _ isWeightFamily_one_weight i) =
      weightedX _ isWeightFamily_one_weight i + weightedC _ isWeightFamily_one_weight (a i) :=
  perturbX_weightedX _ _ i

/-- Translation by zero is the identity. -/
@[simp]
theorem taylorHom_zero :
    taylorHom (0 : Fin k → A) (fun _ ↦ isPowerBounded_zero) =
      RingHom.id (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
        isWeightFamily_one_weight) :=
  weightedRestrictedSubring_ringHom_ext_of_continuous _ (continuous_taylorHom _ _)
    continuous_id (by simp) (by simp)

/-- **Translations compose additively**: translating by `b` and then by `a` is translating by
`a + b`. -/
theorem taylorHom_comp_taylorHom (a b : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (hb : ∀ i, IsPowerBounded (b i)) :
    (taylorHom a ha).comp (taylorHom b hb) =
      taylorHom (a + b) (fun i ↦ (ha i).add (hb i)) :=
  weightedRestrictedSubring_ringHom_ext_of_continuous _
    ((continuous_taylorHom a ha).comp (continuous_taylorHom b hb))
    (continuous_taylorHom _ _) (by simp) (by simp [add_assoc])

/-- **Translations compose additively**, applied to a series. -/
@[simp]
theorem taylorHom_taylorHom (a b : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (hb : ∀ i, IsPowerBounded (b i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    taylorHom a ha (taylorHom b hb f) = taylorHom (a + b) (fun i ↦ (ha i).add (hb i)) f :=
  RingHom.congr_fun (taylorHom_comp_taylorHom a b ha hb) f

/-- Translation by `-a` undoes translation by `a`. -/
theorem taylorHom_neg_taylorHom (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    taylorHom (-a) (fun i ↦ (ha i).neg) (taylorHom a ha f) = f := by
  simp

/-- Translation by `a` undoes translation by `-a`. -/
theorem taylorHom_taylorHom_neg (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    taylorHom a ha (taylorHom (-a) (fun i ↦ (ha i).neg) f) = f := by
  simp

/-- **A continuous valuation bounded on monomials is invariant under translation.** Let `v` be a
continuous valuation on `A⟨T₁, …, Tₖ⟩` that bounds every monomial `gν Tν` of every series `g` by
`v g`, with `v (Tᵢ + aᵢ) ≤ v (Tᵢ)` for every `i`. Then `v (f(T + a)) = v f` for every series `f`. -/
theorem valuation_taylorHom_eq {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    {v : Valuation (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight) Γ₀} (hv : v.IsContinuous)
    (hX : ∀ i, v (weightedX _ isWeightFamily_one_weight i +
      weightedC _ isWeightFamily_one_weight (a i)) ≤ v (weightedX _ isWeightFamily_one_weight i))
    (hmono : ∀ (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight) (ν : Fin k →₀ ℕ), v (weightedC _ isWeightFamily_one_weight
        (MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A)) *
      ∏ i, weightedX _ isWeightFamily_one_weight i ^ ν i) ≤ v f)
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    v (taylorHom a ha f) = v f := by
  have hX' : ∀ i, v (weightedX _ isWeightFamily_one_weight i +
      weightedC _ isWeightFamily_one_weight (-a i)) ≤ v (weightedX _ isWeightFamily_one_weight i) :=
    fun i ↦ by
      -- the constant term of `Tᵢ + aᵢ` is `aᵢ`, so `v aᵢ ≤ v (Tᵢ + aᵢ) ≤ v Tᵢ`
      have hC := hmono (weightedX _ isWeightFamily_one_weight i +
        weightedC _ isWeightFamily_one_weight (a i)) 0
      simp [coe_weightedX, coe_weightedC] at hC
      rw [map_neg, ← sub_eq_add_neg]
      exact (Valuation.map_sub _ _ _).trans (max_le le_rfl (hC.trans (hX i)))
  refine le_antisymm (valuation_taylorHom_le a ha hv hX (hmono f)) ?_
  simpa only [taylorHom_neg_taylorHom] using
    valuation_taylorHom_le (-a) (fun i ↦ (ha i).neg) hv hX' (hmono (taylorHom a ha f))

/-- **Translation by `a ∈ (A°)ᵏ` as a ring automorphism** of `A⟨T₁, …, Tₖ⟩`, with inverse the
translation by `-a`. -/
noncomputable def taylorEquiv (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight ≃+*
      weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight :=
  RingEquiv.ofRingHom (taylorHom a ha) (taylorHom (-a) fun i ↦ (ha i).neg)
    (RingHom.ext (taylorHom_taylorHom_neg a ha))
    (RingHom.ext (taylorHom_neg_taylorHom a ha))

/-- The automorphism `taylorEquiv a ha` acts as `taylorHom a ha`. -/
@[simp]
theorem coe_taylorEquiv (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    ⇑(taylorEquiv a ha) = taylorHom a ha :=
  (rfl)

/-- The inverse of `taylorEquiv a ha` is the translation by `-a`. -/
@[simp]
theorem coe_taylorEquiv_symm (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    ⇑(taylorEquiv a ha).symm = taylorHom (-a) fun i ↦ (ha i).neg :=
  (rfl)

/-- Translation is injective. -/
theorem taylorHom_injective (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    Function.Injective (taylorHom a ha) :=
  (taylorEquiv a ha).injective

/-- Translation is surjective. -/
theorem taylorHom_surjective (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i)) :
    Function.Surjective (taylorHom a ha) :=
  (taylorEquiv a ha).surjective

/-- Translation carries `A⟨T⟩°` into itself, so it is an endomorphism of the Huber pair
`(A⟨T⟩, A⟨T⟩°)` and `spaComap` along it maps the closed polydisc to itself. -/
theorem taylorHom_mem_powerBoundedSubring (a : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    {f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight}
    (hf : f ∈ powerBoundedSubring _) : taylorHom a ha f ∈ powerBoundedSubring _ :=
  mem_powerBoundedSubring.mpr ((isPowerBounded_ringEquiv_iff (taylorEquiv a ha)
    (continuous_taylorHom a ha) (continuous_taylorHom _ _)).mpr
      (mem_powerBoundedSubring.mp hf))

/-- **Evaluating a translate**: translating by `a` and then evaluating at `b` is evaluating at
`b + a`. -/
theorem evalAtHom_comp_taylorHom (a b : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (hb : ∀ i, IsPowerBounded (b i)) :
    (evalAtHom b hb).comp (taylorHom a ha) = evalAtHom (b + a) (fun i ↦ (hb i).add (ha i)) :=
  weightedRestrictedSubring_ringHom_ext_of_continuous _
    ((continuous_evalAtHom b hb).comp (continuous_taylorHom a ha))
    (continuous_evalAtHom _ _) (by simp) (by simp)

/-- **Evaluating a translate**, applied to a series: `f(T + a)` at `b` is `f(b + a)`. -/
@[simp]
theorem evalAtHom_taylorHom (a b : Fin k → A) (ha : ∀ i, IsPowerBounded (a i))
    (hb : ∀ i, IsPowerBounded (b i))
    (f : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :
    evalAtHom b hb (taylorHom a ha f) = evalAtHom (b + a) (fun i ↦ (hb i).add (ha i)) f :=
  RingHom.congr_fun (evalAtHom_comp_taylorHom a b ha hb) f

/-- **Translating recentres classical points**: pulling the classical point at `b` back along the
translation `T ↦ T + a` gives the classical point at `b + a`. -/
theorem comap_taylorHom_classicalPoint (x : spa (powerBoundedSubring A)) (a b : Fin k → A)
    (ha : ∀ i, IsPowerBounded (a i)) (hb : ∀ i, IsPowerBounded (b i)) :
    comap (taylorHom a ha) (classicalPoint x b hb).val =
      (classicalPoint x (b + a) fun i ↦ (hb i).add (ha i)).val := by
  rw [classicalPoint, classicalPoint, spaComap_val, spaComap_val,
    ← Function.comp_apply (f := comap _), ← comap_comp, evalAtHom_comp_taylorHom]

end Translation

section FieldConstants

variable {K : Type*} [Field K] [TopologicalSpace K] [NonarchimedeanRing K]

/-- A point of the closed polydisc vanishes on a constant only at `0`. -/
@[simp]
theorem closedPolydisc_valuation_weightedC_eq_zero_iff {k : ℕ} (v : closedPolydisc k K) (x : K) :
    v.val.valuation (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x) = 0 ↔
      x = 0 :=
  (v.val.valuation.comap (weightedC _ isWeightFamily_one_weight)).zero_iff

end FieldConstants

section NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NonarchimedeanRing K]

/-- **Every point of the closed polydisc compares constants by their norms**: its pullback along
the constant embedding `K → K⟨T⟩` is a point of `Spa (K, K°)`. -/
@[simp]
theorem closedPolydisc_vle_weightedC_iff {k : ℕ} (v : closedPolydisc k K) (x y : K) :
    v.val.toValuativeRel.vle (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x)
        (weightedC _ isWeightFamily_one_weight y) ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← vle_iff_norm_le_of_mem_spa (comap_weightedC_mem_spa v), comap_vle]

/-- A point of the closed polydisc compares the values of constants by their norms. -/
theorem closedPolydisc_valuation_weightedC_le_iff {k : ℕ} (v : closedPolydisc k K) (x y : K) :
    v.val.valuation (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x) ≤
        v.val.valuation (weightedC _ isWeightFamily_one_weight y) ↔ ‖x‖ ≤ ‖y‖ := by
  rw [valuation_le_iff, closedPolydisc_vle_weightedC_iff]

/-- The canonical valuation at a point of the closed polydisc strictly compares constants by
their norms. -/
-- Not `@[simp]`: `valuation_lt_iff` rewrites the left-hand side.
@[grind =]
theorem closedPolydisc_valuation_weightedC_lt_iff {k : ℕ} (v : closedPolydisc k K) (x y : K) :
    v.val.valuation (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x) <
        v.val.valuation (weightedC _ isWeightFamily_one_weight y) ↔ ‖x‖ < ‖y‖ := by
  simp only [lt_iff_le_not_ge, closedPolydisc_valuation_weightedC_le_iff]

/-- A point of the closed polydisc gives constants of equal norm equal values. -/
theorem closedPolydisc_valuation_weightedC_eq_of_norm_eq {k : ℕ} (v : closedPolydisc k K)
    {x y : K} (h : ‖x‖ = ‖y‖) :
    v.val.valuation (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x) =
      v.val.valuation (weightedC _ isWeightFamily_one_weight y) :=
  le_antisymm ((closedPolydisc_valuation_weightedC_le_iff v x y).mpr h.le)
    ((closedPolydisc_valuation_weightedC_le_iff v y x).mpr h.ge)

/-- The larger of the values of two constants at a point of the closed polydisc is the value of
the one of larger norm. -/
theorem closedPolydisc_max_valuation_weightedC {k : ℕ} (v : closedPolydisc k K) (x y : K) :
    max (v.val.valuation (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight x))
        (v.val.valuation (weightedC _ isWeightFamily_one_weight y)) =
      v.val.valuation (weightedC _ isWeightFamily_one_weight (if ‖x‖ ≤ ‖y‖ then y else x)) := by
  split_ifs with h
  · exact max_eq_right ((closedPolydisc_valuation_weightedC_le_iff v x y).mpr h)
  · exact max_eq_left ((closedPolydisc_valuation_weightedC_le_iff v y x).mpr (le_of_not_ge h))

omit [IsUltrametricDist K] in
/-- The constant `b₂ - b₁` is the difference `(Tᵢ - b₁) - (Tᵢ - b₂)`. -/
private theorem weightedC_sub_eq_sub_sub {k : ℕ} (i : Fin k) (b₁ b₂ : K) :
    (weightedC (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight (b₂ - b₁) :
        weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight) =
      (weightedX _ isWeightFamily_one_weight i - weightedC _ isWeightFamily_one_weight b₁) -
        (weightedX _ isWeightFamily_one_weight i - weightedC _ isWeightFamily_one_weight b₂) := by
  rw [map_sub]
  ring

omit [IsUltrametricDist K] in
/-- If `v(Tᵢ - b₂) < v(Tᵢ - b₁)` at a point `v` of the closed polydisc, then `v(Tᵢ - b₁)` is the
value of the constant `b₂ - b₁`. -/
theorem valuation_weightedX_sub_weightedC_eq_of_lt {k : ℕ} {v : closedPolydisc k K} {i : Fin k}
    {b₁ b₂ : K}
    (h : v.val.valuation (weightedX (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight i -
        weightedC _ isWeightFamily_one_weight b₂) <
      v.val.valuation (weightedX _ isWeightFamily_one_weight i -
        weightedC _ isWeightFamily_one_weight b₁)) :
    v.val.valuation (weightedX (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight i -
        weightedC _ isWeightFamily_one_weight b₁) =
      v.val.valuation (weightedC _ isWeightFamily_one_weight (b₂ - b₁)) := by
  rw [weightedC_sub_eq_sub_sub i, v.val.valuation.map_sub_eq_of_lt_left h]

/-- If `v(Tᵢ - b₁) = v(e₁)`, `v(Tᵢ - b₂) = v(e₂)` and `‖e₂‖ ≤ ‖e₁‖` at a point `v` of the closed
polydisc, then `‖b₂ - b₁‖ ≤ ‖e₁‖`. -/
theorem norm_sub_le_of_valuation_eq {k : ℕ} {v : closedPolydisc k K} {i : Fin k}
    {b₁ b₂ e₁ e₂ : K}
    (h₁ : v.val.valuation (weightedX (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight i -
        weightedC _ isWeightFamily_one_weight b₁) =
      v.val.valuation (weightedC _ isWeightFamily_one_weight e₁))
    (h₂ : v.val.valuation (weightedX (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight i -
        weightedC _ isWeightFamily_one_weight b₂) =
      v.val.valuation (weightedC _ isWeightFamily_one_weight e₂)) (he : ‖e₂‖ ≤ ‖e₁‖) :
    ‖b₂ - b₁‖ ≤ ‖e₁‖ := by
  rw [← closedPolydisc_valuation_weightedC_le_iff v, weightedC_sub_eq_sub_sub i]
  refine (Valuation.map_sub _ _ _).trans (max_le h₁.le ?_)
  rwa [h₂, closedPolydisc_valuation_weightedC_le_iff]

section Complete

variable {k : ℕ} [CompleteSpace K]

/-- **The canonical classical point of `closedPolydisc k K`** attached to an integral tuple
`a : Fin k → K°`, obtained by pulling back the canonical norm point `normSpaPoint K` along
evaluation at `a`. -/
noncomputable def normClassicalPoint (a : Fin k → powerBoundedSubring K) :
    closedPolydisc k K :=
  classicalPoint (normSpaPoint K) (fun i ↦ (a i : K))
    (fun i ↦ mem_powerBoundedSubring.mp (a i).property)

/-- Unfolding equation for `normClassicalPoint`. -/
theorem normClassicalPoint_def (a : Fin k → powerBoundedSubring K) :
    normClassicalPoint a =
      classicalPoint (normSpaPoint K) (fun i ↦ (a i : K))
        (fun i ↦ mem_powerBoundedSubring.mp (a i).property) :=
  (rfl)

/-- Every classical point attached to any `x : Spa (K, K°)` equals `normClassicalPoint`. -/
theorem classicalPoint_eq_normClassicalPoint (x : spa (powerBoundedSubring K)) (a : Fin k → K)
    (ha : ∀ i, IsPowerBounded (a i)) :
    classicalPoint x a ha =
      normClassicalPoint fun i ↦ ⟨a i, mem_powerBoundedSubring.mpr (ha i)⟩ := by
  rw [Subsingleton.elim x (normSpaPoint K), normClassicalPoint_def]

/-- `normClassicalPoint a` compares series by the norms of their evaluations at `a`. -/
@[simp]
theorem normClassicalPoint_vle (a : Fin k → powerBoundedSubring K)
    (f g : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (normClassicalPoint a).val.toValuativeRel.vle f g ↔
      ‖evalAtPowerBoundedHom a f‖ ≤ ‖evalAtPowerBoundedHom a g‖ := by
  rw [normClassicalPoint_def, classicalPoint_vle,
    vle_iff_norm_le_of_mem_spa (normSpaPoint K).property, evalAtPowerBoundedHom_apply,
    evalAtPowerBoundedHom_apply]

/-- Membership of `normClassicalPoint a` in a basic open `Spv(K⟨T⟩)(f/s)` is the norm inequality
`‖f(a)‖ ≤ ‖s(a)‖` together with `s(a) ≠ 0`. -/
theorem normClassicalPoint_mem_basicOpen_iff (a : Fin k → powerBoundedSubring K)
    (f s : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (normClassicalPoint a).val ∈ basicOpen f s ↔
      ‖evalAtPowerBoundedHom a f‖ ≤ ‖evalAtPowerBoundedHom a s‖ ∧
      evalAtPowerBoundedHom a s ≠ 0 := by
  simp only [mem_basicOpen_iff, normClassicalPoint_vle, map_zero, norm_zero, norm_le_zero_iff]

/-- Membership of `normClassicalPoint a` in a rational subset `R(T/s)` of `closedPolydisc k K`
is the family of norm inequalities `‖t(a)‖ ≤ ‖s(a)‖` for `t ∈ T` together with `s(a) ≠ 0`. -/
theorem normClassicalPoint_mem_rationalSubset_iff (a : Fin k → powerBoundedSubring K)
    (T : Finset (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K))
      isWeightFamily_one_weight))
    (s : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set K)) isWeightFamily_one_weight) :
    (normClassicalPoint a).val ∈ rationalSubset (powerBoundedSubring _) T s ↔
      (∀ t ∈ T, ‖evalAtPowerBoundedHom a t‖ ≤ ‖evalAtPowerBoundedHom a s‖) ∧
      evalAtPowerBoundedHom a s ≠ 0 := by
  have hmem : (normClassicalPoint a).val ∈ spa (powerBoundedSubring _) :=
    closedPolydisc_def k K ▸ (normClassicalPoint a).property
  simp only [mem_rationalSubset_iff, hmem, true_and, normClassicalPoint_vle, map_zero,
    norm_zero, norm_le_zero_iff]

/-- Distinct integral tuples give distinct canonical classical points. -/
theorem normClassicalPoint_injective :
    Function.Injective (normClassicalPoint (k := k) (K := K)) := by
  intro a b hab
  have h := classicalPoint_injective_of_isField (Field.toIsField K) (normSpaPoint K)
    (a₁ := ⟨fun i ↦ (a i : K), fun i ↦ mem_powerBoundedSubring.mp (a i).property⟩)
    (a₂ := ⟨fun i ↦ (b i : K), fun i ↦ mem_powerBoundedSubring.mp (b i).property⟩) hab
  exact funext fun i ↦ Subtype.ext (congrFun (congrArg Subtype.val h) i)

end Complete

/-- **The `K`-rational locus of the closed polydisc `closedPolydisc k K`**: the set of
`K`-rational classical points parametrised by integral tuples `a : Fin k → K°`. -/
noncomputable def rationalPoints (k : ℕ) (K : Type*) [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : Set (closedPolydisc k K) :=
  Set.range (normClassicalPoint (k := k) (K := K))

/-- The range of `normClassicalPoint` is `rationalPoints k K`. -/
@[simp]
theorem range_normClassicalPoint_eq_rationalPoints {k : ℕ} [CompleteSpace K] :
    Set.range (normClassicalPoint (k := k) (K := K)) = rationalPoints k K :=
  (rfl)

/-- Every `classicalPoint x a ha` lies in `rationalPoints k K`. -/
theorem classicalPoint_mem_rationalPoints {k : ℕ} [CompleteSpace K]
    (x : spa (powerBoundedSubring K)) (a : Fin k → K) (ha : ∀ i, IsPowerBounded (a i)) :
    classicalPoint x a ha ∈ rationalPoints k K := by
  rw [classicalPoint_eq_normClassicalPoint]
  exact Set.mem_range_self _

/-- Every `x : Spa (K, K°)` sweeps out the same locus `rationalPoints k K`. -/
theorem range_classicalPoint_eq_rationalPoints {k : ℕ} [CompleteSpace K]
    (x : spa (powerBoundedSubring K)) :
    Set.range (fun a : {a : Fin k → K // ∀ i, IsPowerBounded (a i)} ↦
        classicalPoint x a.val a.property) = rationalPoints k K := by
  ext v
  simp only [rationalPoints, Set.mem_range, Subtype.exists, classicalPoint_eq_normClassicalPoint]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨_, h⟩, fun ⟨a, h⟩ ↦
    ⟨fun i ↦ (a i : K), fun i ↦ mem_powerBoundedSubring.mp (a i).property, h⟩⟩

end NormedField

section DimensionZero

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- **In dimension `0`, every point of `closedPolydisc 0 K` is the unique classical point.** -/
theorem eq_classicalPoint_zero (x : spa (powerBoundedSubring K)) (v : closedPolydisc 0 K) :
    v = classicalPoint x Fin.elim0 (fun i ↦ i.elim0) := by
  let e := weightedRestrictedSubringFinZeroEquiv (fun _ : Fin 0 ↦ ({1} : Set K))
  have he : ∀ a : K, e.symm a = weightedC _ isWeightFamily_one_weight a := fun a ↦
    Subtype.ext (by simp [e])
  refine Subtype.ext (ext' fun f g ↦ ?_)
  rw [← e.symm_apply_apply f, ← e.symm_apply_apply g, he, he,
    closedPolydisc_vle_weightedC_iff, classicalPoint_vle, evalAtHom_weightedC,
    evalAtHom_weightedC, vle_iff_norm_le_of_mem_spa x.property]

/-- In dimension `0`, `closedPolydisc 0 K` has at most one point. -/
instance subsingleton_closedPolydisc_zero : Subsingleton (closedPolydisc 0 K) where
  allEq v w := by
    let x : spa (powerBoundedSubring K) := ⟨_, comap_weightedC_mem_spa v⟩
    rw [eq_classicalPoint_zero x v, eq_classicalPoint_zero x w]

/-- **In dimension `0`, the classical points exhaust `closedPolydisc 0 K`.** -/
theorem range_classicalPoint_zero_eq_univ (x : spa (powerBoundedSubring K)) :
    Set.range (fun a : {a : Fin 0 → K // ∀ i, IsPowerBounded (a i)} ↦
      classicalPoint x a.val a.property) = Set.univ := by
  ext v
  simp only [Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, (eq_classicalPoint_zero x v).symm⟩

end DimensionZero

end TauCeti.ValuationSpectrum
