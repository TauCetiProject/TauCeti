/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.AlgebraicGeometry.Stack.Substack.ReducedInduced
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.AlgebraicGeometry.Stack.Substack.SmoothLocalProperty
import TauCeti.AlgebraicGeometry.Stack.Substack.Subscheme

/-!
# Examples of reduced induced substacks

* The reduction of the stack of `Spec R[ε]`, for a reduced ring `R`, is given by the closed
  subscheme `Spec R` where `ε = 0`.
* Let `K` be a field. Of the closed substacks `V(tⁿ)` of the affine line `Spec K[t]`, for `n ≠ 0`,
  which all have the origin as their only point, only `V(t)` is reduced, and it is the reduced
  induced substack on the support of each of them.
* The factorization property of substacks for morphisms from reduced stacks fails for stacks which
  are not reduced: the morphism `Spec K[ε] ⟶ Spec K[t]`, `t ↦ ε`, has image in the origin and does
  not factor through `V(t)`.
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.ReducedInducedExample

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Substack TauCeti.AlgebraicGeometry.StackInGroupoids
open TauCeti.AlgebraicGeometry.SchPseudofunctor

universe u

/-- The closed immersion `Spec R ⟶ Spec R[ε]` over `ε ↦ 0`. -/
noncomputable abbrev dualNumberZeroSection (R : Type u) [CommRing R] :
    Spec (.of R) ⟶ Spec (.of (DualNumber R)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R : DualNumber R →+* R))

/-- For a reduced ring `R`, the reduction of the stack of `Spec R[ε]` is given by the closed
subscheme `Spec R`. -/
theorem reduction_ofScheme_dualNumber (R : Type u) [CommRing R] [_root_.IsReduced R] :
    reduction (ofScheme (Spec (.of (DualNumber R)))) =
      ofMono (dualNumberZeroSection R) := by
  let i := dualNumberZeroSection R
  have h := eq_reducedInduced ((isClosed_ofMono_iff i).2 inferInstance).isLocallyClosed
    ((hasSmoothLocalProperty_toStack_ofMono_iff i).2 ((affine_isReduced_iff _).2 inferInstance))
  have hs : (ofMono i).support = Set.univ := by
    refine (schemeEquivPointSet _).surjective.preimage_injective ?_
    rw [preimage_support_ofMono, Set.preimage_univ, Set.range_eq_univ.2 i.surjective]
  rw [hs, ← reduction_def] at h
  exact h.symm

section AffineLine

open Polynomial

variable (K : Type u) [Field K]

/-- The inclusion `Spec K[t]/(tⁿ) ⟶ Spec K[t]`. -/
noncomputable abbrev originInclusion (n : ℕ) :
    Spec (.of (K[X] ⧸ Ideal.span {(X : K[X]) ^ n})) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ n})))

/-- The inclusion `Spec K[t]/(tⁿ) ⟶ Spec K[t]` is a closed immersion. Mathlib's instance
`IsClosedImmersion.spec_of_quotient_mk` is about ideals of a bundled ring and does not apply to
ideals of `K[X]`. -/
instance isClosedImmersion_originInclusion (n : ℕ) : IsClosedImmersion (originInclusion K n) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- A point of `Spec K[t]` is in the image of `Spec K[t]/(tⁿ)` exactly when `tⁿ` is in the
corresponding prime ideal. -/
theorem mem_range_originInclusion_iff (n : ℕ) (p : Spec (.of K[X])) :
    p ∈ Set.range (originInclusion K n) ↔ (X : K[X]) ^ n ∈ p.asIdeal := by
  refine (Set.ext_iff.1 (range_comap_of_surjective _ (Ideal.Quotient.mk (Ideal.span
    {(X : K[X]) ^ n})) Ideal.Quotient.mk_surjective) p).trans ?_
  rw [Ideal.mk_ker, PrimeSpectrum.zeroLocus_span]
  exact Set.singleton_subset_iff

/-- For `n ≠ 0`, the points of the closed substack `V(tⁿ)` of the affine line are those of
`V(t)`. -/
theorem support_ofMono_originInclusion {n : ℕ} (hn : n ≠ 0) :
    (ofMono (originInclusion K n)).support = (ofMono (originInclusion K 1)).support := by
  refine (schemeEquivPointSet _).surjective.preimage_injective ?_
  rw [preimage_support_ofMono, preimage_support_ofMono]
  ext p
  rw [mem_range_originInclusion_iff, mem_range_originInclusion_iff, pow_one]
  exact p.isPrime.pow_mem_iff_mem n (Nat.pos_of_ne_zero hn)

/-- The closed substack `V(tⁿ)` of the affine line is reduced exactly when `n ≤ 1`. -/
theorem isReducedStack_ofMono_originInclusion_iff (n : ℕ) :
    IsReducedStack (ofMono (originInclusion K n)).toStack.toSchPseudofunctor ↔ n ≤ 1 := by
  refine (hasSmoothLocalProperty_toStack_ofMono_iff _).trans ((affine_isReduced_iff _).trans ?_)
  have h : _root_.IsReduced (K[X] ⧸ Ideal.span {(X : K[X]) ^ n}) ↔ IsRadical ((X : K[X]) ^ n) :=
    (Ideal.isRadical_iff_quotient_reduced _).symm.trans isRadical_iff_span_singleton.symm
  refine h.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (X : K[X]) ^ n ∣ X ^ 1 := (pow_one (X : K[X])).symm ▸ h n X dvd_rfl
    exact (pow_dvd_pow_iff X_ne_zero not_isUnit_X).1 h1
  · obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h
    · exact (pow_zero (X : K[X])).symm ▸ isUnit_one.squarefree.isRadical
    · exact (pow_one (X : K[X])).symm ▸ prime_X.isRadical

/-- For `n ≠ 0`, the reduced induced substack on the points of `V(tⁿ)` is `V(t)`. -/
theorem reducedInduced_support_ofMono_originInclusion {n : ℕ} (hn : n ≠ 0) :
    reducedInduced (ofMono (originInclusion K n)).support = ofMono (originInclusion K 1) := by
  rw [support_ofMono_originInclusion K hn]
  exact (eq_reducedInduced ((isClosed_ofMono_iff _).2 inferInstance).isLocallyClosed
    ((isReducedStack_ofMono_originInclusion_iff K 1).2 le_rfl)).symm

/-- The morphism `Spec K[ε] ⟶ Spec K[t]` given by `t ↦ ε`. -/
noncomputable abbrev dualNumberToLine : Spec (.of (DualNumber K)) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom
    (aeval (DualNumber.eps : DualNumber K) : K[X] →ₐ[K] DualNumber K).toRingHom)

/-- The morphism of stacks given by `t ↦ ε`. -/
noncomputable def dualNumberToLineHom :
    (ofScheme (Spec (.of (DualNumber K)))).Hom (ofScheme (Spec (.of K[X]))) :=
  ofSheafMap (Scheme.fppfTopology.yoneda.map (dualNumberToLine K))

/-- The image of the morphism of stacks `Spec K[ε] ⟶ Spec K[t]`, `t ↦ ε`, is contained in the
support of the closed substack `V(t)`. -/
theorem range_pointSetMap_dualNumberToLineHom_subset :
    Set.range (pointSetMap (dualNumberToLineHom K)) ⊆ (ofMono (originInclusion K 1)).support := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨v, rfl⟩ := (schemeEquivPointSet _).surjective p
  have hv : dualNumberToLine K v ∈ Set.range (originInclusion K 1) := by
    rw [mem_range_originInclusion_iff, pow_one, Spec.map_apply]
    refine Ideal.mem_comap.2 ?_
    simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    -- `t` maps to the nilpotent element `ε`, which lies in every prime ideal.
    exact v.isPrime.mem_of_pow_mem 2 (by rw [pow_two, DualNumber.eps_mul_eps]; exact zero_mem _)
  rw [← preimage_support_ofMono, Set.mem_preimage] at hv
  rwa [pointSetMap_schemeEquivPointSet, dualNumberToLineHom, pointSetOfHom_ofSheafMap_yoneda_map]

/-- **Reducedness is needed for factorization**: the morphism of stacks `Spec K[ε] ⟶ Spec K[t]`,
`t ↦ ε`, does not factor through the closed substack `V(t)`, although its image is contained in the
support of `V(t)` (`range_pointSetMap_dualNumberToLineHom_subset`). -/
theorem not_exists_comp_ι_iso_dualNumberToLineHom :
    ¬ ∃ g : (ofScheme (Spec (.of (DualNumber K)))).toSchPseudofunctor ⟶
        (ofMono (originInclusion K 1)).toStack.toSchPseudofunctor,
      Nonempty (g ≫ (ofMono (originInclusion K 1)).ι ≅ (dualNumberToLineHom K :
        (ofScheme (Spec (.of (DualNumber K)))).toSchPseudofunctor ⟶ _)) := by
  intro h
  have h1 := (exists_comp_ι_iso_iff (Y := ofScheme _) (f := dualNumberToLineHom K) _).1 h
    ((ofScheme.objEquiv _ _).symm (𝟙 _))
  obtain ⟨k, hk⟩ := (ofMono_prop_iff _ _).1 h1
  replace hk : k ≫ originInclusion K 1 = dualNumberToLine K := by
    simpa [dualNumberToLineHom] using hk
  obtain ⟨φ, rfl⟩ := Spec.map_surjective k
  rw [← Spec.map_comp] at hk
  -- So `K[t] ⟶ K[ε]` factors through `K[t] ⧸ (t)`, and `ε = 0`.
  have h2 := congrArg (fun ψ ↦ ψ.hom (X : K[X])) (Spec.map_injective hk)
  have h3 : (Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ 1})) X = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (by rw [pow_one]))
  have h4 : (0 : DualNumber K) = DualNumber.eps := by
    simpa [h3] using h2
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h4).symm

end AffineLine

end TauCeti.ReducedInducedExample
