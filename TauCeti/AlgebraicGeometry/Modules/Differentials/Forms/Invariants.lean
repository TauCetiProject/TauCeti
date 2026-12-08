/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic

/-!
# Hodge numbers of type (p, 0) and plurigenera

The Hodge number of type `(p, 0)` is the dimension of global relative `p`-forms. The
`m`-th plurigenus of a smooth scheme of pure relative dimension is the dimension of global
sections of the `m`-th tensor power of its canonical line bundle. Both are finite-dimensional
cohomology ranks on smooth proper schemes. We compare them in top degree, identify their
degree-zero values on geometrically integral proper schemes, and show that they are invariant
under isomorphisms over the base field and extension of that field.

## References

* R. Hartshorne, *Algebraic Geometry*, Section II.8.
-/

public section

open CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

open Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- The Hodge number of type `(p, 0)` is `dimₖ H⁰(X, Ωᵖ_{X/k})`. -/
noncomputable def hodgeNumberZero (p : ℕ) : ℕ :=
  Module.finrank k (Cohomology (differentialForms k (X ↘ Spec (.of k)) p) 0)

/-- The Hodge number of type `(p, 0)` is the cohomology rank of the sheaf of `p`-forms. -/
lemma hodgeNumberZero_def (p : ℕ) :
    X.hodgeNumberZero k p =
      Module.finrank k (Cohomology (differentialForms k (X ↘ Spec (.of k)) p) 0) := (rfl)

/-- The `m`-th plurigenus of a scheme smooth of relative dimension `n` over `k` is
`dimₖ H⁰(X, ω_{X/k}^{⊗m})`. -/
noncomputable def plurigenus (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    (m : ℕ) : ℕ :=
  Module.finrank k (Cohomology (TauCeti.tensorPow (X.canonicalBundle k n).obj m) 0)

/-- The `m`-th plurigenus is the degree-zero cohomology rank of the `m`-th canonical power. -/
lemma plurigenus_def (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))] (m : ℕ) :
    X.plurigenus k n m =
      Module.finrank k (Cohomology (TauCeti.tensorPow (X.canonicalBundle k n).obj m) 0) := (rfl)

/-- The geometric genus of a smooth surface is its first plurigenus. -/
noncomputable abbrev geometricGenus [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] : ℕ :=
  X.plurigenus k 2 1

/-- All cohomology groups of the sheaf of relative `p`-forms on a smooth proper scheme over a
field are finite-dimensional. -/
theorem finiteDimensional_cohomology_differentialForms [Smooth (X ↘ Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (p q : ℕ) :
    FiniteDimensional k (Cohomology (differentialForms k (X ↘ Spec (.of k)) p) q) := by
  rw [← FiniteLocallyFreeSheaf.differentialForms_obj]
  exact finite_cohomology_of_isProper k _ q

/-- All cohomology groups of a tensor power of the canonical line bundle on a smooth proper
scheme over a field are finite-dimensional. -/
theorem finiteDimensional_cohomology_tensorPow_canonicalBundle (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (m q : ℕ) :
    FiniteDimensional k (Cohomology (TauCeti.tensorPow (X.canonicalBundle k n).obj m) q) :=
  finite_cohomology_of_isProper k _ q

/-- On a universally closed geometrically integral scheme, the Hodge number of type `(0, 0)`
is one. -/
@[simp]
theorem hodgeNumberZero_zero [UniversallyClosed (X ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] : X.hodgeNumberZero k 0 = 1 := by
  rw [hodgeNumberZero_def, finrank_cohomology_congr k
    (differentialFormsZeroIso k _ ≪≫ (InvertibleSheaf.trivialObjIsoUnit X).symm) 0]
  exact finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral k

/-- The Hodge number of type `(1, 0)` is the dimension of global relative differentials. -/
theorem hodgeNumberZero_one : X.hodgeNumberZero k 1 =
    Module.finrank k (Cohomology (X.relativeDifferentials k) 0) := by
  rw [hodgeNumberZero_def, finrank_cohomology_congr k (differentialFormsOneIso k X) 0]

/-- There are no nonzero global relative `p`-forms above the relative dimension. -/
theorem hodgeNumberZero_eq_zero_of_lt {n p : ℕ}
    [SmoothOfRelativeDimension n (X ↘ Spec (.of k))] (hp : n < p) :
    X.hodgeNumberZero k p = 0 := by
  have := subsingleton_cohomology_of_isZero (isZero_differentialForms k X hp) 0
  rw [hodgeNumberZero_def]
  exact Module.finrank_zero_of_subsingleton

/-- The zeroth plurigenus of a smooth, universally closed and geometrically integral scheme
is one. -/
@[simp]
theorem plurigenus_zero (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [UniversallyClosed (X ↘ Spec (.of k))] [GeometricallyIntegral (X ↘ Spec (.of k))] :
    X.plurigenus k n 0 = 1 := by
  rw [plurigenus_def, TauCeti.tensorPow_zero,
    ← finrank_cohomology_congr k (InvertibleSheaf.trivialObjIsoUnit X) 0]
  exact finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral k

/-- The first plurigenus is the Hodge number of type `(n, 0)` in relative dimension `n`. -/
@[simp]
theorem plurigenus_one (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))] :
    X.plurigenus k n 1 = X.hodgeNumberZero k n := by
  rw [plurigenus_def, TauCeti.tensorPow_succ, TauCeti.tensorPow_zero,
    finrank_cohomology_congr k (ρ_ (X.canonicalBundle k n).obj) 0,
    canonicalBundle_obj, hodgeNumberZero_def]

/-- On a smooth proper scheme over a field, the `m`-th plurigenus vanishes exactly when every
global section of the `m`-th canonical power is zero. -/
theorem plurigenus_eq_zero_iff (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (m : ℕ) :
    X.plurigenus k n m = 0 ↔
      Subsingleton (Cohomology (TauCeti.tensorPow (X.canonicalBundle k n).obj m) 0) := by
  have := X.finiteDimensional_cohomology_tensorPow_canonicalBundle k n m 0
  rw [plurigenus_def, Module.finrank_zero_iff]

section BaseChange

variable {k X} {K : Type u} [Field K] [Algebra k K] {Y : Scheme.{u}}
  [Y.Over (Spec (.of K))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include H

/-- The Hodge numbers of type `(p, 0)` are invariant under extension of the base field on a
quasi-compact quasi-separated scheme whose sheaf of `p`-forms is quasi-coherent. -/
theorem hodgeNumberZero_eq_of_isPullback [CompactSpace X] [QuasiSeparatedSpace X] (p : ℕ)
    [(differentialForms k (X ↘ Spec (.of k)) p).IsQuasicoherent] :
    Y.hodgeNumberZero K p = X.hodgeNumberZero k p := by
  rw [hodgeNumberZero_def, hodgeNumberZero_def,
    ← finrank_cohomology_congr K (differentialFormsBaseChangeIso H p) 0,
    finrank_cohomology_pullback_eq_of_isPullback H]

/-- Plurigenera are invariant under extension of the base field on a quasi-compact
quasi-separated smooth scheme of pure relative dimension. -/
theorem plurigenus_eq_of_isPullback [CompactSpace X] [QuasiSeparatedSpace X]
    (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))] (m : ℕ) :
    haveI : SmoothOfRelativeDimension n (Y ↘ Spec (.of K)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @SmoothOfRelativeDimension n) H inferInstance
    Y.plurigenus K n m = X.plurigenus k n m := by
  have : SmoothOfRelativeDimension n (Y ↘ Spec (.of K)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @SmoothOfRelativeDimension n) H inferInstance
  let e := (Modules.pullback g).mapTensorPowIso (X.canonicalBundle k n).obj m ≪≫
    TauCeti.tensorPowMapIso ((Modules.pullback g).mapIso (eqToIso (X.canonicalBundle_obj k n)) ≪≫
      differentialFormsBaseChangeIso H n ≪≫ eqToIso (Y.canonicalBundle_obj K n).symm) m
  rw [plurigenus_def, plurigenus_def, ← finrank_cohomology_congr K e 0,
    finrank_cohomology_pullback_eq_of_isPullback H]

end BaseChange

section IsIso

variable {k X} {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  (f : Y ⟶ X) [IsIso f] [f.IsOver (Spec (.of k))]

include f

/-- An isomorphism over the base field preserves the Hodge numbers of type `(p, 0)`. -/
theorem hodgeNumberZero_eq_of_isIso (p : ℕ) : Y.hodgeNumberZero k p = X.hodgeNumberZero k p := by
  have H : IsPullback f (Y ↘ Spec (.of k)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact .of_horiz_isIso ⟨by simp⟩
  rw [hodgeNumberZero_def, hodgeNumberZero_def,
    ← finrank_cohomology_congr k (differentialFormsBaseChangeIso H p) 0,
    f.finrank_cohomology_pullback_of_isIso]

/-- An isomorphism over the base field preserves all plurigenera. -/
theorem plurigenus_eq_of_isIso (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of k))] (m : ℕ) :
    haveI : SmoothOfRelativeDimension n (Y ↘ Spec (.of k)) := by
      rw [← comp_over f (Spec (.of k)),
        MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n)]
      infer_instance
    Y.plurigenus k n m = X.plurigenus k n m := by
  have : SmoothOfRelativeDimension n (Y ↘ Spec (.of k)) := by
    rw [← comp_over f (Spec (.of k)),
      MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n)]
    infer_instance
  have H : IsPullback f (Y ↘ Spec (.of k)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact .of_horiz_isIso ⟨by simp⟩
  let e := (Modules.pullback f).mapTensorPowIso (X.canonicalBundle k n).obj m ≪≫
    TauCeti.tensorPowMapIso ((Modules.pullback f).mapIso (eqToIso (X.canonicalBundle_obj k n)) ≪≫
      differentialFormsBaseChangeIso H n ≪≫ eqToIso (Y.canonicalBundle_obj k n).symm) m
  rw [plurigenus_def, plurigenus_def, ← finrank_cohomology_congr k e 0,
    f.finrank_cohomology_pullback_of_isIso]

end IsIso

end AlgebraicGeometry.Scheme
