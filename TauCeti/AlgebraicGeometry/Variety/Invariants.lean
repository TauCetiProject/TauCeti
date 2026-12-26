/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
public import TauCeti.AlgebraicGeometry.Variety.SmoothProjective

/-!
# Plurigenera and Hodge numbers of type `(p, 0)`

Let `X` be a scheme smooth over a field `k`, with sheaf of differential `p`-forms
`Ωᵖ_{X/k} = ⋀ᵖ Ω_{X/k}` (`TauCeti.AlgebraicGeometry.differentialForms`). This file defines the
numerical invariants of `X` that are read off from global differential forms:

* the *canonical sheaf* `ω_X = det Ω_{X/k}`, the determinant of the finite locally free sheaf of
  relative differentials; on a scheme smooth of relative dimension `n` it is the sheaf of top
  forms `Ωⁿ_{X/k}` (`TauCeti.AlgebraicGeometry.differentialFormsIsoDet`);
* the *plurigenera* `P_m(X) = h⁰(X, ω_X^{⊗m})` for `m ≥ 0`, with `ω_X^{⊗0} = 𝒪_X`, and the
  *geometric genus* `p_g(X) = P_1(X)`;
* the *Hodge numbers of type `(p, 0)`*, `h^{p,0}(X) = h⁰(X, Ωᵖ_{X/k})`, defined on every scheme
  over `k`;
* the *irregularity* `q(X) = h¹(X, 𝒪_X)`.

All dimensions are over `k` of the cohomology `TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology`.
On a scheme proper over `k` these cohomology groups are finite dimensional (instances
`finiteDimensional_cohomology_differentialForms` and
`finiteDimensional_cohomology_tensorPow_canonicalSheaf`), so each `finrank` is the honest
dimension. In positive characteristic `h^{1,0}` and `q` are different invariants in general; on a
smooth proper curve they agree (`AlgebraicGeometry.Scheme.hodgeNumberZero_one_eq_irregularity`).

The basic computations are:

* `P_0 = 1` and `h^{0,0} = 1` on a universally closed, geometrically integral scheme, since its
  global functions are the constants (`plurigenus_zero`, `hodgeNumberZero_zero`);
* `h^{1,0} = h⁰(Ω_{X/k})` (`hodgeNumberZero_one`);
* on a scheme smooth of relative dimension `n`, `h^{p,0} = 0` for `p > n`
  (`hodgeNumberZero_eq_zero_of_lt`) and `h^{n,0} = p_g` (`hodgeNumberZero_eq_geometricGenus`);
* every invariant is unchanged under isomorphisms over `k` (`plurigenus_eq_of_isIso`,
  `hodgeNumberZero_eq_of_isIso`, `irregularity_eq_of_isIso`) and under extension of the base field
  `k ⊆ K`, for `X` quasi-compact and quasi-separated (`plurigenus_eq_of_isPullback`,
  `hodgeNumberZero_eq_of_isPullback`, `irregularity_eq_of_isPullback`), by flat base change of
  cohomology.

Classically, these invariants are birational invariants of smooth projective varieties, and the
positive plurigenera vanish on separably uniruled ones; neither fact is proved in this file.

## Main declarations

* `AlgebraicGeometry.Scheme.canonicalSheaf k X`: the canonical sheaf `ω_X = det Ω_{X/k}`;
* `AlgebraicGeometry.Scheme.plurigenus k X m`: the plurigenus `P_m(X)`;
* `AlgebraicGeometry.Scheme.geometricGenus k X`: the geometric genus `p_g(X)`;
* `AlgebraicGeometry.Scheme.hodgeNumberZero k X p`: the Hodge number `h^{p,0}(X)`;
* `AlgebraicGeometry.Scheme.irregularity k X`: the irregularity `q(X) = h¹(X, 𝒪_X)`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.8 (the canonical sheaf,
  the geometric genus and the plurigenera, before Theorem II.8.19, and the Hodge numbers
  `h⁰(Ωᵖ)` of Exercise II.8.8) and Remark III.7.12.3 (the irregularity).
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-! ### Definitions -/

/-- The **canonical sheaf** `ω_X = det Ω_{X/k}` of a scheme `X` smooth over a field `k`: the
determinant of the finite locally free sheaf of relative differentials. On a scheme smooth of
relative dimension `n` it is the sheaf of top-degree forms `Ωⁿ_{X/k}`
(`TauCeti.AlgebraicGeometry.differentialFormsIsoDet`). -/
def _root_.AlgebraicGeometry.Scheme.canonicalSheaf [Smooth (X ↘ Spec (.of k))] :
    InvertibleSheaf X :=
  FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)

/-- The canonical sheaf is the determinant of the sheaf of relative differentials. -/
lemma _root_.AlgebraicGeometry.Scheme.canonicalSheaf_def [Smooth (X ↘ Spec (.of k))] :
    X.canonicalSheaf k =
      FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X) :=
  (rfl)

/-- The **`m`-th plurigenus** `P_m(X) = dim_k H⁰(X, ω_X^{⊗m})` of a scheme `X` smooth over a field
`k`, where the tensor power is taken in `X.Modules`, with `ω_X^{⊗0} = 𝒪_X`. -/
def _root_.AlgebraicGeometry.Scheme.plurigenus [Smooth (X ↘ Spec (.of k))] (m : ℕ) : ℕ :=
  finrank k (Cohomology (TauCeti.tensorPow (X.canonicalSheaf k).obj m) 0)

/-- The plurigenus `P_m(X)` is the dimension of `H⁰(X, ω_X^{⊗m})`. -/
lemma _root_.AlgebraicGeometry.Scheme.plurigenus_def [Smooth (X ↘ Spec (.of k))] (m : ℕ) :
    X.plurigenus k m = finrank k (Cohomology (TauCeti.tensorPow (X.canonicalSheaf k).obj m) 0) :=
  (rfl)

/-- The **geometric genus** `p_g(X) = P_1(X)` of a scheme `X` smooth over a field `k`: the
dimension of the space of global sections of the canonical sheaf (`plurigenus_one`). -/
def _root_.AlgebraicGeometry.Scheme.geometricGenus [Smooth (X ↘ Spec (.of k))] : ℕ :=
  X.plurigenus k 1

/-- The geometric genus is the first plurigenus. -/
lemma _root_.AlgebraicGeometry.Scheme.geometricGenus_def [Smooth (X ↘ Spec (.of k))] :
    X.geometricGenus k = X.plurigenus k 1 :=
  (rfl)

/-- The **Hodge number** `h^{p,0}(X) = dim_k H⁰(X, Ωᵖ_{X/k})` of a scheme `X` over a field `k`:
the dimension of the space of global differential `p`-forms. -/
def _root_.AlgebraicGeometry.Scheme.hodgeNumberZero (p : ℕ) : ℕ :=
  finrank k (Cohomology (differentialForms k (X ↘ Spec (.of k)) p) 0)

/-- The Hodge number `h^{p,0}(X)` is the dimension of `H⁰(X, Ωᵖ_{X/k})`. -/
lemma _root_.AlgebraicGeometry.Scheme.hodgeNumberZero_def (p : ℕ) :
    X.hodgeNumberZero k p = finrank k (Cohomology (differentialForms k (X ↘ Spec (.of k)) p) 0) :=
  (rfl)

/-- The **irregularity** `q(X) = dim_k H¹(X, 𝒪_X)` of a scheme `X` over a field `k`. For a smooth
projective surface it is the invariant `q` of the classification of surfaces; in positive
characteristic it may differ from the Hodge number `h^{1,0}(X)`. -/
def _root_.AlgebraicGeometry.Scheme.irregularity : ℕ :=
  finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1)

/-- The irregularity `q(X)` is the dimension of `H¹(X, 𝒪_X)`. -/
lemma _root_.AlgebraicGeometry.Scheme.irregularity_def :
    X.irregularity k = finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
  (rfl)

/-- The irregularity is the genus `dim_k H¹(X, 𝒪_X)` of `AlgebraicGeometry.Scheme.genus`, which is
defined when this space is finite dimensional; on a curve the two agree with the arithmetic
genus. -/
theorem _root_.AlgebraicGeometry.Scheme.irregularity_eq_genus
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1)] :
    X.irregularity k = X.genus k :=
  (Scheme.genus_def k X).symm

/-! ### Finiteness -/

/-- On a scheme smooth and proper over a field, the cohomology of the sheaf of differential
`p`-forms is finite dimensional in every degree. -/
instance finiteDimensional_cohomology_differentialForms [IsProper (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (p i : ℕ) :
    FiniteDimensional k (Cohomology (differentialForms k (X ↘ Spec (.of k)) p) i) := by
  rw [← FiniteLocallyFreeSheaf.differentialForms_obj]
  exact finite_cohomology_of_isProper k _ i

/-- On a scheme smooth and proper over a field, the cohomology of every tensor power of the
canonical sheaf is finite dimensional in every degree. -/
instance finiteDimensional_cohomology_tensorPow_canonicalSheaf [IsProper (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (m i : ℕ) :
    FiniteDimensional k (Cohomology (TauCeti.tensorPow (X.canonicalSheaf k).obj m) i) :=
  -- The tensor power formed in `X.Modules` is the underlying sheaf of `objTensorPow`.
  finite_cohomology_of_isProper k ((X.canonicalSheaf k).objTensorPow m).obj i

/-- On a scheme smooth and proper over a field, the `m`-th plurigenus is positive exactly when
`H⁰(X, ω_X^{⊗m})` is nonzero, that is, when there is a nonzero `m`-canonical form. -/
theorem _root_.AlgebraicGeometry.Scheme.plurigenus_pos_iff [IsProper (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (m : ℕ) :
    0 < X.plurigenus k m ↔
      Nontrivial (Cohomology (TauCeti.tensorPow (X.canonicalSheaf k).obj m) 0) :=
  Module.finrank_pos_iff

/-! ### Low degrees -/

variable [Smooth (X ↘ Spec (.of k))]

omit [Smooth (X ↘ Spec (.of k))] in
/-- **`h^{0,0} = 1`.** On a universally closed, geometrically integral scheme over `k` the global
`0`-forms are the constants. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.hodgeNumberZero_zero [UniversallyClosed (X ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] : X.hodgeNumberZero k 0 = 1 := by
  rw [Scheme.hodgeNumberZero_def,
    finrank_cohomology_congr k ((differentialFormsZeroIso k _).trans
      (InvertibleSheaf.trivialObjIsoUnit X).symm) 0]
  exact finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral k

omit [Smooth (X ↘ Spec (.of k))] in
/-- **`h^{1,0} = h⁰(Ω_{X/k})`**: the global `1`-forms are the global sections of the sheaf of
relative differentials. -/
theorem _root_.AlgebraicGeometry.Scheme.hodgeNumberZero_one :
    X.hodgeNumberZero k 1 = finrank k (Cohomology (X.relativeDifferentials k) 0) := by
  rw [Scheme.hodgeNumberZero_def, finrank_cohomology_congr k (differentialFormsOneIso k X) 0]

/-- **`P_0 = 1`.** On a universally closed, geometrically integral scheme smooth over `k`, the
`0`-canonical forms are the constants. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.plurigenus_zero [UniversallyClosed (X ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))] : X.plurigenus k 0 = 1 := by
  -- The zeroth tensor power is the monoidal unit `𝒪_X` of `X.Modules`.
  rw [Scheme.plurigenus_def, TauCeti.tensorPow_zero,
    ← finrank_cohomology_congr k (InvertibleSheaf.trivialObjIsoUnit X) 0]
  exact finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral k

/-- The first plurigenus is the dimension of the space of global sections of the canonical
sheaf. -/
theorem _root_.AlgebraicGeometry.Scheme.plurigenus_one :
    X.plurigenus k 1 = finrank k (Cohomology (X.canonicalSheaf k).obj 0) := by
  -- The first tensor power is `ω_X ⊗ 𝒪_X`, identified with `ω_X` by the right unitor.
  rw [Scheme.plurigenus_def, finrank_cohomology_congr k (ρ_ (X.canonicalSheaf k).obj) 0]

omit [Smooth (X ↘ Spec (.of k))] in
/-- On a scheme smooth of relative dimension `n` over `k`, there are no nonzero global `p`-forms
for `p > n`: `h^{p,0} = 0`. -/
theorem _root_.AlgebraicGeometry.Scheme.hodgeNumberZero_eq_zero_of_lt {n p : ℕ}
    [SmoothOfRelativeDimension n (X ↘ Spec (.of k))] (hp : n < p) : X.hodgeNumberZero k p = 0 :=
  have := subsingleton_cohomology_of_isZero (isZero_differentialForms k X hp) 0
  Module.finrank_zero_of_subsingleton

omit [Smooth (X ↘ Spec (.of k))] in
/-- **`h^{n,0} = p_g`.** On a scheme smooth of relative dimension `n` over `k`, the global
`n`-forms are the global sections of the canonical sheaf, since `Ωⁿ_{X/k} ≅ det Ω_{X/k}`. -/
theorem _root_.AlgebraicGeometry.Scheme.hodgeNumberZero_eq_geometricGenus (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of k))] :
    haveI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
    X.hodgeNumberZero k n = X.geometricGenus k := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of k))
  rw [Scheme.geometricGenus_def, Scheme.plurigenus_one, Scheme.hodgeNumberZero_def,
    finrank_cohomology_congr k (differentialFormsIsoDet k X n) 0, Scheme.canonicalSheaf_def]

/-! ### Invariance under isomorphisms -/

omit [Smooth (X ↘ Spec (.of k))] in
/-- **The Hodge numbers `h^{p,0}` are invariant under isomorphisms over `k`**: an isomorphism
`f : X ⟶ Y` identifies `f^* Ωᵖ_{Y/k}` with `Ωᵖ_{X/k}`, and pullback along an isomorphism
preserves cohomology. -/
theorem _root_.AlgebraicGeometry.Scheme.hodgeNumberZero_eq_of_isIso {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (f : X ⟶ Y) [IsIso f] [f.IsOver (Spec (.of k))] (p : ℕ) :
    X.hodgeNumberZero k p = Y.hodgeNumberZero k p := by
  rw [Scheme.hodgeNumberZero_def, Scheme.hodgeNumberZero_def,
    ← finrank_cohomology_congr k (asIso (differentialFormsPullbackHom k f p)) 0,
    f.finrank_cohomology_pullback_of_isIso k]

/-- **The plurigenera are invariant under isomorphisms over `k`**: an isomorphism `f : X ⟶ Y`
identifies `f^* ω_Y` with `ω_X` through its cotangent map, hence `f^* ω_Y^{⊗m}` with
`ω_X^{⊗m}`. -/
theorem _root_.AlgebraicGeometry.Scheme.plurigenus_eq_of_isIso {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [Smooth (Y ↘ Spec (.of k))] (f : X ⟶ Y) [IsIso f]
    [f.IsOver (Spec (.of k))] (m : ℕ) : X.plurigenus k m = Y.plurigenus k m := by
  rw [Scheme.plurigenus_def, Scheme.plurigenus_def, Scheme.canonicalSheaf_def,
    Scheme.canonicalSheaf_def, ← finrank_cohomology_congr k
      (pullbackTensorPowIsoOfIso f (pullbackDetRelativeDifferentialsIso k f) m) 0,
    f.finrank_cohomology_pullback_of_isIso k]

omit [Smooth (X ↘ Spec (.of k))] in
/-- The irregularity is invariant under isomorphisms over `k`. -/
theorem _root_.AlgebraicGeometry.Scheme.irregularity_eq_of_isIso {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (f : X ⟶ Y) [IsIso f] [f.IsOver (Spec (.of k))] :
    X.irregularity k = Y.irregularity k :=
  f.finrank_cohomology_trivial_of_isIso k 1

/-! ### Invariance under extension of the base field -/

section BaseChange

variable {k} {K : Type u} [Field K] [Algebra k K] {X} {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
  {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include H in
omit [Smooth (X ↘ Spec (.of k))] in
/-- **The Hodge numbers `h^{p,0}` do not change under extension of the base field**: for
`Y = X ×_k K` with `X` quasi-compact and quasi-separated, for instance proper over `k`,
`h^{p,0}(Y) = h^{p,0}(X)`, since differential forms commute with base change and the dimension of
cohomology is preserved by flat base change. -/
theorem hodgeNumberZero_eq_of_isPullback [CompactSpace X] [QuasiSeparatedSpace X] (p : ℕ) :
    Y.hodgeNumberZero K p = X.hodgeNumberZero k p := by
  rw [Scheme.hodgeNumberZero_def, Scheme.hodgeNumberZero_def,
    ← finrank_cohomology_congr K (differentialFormsBaseChangeIso H p) 0,
    finrank_cohomology_pullback_eq_of_isPullback H]

include H in
/-- **The plurigenera do not change under extension of the base field**: for `Y = X ×_k K` with
`X` smooth, quasi-compact and quasi-separated over `k`, `P_m(Y) = P_m(X)`, since the canonical
sheaf commutes with base change. -/
theorem plurigenus_eq_of_isPullback [Smooth (Y ↘ Spec (.of K))] [CompactSpace X]
    [QuasiSeparatedSpace X] (m : ℕ) : Y.plurigenus K m = X.plurigenus k m := by
  rw [Scheme.plurigenus_def, Scheme.plurigenus_def, Scheme.canonicalSheaf_def,
    Scheme.canonicalSheaf_def, ← finrank_cohomology_congr K
      (pullbackTensorPowIsoOfIso g (detRelativeDifferentialsBaseChangeIso H) m) 0]
  -- The tensor power formed in `X.Modules` is the underlying sheaf of `objTensorPow`, which is
  -- quasi-coherent.
  exact finrank_cohomology_pullback_eq_of_isPullback H
    (((FiniteLocallyFreeSheaf.relativeDifferentials k X).det.objTensorPow m).obj) 0

include H in
omit [Smooth (X ↘ Spec (.of k))] in
/-- The irregularity does not change under extension of the base field, for `X` quasi-compact and
quasi-separated over `k`. -/
theorem irregularity_eq_of_isPullback [CompactSpace X] [QuasiSeparatedSpace X] :
    Y.irregularity K = X.irregularity k :=
  finrank_cohomology_trivial_eq_of_isPullback H 1

end BaseChange

end

end TauCeti.AlgebraicGeometry
