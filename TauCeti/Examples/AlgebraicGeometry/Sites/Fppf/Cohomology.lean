/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology

/-!
# Examples: fppf cohomology in low degrees

* `H⁰_fppf(𝔸¹_k, 𝔾_a) = k[t]`, up to the universe lift of the coefficients;
* the empty scheme has no fppf cohomology in any degree;
* for a positive integer `n`, the kernel of the boundary map `𝔾_m(T) ⟶ H¹_fppf(T, μ_n)` of the
  Kummer sequence consists of the `n`-th powers, with no hypothesis on residue characteristics.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Opposite Polynomial

namespace TauCeti.AlgebraicGeometry.FppfCohomologyExamples

universe u

/-- **`H⁰_fppf(𝔸¹_k, 𝔾_a) = k[t]`.** -/
noncomputable def zeroGaPolynomialEquiv (k : Type u) [CommRing k] :
    fppfCohomology ((fppfSheafLift (Spec (.of k))).obj (Ga _))
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))) 0 ≃+ ULift.{u + 1} k[X] :=
  (fppfCohomology.zeroEquivFppfSheafLift _ _).trans
    (AddEquiv.ulift.trans ((gaObjSpecEquiv _ (.of k[X]) _).trans AddEquiv.ulift.symm))

/-- **The empty scheme has no fppf cohomology**, in degree zero or above. -/
example (S : Scheme.{u}) (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) (n : ℕ) :
    Subsingleton (fppfCohomology F (Over.mk (Scheme.emptyTo S)) n) :=
  have : IsEmpty (Over.mk (Scheme.emptyTo S)).left := inferInstanceAs (IsEmpty (∅ : Scheme.{u}))
  inferInstance

/-- **The Kummer boundary map.** For `n ≠ 0`, a class in `H⁰_fppf(T, 𝔾_m)` has zero image in
`H¹_fppf(T, μ_n)` exactly when it is in the image of the `n`-th power map. This includes `n`
divisible by a residue characteristic of `S`. -/
theorem exact_powHom_kummer_δ (S : Scheme.{u}) {n : ℕ} (hn : n ≠ 0) (T : Over S) :
    Function.Exact
      (fppfCohomology.map ((kummerSequence S fpqcTopology n).map (fppfSheafLift S)).g T 0)
      (fppfCohomology.δ (kummerSequence_map_fppfSheafLift_shortExact S hn) T (zero_add 1)) :=
  fppfCohomology.exact_map_δ _ T _

end TauCeti.AlgebraicGeometry.FppfCohomologyExamples
