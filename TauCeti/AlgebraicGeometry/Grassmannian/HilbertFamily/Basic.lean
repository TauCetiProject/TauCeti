/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.HilbertFunction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Flat
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.FieldExtension

/-!
# Flat projective families from the Hilbert function locus

Over an affine test scheme, a point of the closed Hilbert function locus gives the projective
spectrum of the quotient by its homogeneous equations. The high-degree pieces are projective,
which makes that spectrum flat over the test scheme. The closed subscheme is compatible with
arbitrary extensions of the coefficient ring.
-/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial TensorProduct

namespace Module.Grassmannian

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {d k : ℕ} (N : G(k, A ⊗[R] homogeneousSubmodule σ R d; A))

/-- The equations of a Grassmannian point bundled as a homogeneous ideal. -/
noncomputable def polynomialHomogeneousIdeal : HomogeneousIdeal (homogeneousSubmodule σ A) :=
  ⟨N.polynomialIdeal, N.isHomogeneous_polynomialIdeal⟩

/-- On the Hilbert function locus, the graded pieces of the family's coordinate ring are
projective from the defining degree on. -/
theorem projective_polynomialHomogeneousIdeal_quotientGrading [Finite σ] {h : ℕ → ℕ}
    (N : G(h d, A ⊗[R] homogeneousSubmodule σ R d; A)) (hd : 0 < d)
    (hgrowth : ∀ n, d ≤ n → Nat.macaulayUpper n (h n) ≤ h (n + 1))
    (hN : schemeHilbertFunctionLocus σ R d h ≤ (toSchemeHom N).ker) {n : ℕ} (hn : d ≤ n) :
    Module.Projective A (N.polynomialHomogeneousIdeal.quotientGrading n) :=
  ((schemeHilbertFunctionLocus_le_ker_toSchemeHom_iff h N hd hgrowth).mp hN n hn).1

/-- On the Hilbert function locus, the bundled quotient grading has the prescribed rank. -/
theorem rankAtStalk_polynomialHomogeneousIdeal_quotientGrading [Finite σ] {h : ℕ → ℕ}
    (N : G(h d, A ⊗[R] homogeneousSubmodule σ R d; A)) (hd : 0 < d)
    (hgrowth : ∀ n, d ≤ n → Nat.macaulayUpper n (h n) ≤ h (n + 1))
    (hN : schemeHilbertFunctionLocus σ R d h ≤ (toSchemeHom N).ker) {n : ℕ} (hn : d ≤ n)
    (p : PrimeSpectrum A) :
    Module.rankAtStalk (N.polynomialHomogeneousIdeal.quotientGrading n) p = h n :=
  ((schemeHilbertFunctionLocus_le_ker_toSchemeHom_iff h N hd hgrowth).mp hN n hn).2 p

/-- On the Hilbert function locus the projective family cut out by a point's equations is flat. -/
theorem flat_proj_polynomialHomogeneousIdeal [Finite σ] {h : ℕ → ℕ}
    (N : G(h d, A ⊗[R] homogeneousSubmodule σ R d; A)) (hd : 0 < d)
    (hgrowth : ∀ n, d ≤ n → Nat.macaulayUpper n (h n) ≤ h (n + 1))
    (hN : schemeHilbertFunctionLocus σ R d h ≤ (toSchemeHom N).ker) :
    AlgebraicGeometry.Flat
      (N.polynomialHomogeneousIdeal.projι ≫ Proj.toSpecCoeff (homogeneousSubmodule σ A)) := by
  rw [HomogeneousIdeal.projι_toSpecCoeff]
  refine Proj.flat_toSpecCoeff_of_eventually_flat _ d fun n hn ↦ ?_
  have hproj := N.projective_polynomialHomogeneousIdeal_quotientGrading hd hgrowth hN hn
  exact @Module.Flat.of_projective A _ _ _ _ hproj

/-- The ideal sheaf cut out by the equations of a Grassmannian point commutes with every
extension of the ring of coefficients. -/
theorem comap_projectiveCoeffMap_ker_projι_polynomialHomogeneousIdeal
    (B : Type u) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    N.polynomialHomogeneousIdeal.projι.ker.comap (TauCeti.MvPolynomial.projectiveCoeffMap σ A B) =
      (N.map (IsScalarTower.toAlgHom R A B)).polynomialHomogeneousIdeal.projι.ker :=
  TauCeti.MvPolynomial.comap_projectiveCoeffMap_ker_projι σ A B _ _
    (N.polynomialIdeal_map (IsScalarTower.toAlgHom R A B))

end Module.Grassmannian
