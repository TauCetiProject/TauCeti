/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.Algebra.Homology.ModuleCat.Surjectivity
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.FiniteProjective
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Cohomology and base change over a Noetherian ring

Let `R` be a Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a
quasi-coherent sheaf on `X` with stalks flat over `R` and finitely generated cohomology, as for a
coherent sheaf flat over `R` on a proper scheme. For a prime `p` of `R` and a degree `n`, consider
the base change map `φⁿ(p) : κ(p) ⊗ Hⁿ(X, M) ⟶ Hⁿ(X_p, M_p)`.

* If `φⁿ(p)` is surjective, there is `a ∉ p` such that `R' ⊗ Hⁿ(X, M) ⟶ Hⁿ(X ×_R R', M_{R'})` is
  bijective for every `R`-algebra `R'` in which `a` is a unit
  (`exists_notMem_forall_bijective_cohomologyBaseChange`). In particular `φⁿ(p)` is bijective.
* If `φⁿ⁺¹(p)` is surjective, then `φⁿ(p)` is surjective if and only if `Hⁿ⁺¹(X, M)` is free at
  `p` (`surjective_cohomologyBaseChange_iff_mem_freeLocus`).
* If `φ⁰(p)` is surjective, then `H⁰(X, M)` is free at `p`
  (`mem_freeLocus_cohomology_zero_of_surjective_cohomologyBaseChange`).

The residue field `κ(p)` may be replaced by any nonzero algebra `K` over it: this does not change
the surjectivity of the base change map.

At the closed points this gives projectivity: if `φⁿ⁺¹(m)` is surjective for every maximal ideal
`m` of `R`, then `Hⁿ⁺¹(X, M)` is projective if and only if `φⁿ(m)` is surjective for every maximal
ideal `m`
(`Scheme.Modules.projective_cohomology_succ_iff_forall_surjective_cohomologyBaseChange`).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.11.
* D. Mumford, *Abelian Varieties*, §5.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (M : X.Modules) [M.IsQuasicoherent]
  (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
  (hfin : ∀ n, Module.Finite R (Cohomology M n))

namespace TauCeti.AlgebraicGeometry

variable (p : PrimeSpectrum R) {K : Type u} [CommRing K] [Nontrivial K] [Algebra R K]
  [Algebra p.asIdeal.ResidueField K] [IsScalarTower R p.asIdeal.ResidueField K]
  {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {j : Z ⟶ X}
  (H : IsPullback j (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R K))))

omit [IsNoetherianRing R] [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  [M.IsQuasicoherent] in
/-- If the base change map in cohomology is identified with that of a complex `P` of finite
projective modules, its surjectivity over `K` is freeness at `p` of the cokernel of the outgoing
differential of `P`. -/
private lemma surjective_cohomologyBaseChange_iff_of_comp_eq
    (P : CochainComplex (ModuleCat.{u} R) ℤ) [∀ i, Module.Finite R (P.X i)]
    [∀ i, Module.Projective R (P.X i)] {n : ℕ} (e : P.homology n ≃ₗ[R] Cohomology M n)
    (e' : (((ModuleCat.extendScalars (algebraMap R K)).mapHomologicalComplex _).obj P).homology n
      ≃ₗ[K] Cohomology ((Scheme.Modules.pullback j).obj M) n)
    (he : e'.toLinearMap ∘ₗ P.homologyBaseChange (CochainComplex.prev ℤ (n : ℤ))
        (CochainComplex.next ℤ (n : ℤ)) K =
      cohomologyBaseChange H.toCommSq M n ∘ₗ (e.baseChange R K _ _).toLinearMap)
    {k : ℤ} (hk : (n : ℤ) + 1 = k) :
    Function.Surjective (cohomologyBaseChange H.toCommSq M n) ↔
      p ∈ Module.freeLocus R (P.X k ⧸ LinearMap.range (P.d n k).hom) := by
  subst hk
  rw [← P.homologyBaseChange_surjective_iff_mem_freeLocus (CochainComplex.prev ℤ (n : ℤ))
    (CochainComplex.next ℤ (n : ℤ)) p K, ← EquivLike.comp_surjective _ e',
    ← EquivLike.surjective_comp (e.baseChange R K _ _)]
  exact iff_of_eq (congrArg Function.Surjective (congrArg DFunLike.coe he).symm)

include hM hfin

/-- **Cohomology and base change: the comparison is an isomorphism near a point where it is
surjective.** Let `R` be a Noetherian ring, `X` a quasi-compact scheme over `R` with affine
diagonal and `M` a quasi-coherent sheaf on `X` with stalks flat over `R` and finitely generated
cohomology. If the base change map `K ⊗ Hⁿ(X, M) ⟶ Hⁿ(X_K, M_K)` is surjective for some nonzero
algebra `K` over the residue field of the prime `p`, then there is `a ∉ p` such that the base
change map `R' ⊗ Hⁿ(X, M) ⟶ Hⁿ(X ×_R R', M_{R'})` is bijective for every `R`-algebra `R'` in which
`a` is invertible. -/
theorem exists_notMem_forall_bijective_cohomologyBaseChange {n : ℕ}
    (h : Function.Surjective (cohomologyBaseChange H.toCommSq M n)) :
    ∃ a ∉ p.asIdeal, ∀ (R' : Type u) [CommRing R'] [Algebra R R'], IsUnit (algebraMap R R' a) →
      ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of R'))] (g : Y ⟶ X)
        (H' : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective (cohomologyBaseChange H'.toCommSq M n) := by
  obtain ⟨P, e, -, hP, hPY⟩ := exists_finite_projective_complex_cohomologyBaseChange M hM hfin
  have (i : ℤ) := (hP i).1
  have (i : ℤ) := (hP i).2
  obtain ⟨e', he'⟩ := hPY K Z j H n
  have hn := CochainComplex.prev ℤ (n : ℤ)
  have hn' := CochainComplex.next ℤ (n : ℤ)
  have hp := (P.homologyBaseChange_surjective_iff_mem_freeLocus hn hn' p
    p.asIdeal.ResidueField).2
      ((surjective_cohomologyBaseChange_iff_of_comp_eq M p H P (e n) e' he' rfl).1 h)
  obtain ⟨a, ha, hbij⟩ := P.exists_notMem_bijective_homologyBaseChange hn hn' p hp
  refine ⟨a, ha, fun R' _ _ hR' Y _ g H' ↦ ?_⟩
  obtain ⟨e'', he''⟩ := hPY R' Y g H' n
  exact (LinearEquiv.bijective_iff_of_comp_eq _ _ he'').2 (hbij R' hR')

/-- **Cohomology and base change: surjectivity in the previous degree.** Let `R` be a Noetherian
ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent sheaf on `X`
with stalks flat over `R` and finitely generated cohomology. If the base change map in degree
`n + 1` to a nonzero algebra `K` over the residue field of the prime `p` is surjective, then the
one in degree `n` is surjective if and only if `Hⁿ⁺¹(X, M)` is free at `p`. -/
theorem surjective_cohomologyBaseChange_iff_mem_freeLocus {n : ℕ}
    (h : Function.Surjective (cohomologyBaseChange H.toCommSq M (n + 1))) :
    Function.Surjective (cohomologyBaseChange H.toCommSq M n) ↔
      p ∈ Module.freeLocus R (Cohomology M (n + 1)) := by
  obtain ⟨P, e, -, hP, hPY⟩ := exists_finite_projective_complex_cohomologyBaseChange M hM hfin
  have (i : ℤ) := (hP i).1
  have (i : ℤ) := (hP i).2
  obtain ⟨e₀, he₀⟩ := hPY K Z j H n
  obtain ⟨e₁, he₁⟩ := hPY K Z j H (n + 1)
  rw [surjective_cohomologyBaseChange_iff_of_comp_eq M p H P (e n) e₀ he₀
      (k := ((n + 1 : ℕ) : ℤ)) (by simp),
    ← Module.freeLocus_congr (e (n + 1)),
    P.mem_freeLocus_homology_iff (i := (n : ℤ)) (by simp) (CochainComplex.next ℤ _)
      ((surjective_cohomologyBaseChange_iff_of_comp_eq M p H P (e (n + 1)) e₁ he₁ rfl).1 h)]

/-- **Cohomology and base change in degree zero.** Let `R` be a Noetherian ring, `X` a
quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent sheaf on `X` with
stalks flat over `R` and finitely generated cohomology. If the base change map
`K ⊗ H⁰(X, M) ⟶ H⁰(X_K, M_K)` to a nonzero algebra `K` over the residue field of the prime `p` is
surjective, then `H⁰(X, M)` is free at `p`. -/
theorem mem_freeLocus_cohomology_zero_of_surjective_cohomologyBaseChange
    (h : Function.Surjective (cohomologyBaseChange H.toCommSq M 0)) :
    p ∈ Module.freeLocus R (Cohomology M 0) := by
  obtain ⟨P, e, _, hP, hPY⟩ := exists_finite_projective_complex_cohomologyBaseChange M hM hfin
  have (i : ℤ) := (hP i).1
  have (i : ℤ) := (hP i).2
  obtain ⟨e₀, he₀⟩ := hPY K Z j H 0
  rw [← Module.freeLocus_congr (e 0),
    P.mem_freeLocus_homology_iff (CochainComplex.prev ℤ _) (CochainComplex.next ℤ _)
      ((surjective_cohomologyBaseChange_iff_of_comp_eq M p H P (e 0) e₀ he₀ rfl).1 h)]
  -- The complex `P` vanishes in degree `-1`, so the cokernel in question is a term of `P`.
  have hd : P.d (((0 : ℕ) : ℤ) - 1) ((0 : ℕ) : ℤ) = 0 :=
    (P.isZero_of_isStrictlyGE 0 _ (by simp)).eq_of_src _ _
  rw [Module.freeLocus_congr
    (Submodule.quotEquivOfEqBot _ (by rw [hd]; exact LinearMap.range_zero))]
  exact Module.freeLocus_eq_univ (R := R) (M := P.X ((0 : ℕ) : ℤ)) ▸ Set.mem_univ p

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

include hM hfin in
/-- **Cohomology and base change: projectivity and surjectivity at the closed points.** Let `R` be
a Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a
quasi-coherent sheaf on `X` with stalks flat over `R` and finitely generated cohomology. Suppose
that the base change map `κ(m) ⊗_R Hⁿ⁺¹(X, M) ⟶ Hⁿ⁺¹(X_m, M_m)` is surjective for every maximal
ideal `m` of `R`. Then `Hⁿ⁺¹(X, M)` is a projective `R`-module if and only if the base change map
`κ(m) ⊗_R Hⁿ(X, M) ⟶ Hⁿ(X_m, M_m)` is surjective for every maximal ideal `m` of `R`. -/
theorem projective_cohomology_succ_iff_forall_surjective_cohomologyBaseChange {n : ℕ}
    (hsurj' : ∀ (I : Ideal R) [I.IsMaximal], Function.Surjective
      (cohomologyBaseChange (R := R) (R' := I.ResidueField)
        (IsPullback.of_hasPullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))).toCommSq M (n + 1))) :
    Module.Projective R (Cohomology M (n + 1)) ↔
      ∀ (I : Ideal R) [I.IsMaximal], Function.Surjective
        (cohomologyBaseChange (R := R) (R' := I.ResidueField)
          (IsPullback.of_hasPullback (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))).toCommSq M n) := by
  have := hfin (n + 1)
  have := Module.finitePresentation_of_finite R (Cohomology M (n + 1))
  have hfree (I : Ideal R) [hI : I.IsMaximal] :=
    surjective_cohomologyBaseChange_iff_mem_freeLocus M hM hfin ⟨I, hI.isPrime⟩
      (IsPullback.of_hasPullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))) (hsurj' I)
  refine ⟨fun hproj I _ ↦ (hfree I).mpr (Module.freeLocus_eq_univ_iff.mpr hproj ▸ Set.mem_univ _),
    fun hsurj ↦ Module.projective_of_localization_maximal fun I hI ↦ ?_⟩
  have := Module.mem_freeLocus.mp ((hfree I).mp (hsurj I))
  exact .of_free

end AlgebraicGeometry.Scheme.Modules
