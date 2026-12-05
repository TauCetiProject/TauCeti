/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Analysis.Analytic.Hadamard
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Hartogs

/-!
# Characters of algebras of holomorphic functions on complex normed spaces and planar domains

For an open subset `U` of a complex manifold `X` and a point `x ∈ U`, point evaluation defines a
unital `ℂ`-algebra homomorphism `sectionEvalAlgHom I X U x hx : 𝒪_X(U) →ₐ[ℂ] ℂ`; on global sections
this is `evalTopAlgHom I X x : 𝒪_X(⊤) →ₐ[ℂ] ℂ`.

On any complex normed space `E`, continuous linear functionals separate points by the Hahn–Banach
theorem, so `evalTopAlgHom 𝓘(ℂ, E) E` is injective (`evalTopAlgHom_injective`). When `E` is
finite-dimensional over `ℂ`, global holomorphic Hadamard division along a finite basis
(`Module.Basis.exists_analyticOnNhd_univ_sub_eq_sum`) shows that every character
`φ : 𝒪_E(⊤) →ₐ[ℂ] ℂ` evaluates at the point whose coordinates are the images under `φ` of the
basis functionals (`evalTopAlgHom_surjective`, `existsUnique_eq_evalTopAlgHom`,
`evalTopAlgHomEquiv`). In particular, on `Fin N → ℂ` for every `N : ℕ`, every unital `ℂ`-algebra
homomorphism `𝒪(ℂ^N) →ₐ[ℂ] ℂ` is point evaluation at a unique point.

In complex dimension one, the same phenomenon holds on *every* open subset `U : Opens ℂ`: if `φ`
sends the coordinate function `z` to `a`, invertibility of `(z - a)⁻¹` on `U` forces `a ∈ U`, and
one-variable analytic difference-quotient division via `dslope` identifies `φ` with evaluation at
`a` (`sectionEvalAlgHom_bijective_of_opens_complex`,
`existsUnique_eq_sectionEvalAlgHom_of_opens_complex`). By contrast, when `2 ≤ Module.finrank ℂ E`,
Hartogs' extension isomorphism `restrictComplSingletonAlgEquiv` produces a character on `E \ {p}`
evaluating the unique entire extension at the missing point `p`, so point evaluations fail to
exhaust the characters of `𝒪_E(E \ {p})` (`not_surjective_sectionEvalAlgHom_compl_singleton`).

## Main definitions

* `TauCeti.holomorphicStructureSheaf.evalTopAlgHomEquiv`: the canonical bijection between a
  finite-dimensional complex normed space `E` and the characters of `𝒪_E(⊤)`.

## Main results

* `TauCeti.holomorphicStructureSheaf.evalTopAlgHom_injective`: point evaluations of global
  holomorphic functions separate points on every complex normed space.
* `TauCeti.holomorphicStructureSheaf.evalTopAlgHom_surjective`,
  `TauCeti.holomorphicStructureSheaf.evalTopAlgHom_bijective`,
  `TauCeti.holomorphicStructureSheaf.existsUnique_eq_evalTopAlgHom`: every character of `𝒪_E(⊤)` on
  a finite-dimensional complex normed space `E` is evaluation at a unique point.
* `TauCeti.holomorphicStructureSheaf.sectionEvalAlgHom_bijective_of_opens_complex`,
  `TauCeti.holomorphicStructureSheaf.existsUnique_eq_sectionEvalAlgHom_of_opens_complex`: on every
  open subset `U : Opens ℂ` (including `ℂ \ {0}` and `⊥`), every character of `𝒪_ℂ(U)` is
  evaluation at a unique point of `U`.
* `TauCeti.holomorphicStructureSheaf.not_surjective_sectionEvalAlgHom_compl_singleton`: when
  `2 ≤ Module.finrank ℂ E`, point evaluations on `E \ {p}` are not surjective onto the characters
  of `𝒪_E(E \ {p})`.

## References

* Olivier Benoist, *Stein spaces and Stein algebras*, arXiv:2410.05521, Theorem 3.1.
* Hans Grauert and Reinhold Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter V, §7.
* Otto Forster, *Lectures on Riemann Surfaces*, §26.
-/

public noncomputable section

open CategoryTheory Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

section NormedSpace

/-- Global holomorphic functions separate points on every complex normed space `E`: if evaluation at
`x` agrees with evaluation at `y` on `𝒪_E(⊤)`, then `x = y`. -/
theorem evalTopAlgHom_injective {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Function.Injective (evalTopAlgHom 𝓘(ℂ, E) E) := by
  intro x y hxy
  by_contra hne
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℂ) (sub_ne_zero.2 hne)
  have hval := congrArg (fun φ ↦ φ (ofContinuousLinearMap ℓ)) hxy
  rw [evalTopAlgHom_apply, evalTopAlgHom_apply, ofContinuousLinearMap_apply,
    ofContinuousLinearMap_apply] at hval
  exact hℓ (by rw [map_sub, map_zero, hval, sub_self])

/-- **The finite-dimensional complex normed space character theorem (surjectivity).** On a
finite-dimensional complex normed space `E`, every unital `ℂ`-algebra homomorphism
`𝒪_E(⊤) →ₐ[ℂ] ℂ` is point evaluation at some `a : E`. -/
theorem evalTopAlgHom_surjective {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    Function.Surjective (evalTopAlgHom 𝓘(ℂ, E) E) := by
  intro φ
  let b := Module.finBasis ℂ E
  let coordSec (j : Fin (Module.finrank ℂ E)) :
      (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) :=
    ofContinuousLinearMap (LinearMap.toContinuousLinearMap (b.coord j))
  let a : E := ∑ j, φ (coordSec j) • b j
  have hcoord (j : Fin (Module.finrank ℂ E)) : b.coord j a = φ (coordSec j) := by
    simp [a, b.coord_apply, b.repr_self, Finsupp.single_apply]
  refine ⟨a, AlgHom.ext fun s ↦ ?_⟩
  let f : E → ℂ := extend s
  have hfx (x : (⊤ : Opens E)) : s x = f x.val := (extend_apply s x).symm
  have hf : AnalyticOnNhd ℂ f univ := analyticOnNhd_extend s
  obtain ⟨g, hg, -, hsub⟩ := b.exists_analyticOnNhd_univ_sub_eq_sum a hf
  let G (j : Fin (Module.finrank ℂ E)) :
      (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) :=
    ofAnalyticOnNhd (g j) (hg j)
  have hsec : s - algebraMap ℂ _ (f a) =
      ∑ j, (coordSec j - algebraMap ℂ _ (b.coord j a)) * G j := by
    ext x
    have hsum : (∑ j, (coordSec j - algebraMap ℂ _ (b.coord j a)) * G j) x =
        ∑ j, evalTopAlgHom 𝓘(ℂ, E) E x.val
          ((coordSec j - algebraMap ℂ _ (b.coord j a)) * G j) :=
      by
        rw [← evalTopAlgHom_apply]
        exact map_sum (evalTopAlgHom 𝓘(ℂ, E) E x.val) _ _
    rw [sub_apply, algebraMap_apply, hsum, hfx x, hsub x.val]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalTopAlgHom_apply, mul_apply, sub_apply, algebraMap_apply]
    have hc : coordSec j x = b.coord j x.val := ofContinuousLinearMap_apply _ x
    have hG : G j x = g j x.val := ofAnalyticOnNhd_apply _ _ x
    rw [hc, hG]
  rw [evalTopAlgHom_apply, hfx]
  exact (φ.apply_eq_of_sub_eq_sum_mul (t := Finset.univ) (fun j _ ↦ (hcoord j).symm) hsec).symm

/-- Point evaluation identifies a finite-dimensional complex normed space `E` bijectively with the
characters of `𝒪_E(⊤)`. -/
theorem evalTopAlgHom_bijective {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    Function.Bijective (evalTopAlgHom 𝓘(ℂ, E) E) :=
  ⟨evalTopAlgHom_injective, evalTopAlgHom_surjective⟩

/-- **The Euclidean and finite-dimensional complex normed space character theorem.** Every unital
`ℂ`-algebra homomorphism `φ : 𝒪_E(⊤) →ₐ[ℂ] ℂ` on a finite-dimensional complex normed space `E`
(in particular on `Fin N → ℂ` for every `N : ℕ`) is evaluation at a unique point `a : E`. -/
theorem existsUnique_eq_evalTopAlgHom {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (φ : (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :
    ∃! a : E, φ = evalTopAlgHom 𝓘(ℂ, E) E a := by
  simpa only [eq_comm] using evalTopAlgHom_bijective.existsUnique φ

/-- The canonical bijection between a finite-dimensional complex normed space `E` and the unital
`ℂ`-algebra homomorphisms `𝒪_E(⊤) →ₐ[ℂ] ℂ`. -/
def evalTopAlgHomEquiv (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] :
    E ≃ ((holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :=
  Equiv.ofBijective (evalTopAlgHom 𝓘(ℂ, E) E) evalTopAlgHom_bijective

@[simp]
theorem evalTopAlgHomEquiv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (a : E) :
    evalTopAlgHomEquiv E a = evalTopAlgHom 𝓘(ℂ, E) E a := (rfl)

@[simp]
theorem evalTopAlgHom_evalTopAlgHomEquiv_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (φ : (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :
    evalTopAlgHom 𝓘(ℂ, E) E ((evalTopAlgHomEquiv E).symm φ) = φ :=
  (evalTopAlgHomEquiv E).apply_symm_apply φ

end NormedSpace

section PlanarAndPunctured

/-- **Characters of holomorphic functions on an arbitrary planar open set.** For *every* open
subset `U : Opens ℂ` (including `ℂ \ {0}`, disconnected open sets, and `⊥`), point evaluation
identifies `U` bijectively with the unital `ℂ`-algebra homomorphisms `𝒪_ℂ(U) →ₐ[ℂ] ℂ`. -/
theorem sectionEvalAlgHom_bijective_of_opens_complex (U : Opens ℂ) :
    Function.Bijective (fun x : U ↦ sectionEvalAlgHom 𝓘(ℂ) ℂ U x.val x.property) := by
  let zSec : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U) :=
    ofMDifferentiable (fun x : U ↦ x.val)
      (contMDiff_subtypeVal (n := 1).mdifferentiable one_ne_zero)
  refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun φ ↦ ?_⟩
  · have h := congrArg (fun ψ ↦ ψ zSec) hxy
    rw [sectionEvalAlgHom_apply, sectionEvalAlgHom_apply] at h
    simpa only [zSec, ofMDifferentiable_apply] using h
  · let a : ℂ := φ zSec
    have ha : a ∈ U := by
      by_contra haU
      have hne (x : U) : x.val - a ≠ 0 := sub_ne_zero.2 fun h ↦ haU (h ▸ x.property)
      let rSec : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U) :=
        ofAnalyticOnNhd (fun z ↦ (z - a)⁻¹) fun z hz ↦
          (analyticAt_id.sub analyticAt_const).inv (hne ⟨z, hz⟩)
      have hunit : (zSec - algebraMap ℂ _ a) * rSec = 1 := by
        ext x
        rw [mul_apply, sub_apply, algebraMap_apply, one_apply]
        have hz : zSec x = x.val := ofMDifferentiable_apply _ _ x
        have hr : rSec x = (x.val - a)⁻¹ := ofAnalyticOnNhd_apply _ _ x
        rw [hz, hr, mul_inv_cancel₀ (hne x)]
      have hφ := congrArg φ hunit
      simp only [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, map_one, a,
        sub_self, zero_mul, zero_ne_one] at hφ
    refine ⟨⟨a, ha⟩, AlgHom.ext fun s ↦ ?_⟩
    let F : ℂ → ℂ := extend s
    have hF (y : U) : F y.val = s y := extend_apply s y
    let qSec : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U) :=
      ofAnalyticOnNhd (dslope F a) ((analyticOnNhd_extend s).dslope a)
    have hdiv : s - algebraMap ℂ _ (s ⟨a, ha⟩) = (zSec - algebraMap ℂ _ a) * qSec := by
      ext x
      have hd := sub_smul_dslope F a x.val
      rw [hF x, hF ⟨a, ha⟩, smul_eq_mul] at hd
      rw [sub_apply, algebraMap_apply, mul_apply, sub_apply, algebraMap_apply]
      have hz : zSec x = x.val := ofMDifferentiable_apply _ _ x
      have hq : qSec x = dslope F a x.val := ofAnalyticOnNhd_apply _ _ x
      rw [hz, hq, hd]
    rw [sectionEvalAlgHom_apply]
    exact (φ.apply_eq_of_sub_eq_sum_mul (t := ({()} : Finset Unit))
      (x := fun _ ↦ zSec) (d := fun _ ↦ a) (g := fun _ ↦ qSec)
      (fun _ _ ↦ rfl) (by simpa only [Finset.sum_singleton] using hdiv)).symm

/-- Every unital `ℂ`-algebra homomorphism `φ : 𝒪_ℂ(U) →ₐ[ℂ] ℂ` on an open subset `U : Opens ℂ` is
point evaluation at a unique point of `U`. -/
theorem existsUnique_eq_sectionEvalAlgHom_of_opens_complex (U : Opens ℂ)
    (φ : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U) →ₐ[ℂ] ℂ) :
    ∃! x : U, φ = sectionEvalAlgHom 𝓘(ℂ) ℂ U x.val x.property := by
  simpa only [eq_comm] using (sectionEvalAlgHom_bijective_of_opens_complex U).existsUnique φ

/-- **Failure of surjectivity of point evaluations on punctured space in dimension at least two.**
When `2 ≤ Module.finrank ℂ E` and `p : E`, Hartogs' extension isomorphism
`restrictComplSingletonAlgEquiv` produces a character of `𝒪_E(E \ {p})` evaluating the unique
entire extension at the missing point `p`, which is not equal to evaluation at any point of
`E \ {p}`. -/
theorem not_surjective_sectionEvalAlgHom_compl_singleton {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hE : 2 ≤ Module.finrank ℂ E) (p : E) :
    ¬ Function.Surjective
      (fun x : (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens E) ↦
        sectionEvalAlgHom 𝓘(ℂ, E) E _ x.val x.property) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
  set e := restrictComplSingletonAlgEquiv 𝓘(ℂ, E) hE p
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj ((evalTopAlgHom 𝓘(ℂ, E) E p).comp e.symm.toAlgHom)
  have hcomp := congrArg (fun ψ ↦ ψ.comp e.toAlgHom) hx
  have hlhs : (sectionEvalAlgHom 𝓘(ℂ, E) E _ x.val x.property).comp e.toAlgHom =
      evalTopAlgHom 𝓘(ℂ, E) E x.val := by
    rw [restrictComplSingletonAlgEquiv_toAlgHom, sectionEvalAlgHom_comp_restrictAlgHom,
      evalTopAlgHom_def]
  have hrhs : ((evalTopAlgHom 𝓘(ℂ, E) E p).comp e.symm.toAlgHom).comp e.toAlgHom =
      evalTopAlgHom 𝓘(ℂ, E) E p := by
    ext s
    simp [AlgHom.comp_apply]
  rw [hlhs, hrhs] at hcomp
  exact x.property (evalTopAlgHom_injective hcomp)

end PlanarAndPunctured

end TauCeti.holomorphicStructureSheaf
