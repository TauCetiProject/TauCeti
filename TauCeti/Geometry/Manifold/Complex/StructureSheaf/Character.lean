/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Complex.Polydisc.Hadamard
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Hartogs
import TauCeti.Geometry.Manifold.ContMDiff.Analytic

/-!
# Characters of algebras of holomorphic functions on complex normed spaces and planar domains

For an open subset `U` of a complex manifold `X` and a point `x ∈ U`, point evaluation defines a
unital `ℂ`-algebra homomorphism `sectionEvalAlgHom I X U hx : 𝒪_X(U) →ₐ[ℂ] ℂ`; on global sections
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

* `TauCeti.holomorphicStructureSheaf.sectionEvalAlgHom`: evaluation at `x ∈ U` as a `ℂ`-algebra
  homomorphism `𝒪_X(U) →ₐ[ℂ] ℂ`.
* `TauCeti.holomorphicStructureSheaf.evalTopAlgHom`: evaluation of global holomorphic sections at
  `x : X` as a `ℂ`-algebra homomorphism `𝒪_X(⊤) →ₐ[ℂ] ℂ`.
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

* Olivier Benoist, *Stein spaces and morphisms to projective spaces*, Theorem 3.1.
* Hans Grauert and Reinhold Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter V, §7.
* Otto Forster, *Lectures on Riemann Surfaces*, §26.
-/

public noncomputable section

open CategoryTheory Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

section Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- Evaluation of a holomorphic section over `U` at a point `x ∈ U`, bundled as a unital
`ℂ`-algebra homomorphism. -/
def sectionEvalAlgHom (U : Opens X) (x : X) (hx : x ∈ U) :
    (holomorphicStructureSheaf I X).obj.obj (op U) →ₐ[ℂ] ℂ where
  toFun s := s ⟨x, hx⟩
  map_one' := one_apply ⟨x, hx⟩
  map_mul' f g := mul_apply f g ⟨x, hx⟩
  map_zero' := zero_apply ⟨x, hx⟩
  map_add' f g := add_apply f g ⟨x, hx⟩
  commutes' c := algebraMap_apply (op U) c ⟨x, hx⟩

/-- Point evaluation sends a holomorphic section to its value at `⟨x, hx⟩`. -/
@[simp]
theorem sectionEvalAlgHom_apply (U : Opens X) (x : X) (hx : x ∈ U)
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) :
    sectionEvalAlgHom I X U x hx s = s ⟨x, hx⟩ := (rfl)

/-- Evaluating on `V` after restricting along `V ≤ U` agrees with evaluating on `U`. -/
@[simp]
theorem sectionEvalAlgHom_comp_restrictAlgHom {U V : Opens X} (h : V ≤ U) (x : X) (hx : x ∈ V) :
    (sectionEvalAlgHom I X V x hx).comp (restrictAlgHom I h) =
      sectionEvalAlgHom I X U x (h hx) := by
  ext s
  exact restrictAlgHom_apply h s ⟨x, hx⟩

/-- Stalk evaluation at `x` after taking the germ of a section on `U` agrees with
`sectionEvalAlgHom`. -/
theorem eval_germ_eq_sectionEvalAlgHom (U : Opens X) (x : X) (hx : x ∈ U)
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) :
    eval I X x ((holomorphicStructureSheaf I X).presheaf.germ U x hx s) =
      sectionEvalAlgHom I X U x hx s :=
  eval_germ I X U x hx s

/-- Point evaluation of holomorphic sections over `U` at `x ∈ U` is surjective onto `ℂ`. -/
theorem sectionEvalAlgHom_surjective (U : Opens X) (x : X) (hx : x ∈ U) :
    Function.Surjective (sectionEvalAlgHom I X U x hx) := fun c ↦
  ⟨algebraMap ℂ _ c, (sectionEvalAlgHom I X U x hx).commutes c⟩

/-- Evaluation of a global holomorphic section at `x : X`, as a unital `ℂ`-algebra homomorphism
`𝒪_X(⊤) →ₐ[ℂ] ℂ`. -/
def evalTopAlgHom (x : X) :
    (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ :=
  sectionEvalAlgHom I X ⊤ x trivial

theorem evalTopAlgHom_def (x : X) :
    evalTopAlgHom I X x = sectionEvalAlgHom I X ⊤ x trivial := (rfl)

/-- Global point evaluation sends a section `s` to `s ⟨x, trivial⟩`. -/
@[simp]
theorem evalTopAlgHom_apply (x : X) (s : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    evalTopAlgHom I X x s = s ⟨x, trivial⟩ := (rfl)

/-- Evaluating at `x` after precomposing a global holomorphic function with `f` evaluates at
`f x`. -/
@[simp]
theorem evalTopAlgHom_toRingHom_comp_precompTop {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] (f : X → Y) (hf : ContMDiff I J ω f)
    (x : X) :
    (evalTopAlgHom I X x : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →+* ℂ).comp
        (precompTop I X f hf) =
      (evalTopAlgHom J Y (f x) : (holomorphicStructureSheaf J Y).obj.obj (op ⊤) →+* ℂ) := by
  ext s
  rw [RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, evalTopAlgHom_apply]
  exact precompTop_apply I X f hf s ⟨x, trivial⟩

end Evaluation

section NormedSpace

/-- A continuous linear functional on a complex normed space `E`, viewed as a global section of the
holomorphic structure sheaf of `E`. -/
private def continuousLinearTopSection {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℓ : StrongDual ℂ E) :
    (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) :=
  ofContMDiff (fun x : (⊤ : Opens E) ↦ ℓ x.val) (ℓ.contDiff.contMDiff.comp contMDiff_subtypeVal)

private theorem continuousLinearTopSection_apply {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (ℓ : StrongDual ℂ E) (x : (⊤ : Opens E)) :
    continuousLinearTopSection ℓ x = ℓ x.val :=
  ofContMDiff_apply _ _ x

/-- Global holomorphic functions separate points on every complex normed space `E`: if evaluation at
`x` agrees with evaluation at `y` on `𝒪_E(⊤)`, then `x = y`. -/
theorem evalTopAlgHom_injective {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Function.Injective (evalTopAlgHom 𝓘(ℂ, E) E) := by
  intro x y hxy
  by_contra hne
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℂ) (sub_ne_zero.2 hne)
  have hval := congrArg (fun φ ↦ φ (continuousLinearTopSection ℓ)) hxy
  rw [evalTopAlgHom_apply, evalTopAlgHom_apply, continuousLinearTopSection_apply,
    continuousLinearTopSection_apply] at hval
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
    continuousLinearTopSection (LinearMap.toContinuousLinearMap (b.coord j))
  let a : E := ∑ j, φ (coordSec j) • b j
  have hcoord (j : Fin (Module.finrank ℂ E)) : b.coord j a = φ (coordSec j) := by
    simp [a, b.coord_apply, b.repr_self, Finsupp.single_apply]
  refine ⟨a, AlgHom.ext fun s ↦ ?_⟩
  let f : E → ℂ := fun z ↦ s ⟨z, trivial⟩
  have hf_mdiff : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω f :=
    (contMDiff s).comp
      ((TauCeti.ContMDiff.subtypeVal_comp_iff (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E)) ⊤ _).mp contMDiff_id)
  have hf : AnalyticOnNhd ℂ f univ := fun z _ ↦
    (TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.1 hf_mdiff.contMDiffAt)
  obtain ⟨g, hg, -, hsub⟩ := b.exists_analyticOnNhd_univ_sub_eq_sum a hf
  let G (j : Fin (Module.finrank ℂ E)) :
      (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) :=
    ofContMDiff (fun x : (⊤ : Opens E) ↦ g j x.val) fun x ↦
      (TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.2 (hg j x.val trivial)).comp x
        contMDiff_subtypeVal.contMDiffAt
  have hsec : s - algebraMap ℂ _ (f a) =
      ∑ j, (coordSec j - algebraMap ℂ _ (b.coord j a)) * G j := by
    ext x
    have hsum : (∑ j, (coordSec j - algebraMap ℂ _ (b.coord j a)) * G j) x =
        ∑ j, evalTopAlgHom 𝓘(ℂ, E) E x.val
          ((coordSec j - algebraMap ℂ _ (b.coord j a)) * G j) :=
      map_sum (evalTopAlgHom 𝓘(ℂ, E) E x.val) _ _
    rw [sub_apply, algebraMap_apply, hsum, show s x = f x.val from rfl, hsub x.val]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalTopAlgHom_apply, mul_apply, sub_apply, algebraMap_apply]
    have hc : coordSec j x = b.coord j x.val := continuousLinearTopSection_apply _ x
    have hG : G j x = g j x.val := ofContMDiff_apply _ _ x
    rw [hc, hG]
  have hφ := congrArg φ hsec
  simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, map_sum, map_mul, hcoord,
    sub_self, zero_mul, Finset.sum_const_zero, sub_eq_zero] at hφ
  rw [evalTopAlgHom_apply]
  exact hφ.symm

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

/-- On any open subset `U : Opens ℂ`, a holomorphic section extended by `0` outside `U` is analytic
at every point of `U`, hence its difference quotient `dslope · a` at `a ∈ U` is analytic on `U`. -/
private theorem mdifferentiable_dslope_extend_of_mem_opens_complex {U : Opens ℂ} {a : ℂ}
    (ha : a ∈ U) (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : U ↦ dslope (Function.extend Subtype.val s 0) a x.val) := by
  let F : ℂ → ℂ := Function.extend Subtype.val s 0
  have hF (y : U) : F y.val = s y := Subtype.val_injective.extend_apply s 0 y
  have hF_an : ∀ y : U, AnalyticAt ℂ F y.val := fun y ↦ by
    have hsub : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z : U ↦ F z.val) y :=
      (contMDiff s).contMDiffAt.congr_of_eventuallyEq (.of_forall hF)
    exact TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt.1 (contMDiffAt_subtype_iff.mp hsub)
  intro x
  have hd : AnalyticAt ℂ (dslope F a) x.val := by
    by_cases hxa : x.val = a
    · obtain ⟨p, hp⟩ := hF_an ⟨a, ha⟩
      rw [hxa]
      exact ⟨p.fslope, hp.dslope_fslope⟩
    · have hEq : dslope F a =ᶠ[𝓝 x.val] fun z ↦ (z - a)⁻¹ * (F z - F a) := by
        filter_upwards [isOpen_ne.mem_nhds hxa] with z hz
        rw [dslope_of_ne F hz, slope_def_field, div_eq_inv_mul]
      exact (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hxa)).mul
        ((hF_an x).sub analyticAt_const)).congr hEq.symm
  exact hd.differentiableAt.mdifferentiableAt.comp x
    (contMDiff_subtypeVal (n := 1).mdifferentiable one_ne_zero x)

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
        ofContMDiff (fun x : U ↦ (x.val - a)⁻¹) fun x ↦
          (((analyticAt_id.sub analyticAt_const).inv (hne x)).contDiffAt.contMDiffAt).comp x
            contMDiff_subtypeVal.contMDiffAt
      have hunit : (zSec - algebraMap ℂ _ a) * rSec = 1 := by
        ext x
        rw [mul_apply, sub_apply, algebraMap_apply, one_apply]
        have hz : zSec x = x.val := ofMDifferentiable_apply _ _ x
        have hr : rSec x = (x.val - a)⁻¹ := ofContMDiff_apply _ _ x
        rw [hz, hr, mul_inv_cancel₀ (hne x)]
      have hφ := congrArg φ hunit
      simp only [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, map_one, a,
        sub_self, zero_mul, zero_ne_one] at hφ
    refine ⟨⟨a, ha⟩, AlgHom.ext fun s ↦ ?_⟩
    let F : ℂ → ℂ := Function.extend Subtype.val s 0
    have hF (y : U) : F y.val = s y := Subtype.val_injective.extend_apply s 0 y
    let qSec : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op U) :=
      ofMDifferentiable (fun x : U ↦ dslope F a x.val)
        (mdifferentiable_dslope_extend_of_mem_opens_complex ha s)
    have hdiv : s - algebraMap ℂ _ (s ⟨a, ha⟩) = (zSec - algebraMap ℂ _ a) * qSec := by
      ext x
      have hd := sub_smul_dslope F a x.val
      rw [hF x, hF ⟨a, ha⟩, smul_eq_mul] at hd
      rw [sub_apply, algebraMap_apply, mul_apply, sub_apply, algebraMap_apply]
      have hz : zSec x = x.val := ofMDifferentiable_apply _ _ x
      have hq : qSec x = dslope F a x.val := ofMDifferentiable_apply _ _ x
      rw [hz, hq, hd]
    have hφ := congrArg φ hdiv
    simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, map_mul, a, sub_self,
      zero_mul, sub_eq_zero] at hφ
    rw [sectionEvalAlgHom_apply]
    exact hφ.symm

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
