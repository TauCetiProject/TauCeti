/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Vanishing
public import TauCeti.RingTheory.Ideal.CodimensionOne
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.RingTheory.Ideal.IsAugmentation
import TauCeti.RingTheory.Ideal.Primitive

/-!
# Point-vanishing and non-evaluation maximal ideals of global holomorphic functions

For a point `x` of a space `X` charted over a complex model `I`, the global holomorphic sections
vanishing at `x` form an ideal `globalVanishingIdeal I X x` of the algebra
`𝒪_X(⊤) = (holomorphicStructureSheaf I X).obj.obj (op ⊤)` of global sections. Each such ideal has
`ℂ`-codimension one (`finrank_quotient_globalVanishingIdeal`), with quotient canonically isomorphic
to `ℂ` (`quotientGlobalVanishingIdealAlgEquiv`), and is therefore maximal
(`isMaximal_globalVanishingIdeal`). Under the bijection
`TauCeti.algHomEquivIdealFinrankQuotientEqOne` between `ℂ`-algebra characters and codimension-one
ideals, `globalVanishingIdeal I X x` corresponds to point evaluation at `x`
(`algHomEquivIdealFinrankQuotientEqOne_symm_globalVanishingIdeal_apply`,
`ker_eq_globalVanishingIdeal_iff`). On any complex normed space, and on any finite-dimensional
boundaryless Stein manifold, the assignment `x ↦ globalVanishingIdeal I X x` is injective
(`globalVanishingIdeal_modelSpace_injective`, `globalVanishingIdeal_injective`).

Because every nonzero global section is nonzero at some point, the intersection of all
point-vanishing ideals is zero (`iInf_globalVanishingIdeal`), and hence the Jacobson radical of
`𝒪_X(⊤)` vanishes (`ringJacobson_top`, `jacobson_bot_top`).

On the complex line `ℂ`, the full maximal ideal space of `𝒪(ℂ)` is strictly larger than the set of
point-vanishing ideals: the entire functions vanishing at all but finitely many integers form a
proper ideal `cofiniteIntGlobalIdeal` (`cofiniteIntGlobalIdeal_ne_top`) contained in no
point-vanishing ideal (`not_cofiniteIntGlobalIdeal_le_globalVanishingIdeal`), witnessed by
`z ↦ sin(π z)` off `ℤ` and by its difference quotient `dslope (z ↦ sin(π z)) n` at `n : ℤ`. Every
maximal ideal containing `cofiniteIntGlobalIdeal` therefore differs from every point-vanishing
maximal ideal (`exists_isMaximal_ne_globalVanishingIdeal_complex`).

## References

* Olivier Benoist, *Stein spaces and Stein algebras*, arXiv:2410.05521, §3.
* Hans Grauert and Reinhold Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter V, §7.
* Otto Forster, *Lectures on Riemann Surfaces*, §26.
-/

public noncomputable section

open CategoryTheory Opposite Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

section PointVanishing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- The ideal of global holomorphic sections on `X` vanishing at `x : X`. -/
def globalVanishingIdeal (x : X) :
    Ideal ((holomorphicStructureSheaf I X).obj.obj (op ⊤)) where
  carrier := {s | s ⟨x, trivial⟩ = 0}
  zero_mem' := zero_apply ⟨x, trivial⟩
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, add_apply, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, mul_apply, ha, mul_zero]

/-- A global holomorphic section belongs to `globalVanishingIdeal I X x` if and only if it vanishes
at `x`. -/
@[simp]
theorem mem_globalVanishingIdeal_iff (x : X)
    (s : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    s ∈ globalVanishingIdeal I X x ↔ s ⟨x, trivial⟩ = 0 :=
  Iff.rfl

/-- Pulling back the stalk evaluation kernel at `x` along the global germ map gives
`globalVanishingIdeal I X x`. -/
@[simp]
theorem comap_germ_ker_eval (x : X) (hx : x ∈ (⊤ : Opens X)) :
    Ideal.comap ((holomorphicStructureSheaf I X).presheaf.germ ⊤ x hx).hom
      (RingHom.ker (eval I X x)) = globalVanishingIdeal I X x := by
  ext s
  simp only [Ideal.mem_comap, RingHom.mem_ker, eval_germ]
  rfl

/-- On global sections, the divisor-vanishing ideal of a single point with multiplicity one is
`globalVanishingIdeal`. -/
theorem vanishingIdeal_single_one_top (x : X) :
    vanishingIdeal I X (Finsupp.single x 1) ⊤ = globalVanishingIdeal I X x := by
  ext s
  rw [mem_vanishingIdeal_single_one, mem_globalVanishingIdeal_iff]
  exact ⟨fun h ↦ h (Opens.mem_top x), fun h _ ↦ h⟩

/-- Precomposition of global sections along a `C^ω` map `f : X → Y` pulls back the point-vanishing
ideal at `x` to the point-vanishing ideal at `f x`. -/
@[simp]
theorem comap_precompTop_globalVanishingIdeal
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
    (f : X → Y) (hf : ContMDiff I J ω f) (x : X) :
    Ideal.comap (precompTop I X f hf) (globalVanishingIdeal I X x) =
      globalVanishingIdeal J Y (f x) := by
  ext s
  rw [Ideal.mem_comap, mem_globalVanishingIdeal_iff, mem_globalVanishingIdeal_iff]
  exact Iff.of_eq (congrArg (· = 0) (precompTop_apply I X f hf s ⟨x, trivial⟩))

/-- Constant sections identify `ℂ` bijectively with the quotient of global holomorphic sections by
`globalVanishingIdeal I X x`. -/
theorem bijective_algebraMap_quotient_globalVanishingIdeal (x : X) :
    Function.Bijective
      (algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ⊤) ⧸
        globalVanishingIdeal I X x)) := by
  have hne : globalVanishingIdeal I X x ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, mem_globalVanishingIdeal_iff, one_apply]
    exact one_ne_zero
  have : Nontrivial
      ((holomorphicStructureSheaf I X).obj.obj (op ⊤) ⧸ globalVanishingIdeal I X x) :=
    Submodule.Quotient.nontrivial_iff.mpr hne
  refine ⟨(algebraMap ℂ _).injective, fun q ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨s ⟨x, trivial⟩, ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, mem_globalVanishingIdeal_iff,
    sub_apply, algebraMap_apply, sub_self]

/-- The quotient of `𝒪_X(⊤)` by the ideal of sections vanishing at `x` has complex dimension
one. -/
@[simp]
theorem finrank_quotient_globalVanishingIdeal (x : X) :
    Module.finrank ℂ
      ((holomorphicStructureSheaf I X).obj.obj (op ⊤) ⧸ globalVanishingIdeal I X x) = 1 :=
  Module.finrank_of_bijective_algebraMap
    (bijective_algebraMap_quotient_globalVanishingIdeal I X x)

/-- Point-vanishing ideals of global holomorphic sections are maximal ideals. -/
instance isMaximal_globalVanishingIdeal (x : X) :
    (globalVanishingIdeal I X x).IsMaximal :=
  Ideal.isMaximal_of_finrank_quotient_eq_one (finrank_quotient_globalVanishingIdeal I X x)

/-- Evaluation at `x` identifies the quotient `𝒪_X(⊤) ⧸ globalVanishingIdeal I X x` with `ℂ` as a
`ℂ`-algebra. -/
def quotientGlobalVanishingIdealAlgEquiv (x : X) :
    ((holomorphicStructureSheaf I X).obj.obj (op ⊤) ⧸ globalVanishingIdeal I X x) ≃ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℂ _)
    (bijective_algebraMap_quotient_globalVanishingIdeal I X x)).symm

/-- The inverse of `quotientGlobalVanishingIdealAlgEquiv` embeds scalars via `algebraMap`. -/
@[simp]
theorem quotientGlobalVanishingIdealAlgEquiv_symm_apply (x : X) (c : ℂ) :
    (quotientGlobalVanishingIdealAlgEquiv I X x).symm c =
      algebraMap ℂ
        ((holomorphicStructureSheaf I X).obj.obj (op ⊤) ⧸ globalVanishingIdeal I X x) c :=
  (rfl)

/-- On the residue class of a global section `s`, `quotientGlobalVanishingIdealAlgEquiv` evaluates
`s` at `x`. -/
@[simp]
theorem quotientGlobalVanishingIdealAlgEquiv_mk (x : X)
    (s : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    quotientGlobalVanishingIdealAlgEquiv I X x
      (Ideal.Quotient.mk (globalVanishingIdeal I X x) s) = s ⟨x, trivial⟩ := by
  apply (quotientGlobalVanishingIdealAlgEquiv I X x).symm.injective
  rw [AlgEquiv.symm_apply_apply, quotientGlobalVanishingIdealAlgEquiv_symm_apply,
    ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, mem_globalVanishingIdeal_iff,
    sub_apply, algebraMap_apply, sub_self]

/-- A `ℂ`-algebra character `φ : 𝒪_X(⊤) →ₐ[ℂ] ℂ` has kernel `globalVanishingIdeal I X x` if and
only if `φ` evaluates every global section at `x`. -/
theorem ker_eq_globalVanishingIdeal_iff (x : X)
    (φ : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :
    RingHom.ker φ = globalVanishingIdeal I X x ↔ ∀ s, φ s = s ⟨x, trivial⟩ := by
  refine ⟨fun h s ↦ ?_, fun h ↦ Ideal.ext fun s ↦ ?_⟩
  · have hmem : s - algebraMap ℂ _ (φ s) ∈ globalVanishingIdeal I X x :=
      h ▸ φ.sub_algebraMap_apply_mem_ker s
    rw [mem_globalVanishingIdeal_iff, sub_apply, algebraMap_apply, sub_eq_zero] at hmem
    exact hmem.symm
  · rw [RingHom.mem_ker, h s, mem_globalVanishingIdeal_iff]

/-- Under `algHomEquivIdealFinrankQuotientEqOne`, the character attached to
`globalVanishingIdeal I X x` evaluates global sections at `x`. -/
@[simp]
theorem algHomEquivIdealFinrankQuotientEqOne_symm_globalVanishingIdeal_apply (x : X)
    (s : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    (algHomEquivIdealFinrankQuotientEqOne ℂ
      ((holomorphicStructureSheaf I X).obj.obj (op ⊤))).symm
      ⟨globalVanishingIdeal I X x, finrank_quotient_globalVanishingIdeal I X x⟩ s =
      s ⟨x, trivial⟩ := by
  refine (ker_eq_globalVanishingIdeal_iff I X x _).mp ?_ s
  exact ker_algHomEquivIdealFinrankQuotientEqOne_symm _

/-- The intersection of all point-vanishing ideals of `𝒪_X(⊤)` is zero. -/
@[simp]
theorem iInf_globalVanishingIdeal :
    (⨅ x : X, globalVanishingIdeal I X x) = ⊥ := by
  refine eq_bot_iff.mpr fun s hs ↦ Ideal.mem_bot.mpr ?_
  ext ⟨x, _⟩
  rw [Ideal.mem_iInf] at hs
  exact ((mem_globalVanishingIdeal_iff I X x s).mp (hs x)).trans (zero_apply ⟨x, trivial⟩).symm

/-- The Jacobson radical of the ring `𝒪_X(⊤)` of global holomorphic sections vanishes, without any
nonemptiness or manifold regularity assumption on `X`. -/
@[simp]
theorem ringJacobson_top :
    Ring.jacobson ((holomorphicStructureSheaf I X).obj.obj (op ⊤)) = ⊥ := by
  rw [TauCeti.Ring.jacobson_eq_bot_iff_forall_ne_zero_exists_isPrimitive_notMem]
  intro s hs
  have hex : ∃ x : (⊤ : Opens X), s x ≠ 0 := by
    by_contra! h
    exact hs (ext fun x ↦ (h x).trans (zero_apply x).symm)
  obtain ⟨⟨x, _⟩, hx⟩ := hex
  refine ⟨globalVanishingIdeal I X x,
    (Ideal.isPrimitive_iff_isMaximal _).mpr inferInstance, ?_⟩
  rwa [mem_globalVanishingIdeal_iff]

/-- The Jacobson radical of the zero ideal of `𝒪_X(⊤)` is zero, without any nonemptiness or
manifold regularity assumption on `X`. -/
theorem jacobson_bot_top :
    (⊥ : Ideal ((holomorphicStructureSheaf I X).obj.obj (op ⊤))).jacobson = ⊥ :=
  Ideal.jacobson_bot.trans (ringJacobson_top I X)

end PointVanishing

section Separation

/-- On any complex normed space `E`, point-vanishing ideals of `𝒪_E(⊤)` separate points. -/
theorem globalVanishingIdeal_modelSpace_injective (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] :
    Function.Injective (globalVanishingIdeal 𝓘(ℂ, E) E) := by
  intro x y hxy
  by_contra hne
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_separating_of_ne (R := ℂ) hne
  let s : (holomorphicStructureSheaf 𝓘(ℂ, E) E).obj.obj (op ⊤) :=
    ofContMDiff (fun z : (⊤ : Opens E) ↦ ℓ z.val - ℓ y)
      ((ℓ.contMDiff.comp contMDiff_subtypeVal).sub contMDiff_const)
  have hy : s ∈ globalVanishingIdeal 𝓘(ℂ, E) E y := by
    rw [mem_globalVanishingIdeal_iff]
    exact (ofContMDiff_apply _ _ ⟨y, trivial⟩).trans (sub_self (ℓ y))
  have hx : s ∈ globalVanishingIdeal 𝓘(ℂ, E) E x := hxy.symm ▸ hy
  rw [mem_globalVanishingIdeal_iff] at hx
  exact hℓ (sub_eq_zero.mp ((ofContMDiff_apply _ _ ⟨x, trivial⟩).symm.trans hx))

/-- On a finite-dimensional boundaryless Stein manifold `X`, the map sending `x` to
`globalVanishingIdeal I X x` is injective. -/
theorem globalVanishingIdeal_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
    [I.Boundaryless] (X : Type) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    [IsSteinManifold I X] :
    Function.Injective (globalVanishingIdeal I X) := by
  intro x y hxy
  by_contra hne
  obtain ⟨f, hf, hfne⟩ := IsSteinManifold.exists_mdifferentiable_apply_ne (I := I) hne
  let s : (holomorphicStructureSheaf I X).obj.obj (op ⊤) :=
    ofContMDiff (fun z : (⊤ : Opens X) ↦ f z.val - f y)
      ((hf.contMDiff.comp contMDiff_subtypeVal).sub contMDiff_const)
  have hy : s ∈ globalVanishingIdeal I X y := by
    rw [mem_globalVanishingIdeal_iff]
    exact (ofContMDiff_apply _ _ ⟨y, trivial⟩).trans (sub_self (f y))
  have hx : s ∈ globalVanishingIdeal I X x := hxy.symm ▸ hy
  rw [mem_globalVanishingIdeal_iff] at hx
  exact hfne (sub_eq_zero.mp ((ofContMDiff_apply _ _ ⟨x, trivial⟩).symm.trans hx))

end Separation

section ComplexPlane

/-- Bundle an entire function `f : ℂ → ℂ` analytic at every point as a global section of
`holomorphicStructureSheaf 𝓘(ℂ) ℂ`. -/
private def entireSection (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) :
    (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤) :=
  ofContMDiff (fun z : (⊤ : Opens ℂ) ↦ f z.val) fun z ↦
    (contMDiffAt_modelSpace_omega_iff_analyticAt.mpr (hf z.val)).comp z
      contMDiff_subtypeVal.contMDiffAt

@[simp]
private theorem entireSection_apply (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (z : (⊤ : Opens ℂ)) :
    entireSection f hf z = f z.val :=
  ofContMDiff_apply _ _ z

/-- The ideal of entire functions in `𝒪(ℂ)` vanishing at all but finitely many integers. -/
def cofiniteIntGlobalIdeal :
    Ideal ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤)) where
  carrier := {s | {n : ℤ | s ⟨(n : ℂ), trivial⟩ ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {s t} hs ht := (hs.union ht).subset fun n hn ↦ by
    rw [Set.mem_ofPred_eq, add_apply] at hn
    by_contra h
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or, not_ne_iff, not_ne_iff] at h
    exact hn (by rw [h.1, h.2, add_zero])
  smul_mem' c {s} hs := hs.subset fun n hn hs0 ↦
    hn (by rw [smul_eq_mul, mul_apply, hs0, mul_zero])

/-- Membership in `cofiniteIntGlobalIdeal` means vanishing outside a finite set of integers. -/
@[simp]
theorem mem_cofiniteIntGlobalIdeal_iff
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤)) :
    s ∈ cofiniteIntGlobalIdeal ↔ {n : ℤ | s ⟨(n : ℂ), trivial⟩ ≠ 0}.Finite :=
  Iff.rfl

/-- The ideal of entire functions vanishing at cofinitely many integers is proper, since `ℤ` is
infinite. -/
theorem cofiniteIntGlobalIdeal_ne_top :
    cofiniteIntGlobalIdeal ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one, mem_cofiniteIntGlobalIdeal_iff]
  simp [Set.infinite_univ]

private theorem deriv_sin_mul_pi_int_ne_zero (n : ℤ) :
    deriv (fun w : ℂ ↦ Complex.sin (w * Real.pi)) (n : ℂ) ≠ 0 := by
  have hd : deriv (Complex.sin ∘ fun w : ℂ ↦ w * Real.pi) (n : ℂ) =
      Complex.cos ((n : ℂ) * Real.pi) * Real.pi := by
    rw [deriv_comp (n : ℂ) Complex.differentiableAt_sin (by fun_prop), Complex.deriv_sin,
      deriv_mul_const_field, deriv_id'', one_mul]
  rw [Function.comp_def] at hd
  rw [hd]
  have hcos : Complex.cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      Real.cos_int_mul_pi, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]
  rw [hcos]
  exact mul_ne_zero (zpow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- For every `a : ℂ`, `cofiniteIntGlobalIdeal` is not contained in the point-vanishing ideal at
`a`: when `a ∉ ℤ` it contains `z ↦ sin(π z)`, and when `a = n` for `n : ℤ` it contains the entire
difference quotient `dslope (z ↦ sin(π z)) n`, neither of which vanishes at `a`. -/
theorem not_cofiniteIntGlobalIdeal_le_globalVanishingIdeal (a : ℂ) :
    ¬ cofiniteIntGlobalIdeal ≤ globalVanishingIdeal 𝓘(ℂ) ℂ a := by
  let g : ℂ → ℂ := fun z ↦ Complex.sin (z * Real.pi)
  have hg (z : ℂ) : AnalyticAt ℂ g z :=
    Complex.analyticAt_sin.comp (analyticAt_id.mul analyticAt_const)
  intro hle
  by_cases ha : a ∈ range (Int.cast : ℤ → ℂ)
  · obtain ⟨n, rfl⟩ := ha
    let s := entireSection (dslope g (n : ℂ)) fun z ↦ (hg z).dslope (n : ℂ)
    have hs : s ∈ cofiniteIntGlobalIdeal := by
      rw [mem_cofiniteIntGlobalIdeal_iff]
      refine (finite_singleton n).subset fun m hm ↦ mem_singleton_iff.mpr ?_
      by_contra hmn
      refine hm ?_
      rw [entireSection_apply, dslope_of_ne g (Int.cast_injective.ne hmn), slope_def_module]
      simp [g, Complex.sin_int_mul_pi]
    have hsa := (mem_globalVanishingIdeal_iff 𝓘(ℂ) ℂ (n : ℂ) s).mp (hle hs)
    rw [entireSection_apply, dslope_same] at hsa
    exact deriv_sin_mul_pi_int_ne_zero n hsa
  · let s := entireSection g hg
    have hs : s ∈ cofiniteIntGlobalIdeal := by
      rw [mem_cofiniteIntGlobalIdeal_iff]
      refine finite_empty.subset fun m hm ↦ False.elim (hm ?_)
      rw [entireSection_apply]
      exact Complex.sin_int_mul_pi m
    have hsa := (mem_globalVanishingIdeal_iff 𝓘(ℂ) ℂ a s).mp (hle hs)
    rw [entireSection_apply] at hsa
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsa
    exact ha ⟨k, (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hk).symm⟩

/-- **Existence of non-evaluation maximal ideals of `𝒪(ℂ)`.** The algebra of entire functions
admits a maximal ideal different from `globalVanishingIdeal 𝓘(ℂ) ℂ a` for every `a : ℂ`. -/
theorem exists_isMaximal_ne_globalVanishingIdeal_complex :
    ∃ M : Ideal ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤)),
      M.IsMaximal ∧ ∀ a : ℂ, M ≠ globalVanishingIdeal 𝓘(ℂ) ℂ a := by
  obtain ⟨M, hM, hle⟩ := cofiniteIntGlobalIdeal.exists_le_maximal cofiniteIntGlobalIdeal_ne_top
  exact ⟨M, hM, fun a hMa ↦
    not_cofiniteIntGlobalIdeal_le_globalVanishingIdeal a (hMa ▸ hle)⟩

end ComplexPlane

end TauCeti.holomorphicStructureSheaf
