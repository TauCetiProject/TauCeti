/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Vanishing
public import TauCeti.RingTheory.Ideal.CodimensionOne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Character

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
(`algHomEquivIdealFinrankQuotientEqOne_symm_globalVanishingIdeal`,
`ker_eq_globalVanishingIdeal_iff`). On any complex normed space, and on any finite-dimensional
boundaryless Stein manifold, the assignment `x ↦ globalVanishingIdeal I X x` is injective
(`globalVanishingIdeal_modelSpace_injective`, `globalVanishingIdeal_injective`). In the Stein case
this holds because global sections separate points (`exists_apply_ne_of_isSteinManifold`).

Because every nonzero global section is nonzero at some point, the intersection of all
point-vanishing ideals is zero (`iInf_globalVanishingIdeal`), and hence the Jacobson radical of
`𝒪_X(⊤)` vanishes (`ringJacobson_eq_bot`).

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
    Ideal ((holomorphicStructureSheaf I X).obj.obj (op ⊤)) :=
  RingHom.ker (evalTopAlgHom I X x : _ →+* ℂ)

/-- The kernel of global evaluation at `x` is the point-vanishing ideal at `x`. -/
@[simp]
theorem ker_evalTopAlgHom (x : X) :
    RingHom.ker (evalTopAlgHom I X x : _ →+* ℂ) = globalVanishingIdeal I X x :=
  (rfl)

/-- A global holomorphic section belongs to `globalVanishingIdeal I X x` if and only if it vanishes
at `x`. -/
@[simp]
theorem mem_globalVanishingIdeal_iff (x : X)
    (s : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    s ∈ globalVanishingIdeal I X x ↔ s ⟨x, trivial⟩ = 0 := by
  rw [globalVanishingIdeal, RingHom.mem_ker, AlgHom.coe_toRingHom, evalTopAlgHom_apply]

/-- Pulling back the stalk evaluation kernel at `x` along the global germ map gives
`globalVanishingIdeal I X x`. -/
@[simp]
theorem comap_germ_ker_eval (x : X) (hx : x ∈ (⊤ : Opens X)) :
    Ideal.comap ((holomorphicStructureSheaf I X).presheaf.germ ⊤ x hx).hom
      (RingHom.ker (eval I X x)) = globalVanishingIdeal I X x := by
  rw [RingHom.comap_ker, eval_comp_germ, ← evalTopAlgHom_def, ker_evalTopAlgHom]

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
  rw [← ker_evalTopAlgHom I X x, RingHom.comap_ker, evalTopAlgHom_toRingHom_comp_precompTop,
    ker_evalTopAlgHom]

/-- The quotient of `𝒪_X(⊤)` by the ideal of sections vanishing at `x` has complex dimension
one. -/
@[simp]
theorem finrank_quotient_globalVanishingIdeal (x : X) :
    Module.finrank ℂ
      ((holomorphicStructureSheaf I X).obj.obj (op ⊤) ⧸ globalVanishingIdeal I X x) = 1 :=
  (evalTopAlgHom I X x).finrank_quotient_ker

/-- Constant sections identify `ℂ` bijectively with the quotient of global holomorphic sections by
`globalVanishingIdeal I X x`. -/
theorem bijective_algebraMap_quotient_globalVanishingIdeal (x : X) :
    Function.Bijective
      (algebraMap ℂ ((holomorphicStructureSheaf I X).obj.obj (op ⊤) ⧸
        globalVanishingIdeal I X x)) :=
  Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (finrank_quotient_globalVanishingIdeal I X x)

/-- Point-vanishing ideals of global holomorphic sections are maximal ideals. -/
instance isMaximal_globalVanishingIdeal (x : X) :
    (globalVanishingIdeal I X x).IsMaximal :=
  Ideal.isMaximal_of_finrank_quotient_eq_one (finrank_quotient_globalVanishingIdeal I X x)

/-- Evaluation at `x` identifies the quotient `𝒪_X(⊤) ⧸ globalVanishingIdeal I X x` with `ℂ` as a
`ℂ`-algebra. -/
def quotientGlobalVanishingIdealAlgEquiv (x : X) :
    ((holomorphicStructureSheaf I X).obj.obj (op ⊤) ⧸ globalVanishingIdeal I X x) ≃ₐ[ℂ] ℂ :=
  Ideal.quotientKerAlgEquivOfRightInverse (evalTopAlgHom I X x).commutes

/-- The inverse of `quotientGlobalVanishingIdealAlgEquiv` embeds scalars via `algebraMap`. -/
@[simp]
theorem quotientGlobalVanishingIdealAlgEquiv_symm_apply (x : X) (c : ℂ) :
    (quotientGlobalVanishingIdealAlgEquiv I X x).symm c =
      algebraMap ℂ
        ((holomorphicStructureSheaf I X).obj.obj (op ⊤) ⧸ globalVanishingIdeal I X x) c :=
  (quotientGlobalVanishingIdealAlgEquiv I X x).symm.commutes c

/-- On the residue class of a global section `s`, `quotientGlobalVanishingIdealAlgEquiv` evaluates
`s` at `x`. -/
@[simp]
theorem quotientGlobalVanishingIdealAlgEquiv_mk (x : X)
    (s : (holomorphicStructureSheaf I X).obj.obj (op ⊤)) :
    quotientGlobalVanishingIdealAlgEquiv I X x
      (Ideal.Quotient.mk (globalVanishingIdeal I X x) s) = s ⟨x, trivial⟩ :=
  (Ideal.kerLiftAlg_mk (evalTopAlgHom I X x) s).trans (evalTopAlgHom_apply I X x s)

/-- A `ℂ`-algebra character `φ : 𝒪_X(⊤) →ₐ[ℂ] ℂ` has kernel `globalVanishingIdeal I X x` if and
only if `φ` is the evaluation map at `x`. -/
@[simp]
theorem ker_eq_globalVanishingIdeal_iff (x : X)
    (φ : (holomorphicStructureSheaf I X).obj.obj (op ⊤) →ₐ[ℂ] ℂ) :
    RingHom.ker (φ : _ →+* ℂ) = globalVanishingIdeal I X x ↔ φ = evalTopAlgHom I X x :=
  (AlgHom.ker_injective_of_surjective Function.surjective_id).eq_iff

/-- Under `algHomEquivIdealFinrankQuotientEqOne`, the character attached to
`globalVanishingIdeal I X x` evaluates global sections at `x`. -/
@[simp]
theorem algHomEquivIdealFinrankQuotientEqOne_symm_globalVanishingIdeal (x : X) :
    (algHomEquivIdealFinrankQuotientEqOne ℂ
      ((holomorphicStructureSheaf I X).obj.obj (op ⊤))).symm
      ⟨globalVanishingIdeal I X x, finrank_quotient_globalVanishingIdeal I X x⟩ =
      evalTopAlgHom I X x :=
  algHomEquivIdealFinrankQuotientEqOne_symm_ker (evalTopAlgHom I X x)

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
theorem ringJacobson_eq_bot :
    Ring.jacobson ((holomorphicStructureSheaf I X).obj.obj (op ⊤)) = ⊥ := by
  refine le_bot_iff.mp ?_
  rw [← iInf_globalVanishingIdeal I X]
  exact le_iInf fun x ↦ Ring.jacobson_le_of_isMaximal (globalVanishingIdeal I X x)

end PointVanishing

section Separation

/-- On any complex normed space `E`, point-vanishing ideals of `𝒪_E(⊤)` separate points. -/
theorem globalVanishingIdeal_modelSpace_injective (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] :
    Function.Injective (globalVanishingIdeal 𝓘(ℂ, E) E) := fun x y hxy ↦
  evalTopAlgHom_injective ((ker_eq_globalVanishingIdeal_iff 𝓘(ℂ, E) E y _).mp
    ((ker_evalTopAlgHom 𝓘(ℂ, E) E x).trans hxy))

section Stein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]

/-- On a finite-dimensional boundaryless Stein manifold `X`, any two distinct points are separated
by a global section of `holomorphicStructureSheaf I X`. -/
theorem exists_apply_ne_of_isSteinManifold {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] [IsSteinManifold I X] {x y : X} (hxy : x ≠ y) :
    ∃ s : (holomorphicStructureSheaf I X).obj.obj (op ⊤), s ⟨x, trivial⟩ ≠ s ⟨y, trivial⟩ := by
  obtain ⟨f, hf, hne⟩ := IsSteinManifold.exists_mdifferentiable_apply_ne (I := I) hxy
  refine ⟨ofContMDiff (fun z : (⊤ : Opens X) ↦ f z.val) (hf.contMDiff.comp contMDiff_subtypeVal),
    ?_⟩
  rwa [ofContMDiff_apply, ofContMDiff_apply]

/-- On a finite-dimensional boundaryless Stein manifold `X`, the map sending `x` to
`globalVanishingIdeal I X x` is injective. -/
theorem globalVanishingIdeal_injective (X : Type) [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] [IsSteinManifold I X] :
    Function.Injective (globalVanishingIdeal I X) := by
  intro x y hxy
  by_contra hne
  obtain ⟨s, hs⟩ := exists_apply_ne_of_isSteinManifold I hne
  have heval : evalTopAlgHom I X x = evalTopAlgHom I X y :=
    (ker_eq_globalVanishingIdeal_iff I X y _).mp ((ker_evalTopAlgHom I X x).trans hxy)
  have h := congrArg (fun φ ↦ φ s) heval
  rw [evalTopAlgHom_apply, evalTopAlgHom_apply] at h
  exact hs h

end Stein

end Separation

section ComplexPlane

/-- The ideal of entire functions in `𝒪(ℂ)` vanishing at all but finitely many integers. -/
def cofiniteIntGlobalIdeal :
    Ideal ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤)) :=
  RingHom.ker <| (Filter.Germ.coeRingHom Filter.cofinite).comp
    (RingHom.pi fun n : ℤ ↦ (evalTopAlgHom 𝓘(ℂ) ℂ (n : ℂ) : _ →+* ℂ))

/-- Membership in `cofiniteIntGlobalIdeal` means vanishing outside a finite set of integers. -/
@[simp]
theorem mem_cofiniteIntGlobalIdeal_iff
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj (op ⊤)) :
    s ∈ cofiniteIntGlobalIdeal ↔ {n : ℤ | s ⟨(n : ℂ), trivial⟩ ≠ 0}.Finite := by
  rw [cofiniteIntGlobalIdeal, RingHom.mem_ker, RingHom.comp_apply, Filter.Germ.coe_coeRingHom,
    ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  simp only [Filter.EventuallyEq, Filter.eventually_cofinite, RingHom.pi_apply,
    AlgHom.coe_toRingHom, evalTopAlgHom_apply, Pi.zero_apply]

/-- The ideal of entire functions vanishing at cofinitely many integers is proper, since `ℤ` is
infinite. -/
theorem cofiniteIntGlobalIdeal_ne_top :
    cofiniteIntGlobalIdeal ≠ ⊤ :=
  RingHom.ker_ne_top _

/-- For every `a : ℂ`, some member of `cofiniteIntGlobalIdeal` is nonzero at `a`, so the ideal is
not contained in the point-vanishing ideal at `a`. -/
theorem not_cofiniteIntGlobalIdeal_le_globalVanishingIdeal (a : ℂ) :
    ¬ cofiniteIntGlobalIdeal ≤ globalVanishingIdeal 𝓘(ℂ) ℂ a := by
  let g : ℂ → ℂ := fun z ↦ Complex.sin (z * Real.pi)
  have hg (z : ℂ) : AnalyticAt ℂ g z :=
    Complex.analyticAt_sin.comp (analyticAt_id.mul analyticAt_const)
  intro hle
  by_cases ha : a ∈ range (Int.cast : ℤ → ℂ)
  · obtain ⟨n, rfl⟩ := ha
    let s := ofAnalyticOnNhd (U := ⊤) (dslope g (n : ℂ)) fun z _ ↦ (hg z).dslope (n : ℂ)
    have hsz (z : ℂ) : s ⟨z, trivial⟩ = dslope g n z := ofAnalyticOnNhd_apply _ _ _
    have hs : s ∈ cofiniteIntGlobalIdeal := by
      rw [mem_cofiniteIntGlobalIdeal_iff]
      refine (finite_singleton n).subset fun m hm ↦ mem_singleton_iff.mpr ?_
      by_contra hmn
      refine hm ?_
      rw [hsz, dslope_of_ne g (Int.cast_injective.ne hmn), slope_eq_zero_iff]
      simp [g, Complex.sin_int_mul_pi]
    have hsa := (mem_globalVanishingIdeal_iff 𝓘(ℂ) ℂ (n : ℂ) s).mp (hle hs)
    rw [hsz, dslope_same] at hsa
    have hd : HasDerivAt g ((Real.pi : ℂ) * (-1) ^ n) (n : ℂ) := by
      simpa only [g, mul_comm] using Complex.hasDerivAt_sin_pi_mul_intCast n
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (zpow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) (hd.deriv.symm.trans hsa)
  · let s := ofAnalyticOnNhd (U := ⊤) g fun z _ ↦ hg z
    have hsz (z : ℂ) : s ⟨z, trivial⟩ = g z := ofAnalyticOnNhd_apply _ _ _
    have hs : s ∈ cofiniteIntGlobalIdeal := by
      rw [mem_cofiniteIntGlobalIdeal_iff]
      refine finite_empty.subset fun m hm ↦ False.elim (hm ?_)
      rw [hsz]
      exact Complex.sin_int_mul_pi m
    have hsa := (mem_globalVanishingIdeal_iff 𝓘(ℂ) ℂ a s).mp (hle hs)
    rw [hsz] at hsa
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
