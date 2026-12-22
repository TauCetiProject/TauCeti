/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Operator.Splitting.Family
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.Topology.Algebra.Module.Complement
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Finite stabilization of Fredholm families

A Fredholm operator becomes surjective after adjoining a finite-dimensional subspace
of its target to its domain. The subspace can be taken inside any dense subspace of the
target, so in Cauchy–Riemann gluing it can be spanned by smooth compactly supported
sections. If the range of a Fredholm operator `T` and the span of a set `S` are together dense,
finitely many vectors `vᵢ` of `S` already make `(x, c) ↦ T x + ∑ cᵢ vᵢ` onto
(`ContinuousLinearMap.IsFredholm.exists_surjective_coprod_fintypeLinearCombination_of_dense`),
the form in which transversality arguments enlarge a Fredholm operator by finitely many
parameter directions. For a continuous operator family one subspace works throughout a
neighbourhood.
A fixed projection onto the stabilized kernel at the base point gives invertible paired
coordinates throughout a smaller neighbourhood.

`ContinuousLinearMap.kernelHomeomorph` then gives product charts on the stabilized
kernel locus with its subspace topology. Their fibre maps are linear, and
`ContinuousLinearMap.contDiffAt_kerSection` gives their inverse parametrizations the
regularity of a smooth operator family. In particular the stabilized kernel dimension
is locally constant, even when the original kernel dimension jumps. These are the
local finite-dimensional kernel models used in determinant line bundles.

Wherever the cokernel keeps its dimension at the base point, the stabilizer remains an exact
topological complement of the range, and the projection onto it along the range varies with the
family; see `ContinuousLinearMap.isTopCompl_of_isInvertible_prod_coprod` and
`ContinuousLinearMap.contDiffAt_snd_comp_kerSection_coprod`.

An invertible operator has the kernel chart with zero stabilization and coordinate spaces
(`ContinuousLinearMap.IsInvertible.prod_coprod_of_subsingleton`). Two kernel charts give a
chart of the composite via `ContinuousLinearMap.compKerCoord` and
`ContinuousLinearMap.IsInvertible.prod_coprod_compKerCoord`. The coordinate varies continuously
with the first operator (`ContinuousWithinAt.compKerCoord`).

Surjective stabilizations also compute indices. If `D₁` and `D₂` become onto after adjoining
`S₁` and `S₂`, and an operator `D` becomes onto after adjoining `S₁ × S₂` with a stabilized kernel
of the combined dimension, then `D` is Fredholm of index `ind D₁ + ind D₂`
(`ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod`). This is how index
additivity under gluing is proved.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix A.2 (Fredholm operators and determinant lines).
-/

public section

open Function Set Topology
open Submodule (IsTopCompl)

namespace ContinuousLinearMap

section Subsingleton

variable {𝕜 E Λ F G : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [Subsingleton Λ] [AddCommMonoid F]
  [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F] [AddCommMonoid G] [Module 𝕜 G]
  [TopologicalSpace G] [Subsingleton G]

/-- **The zero kernel chart.** An invertible operator has a kernel chart with zero stabilization
space and zero coordinate space: the pair `((T.coprod D₂).prod q)` is then `T` itself, up to the
zero factors. -/
theorem IsInvertible.prod_coprod_of_subsingleton {T : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F}
    {q : E × Λ →L[𝕜] G} (hT : T.IsInvertible) : ((T.coprod D₂).prod q).IsInvertible := by
  obtain ⟨e, rfl⟩ := hT
  let z : Λ ≃L[𝕜] G :=
    { LinearEquiv.ofSubsingleton Λ G with
      continuous_toFun := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
      continuous_invFun := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _ }
  refine ⟨e.prodCongr z, ContinuousLinearMap.ext fun ⟨x, l⟩ ↦ Prod.ext ?_ (Subsingleton.elim _ _)⟩
  simp [Subsingleton.elim l 0]

end Subsingleton

section Coordinate

/-! ### The composite kernel coordinate -/

variable {𝕜 E F P Λ₁ Λ₂ G₁ G₂ : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
  [AddCommMonoid P] [Module 𝕜 P] [TopologicalSpace P] [ContinuousAdd P] [AddCommMonoid Λ₁]
  [Module 𝕜 Λ₁] [TopologicalSpace Λ₁] [AddCommMonoid Λ₂] [Module 𝕜 Λ₂] [TopologicalSpace Λ₂]
  [AddCommMonoid G₁] [Module 𝕜 G₁] [TopologicalSpace G₁] [AddCommMonoid G₂] [Module 𝕜 G₂]
  [TopologicalSpace G₂]
  {f : E →L[𝕜] F} {D₁ : Λ₁ →L[𝕜] F} {q₁ : E × Λ₁ →L[𝕜] G₁}
  {g : F →L[𝕜] P} {D₂ : Λ₂ →L[𝕜] P} {q₂ : F × Λ₂ →L[𝕜] G₂}

variable (f D₁ q₁ q₂) in
/-- **The kernel coordinate of a composite of kernel charts.** Kernel coordinates
`q₁ : E × Λ₁ → G₁` and `q₂ : F × Λ₂ → G₂` of stabilizations of `f` by `D₁` and of `g` by `D₂`
give the coordinate `(x, (l₁, l₂)) ↦ (q₁ (x, l₁), q₂ (f x + D₁ l₁, l₂))` of the stabilization of
`g ∘ f` by `(l₁, l₂) ↦ g (D₁ l₁) + D₂ l₂`. -/
def compKerCoord : E × (Λ₁ × Λ₂) →L[𝕜] G₁ × G₂ :=
  (q₁ ∘L (ContinuousLinearMap.id 𝕜 E).prodMap (fst 𝕜 Λ₁ Λ₂)).prod
    (q₂ ∘L ((f.coprod D₁ ∘L (ContinuousLinearMap.id 𝕜 E).prodMap (fst 𝕜 Λ₁ Λ₂)).prod
      (snd 𝕜 Λ₁ Λ₂ ∘L snd 𝕜 E (Λ₁ × Λ₂))))

@[simp]
theorem compKerCoord_apply (x : E) (l : Λ₁ × Λ₂) :
    compKerCoord f D₁ q₁ q₂ (x, l) = (q₁ (x, l.1), q₂ (f x + D₁ l.1, l.2)) :=
  (rfl)

/-- **The composite of kernel charts is a kernel chart.** If `(D₁, q₁)` is a kernel chart of `f`
and `(D₂, q₂)` one of `g`, then the stabilizer `(l₁, l₂) ↦ g (D₁ l₁) + D₂ l₂` with the coordinate
`ContinuousLinearMap.compKerCoord f D₁ q₁ q₂` is a kernel chart of `g ∘ f`: up to reordering the
factors, its pair is the pair of `g` applied after the pair of `f`. -/
theorem IsInvertible.prod_coprod_compKerCoord (h₁ : ((f.coprod D₁).prod q₁).IsInvertible)
    (h₂ : ((g.coprod D₂).prod q₂).IsInvertible) :
    (((g ∘L f).coprod ((g ∘L D₁).coprod D₂)).prod (compKerCoord f D₁ q₁ q₂)).IsInvertible := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  -- Apply the first chart, then place its coordinate last so the second chart can act.
  let first := (ContinuousLinearEquiv.prodAssoc 𝕜 E Λ₁ Λ₂).symm.trans
    (e₁.prodCongr (ContinuousLinearEquiv.refl 𝕜 Λ₂))
  let reorder := (ContinuousLinearEquiv.prodAssoc 𝕜 F G₁ Λ₂).trans
    (((ContinuousLinearEquiv.refl 𝕜 F).prodCongr (ContinuousLinearEquiv.prodComm 𝕜 G₁ Λ₂)).trans
      (ContinuousLinearEquiv.prodAssoc 𝕜 F Λ₂ G₁).symm)
  let second := e₂.prodCongr (ContinuousLinearEquiv.refl 𝕜 G₁)
  let finish := (ContinuousLinearEquiv.prodAssoc 𝕜 P G₂ G₁).trans
    ((ContinuousLinearEquiv.refl 𝕜 P).prodCongr (ContinuousLinearEquiv.prodComm 𝕜 G₂ G₁))
  refine ⟨first.trans (reorder.trans (second.trans finish)), ?_⟩
  refine ContinuousLinearMap.ext fun ⟨x, ⟨l₁, l₂⟩⟩ ↦ ?_
  have h₁ := DFunLike.congr_fun he₁ (x, l₁)
  simp only [ContinuousLinearEquiv.coe_coe] at h₁
  have h₂ := DFunLike.congr_fun he₂ (f x + D₁ l₁, l₂)
  simp only [ContinuousLinearEquiv.coe_coe] at h₂
  simp [first, reorder, second, finish, h₁, h₂, map_add, add_assoc]

end Coordinate

section Continuity

/-! ### Continuity of the composite coordinate -/

variable {𝕜 X E F Λ₁ Λ₂ G₁ G₂ : Type*} [NormedField 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
  [AddCommGroup Λ₁] [Module 𝕜 Λ₁] [TopologicalSpace Λ₁]
  [AddCommGroup Λ₂] [Module 𝕜 Λ₂] [TopologicalSpace Λ₂]
  [AddCommGroup G₁] [Module 𝕜 G₁] [TopologicalSpace G₁]
  [IsTopologicalAddGroup G₁] [ContinuousConstSMul 𝕜 G₁]
  [AddCommGroup G₂] [Module 𝕜 G₂] [TopologicalSpace G₂]
  [IsTopologicalAddGroup G₂] [ContinuousConstSMul 𝕜 G₂]

/-- The composite kernel coordinate depends continuously on the first operator for the
topology of bounded convergence. Only composition with fixed maps is needed. -/
theorem _root_.ContinuousWithinAt.compKerCoord {f : X → E →L[𝕜] F} {s : Set X} {x₀ : X}
    {D₁ : Λ₁ →L[𝕜] F} {q₁ : E × Λ₁ →L[𝕜] G₁} {q₂ : F × Λ₂ →L[𝕜] G₂}
    (hf : ContinuousWithinAt f s x₀) :
    ContinuousWithinAt (fun x ↦ compKerCoord (f x) D₁ q₁ q₂) s x₀ := by
  let π := fst 𝕜 E (Λ₁ × Λ₂)
  let Q := q₂ ∘L inl 𝕜 F Λ₂
  have h : ContinuousWithinAt (fun x ↦ Q ∘L (f x ∘L π)) s x₀ :=
    (Q.postcomp (E × (Λ₁ × Λ₂))).continuous.continuousAt.comp_continuousWithinAt
      ((π.precomp F).continuous.continuousAt.comp_continuousWithinAt hf)
  -- Split off the variable part after applying q₂, avoiding extra hypotheses on Λ₂.
  let c := ContinuousLinearMap.compKerCoord 0 D₁ q₁ q₂
  have hc := (prodL 𝕜).continuous.continuousAt.comp_continuousWithinAt
    ((continuousWithinAt_const (b := fst 𝕜 G₁ G₂ ∘L c)).prodMk
      (h.add (continuousWithinAt_const (b := snd 𝕜 G₁ G₂ ∘L c))))
  convert hc using 1
  funext x
  refine ContinuousLinearMap.ext fun ⟨y, l⟩ ↦ ?_
  simp [π, Q, c, ← map_add]

end Continuity

section Dense

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]

/-- **Stabilizers inside a dense subspace.** A Fredholm operator `T` has a finite-dimensional
stabilizer `S` inside any dense subspace `D` of its target: `S` is a topological complement of the
range of `T`, so `(x, σ) ↦ T x + σ` is onto, with kernel `ker T × {0}`. -/
theorem IsFredholm.exists_le_isTopCompl_range_of_dense {T : E →L[𝕜] F} (hT : IsFredholm T)
    {D : Submodule 𝕜 F} (hD : Dense (D : Set F)) :
    ∃ S ≤ D, FiniteDimensional 𝕜 S ∧ IsTopCompl T.range S ∧
      Surjective (T.coprod S.subtypeL) ∧ (T.coprod S.subtypeL).ker = T.ker.prod ⊥ := by
  have := hT.finite_coker
  obtain ⟨S, hSD, hS⟩ := Submodule.exists_le_isTopCompl_of_dense hT.isClosed_range hD
  refine ⟨S, hSD, (T.range.quotientEquivOfIsCompl S hS.isCompl).finiteDimensional, hS, ?_, ?_⟩
  · apply LinearMap.range_eq_top.mp
    rw [range_coprod, Submodule.toLinearMap_subtypeL, Submodule.range_subtype]
    exact hS.isCompl.sup_eq_top
  · rw [ker_coprod_of_disjoint_range (by
      rw [Submodule.toLinearMap_subtypeL, Submodule.range_subtype]; exact hS.isCompl.disjoint),
      Submodule.toLinearMap_subtypeL, Submodule.ker_subtype]

/-- **Finitely many directions make a Fredholm operator onto.** If `T : E → F` is Fredholm and the
range of `T` and the span of `S` together span a dense subspace of `F`, then finitely many vectors
`v₁, …, vₙ` of `S` make `(x, c) ↦ T x + ∑ cᵢ vᵢ` onto. -/
theorem IsFredholm.exists_surjective_coprod_fintypeLinearCombination_of_dense {T : E →L[𝕜] F}
    (hT : IsFredholm T) {S : Set F} (hS : Dense ((T.range ⊔ Submodule.span 𝕜 S :
      Submodule 𝕜 F) : Set F)) :
    ∃ (n : ℕ) (v : Fin n → F), (∀ i, v i ∈ S) ∧
      Surjective (T.coprod (Fintype.linearCombination 𝕜 v).toContinuousLinearMap) := by
  have := hT.finite_coker
  obtain ⟨n, v, hvS, hsurj⟩ := LinearMap.exists_surjective_coprod_fintypeLinearCombination (by
    simpa only [← sup_assoc, sup_idem] using Submodule.sup_eq_top_of_dense hT.isClosed_range hS)
  refine ⟨n, v, hvS, ?_⟩
  rwa [← coe_coe, coe_coprod, LinearMap.coe_toContinuousLinearMap]

end Dense

variable {𝕜 E F S : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup S] [NormedSpace 𝕜 S] [FiniteDimensional 𝕜 S]

/-- Adjoining finitely many domain directions preserves Fredholmness. No surjectivity
of the enlarged operator is required. -/
theorem IsFredholm.coprod_of_finiteDimensional {T : E →L[𝕜] F} (hT : IsFredholm T)
    (B : S →L[𝕜] F) : IsFredholm (T.coprod B) := by
  have hker : (fst 𝕜 E S).ker = (⊥ : Submodule 𝕜 E).prod ⊤ := by
    ext p
    simp
  have : FiniteDimensional 𝕜 (fst 𝕜 E S).ker := by
    rw [hker]
    exact (Submodule.prodEquiv (⊥ : Submodule 𝕜 E) (⊤ : Submodule 𝕜 S)).symm.finiteDimensional
  have hf : IsFredholm (fst 𝕜 E S) :=
    isQuotientMap_fst.isFredholm
      (closedComplemented_ker_of_rightInverse (fst 𝕜 E S) (inl 𝕜 E S) (fun _ ↦ rfl))
      inferInstance
  have hB : (B ∘L snd 𝕜 E S).toLinearMap.HasFiniteRange :=
    LinearMap.HasFiniteRange.of_finite_dom.comp_right _
  simpa only [comp_fst_add_comp_snd] using (hT.comp hf).add_hasFiniteRange hB

omit [CompleteSpace 𝕜] in
/-- **Kernel charts of a sum of stabilizers.** A kernel coordinate `q` of the stabilization of
`T` by `D₂` gives the kernel coordinate `(x, (l, l₃)) ↦ (q (x, l), l₃)` of its stabilization by
`D₂.coprod D₃`, for any further directions `D₃`. -/
theorem IsInvertible.prod_coprod_coprod {Λ Λ₃ G : Type*} [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ]
    [NormedAddCommGroup Λ₃] [NormedSpace 𝕜 Λ₃] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {T : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {q : E × Λ →L[𝕜] G}
    (h : ((T.coprod D₂).prod q).IsInvertible) (D₃ : Λ₃ →L[𝕜] F) :
    ((T.coprod (D₂.coprod D₃)).prod ((q.prodMap (ContinuousLinearMap.id 𝕜 Λ₃)) ∘L
      (ContinuousLinearEquiv.prodAssoc 𝕜 E Λ Λ₃).symm.toContinuousLinearMap)).IsInvertible := by
  obtain ⟨e, he⟩ := h
  have hA (w : F × G) : (T.coprod D₂) (e.symm w) = w.1 := by
    simpa using congrArg Prod.fst (congrArg (· (e.symm w)) he.symm)
  have hq (w : F × G) : q (e.symm w) = w.2 := by
    simpa using congrArg Prod.snd (congrArg (· (e.symm w)) he.symm)
  have he' (z : E × Λ) : e.symm ((T.coprod D₂) z, q z) = z := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact (congrArg (· z) he).symm
  -- The inverse solves `T x + D₂ l = y - D₃ l₃` and `q (x, l) = g` for `(x, l)`.
  let S : F × G × Λ₃ →L[𝕜] (F × G) × Λ₃ :=
    ((fst 𝕜 F (G × Λ₃) - D₃ ∘L snd 𝕜 G Λ₃ ∘L
        snd 𝕜 F (G × Λ₃)).prod
      (fst 𝕜 G Λ₃ ∘L snd 𝕜 F (G × Λ₃))).prod
      (snd 𝕜 G Λ₃ ∘L snd 𝕜 F (G × Λ₃))
  let inv : F × G × Λ₃ →L[𝕜] E × Λ × Λ₃ :=
    (ContinuousLinearEquiv.prodAssoc 𝕜 E Λ Λ₃).toContinuousLinearMap ∘L
      ((e.symm : F × G →L[𝕜] E × Λ).prodMap (ContinuousLinearMap.id 𝕜 Λ₃)) ∘L S
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap ((T.coprod (D₂.coprod D₃)).prod
    ((q.prodMap (ContinuousLinearMap.id 𝕜 Λ₃)) ∘L
      (ContinuousLinearEquiv.prodAssoc 𝕜 E Λ Λ₃).symm.toContinuousLinearMap)) inv
    (ContinuousLinearMap.ext fun w ↦ ?_) (ContinuousLinearMap.ext fun z ↦ ?_), rfl⟩
  · obtain ⟨y, g, m⟩ := w
    have h1 := hA (y - D₃ m, g)
    have h2 := hq (y - D₃ m, g)
    simp only [coprod_apply] at h1
    simp [inv, S, ← add_assoc, h1, h2]
  · obtain ⟨x, l, l₃⟩ := z
    have := he' (x, l)
    simp only [coprod_apply] at this
    simp [inv, S, ← add_assoc, this]

omit [CompleteSpace 𝕜] in
/-- **Kernel charts under a change of models.** A kernel coordinate `q` of the stabilization of `T`
by `D₂` stays a kernel coordinate after replacing the stabilizing space `Λ` and the coordinate
space `G` by isomorphic spaces `Λ'` and `G'`: the stabilization by `D₂ ∘ eΛ` paired with
`(x, l) ↦ eG (q (x, eΛ l))` is invertible. -/
theorem IsInvertible.prod_coprod_comp {Λ Λ' G G' : Type*} [NormedAddCommGroup Λ]
    [NormedSpace 𝕜 Λ] [NormedAddCommGroup Λ'] [NormedSpace 𝕜 Λ'] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
    {T : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {q : E × Λ →L[𝕜] G}
    (h : ((T.coprod D₂).prod q).IsInvertible) (eΛ : Λ' ≃L[𝕜] Λ) (eG : G ≃L[𝕜] G') :
    ((T.coprod (D₂ ∘L (eΛ : Λ' →L[𝕜] Λ))).prod
      ((eG : G →L[𝕜] G') ∘L q ∘L (ContinuousLinearMap.id 𝕜 E).prodMap (eΛ : Λ' →L[𝕜] Λ))
      ).IsInvertible := by
  have hcomp : (T.coprod (D₂ ∘L (eΛ : Λ' →L[𝕜] Λ))).prod
      ((eG : G →L[𝕜] G') ∘L q ∘L (ContinuousLinearMap.id 𝕜 E).prodMap (eΛ : Λ' →L[𝕜] Λ)) =
      ((ContinuousLinearEquiv.refl 𝕜 F).prodCongr eG : F × G →L[𝕜] F × G') ∘L
        ((T.coprod D₂).prod q) ∘L
        ((ContinuousLinearEquiv.refl 𝕜 E).prodCongr eΛ : E × Λ' →L[𝕜] E × Λ) := by
    ext <;> simp
  rw [hcomp]
  exact (IsInvertible.comp (isInvertible_equiv (f := (ContinuousLinearEquiv.refl 𝕜 F).prodCongr eG))
    h).comp (isInvertible_equiv (f := (ContinuousLinearEquiv.refl 𝕜 E).prodCongr eΛ))

variable [CompleteSpace E] [CompleteSpace F]
  {X : Type*} [TopologicalSpace X] {T : X → E →L[𝕜] F} {x₀ : X}

/-- **Stabilizing a Fredholm operator inside a dense subspace.** A Fredholm operator `T` between
Banach spaces has a stabilizer `S` inside any dense subspace `D` of the target, for instance a
space of smooth compactly supported sections: a finite-dimensional topological complement of the
range of `T`, for which the stabilized operator `(x, σ) ↦ T x + σ` has a bounded linear right
inverse `Q`. -/
theorem IsFredholm.exists_le_isTopCompl_rightInverse_coprod_of_dense {T : E →L[𝕜] F}
    (hT : IsFredholm T) {D : Submodule 𝕜 F} (hD : Dense (D : Set F)) :
    ∃ S : Submodule 𝕜 F, S ≤ D ∧ IsTopCompl S T.range ∧ FiniteDimensional 𝕜 S ∧
      ∃ Q : F →L[𝕜] E × S, (T.coprod S.subtypeL).comp Q = ContinuousLinearMap.id 𝕜 F := by
  obtain ⟨S, hSD, _, hS, hsurj, -⟩ := hT.exists_le_isTopCompl_range_of_dense hD
  have : IsClosed (S : Set F) := S.isClosed_of_finiteDimensional
  obtain ⟨Q, hQ⟩ := ((T.coprod S.subtypeL).exists_rightInverse_iff_closedComplemented_ker
    ((T.coprod S.subtypeL).isQuotientMap hsurj)).2
    (hT.coprod_of_finiteDimensional S.subtypeL).closedComplemented_ker
  exact ⟨S, hSD, hS.symm, inferInstance, Q, ContinuousLinearMap.ext hQ⟩

/-- A family continuous and Fredholm at one point admits a fixed finite-dimensional target
stabilizer and fixed kernel coordinate on a neighbourhood. The stabilizer can be chosen inside any
dense subspace `D` of the target, for instance a space of smooth compactly supported sections, and
it is then a topological complement of the range at the base point. Pairing the stabilized
operator with the coordinate is invertible on the neighbourhood. For continuous families,
`kernelHomeomorph` supplies actual local product charts, with model the finite-dimensional
stabilized kernel at the base point.
No Fredholm hypothesis is imposed away from the base point. At the parameters of the
neighbourhood where the cokernel keeps its dimension at the base point, the stabilizer stays an
exact complement of the range (`ContinuousLinearMap.isTopCompl_of_isInvertible_prod_coprod`). -/
theorem IsFredholm.exists_stabilization_kernel_coordinates (hT₀ : IsFredholm (T x₀))
    (hT : ContinuousAt T x₀) {D : Submodule 𝕜 F} (hD : Dense (D : Set F)) :
    ∃ S : Submodule 𝕜 F, S ≤ D ∧ IsTopCompl S (T x₀).range ∧ FiniteDimensional 𝕜 S ∧
      ∃ q : (E × S) →L[𝕜] ((T x₀).coprod S.subtypeL).ker,
        ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
          ∀ x ∈ U, (((T x).coprod S.subtypeL).prod q).IsInvertible := by
  obtain ⟨S, hSD, hS, _, Q, hQ⟩ := hT₀.exists_le_isTopCompl_rightInverse_coprod_of_dense hD
  have : IsClosed (S : Set F) := S.isClosed_of_finiteDimensional
  let A : X → (E × S) →L[𝕜] F := fun x ↦ (T x).coprod S.subtypeL
  have hsurj : Surjective (A x₀) := fun y ↦ ⟨Q y, DFunLike.congr_fun hQ y⟩
  have hfred : IsFredholm (A x₀) := hT₀.coprod_of_finiteDimensional S.subtypeL
  let q := Classical.choose hfred.closedComplemented_ker
  have hinv : ((A x₀).prod q).IsInvertible := by
    refine ⟨(A x₀).implicitCoordEquiv (LinearMap.range_eq_top.mpr hsurj)
      hfred.closedComplemented_ker, ?_⟩
    exact coe_implicitCoordEquiv _ _ _
  have hA : ContinuousAt A x₀ := hT.continuousLinearMapCoprod continuousAt_const
  obtain ⟨U, hU, hx₀, hUinv⟩ := exists_isOpen_isInvertible_prod hA hinv
  exact ⟨S, hSD, hS, inferInstance, q, U, hU, hx₀, hUinv⟩

/-- **Kernel charts with standard models.** A Fredholm operator between Banach spaces has a finite
stabilization by `𝕜ⁿ` with a kernel coordinate in `𝕜ᵐ`: some `D₂ : 𝕜ⁿ →L[𝕜] F` and
`q : E × 𝕜ⁿ →L[𝕜] 𝕜ᵐ` make the pair `(T.coprod D₂).prod q` invertible. -/
theorem IsFredholm.exists_isInvertible_prod_coprod {T : E →L[𝕜] F}
    (hT : IsFredholm T) :
    ∃ (n m : ℕ) (D₂ : (Fin n → 𝕜) →L[𝕜] F) (q : E × (Fin n → 𝕜) →L[𝕜] (Fin m → 𝕜)),
      ((T.coprod D₂).prod q).IsInvertible := by
  obtain ⟨S, -, -, hS, q, U, -, hTU, hU⟩ :=
    hT.exists_stabilization_kernel_coordinates (X := E →L[𝕜] F) (T := fun S ↦ S)
      continuousAt_id (D := ⊤) (by simp)
  have h : ((T.coprod S.subtypeL).prod q).IsInvertible := hU T hTU
  have := (hT.coprod_of_finiteDimensional S.subtypeL).finite_ker
  exact ⟨Module.finrank 𝕜 S, Module.finrank 𝕜 ((T.coprod S.subtypeL).ker), _, _,
    h.prod_coprod_comp (.ofFinrankEq (by simp)) (.ofFinrankEq (by simp))⟩

section Additivity

variable {𝕜 E₁ E₂ E F₁ F₂ F S₁ S₂ : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup S₁] [NormedSpace 𝕜 S₁] [FiniteDimensional 𝕜 S₁]
  [NormedAddCommGroup S₂] [NormedSpace 𝕜 S₂] [FiniteDimensional 𝕜 S₂]

/-- **Index additivity from surjective stabilizations.** Let `D₁` and `D₂` have
finite-dimensional kernels and become onto after adjoining the finite-dimensional directions
`ι₁ : S₁ → F₁` and `ι₂ : S₂ → F₂`. If an operator `D` between Banach spaces becomes onto after
adjoining `ι : S₁ × S₂ → F`, with a finite-dimensional stabilized kernel whose dimension is the sum
of those of `D₁` and `D₂`, then `D` is Fredholm and `ind D = ind D₁ + ind D₂`. -/
theorem isFredholm_and_index_eq_add_of_surjective_coprod {D₁ : E₁ →L[𝕜] F₁} {D₂ : E₂ →L[𝕜] F₂}
    {D : E →L[𝕜] F} [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 D₂.ker]
    {ι₁ : S₁ →L[𝕜] F₁} {ι₂ : S₂ →L[𝕜] F₂} {ι : S₁ × S₂ →L[𝕜] F}
    (h₁ : Surjective (D₁.coprod ι₁)) (h₂ : Surjective (D₂.coprod ι₂))
    (h : Surjective (D.coprod ι)) (hker : FiniteDimensional 𝕜 (D.coprod ι).ker)
    (hrank : Module.finrank 𝕜 (D.coprod ι).ker =
      Module.finrank 𝕜 (D₁.coprod ι₁).ker + Module.finrank 𝕜 (D₂.coprod ι₂).ker) :
    D.IsFredholm ∧ D.index = D₁.index + D₂.index := by
  have hF := IsFredholm.of_surjective_coprod D ι h hker
  have := hF.finite_ker
  refine ⟨hF, ?_⟩
  rw [index_eq_finrank_ker_coprod_sub_of_surjective _ _ h,
    index_eq_finrank_ker_coprod_sub_of_surjective _ _ h₁,
    index_eq_finrank_ker_coprod_sub_of_surjective _ _ h₂, hrank, Module.finrank_prod]
  push_cast
  ring

end Additivity

end ContinuousLinearMap
