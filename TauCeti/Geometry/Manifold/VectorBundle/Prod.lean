/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.VectorBundle.Prod

/-!
# Smooth maps into direct-sum bundles

The native atlas of a direct-sum bundle has the pair of the two fibre coordinates. Thus a map
into its total space is smooth (or differentiable) exactly when its two component bundle maps are
smooth (or differentiable), with the same base projection. This criterion needs no finite rank,
completeness or manifold hypothesis.
In particular the projections of a direct-sum bundle onto its summands, and the inclusions of the
summands, are smooth maps of total spaces, and the total space of the direct sum of a bundle with a
trivial bundle `B × F` is diffeomorphic to the product of the total space of the first summand
with `F` (`Bundle.Prod.diffeomorphProdTrivial`).

Families of linear maps between the fibres of Whitney sums that act componentwise,
`(A p).prodMap (B p) : (V₁ ×ᵇ V₂) (a p) → (W₁ ×ᵇ W₂) (c p)`, parametrized by the points `p` of a
manifold, are smooth in the trivializations of the Whitney sums when `A` and `B` are smooth in the
trivializations of the summands (`Bundle.Prod.contMDiffOn_continuousLinearMapAt_prodMap_symmL`):
the chart expression of the product map is the pair of the chart expressions of `A` and `B`. This
is the form in which a group action on a Whitney sum, such as the componentwise action
`TauCeti.IsometricBundleAction.prod`, is asked to be smooth when operators between Whitney sums
are averaged over the group.

An odd fibrewise multiplication `c(w) (s₁, s₂) = (c₁(w) s₂, c₂(w) s₁)` of `V₁ ⊕ V₂` by the vectors
of a third bundle, with `c₁` and `c₂` of class `C^n`, carries `C^n` sections to `C^n` sections
(`Bundle.contMDiff_apply_apply_of_eq_prod_swap`). Clifford multiplication on a direct sum of
half-spinor bundles is of this form.
-/

public section

open Bundle
open scoped Manifold ContDiff
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₁ E₂ : B → Type*} [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, Zero (E₁ x)] [∀ x, Zero (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
/-- A map into a direct-sum bundle is smooth within a set exactly when both component bundle maps
are. -/
theorem Bundle.contMDiffWithinAt_totalSpace_prod_iff
    {f : M → TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)} {s : Set M} {x : M} :
    ContMDiffWithinAt J (I.prod 𝓘(𝕜, F₁ × F₂)) n f s x ↔
      ContMDiffWithinAt J (I.prod 𝓘(𝕜, F₁)) n
        (fun y ↦ (⟨(f y).proj, (f y).snd.1⟩ : TotalSpace F₁ E₁)) s x ∧
      ContMDiffWithinAt J (I.prod 𝓘(𝕜, F₂)) n
        (fun y ↦ (⟨(f y).proj, (f y).snd.2⟩ : TotalSpace F₂ E₂)) s x := by
  rw [Bundle.contMDiffWithinAt_totalSpace_iff, Bundle.contMDiffWithinAt_totalSpace_iff,
    Bundle.contMDiffWithinAt_totalSpace_iff]
  simp only [FiberBundle.prod_trivializationAt', contMDiffWithinAt_prod_module_iff]
  constructor
  · rintro ⟨hb, h₁, h₂⟩
    exact ⟨⟨hb, h₁⟩, hb, h₂⟩
  · rintro ⟨⟨hb, h₁⟩, -, h₂⟩
    exact ⟨hb, h₁, h₂⟩

/-- A map into a direct-sum bundle is smooth exactly when both component bundle maps are smooth. -/
theorem Bundle.contMDiffAt_totalSpace_prod_iff {f : M → TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)} {x : M} :
    ContMDiffAt J (I.prod 𝓘(𝕜, F₁ × F₂)) n f x ↔
      ContMDiffAt J (I.prod 𝓘(𝕜, F₁)) n
        (fun y ↦ (⟨(f y).proj, (f y).snd.1⟩ : TotalSpace F₁ E₁)) x ∧
      ContMDiffAt J (I.prod 𝓘(𝕜, F₂)) n
        (fun y ↦ (⟨(f y).proj, (f y).snd.2⟩ : TotalSpace F₂ E₂)) x := by
  simp only [← contMDiffWithinAt_univ]
  exact Bundle.contMDiffWithinAt_totalSpace_prod_iff

/-- A section of a direct-sum bundle is smooth within a set at a point exactly when both of its
components are. -/
theorem Bundle.contMDiffWithinAt_section_prod_iff {σ : Π x, E₁ x × E₂ x} {s : Set B} {x : B} :
    ContMDiffWithinAt I (I.prod 𝓘(𝕜, F₁ × F₂)) n
        (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ E₂) y (σ y)) s x ↔
      ContMDiffWithinAt I (I.prod 𝓘(𝕜, F₁)) n (fun y ↦ TotalSpace.mk' F₁ y (σ y).1) s x ∧
      ContMDiffWithinAt I (I.prod 𝓘(𝕜, F₂)) n (fun y ↦ TotalSpace.mk' F₂ y (σ y).2) s x :=
  Bundle.contMDiffWithinAt_totalSpace_prod_iff

/-- A section of a direct-sum bundle is smooth at a point exactly when both of its components
are. -/
theorem Bundle.contMDiffAt_section_prod_iff {σ : Π x, E₁ x × E₂ x} {x : B} :
    ContMDiffAt I (I.prod 𝓘(𝕜, F₁ × F₂)) n
        (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ E₂) y (σ y)) x ↔
      ContMDiffAt I (I.prod 𝓘(𝕜, F₁)) n (fun y ↦ TotalSpace.mk' F₁ y (σ y).1) x ∧
      ContMDiffAt I (I.prod 𝓘(𝕜, F₂)) n (fun y ↦ TotalSpace.mk' F₂ y (σ y).2) x :=
  Bundle.contMDiffAt_totalSpace_prod_iff

section OddMultiplication

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W V₁ V₂ : B → Type*} [∀ x, TopologicalSpace (W x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul 𝕜 (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [TopologicalSpace (TotalSpace G W)] [TopologicalSpace (TotalSpace F₁ V₁)]
  [TopologicalSpace (TotalSpace F₂ V₂)]
  [FiberBundle G W] [VectorBundle 𝕜 G W] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]

/-- An odd multiplication `c(w) (s₁, s₂) = (c₁(w) s₂, c₂(w) s₁)` with `c₁` and `c₂` of class `C^n`
carries a `C^n` section `Y` of `W` and a `C^n` section `s` of `V₁ ⊕ V₂` to a `C^n` section
`c(Y) s`. -/
theorem Bundle.contMDiff_apply_apply_of_eq_prod_swap
    {c : Π x, W x →L[𝕜] V₁ x × V₂ x →L[𝕜] V₁ x × V₂ x}
    {c₁ : Π x, W x →L[𝕜] V₂ x →L[𝕜] V₁ x} {c₂ : Π x, W x →L[𝕜] V₁ x →L[𝕜] V₂ x}
    (hc : ∀ x w s, c x w s = (c₁ x w s.2, c₂ x w s.1))
    (hc₁ : ContMDiff I (I.prod 𝓘(𝕜, G →L[𝕜] F₂ →L[𝕜] F₁)) n (fun y ↦ TotalSpace.mk'
      (G →L[𝕜] F₂ →L[𝕜] F₁) (E := fun z ↦ W z →L[𝕜] V₂ z →L[𝕜] V₁ z) y (c₁ y)))
    (hc₂ : ContMDiff I (I.prod 𝓘(𝕜, G →L[𝕜] F₁ →L[𝕜] F₂)) n (fun y ↦ TotalSpace.mk'
      (G →L[𝕜] F₁ →L[𝕜] F₂) (E := fun z ↦ W z →L[𝕜] V₁ z →L[𝕜] V₂ z) y (c₂ y)))
    {Y : Π y, W y} (hY : ContMDiff I (I.prod 𝓘(𝕜, G)) n (fun y ↦ TotalSpace.mk' G y (Y y)))
    {s : Π y, V₁ y × V₂ y} (hs : ContMDiff I (I.prod 𝓘(𝕜, F₁ × F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (s y))) :
    ContMDiff I (I.prod 𝓘(𝕜, F₁ × F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (c y (Y y) (s y))) := by
  have hs' := fun z ↦ Bundle.contMDiffAt_section_prod_iff.1 (hs z)
  simp only [hc]
  exact fun y ↦ Bundle.contMDiffAt_section_prod_iff.2
    ⟨hc₁.clm_bundle_apply₂ hY (fun z ↦ (hs' z).2) y,
      hc₂.clm_bundle_apply₂ hY (fun z ↦ (hs' z).1) y⟩

end OddMultiplication

namespace Bundle.Prod

/-- The projection of a direct-sum bundle onto its first summand is smooth on total spaces. -/
theorem contMDiff_fst :
    ContMDiff (I.prod 𝓘(𝕜, F₁ × F₂)) (I.prod 𝓘(𝕜, F₁)) n
      (fun v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦ TotalSpace.mk' F₁ v.proj v.snd.1) :=
  fun _ ↦ (contMDiffAt_totalSpace_prod_iff.1 contMDiffAt_id).1

/-- The projection of a direct-sum bundle onto its second summand is smooth on total spaces. -/
theorem contMDiff_snd :
    ContMDiff (I.prod 𝓘(𝕜, F₁ × F₂)) (I.prod 𝓘(𝕜, F₂)) n
      (fun v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦ TotalSpace.mk' F₂ v.proj v.snd.2) :=
  fun _ ↦ (contMDiffAt_totalSpace_prod_iff.1 contMDiffAt_id).2

end Bundle.Prod

namespace Bundle.Prod

variable {E₁ E₂ : B → Type*} [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₁ E₁] [VectorBundle 𝕜 F₂ E₂]

omit [∀ x, Module 𝕜 (E₁ x)] [VectorBundle 𝕜 F₁ E₁] in
/-- The inclusion of the first summand of a direct-sum bundle is smooth on total spaces. -/
theorem contMDiff_inl :
    ContMDiff (I.prod 𝓘(𝕜, F₁)) (I.prod 𝓘(𝕜, F₁ × F₂)) n
      (fun v : TotalSpace F₁ E₁ ↦
        TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ E₂) v.proj ((v.snd, 0) : E₁ v.proj × E₂ v.proj)) :=
  fun v ↦ contMDiffAt_totalSpace_prod_iff.2
    ⟨contMDiffAt_id, ((contMDiff_zeroSection 𝕜 E₂).comp (contMDiff_proj E₁)) v⟩

omit [∀ x, Module 𝕜 (E₂ x)] [VectorBundle 𝕜 F₂ E₂] in
/-- The inclusion of the second summand of a direct-sum bundle is smooth on total spaces. -/
theorem contMDiff_inr :
    ContMDiff (I.prod 𝓘(𝕜, F₂)) (I.prod 𝓘(𝕜, F₁ × F₂)) n
      (fun v : TotalSpace F₂ E₂ ↦
        TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ E₂) v.proj ((0, v.snd) : E₁ v.proj × E₂ v.proj)) :=
  fun v ↦ contMDiffAt_totalSpace_prod_iff.2
    ⟨((contMDiff_zeroSection 𝕜 E₁).comp (contMDiff_proj E₂)) v, contMDiffAt_id⟩

end Bundle.Prod

namespace Bundle.Prod

variable (I E₁ F₂ n)

/-- The total space of the direct sum of a bundle `E₁` with the trivial bundle `B × F₂` is
`C^n`-diffeomorphic to the product of the total space of `E₁` with `F₂`, by
`⟨x, (v, c)⟩ ↦ (⟨x, v⟩, c)`. -/
def diffeomorphProdTrivial :
    TotalSpace (F₁ × F₂) (E₁ ×ᵇ Trivial B F₂)
      ≃ₘ^n⟮I.prod 𝓘(𝕜, F₁ × F₂), (I.prod 𝓘(𝕜, F₁)).prod 𝓘(𝕜, F₂)⟯ TotalSpace F₁ E₁ × F₂ where
  toFun p := (⟨p.proj, p.snd.1⟩, p.snd.2)
  invFun q := ⟨q.1.proj, (q.1.snd, q.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_fst.prodMk (Trivial.contMDiff_mk_iff.1 contMDiff_snd).2
  contMDiff_invFun := by
    have h : ContMDiff ((I.prod 𝓘(𝕜, F₁)).prod 𝓘(𝕜, F₂)) (I.prod 𝓘(𝕜, F₂)) n
        (fun q : TotalSpace F₁ E₁ × F₂ ↦ TotalSpace.mk' F₂ (E := Trivial B F₂) q.1.proj q.2) :=
      Trivial.contMDiff_mk_iff.2
        ⟨(contMDiff_proj E₁).comp _root_.contMDiff_fst, _root_.contMDiff_snd⟩
    exact fun q ↦ contMDiffAt_totalSpace_prod_iff.2 ⟨contMDiffAt_fst, h q⟩

/-- Forward formula for `Bundle.Prod.diffeomorphProdTrivial`. -/
@[simp]
theorem diffeomorphProdTrivial_apply (p : TotalSpace (F₁ × F₂) (E₁ ×ᵇ Trivial B F₂)) :
    diffeomorphProdTrivial I F₂ E₁ n p = (⟨p.proj, p.snd.1⟩, p.snd.2) :=
  (rfl)

/-- Inverse formula for `Bundle.Prod.diffeomorphProdTrivial`. -/
@[simp]
theorem diffeomorphProdTrivial_symm_apply (q : TotalSpace F₁ E₁ × F₂) :
    (diffeomorphProdTrivial I F₂ E₁ n).symm q =
      TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ Trivial B F₂) q.1.proj (q.1.snd, q.2) :=
  (rfl)

end Bundle.Prod

/-- A map into a direct-sum bundle is differentiable within a set exactly when both component
bundle maps are. -/
theorem Bundle.mdifferentiableWithinAt_totalSpace_prod_iff
    {f : M → TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)} {s : Set M} {x : M} :
    MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F₁ × F₂)) f s x ↔
      MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F₁))
        (fun y ↦ (⟨(f y).proj, (f y).snd.1⟩ : TotalSpace F₁ E₁)) s x ∧
      MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F₂))
        (fun y ↦ (⟨(f y).proj, (f y).snd.2⟩ : TotalSpace F₂ E₂)) s x := by
  rw [mdifferentiableWithinAt_totalSpace_iff, mdifferentiableWithinAt_totalSpace_iff,
    mdifferentiableWithinAt_totalSpace_iff]
  simp only [FiberBundle.prod_trivializationAt', mdifferentiableWithinAt_prod_module_iff]
  constructor
  · rintro ⟨hb, h₁, h₂⟩
    exact ⟨⟨hb, h₁⟩, hb, h₂⟩
  · rintro ⟨⟨hb, h₁⟩, -, h₂⟩
    exact ⟨hb, h₁, h₂⟩

/-- A map into a direct-sum bundle is differentiable exactly when both component bundle maps are
differentiable. -/
theorem Bundle.mdifferentiableAt_totalSpace_prod_iff
    {f : M → TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)} {x : M} :
    MDifferentiableAt J (I.prod 𝓘(𝕜, F₁ × F₂)) f x ↔
      MDifferentiableAt J (I.prod 𝓘(𝕜, F₁))
        (fun y ↦ (⟨(f y).proj, (f y).snd.1⟩ : TotalSpace F₁ E₁)) x ∧
      MDifferentiableAt J (I.prod 𝓘(𝕜, F₂))
        (fun y ↦ (⟨(f y).proj, (f y).snd.2⟩ : TotalSpace F₂ E₂)) x := by
  simp only [← mdifferentiableWithinAt_univ]
  exact Bundle.mdifferentiableWithinAt_totalSpace_prod_iff

/-- A section of a direct-sum bundle is differentiable within a set at a point exactly when both
of its components are. -/
theorem Bundle.mdifferentiableWithinAt_section_prod_iff {σ : Π x, E₁ x × E₂ x} {s : Set B}
    {x : B} :
    MDifferentiableWithinAt I (I.prod 𝓘(𝕜, F₁ × F₂))
        (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ E₂) y (σ y)) s x ↔
      MDifferentiableWithinAt I (I.prod 𝓘(𝕜, F₁)) (fun y ↦ TotalSpace.mk' F₁ y (σ y).1) s x ∧
      MDifferentiableWithinAt I (I.prod 𝓘(𝕜, F₂)) (fun y ↦ TotalSpace.mk' F₂ y (σ y).2) s x :=
  Bundle.mdifferentiableWithinAt_totalSpace_prod_iff

/-- A section of a direct-sum bundle is differentiable at a point exactly when both of its
components are. -/
theorem Bundle.mdifferentiableAt_section_prod_iff {σ : Π x, E₁ x × E₂ x} {x : B} :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F₁ × F₂))
        (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := E₁ ×ᵇ E₂) y (σ y)) x ↔
      MDifferentiableAt I (I.prod 𝓘(𝕜, F₁)) (fun y ↦ TotalSpace.mk' F₁ y (σ y).1) x ∧
      MDifferentiableAt I (I.prod 𝓘(𝕜, F₂)) (fun y ↦ TotalSpace.mk' F₂ y (σ y).2) x :=
  Bundle.mdifferentiableAt_totalSpace_prod_iff

namespace Bundle.Prod

/-! ### Smooth families of componentwise fibre maps -/

section FibreMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {G₁ G₂ H₁ H₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [NormedAddCommGroup G₂]
  [NormedSpace 𝕜 G₂] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁] [NormedAddCommGroup H₂]
  [NormedSpace 𝕜 H₂]
  {V₁ V₂ : X → Type*} [TopologicalSpace (TotalSpace G₁ V₁)] [TopologicalSpace (TotalSpace G₂ V₂)]
  [∀ x, AddCommMonoid (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommMonoid (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle G₁ V₁] [VectorBundle 𝕜 G₁ V₁] [FiberBundle G₂ V₂] [VectorBundle 𝕜 G₂ V₂]
  {W₁ W₂ : Y → Type*} [TopologicalSpace (TotalSpace H₁ W₁)] [TopologicalSpace (TotalSpace H₂ W₂)]
  [∀ y, AddCommMonoid (W₁ y)] [∀ y, Module 𝕜 (W₁ y)] [∀ y, TopologicalSpace (W₁ y)]
  [∀ y, AddCommMonoid (W₂ y)] [∀ y, Module 𝕜 (W₂ y)] [∀ y, TopologicalSpace (W₂ y)]
  [FiberBundle H₁ W₁] [VectorBundle 𝕜 H₁ W₁] [FiberBundle H₂ W₂] [VectorBundle 𝕜 H₂ W₂]
  {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' H₁] [NormedSpace 𝕜' H₂]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜' EP] [TopologicalSpace HP]
  {IP : ModelWithCorners 𝕜' EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {k : ℕ∞ω}

/-- **Componentwise products of smooth families of fibre maps.** Let `A p : V₁ (a p) → W₁ (c p)`
and `B p : V₂ (a p) → W₂ (c p)` be families of linear maps between fibres, parametrized by a
manifold `P` and smooth in trivializations: for atlas trivializations `t`, `t'` and a vector `v`
of the model fibre, `p ↦ t' (A p (t⁻¹ v))` is `C^k` where `a p` and `c p` lie in the base sets,
and likewise for `B`. Then the componentwise maps
`(A p).prodMap (B p) : (V₁ ×ᵇ V₂) (a p) → (W₁ ×ᵇ W₂) (c p)` are smooth in the trivializations of
the Whitney sums in the same sense. -/
theorem contMDiffOn_continuousLinearMapAt_prodMap_symmL {a : P → X} {c : P → Y}
    {A : ∀ p, V₁ (a p) →L[𝕜] W₁ (c p)} {B : ∀ p, V₂ (a p) →L[𝕜] W₂ (c p)}
    (hA : ∀ (t : Trivialization G₁ (π G₁ V₁)) [MemTrivializationAtlas t]
      (t' : Trivialization H₁ (π H₁ W₁)) [MemTrivializationAtlas t'] (v : G₁),
        ContMDiffOn IP 𝓘(𝕜', H₁) k
          (fun p ↦ t'.continuousLinearMapAt 𝕜 (c p) (A p (t.symmL 𝕜 (a p) v)))
          {p | a p ∈ t.baseSet ∧ c p ∈ t'.baseSet})
    (hB : ∀ (t : Trivialization G₂ (π G₂ V₂)) [MemTrivializationAtlas t]
      (t' : Trivialization H₂ (π H₂ W₂)) [MemTrivializationAtlas t'] (v : G₂),
        ContMDiffOn IP 𝓘(𝕜', H₂) k
          (fun p ↦ t'.continuousLinearMapAt 𝕜 (c p) (B p (t.symmL 𝕜 (a p) v)))
          {p | a p ∈ t.baseSet ∧ c p ∈ t'.baseSet})
    (e : Trivialization (G₁ × G₂) (π (G₁ × G₂) (V₁ ×ᵇ V₂))) [he : MemTrivializationAtlas e]
    (e' : Trivialization (H₁ × H₂) (π (H₁ × H₂) (W₁ ×ᵇ W₂))) [he' : MemTrivializationAtlas e']
    (v : G₁ × G₂) :
    ContMDiffOn IP 𝓘(𝕜', H₁ × H₂) k
      (fun p ↦ e'.continuousLinearMapAt 𝕜 (c p) ((A p).prodMap (B p) (e.symmL 𝕜 (a p) v)))
      {p | a p ∈ e.baseSet ∧ c p ∈ e'.baseSet} := by
  -- Atlas trivializations of Whitney sums are products of atlas trivializations, in which the
  -- chart expression of `A.prodMap B` is the pair of chart expressions of `A` and `B`.
  obtain ⟨e₁, e₂, _, _, rfl⟩ := he.out
  obtain ⟨e₁', e₂', _, _, rfl⟩ := he'.out
  obtain ⟨v₁, v₂⟩ := v
  set s : Set P := {p | a p ∈ (e₁.prod e₂).baseSet ∧ c p ∈ (e₁'.prod e₂').baseSet}
  have h₁ : ContMDiffOn IP 𝓘(𝕜', H₁) k
      (fun p ↦ e₁'.continuousLinearMapAt 𝕜 (c p) (A p (e₁.symmL 𝕜 (a p) v₁))) s :=
    (hA e₁ e₁' v₁).mono fun p hp ↦ ⟨hp.1.1, hp.2.1⟩
  have h₂ : ContMDiffOn IP 𝓘(𝕜', H₂) k
      (fun p ↦ e₂'.continuousLinearMapAt 𝕜 (c p) (B p (e₂.symmL 𝕜 (a p) v₂))) s :=
    (hB e₂ e₂' v₂).mono fun p hp ↦ ⟨hp.1.2, hp.2.2⟩
  refine (h₁.prodMk_space h₂).congr fun p hp ↦ ?_
  simp only [Trivialization.symmL_prod hp.1, Trivialization.continuousLinearMapAt_prod hp.2,
    ContinuousLinearMap.coe_prodMap', Prod.map_apply]

end FibreMap

end Bundle.Prod
