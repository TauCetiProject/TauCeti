/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LieRinehartAlgebra.Hom
public import TauCeti.Geometry.Manifold.LieAlgebroid.ChevalleyEilenberg
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Hom
import TauCeti.Geometry.Manifold.DerivationBundle

/-!
# Morphisms of Lie algebroids over the identity

A morphism of Lie algebroids `A₁ → A₂` over the identity of the base `M` is a smooth bundle map
`φ : V₁ → V₂` over the identity that intertwines the anchors, `ρ₂ ∘ φ = ρ₁`, and the brackets of
smooth sections, `φ [a, b]₁ = [φ a, φ b]₂` (`TauCeti.LieAlgebroid.Hom`). Morphisms compose and
have identities, and the anchor of every Lie algebroid is a morphism to the tangent algebroid
(`TauCeti.LieAlgebroid.anchorHom`). On sections a morphism is a morphism of Lie–Rinehart algebras
over the identity of `C^∞(M)` (`TauCeti.LieAlgebroid.Hom.toLieRinehartHom`). A fibrewise injective
bundle map `φ : V₁ → V₂` into a Lie algebroid `A`, together with an operation on the sections of
`V₁` that `φ` carries to the bracket of `A`, induces a Lie algebroid structure on `V₁`
(`TauCeti.LieAlgebroid.ofInjective`) for which `φ` is a morphism
(`TauCeti.LieAlgebroid.ofInjectiveHom`), and this is the only structure with that property
(`TauCeti.LieAlgebroid.eq_ofInjective_of_toBundleMap_eq`).

Pulling back cochains along a morphism commutes with the Chevalley–Eilenberg differentials
(`TauCeti.LieAlgebroid.Hom.extDeriv_compContinuousLinearMap`). Conversely, a smooth bundle map over
the identity along which pullback of cochains commutes with the differentials already intertwines
the anchors and the brackets: degree `0` detects the anchors, because smooth functions separate
tangent vectors, and degree `1` then detects the brackets, because smooth `1`-forms separate the
vectors of each fibre (`TauCeti.LieAlgebroid.exists_toBundleMap_eq_iff_forall_extDeriv`). This is
the description of morphisms through their action on cochains, specialised to the identity of
the base. Consequently every morphism induces a cochain map between the Chevalley–Eilenberg
complexes, contravariantly and functorially (`TauCeti.LieAlgebroid.Hom.cochainMap`), and hence
maps on Lie algebroid cohomology (`TauCeti.LieAlgebroid.Hom.cohomologyMap`).

## References

* K. C. H. Mackenzie, *General theory of Lie groupoids and Lie algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), §3.3 and §7.1.
* M. Crainic and R. L. Fernandes, *Lectures on integrability of Lie brackets*, Geom. Topol.
  Monogr. 17 (2011), 1–107.
-/

public section

noncomputable section

open Bundle CategoryTheory Manifold
open scoped ContDiff

namespace TauCeti.LieAlgebroid

section Morphisms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F₁ F₂ F₃ F₄ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedAddCommGroup F₄]
  [NormedSpace ℝ F₄] {V₁ V₂ V₃ V₄ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [∀ x, IsTopologicalAddGroup (V₃ x)]
  [∀ x, ContinuousSMul ℝ (V₃ x)] [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]
  [TopologicalSpace (TotalSpace F₄ V₄)] [∀ x, AddCommGroup (V₄ x)] [∀ x, Module ℝ (V₄ x)]
  [∀ x, TopologicalSpace (V₄ x)] [∀ x, IsTopologicalAddGroup (V₄ x)]
  [∀ x, ContinuousSMul ℝ (V₄ x)] [FiberBundle F₄ V₄] [VectorBundle ℝ F₄ V₄]

/-- A morphism of Lie algebroids `A₁ → A₂` over the identity of the base: a smooth bundle map
`φ : V₁ → V₂` over the identity that intertwines the anchors, `ρ₂ ∘ φ = ρ₁`, and the brackets of
smooth sections, `φ [a, b]₁ = [φ a, φ b]₂`. -/
@[ext]
structure Hom (A₁ : LieAlgebroid I F₁ V₁) (A₂ : LieAlgebroid I F₂ V₂) where
  /-- The underlying smooth bundle map over the identity of the base. -/
  toBundleMap : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ V₁ x →L[ℝ] V₂ x⟯
  /-- The bundle map intertwines the anchors. -/
  anchor_toBundleMap (x : M) (v : V₁ x) : A₂.anchor x (toBundleMap x v) = A₁.anchor x v
  /-- The bundle map intertwines the brackets of smooth sections. -/
  clmApply_bracket (a b : Cₛ^∞⟮I; F₁, V₁⟯) :
    toBundleMap.clmApply (A₁.bracket a b) =
      A₂.bracket (toBundleMap.clmApply a) (toBundleMap.clmApply b)

attribute [simp] Hom.anchor_toBundleMap

section AnchorCompatible

variable {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂}
  {f : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ V₁ x →L[ℝ] V₂ x⟯}

/-- A bundle map over the identity that intertwines the anchors preserves the anchor vector fields
of smooth sections. -/
theorem anchorField_clmApply_of_anchor_eq (hf : ∀ x v, A₂.anchor x (f x v) = A₁.anchor x v)
    (a : Cₛ^∞⟮I; F₁, V₁⟯) : A₂.anchorField (f.clmApply a) = A₁.anchorField a := by
  ext x
  simp [hf]

/-- A bundle map over the identity that intertwines the anchors preserves the derivatives of
functions along anchors. -/
theorem anchorDeriv_clmApply_of_anchor_eq (hf : ∀ x v, A₂.anchor x (f x v) = A₁.anchor x v)
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (g : C^∞⟮I, M; ℝ⟯) :
    A₂.anchorDeriv (f.clmApply a) g = A₁.anchorDeriv a g := by
  ext x
  simp [hf]

end AnchorCompatible

namespace Hom

variable {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂} {A₃ : LieAlgebroid I F₃ V₃}
  {A₄ : LieAlgebroid I F₄ V₄}

attribute [simp] clmApply_bracket

/-- A morphism of Lie algebroids preserves the anchor vector fields of smooth sections. -/
@[simp]
theorem anchorField_clmApply (φ : A₁.Hom A₂) (a : Cₛ^∞⟮I; F₁, V₁⟯) :
    A₂.anchorField (φ.toBundleMap.clmApply a) = A₁.anchorField a :=
  anchorField_clmApply_of_anchor_eq φ.anchor_toBundleMap a

/-- A morphism of Lie algebroids preserves the derivatives of functions along anchors. -/
@[simp]
theorem anchorDeriv_clmApply (φ : A₁.Hom A₂) (a : Cₛ^∞⟮I; F₁, V₁⟯) (f : C^∞⟮I, M; ℝ⟯) :
    A₂.anchorDeriv (φ.toBundleMap.clmApply a) f = A₁.anchorDeriv a f :=
  anchorDeriv_clmApply_of_anchor_eq φ.anchor_toBundleMap a f

/-- The composite `ψ ∘ φ` of two morphisms of Lie algebroids. -/
def comp (ψ : A₂.Hom A₃) (φ : A₁.Hom A₂) : A₁.Hom A₃ where
  toBundleMap := ψ.toBundleMap.clmComp φ.toBundleMap
  anchor_toBundleMap x v := by simp
  clmApply_bracket a b := by simp

@[simp]
theorem comp_toBundleMap (ψ : A₂.Hom A₃) (φ : A₁.Hom A₂) :
    (ψ.comp φ).toBundleMap = ψ.toBundleMap.clmComp φ.toBundleMap := (rfl)

theorem comp_assoc (χ : A₃.Hom A₄) (ψ : A₂.Hom A₃) (φ : A₁.Hom A₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  ext1
  exact ContMDiffSection.clmComp_assoc _ _ _

variable (A₁) in
/-- The identity morphism of a Lie algebroid. -/
protected def id [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)] :
    A₁.Hom A₁ where
  toBundleMap := ContMDiffSection.clmId I F₁ ∞ V₁
  anchor_toBundleMap x v := by simp
  clmApply_bracket a b := by simp

@[simp]
theorem id_toBundleMap [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)] :
    (Hom.id A₁).toBundleMap = ContMDiffSection.clmId I F₁ ∞ V₁ := (rfl)

@[simp]
theorem comp_id [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
    (φ : A₁.Hom A₂) : φ.comp (Hom.id A₁) = φ := by
  ext1
  simp

@[simp]
theorem id_comp (φ : A₁.Hom A₂) : (Hom.id A₂).comp φ = φ := by
  ext1
  simp

section LieRinehart

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  [ContMDiffVectorBundle ∞ F₂ V₂ I]

/-- A morphism of Lie algebroids over the identity, acting on sections, is a morphism of the
Lie–Rinehart algebras of sections over the identity of the smooth functions. -/
def toLieRinehartHom (φ : A₁.Hom A₂) :
    LieRinehartAlgebra.Hom (AlgHom.id ℝ C^∞⟮I, M; ℝ⟯) A₁.Sections A₂.Sections where
  toFun s := A₂.sectionsEquiv.symm (φ.toBundleMap.clmApply (A₁.sectionsEquiv s))
  map_add' s t := A₂.sectionsEquiv.injective <| by ext x; simp
  map_smul' c s := A₂.sectionsEquiv.injective <| by
    ext x
    simp [LinearMapClass.map_smul_of_tower A₁.sectionsEquiv,
      LinearMapClass.map_smul_of_tower A₂.sectionsEquiv]
  map_lie' {s t} := by simp
  map_smul_apply' f s := A₂.sectionsEquiv.injective <| by ext x; simp
  apply_lie' f s := by simp [Sections.lie_def]

@[simp]
theorem sectionsEquiv_toLieRinehartHom (φ : A₁.Hom A₂) (s : A₁.Sections) :
    A₂.sectionsEquiv (φ.toLieRinehartHom s) = φ.toBundleMap.clmApply (A₁.sectionsEquiv s) :=
  A₂.sectionsEquiv.apply_symm_apply _

@[simp]
theorem toLieRinehartHom_id [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)] :
    (Hom.id A₁).toLieRinehartHom = LieRinehartAlgebra.Hom.id := by
  ext s
  refine A₁.sectionsEquiv.injective ?_
  ext x
  simp

/-- On sections, the composite of two morphisms acts as the composite of their actions. The two
sides are stated on coercions, since they lie over the algebra maps `AlgHom.id` and
`(AlgHom.id).comp AlgHom.id`, which are not syntactically equal. -/
theorem coe_toLieRinehartHom_comp [ContMDiffVectorBundle ∞ F₃ V₃ I] (ψ : A₂.Hom A₃)
    (φ : A₁.Hom A₂) :
    ⇑(ψ.comp φ).toLieRinehartHom = ⇑(φ.toLieRinehartHom.comp ψ.toLieRinehartHom) :=
  funext fun s ↦ A₃.sectionsEquiv.injective <| by ext x; simp

end LieRinehart

end Hom

section OfInjective

variable (A : LieAlgebroid I F₂ V₂) (φ : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ V₁ x →L[ℝ] V₂ x⟯)
  (hφ : ∀ x, Function.Injective (φ x)) (br : Cₛ^∞⟮I; F₁, V₁⟯ → Cₛ^∞⟮I; F₁, V₁⟯ → Cₛ^∞⟮I; F₁, V₁⟯)
  (h : ∀ a b, φ.clmApply (br a b) = A.bracket (φ.clmApply a) (φ.clmApply b))

/-- The Lie algebroid structure on `V₁` induced by a fibrewise injective bundle map `φ : V₁ → V₂`
into a Lie algebroid `A` and an operation `br` on the smooth sections of `V₁` that `φ` maps to the
bracket of `A`: the anchor is the anchor of `A` composed with `φ`, and the bracket is `br`. Then
`φ` is a morphism of Lie algebroids (`TauCeti.LieAlgebroid.ofInjectiveHom`). -/
def ofInjective : LieAlgebroid I F₁ V₁ :=
  have hinj : Function.Injective φ.clmApply := fun a b hab ↦
    ContMDiffSection.ext fun x ↦ hφ x <| by simpa using congr($hab x)
  { anchor := A.anchor.clmComp φ
    bracket := LinearMap.mk₂ ℝ br (fun _ _ _ ↦ hinj <| by simp [h])
      (fun _ _ _ ↦ hinj <| by simp [h]) (fun _ _ _ ↦ hinj <| by simp [h])
      (fun _ _ _ ↦ hinj <| by simp [h])
    bracket_self a := hinj <| by simp [h, A.bracket_self]
    bracket_bracket a b c := hinj <| by
      simp only [LinearMap.mk₂_apply, h, ContMDiffSection.clmApply_add]
      exact A.bracket_bracket _ _ _
    bracket_smul_apply a b f x := hφ x <| by
      have hfb := congr($(h a (f • b)) x)
      have hb := congr($(h a b) x)
      simp only [ContMDiffSection.clmApply_apply, ContMDiffSection.clmApply_smul,
        A.bracket_smul_apply] at hfb hb
      simp [hfb, hb] }

@[simp]
theorem ofInjective_anchor_apply (x : M) (v : V₁ x) :
    (A.ofInjective φ hφ br h).anchor x v = A.anchor x (φ x v) := by
  simp [ofInjective]

/-- The anchor of an induced Lie algebroid is the anchor of `A` composed with the bundle map. -/
theorem ofInjective_anchor : (A.ofInjective φ hφ br h).anchor = A.anchor.clmComp φ := (rfl)

@[simp]
theorem ofInjective_bracket (a b : Cₛ^∞⟮I; F₁, V₁⟯) :
    (A.ofInjective φ hφ br h).bracket a b = br a b := (rfl)

/-- The bundle map inducing a Lie algebroid structure, as a morphism of Lie algebroids. -/
def ofInjectiveHom : (A.ofInjective φ hφ br h).Hom A where
  toBundleMap := φ
  anchor_toBundleMap x v := by simp
  clmApply_bracket a b := by simp [h]

@[simp]
theorem ofInjectiveHom_toBundleMap : (A.ofInjectiveHom φ hφ br h).toBundleMap = φ := (rfl)

/-- **Uniqueness of the induced structure.** A Lie algebroid structure on `V₁` for which a
fibrewise injective bundle map `φ : V₁ → V₂` underlies a morphism to `A` is the structure that
`φ` induces. -/
theorem eq_ofInjective_of_toBundleMap_eq {B : LieAlgebroid I F₁ V₁} (ψ : B.Hom A)
    (hψ : ψ.toBundleMap = φ) : B = A.ofInjective φ hφ br h := by
  subst hψ
  refine LieAlgebroid.ext (ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by simp)
    (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ContMDiffSection.ext fun x ↦ hφ x ?_)
  have hB := congr($(ψ.clmApply_bracket a b) x)
  have hbr := congr($(h a b) x)
  simp only [ContMDiffSection.clmApply_apply] at hB hbr
  rw [ofInjective_bracket, hB, hbr]

end OfInjective

section Anchor

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ I]

/-- The anchor of a Lie algebroid, as a morphism of Lie algebroids to the tangent algebroid. -/
def anchorHom (A : LieAlgebroid I F₁ V₁) : A.Hom (tangent I M) where
  toBundleMap := A.anchor
  anchor_toBundleMap x v := by simp
  clmApply_bracket a b := by
    ext x
    simp [← anchorField_eq_clmApply, A.anchor_bracket]

@[simp]
theorem anchorHom_toBundleMap (A : LieAlgebroid I F₁ V₁) : A.anchorHom.toBundleMap = A.anchor :=
  (rfl)

end Anchor

/-! ### Pullback of cochains -/

section Cochains

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
  [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂}

local notation "Ω₂[" k "]" => Cₛ^∞⟮I; F₂ [⋀^Fin k]→L[ℝ] ℝ, fun x ↦ V₂ x [⋀^Fin k]→L[ℝ] ℝ⟯

namespace Hom

/-- **Pullback along a morphism commutes with the Chevalley–Eilenberg differential**:
`d_{A₁} (φ^* α) = φ^* (d_{A₂} α)`. -/
theorem extDeriv_compContinuousLinearMap (φ : A₁.Hom A₂) (k : ℕ) (α : Ω₂[k]) :
    A₁.extDeriv k (α.compContinuousLinearMap φ.toBundleMap) =
      (A₂.extDeriv k α).compContinuousLinearMap φ.toBundleMap := by
  refine ContMDiffSection.eq_of_evalAlternating_eq ?_
  ext s : 1
  cases k with
  | zero =>
    have h0 : φ.toBundleMap.clmApply ∘ (![] : Fin 0 → Cₛ^∞⟮I; F₁, V₁⟯) = ![] :=
      Subsingleton.elim _ _
    simp [h0]
  | succ k =>
    -- Expand both sides by the Chevalley–Eilenberg formula; `φ` commutes with deleting entries
    -- and preserves anchors and brackets, so the two expansions agree term by term.
    have hcons (i j : Fin (k + 1)) : φ.toBundleMap.clmApply ∘ Matrix.vecCons
        (A₁.bracket (s i.castSucc) (s j.succ)) (j.removeNth (i.castSucc.removeNth s)) =
        Matrix.vecCons (A₂.bracket ((φ.toBundleMap.clmApply ∘ s) i.castSucc)
          ((φ.toBundleMap.clmApply ∘ s) j.succ))
          (j.removeNth (i.castSucc.removeNth (φ.toBundleMap.clmApply ∘ s))) :=
      (Fin.comp_cons _ _ _).trans (congrArg (Fin.cons · _) (φ.clmApply_bracket _ _))
    -- `Fin.removeNth i` is precomposition with `Fin.succAbove i`, so it commutes with
    -- postcomposition by definition.
    have hrem (i : Fin (k + 2)) :
        φ.toBundleMap.clmApply ∘ i.removeNth s = i.removeNth (φ.toBundleMap.clmApply ∘ s) := (rfl)
    rw [ContMDiffSection.evalAlternating_compContinuousLinearMap,
      A₁.evalAlternating_extDeriv_succ, A₂.evalAlternating_extDeriv_succ]
    simp only [ContMDiffSection.evalAlternating_compContinuousLinearMap, hcons, hrem,
      Function.comp_apply, anchorDeriv_clmApply]

end Hom

/-- **Morphisms are detected by cochains.** A smooth bundle map `f : V₁ → V₂` over the identity
underlies a morphism of Lie algebroids `A₁ → A₂` exactly when pulling back cochains along `f`
commutes with the Chevalley–Eilenberg differentials in every degree. -/
theorem exists_toBundleMap_eq_iff_forall_extDeriv
    (f : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ V₁ x →L[ℝ] V₂ x⟯) :
    (∃ φ : A₁.Hom A₂, φ.toBundleMap = f) ↔
      ∀ (k : ℕ) (α : Ω₂[k]), A₁.extDeriv k (α.compContinuousLinearMap f) =
        (A₂.extDeriv k α).compContinuousLinearMap f := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ φ.extDeriv_compContinuousLinearMap, fun h ↦ ?_⟩
  -- In degree `0` the hypothesis says `ρ₂ (f v)` and `ρ₁ v` differentiate every smooth function
  -- alike, so they are equal.
  have hanchor (x : M) (v : V₁ x) : A₂.anchor x (f x v) = A₁.anchor x v := by
    refine tangentToPointDerivation_injective x (Derivation.ext fun (g : C^∞⟮I, M; ℝ⟯) ↦ ?_)
    have hg := congr($(h 0 (ContMDiffSection.constOfIsEmptyEquiv I F₂ ∞ V₂ (Fin 0) g)) x ![v])
    simp only [ContMDiffSection.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, extDeriv_zero_apply] at hg
    simpa [tangentToPointDerivation_apply] using hg.symm
  -- In degree `1`, with the anchors matched, the hypothesis says that every smooth `1`-form takes
  -- the same values on `f [a, b]₁` and `[f a, f b]₂`, so these sections agree.
  refine ⟨⟨f, hanchor, fun a b ↦ ContMDiffSection.ext fun x ↦
    ContMDiffSection.eq_of_forall_oneForm_apply_eq (I := I) (F := F₂) (n := ∞) fun α ↦ ?_⟩, rfl⟩
  have hα := congr($(h 1 α).evalAlternating ![a, b] x)
  have hcomp (c : Cₛ^∞⟮I; F₁, V₁⟯) : f.clmApply ∘ ![c] = ![f.clmApply c] :=
    (FinVec.map_eq _ _).symm
  have hcomp₂ : f.clmApply ∘ ![a, b] = ![f.clmApply a, f.clmApply b] :=
    (FinVec.map_eq _ _).symm
  rw [ContMDiffSection.evalAlternating_compContinuousLinearMap, hcomp₂,
    A₁.evalAlternating_extDeriv_one, A₂.evalAlternating_extDeriv_one] at hα
  simp only [ContMDiffSection.evalAlternating_compContinuousLinearMap, hcomp,
    anchorDeriv_clmApply_of_anchor_eq hanchor,
    ContMDiffMap.coe_sub, Pi.sub_apply, sub_right_inj] at hα
  rw [Matrix.vec_single_eq_const, Matrix.vec_single_eq_const]
  simpa using hα

end Cochains

end Morphisms

/-! ### Induced maps of Chevalley–Eilenberg complexes and cohomology -/

section CochainMap

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {V₁ V₂ V₃ : M → Type u}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ I]
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ I]
  [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [∀ x, IsTopologicalAddGroup (V₃ x)]
  [∀ x, ContinuousSMul ℝ (V₃ x)] [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]
  [ContMDiffVectorBundle ∞ F₃ V₃ I]
  {A₁ : LieAlgebroid I F₁ V₁} {A₂ : LieAlgebroid I F₂ V₂} {A₃ : LieAlgebroid I F₃ V₃}

namespace Hom

/-- The cochain map `Ω^•(A₂) ⟶ Ω^•(A₁)` of Chevalley–Eilenberg complexes induced by a morphism of
Lie algebroids `φ : A₁ → A₂`: pullback of cochains along `φ`. -/
def cochainMap (φ : A₁.Hom A₂) : A₂.cochainComplex ⟶ A₁.cochainComplex :=
  CochainComplex.ofHom
    (fun k ↦ (A₂.cochainComplexXIso k).hom ≫ ModuleCat.ofHom
      ((ContMDiffSection.compContinuousLinearMapLinearMap (Fin k) φ.toBundleMap).restrictScalars
        ℝ) ≫ (A₁.cochainComplexXIso k).inv)
    fun k ↦ by
      ext α
      simp [cochainComplex_d_succ_apply, extDeriv_compContinuousLinearMap]

theorem cochainMap_f (φ : A₁.Hom A₂) (k : ℕ) :
    φ.cochainMap.f k = (A₂.cochainComplexXIso k).hom ≫ ModuleCat.ofHom
      ((ContMDiffSection.compContinuousLinearMapLinearMap (Fin k) φ.toBundleMap).restrictScalars
        ℝ) ≫ (A₁.cochainComplexXIso k).inv := (rfl)

@[simp]
theorem cochainComplexXIso_hom_cochainMap_f_apply (φ : A₁.Hom A₂) (k : ℕ)
    (α : A₂.cochainComplex.X k) :
    (A₁.cochainComplexXIso k).hom (φ.cochainMap.f k α) =
      ((A₂.cochainComplexXIso k).hom α).compContinuousLinearMap φ.toBundleMap := by
  simp [cochainMap_f]

@[simp]
theorem cochainMap_id [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)] :
    (Hom.id A₁).cochainMap = 𝟙 A₁.cochainComplex := by
  ext k : 1
  simp [cochainMap_f, LinearMap.restrictScalars_id]

@[reassoc]
theorem cochainMap_comp (ψ : A₂.Hom A₃) (φ : A₁.Hom A₂) :
    (ψ.comp φ).cochainMap = ψ.cochainMap ≫ φ.cochainMap := by
  ext k : 1
  simp only [cochainMap_f, comp_toBundleMap,
    ContMDiffSection.compContinuousLinearMapLinearMap_clmComp, LinearMap.restrictScalars_comp,
    ModuleCat.ofHom_comp, HomologicalComplex.comp_f, Category.assoc, Iso.inv_hom_id_assoc]

/-- The map `H^k(A₂) ⟶ H^k(A₁)` on Lie algebroid cohomology induced by a morphism of Lie
algebroids `φ : A₁ → A₂`. -/
def cohomologyMap (φ : A₁.Hom A₂) (k : ℕ) : A₂.cohomology k ⟶ A₁.cohomology k :=
  HomologicalComplex.homologyMap φ.cochainMap k

@[simp]
theorem cohomologyMap_id [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
    (k : ℕ) : (Hom.id A₁).cohomologyMap k = 𝟙 (A₁.cohomology k) := by
  simp [cohomologyMap]

@[reassoc]
theorem cohomologyMap_comp (ψ : A₂.Hom A₃) (φ : A₁.Hom A₂) (k : ℕ) :
    (ψ.comp φ).cohomologyMap k = ψ.cohomologyMap k ≫ φ.cohomologyMap k := by
  simp only [cohomologyMap, cochainMap_comp, HomologicalComplex.homologyMap_comp]

end Hom

end CochainMap

end TauCeti.LieAlgebroid
