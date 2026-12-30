/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.LocallyConvex.Normable
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Equiv.Pi

/-!
# Hilbertizable topological vector spaces and Tychonoff products

A topological vector space `E` over `𝕜` (`ℝ` or `ℂ`, more generally `[RCLike 𝕜]`) is
**Hilbertizable** (`TauCeti.IsHilbertizable 𝕜 E`) if it is continuously linearly equivalent to a
complete `𝕜`-inner-product space. Pulling back the inner product along the equivalence gives an
equivalent characterization: `E` admits a `NormedAddCommGroup` and `InnerProductSpace 𝕜` structure
that is complete and induces the given topology
(`TauCeti.isHilbertizable_iff_exists_innerProductSpace`).

Hilbertizability implies normability and Hausdorffness, is invariant under continuous linear
equivalences across universes (`ContinuousLinearEquiv.isHilbertizable_iff`), and passes to
closed submodules (`TauCeti.IsHilbertizable.submodule`), quotients by closed submodules
(`TauCeti.IsHilbertizable.quotient`), and topological direct summands
(`TauCeti.IsHilbertizable.of_leftInverse`). Every finite-dimensional Hausdorff topological vector
space over `RCLike 𝕜` is Hilbertizable via `ContinuousLinearEquiv.ofFinrankEq`
(`TauCeti.IsHilbertizable.of_finiteDimensional`).

For a dependent Tychonoff product `∀ i, E i`, Hilbertizability holds if and only if only finitely
many factors are nontrivial and every factor is Hilbertizable
(`TauCeti.isHilbertizable_pi_iff`), combining the product normability criterion from
`TauCeti.Analysis.LocallyConvex.Normable` with the finite orthogonal sum `PiLp 2`.

## Main declarations

* `TauCeti.IsHilbertizable`: a TVS is continuously linearly equivalent to a complete
  inner-product space.
* `TauCeti.isHilbertizable_iff_exists_innerProductSpace`: intrinsic characterization as an
  admissible complete inner-product norm on `E`.
* `TauCeti.IsHilbertizable.of_finiteDimensional`: every finite-dimensional Hausdorff TVS over
  `ℝ` or `ℂ` admits an equivalent complete inner-product norm.
* `TauCeti.IsHilbertizable.submodule`, `TauCeti.IsHilbertizable.quotient`,
  `TauCeti.IsHilbertizable.of_leftInverse`: stability under closed subspaces, quotients, and
  retracts.
* `TauCeti.isHilbertizable_pi_iff`, `TauCeti.isHilbertizable_pi_iff_nontrivial`,
  `TauCeti.isHilbertizable_pi_iff_of_finiteDimensional`: characterizations for Tychonoff products.
* `TauCeti.isHilbertizable_fun_iff`, `TauCeti.not_isHilbertizable_fun_of_infinite`: the
  constant-fibre specialization.
-/

public section

open scoped InnerProductSpace Topology

universe u v

namespace TauCeti

/-- A topological vector space over `𝕜` (`ℝ` or `ℂ`) is **Hilbertizable** if it is continuously
linearly equivalent to a complete `𝕜`-inner-product space. -/
def IsHilbertizable (𝕜 : Type*) (E : Type u) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H),
    Nonempty (E ≃L[𝕜] H)

/-- The sublevel set `{x | re ⟪e x, e x⟫ < 1}` is the image of the unit ball under `e.symm`,
hence von Neumann bounded. -/
private theorem isVonNBounded_inner_lt_one
    {𝕜 : Type*} {E : Type u} {H : Type v} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (e : E ≃L[𝕜] H) :
    Bornology.IsVonNBounded 𝕜 {x : E | RCLike.re ⟪e x, e x⟫_𝕜 < 1} := by
  have hset : {x : E | RCLike.re ⟪e x, e x⟫_𝕜 < 1} = e.symm '' Metric.ball (0 : H) 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      rw [Metric.mem_ball, dist_zero_right]
      simp only [Set.mem_ofPred_eq, inner_self_eq_norm_sq] at hx
      nlinarith [norm_nonneg (e x)]
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      simp only [Set.mem_ofPred_eq, e.apply_symm_apply, inner_self_eq_norm_sq]
      nlinarith [norm_nonneg y]
  rw [hset]
  exact (NormedSpace.isVonNBounded_ball 𝕜 (E := H) 1).image e.symm.toContinuousLinearMap

/-- Pull back a complete inner-product structure along a continuous linear equivalence `E ≃L[𝕜] H`,
preserving the existing `AddCommGroup`, `Module`, and `TopologicalSpace` structures while allowing
`E` and `H` to live in different universes. -/
private theorem exists_innerProductSpace_of_continuousLinearEquiv
    {𝕜 : Type*} {E : Type u} {H : Type v} [RCLike 𝕜]
    [ha : AddCommGroup E] [hm : Module 𝕜 E] [t : TopologicalSpace E]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (e : E ≃L[𝕜] H) :
    ∃ (i₁ : NormedAddCommGroup E)
      (i₂ : @InnerProductSpace 𝕜 E _ i₁.toSeminormedAddCommGroup),
      (∀ x y, i₁.add x y = ha.add x y) ∧ (∀ c x, i₂.smul c x = hm.smul c x) ∧
      i₁.toUniformSpace.toTopologicalSpace = t ∧ @CompleteSpace E i₁.toUniformSpace := by
  have : IsTopologicalAddGroup E :=
    { continuous_add := e.symm.continuous.comp
        ((continuous_add (M := H)).comp
          ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
        |>.congr fun p ↦ by simp
      continuous_neg := e.symm.continuous.comp (continuous_neg.comp e.continuous)
        |>.congr fun x ↦ by simp }
  have : ContinuousSMul 𝕜 E :=
    ⟨e.symm.continuous.comp
        ((continuous_smul (M := 𝕜) (X := H)).comp
          (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
        |>.congr fun p ↦ by simp⟩
  let cd : InnerProductSpace.Core 𝕜 E :=
    { inner x y := ⟪e x, e y⟫_𝕜
      conj_inner_symm x y := inner_conj_symm (e x) (e y)
      re_inner_nonneg x := inner_self_nonneg (x := e x)
      add_left x y z := by simp [inner_add_left]
      smul_left x y r := by simp [inner_smul_left]
      definite x hx := e.injective (by simpa using inner_self_eq_zero.mp hx) }
  have hcont : ContinuousAt (fun x : E ↦ cd.inner x x) 0 :=
    (continuous_inner.comp (e.continuous.prodMk e.continuous)).continuousAt
  have hbnd : Bornology.IsVonNBounded 𝕜 {x : E | RCLike.re (cd.inner x x) < 1} :=
    isVonNBounded_inner_lt_one e
  let i₁ : NormedAddCommGroup E := cd.toNormedAddCommGroupOfTopology hcont hbnd
  let i₂ : @InnerProductSpace 𝕜 E _ i₁.toSeminormedAddCommGroup :=
    InnerProductSpace.ofCoreOfTopology cd hcont hbnd
  have hcomp : @CompleteSpace E i₁.toUniformSpace := by
    let : NormedAddCommGroup E := i₁
    let : InnerProductSpace 𝕜 E := i₂
    have hiso : Isometry e :=
      AddMonoidHomClass.isometry_of_norm e fun x ↦ by
        rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜) x]
        -- `cd.inner x x` is definitionally `⟪e x, e x⟫_𝕜` by construction of `i₂`.
        change ‖e x‖ = √(RCLike.re ⟪e x, e x⟫_𝕜)
        rw [inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have heq : E ≃ᵢ H := ⟨e.toEquiv, hiso⟩
    exact heq.completeSpace_iff.mpr inferInstance
  exact ⟨i₁, i₂, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, hcomp⟩

/-- The identity map viewed as a continuous linear equivalence between two compatible vector-space
topologies on the same carrier. -/
private def continuousLinearEquivOfEq {𝕜 : Type*} {E : Type u} [Semiring 𝕜]
    (ha₁ ha₂ : AddCommGroup E) (hm₁ : @Module 𝕜 E _ ha₁.toAddCommMonoid)
    (hm₂ : @Module 𝕜 E _ ha₂.toAddCommMonoid) (t₁ t₂ : TopologicalSpace E)
    (hadd : ∀ x y, ha₂.add x y = ha₁.add x y) (hsmul : ∀ c x, hm₂.smul c x = hm₁.smul c x)
    (htop : t₂ = t₁) :
    @ContinuousLinearEquiv 𝕜 𝕜 _ _ (RingHom.id 𝕜) (RingHom.id 𝕜) _ _
      E t₁ ha₁.toAddCommMonoid E t₂ ha₂.toAddCommMonoid hm₁ hm₂ :=
  @ContinuousLinearEquiv.mk 𝕜 𝕜 _ _ (RingHom.id 𝕜) (RingHom.id 𝕜) _ _
    E t₁ ha₁.toAddCommMonoid E t₂ ha₂.toAddCommMonoid hm₁ hm₂
    (@LinearEquiv.mk 𝕜 𝕜 _ _ (RingHom.id 𝕜) (RingHom.id 𝕜) _ _
      E E ha₁.toAddCommMonoid ha₂.toAddCommMonoid hm₁ hm₂
      (@LinearMap.mk 𝕜 𝕜 _ _ (RingHom.id 𝕜) E E ha₁.toAddCommMonoid ha₂.toAddCommMonoid hm₁ hm₂
        (@AddHom.mk E E ha₁.toAdd ha₂.toAdd id fun x y ↦ (hadd x y).symm)
        fun c x ↦ (hsmul c x).symm)
      id (fun _ ↦ rfl) (fun _ ↦ rfl))
    (by rw [htop]; exact @continuous_id E t₁)
    (by rw [htop]; exact @continuous_id E t₁)

/-- A topological vector space is Hilbertizable if and only if it admits a complete inner-product
norm inducing its given topology and compatible with its vector-space operations. -/
theorem isHilbertizable_iff_exists_innerProductSpace (𝕜 : Type*) (E : Type u)
    [RCLike 𝕜] [ha : AddCommGroup E] [hm : Module 𝕜 E] [t : TopologicalSpace E] :
    IsHilbertizable 𝕜 E ↔
      ∃ (i₁ : NormedAddCommGroup E)
        (i₂ : @InnerProductSpace 𝕜 E _ i₁.toSeminormedAddCommGroup),
        (∀ x y, i₁.add x y = ha.add x y) ∧ (∀ c x, i₂.smul c x = hm.smul c x) ∧
        i₁.toUniformSpace.toTopologicalSpace = t ∧ @CompleteSpace E i₁.toUniformSpace := by
  refine ⟨fun ⟨_, _, _, _, ⟨e⟩⟩ ↦ exists_innerProductSpace_of_continuousLinearEquiv e, ?_⟩
  rintro ⟨i₁, i₂, hadd, hsmul, htop, hcomp⟩
  exact ⟨E, i₁, i₂, hcomp,
    ⟨continuousLinearEquivOfEq ha i₁.toAddCommGroup hm i₂.toModule
      t i₁.toUniformSpace.toTopologicalSpace hadd hsmul htop⟩⟩

/-- Any topological vector space continuously linearly equivalent to a complete inner-product space
(in any universe) is Hilbertizable. -/
theorem IsHilbertizable.of_continuousLinearEquiv {𝕜 : Type*} {E : Type u} {H : Type v}
    [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (e : E ≃L[𝕜] H) : IsHilbertizable 𝕜 E :=
  (isHilbertizable_iff_exists_innerProductSpace 𝕜 E).mpr
    (exists_innerProductSpace_of_continuousLinearEquiv e)

/-- Every complete inner-product space is Hilbertizable. -/
theorem IsHilbertizable.of_innerProductSpace (𝕜 : Type*) (H : Type u) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    IsHilbertizable 𝕜 H :=
  IsHilbertizable.of_continuousLinearEquiv (ContinuousLinearEquiv.refl 𝕜 H)

/-- Every subsingleton topological vector space is Hilbertizable. -/
theorem IsHilbertizable.of_subsingleton (𝕜 : Type*) (E : Type u) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [Subsingleton E] :
    IsHilbertizable 𝕜 E := by
  let e : E ≃L[𝕜] PUnit.{1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact IsHilbertizable.of_continuousLinearEquiv e

end TauCeti

namespace ContinuousLinearEquiv

/-- Hilbertizability is invariant under continuous linear equivalences across universes. -/
theorem isHilbertizable_iff {𝕜 : Type*} {E : Type u} {F : Type v} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) :
    TauCeti.IsHilbertizable 𝕜 E ↔ TauCeti.IsHilbertizable 𝕜 F := by
  constructor
  · rintro ⟨_, _, _, _, ⟨f⟩⟩
    exact TauCeti.IsHilbertizable.of_continuousLinearEquiv (e.symm.trans f)
  · rintro ⟨_, _, _, _, ⟨g⟩⟩
    exact TauCeti.IsHilbertizable.of_continuousLinearEquiv (e.trans g)

end ContinuousLinearEquiv

namespace TauCeti

section Properties

variable {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Every Hilbertizable space is normable. -/
theorem IsHilbertizable.isNormableSpace (h : IsHilbertizable 𝕜 E) : IsNormableSpace 𝕜 E := by
  obtain ⟨_, _, _, _, ⟨e⟩⟩ := h
  exact e.isNormableSpace

/-- Every Hilbertizable space is Hausdorff. -/
theorem IsHilbertizable.t2Space (h : IsHilbertizable 𝕜 E) : T2Space E := by
  obtain ⟨_, _, _, _, ⟨e⟩⟩ := h
  exact e.toHomeomorph.isEmbedding.t2Space

/-- Every Hilbertizable space is a topological additive group. -/
theorem IsHilbertizable.isTopologicalAddGroup (h : IsHilbertizable 𝕜 E) :
    IsTopologicalAddGroup E :=
  h.isNormableSpace.withSeminorms_seminorm 𝕜 E |>.isTopologicalAddGroup

/-- Every Hilbertizable space has continuous scalar multiplication. -/
theorem IsHilbertizable.continuousSMul (h : IsHilbertizable 𝕜 E) : ContinuousSMul 𝕜 E :=
  h.isNormableSpace.withSeminorms_seminorm 𝕜 E |>.continuousSMul

/-- A Hilbertizable uniform additive group is complete. -/
theorem IsHilbertizable.completeSpace {E : Type u} [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] (h : IsHilbertizable 𝕜 E) : CompleteSpace E := by
  have : IsTopologicalAddGroup E := h.isTopologicalAddGroup
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := h
  let ue : E ≃ᵤ H :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun :=
        uniformContinuous_of_continuousAt_zero e.toAddMonoidHom e.continuous.continuousAt
      uniformContinuous_invFun :=
        uniformContinuous_of_continuousAt_zero e.symm.toAddMonoidHom
          e.symm.continuous.continuousAt }
  exact ue.completeSpace_iff.mpr inferInstance

/-- A closed submodule of a Hilbertizable space is Hilbertizable. -/
theorem IsHilbertizable.submodule (h : IsHilbertizable 𝕜 E) (K : Submodule 𝕜 E)
    (hK : IsClosed (K : Set E)) : IsHilbertizable 𝕜 K := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := h
  let K' : Submodule 𝕜 H := K.map e.toLinearMap
  have hK'_closed : IsClosed (K' : Set H) := by
    have : (K' : Set H) = e '' (K : Set E) := rfl
    rw [this]
    exact e.toHomeomorph.isClosed_image.mpr hK
  have : CompleteSpace K' := hK'_closed.completeSpace_coe
  let eK : K ≃L[𝕜] K' :=
    { toFun := fun x ↦ ⟨e x.val, x.val, x.property, rfl⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        rcases y.property with ⟨x, hx, hxy⟩
        rw [← hxy]
        simpa using hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.val)
      continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk fun y ↦ by
        rcases y.property with ⟨x, hx, hxy⟩
        rw [Function.comp_apply, ← hxy]
        simpa using hx }
  exact IsHilbertizable.of_continuousLinearEquiv eK

/-- The quotient of a Hilbertizable space by a closed submodule is Hilbertizable. -/
theorem IsHilbertizable.quotient (h : IsHilbertizable 𝕜 E) (K : Submodule 𝕜 E)
    (hK : IsClosed (K : Set E)) : IsHilbertizable 𝕜 (E ⧸ K) := by
  have : IsTopologicalAddGroup E := h.isTopologicalAddGroup
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := h
  let K' : Submodule 𝕜 H := K.map e.toLinearMap
  have hK'_closed : IsClosed (K' : Set H) := by
    have : (K' : Set H) = e '' (K : Set E) := rfl
    rw [this]
    exact e.toHomeomorph.isClosed_image.mpr hK
  have : CompleteSpace K' := hK'_closed.completeSpace_coe
  let eQ_lin : (E ⧸ K) ≃ₗ[𝕜] (H ⧸ K') := Submodule.Quotient.equiv K K' e.toLinearEquiv rfl
  let eQ : (E ⧸ K) ≃L[𝕜] (H ⧸ K') :=
    { toLinearEquiv := eQ_lin
      continuous_toFun := K.isQuotientMap_mkQ.continuous_iff.mpr <|
        (K'.continuous_mkQ.comp e.continuous).congr fun x ↦ rfl
      continuous_invFun := K'.isQuotientMap_mkQ.continuous_iff.mpr <|
        (K.continuous_mkQ.comp e.symm.continuous).congr fun y ↦ rfl }
  have : CompleteSpace ↥K'ᗮ := (Submodule.isClosed_orthogonal K').completeSpace_coe
  exact IsHilbertizable.of_continuousLinearEquiv
    (eQ.trans K'.quotientEquivOrthogonal.toContinuousLinearEquiv)

/-- A topological vector space admitting a continuous linear left-invertible embedding into a
Hilbertizable space (a topological direct summand / retract) is Hilbertizable. -/
theorem IsHilbertizable.of_leftInverse {F : Type v} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] (h : IsHilbertizable 𝕜 E) (i : F →L[𝕜] E) (p : E →L[𝕜] F)
    (hpi : ∀ x, p (i x) = x) : IsHilbertizable 𝕜 F := by
  have : T2Space E := h.t2Space
  let K : Submodule 𝕜 E := LinearMap.range i.toLinearMap
  have hK_eq : (K : Set E) = {y : E | i (p y) = y} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      simp [hpi]
    · intro hy
      exact ⟨p y, hy⟩
  have hK_closed : IsClosed (K : Set E) := by
    rw [hK_eq]
    exact isClosed_eq (i.continuous.comp p.continuous) continuous_id
  let eF : F ≃L[𝕜] K :=
    { toFun := fun x ↦ ⟨i x, x, rfl⟩
      invFun := fun y ↦ p y.val
      left_inv := hpi
      right_inv := fun y ↦ Subtype.ext <| by
        rcases y.property with ⟨x, hxy⟩
        dsimp only
        rw [← hxy]
        exact congrArg i (hpi x)
      map_add' := fun x y ↦ Subtype.ext (map_add i x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul i c x)
      continuous_toFun := i.continuous.subtype_mk _
      continuous_invFun := p.continuous.comp continuous_subtypeVal }
  exact eF.isHilbertizable_iff.mpr (h.submodule K hK_closed)

/-- Every finite-dimensional Hausdorff topological vector space over `ℝ` or `ℂ` admits an
equivalent complete inner-product norm. -/
theorem IsHilbertizable.of_finiteDimensional [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [T2Space E] [FiniteDimensional 𝕜 E] : IsHilbertizable 𝕜 E :=
  IsHilbertizable.of_continuousLinearEquiv
    (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := 𝕜)).symm)

end Properties

section Products

variable (𝕜 : Type*) {ι : Type*} {E : ι → Type*} [RCLike 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]

/-- Each factor of a Hilbertizable Tychonoff product is Hilbertizable. -/
theorem IsHilbertizable.of_pi (h : IsHilbertizable 𝕜 (∀ i, E i)) (i : ι) :
    IsHilbertizable 𝕜 (E i) := by
  classical
  let inc : E i →L[𝕜] ∀ j, E j :=
    { toLinearMap := LinearMap.single 𝕜 E i
      cont := by
        refine continuous_pi fun j ↦ ?_
        by_cases hji : j = i
        · subst hji
          simpa using continuous_id'
        · simpa [Pi.single_eq_of_ne hji] using (continuous_const : Continuous fun _ : E i ↦
            (0 : E j)) }
  exact h.of_leftInverse inc (ContinuousLinearMap.proj i) fun x ↦ by simp [inc]

/-- If a Tychonoff product is Hilbertizable, only finitely many factors are nontrivial. -/
theorem IsHilbertizable.finite_nontrivial_of_pi (h : IsHilbertizable 𝕜 (∀ i, E i)) :
    {i | Nontrivial (E i)}.Finite := by
  have : IsNormableSpace 𝕜 (∀ i, E i) := h.isNormableSpace
  have (i : ι) : T2Space (E i) := (h.of_pi 𝕜 i).t2Space
  exact finite_nontrivial_of_isNormableSpace_pi 𝕜

/-- A Tychonoff product with only finitely many nontrivial factors, each Hilbertizable, is
Hilbertizable. -/
theorem isHilbertizable_pi_of_finite_nontrivial (hfin : {i | Nontrivial (E i)}.Finite)
    (hE : ∀ i, Nontrivial (E i) → IsHilbertizable 𝕜 (E i)) :
    IsHilbertizable 𝕜 (∀ i, E i) := by
  classical
  let S := {i : ι // Nontrivial (E i)}
  have : Fintype S := hfin.fintype
  have hchoose (i : S) : ∃ (H : Type _), ∃ (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H), Nonempty (E i.val ≃L[𝕜] H) := hE i.val i.property
  choose H iN iI iC he using hchoose
  let (i : S) : NormedAddCommGroup (H i) := iN i
  let (i : S) : InnerProductSpace 𝕜 (H i) := iI i
  let (i : S) : CompleteSpace (H i) := iC i
  let e₁ : (∀ i, E i) ≃L[𝕜] ∀ i : S, E i.val :=
    ContinuousLinearEquiv.piRestrictOfSubsingleton 𝕜 (fun i ↦ Nontrivial (E i))
      fun i hi ↦ not_nontrivial_iff_subsingleton.mp hi
  let e₂ : (∀ i : S, E i.val) ≃L[𝕜] ∀ i : S, H i :=
    ContinuousLinearEquiv.piCongrRight fun i ↦ (he i).some
  let e₃ : (∀ i : S, H i) ≃L[𝕜] PiLp 2 H :=
    (PiLp.continuousLinearEquiv 2 𝕜 H).symm
  exact IsHilbertizable.of_continuousLinearEquiv ((e₁.trans e₂).trans e₃)

/-- **Hilbertizability of a Tychonoff product.** A Tychonoff product of topological vector spaces
over `ℝ` or `ℂ` is Hilbertizable if and only if only finitely many factors are nontrivial and every
nontrivial factor is Hilbertizable. -/
theorem isHilbertizable_pi_iff_nontrivial :
    IsHilbertizable 𝕜 (∀ i, E i) ↔
      {i | Nontrivial (E i)}.Finite ∧ ∀ i, Nontrivial (E i) → IsHilbertizable 𝕜 (E i) :=
  ⟨fun h ↦ ⟨h.finite_nontrivial_of_pi 𝕜, fun i _ ↦ h.of_pi 𝕜 i⟩,
    fun ⟨hfin, hE⟩ ↦ isHilbertizable_pi_of_finite_nontrivial 𝕜 hfin hE⟩

/-- **Hilbertizability of a Tychonoff product.** A Tychonoff product of topological vector spaces
over `ℝ` or `ℂ` is Hilbertizable if and only if only finitely many factors are nontrivial and every
factor is Hilbertizable. -/
theorem isHilbertizable_pi_iff :
    IsHilbertizable 𝕜 (∀ i, E i) ↔
      {i | Nontrivial (E i)}.Finite ∧ ∀ i, IsHilbertizable 𝕜 (E i) :=
  ⟨fun h ↦ ⟨h.finite_nontrivial_of_pi 𝕜, h.of_pi 𝕜⟩,
    fun ⟨hfin, hE⟩ ↦ isHilbertizable_pi_of_finite_nontrivial 𝕜 hfin fun i _ ↦ hE i⟩

/-- A Tychonoff product of finite-dimensional Hausdorff topological vector spaces over `ℝ` or `ℂ`
is Hilbertizable if and only if only finitely many factors are nontrivial. -/
theorem isHilbertizable_pi_iff_of_finiteDimensional
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)]
    [∀ i, T2Space (E i)] [∀ i, FiniteDimensional 𝕜 (E i)] :
    IsHilbertizable 𝕜 (∀ i, E i) ↔ {i | Nontrivial (E i)}.Finite := by
  rw [isHilbertizable_pi_iff 𝕜]
  exact and_iff_left fun _ ↦ IsHilbertizable.of_finiteDimensional

/-- A product of copies of a nontrivial topological vector space over `ℝ` or `ℂ` indexed by a
nonempty type is Hilbertizable if and only if the index type is finite and the fibre is
Hilbertizable. -/
theorem isHilbertizable_fun_iff (ι E : Type*) [Nonempty ι] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [Nontrivial E] :
    IsHilbertizable 𝕜 (ι → E) ↔ Finite ι ∧ IsHilbertizable 𝕜 E := by
  rw [isHilbertizable_pi_iff_nontrivial 𝕜]
  have huniv : {(_ : ι) | Nontrivial E} = Set.univ := Set.eq_univ_of_forall fun _ ↦ inferInstance
  rw [huniv, Set.finite_univ_iff]
  exact ⟨fun ⟨hfin, hE⟩ ↦ ⟨hfin, hE (Classical.arbitrary ι) inferInstance⟩,
    fun ⟨hfin, hE⟩ ↦ ⟨hfin, fun _ _ ↦ hE⟩⟩

/-- A product of infinitely many copies of a nontrivial topological vector space over `ℝ` or `ℂ` is
not Hilbertizable. -/
theorem not_isHilbertizable_fun_of_infinite (ι E : Type*) [Infinite ι] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [Nontrivial E] :
    ¬ IsHilbertizable 𝕜 (ι → E) := by
  intro h
  have hfin := h.finite_nontrivial_of_pi 𝕜
  have huniv : {(_ : ι) | Nontrivial E} = Set.univ := Set.eq_univ_of_forall fun _ ↦ inferInstance
  rw [huniv, Set.finite_univ_iff] at hfin
  exact not_finite ι

end Products

end TauCeti
