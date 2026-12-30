/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.LocallyConvex.Normable
import Mathlib.Algebra.Group.Ext
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Topology.Algebra.Module.Equiv.Pi
import TauCeti.Topology.Algebra.Module.Quotient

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
  inner-product space (`TauCeti.isHilbertizable_def`).
* `TauCeti.isHilbertizable_iff_exists_innerProductSpace`: intrinsic characterization as an
  admissible complete inner-product norm on `E`.
* `ContinuousLinearEquiv.isHilbertizable`: a TVS continuously linearly equivalent to a complete
  inner-product space in any universe is Hilbertizable.
* `TauCeti.IsHilbertizable.of_finiteDimensional`: every finite-dimensional Hausdorff TVS over
  `ℝ` or `ℂ` admits an equivalent complete inner-product norm.
* `TauCeti.IsHilbertizable.submodule`, `TauCeti.IsHilbertizable.quotient`,
  `TauCeti.IsHilbertizable.of_leftInverse`: stability under closed subspaces, quotients, and
  retracts.
* `TauCeti.isHilbertizable_pi_iff`, `TauCeti.isHilbertizable_pi_iff_finite_and_forall_nontrivial`,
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

/-- Unfolding lemma for `TauCeti.IsHilbertizable`. -/
theorem isHilbertizable_def (𝕜 : Type*) (E : Type u) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] :
    IsHilbertizable 𝕜 E ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (E ≃L[𝕜] H) :=
  Iff.rfl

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
  let i₁ : NormedAddCommGroup E := NormedAddCommGroup.induced E H e e.injective
  let i₂ : @InnerProductSpace 𝕜 E _ i₁.toSeminormedAddCommGroup := InnerProductSpace.induced e
  have hcomp : @CompleteSpace E i₁.toUniformSpace := by
    let : NormedAddCommGroup E := i₁
    exact ((MetricSpace.isometry_induced e e.injective).isUniformInducing.completeSpace_congr
      e.surjective).mpr inferInstance
  exact ⟨i₁, i₂, fun _ _ ↦ rfl, fun _ _ ↦ rfl, e.toHomeomorph.isInducing.eq_induced.symm, hcomp⟩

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
  obtain rfl : ha = i₁.toAddCommGroup := (AddCommGroup.ext (funext₂ hadd)).symm
  obtain rfl : hm = i₂.toModule := (Module.ext' _ _ hsmul).symm
  obtain rfl : t = i₁.toUniformSpace.toTopologicalSpace := htop.symm
  exact ⟨E, i₁, i₂, hcomp, ⟨ContinuousLinearEquiv.refl 𝕜 E⟩⟩

end TauCeti

namespace ContinuousLinearEquiv

/-- Any topological vector space continuously linearly equivalent to a complete inner-product space
(in any universe) is Hilbertizable. -/
theorem isHilbertizable {𝕜 : Type*} {E : Type u} {H : Type v}
    [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (e : E ≃L[𝕜] H) : TauCeti.IsHilbertizable 𝕜 E :=
  (TauCeti.isHilbertizable_iff_exists_innerProductSpace 𝕜 E).mpr
    (TauCeti.exists_innerProductSpace_of_continuousLinearEquiv e)

/-- Hilbertizability is invariant under continuous linear equivalences across universes. -/
theorem isHilbertizable_iff {𝕜 : Type*} {E : Type u} {F : Type v} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) :
    TauCeti.IsHilbertizable 𝕜 E ↔ TauCeti.IsHilbertizable 𝕜 F := by
  constructor
  · rintro ⟨_, _, _, _, ⟨f⟩⟩
    exact (e.symm.trans f).isHilbertizable
  · rintro ⟨_, _, _, _, ⟨g⟩⟩
    exact (e.trans g).isHilbertizable

end ContinuousLinearEquiv

namespace TauCeti

/-- Every complete inner-product space is Hilbertizable. -/
theorem IsHilbertizable.of_innerProductSpace (𝕜 : Type*) (H : Type u) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    IsHilbertizable 𝕜 H :=
  (ContinuousLinearEquiv.refl 𝕜 H).isHilbertizable

/-- Every subsingleton topological vector space is Hilbertizable. -/
theorem IsHilbertizable.of_subsingleton (𝕜 : Type*) (E : Type u) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [Subsingleton E] :
    IsHilbertizable 𝕜 E := by
  let e : E ≃L[𝕜] PUnit.{1} :=
    { toLinearEquiv := LinearEquiv.ofSubsingleton E PUnit.{1}
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact e.isHilbertizable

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
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := h
  exact (e.isUniformEmbedding.isUniformInducing.completeSpace_congr e.surjective).mpr inferInstance

private theorem completeSpace_map {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (e : E ≃L[𝕜] H)
    (K : Submodule 𝕜 E) (hK : IsClosed (K : Set E)) :
    CompleteSpace (K.map e.toLinearMap) :=
  (Submodule.map_coe e.toLinearMap K ▸ e.toHomeomorph.isClosed_image.mpr hK).completeSpace_coe

/-- A closed submodule of a Hilbertizable space is Hilbertizable. -/
theorem IsHilbertizable.submodule (h : IsHilbertizable 𝕜 E) (K : Submodule 𝕜 E)
    (hK : IsClosed (K : Set E)) : IsHilbertizable 𝕜 K := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := h
  have : CompleteSpace (K.map e.toLinearMap) := completeSpace_map e K hK
  exact (e.submoduleMap K).isHilbertizable

/-- The quotient of a Hilbertizable space by a closed submodule is Hilbertizable. -/
theorem IsHilbertizable.quotient (h : IsHilbertizable 𝕜 E) (K : Submodule 𝕜 E)
    (hK : IsClosed (K : Set E)) : IsHilbertizable 𝕜 (E ⧸ K) := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := h
  let K' : Submodule 𝕜 H := K.map e.toLinearMap
  have : CompleteSpace K' := completeSpace_map e K hK
  have : CompleteSpace ↥K'ᗮ := (Submodule.isClosed_orthogonal K').completeSpace_coe
  exact ((e.quotientEquiv K K' rfl).trans
    K'.quotientEquivOrthogonal.toContinuousLinearEquiv).isHilbertizable

/-- A topological vector space admitting a continuous linear left-invertible embedding into a
Hilbertizable space (a topological direct summand / retract) is Hilbertizable. -/
theorem IsHilbertizable.of_leftInverse {F : Type v} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] (h : IsHilbertizable 𝕜 E) (i : F →L[𝕜] E) (p : E →L[𝕜] F)
    (hpi : ∀ x, p (i x) = x) : IsHilbertizable 𝕜 F := by
  have : T2Space E := h.t2Space
  have hl : Function.LeftInverse p i := hpi
  let eF : F ≃L[𝕜] LinearMap.range i.toLinearMap :=
    { toLinearEquiv := LinearEquiv.ofLeftInverse (f := i.toLinearMap) hl
      continuous_toFun := i.continuous.subtype_mk _
      continuous_invFun := p.continuous.comp continuous_subtypeVal }
  exact eF.isHilbertizable_iff.mpr
    (h.submodule (LinearMap.range i.toLinearMap) (hl.isClosed_range p.continuous i.continuous))

/-- Every finite-dimensional Hausdorff topological vector space over `ℝ` or `ℂ` admits an
equivalent complete inner-product norm. -/
theorem IsHilbertizable.of_finiteDimensional [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [T2Space E] [FiniteDimensional 𝕜 E] : IsHilbertizable 𝕜 E :=
  (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := 𝕜)).symm).isHilbertizable

end Properties

section Products

variable (𝕜 : Type*) {ι : Type*} {E : ι → Type*} [RCLike 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]

/-- Each factor of a Hilbertizable Tychonoff product is Hilbertizable. -/
theorem IsHilbertizable.of_pi (h : IsHilbertizable 𝕜 (∀ i, E i)) (i : ι) :
    IsHilbertizable 𝕜 (E i) := by
  classical
  exact h.of_leftInverse (ContinuousLinearMap.single 𝕜 E i) (ContinuousLinearMap.proj i)
    fun x ↦ by simp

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
  exact ((e₁.trans e₂).trans e₃).isHilbertizable

/-- **Hilbertizability of a Tychonoff product.** A Tychonoff product of topological vector spaces
over `ℝ` or `ℂ` is Hilbertizable if and only if only finitely many factors are nontrivial and every
nontrivial factor is Hilbertizable. -/
theorem isHilbertizable_pi_iff_finite_and_forall_nontrivial :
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
  rw [isHilbertizable_pi_iff_finite_and_forall_nontrivial 𝕜]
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
  have : Finite ι := ((isHilbertizable_fun_iff 𝕜 ι E).mp h).1
  exact not_finite ι

end Products

end TauCeti
