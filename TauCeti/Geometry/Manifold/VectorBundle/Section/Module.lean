/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiffMap.SubtypeVal
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# The smooth-function module of bundle sections

The native `ContMDiffSection` carrier is a module over scalar-valued `ContMDiffMap`s,
with pointwise multiplication. This extends its vector-space structure: constant functions
act by the original scalar action, and the two actions form a scalar tower and commute. The
coercion to functions takes finite sums to pointwise sums (`ContMDiffSection.coe_sum`).
These structures allow function-linear maps on sections, in particular tensorial bundle
operators, to be expressed using the usual `LinearMap` API. The points of `M` separate sections
modulo the kernels of evaluation (`ContMDiffSection.eq_zero_of_forall_mem_ker_evalAlgHom_smul_top`),
as needed by the algebraic theory of differential operators between modules of sections.

For `m ≤ n`, every `Cⁿ` section is a `Cᵐ` section (`ContMDiffSection.ofLE`), linearly over the
ground field and injectively (`ContMDiffSection.ofLE_injective`).

Pullback along a `C^n` map takes values in the pullback bundle. It is linear over the
ground field and intertwines multiplication with composition of scalar functions, so it is
semilinear over the pullback of functions (`ContMDiffSection.pullbackSemilinearMap`).
Restriction to an open subset is pullback along its inclusion. No finite-dimensionality,
compactness, or boundary assumption is needed, and the construction works at every
differentiability order.

More generally, for a normed field extension `𝕜 ⊆ 𝕜'`, the sections of a `𝕜'`-vector bundle over
a `𝕜`-manifold form a module over the `𝕜'`-valued functions
(`ContMDiffSection.instModuleContMDiffMapOfNormedAlgebra`). This action extends the `𝕜`-valued
function action and the `𝕜'`-scalar action through constant functions, and commutes with pullback
and restriction. For `𝕜 = ℝ` and `𝕜' = ℂ` it makes the sections of a complex bundle over a real
manifold a module over the complex-valued functions. A map of sections acting fibrewise by linear
maps commutes with this action (`ContMDiffSection.map_smul_of_apply_eq`).

A `C^n` bundle map `φ : V₁ → V₂` over the identity acts on `C^n` sections linearly over the `C^n`
functions (`ContMDiffSection.clmApplyLinearMap`).

The sections of a finite-rank bundle over a finite manifold form a finite-dimensional space
(`ContMDiffSection.finiteDimensional_of_finite`).
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω} {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- On an empty base manifold, `C^n` sections form a subsingleton. -/
instance subsingleton_of_isEmpty [IsEmpty M] : Subsingleton Cₛ^n⟮I; F, V⟯ :=
  coe_injective.subsingleton

section Module

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- Sections form a module over the ring of scalar-valued functions of the same regularity. -/
instance instModuleContMDiffMap : Module C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ where
  smul_add f s t := by ext x; simp [smul_add]
  add_smul f g s := by ext x; simp [add_smul]
  mul_smul f g s := by ext x; simp [mul_smul]
  one_smul s := by ext x; simp
  zero_smul s := by ext x; simp
  smul_zero f := by ext x; simp

/-- Ground-field scalars and smooth scalar functions form a tower on sections. -/
instance instIsScalarTowerContMDiffMap : IsScalarTower 𝕜 C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ where
  smul_assoc c f s := by ext x; simp [mul_smul]

/-- Ground-field multiplication commutes with smooth-function multiplication on sections. -/
instance instSMulCommClassContMDiffMap : SMulCommClass 𝕜 C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ where
  smul_comm c f s := by ext x; simp [smul_comm c (f x)]

/-- The coercion of a finite sum of sections is the pointwise sum. -/
@[simp]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → Cₛ^n⟮I; F, V⟯) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum (coeAddHom I F n V) f s

variable (I F n V) in
/-- Evaluation of sections at a point as a ground-field linear map. -/
def evalLinearMap (x : M) : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] V x where
  toFun s := s x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalLinearMap_apply (x : M) (s : Cₛ^n⟮I; F, V⟯) : evalLinearMap I F n V x s = s x :=
  (rfl)

/-- For `m ≤ n`, `Cⁿ` sections as `Cᵐ` sections, as a ground-field linear map. -/
def ofLE {m : ℕ∞ω} (hmn : m ≤ n) : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^m⟮I; F, V⟯ where
  toFun s := ⟨s, s.contMDiff.of_le hmn⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_ofLE {m : ℕ∞ω} (hmn : m ≤ n) (s : Cₛ^n⟮I; F, V⟯) : ⇑(ofLE hmn s) = s :=
  (rfl)

theorem ofLE_eq_mk {m : ℕ∞ω} (hmn : m ≤ n) (s : Cₛ^n⟮I; F, V⟯) :
    ofLE hmn s = ⟨s, s.contMDiff.of_le hmn⟩ :=
  (rfl)

/-- Regarding a `Cⁿ` section as a `Cᵐ` section, for `m ≤ n`, is injective. -/
theorem ofLE_injective {m : ℕ∞ω} (hmn : m ≤ n) :
    Function.Injective (ofLE (I := I) (F := F) (V := V) (𝕜 := 𝕜) hmn) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using DFunLike.congr_fun h x

/-- The points of `M` separate sections: a section lying in `ker (ev x) • Γ(V)` for every point
`x` is zero. -/
theorem eq_zero_of_forall_mem_ker_evalAlgHom_smul_top (s : Cₛ^n⟮I; F, V⟯)
    (hs : ∀ x, s ∈ RingHom.ker
      ((ContMDiffMap.evalAlgHom x : C^n⟮I, M; 𝕜⟯ →ₐ[𝕜] 𝕜) : C^n⟮I, M; 𝕜⟯ →+* 𝕜) •
      (⊤ : Submodule C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯)) :
    s = 0 := by
  ext x
  refine Submodule.smul_induction_on (p := fun t : Cₛ^n⟮I; F, V⟯ ↦ t x = 0) (hs x) ?_ ?_
  · intro f hf t _
    rw [RingHom.mem_ker, RingHom.coe_coe, ContMDiffMap.evalAlgHom_apply] at hf
    simp [hf]
  · intro t u ht hu
    simp [ht, hu]

end Module

section Pullback

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

section

variable [∀ x, Nonempty (V x)]

-- Smoothness is checked using `Bundle.Pullback.contMDiff_iff`.
/-- Pull a section back along a `C^n` map, with values in the pullback bundle. -/
def pullback (s : Cₛ^n⟮I; F, V⟯) (g : C^n⟮I', N; I, M⟯) :
    Cₛ^n⟮I'; F, (ContinuousMap.ofClass g) *ᵖ V⟯ where
  toFun x := s (g x)
  contMDiff_toFun :=
    (Pullback.contMDiff_iff (ContinuousMap.ofClass g) g.contMDiff).2
      ⟨contMDiff_id, s.contMDiff.comp g.contMDiff⟩

/-- Pullback evaluates the original section at the image point. -/
-- Normalize the continuous-map coercion in the implicit pullback-fibre type.
@[simp]
theorem pullback_apply (s : Cₛ^n⟮I; F, V⟯) (g : C^n⟮I', N; I, M⟯) (x : N) :
    dsimp% only [ContinuousMap.coe_ofClass] (s.pullback g x = s (g x)) := (rfl)

end

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

@[simp]
theorem pullback_zero (g : C^n⟮I', N; I, M⟯) : (0 : Cₛ^n⟮I; F, V⟯).pullback g = 0 := by
  ext x
  exact rfl

@[simp]
theorem pullback_add (s t : Cₛ^n⟮I; F, V⟯) (g : C^n⟮I', N; I, M⟯) :
    (s + t).pullback g = s.pullback g + t.pullback g := by
  ext x
  exact rfl

@[simp]
theorem pullback_smul (c : 𝕜) (s : Cₛ^n⟮I; F, V⟯) (g : C^n⟮I', N; I, M⟯) :
    (c • s).pullback g = c • s.pullback g := by
  ext x
  exact rfl

/-- Pullback intertwines smooth-function multiplication with composition of functions. -/
@[simp]
theorem pullback_smul_function (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯)
    (g : C^n⟮I', N; I, M⟯) :
    (f • s).pullback g = f.comp g • s.pullback g := by
  ext x
  rw [smul_apply]
  change (f • s) (g x) = f (g x) • s (g x)
  exact smul_apply f s (g x)

variable (I F n V) in
/-- Pullback of sections along a `C^n` map as a ground-field linear map. -/
def pullbackLinearMap (g : C^n⟮I', N; I, M⟯) :
    Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^n⟮I'; F, (ContinuousMap.ofClass g) *ᵖ V⟯ where
  toFun s := s.pullback g
  map_add' s t := pullback_add s t g
  map_smul' c s := pullback_smul c s g

-- As for `pullback_apply`, normalize the implicit pullback-bundle type.
@[simp]
theorem pullbackLinearMap_apply (g : C^n⟮I', N; I, M⟯) (s : Cₛ^n⟮I; F, V⟯) :
    dsimp% only [ContinuousMap.coe_ofClass]
      (pullbackLinearMap I F n V g s = s.pullback g) := (rfl)

variable (I F n V) in
/-- Pullback of sections along a `C^n` map `g`, semilinear over the pullback `f ↦ f ∘ g` of
functions (`ContMDiffMap.compRightAlgHom`): `(f • s).pullback g = (f ∘ g) • s.pullback g`. -/
def pullbackSemilinearMap (g : C^n⟮I', N; I, M⟯) :
    Cₛ^n⟮I; F, V⟯ →ₛₗ[(ContMDiffMap.compRightAlgHom 𝕜 𝕜 g).toRingHom]
      Cₛ^n⟮I'; F, (ContinuousMap.ofClass g) *ᵖ V⟯ where
  toFun s := s.pullback g
  map_add' s t := pullback_add s t g
  map_smul' f s := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ContMDiffMap.compRightAlgHom_apply]
    exact pullback_smul_function f s g

-- As for `pullback_apply`, normalize the implicit pullback-bundle type.
@[simp]
theorem pullbackSemilinearMap_apply (g : C^n⟮I', N; I, M⟯) (s : Cₛ^n⟮I; F, V⟯) :
    dsimp% only [ContinuousMap.coe_ofClass]
      (pullbackSemilinearMap I F n V g s = s.pullback g) := (rfl)

end Pullback

section Restriction

variable [∀ x, Nonempty (V x)]

/-- Restriction of a section to an open subset, in the pullback bundle along its inclusion. -/
def restrict (s : Cₛ^n⟮I; F, V⟯) (U : Opens M) :
    Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ :=
  s.pullback (ContMDiffMap.subtypeVal U : C^n⟮I, U; I, M⟯)

/-- Restriction keeps the value at each point of the open subset. -/
-- Normalize the bundled inclusion in the implicit pullback-fibre type for simplification.
@[simp]
theorem restrict_apply (s : Cₛ^n⟮I; F, V⟯) (U : Opens M) (x : U) :
    dsimp% only [ContinuousMap.coe_mk] (s.restrict U x = s x) := (rfl)

/-- Restriction to an open subset is pullback along its inclusion. -/
theorem restrict_eq_pullback (s : Cₛ^n⟮I; F, V⟯) (U : Opens M) :
    s.restrict U = s.pullback (ContMDiffMap.subtypeVal U : C^n⟮I, U; I, M⟯) :=
  (rfl)

/-- An ambient section that agrees on an open neighbourhood with a section of the pullback
along an open inclusion is `C^n` at that point. -/
theorem contMDiffAt_of_eqOn_open {U : Opens M}
    (s : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯)
    {O : Set M} (ho : IsOpen O) (hOU : O ⊆ U)
    {g : ∀ x, V x} (heq : ∀ x (hx : x ∈ O), g x = s ⟨x, hOU hx⟩) {x : M} (hx : x ∈ O) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (T% g) x := by
  let u : U := ⟨x, hOU hx⟩
  let b : C(U, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hs : ContMDiff I (I.prod 𝓘(𝕜, F)) n
      (fun y : U ↦ TotalSpace.mk' F (y : M) (s y)) :=
    (Pullback.contMDiff_lift b contMDiff_subtypeVal).comp s.contMDiff
  apply (contMDiffAt_subtype_iff (x := u)).1
  apply hs.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(ho.preimage continuous_subtypeVal).mem_nhds hx] with y hy
  exact congrArg (TotalSpace.mk' F (y : M)) (heq y hy)

end Restriction

variable [∀ x, AddCommGroup (V x)]

/-- Closed support commutes with restriction to an open subset. -/
@[simp]
theorem tsupport_restrict (s : Cₛ^n⟮I; F, V⟯) (U : Opens M) :
    (s.restrict U).tsupport = Subtype.val ⁻¹' s.tsupport := by
  rw [tsupport_def, tsupport_def]
  -- The open carrier and the subtype of its underlying set are the same manifold.
  erw [U.isOpen.isOpenMap_subtypeVal.preimage_closure_eq_closure_preimage
    continuous_subtypeVal {x | s x ≠ 0}]
  -- Restriction evaluates at the inclusion, so the two nonzero loci agree.
  congr 1

variable [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

@[simp]
theorem restrict_zero (U : Opens M) : (0 : Cₛ^n⟮I; F, V⟯).restrict U = 0 := by
  exact pullback_zero _

@[simp]
theorem restrict_add (s t : Cₛ^n⟮I; F, V⟯) (U : Opens M) :
    (s + t).restrict U = s.restrict U + t.restrict U :=
  pullback_add s t _

@[simp]
theorem restrict_sub (s t : Cₛ^n⟮I; F, V⟯) (U : Opens M) :
    (s - t).restrict U = s.restrict U - t.restrict U :=
  map_sub (pullbackLinearMap I F n V (ContMDiffMap.subtypeVal U : C^n⟮I, U; I, M⟯)) s t

@[simp]
theorem restrict_smul (c : 𝕜) (s : Cₛ^n⟮I; F, V⟯) (U : Opens M) :
    (c • s).restrict U = c • s.restrict U :=
  pullback_smul c s _

/-- Restriction intertwines smooth-function multiplication with restriction of functions. -/
@[simp]
theorem restrict_smul_function (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F, V⟯) (U : Opens M) :
    (f • s).restrict U =
      f.comp (ContMDiffMap.subtypeVal U : C^n⟮I, U; I, M⟯) • s.restrict U :=
  pullback_smul_function f s _

variable (I F n V) in
/-- Restriction of sections to an open subset as a ground-field linear map. -/
def restrictLinearMap (U : Opens M) :
    Cₛ^n⟮I; F, V⟯ →ₗ[𝕜]
      Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ :=
  pullbackLinearMap I F n V (ContMDiffMap.subtypeVal U : C^n⟮I, U; I, M⟯)

-- As for `restrict_apply`, normalize the inclusion in the implicit pullback-bundle type.
@[simp]
theorem restrictLinearMap_apply (U : Opens M) (s : Cₛ^n⟮I; F, V⟯) :
    dsimp% only [ContinuousMap.coe_mk]
      (restrictLinearMap I F n V U s = s.restrict U) := (rfl)

@[simp]
theorem restrict_sum {ι : Type*} (t : Finset ι) (f : ι → Cₛ^n⟮I; F, V⟯) (U : Opens M) :
    (∑ i ∈ t, f i).restrict U = ∑ i ∈ t, (f i).restrict U :=
  map_sum (restrictLinearMap I F n V U) f t

/-! ### Functions with values in a normed algebra -/

section NormedAlgebra

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {n : ℕ∞ω} {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜' (V x)] [VectorBundle 𝕜' F V]

/-- Functions with values in a normed algebra `𝕜'` act by pointwise multiplication on the
sections of a `𝕜'`-vector bundle over a `𝕜`-manifold. When `𝕜' = 𝕜`,
`ContMDiffSection.instSMulContMDiffMap` takes precedence; both actions are pointwise. -/
instance (priority := low) instSMulContMDiffMapOfNormedAlgebra :
    SMul C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯ Cₛ^n⟮I; F, V⟯ :=
  ⟨fun f s ↦ ⟨fun x ↦ f x • s x, f.contMDiff.smul_totalSpace s.contMDiff⟩⟩

/-- Evaluation of the `𝕜'`-valued function action is fibrewise scalar multiplication. -/
@[simp]
theorem smul_apply_of_normedAlgebra (f : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯) (s : Cₛ^n⟮I; F, V⟯) (x : M) :
    (f • s) x = f x • s x := (rfl)

/-- A map of sections acting fibrewise by linear maps `Φ x : V x → V' x` commutes with the
multiplication by `𝕜'`-valued functions. -/
theorem map_smul_of_apply_eq {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    [NormedSpace 𝕜' F'] [IsScalarTower 𝕜 𝕜' F'] {V' : M → Type*} [∀ x, TopologicalSpace (V' x)]
    [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [∀ x, AddCommGroup (V' x)]
    [∀ x, Module 𝕜' (V' x)] [VectorBundle 𝕜' F' V'] {Φ : ∀ x, V x →ₗ[𝕜'] V' x}
    {G : Cₛ^n⟮I; F, V⟯ → Cₛ^n⟮I; F', V'⟯} (hGΦ : ∀ s x, G s x = Φ x (s x))
    (f : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯) (s : Cₛ^n⟮I; F, V⟯) :
    G (f • s) = f • G s :=
  ext fun x ↦ by simp only [hGΦ, smul_apply_of_normedAlgebra, map_smul]

/-- Constant `𝕜'`-scalars commute with `𝕜'`-valued functions acting on sections. -/
instance instSMulCommClassContMDiffMapOfNormedAlgebra :
    SMulCommClass 𝕜' C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯ Cₛ^n⟮I; F, V⟯ where
  smul_comm c f s := by ext x; simp [smul_comm c (f x)]

/-- `𝕜'`-valued functions commute with constant `𝕜'`-scalars acting on sections. -/
instance instSMulCommClassContMDiffMapOfNormedAlgebra' :
    SMulCommClass C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯ 𝕜' Cₛ^n⟮I; F, V⟯ :=
  .symm _ _ _

/-- A constant `𝕜'`-valued function acts on sections by its value. -/
@[simp]
theorem const_smul_of_normedAlgebra (c : 𝕜') (s : Cₛ^n⟮I; F, V⟯) :
    (ContMDiffMap.const c : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯) • s = c • s :=
  ext fun _ ↦ (rfl)

/-- Multiplication by a `𝕜'`-valued function is supported in both the support of the function and
that of the section. -/
theorem tsupport_smul_function_subset_of_normedAlgebra (f : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯)
    (s : Cₛ^n⟮I; F, V⟯) : (f • s).tsupport ⊆ _root_.tsupport f ∩ s.tsupport := by
  refine (tsupport_subset_iff ((_root_.isClosed_tsupport f).inter s.isClosed_tsupport)).2
    fun x hx ↦ ?_
  by_cases hf : x ∈ _root_.tsupport f
  · simp [s.eq_zero_of_notMem_tsupport fun hs ↦ hx ⟨hf, hs⟩]
  · simp [_root_.image_eq_zero_of_notMem_tsupport hf]

/-- Multiplication by a compactly supported `𝕜'`-valued function gives a compactly supported
section. -/
theorem isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra
    {f : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯} (hf : HasCompactSupport f) (s : Cₛ^n⟮I; F, V⟯) :
    IsCompact (f • s).tsupport :=
  hf.of_isClosed_subset (f • s).isClosed_tsupport
    ((tsupport_smul_function_subset_of_normedAlgebra f s).trans Set.inter_subset_left)

/-- Multiplication by a `𝕜'`-valued function preserves compact support of a section. -/
theorem isCompact_tsupport_smul_function_of_normedAlgebra (f : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯)
    {s : Cₛ^n⟮I; F, V⟯} (hs : IsCompact s.tsupport) : IsCompact (f • s).tsupport :=
  hs.of_isClosed_subset (f • s).isClosed_tsupport
    ((tsupport_smul_function_subset_of_normedAlgebra f s).trans Set.inter_subset_right)

section Pullback

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Pullback intertwines the `𝕜'`-valued function action with composition of functions. -/
@[simp]
theorem pullback_smul_function_of_normedAlgebra (f : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯)
    (s : Cₛ^n⟮I; F, V⟯) (g : C^n⟮I', N; I, M⟯) :
    (f • s).pullback g = f.comp g • s.pullback g := by
  ext x
  rw [smul_apply_of_normedAlgebra]
  change (f • s) (g x) = f (g x) • s (g x)
  exact smul_apply_of_normedAlgebra f s (g x)

/-- Restriction intertwines the `𝕜'`-valued function action with restriction of functions. -/
@[simp]
theorem restrict_smul_function_of_normedAlgebra (f : C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯)
    (s : Cₛ^n⟮I; F, V⟯) (U : Opens M) :
    (f • s).restrict U =
      f.comp (ContMDiffMap.subtypeVal U : C^n⟮I, U; I, M⟯) • s.restrict U :=
  pullback_smul_function_of_normedAlgebra f s _

end Pullback

variable [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]

/-- The sections of a `𝕜'`-vector bundle over a `𝕜`-manifold form a module over the ring of
`𝕜'`-valued functions of the same regularity. -/
instance (priority := low) instModuleContMDiffMapOfNormedAlgebra [ContMDiffRing 𝓘(𝕜, 𝕜') n 𝕜'] :
    Module C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯ Cₛ^n⟮I; F, V⟯ where
  one_smul s := by ext x; simp
  mul_smul f g s := by ext x; simp [mul_smul]
  smul_zero f := by ext x; simp
  smul_add f s t := by ext x; simp [smul_add]
  add_smul f g s := by ext x; simp [add_smul]
  zero_smul s := by ext x; simp

variable (𝕜' I F n V) in
/-- The `C^n` sections of a finite-rank `𝕜'`-vector bundle over a finite `𝕜`-manifold form a
finite-dimensional space over `𝕜'`, since they embed into the product of the fibres. -/
theorem finiteDimensional_of_finite [Finite M] [FiniteDimensional 𝕜' F] :
    FiniteDimensional 𝕜' Cₛ^n⟮I; F, V⟯ :=
  have : FiniteDimensional 𝕜' (Π x, V x) := VectorBundle.finiteDimensional_pi 𝕜' F V id
  FiniteDimensional.of_injective
    { coeAddHom I F n V with map_smul' := coe_smul_of_normedAlgebra :
      Cₛ^n⟮I; F, V⟯ →ₗ[𝕜'] Π x, V x }
    coe_injective

/-- Ground-field scalars, acting on `𝕜'`-valued functions, and these functions form a tower on
sections. -/
instance instIsScalarTowerContMDiffMapOfNormedAlgebra [ContMDiffRing 𝓘(𝕜, 𝕜') n 𝕜']
    [∀ x, IsScalarTower 𝕜 𝕜' (V x)] :
    IsScalarTower 𝕜 C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯ Cₛ^n⟮I; F, V⟯ where
  smul_assoc c f s := by ext x; simp

/-- `𝕜`-valued functions, acting on `𝕜'`-valued functions by `ContMDiffMap.instSMul'`, and
`𝕜'`-valued functions form a tower on sections. -/
instance instIsScalarTowerContMDiffMapContMDiffMapOfNormedAlgebra
    [∀ x, IsScalarTower 𝕜 𝕜' (V x)] :
    IsScalarTower C^n⟮I, M; 𝕜⟯ C^n⟮I, M; 𝓘(𝕜, 𝕜'), 𝕜'⟯ Cₛ^n⟮I; F, V⟯ where
  smul_assoc f g s := by
    ext x
    rw [smul_apply_of_normedAlgebra, smul_apply, smul_apply_of_normedAlgebra]
    exact smul_assoc (f x) (g x) (s x)

end NormedAlgebra

section BundleMap

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {V₁ V₂ : M → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul 𝕜 (V₂ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]

@[simp]
theorem clmApply_smul (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯)
    (f : C^n⟮I, M; 𝕜⟯) (s : Cₛ^n⟮I; F₁, V₁⟯) : φ.clmApply (f • s) = f • φ.clmApply s := by
  ext x
  simp

/-- A `C^n` bundle map `φ : V₁ → V₂` over the identity, acting on `C^n` sections linearly over the
`C^n` functions. -/
def clmApplyLinearMap (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯) :
    Cₛ^n⟮I; F₁, V₁⟯ →ₗ[C^n⟮I, M; 𝕜⟯] Cₛ^n⟮I; F₂, V₂⟯ where
  toFun := φ.clmApply
  map_add' := φ.clmApply_add
  map_smul' := φ.clmApply_smul

@[simp]
theorem clmApplyLinearMap_apply (φ : Cₛ^n⟮I; F₁ →L[𝕜] F₂, fun x ↦ V₁ x →L[𝕜] V₂ x⟯)
    (s : Cₛ^n⟮I; F₁, V₁⟯) : φ.clmApplyLinearMap s = φ.clmApply s := (rfl)

end BundleMap

end ContMDiffSection
