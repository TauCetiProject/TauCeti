/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.RepresentationTheory.BoundedContinuousFunction
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Bounded automorphic functions on adelic unitary groups

A bounded automorphic function is a bounded continuous complex function on the
adelic unitary group, invariant under the rational points of a framed hermitian
space, and fixed on the right by an open subgroup of the finite adelic group.
These functions form a smooth representation of the finite adelic group by right
translation. Their supremum norm is invariant under this action. Every function
has a level contained in the standard compact open subgroup.

This is the underlying space in which one imposes a convolution eigencondition
to define automorphic forms of a prescribed archimedean type.

More loosely, a function on the adelic unitary group is automorphic
(`TauCeti.FramedHermitianSpace.IsAutomorphicFunction`) if it is continuous and
invariant under the rational points, with no level, smoothness or growth condition;
bounded automorphic functions are automorphic
(`TauCeti.FramedHermitianSpace.BoundedAutomorphicFunction.isAutomorphicFunction`).
Constants are automorphic, and so are continuous functions of one or two automorphic functions
(`TauCeti.FramedHermitianSpace.IsAutomorphicFunction.map`,
`TauCeti.FramedHermitianSpace.IsAutomorphicFunction.map₂`), such as sums and products.

The definition follows [ShortProof], grh-lean (https://github.com/lsernau/grh-lean),
commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
`grh/src/Lib/Adelic/AutomorphicForms/Basic.lean`
(`New.Space.IsAutomorphic`, the boundedness clause of `New.Space.IsForm`, and
`New.Space.formRep`). The construction here uses bounded continuous functions and
the subrepresentation of smooth vectors. No source code is copied.
`TauCeti.FramedHermitianSpace.IsAutomorphicFunction` follows `New.Exchange.IsAutFunction` in
`grh/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of the same revision.
Its closure under continuous operations (`IsAutomorphicFunction.map₂`) follows
`New.Space.IsAutomorphic.map₂` and `New.Space.isAutomorphic_const` in
`src/Lib/Adelic/AutomorphicForms/Basic.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0, which
descends from grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open BoundedContinuousFunction NumberField

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The bounded automorphic functions on `V`: the left rational invariants among
the smooth vectors for finite right translation on bounded continuous functions. -/
def boundedAutomorphicFunctions :
    Subrepresentation ((rightRegular ℂ ℂ (adelicUnitaryGroup E s)).comp
      (adelicUnitaryGroup.ofFinite E s)) :=
  leftInvariantSubrepresentation ℂ ℂ (V.rationalPoints : Set _) (adelicUnitaryGroup.ofFinite E s) ⊓
    Representation.smoothVectors ((rightRegular ℂ ℂ (adelicUnitaryGroup E s)).comp
      (adelicUnitaryGroup.ofFinite E s))

/-- A bounded continuous function is automorphic precisely when it is invariant
under rational points and fixed by an open subgroup at the finite places. -/
@[simp]
theorem mem_boundedAutomorphicFunctions_iff (f : adelicUnitaryGroup E s →ᵇ ℂ) :
    f ∈ V.boundedAutomorphicFunctions ↔
      (∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) ∧
      ∃ K : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
        ∀ k ∈ K, ∀ g, f (g * adelicUnitaryGroup.ofFinite E s k) = f g := by
  rw [boundedAutomorphicFunctions, ← SetLike.mem_coe, Subrepresentation.coe_inf,
    Set.mem_inter_iff]
  simp only [SetLike.mem_coe, mem_leftInvariantSubrepresentation_iff,
    Representation.mem_smoothVectors_iff_exists_openSubgroup_mem_invariants]
  refine and_congr Iff.rfl ?_
  apply exists_congr
  intro K
  simp only [Representation.mem_invariants, BoundedContinuousFunction.ext_iff,
    MonoidHom.comp_apply, rightRegular_apply, Subgroup.coe_subtype, Subtype.forall,
    OpenSubgroup.mem_toSubgroup]

/-- The space of bounded automorphic functions, carrying its inherited supremum norm. -/
abbrev BoundedAutomorphicFunction : Type _ := V.boundedAutomorphicFunctions.toSubmodule

/-- Finite right translation on bounded automorphic functions. -/
noncomputable def boundedAutomorphicRepresentation :
    Representation ℂ (finiteAdelicUnitaryGroup E ι) V.BoundedAutomorphicFunction :=
  V.boundedAutomorphicFunctions.toRepresentation

variable {V}

instance : CoeFun V.BoundedAutomorphicFunction (fun _ ↦ adelicUnitaryGroup E s → ℂ) :=
  ⟨fun f ↦ f.val⟩

/-- Bounded automorphic functions are equal when they agree at every point. -/
@[ext]
theorem BoundedAutomorphicFunction.ext {f h : V.BoundedAutomorphicFunction}
    (hfh : ∀ g, f g = h g) : f = h := by
  apply Subtype.ext
  exact BoundedContinuousFunction.ext hfh

/-- Bounded automorphic functions are continuous. -/
@[fun_prop]
theorem BoundedAutomorphicFunction.continuous (f : V.BoundedAutomorphicFunction) :
    Continuous f := f.val.continuous

/-- Bounded automorphic functions are invariant under rational points. -/
theorem BoundedAutomorphicFunction.rationalPoint_mul (f : V.BoundedAutomorphicFunction)
    {γ : adelicUnitaryGroup E s} (hγ : γ ∈ V.rationalPoints) (g : adelicUnitaryGroup E s) :
    f (γ * g) = f g :=
  ((V.mem_boundedAutomorphicFunctions_iff f.val).1 f.property).1 γ hγ g

/-- If `F` is left invariant under the rational points `Γ_V`, then `x ↦ F (g * x)` is left invariant
under the rational points `Γ_{V · g} = g⁻¹ Γ_V g` of the moved space. -/
theorem rationalPoint_mul_op_smul {X : Type*} {F : adelicUnitaryGroup E s → X}
    (hF : ∀ γ ∈ V.rationalPoints, ∀ x, F (γ * x) = F x) (g : adelicUnitaryGroup E s) :
    ∀ γ ∈ (MulOpposite.op g • V).rationalPoints, ∀ x, F (g * (γ * x)) = F (g * x) := by
  intro γ hγ x
  rw [V.rationalPoints_smul] at hγ
  obtain ⟨ν, hν, rfl⟩ := Subgroup.mem_map.1 hγ
  simpa [mul_assoc] using hF ν hν (g * x)

/-- A function `f` on the adelic unitary group `G(s)` is **automorphic** for `V` if it is
continuous and left invariant under the rational points `Γ_V`, that is a continuous function on
`Γ_V \ G(s)`. No level, smoothness or growth condition is asked. -/
structure IsAutomorphicFunction (V : FramedHermitianSpace E s) {X : Type*} [TopologicalSpace X]
    (f : adelicUnitaryGroup E s → X) : Prop where
  /-- An automorphic function is continuous. -/
  continuous : Continuous f
  /-- An automorphic function is left invariant under the rational points. -/
  rationalPoint_mul ⦃γ : adelicUnitaryGroup E s⦄ : γ ∈ V.rationalPoints → ∀ g, f (γ * g) = f g

/-- A bounded automorphic function is automorphic. -/
theorem BoundedAutomorphicFunction.isAutomorphicFunction (f : V.BoundedAutomorphicFunction) :
    V.IsAutomorphicFunction f :=
  ⟨f.continuous, fun _ hγ ↦ f.rationalPoint_mul hγ⟩

section Closure

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable (V) in
/-- Constant functions are automorphic. -/
@[simp]
theorem isAutomorphicFunction_const (x : X) :
    V.IsAutomorphicFunction fun _ : adelicUnitaryGroup E s ↦ x :=
  ⟨continuous_const, fun _ _ _ ↦ rfl⟩

/-- A continuous function of the values of an automorphic function is automorphic. -/
theorem IsAutomorphicFunction.map {f : adelicUnitaryGroup E s → X}
    (hf : V.IsAutomorphicFunction f) {φ : X → Y} (hφ : Continuous φ) :
    V.IsAutomorphicFunction fun g ↦ φ (f g) :=
  ⟨hφ.comp hf.continuous, fun _ hγ g ↦ congrArg φ (hf.rationalPoint_mul hγ g)⟩

/-- A continuous function of the values of two automorphic functions, such as their sum or their
product, is automorphic. -/
theorem IsAutomorphicFunction.map₂ {f : adelicUnitaryGroup E s → X}
    {f' : adelicUnitaryGroup E s → Y} (hf : V.IsAutomorphicFunction f)
    (hf' : V.IsAutomorphicFunction f') {φ : X → Y → Z} (hφ : Continuous (Function.uncurry φ)) :
    V.IsAutomorphicFunction fun g ↦ φ (f g) (f' g) :=
  ⟨hφ.comp (hf.continuous.prodMk hf'.continuous), fun _ hγ g ↦
    congrArg₂ φ (hf.rationalPoint_mul hγ g) (hf'.rationalPoint_mul hγ g)⟩

end Closure

/-- Every bounded automorphic function is fixed by an open finite subgroup. -/
theorem BoundedAutomorphicFunction.exists_openSubgroup (f : V.BoundedAutomorphicFunction) :
    ∃ K : OpenSubgroup (finiteAdelicUnitaryGroup E ι),
      ∀ k ∈ K, ∀ g, f (g * adelicUnitaryGroup.ofFinite E s k) = f g :=
  ((V.mem_boundedAutomorphicFunctions_iff f.val).1 f.property).2

/-- The complex conjugate of a bounded automorphic function is a bounded automorphic
function. -/
theorem star_mem_boundedAutomorphicFunctions (F : V.BoundedAutomorphicFunction) :
    star F.val ∈ V.boundedAutomorphicFunctions := by
  obtain ⟨K, hK⟩ := F.exists_openSubgroup
  refine (V.mem_boundedAutomorphicFunctions_iff _).mpr ⟨fun γ hγ g ↦ ?_, K, fun k hk g ↦ ?_⟩
  · simpa using congrArg (starRingEnd ℂ) (F.rationalPoint_mul hγ g)
  · simpa using congrArg (starRingEnd ℂ) (hK k hk g)

/-- The finite action coerces to right translation of bounded continuous functions. -/
@[simp]
theorem coe_boundedAutomorphicRepresentation_apply (k : finiteAdelicUnitaryGroup E ι)
    (f : V.BoundedAutomorphicFunction) :
    (V.boundedAutomorphicRepresentation k f : adelicUnitaryGroup E s →ᵇ ℂ) =
      rightRegular ℂ ℂ (adelicUnitaryGroup E s) (adelicUnitaryGroup.ofFinite E s k) f.val := by
  simp only [boundedAutomorphicRepresentation, Subrepresentation.coe_toRepresentation_apply,
    MonoidHom.comp_apply]

/-- The finite action is right translation by `(1, k)`, pointwise. -/
theorem boundedAutomorphicRepresentation_apply (k : finiteAdelicUnitaryGroup E ι)
    (f : V.BoundedAutomorphicFunction) (x : adelicUnitaryGroup E s) :
    V.boundedAutomorphicRepresentation k f x = f (x * adelicUnitaryGroup.ofFinite E s k) := by
  simp

/-- Finite right translation preserves the supremum norm. -/
theorem norm_boundedAutomorphicRepresentation (k : finiteAdelicUnitaryGroup E ι)
    (f : V.BoundedAutomorphicFunction) :
    ‖V.boundedAutomorphicRepresentation k f‖ = ‖f‖ := by
  rw [← Submodule.norm_coe, coe_boundedAutomorphicRepresentation_apply, norm_rightRegular,
    Submodule.norm_coe]

/-- Finite right translation is a smooth representation. -/
instance : Representation.IsSmooth V.boundedAutomorphicRepresentation := by
  unfold boundedAutomorphicRepresentation
  exact Representation.le_smoothVectors_iff.mp inf_le_right

variable (V)

/-- Constant functions are bounded automorphic functions. -/
def BoundedAutomorphicFunction.const (c : ℂ) : V.BoundedAutomorphicFunction :=
  ⟨BoundedContinuousFunction.const _ c,
    (V.mem_boundedAutomorphicFunctions_iff _).2 ⟨by simp, ⊤, by simp⟩⟩

@[simp]
theorem BoundedAutomorphicFunction.coe_const (c : ℂ) :
    (BoundedAutomorphicFunction.const V c : adelicUnitaryGroup E s →ᵇ ℂ) =
      BoundedContinuousFunction.const _ c := (rfl)

/-- The norm of a constant automorphic function is the absolute value of its value. -/
theorem BoundedAutomorphicFunction.norm_const (c : ℂ) :
    ‖BoundedAutomorphicFunction.const V c‖ = ‖c‖ := by
  rw [← Submodule.norm_coe, BoundedAutomorphicFunction.coe_const,
    BoundedContinuousFunction.norm_const_eq]

/-- Construct a bounded automorphic function from a continuous, uniformly bounded
function invariant under rational points and an open finite subgroup. -/
def BoundedAutomorphicFunction.ofFunction (f : adelicUnitaryGroup E s → ℂ)
    (hf : Continuous f) (C : ℝ) (hC : ∀ g, ‖f g‖ ≤ C)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : ∀ k ∈ K, ∀ g, f (g * adelicUnitaryGroup.ofFinite E s k) = f g) :
    V.BoundedAutomorphicFunction :=
  ⟨ofNormedAddCommGroup f hf C hC,
    (V.mem_boundedAutomorphicFunctions_iff _).2 ⟨hΓ, K, hK⟩⟩

@[simp]
theorem BoundedAutomorphicFunction.coe_ofFunction (f : adelicUnitaryGroup E s → ℂ)
    (hf : Continuous f) (C : ℝ) (hC : ∀ g, ‖f g‖ ≤ C)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : ∀ k ∈ K, ∀ g, f (g * adelicUnitaryGroup.ofFinite E s k) = f g) :
    (BoundedAutomorphicFunction.ofFunction V f hf C hC hΓ K hK :
      adelicUnitaryGroup E s →ᵇ ℂ) = ofNormedAddCommGroup f hf C hC := (rfl)

variable {V} in
/-- The right translate `F(· x)` of a bounded automorphic function `F` by `x ∈ G_∞(s)`. -/
def BoundedAutomorphicFunction.translateInfinite (F : V.BoundedAutomorphicFunction)
    (x : infiniteAdelicUnitaryGroup E s) : V.BoundedAutomorphicFunction :=
  .ofFunction V (fun g ↦ F (g * adelicUnitaryGroup.ofInfinite E s x))
    (F.continuous.comp (continuous_mul_const _)) ‖F.val‖ (fun _ ↦ F.val.norm_coe_le_norm _)
    (fun γ hγ g ↦ by simpa only [mul_assoc] using F.rationalPoint_mul hγ _)
    F.exists_openSubgroup.choose fun k hk g ↦ by
      simpa only [mul_assoc, adelicUnitaryGroup.ofInfinite_mul_ofFinite] using
        F.exists_openSubgroup.choose_spec k hk (g * adelicUnitaryGroup.ofInfinite E s x)

variable {V} in
/-- The right translate of `F` by `x ∈ G_∞(s)` is the function `g ↦ F(g x)`. -/
@[simp]
theorem BoundedAutomorphicFunction.coe_translateInfinite (F : V.BoundedAutomorphicFunction)
    (x : infiniteAdelicUnitaryGroup E s) :
    ⇑(F.translateInfinite x) = fun g ↦ F (g * adelicUnitaryGroup.ofInfinite E s x) := by
  rw [translateInfinite, coe_ofFunction, coe_ofNormedAddCommGroup]

/-- Bounded automorphic functions of level `K` are the `K`-fixed vectors. -/
def boundedAutomorphicFunctionsOfLevel (K : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    Submodule ℂ V.BoundedAutomorphicFunction :=
  Representation.invariants (V.boundedAutomorphicRepresentation.comp K.subtype)

/-- The bounded automorphic functions of level `K` are the invariants of `K` acting by right
translation. -/
theorem boundedAutomorphicFunctionsOfLevel_eq_invariants
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) :
    V.boundedAutomorphicFunctionsOfLevel K =
      Representation.invariants (V.boundedAutomorphicRepresentation.comp K.subtype) :=
  (rfl)

/-- The level condition is pointwise right invariance. -/
@[simp]
theorem mem_boundedAutomorphicFunctionsOfLevel_iff
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) (f : V.BoundedAutomorphicFunction) :
    f ∈ V.boundedAutomorphicFunctionsOfLevel K ↔
      ∀ k ∈ K, ∀ g, f (g * adelicUnitaryGroup.ofFinite E s k) = f g := by
  simp only [boundedAutomorphicFunctionsOfLevel, Representation.mem_invariants,
    MonoidHom.comp_apply, BoundedAutomorphicFunction.ext_iff,
    coe_boundedAutomorphicRepresentation_apply, rightRegular_apply,
    Subgroup.coe_subtype, Subtype.forall]

/-- Every bounded automorphic function has a compact open level inside the standard
integral subgroup. -/
theorem BoundedAutomorphicFunction.exists_isUnitaryLevel (f : V.BoundedAutomorphicFunction) :
    ∃ K : Subgroup (finiteAdelicUnitaryGroup E ι), IsUnitaryLevel K ∧
      f ∈ V.boundedAutomorphicFunctionsOfLevel K := by
  obtain ⟨U, hU⟩ := f.exists_openSubgroup
  refine ⟨(U : Subgroup _) ⊓ integralAdelicUnitaryGroup E ι,
    ⟨inf_le_right, U.isOpen.inter (isOpen_integralAdelicUnitaryGroup E ι)⟩, ?_⟩
  rw [mem_boundedAutomorphicFunctionsOfLevel_iff]
  exact fun k hk ↦ hU k hk.1

end TauCeti.FramedHermitianSpace
