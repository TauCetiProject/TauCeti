/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.InvariantVectorField.RightTranslationDeriv
public import TauCeti.RepresentationTheory.Coinduced.ContMDiff
public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.FunLeft

/-!
# Compact-finite vectors in differentiable induction

A vector in the compact-finite part is still a function on the whole group.
We allow any homomorphism κ into the group. The usual choice is the inclusion
of a maximal compact subgroup.
Its derivative in a tangent direction at one is specified by
differentiating its right translates at the identity. This description avoids
a choice of topology on the space of functions. The derivative, when
it exists in the compact-finite part, is unique and linear in both arguments separately.

For normalized induction keep the character twist in the inducing action.
The twist adds the scalar factor `χ p` in the covariance law. For normalized induction
one takes `χ = δ_P^{1/2}`, times any further character `e^ν`.
-/

public noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace Representation

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {P G : Type*} [Monoid P] [Monoid G] [TopologicalSpace G] [ChartedSpace H G]
  [ContMDiffMul I ∞ G] (φ : P →* G)
  {R V : Type*} [Field R] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Module R V]
  [SMulCommClass 𝕜 R V] [ContinuousConstSMul R V] (σ : Representation R P V)
  {K : Type*} [Monoid K] (κ : K →* G)

/-- Restrict right translation on smooth covariant functions along κ
and take its locally finite vectors. -/
abbrev kFiniteContMDiffCoind : Subrepresentation
    ((contMDiffCoind I ∞ φ σ).toRepresentation.comp κ) :=
  gFiniteSubrepresentation (k := R) (G := K) (V := (contMDiffCoind I ∞ φ σ).toSubmodule)
    ((contMDiffCoind I ∞ φ σ).toRepresentation.comp κ)

variable {I φ σ κ}

namespace kFiniteContMDiffCoind

/-- View a compact-finite vector as a function on the whole group. -/
def value : (kFiniteContMDiffCoind I φ σ κ).toSubmodule →ₗ[R] (G → V) :=
  (coindV φ σ).subtype.comp ((contMDiffCoind I ∞ φ σ).toSubmodule.subtype.comp
    (kFiniteContMDiffCoind I φ σ κ).toSubmodule.subtype)

/-- Evaluation agrees with the function underlying the nested submodules. -/
theorem value_apply (f : (kFiniteContMDiffCoind I φ σ κ).toSubmodule) (x : G) :
    value f x = f.val.val.val x :=
  (rfl)

/-- Passing to the underlying function loses no information. -/
theorem value_injective :
    Function.Injective (value (I := I) (φ := φ) (σ := σ) (κ := κ)) :=
  (coindV φ σ).subtype_injective.comp
    ((contMDiffCoind I ∞ φ σ).toSubmodule.subtype_injective.comp
      (kFiniteContMDiffCoind I φ σ κ).toSubmodule.subtype_injective)

/-- The underlying function is smooth. -/
theorem contMDiff_value (f : (kFiniteContMDiffCoind I φ σ κ).toSubmodule) :
    ContMDiff I 𝓘(𝕜, V) ∞ (value f) :=
  (mem_contMDiffCoind f.val.val).mp f.val.property

/-- Left translation by `φ p` acts by the inducing representation. -/
theorem value_mul_left (f : (kFiniteContMDiffCoind I φ σ κ).toSubmodule) (p : P) (x : G) :
    value f (φ p * x) = σ p (value f x) :=
  mem_coindV.mp f.val.val.property p x

/-- Twisting the inducing action by `χ` multiplies the covariance law by `χ p`. -/
theorem value_mul_left_charTwist (χ : P →* Rˣ)
    (f : (kFiniteContMDiffCoind I φ (charTwist χ σ) κ).toSubmodule) (p : P) (x : G) :
    value f (φ p * x) = (χ p : R) • σ p (value f x) := by
  rw [value_mul_left, charTwist_apply_apply]

/-- The action of `k` sends the value at `x` to the old value at `x * κ k`. -/
@[simp]
theorem value_toRepresentation_apply (f : (kFiniteContMDiffCoind I φ σ κ).toSubmodule)
    (k : K) (x : G) :
    value ((kFiniteContMDiffCoind I φ σ κ).toRepresentation k f) x = value f (x * κ k) := by
  rw [value_apply, value_apply, Subrepresentation.coe_toRepresentation_apply,
    MonoidHom.comp_apply, Subrepresentation.coe_toRepresentation_apply, coe_coind_apply]

/-- Compact-finite vectors are determined by their values. -/
@[ext]
theorem ext {f g : (kFiniteContMDiffCoind I φ σ κ).toSubmodule}
    (h : ∀ x, value f x = value g x) : f = g :=
  value_injective (funext h)

private theorem isGFinite_iff_finiteDimensional_span (κ : K →* G)
    (v : (contMDiffCoind I ∞ φ σ).toSubmodule) :
    IsGFinite ((contMDiffCoind I ∞ φ σ).toRepresentation.comp κ) v ↔
      FiniteDimensional R (Submodule.span R (Set.range fun k x ↦ v.val.val (x * κ k))) := by
  let ρ : Representation R K (contMDiffCoind I ∞ φ σ).toSubmodule :=
    (contMDiffCoind I ∞ φ σ).toRepresentation.comp κ
  let τ : Representation R K (G → V) := (rightRegular R G V).comp κ
  let L : IntertwiningMap ρ τ := {
    toLinearMap := (coindV φ σ).subtype.comp (contMDiffCoind I ∞ φ σ).toSubmodule.subtype
    isIntertwining' k := by
      ext w x
      simp only [ρ, τ, LinearMap.comp_apply, MonoidHom.comp_apply, rightRegular_apply,
        Submodule.subtype_apply, Subrepresentation.coe_toRepresentation_apply]
      exact coe_coind_apply φ σ (κ k) x w.val }
  have hL : Function.Injective L :=
    (coindV φ σ).subtype_injective.comp (contMDiffCoind I ∞ φ σ).toSubmodule.subtype_injective
  have h : ρ.IsGFinite v ↔ τ.IsGFinite (L v) := by
    constructor
    · exact fun hv ↦ hv.map L
    · exact fun hv ↦ IsGFinite.of_injective L hL hv
  refine h.trans ?_
  have hkv : (fun k ↦ τ k (L v)) = fun k x ↦ v.val.val (x * κ k) := by
    funext k x
    exact rightRegular_apply (κ k) (L v) x
  rw [isGFinite_iff, hkv]

/-- The right translates of a compact-finite vector by elements of `K` span a
finite-dimensional space of functions on the whole monoid. -/
theorem finiteDimensional_span_value (f : (kFiniteContMDiffCoind I φ σ κ).toSubmodule) :
    FiniteDimensional R (Submodule.span R (Set.range fun k x ↦ value f (x * κ k))) :=
  (isGFinite_iff_finiteDimensional_span κ f.val).mp
    ((mem_gFiniteSubrepresentation _).mp f.property)

/-- A function comes from a compact-finite vector exactly when it is smooth, is covariant
and has finite-dimensional span of right translates along `κ`. -/
theorem exists_value_eq_iff (u : G → V) :
    (∃ f : (kFiniteContMDiffCoind I φ σ κ).toSubmodule, value f = u) ↔
      ContMDiff I 𝓘(𝕜, V) ∞ u ∧ (∀ p x, u (φ p * x) = σ p (u x)) ∧
      FiniteDimensional R (Submodule.span R (Set.range fun k x ↦ u (x * κ k))) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨contMDiff_value f, value_mul_left f, finiteDimensional_span_value f⟩
  · rintro ⟨hu, hp, hk⟩
    let v : coindV φ σ := ⟨u, mem_coindV.mpr hp⟩
    let w : (contMDiffCoind I ∞ φ σ).toSubmodule := ⟨v, (mem_contMDiffCoind v).mpr hu⟩
    refine ⟨⟨w, (mem_gFiniteSubrepresentation _).mpr ?_⟩, rfl⟩
    exact (isGFinite_iff_finiteDimensional_span κ w).mpr hk

/-- After evaluating at `x`, the orbit map is differentiable. -/
theorem mdifferentiable_value_mul_left (f : (kFiniteContMDiffCoind I φ σ κ).toSubmodule)
    (x : G) : MDifferentiable I 𝓘(𝕜, V) (fun a ↦ value f (x * a)) :=
  ((contMDiff_value f).comp (contMDiff_mul_left (a := x))).mdifferentiable (by simp)

/-- `HasDerivative X f g` says that the compact-finite vector `g` is the derivative of `f`
in direction `X`. At every `x`, its value is the differential at one of `a ↦ value f (x * a)`
applied to `X`. This condition does not assert existence of such a vector. -/
def HasDerivative (X : TangentSpace I (1 : G))
    (f g : (kFiniteContMDiffCoind I φ σ κ).toSubmodule) : Prop :=
  value g = TauCeti.rightTranslationDeriv X (value f)

/-- The function represented by a derivative vector is the right derivative. -/
theorem hasDerivative_def (X : TangentSpace I (1 : G))
    (f g : (kFiniteContMDiffCoind I φ σ κ).toSubmodule) :
    HasDerivative X f g ↔ value g = TauCeti.rightTranslationDeriv X (value f) :=
  Iff.rfl

/-- For smooth multiplication on a group, one may equivalently differentiate along
the left-invariant vector field associated to `X`. -/
theorem hasDerivative_iff_frameDeriv {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [ContMDiffMul I ∞ G] {φ : P →* G} {κ : K →* G}
    (X : GroupLieAlgebra I G) (f g : (kFiniteContMDiffCoind I φ σ κ).toSubmodule) :
    HasDerivative X f g ↔ value g = TauCeti.frameDeriv I mulInvariantVectorField X (value f) := by
  rw [hasDerivative_def, TauCeti.rightTranslationDeriv_eq_frameDeriv
    (fun a ↦ (contMDiff_mul_left (I := I) (a := a) (n := ∞)).mdifferentiable (by simp))]

/-- Pointwise criterion for a derivative vector. -/
theorem hasDerivative_iff (X : TangentSpace I (1 : G))
    (f g : (kFiniteContMDiffCoind I φ σ κ).toSubmodule) :
    HasDerivative X f g ↔
      ∀ x, value g x = mvfderiv I (fun a ↦ value f (x * a)) 1 X := by
  rw [hasDerivative_def, funext_iff]
  simp only [TauCeti.rightTranslationDeriv_apply]

/-- A compact-finite vector has at most one derivative in a given direction. -/
theorem HasDerivative.unique {X : TangentSpace I (1 : G)}
    {f g h : (kFiniteContMDiffCoind I φ σ κ).toSubmodule}
    (hg : HasDerivative X f g) (hh : HasDerivative X f h) : g = h := by
  rw [hasDerivative_def] at hg hh
  exact value_injective (hg.trans hh.symm)

/-- The zero vector has zero derivative in every direction. -/
@[simp]
theorem HasDerivative.zero (X : TangentSpace I (1 : G)) :
    HasDerivative (φ := φ) (σ := σ) (κ := κ) X 0 0 := by
  rw [hasDerivative_def, map_zero]
  exact (TauCeti.rightTranslationDeriv_const X (0 : V)).symm

/-- Differentiation of compact-finite vectors is additive whenever the derivatives exist. -/
theorem HasDerivative.add {X : TangentSpace I (1 : G)}
    {f g f' g' : (kFiniteContMDiffCoind I φ σ κ).toSubmodule}
    (hf : HasDerivative X f f') (hg : HasDerivative X g g') :
    HasDerivative X (f + g) (f' + g') := by
  rw [hasDerivative_def] at hf hg ⊢
  rw [map_add, map_add, TauCeti.rightTranslationDeriv_add _
    (fun x ↦ mdifferentiable_value_mul_left f x 1)
    (fun x ↦ mdifferentiable_value_mul_left g x 1), hf, hg]

/-- Scaling the vector by a coefficient in `R` scales its derivative by the same coefficient. -/
theorem HasDerivative.const_smul {X : TangentSpace I (1 : G)}
    {f g : (kFiniteContMDiffCoind I φ σ κ).toSubmodule} (hg : HasDerivative X f g) (a : R) :
    HasDerivative X (a • f) (a • g) := by
  rw [hasDerivative_def] at hg ⊢
  rw [map_smul, map_smul, TauCeti.rightTranslationDeriv_const_smul, hg]

/-- The derivative in the zero direction vanishes. -/
@[simp]
theorem HasDerivative.zero_direction (f : (kFiniteContMDiffCoind I φ σ κ).toSubmodule) :
    HasDerivative 0 f 0 := by
  rw [hasDerivative_def, map_zero, TauCeti.rightTranslationDeriv_zero_direction]

/-- Derivatives of the same vector add when their directions are added. -/
theorem HasDerivative.add_direction {X Y : TangentSpace I (1 : G)}
    {f g h : (kFiniteContMDiffCoind I φ σ κ).toSubmodule}
    (hg : HasDerivative X f g) (hh : HasDerivative Y f h) :
    HasDerivative (X + Y) f (g + h) := by
  rw [hasDerivative_def] at hg hh ⊢
  rw [map_add, TauCeti.rightTranslationDeriv_add_direction, hg, hh]

/-- Scaling the direction by a scalar in the ground field scales the derivative
via the coefficient algebra. This includes real directions and complex coefficients. -/
theorem HasDerivative.smul_direction [Algebra 𝕜 R] [IsScalarTower 𝕜 R V]
    {X : TangentSpace I (1 : G)} {f g : (kFiniteContMDiffCoind I φ σ κ).toSubmodule}
    (hg : HasDerivative X f g) (a : 𝕜) :
    HasDerivative (a • X) f (algebraMap 𝕜 R a • g) := by
  rw [hasDerivative_def] at hg ⊢
  rw [map_smul, TauCeti.rightTranslationDeriv_smul_direction, hg, algebraMap_smul]

section Character

variable {F : Type*} [NormedField F] [NormedAlgebra 𝕜 F] {τ : Representation F P F}

/-- A smooth character extending the inducing action yields a nonzero compact-finite vector.
Its derivative in any direction is the corresponding scalar multiple of the vector. -/
theorem exists_hasDerivative_of_character (κ : K →* G) (χ : G →* F)
    (hχ : ContMDiff I 𝓘(𝕜, F) ∞ χ) (hτ : ∀ p, τ p 1 = χ (φ p))
    (X : TangentSpace I (1 : G)) :
    ∃ f : (kFiniteContMDiffCoind I φ τ κ).toSubmodule, value f = ⇑χ ∧ f ≠ 0 ∧
      HasDerivative X f (mvfderiv I χ 1 X • f) := by
  have hcov (p : P) (x : G) : χ (φ p * x) = τ p (χ x) := by
    have h := map_smul (τ p) (χ x) (1 : F)
    rw [smul_eq_mul, mul_one, hτ, smul_eq_mul, mul_comm, ← map_mul] at h
    exact h.symm
  have hfin : FiniteDimensional F (Submodule.span F (Set.range fun k x ↦ χ (x * κ k))) := by
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span F {⇑χ})
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨χ (κ k), ?_⟩
    funext x
    exact (mul_comm _ _).trans (map_mul χ x (κ k)).symm
  obtain ⟨f, hf⟩ := (exists_value_eq_iff (σ := τ) (κ := κ) (φ := φ) (I := I) χ).mpr
    ⟨hχ, hcov, hfin⟩
  refine ⟨f, hf, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hf
    exact zero_ne_one ((congrFun hf 1).trans (map_one χ))
  · rw [hasDerivative_def, map_smul, hf, TauCeti.rightTranslationDeriv_mulHom]

/-- If an extending smooth character has nonzero differential on `X`, then some
compact-finite vector has a nonzero derivative in that direction. -/
theorem exists_hasDerivative_ne_zero_of_character (κ : K →* G) (χ : G →* F)
    (hχ : ContMDiff I 𝓘(𝕜, F) ∞ χ) (hτ : ∀ p, τ p 1 = χ (φ p))
    {X : TangentSpace I (1 : G)} (hX : mvfderiv I χ 1 X ≠ 0) :
    ∃ f g : (kFiniteContMDiffCoind I φ τ κ).toSubmodule, g ≠ 0 ∧ HasDerivative X f g := by
  obtain ⟨f, -, hf, hd⟩ := exists_hasDerivative_of_character κ χ hχ hτ X
  exact ⟨f, _, smul_ne_zero hX hf, hd⟩

end Character

end kFiniteContMDiffCoind

end Representation
