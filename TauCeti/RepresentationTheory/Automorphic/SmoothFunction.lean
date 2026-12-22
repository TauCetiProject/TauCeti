/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Smooth functions of finite level on a product

Let `G` be the archimedean group and `D` the group of finite adelic points.
A function on `G × D` is smooth of finite level if it is smooth on every
archimedean slice and is fixed on the right by a *single* open subgroup of `D`.
For locally profinite `D`, this subgroup can be taken compact open by
`adelicSmoothFunctions.mem_iff_exists_isCompact_openSubgroup`.

The functions form a complex algebra. Right translation by `y` sends level `J` to
`y.2 J y.2⁻¹` and preserves left invariance under a subgroup of `G × D`, in particular
under the rational diagonal. The group of finite adelic points acts smoothly in
the sense of open stabilizers. No growth or finiteness under the centre is imposed
on this ambient space.

The inclusion into the space of all functions is the subalgebra map `Subalgebra.val`.
Use `Subalgebra.inclusion` with `level_antitone` to change a level, or with `level_le`
to forget the level. The identity and product laws for `rightTranslate` are `map_one`
and `map_mul` for this representation.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.1, p. 194.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), Definitions 3.3 and 6.12.
-/

public section

noncomputable section

open scoped ContDiff Manifold Pointwise

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G]
  {D : Type*} [Group D]

namespace adelicSmoothFunctions

/-- Functions smooth on the archimedean slices and invariant under right
translation by the level subgroup `J` in the second variable. -/
def level (J : Subgroup D) : Subalgebra ℂ (G × D → ℂ) where
  carrier := {f | (∀ t, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ f (x, t)) ∧
    ∀ (x : G) (t : D) (u : D), u ∈ J → f (x, t * u) = f (x, t)}
  algebraMap_mem' c := ⟨fun _ ↦ contMDiff_const, fun _ _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hJ⟩ ⟨hg, hJ'⟩
    exact ⟨fun t ↦ (hf t).add (hg t), fun x t u hu ↦
      congrArg₂ (· + ·) (hJ x t u hu) (hJ' x t u hu)⟩
  mul_mem' := by
    rintro f g ⟨hf, hJ⟩ ⟨hg, hJ'⟩
    exact ⟨fun t ↦ (hf t).mul (hg t), fun x t u hu ↦
      congrArg₂ (· * ·) (hJ x t u hu) (hJ' x t u hu)⟩

variable {I G}

theorem mem_level_iff {J : Subgroup D} {f : G × D → ℂ} :
    f ∈ level I G J ↔ (∀ t, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ f (x, t)) ∧
      ∀ (x : G) (t : D) (u : D), u ∈ J → f (x, t * u) = f (x, t) :=
  Iff.rfl

/-- Shrinking the level enlarges the space of functions. -/
theorem level_antitone : Antitone (level I G (D := D)) :=
  fun _ _ h _ hf ↦ ⟨hf.1, fun x t u hu ↦ hf.2 x t u (h hu)⟩

/-- The level after right translation by `y` is conjugated by `y.2`.
Indeed `(t * (y.2 * u * y.2⁻¹)) * y.2 = (t * y.2) * u`. -/
theorem comp_mul_right_mem_level [Mul G] [ContMDiffMul I ∞ G] {J : Subgroup D}
    {f : G × D → ℂ} (hf : f ∈ level I G J) (y : G × D) :
    (fun x ↦ f (x * y)) ∈ level I G (MulAut.conj y.2 • J) := by
  refine ⟨fun t ↦ (hf.1 (t * y.2)).comp (contMDiff_mul_right (I := I) (n := ∞)), ?_⟩
  intro x t u hu
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv] at hu
  simpa only [Prod.mul_def, mul_assoc, mul_inv_cancel_left] using hf.2 (x * y.1) (t * y.2) _ hu

end adelicSmoothFunctions

variable (D) [TopologicalSpace D]

/-- The algebra of smooth functions with a single open level. For locally profinite
`D` we can always take this level to be compact, see
`adelicSmoothFunctions.mem_iff_exists_isCompact_openSubgroup`. -/
def adelicSmoothFunctions : Subalgebra ℂ (G × D → ℂ) where
  carrier := {f | ∃ J : OpenSubgroup D, f ∈ adelicSmoothFunctions.level I G J.toSubgroup}
  algebraMap_mem' c := ⟨⊤, Subalgebra.algebraMap_mem _ c⟩
  add_mem' := by
    rintro f g ⟨J, hf⟩ ⟨K, hg⟩
    exact ⟨J ⊓ K, add_mem (adelicSmoothFunctions.level_antitone inf_le_left hf)
      (adelicSmoothFunctions.level_antitone inf_le_right hg)⟩
  mul_mem' := by
    rintro f g ⟨J, hf⟩ ⟨K, hg⟩
    exact ⟨J ⊓ K, mul_mem (adelicSmoothFunctions.level_antitone inf_le_left hf)
      (adelicSmoothFunctions.level_antitone inf_le_right hg)⟩

namespace adelicSmoothFunctions

variable {I G D}

theorem mem_iff {f : G × D → ℂ} :
    f ∈ adelicSmoothFunctions I G D ↔ ∃ J : OpenSubgroup D, f ∈ level I G J.toSubgroup :=
  Iff.rfl

/-- Inclusion of a fixed open level into the full algebra. -/
theorem level_le (J : OpenSubgroup D) :
    level I G J.toSubgroup ≤ adelicSmoothFunctions I G D :=
  fun _ h ↦ ⟨J, h⟩

/-- One compact open level works simultaneously for all archimedean slices. -/
theorem mem_iff_exists_isCompact_openSubgroup [NonarchimedeanGroup D]
    [WeaklyLocallyCompactSpace D] {f : G × D → ℂ} :
    f ∈ adelicSmoothFunctions I G D ↔
      ∃ J : OpenSubgroup D, IsCompact (J : Set D) ∧ f ∈ level I G J.toSubgroup := by
  refine ⟨?_, fun ⟨J, _, h⟩ ↦ level_le J h⟩
  rintro ⟨J, h⟩
  obtain ⟨K, hK, hKJ⟩ := J.toSubgroup.isOpen_iff_exists_isCompact_openSubgroup_le.mp J.isOpen
  exact ⟨K, hK, level_antitone hKJ h⟩

theorem contMDiff_slice (f : adelicSmoothFunctions I G D) (t : D) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ f.val (x, t) := by
  obtain ⟨J, h⟩ := f.property
  exact h.1 t

variable (I G) in
/-- Restrict to an archimedean slice by fixing the finite variable at `t`. -/
def slice (t : D) : adelicSmoothFunctions I G D →ₐ[ℂ] C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun f := ⟨fun x ↦ f.val (x, t), contMDiff_slice f t⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    rw [algebraMap_eq_complexSmoothConstants]
    exact ContMDiffMap.ext fun x ↦ (complexSmoothConstants_apply c x).symm

@[simp]
theorem slice_apply (t : D) (f : adelicSmoothFunctions I G D) (x : G) :
    slice I G t f x = f.val (x, t) := by rfl

/-- Smooth functions of finite level are determined by their archimedean slices. -/
theorem ext_slice {f g : adelicSmoothFunctions I G D}
    (h : ∀ t : D, slice I G t f = slice I G t g) : f = g := by
  refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
  rw [← slice_apply, ← slice_apply, h]

/-- The right invariance condition can be checked on whole smooth slices. -/
theorem mem_level_iff_slice_mul {J : Subgroup D} {f : adelicSmoothFunctions I G D} :
    f.val ∈ level I G J ↔ ∀ t u, u ∈ J → slice I G (t * u) f = slice I G t f := by
  constructor
  · intro h t u hu
    ext x
    simp only [slice_apply, h.2 x t u hu]
  · refine fun h ↦ ⟨contMDiff_slice f, fun x t u hu ↦ ?_⟩
    rw [← slice_apply, ← slice_apply, h t u hu]

variable [SeparatelyContinuousMul D]

/-- The whole smooth slice is locally constant as a function of the finite variable. -/
theorem isLocallyConstant_slice (f : adelicSmoothFunctions I G D) :
    IsLocallyConstant fun t ↦ slice I G t f := by
  obtain ⟨J, h⟩ := f.property
  apply isLocallyConstant_of_isOpen_rightTranslationStabilizer
  refine Subgroup.isOpen_mono (H₁ := J.toSubgroup) ?_ J.isOpen
  intro u hu
  exact mem_rightTranslationStabilizer.mpr fun t ↦ (mem_level_iff_slice_mul.mp h) t u hu

/-- Uniform finite level and smooth archimedean slices imply joint continuity. -/
theorem continuous (f : adelicSmoothFunctions I G D) : Continuous f.val := by
  rw [continuous_iff_continuousAt]
  intro p
  apply ((contMDiff_slice f p.2).continuous.comp continuous_fst).continuousAt.congr
  filter_upwards [(continuous_snd.tendsto p).eventually
    ((isLocallyConstant_slice f).eventually_eq p.2)] with q hq
  exact congrArg (fun a : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ ↦ a q.1) hq.symm

theorem comp_mul_right_mem [Mul G] [ContMDiffMul I ∞ G] {f : G × D → ℂ}
    (hf : f ∈ adelicSmoothFunctions I G D) (y : G × D) :
    (fun x ↦ f (x * y)) ∈ adelicSmoothFunctions I G D := by
  obtain ⟨J, h⟩ := hf
  let U : OpenSubgroup D := ⟨MulAut.conj y.2 • J.toSubgroup,
    (Subgroup.isOpen_map_conj_iff y.2).mpr J.isOpen⟩
  exact level_le U (comp_mul_right_mem_level h y)

section Translation

variable [Monoid G] [ContMDiffMul I ∞ G]

variable (I G D) in
/-- The right regular action, with `R(y) f (x) = f (x * y)`. -/
def rightTranslate : Representation ℂ (G × D) (adelicSmoothFunctions I G D) where
  toFun y :=
    { toFun f := ⟨fun x ↦ f.val (x * y), comp_mul_right_mem f.property y⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    ext f x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_one, one_apply_eq_self]
  map_mul' y z := by
    ext f x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, mul_assoc]

theorem rightTranslate_apply (y : G × D) (f : adelicSmoothFunctions I G D) (x : G × D) :
    (rightTranslate I G D y f).val x = f.val (x * y) := by rfl

@[simp]
theorem rightTranslate_apply_mk (y : G × D) (f : adelicSmoothFunctions I G D) (x : G) (t : D) :
    (rightTranslate I G D y f).val (x, t) = f.val (x * y.1, t * y.2) := by
  rw [rightTranslate_apply, Prod.mul_def]

/-- Right translation by `y` carries level `J` to level `y.2 J y.2⁻¹`. -/
theorem rightTranslate_mem_level {J : Subgroup D} {f : adelicSmoothFunctions I G D}
    (hf : f.val ∈ level I G J) (y : G × D) :
    (rightTranslate I G D y f).val ∈ level I G (MulAut.conj y.2 • J) := by
  rw [funext (rightTranslate_apply y f)]
  exact comp_mul_right_mem_level hf y

/-- On archimedean slices right translation shifts the finite parameter
and translates the argument of the slice. -/
theorem slice_rightTranslate_apply (t : D) (y : G × D) (f : adelicSmoothFunctions I G D)
    (x : G) :
    slice I G t (rightTranslate I G D y f) x = slice I G (t * y.2) f (x * y.1) := by
  rw [slice_apply, rightTranslate_apply_mk, slice_apply]

@[simp]
theorem slice_rightTranslate_one_mk (s t : D) (f : adelicSmoothFunctions I G D) :
    slice I G s (rightTranslate I G D (1, t) f) = slice I G (s * t) f := by
  ext x
  rw [slice_rightTranslate_apply, mul_one]

/-- A function has level `J` precisely when `J` fixes it in the finite action. -/
theorem mem_level_iff_le_stabilizer {J : Subgroup D} {f : adelicSmoothFunctions I G D} :
    f.val ∈ level I G J ↔ J ≤
      Representation.stabilizer ((rightTranslate I G D).comp (MonoidHom.inr G D)) f := by
  constructor
  · intro hf u hu
    apply Representation.mem_stabilizer.mpr
    refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
    simpa only [MonoidHom.comp_apply, MonoidHom.inr_apply, rightTranslate_apply_mk,
      mul_one] using hf.2 x t u hu
  · refine fun h ↦ ⟨contMDiff_slice f, fun x t u hu ↦ ?_⟩
    have he := congrArg (fun g : adelicSmoothFunctions I G D ↦ g.val (x, t))
      (Representation.mem_stabilizer.mp (h hu))
    simpa only [MonoidHom.comp_apply, MonoidHom.inr_apply, rightTranslate_apply_mk,
      mul_one] using he

instance : Representation.IsSmooth ((rightTranslate I G D).comp (MonoidHom.inr G D)) := by
  rw [Representation.isSmooth_iff_exists_openSubgroup]
  intro f
  obtain ⟨J, h⟩ := f.property
  exact ⟨J, mem_level_iff_le_stabilizer.mp h⟩

variable (I G) in
/-- At open level `J`, inclusion of functions identifies that level
with the fixed vectors for the restricted action of `J`. -/
def levelEquivInvariants (J : OpenSubgroup D) :
    level I G J.toSubgroup ≃ₗ[ℂ] Representation.invariants
      (((rightTranslate I G D).comp (MonoidHom.inr G D)).comp J.toSubgroup.subtype) where
  toFun f := ⟨Subalgebra.inclusion (level_le J) f,
    Representation.mem_invariants_comp_subtype_iff.mpr
      (mem_level_iff_le_stabilizer.mp f.property)⟩
  invFun f := ⟨f.val.val, mem_level_iff_le_stabilizer.mpr
    (Representation.mem_invariants_comp_subtype_iff.mp f.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem levelEquivInvariants_apply (J : OpenSubgroup D)
    (f : level I G J.toSubgroup) :
    (levelEquivInvariants I G J f).val = Subalgebra.inclusion (level_le J) f := by rfl

@[simp]
theorem levelEquivInvariants_symm_apply (J : OpenSubgroup D)
    (f : Representation.invariants
      (((rightTranslate I G D).comp (MonoidHom.inr G D)).comp J.toSubgroup.subtype)) :
    ((levelEquivInvariants I G J).symm f).val = f.val.val := by rfl

end Translation

variable [Group G] [ContMDiffMul I ∞ G]

variable (I) in
/-- The subrepresentation of functions invariant under left multiplication by `Γ`.
Taking the rational diagonal for `Γ` gives functions on the automorphic quotient. -/
def leftInvariant (Γ : Subgroup (G × D)) : Subrepresentation (rightTranslate I G D) where
  toSubmodule :=
    { carrier := {f | ∀ γ ∈ Γ, ∀ x, f.val (γ * x) = f.val x}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hf hg γ hγ x ↦ congrArg₂ (· + ·) (hf γ hγ x) (hg γ hγ x)
      smul_mem' := fun c _ hf γ hγ x ↦ congrArg (c • ·) (hf γ hγ x) }
  apply_mem_toSubmodule y f hf γ hγ x := by
    rw [rightTranslate_apply, rightTranslate_apply, mul_assoc]
    exact hf γ hγ (x * y)

theorem mem_leftInvariant_iff {Γ : Subgroup (G × D)} {f : adelicSmoothFunctions I G D} :
    f ∈ leftInvariant I Γ ↔ ∀ γ ∈ Γ, ∀ x, f.val (γ * x) = f.val x :=
  Iff.rfl

@[simp]
theorem algebraMap_mem_leftInvariant (Γ : Subgroup (G × D)) (c : ℂ) :
    algebraMap ℂ (adelicSmoothFunctions I G D) c ∈ leftInvariant I Γ :=
  fun _ _ _ ↦ rfl

end adelicSmoothFunctions

end TauCeti
