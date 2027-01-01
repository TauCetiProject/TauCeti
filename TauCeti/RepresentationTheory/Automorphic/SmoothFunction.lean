/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.GroupAction.SmoothFunctions
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.LocallyConstant
import Mathlib.Algebra.Algebra.Subalgebra.Directed
import Mathlib.RepresentationTheory.Coinduced
import TauCeti.RepresentationTheory.FunLeft
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Smooth functions of finite level on a product

Let `G` be the archimedean group and `D` the group of finite adelic points.
A function on `G × D` is smooth of finite level if it is smooth on every
archimedean slice and is fixed on the right by a *single* open subgroup of `D`.
For locally profinite `D`, this subgroup can be taken compact open by
`adelicSmoothFunctions.mem_iff_exists_isCompact_openSubgroup`.

The functions form a complex algebra. Continuous left multiplication on `D` suffices
for local constancy of the slices in the finite variable and joint continuity.
The right action only uses continuity of conjugation by each element of `D`,
so conjugates of open levels are open. Separate continuity of multiplication on
`D` supplies both assumptions and gives open stabilizers for the finite action.
The finite action requires no multiplication on the archimedean manifold.
For smooth multiplication on `G`, right translation by `y` sends level `J` to
`y.2 J y.2⁻¹` and preserves left invariance under a subgroup of `G × D`,
in particular under the rational diagonal, and more generally equivariance
`f (δ x) = χ δ * f x` under a character `χ` of such a subgroup.
No growth or finiteness under the centre is imposed on this ambient space.

The inclusion into the space of all functions is the subalgebra map `Subalgebra.val`.
Use `Subalgebra.inclusion` with `level_antitone` to change a level, or with `level_le`
to forget the level. The identity and product laws for `rightTranslate` are `map_one`
and `map_mul` for this representation.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.1, p. 194, and §4.2(b), p. 195,
  for the common level.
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
    ∀ x, J ≤ rightTranslationStabilizer (fun t ↦ f (x, t))}
  algebraMap_mem' c :=
    ⟨fun _ ↦ contMDiff_const, fun _ _ _ ↦ mem_rightTranslationStabilizer.mpr fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hJ⟩ ⟨hg, hJ'⟩
    exact ⟨fun t ↦ (hf t).add (hg t),
      fun x ↦ le_rightTranslationStabilizer_add (hJ x) (hJ' x)⟩
  mul_mem' := by
    rintro f g ⟨hf, hJ⟩ ⟨hg, hJ'⟩
    exact ⟨fun t ↦ (hf t).mul (hg t),
      fun x ↦ le_rightTranslationStabilizer_mul (hJ x) (hJ' x)⟩

variable {I G}

/-- Membership at a prescribed level is smoothness on the archimedean
slices and invariance by that level on every finite slice. -/
theorem mem_level_iff {J : Subgroup D} {f : G × D → ℂ} :
    f ∈ level I G J ↔ (∀ t, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ f (x, t)) ∧
      ∀ x, J ≤ rightTranslationStabilizer (fun t ↦ f (x, t)) :=
  Iff.rfl

/-- Shrinking the level enlarges the space of functions. -/
theorem level_antitone : Antitone (level I G (D := D)) :=
  fun _ _ h _ hf ↦ ⟨hf.1, fun x ↦ h.trans (hf.2 x)⟩

/-- The level after right translation by `y` is conjugated by `y.2`. -/
theorem comp_mul_right_mem_level [Mul G] [ContMDiffMul I ∞ G] {J : Subgroup D}
    {f : G × D → ℂ} (hf : f ∈ level I G J) (y : G × D) :
    (fun x ↦ f (x * y)) ∈ level I G (MulAut.conj y.2 • J) :=
  ⟨fun t ↦ (hf.1 (t * y.2)).comp (contMDiff_mul_right (I := I) (n := ∞)),
    fun x ↦ smul_le_rightTranslationStabilizer_comp_mul_right (hf.2 (x * y.1)) y.2⟩

variable (I G) in
/-- Right translation between prescribed levels, without a topology on the finite group. -/
def translateLevel [Mul G] [ContMDiffMul I ∞ G] (J : Subgroup D) (y : G × D) :
    level I G J →ₗ[ℂ] level I G (MulAut.conj y.2 • J) :=
  (LinearMap.funLeft ℂ ℂ (· * y)).restrict (p := (level I G J).toSubmodule)
    (q := (level I G (MulAut.conj y.2 • J)).toSubmodule)
    (fun _ hf ↦ comp_mul_right_mem_level hf y)

@[simp]
theorem translateLevel_apply [Mul G] [ContMDiffMul I ∞ G] (J : Subgroup D) (y : G × D)
    (f : level I G J) (p : G × D) :
    (translateLevel I G J y f).val p = f.val (p.1 * y.1, p.2 * y.2) := by rfl

end adelicSmoothFunctions

variable (D) [TopologicalSpace D]

/-- The algebra of smooth functions with a single open level. For locally profinite
`D` we can always take this level to be compact, see
`adelicSmoothFunctions.mem_iff_exists_isCompact_openSubgroup`. -/
def adelicSmoothFunctions : Subalgebra ℂ (G × D → ℂ) :=
  ⨆ J : OpenSubgroup D, adelicSmoothFunctions.level I G J.toSubgroup

namespace adelicSmoothFunctions

variable {I G D}

/-- A single open subgroup must work simultaneously for every archimedean slice. -/
theorem mem_iff {f : G × D → ℂ} :
    f ∈ adelicSmoothFunctions I G D ↔ ∃ J : OpenSubgroup D, f ∈ level I G J.toSubgroup := by
  have h : Antitone (fun J : OpenSubgroup D ↦ level I G J.toSubgroup) :=
    fun _ _ h ↦ level_antitone h
  rw [← SetLike.mem_coe, adelicSmoothFunctions, Subalgebra.coe_iSup_of_directed h.directed_le]
  exact Set.mem_iUnion

/-- Inclusion of a fixed open level into the full algebra. -/
theorem level_le (J : OpenSubgroup D) :
    level I G J.toSubgroup ≤ adelicSmoothFunctions I G D :=
  le_iSup (fun K : OpenSubgroup D ↦ level I G K.toSubgroup) J

/-- One compact open level works simultaneously for all archimedean slices. -/
theorem mem_iff_exists_isCompact_openSubgroup [NonarchimedeanGroup D]
    [WeaklyLocallyCompactSpace D] {f : G × D → ℂ} :
    f ∈ adelicSmoothFunctions I G D ↔
      ∃ J : OpenSubgroup D, IsCompact (J : Set D) ∧ f ∈ level I G J.toSubgroup := by
  refine ⟨?_, fun ⟨J, _, h⟩ ↦ level_le J h⟩
  intro hf
  obtain ⟨J, h⟩ := mem_iff.mp hf
  obtain ⟨K, hK, hKJ⟩ := J.toSubgroup.isOpen_iff_exists_isCompact_openSubgroup_le.mp J.isOpen
  exact ⟨K, hK, level_antitone hKJ h⟩

/-- Every slice of a finite-level function is smooth. -/
theorem contMDiff_slice (f : adelicSmoothFunctions I G D) (t : D) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ f.val (x, t) := by
  obtain ⟨J, h⟩ := mem_iff.mp f.property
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
@[ext]
theorem ext {f g : adelicSmoothFunctions I G D}
    (h : ∀ t : D, slice I G t f = slice I G t g) : f = g := by
  refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
  rw [← slice_apply, ← slice_apply, h]

/-- The right invariance condition can be checked on whole smooth slices. -/
theorem mem_level_iff_slice_mul {J : Subgroup D} {f : adelicSmoothFunctions I G D} :
    f.val ∈ level I G J ↔ ∀ t u, u ∈ J → slice I G (t * u) f = slice I G t f := by
  constructor
  · intro h t u hu
    exact ContMDiffMap.ext fun x ↦ mem_rightTranslationStabilizer.mp (h.2 x hu) t
  · refine fun h ↦ ⟨contMDiff_slice f,
      fun x u hu ↦ mem_rightTranslationStabilizer.mpr fun t ↦ ?_⟩
    rw [← slice_apply, ← slice_apply, h t u hu]

section OfSlices

variable [DiscreteTopology D]

/-- Over a discrete group `D`, every family of smooth functions on `G` indexed by `D` is the family
of slices of a smooth function on `G × D`. -/
def ofSlices (u : D → C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) : adelicSmoothFunctions I G D :=
  ⟨fun p ↦ u p.2 p.1, mem_iff.2 ⟨⟨⊥, isOpen_discrete _⟩, mem_level_iff.2
    ⟨fun t ↦ (u t).contMDiff, fun _ ↦ bot_le⟩⟩⟩

@[simp]
theorem ofSlices_apply (u : D → C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (p : G × D) :
    (ofSlices u).val p = u p.2 p.1 := by rfl

@[simp]
theorem slice_ofSlices (u : D → C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (t : D) :
    slice I G t (ofSlices u) = u t := by
  ext x
  rw [slice_apply, ofSlices_apply]

@[simp]
theorem ofSlices_slice (f : adelicSmoothFunctions I G D) :
    ofSlices (fun t ↦ slice I G t f) = f :=
  ext fun t ↦ slice_ofSlices _ t

end OfSlices

section Continuity

variable [ContinuousConstSMul D D]

/-- Continuous left multiplication makes each coset of the common level an open
neighbourhood on which the entire archimedean slice is constant. -/
theorem isLocallyConstant_slice (f : adelicSmoothFunctions I G D) :
    IsLocallyConstant fun t ↦ slice I G t f := by
  obtain ⟨J, h⟩ := mem_iff.mp f.property
  exact isLocallyConstant_of_le_rightTranslationStabilizer J.isOpen fun u hu ↦
    mem_rightTranslationStabilizer.mpr fun t ↦ mem_level_iff_slice_mul.mp h t u hu

/-- With continuous left multiplication on `D`, local constancy of the slices
in the finite variable gives joint continuity. -/
theorem continuous (f : adelicSmoothFunctions I G D) : Continuous f.val := by
  rw [continuous_iff_continuousAt]
  intro p
  apply ((contMDiff_slice f p.2).continuous.comp continuous_fst).continuousAt.congr
  filter_upwards [(continuous_snd.tendsto p).eventually
    ((isLocallyConstant_slice f).eventually_eq p.2)] with q hq
  exact congrArg (fun a : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ ↦ a q.1) hq.symm

end Continuity

section Finite

variable [ContinuousConstSMul (ConjAct D) D]

private theorem comp_snd_mul_right_mem {f : G × D → ℂ}
    (hf : f ∈ adelicSmoothFunctions I G D) (u : D) :
    (fun p : G × D ↦ f (p.1, p.2 * u)) ∈ adelicSmoothFunctions I G D := by
  obtain ⟨J, h⟩ := mem_iff.mp hf
  let K : OpenSubgroup D :=
    ⟨MulAut.conj u • J.toSubgroup, J.isOpen.smul (ConjAct.toConjAct u)⟩
  exact level_le K ⟨fun t ↦ h.1 (t * u),
    fun x ↦ smul_le_rightTranslationStabilizer_comp_mul_right (h.2 x) u⟩

variable (I G D) in
/-- Right translation in the finite variable. The archimedean space can be any manifold. -/
def finiteRightTranslate : Representation ℂ D (adelicSmoothFunctions I G D) where
  toFun u := (LinearMap.funLeft ℂ ℂ (fun p : G × D ↦ (p.1, p.2 * u))).restrict
    (p := (adelicSmoothFunctions I G D).toSubmodule)
    (q := (adelicSmoothFunctions I G D).toSubmodule) (fun _ hf ↦ comp_snd_mul_right_mem hf u)
  map_one' := by
    refine LinearMap.ext fun f ↦ Subtype.ext (funext fun p ↦ ?_)
    simp [LinearMap.restrict_apply, LinearMap.funLeft_apply]
  map_mul' u v := by
    refine LinearMap.ext fun f ↦ Subtype.ext (funext fun p ↦ ?_)
    -- The two nested restrictions are coerced from the subalgebra, so
    -- LinearMap.restrict_apply does not match the coercions here.
    change f.val (p.1, p.2 * (u * v)) = f.val (p.1, p.2 * u * v)
    rw [mul_assoc]

@[simp]
theorem finiteRightTranslate_apply (u : D) (f : adelicSmoothFunctions I G D) (p : G × D) :
    (finiteRightTranslate I G D u f).val p = f.val (p.1, p.2 * u) := by rfl

@[simp]
theorem slice_finiteRightTranslate (s t : D) (f : adelicSmoothFunctions I G D) :
    slice I G s (finiteRightTranslate I G D t f) = slice I G (s * t) f := by
  ext x
  rw [slice_apply, finiteRightTranslate_apply, slice_apply]

/-- A function has level `J` precisely when `J` fixes it in the finite action. -/
theorem mem_level_iff_le_stabilizer {J : Subgroup D} {f : adelicSmoothFunctions I G D} :
    f.val ∈ level I G J ↔ J ≤ Representation.stabilizer (finiteRightTranslate I G D) f := by
  rw [mem_level_iff_slice_mul]
  constructor
  · intro hf u hu
    exact Representation.mem_stabilizer.mpr (ext fun t ↦
      (slice_finiteRightTranslate t u f).trans (hf t u hu))
  · intro h t u hu
    rw [← slice_finiteRightTranslate, Representation.mem_stabilizer.mp (h hu)]

/-- The vectors fixed by `J` in the finite action are the functions of level `J`. -/
theorem mem_invariants_finiteRightTranslate_iff {J : Subgroup D}
    {f : adelicSmoothFunctions I G D} :
    f ∈ Representation.invariants ((finiteRightTranslate I G D).comp J.subtype) ↔
      f.val ∈ level I G J :=
  Representation.mem_invariants_comp_subtype_iff.trans mem_level_iff_le_stabilizer.symm

/-- A function of level `J` is fixed by the right translations by `J`. -/
theorem finiteRightTranslate_eq_self_of_mem_level {J : Subgroup D}
    {f : adelicSmoothFunctions I G D} (hf : f.val ∈ level I G J) {u : D} (hu : u ∈ J) :
    finiteRightTranslate I G D u f = f :=
  Representation.mem_stabilizer.mp (mem_level_iff_le_stabilizer.mp hf hu)

omit [ContinuousConstSMul (ConjAct D) D] in
/-- The right action of `D`, given on a product group by `t ↦ (1, t)`,
has open vector stabilizers. -/
instance [SeparatelyContinuousMul D] : Representation.IsSmooth (finiteRightTranslate I G D) := by
  rw [Representation.isSmooth_iff_exists_openSubgroup]
  intro f
  obtain ⟨J, h⟩ := mem_iff.mp f.property
  exact ⟨J, mem_level_iff_le_stabilizer.mp h⟩

variable (I G) in
/-- Inclusion identifies level `J` with the fixed vectors for the action of `J`. -/
def levelEquivInvariants (J : OpenSubgroup D) :
    level I G J.toSubgroup ≃ₗ[ℂ]
      Representation.invariants ((finiteRightTranslate I G D).comp J.toSubgroup.subtype) := by
  have h : Submodule.comap (adelicSmoothFunctions I G D).toSubmodule.subtype
      (level I G J.toSubgroup).toSubmodule =
      Representation.invariants ((finiteRightTranslate I G D).comp J.toSubgroup.subtype) := by
    refine Submodule.ext fun f ↦ ?_
    exact mem_invariants_finiteRightTranslate_iff.symm
  exact (Submodule.comapSubtypeEquivOfLe (p := (level I G J.toSubgroup).toSubmodule)
    (q := (adelicSmoothFunctions I G D).toSubmodule) (level_le J)).symm.trans
      (LinearEquiv.ofEq _ _ h)

@[simp]
theorem levelEquivInvariants_apply (J : OpenSubgroup D)
    (f : level I G J.toSubgroup) :
    (levelEquivInvariants I G J f).val = Subalgebra.inclusion (level_le J) f := by rfl

@[simp]
theorem levelEquivInvariants_symm_apply (J : OpenSubgroup D)
    (f : Representation.invariants ((finiteRightTranslate I G D).comp J.toSubgroup.subtype)) :
    ((levelEquivInvariants I G J).symm f).val = f.val.val := by rfl

end Finite

section OnSlices

private theorem onSlices_mem_level_aux (T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    {f : adelicSmoothFunctions I G D} {J : Subgroup D} (hf : f.val ∈ level I G J) :
    (fun p : G × D ↦ T (slice I G p.2 f) p.1) ∈ level I G J := by
  refine ⟨fun t ↦ (T (slice I G t f)).contMDiff,
    fun x u hu ↦ mem_rightTranslationStabilizer.mpr fun t ↦ ?_⟩
  exact congrArg (fun a : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ ↦ T a x)
    (mem_level_iff_slice_mul.mp hf t u hu)

variable (I G D) in
/-- Act by the same complex-linear operator on every archimedean slice. -/
def onSlices : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →ₐ[ℂ]
    Module.End ℂ (adelicSmoothFunctions I G D) where
  toFun T :=
    { toFun f := ⟨fun p ↦ T (slice I G p.2 f) p.1, by
        obtain ⟨J, h⟩ := mem_iff.mp f.property
        exact level_le J (onSlices_mem_level_aux T h)⟩
      map_add' f g := by
        refine Subtype.ext (funext fun p ↦ ?_)
        simp only [map_add, ContMDiffMap.coe_add, Subalgebra.coe_add, Pi.add_apply]
      map_smul' c f := by
        refine Subtype.ext (funext fun p ↦ ?_)
        simp only [map_smul, RingHom.id_apply, ContMDiffMap.complex_smul_apply,
          Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul] }
  map_one' := by
    refine LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ ?_)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self, slice_apply]
  map_mul' S T := by
    refine LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ ?_)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    exact congrArg (fun a : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ ↦ S a x.1)
      (ContMDiffMap.ext fun y ↦ by rw [slice_apply])
  map_zero' := by ext; rfl
  map_add' S T := by ext; rfl
  commutes' c := by
    refine LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ ?_)
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, one_apply_eq_self, ContMDiffMap.complex_smul_apply, slice_apply,
      Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]

@[simp]
theorem onSlices_apply (T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : adelicSmoothFunctions I G D) (p : G × D) :
    (onSlices I G D T f).val p = T (slice I G p.2 f) p.1 := by rfl

@[simp]
theorem slice_onSlices (T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : adelicSmoothFunctions I G D) (t : D) :
    slice I G t (onSlices I G D T f) = T (slice I G t f) := by
  ext x
  rw [slice_apply, onSlices_apply]

/-- Applying a fixed operator to every slice preserves even a prescribed level. -/
theorem onSlices_mem_level (T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
    {f : adelicSmoothFunctions I G D} {J : Subgroup D} (hf : f.val ∈ level I G J) :
    (onSlices I G D T f).val ∈ level I G J := by
  rw [funext (onSlices_apply T f)]
  exact onSlices_mem_level_aux T hf

/-- The finite action commutes with any fixed archimedean operator. -/
theorem finiteRightTranslate_onSlices [ContinuousConstSMul (ConjAct D) D]
    (t : D) (T : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (f : adelicSmoothFunctions I G D) :
    finiteRightTranslate I G D t (onSlices I G D T f) =
      onSlices I G D T (finiteRightTranslate I G D t f) := by
  exact ext fun s ↦ by rw [slice_finiteRightTranslate, slice_onSlices, slice_onSlices,
    slice_finiteRightTranslate]

end OnSlices

section Translation

variable [ContinuousConstSMul (ConjAct D) D]

/-- Right translation preserves smoothness and the existence of a common open level. -/
theorem comp_mul_right_mem [Mul G] [ContMDiffMul I ∞ G] {f : G × D → ℂ}
    (hf : f ∈ adelicSmoothFunctions I G D) (y : G × D) :
    (fun x ↦ f (x * y)) ∈ adelicSmoothFunctions I G D := by
  obtain ⟨J, h⟩ := mem_iff.mp hf
  let U : OpenSubgroup D := ⟨MulAut.conj y.2 • J.toSubgroup,
    J.isOpen.smul (ConjAct.toConjAct y.2)⟩
  exact level_le U (comp_mul_right_mem_level h y)

variable [Monoid G] [ContMDiffMul I ∞ G]

/-- The smooth functions of finite level are invariant under the right regular action. -/
theorem toSubmodule_le_comap_rightRegular (y : G × D) : (adelicSmoothFunctions I G D).toSubmodule ≤
    (adelicSmoothFunctions I G D).toSubmodule.comap (Representation.rightRegular ℂ _ ℂ y) :=
  fun f hf ↦ by
    rw [Submodule.mem_comap, Representation.rightRegular_eq_funLeft]
    exact comp_mul_right_mem hf y

variable (I G D) in
/-- The restriction of the right regular action to smooth functions of finite level. -/
def rightTranslate : Representation ℂ (G × D) (adelicSmoothFunctions I G D) :=
  (Representation.rightRegular ℂ (G × D) ℂ).subrepresentation
    (adelicSmoothFunctions I G D).toSubmodule toSubmodule_le_comap_rightRegular

/-- Right translation of smooth functions of finite level is a subrepresentation of the right
regular representation on all functions. -/
theorem rightTranslate_eq_subrepresentation :
    rightTranslate I G D = (Representation.rightRegular ℂ (G × D) ℂ).subrepresentation
      (adelicSmoothFunctions I G D).toSubmodule toSubmodule_le_comap_rightRegular :=
  (rfl)

@[simp]
theorem rightTranslate_apply (y : G × D) (f : adelicSmoothFunctions I G D) (p : G × D) :
    (rightTranslate I G D y f).val p = f.val (p.1 * y.1, p.2 * y.2) := by
  exact Representation.rightRegular_apply (k := ℂ) y f.val p

/-- Right translation fixes the constant function one. -/
@[simp]
theorem rightTranslate_one (y : G × D) :
    rightTranslate I G D y (1 : adelicSmoothFunctions I G D) = 1 := by
  refine Subtype.ext (funext fun p ↦ ?_)
  simp

/-- Right translation by `y` carries level `J` to level `y.2 J y.2⁻¹`. -/
theorem rightTranslate_mem_level {J : Subgroup D} {f : adelicSmoothFunctions I G D}
    (hf : f.val ∈ level I G J) (y : G × D) :
    (rightTranslate I G D y f).val ∈ level I G (MulAut.conj y.2 • J) := by
  rw [funext (rightTranslate_apply y f)]
  exact comp_mul_right_mem_level hf y

/-- As an ordinary function a translated slice is the composite with right
multiplication. This form allows taking its manifold derivative by the chain rule. -/
theorem coe_slice_rightTranslate (t : D) (y : G × D) (f : adelicSmoothFunctions I G D) :
    ⇑(slice I G t (rightTranslate I G D y f)) = (slice I G (t * y.2) f) ∘ (· * y.1) := by
  funext x
  simp

@[simp]
theorem rightTranslate_one_mk (t : D) :
    rightTranslate I G D (1, t) = finiteRightTranslate I G D t := by
  refine LinearMap.ext fun f ↦ Subtype.ext (funext fun p ↦ ?_)
  simp only [rightTranslate_apply, mul_one, finiteRightTranslate_apply]

/-- **The finite variable acts smoothly on every space of smooth functions of finite level** which
is stable under right translation by `D` and by a monoid `P` mapping to `G`: every function has an
open level. -/
theorem isSmooth_toRepresentation_comp_inr [SeparatelyContinuousMul D] {P : Type*} [Monoid P]
    {p : P →* G} (W : Subrepresentation ((rightTranslate I G D).comp (p.prodMap (.id D)))) :
    Representation.IsSmooth (W.toRepresentation.comp (MonoidHom.inr P D)) := by
  refine Representation.IsSmooth.of_injective (σ := finiteRightTranslate I G D)
    ⟨W.toSubmodule.subtype, fun t ↦ LinearMap.ext fun v ↦ ?_⟩ (Submodule.injective_subtype _)
  simp [Subrepresentation.coe_toRepresentation_apply, ← rightTranslate_one_mk]

/-- Translating twice is translating by the product. -/
theorem rightTranslate_rightTranslate (y z : G × D) (f : adelicSmoothFunctions I G D) :
    rightTranslate I G D y (rightTranslate I G D z f) = rightTranslate I G D (y * z) f := by
  rw [map_mul, mul_apply_eq_comp]

/-- Right translations in the finite and in the archimedean variable commute. -/
theorem finiteRightTranslate_rightTranslate (t : D) (g : G) (f : adelicSmoothFunctions I G D) :
    finiteRightTranslate I G D t (rightTranslate I G D (g, 1) f) =
      rightTranslate I G D (g, 1) (finiteRightTranslate I G D t f) :=
  Subtype.ext <| funext fun p ↦ by simp

end Translation

section LeftInvariant

variable [Group G] {Δ : Subgroup (G × D)}

variable (I) in
/-- The submodule of functions with `f (δ x) = χ δ * f x` for `δ ∈ Δ`.
On arbitrary functions this condition is membership in `Representation.coindV` for the
one-dimensional representation `Representation.ofLinearCharacter χ`. -/
def leftEquivariant (χ : Δ →* ℂˣ) : Submodule ℂ (adelicSmoothFunctions I G D) :=
  (Representation.coindV Δ.subtype (Representation.ofLinearCharacter χ)).comap
    (adelicSmoothFunctions I G D).val.toLinearMap

/-- Membership in the left-equivariant submodule is the pointwise condition on `Δ`. -/
theorem mem_leftEquivariant_iff {χ : Δ →* ℂˣ} {f : adelicSmoothFunctions I G D} :
    f ∈ leftEquivariant I χ ↔ ∀ (δ : Δ) (x : G × D), f.val (δ * x) = χ δ * f.val x := by
  simp only [leftEquivariant, Submodule.mem_comap, Representation.mem_coindV,
    Representation.ofLinearCharacter_apply, Subgroup.subtype_apply, AlgHom.toLinearMap_apply,
    Subalgebra.coe_val]

variable (I) in
/-- The submodule of functions invariant under left multiplication by `Γ`.
For the rational diagonal this gives functions on the automorphic quotient.
It is the case of the trivial character of `leftEquivariant`. -/
def leftInvariant (Γ : Subgroup (G × D)) : Submodule ℂ (adelicSmoothFunctions I G D) :=
  leftEquivariant I (1 : Γ →* ℂˣ)

/-- Equivariance under the trivial character is invariance. -/
@[simp]
theorem leftEquivariant_one (Γ : Subgroup (G × D)) :
    leftEquivariant I (1 : Γ →* ℂˣ) = leftInvariant I Γ :=
  (rfl)

/-- Membership in the left-invariant submodule is the pointwise condition on `Γ`. -/
theorem mem_leftInvariant_iff {Γ : Subgroup (G × D)} {f : adelicSmoothFunctions I G D} :
    f ∈ leftInvariant I Γ ↔ ∀ γ ∈ Γ, ∀ x, f.val (γ * x) = f.val x := by
  rw [← leftEquivariant_one, mem_leftEquivariant_iff]
  simp

/-- A function which is left invariant under `Γ` is left invariant under every subgroup of `Γ`. -/
theorem leftInvariant_antitone :
    Antitone (leftInvariant I : Subgroup (G × D) → Submodule ℂ (adelicSmoothFunctions I G D)) :=
  fun _ _ hΓ _ hf ↦ mem_leftInvariant_iff.2 fun γ hγ ↦ mem_leftInvariant_iff.1 hf γ (hΓ hγ)

@[simp]
theorem algebraMap_mem_leftInvariant (Γ : Subgroup (G × D)) (c : ℂ) :
    algebraMap ℂ (adelicSmoothFunctions I G D) c ∈ leftInvariant I Γ :=
  mem_leftInvariant_iff.mpr fun _ _ _ ↦ rfl

variable (I) in
/-- The left `Γ`-invariant smooth functions of level `J`. For the rational points `Γ` these are the
smooth functions of level `J` on the automorphic quotient. -/
def leftInvariantLevel (Γ : Subgroup (G × D)) (J : Subgroup D) :
    Submodule ℂ (adelicSmoothFunctions I G D) :=
  leftInvariant I Γ ⊓ (level I G J).toSubmodule.comap (adelicSmoothFunctions I G D).val.toLinearMap

theorem mem_leftInvariantLevel_iff {Γ : Subgroup (G × D)} {J : Subgroup D}
    {f : adelicSmoothFunctions I G D} :
    f ∈ leftInvariantLevel I Γ J ↔ f ∈ leftInvariant I Γ ∧ f.val ∈ level I G J :=
  Iff.rfl

/-- Shrinking the group `Γ` or the level enlarges the space of functions. -/
theorem leftInvariantLevel_anti {Γ Γ' : Subgroup (G × D)} {J J' : Subgroup D} (hΓ : Γ' ≤ Γ)
    (hJ : J' ≤ J) : leftInvariantLevel I Γ J ≤ leftInvariantLevel I Γ' J' := fun _ hf ↦
  ⟨leftInvariant_antitone hΓ hf.1, level_antitone hJ hf.2⟩

/-- The value at `γ * (x, d * u)` is the value at `(x, d)`. -/
theorem apply_mul_mul_of_mem {Γ : Subgroup (G × D)} {J : Subgroup D}
    {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftInvariantLevel I Γ J) {γ : G × D} (hγ : γ ∈ Γ) (x : G) (d : D) {u : D}
    (hu : u ∈ J) : f.val (γ * (x, d * u)) = f.val (x, d) :=
  (mem_leftInvariant_iff.mp hf.1 γ hγ _).trans <|
    mem_rightTranslationStabilizer.mp ((mem_level_iff.mp hf.2).2 x hu) d

variable [ContinuousConstSMul (ConjAct D) D]

/-- Right translation by `D` preserves left invariance. -/
theorem finiteRightTranslate_mem_leftInvariant {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariant I Γ) (t : D) :
    finiteRightTranslate I G D t f ∈ leftInvariant I Γ :=
  mem_leftInvariant_iff.2 fun γ hγ x ↦ by
    simpa [Prod.mul_def, mul_assoc] using mem_leftInvariant_iff.1 hf γ hγ (x.1, x.2 * t)

variable (I) in
/-- The action of `D` by right translation on the left-invariant submodule. -/
def leftInvariantFiniteSubrepresentation (Γ : Subgroup (G × D)) :
    Subrepresentation (finiteRightTranslate I G D) where
  toSubmodule := leftInvariant I Γ
  apply_mem_toSubmodule t _ hf := finiteRightTranslate_mem_leftInvariant hf t

@[simp]
theorem mem_leftInvariantFiniteSubrepresentation {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} :
    f ∈ leftInvariantFiniteSubrepresentation I Γ ↔ f ∈ leftInvariant I Γ :=
  Iff.rfl

@[simp]
theorem leftInvariantFiniteSubrepresentation_toSubmodule (Γ : Subgroup (G × D)) :
    (leftInvariantFiniteSubrepresentation I Γ).toSubmodule = leftInvariant I Γ := by rfl

variable [ContMDiffMul I ∞ G]

/-- Translating on the right preserves equivariance under left multiplication. -/
theorem rightTranslate_mem_leftEquivariant {χ : Δ →* ℂˣ} {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftEquivariant I χ) (y : G × D) :
    rightTranslate I G D y f ∈ leftEquivariant I χ :=
  mem_leftEquivariant_iff.mpr fun δ x ↦ by
    simpa only [rightTranslate_apply, ← Prod.mul_def, mul_assoc] using
      mem_leftEquivariant_iff.mp hf δ (x * y)

variable (I) in
/-- The action by right translation on the functions that transform by `χ` under left
multiplication by `Δ`. -/
def leftEquivariantSubrepresentation (χ : Δ →* ℂˣ) : Subrepresentation (rightTranslate I G D) where
  toSubmodule := leftEquivariant I χ
  apply_mem_toSubmodule y _ hf := rightTranslate_mem_leftEquivariant hf y

@[simp]
theorem mem_leftEquivariantSubrepresentation {χ : Δ →* ℂˣ} {f : adelicSmoothFunctions I G D} :
    f ∈ leftEquivariantSubrepresentation I χ ↔ f ∈ leftEquivariant I χ :=
  Iff.rfl

@[simp]
theorem leftEquivariantSubrepresentation_toSubmodule (χ : Δ →* ℂˣ) :
    (leftEquivariantSubrepresentation I χ).toSubmodule = leftEquivariant I χ := by rfl

/-- Translating on the right preserves every condition of left invariance. -/
theorem rightTranslate_mem_leftInvariant {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariant I Γ) (y : G × D) :
    rightTranslate I G D y f ∈ leftInvariant I Γ := by
  rw [← leftEquivariant_one] at hf ⊢
  exact rightTranslate_mem_leftEquivariant hf y

/-- The slices of a right translate are right translates of slices. In particular restriction to a
slice commutes with right translation by the archimedean group. -/
@[simp]
theorem slice_rightTranslate (d : D) (y : G × D) (f : adelicSmoothFunctions I G D) :
    slice I G d (rightTranslate I G D y f) =
      smoothRightTranslate I G y.1 (slice I G (d * y.2) f) := by
  ext x
  simp

omit [ContinuousConstSMul (ConjAct D) D] in
/-- Equivariance under left multiplication in terms of slices: the slice at `δ.2 * t` is `χ δ` times
the left translate by `δ.1` of the slice at `t`. -/
theorem mem_leftEquivariant_iff_slice {χ : Δ →* ℂˣ} {f : adelicSmoothFunctions I G D} :
    f ∈ leftEquivariant I χ ↔ ∀ (δ : Δ) (t : D),
      slice I G (δ.val.2 * t) f = (χ δ : ℂ) • smoothLeftTranslate I G δ.val.1 (slice I G t f) := by
  simp only [mem_leftEquivariant_iff, Prod.forall, ContMDiffMap.ext_iff, slice_apply]
  refine forall_congr' fun δ ↦ ⟨fun h t x ↦ ?_, fun h x t ↦ ?_⟩
  · simpa [Prod.mul_def] using h (δ.val.1⁻¹ * x) t
  · simpa [Prod.mul_def] using h t (δ.val.1 * x)

omit [ContinuousConstSMul (ConjAct D) D] in
/-- Left invariance in terms of slices: the slice at `γ.2 * t` is the left translate by `γ.1` of the
slice at `t`. -/
theorem mem_leftInvariant_iff_slice {Γ : Subgroup (G × D)} {f : adelicSmoothFunctions I G D} :
    f ∈ leftInvariant I Γ ↔ ∀ γ ∈ Γ, ∀ t,
      slice I G (γ.2 * t) f = smoothLeftTranslate I G γ.1 (slice I G t f) := by
  rw [← leftEquivariant_one, mem_leftEquivariant_iff_slice]
  simp

/-- Right translation by `y` preserves left invariance and carries level `J` to level
`y.2 J y.2⁻¹`. -/
theorem rightTranslate_mem_leftInvariantLevel {Γ : Subgroup (G × D)} {J : Subgroup D}
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariantLevel I Γ J) (y : G × D) :
    rightTranslate I G D y f ∈ leftInvariantLevel I Γ (MulAut.conj y.2 • J) := by
  rw [mem_leftInvariantLevel_iff] at hf ⊢
  exact ⟨rightTranslate_mem_leftInvariant hf.1 y, rightTranslate_mem_level hf.2 y⟩

variable (I) in
/-- The action by right translation on the left-invariant submodule, the case of the trivial
character of `leftEquivariantSubrepresentation`. -/
def leftInvariantSubrepresentation (Γ : Subgroup (G × D)) :
    Subrepresentation (rightTranslate I G D) :=
  leftEquivariantSubrepresentation I (1 : Γ →* ℂˣ)

/-- For the trivial character, the action on equivariant functions is that on invariant ones. -/
@[simp]
theorem leftEquivariantSubrepresentation_one (Γ : Subgroup (G × D)) :
    leftEquivariantSubrepresentation I (1 : Γ →* ℂˣ) = leftInvariantSubrepresentation I Γ :=
  (rfl)

@[simp]
theorem mem_leftInvariantSubrepresentation {Γ : Subgroup (G × D)}
    {f : adelicSmoothFunctions I G D} :
    f ∈ leftInvariantSubrepresentation I Γ ↔ f ∈ leftInvariant I Γ := by
  rw [← leftEquivariantSubrepresentation_one, mem_leftEquivariantSubrepresentation,
    leftEquivariant_one]

@[simp]
theorem leftInvariantSubrepresentation_toSubmodule (Γ : Subgroup (G × D)) :
    (leftInvariantSubrepresentation I Γ).toSubmodule = leftInvariant I Γ := by
  rw [← leftEquivariantSubrepresentation_one, leftEquivariantSubrepresentation_toSubmodule,
    leftEquivariant_one]

end LeftInvariant

end adelicSmoothFunctions

end TauCeti
