/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Bilinear
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Bidual
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Analysis.Normed.Operator.WeaklyCompact.DoubleLimit

/-!
# Arens regularity of bounded bilinear maps

A bounded bilinear map `B : E →L[𝕜] F →L[𝕜] G` has two extensions to the biduals,
`B.arensExtension` and `B.flip.arensExtension.flip`, which differ in the order in which the two
bidual arguments are evaluated. The map `B` is *Arens regular*
(`ContinuousLinearMap.IsArensRegular`) if they agree.

The failure of regularity is measured on each side of the pairing.

* The *topological center* `B.arensTopologicalCenter` is the space of those `x` in the bidual of
  `E` for which `y ↦ B.arensExtension x y` is weak-star continuous. Equivalently, both extensions
  agree at `(x, y)` for every `y` (`ContinuousLinearMap.mem_arensTopologicalCenter_iff`). It
  contains `E`, and it is everything exactly when `B` is regular.
* The *weakly almost periodic functionals* `B.weaklyAlmostPeriodic` are those `f` in the dual of `G`
  for which the operator `x ↦ (y ↦ f (B x y))` is weakly compact. Equivalently, both extensions
  agree at `f` for all bidual arguments (`ContinuousLinearMap.mem_weaklyAlmostPeriodic_iff`). They
  form a closed subspace, which is everything exactly when `B` is regular, and which does not
  depend on the order of the two variables (`ContinuousLinearMap.weaklyAlmostPeriodic_flip`).

Hence `B` is Arens regular iff every operator `x ↦ (y ↦ f (B x y))` is weakly compact
(`ContinuousLinearMap.isArensRegular_iff_isWeaklyCompact`), and iff for all bounded sequences `a`,
`b` and all `f` the iterated limits of `f (B (a m) (b n))` are equal whenever they exist
(`ContinuousLinearMap.isArensRegular_iff_forall_tendsto`). In particular `B` is not regular if
`f (B (a m) (b n))` takes one value for `m < n` and another for `n < m`
(`ContinuousLinearMap.not_isArensRegular_of_forall_lt`). Regularity is inherited along maps that
are bounded below (`ContinuousLinearMap.IsArensRegular.of_norm_le_mul_norm`) and along open maps
(`ContinuousLinearMap.IsArensRegular.of_isOpenMap`), and it holds whenever one of the two arguments
ranges over a reflexive space.

## References

* R. Arens, *The adjoint of a bilinear operation*, Proc. Amer. Math. Soc. 2 (1951), 839–848.
* H. G. Dales, *Banach Algebras and Automatic Continuity*, §2.6.
-/

public section

open Bornology Filter Function NormedSpace Set
open scoped NNReal Topology

namespace ContinuousLinearMap

-- Shorten instance search for the iterated duals, as in the construction of `arensExtension`.
attribute [local instance] strongDualSeminormedAddCommGroup strongDualNormedSpace
  strongBidualSeminormedAddCommGroup strongBidualNormedSpace

section NontriviallyNormedField

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A bounded bilinear map is *Arens regular* if its two extensions to the biduals agree. -/
def IsArensRegular (B : E →L[𝕜] F →L[𝕜] G) : Prop :=
  B.arensExtension = B.flip.arensExtension.flip

/-- Unfolding lemma for `ContinuousLinearMap.IsArensRegular`. -/
theorem isArensRegular_def {B : E →L[𝕜] F →L[𝕜] G} :
    B.IsArensRegular ↔ B.arensExtension = B.flip.arensExtension.flip :=
  Iff.rfl

/-- A bounded bilinear map is Arens regular iff its two extensions agree at all bidual arguments. -/
theorem isArensRegular_iff {B : E →L[𝕜] F →L[𝕜] G} :
    B.IsArensRegular ↔ ∀ x y, B.arensExtension x y = B.flip.arensExtension y x := by
  simp only [isArensRegular_def, ContinuousLinearMap.ext_iff (f := B.arensExtension),
    ContinuousLinearMap.ext_iff (f := B.arensExtension _), flip_apply]

/-- Arens regularity does not depend on the order of the two variables. -/
@[simp]
theorem isArensRegular_flip_iff {B : E →L[𝕜] F →L[𝕜] G} :
    B.flip.IsArensRegular ↔ B.IsArensRegular := by
  simp only [isArensRegular_iff, flip_flip]
  exact ⟨fun h x y ↦ (h y x).symm, fun h y x ↦ (h x y).symm⟩

/-- A bounded bilinear map whose first variable ranges over a reflexive space is Arens regular. -/
theorem isArensRegular_of_surjective_inclusionInDoubleDual_left (B : E →L[𝕜] F →L[𝕜] G)
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) : B.IsArensRegular :=
  isArensRegular_iff.2 fun x y ↦ by
    obtain ⟨x, rfl⟩ := hE x
    exact B.arensExtension_inclusionInDoubleDual_left_eq_flip x y

/-- A bounded bilinear map whose second variable ranges over a reflexive space is Arens regular. -/
theorem isArensRegular_of_surjective_inclusionInDoubleDual_right (B : E →L[𝕜] F →L[𝕜] G)
    (hF : Surjective (inclusionInDoubleDual 𝕜 F)) : B.IsArensRegular :=
  isArensRegular_flip_iff.1 (B.flip.isArensRegular_of_surjective_inclusionInDoubleDual_left hF)

/-- The *topological center* of a bounded bilinear map `B`: the elements `x` of the bidual of the
first space for which `y ↦ B.arensExtension x y` is weak-star continuous. The topological center
for the second variable is `B.flip.arensTopologicalCenter`. -/
def arensTopologicalCenter (B : E →L[𝕜] F →L[𝕜] G) :
    Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) where
  carrier := {x | Continuous fun y : WeakDual 𝕜 (StrongDual 𝕜 F) ↦
    StrongDual.toWeakDual (B.arensExtension x y.toStrongDual)}
  zero_mem' := by simpa using continuous_const
  add_mem' hx hy := by simpa [Pi.add_def] using hx.add hy
  smul_mem' c x hx := by simpa [Pi.smul_def] using hx.const_smul c

/-- Membership in the topological center is weak-star continuity in the second variable. -/
theorem mem_arensTopologicalCenter_iff_continuous {B : E →L[𝕜] F →L[𝕜] G}
    {x : StrongDual 𝕜 (StrongDual 𝕜 E)} :
    x ∈ B.arensTopologicalCenter ↔ Continuous fun y : WeakDual 𝕜 (StrongDual 𝕜 F) ↦
      StrongDual.toWeakDual (B.arensExtension x y.toStrongDual) :=
  Iff.rfl

/-- The topological center contains the original space. -/
@[simp]
theorem inclusionInDoubleDual_mem_arensTopologicalCenter (B : E →L[𝕜] F →L[𝕜] G) (x : E) :
    inclusionInDoubleDual 𝕜 E x ∈ B.arensTopologicalCenter :=
  mem_arensTopologicalCenter_iff_continuous.2
    (B.continuous_toWeakDual_arensExtension_inclusionInDoubleDual_right x)

/-! ### The topological center -/

/-- An element `x` of the bidual lies in the topological center iff the two extensions agree at
`(x, y)` for every `y`. -/
theorem mem_arensTopologicalCenter_iff {B : E →L[𝕜] F →L[𝕜] G}
    {x : StrongDual 𝕜 (StrongDual 𝕜 E)} :
    x ∈ B.arensTopologicalCenter ↔ ∀ y, B.arensExtension x y = B.flip.arensExtension y x := by
  rw [mem_arensTopologicalCenter_iff_continuous]
  have hflip := B.flip.continuous_toWeakDual_arensExtension_left x
  refine ⟨fun h y ↦ ?_, fun h ↦ hflip.congr fun y ↦ by rw [h]⟩
  -- Both sides are weak-star continuous in `y` and agree on the weak-star dense image of `F`.
  have key := (denseRange_inclusionInDoubleDualWeak 𝕜 F).equalizer h hflip <| funext fun v ↦ by
    simpa [inclusionInDoubleDualWeak_apply] using
      B.arensExtension_inclusionInDoubleDual_right_eq_flip x ((toWeakSpace 𝕜 F).symm v)
  simpa using congr_fun key (StrongDual.toWeakDual y)

/-- A bounded bilinear map is Arens regular iff its topological center is the whole bidual. -/
@[simp]
theorem arensTopologicalCenter_eq_top_iff {B : E →L[𝕜] F →L[𝕜] G} :
    B.arensTopologicalCenter = ⊤ ↔ B.IsArensRegular := by
  simp only [Submodule.eq_top_iff', mem_arensTopologicalCenter_iff, isArensRegular_iff]

/-! ### Inheritance -/

section Inheritance

variable [IsRCLikeNormedField 𝕜] {E' F' G' : Type*}
  [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [SeminormedAddCommGroup G'] [NormedSpace 𝕜 G']
  {B : E →L[𝕜] F →L[𝕜] G} {B' : E' →L[𝕜] F' →L[𝕜] G'}

/-- Arens regularity passes to restrictions: if `U (B x y) = B' (S x) (T y)` with `U` bounded below
and `B'` is Arens regular, then so is `B`. -/
theorem IsArensRegular.of_norm_le_mul_norm (hB' : B'.IsArensRegular) (S : E →L[𝕜] E')
    (T : F →L[𝕜] F') (U : G →L[𝕜] G') (h : ∀ x y, U (B x y) = B' (S x) (T y)) {K : ℝ≥0}
    (hU : ∀ z, ‖z‖ ≤ K * ‖U z‖) : B.IsArensRegular := by
  rw [isArensRegular_iff] at hB' ⊢
  have h' b a : U (B.flip b a) = B'.flip (T b) (S a) := by simpa only [flip_apply] using h a b
  intro x y
  ext f
  -- `f` extends along `U`, so it is enough to compare after applying the second adjoint of `U`.
  obtain ⟨g, rfl⟩ := U.surjective_precomp_of_norm_le_mul_norm hU f
  have h₁ := congr($(precomp_precomp_arensExtension B B' S T U h x y) g)
  have h₂ := congr($(precomp_precomp_arensExtension B.flip B'.flip T S U h' y x) g)
  simpa using h₁.trans (congr($(hB' _ _) g).trans h₂.symm)

/-- Arens regularity passes to quotients: if `U (B x y) = B' (S x) (T y)` with `S` and `T` open and
`B` is Arens regular, then so is `B'`. -/
theorem IsArensRegular.of_isOpenMap (hB : B.IsArensRegular) (S : E →L[𝕜] E') (T : F →L[𝕜] F')
    (U : G →L[𝕜] G') (h : ∀ x y, U (B x y) = B' (S x) (T y)) (hS : IsOpenMap S)
    (hT : IsOpenMap T) : B'.IsArensRegular := by
  rw [isArensRegular_iff] at hB ⊢
  intro x y
  obtain ⟨x, rfl⟩ := S.surjective_precomp_precomp_of_isOpenMap hS x
  obtain ⟨y, rfl⟩ := T.surjective_precomp_precomp_of_isOpenMap hT y
  rw [← precomp_precomp_arensExtension B B' S T U h, hB,
    precomp_precomp_arensExtension B.flip B'.flip T S U fun b a ↦ by
      simpa only [flip_apply] using h a b]

end Inheritance

/-! ### Interchange of the two evaluations -/

/-- The two extensions of `B` agree at `f` for all bidual arguments iff the two extensions of the
bilinear form `(x, y) ↦ f (B x y)` agree. -/
private theorem forall_arensExtension_apply_eq_iff {B : E →L[𝕜] F →L[𝕜] G} {f : StrongDual 𝕜 G} :
    (∀ x y, B.arensExtension x y f = B.flip.arensExtension y x f) ↔
      ∀ (x : StrongDual 𝕜 (StrongDual 𝕜 E)) (y : StrongDual 𝕜 (StrongDual 𝕜 F)),
        x (y.comp (B.bilinearTranspose f)) = y (x.comp (B.bilinearTranspose f).flip) := by
  have h₁ (y : StrongDual 𝕜 (StrongDual 𝕜 F)) :
      B.bilinearTranspose.bilinearTranspose y f = y.comp (B.bilinearTranspose f) := by
    ext a; simp
  have h₂ (x : StrongDual 𝕜 (StrongDual 𝕜 E)) :
      B.flip.bilinearTranspose.bilinearTranspose x f = x.comp (B.bilinearTranspose f).flip := by
    ext b
    simp only [bilinearTranspose_apply, comp_apply]
    congr 1
    ext a
    simp
  simp only [arensExtension_apply, h₁, h₂]

end NontriviallyNormedField

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-! ### The double-limit criterion -/

/-- **The double-limit criterion for Arens regularity.** A bounded bilinear map `B` is Arens regular
iff for all bounded sequences `a` and `b` and every continuous functional `f` the iterated limits
of `f (B (a m) (b n))` are equal whenever they exist. -/
theorem isArensRegular_iff_forall_tendsto {B : E →L[𝕜] F →L[𝕜] G} :
    B.IsArensRegular ↔
      ∀ (f : StrongDual 𝕜 G) (a : ℕ → E) (b : ℕ → F),
        IsBounded (range a) → IsBounded (range b) → ∀ (p q : ℕ → 𝕜) (α β : 𝕜),
          (∀ m, Tendsto (fun n ↦ f (B (a m) (b n))) atTop (𝓝 (p m))) → Tendsto p atTop (𝓝 α) →
          (∀ n, Tendsto (fun m ↦ f (B (a m) (b n))) atTop (𝓝 (q n))) → Tendsto q atTop (𝓝 β) →
          α = β := by
  have h : B.IsArensRegular ↔
      ∀ f x y, B.arensExtension x y f = B.flip.arensExtension y x f := by
    simp only [isArensRegular_iff, ContinuousLinearMap.ext_iff]
    exact ⟨fun h f x y ↦ h x y f, fun h x y f ↦ h f x y⟩
  simp only [h, forall_arensExtension_apply_eq_iff, forall_apply_comp_eq_iff_forall_tendsto,
    bilinearTranspose_apply]

/-- An obstruction to Arens regularity: if for some functional `f` and bounded sequences `a` and `b`
the value `f (B (a m) (b n))` is `α` for `m < n` and `β ≠ α` for `n < m`, then `B` is not Arens
regular. -/
theorem not_isArensRegular_of_forall_lt {B : E →L[𝕜] F →L[𝕜] G} (f : StrongDual 𝕜 G)
    {a : ℕ → E} {b : ℕ → F} (ha : IsBounded (range a)) (hb : IsBounded (range b)) {α β : 𝕜}
    (hαβ : α ≠ β) (hα : ∀ m n, m < n → f (B (a m) (b n)) = α)
    (hβ : ∀ m n, n < m → f (B (a m) (b n)) = β) : ¬ B.IsArensRegular := fun h ↦
  hαβ <| isArensRegular_iff_forall_tendsto.1 h f a b ha hb (fun _ ↦ α) (fun _ ↦ β) α β
    (fun m ↦ tendsto_const_nhds.congr' <| (eventually_gt_atTop m).mono fun n hn ↦ (hα m n hn).symm)
    tendsto_const_nhds
    (fun n ↦ tendsto_const_nhds.congr' <| (eventually_gt_atTop n).mono fun m hm ↦ (hβ m n hm).symm)
    tendsto_const_nhds

/-! ### Weakly almost periodic functionals -/

section WeaklyAlmostPeriodic

-- The dual of a seminormed space is a normed space. Mathlib's instance needs a normed space.
attribute [local instance] normedAddCommGroup

/-- The *weakly almost periodic functionals* of a bounded bilinear map `B`: the functionals `f` for
which the operator `x ↦ (y ↦ f (B x y))` is weakly compact. -/
def weaklyAlmostPeriodic (B : E →L[𝕜] F →L[𝕜] G) : Submodule 𝕜 (StrongDual 𝕜 G) where
  carrier := {f | (B.bilinearTranspose f).IsWeaklyCompact}
  zero_mem' := by simp
  add_mem' hf hg := by simpa using hf.add hg
  smul_mem' c f hf := by simpa using hf.smul c

/-- Membership in the space of weakly almost periodic functionals is weak compactness of the
associated operator. -/
theorem mem_weaklyAlmostPeriodic_iff_isWeaklyCompact {B : E →L[𝕜] F →L[𝕜] G}
    {f : StrongDual 𝕜 G} :
    f ∈ B.weaklyAlmostPeriodic ↔ (B.bilinearTranspose f).IsWeaklyCompact :=
  Iff.rfl

/-- A functional `f` is weakly almost periodic iff the two extensions agree at `f` for all bidual
arguments. -/
theorem mem_weaklyAlmostPeriodic_iff {B : E →L[𝕜] F →L[𝕜] G} {f : StrongDual 𝕜 G} :
    f ∈ B.weaklyAlmostPeriodic ↔
      ∀ x y, B.arensExtension x y f = B.flip.arensExtension y x f := by
  rw [mem_weaklyAlmostPeriodic_iff_isWeaklyCompact, isWeaklyCompact_iff_forall_apply_comp_eq,
    forall_arensExtension_apply_eq_iff]

/-- The weakly almost periodic functionals do not depend on the order of the two variables. -/
@[simp]
theorem weaklyAlmostPeriodic_flip (B : E →L[𝕜] F →L[𝕜] G) :
    B.flip.weaklyAlmostPeriodic = B.weaklyAlmostPeriodic := by
  ext f
  have h : B.flip.bilinearTranspose f = (B.bilinearTranspose f).flip := by ext; simp
  rw [mem_weaklyAlmostPeriodic_iff_isWeaklyCompact, h, isWeaklyCompact_flip_iff,
    mem_weaklyAlmostPeriodic_iff_isWeaklyCompact]

/-- A functional `f` is weakly almost periodic iff for all bounded sequences `a` and `b` the
iterated limits of `f (B (a m) (b n))` are equal whenever they exist. -/
theorem mem_weaklyAlmostPeriodic_iff_forall_tendsto {B : E →L[𝕜] F →L[𝕜] G} {f : StrongDual 𝕜 G} :
    f ∈ B.weaklyAlmostPeriodic ↔
      ∀ (a : ℕ → E) (b : ℕ → F), IsBounded (range a) → IsBounded (range b) →
        ∀ (p q : ℕ → 𝕜) (α β : 𝕜),
          (∀ m, Tendsto (fun n ↦ f (B (a m) (b n))) atTop (𝓝 (p m))) → Tendsto p atTop (𝓝 α) →
          (∀ n, Tendsto (fun m ↦ f (B (a m) (b n))) atTop (𝓝 (q n))) → Tendsto q atTop (𝓝 β) →
          α = β := by
  simp only [mem_weaklyAlmostPeriodic_iff_isWeaklyCompact, isWeaklyCompact_iff_forall_tendsto,
    bilinearTranspose_apply]

/-- The weakly almost periodic functionals form a norm-closed subspace of the dual. -/
theorem isClosed_weaklyAlmostPeriodic (B : E →L[𝕜] F →L[𝕜] G) :
    IsClosed (B.weaklyAlmostPeriodic : Set (StrongDual 𝕜 G)) := by
  have h : (B.weaklyAlmostPeriodic : Set (StrongDual 𝕜 G)) =
      ⋂ x, ⋂ y, {f | B.arensExtension x y f = B.flip.arensExtension y x f} := by
    ext f
    simp [mem_weaklyAlmostPeriodic_iff]
  rw [h]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_eq (B.arensExtension x y).continuous (B.flip.arensExtension y x).continuous

/-- A bounded bilinear map is Arens regular iff every functional is weakly almost periodic. -/
@[simp]
theorem weaklyAlmostPeriodic_eq_top_iff {B : E →L[𝕜] F →L[𝕜] G} :
    B.weaklyAlmostPeriodic = ⊤ ↔ B.IsArensRegular := by
  simp only [Submodule.eq_top_iff', mem_weaklyAlmostPeriodic_iff, isArensRegular_iff,
    ContinuousLinearMap.ext_iff]
  exact ⟨fun h x y f ↦ h f x y, fun h f x y ↦ h x y f⟩

/-- **The weak-compactness criterion for Arens regularity.** A bounded bilinear map `B` is Arens
regular iff the operator `x ↦ (y ↦ f (B x y))` is weakly compact for every functional `f`. -/
theorem isArensRegular_iff_isWeaklyCompact {B : E →L[𝕜] F →L[𝕜] G} :
    B.IsArensRegular ↔ ∀ f : StrongDual 𝕜 G, (B.bilinearTranspose f).IsWeaklyCompact := by
  simp only [← weaklyAlmostPeriodic_eq_top_iff, Submodule.eq_top_iff',
    mem_weaklyAlmostPeriodic_iff_isWeaklyCompact]

end WeaklyAlmostPeriodic

end ContinuousLinearMap
