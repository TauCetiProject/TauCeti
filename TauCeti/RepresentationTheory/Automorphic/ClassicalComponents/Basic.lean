/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.SmoothFunctions
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import TauCeti.RepresentationTheory.Automorphic.SmoothFunction
import TauCeti.RepresentationTheory.Coinduced.Level

/-!
# Classical components of smooth functions on an adelic quotient

Let `G` be the archimedean group and `D` the group of finite adelic points. Let `Γ` be a subgroup of
`G × D`, for instance the rational points on the diagonal, and let `J` be an open subgroup of `D`.
Choose representatives `t i` of the double cosets of `D` by the projection of `Γ` on the left and
by `J` on the right. This file identifies the smooth functions of level `J` on `Γ \ (G × D)` with
the families of smooth functions on the quotients `Γ_i \ G`, where

`Γ_i = {x ∈ G | (x, d) ∈ Γ for some d ∈ t i * J * (t i)⁻¹}`

is the arithmetic group of the representative `t i`. The map sends `f` to the functions
`x ↦ f (x, t i)`. The inverse sends a family `m` to the function with value `m i x` at
`γ * (x, t i * u)`, for `γ ∈ Γ` and `u ∈ J`.

The group `Γ` need not be discrete, its projections need not be injective, and the number of double
cosets need not be finite.

## Main definitions

* `TauCeti.IsComponentSystem Γ J t`: the family `t` represents each double coset exactly once.
* `TauCeti.componentSubgroup Γ J t`: the arithmetic group of the representative `t`.
* `TauCeti.adelicSmoothFunctions.classicalEquiv`: the equivalence.
* `TauCeti.adelicSmoothFunctions.classicalEquivRestrict`: its restriction to a subspace defined by
  conditions on the components, such as the space of automorphic forms.

## Main results

* `TauCeti.adelicSmoothFunctions.classicalEquiv_symm_apply`: the formula for the inverse.
* `TauCeti.componentSubgroup_mul_mul` and
  `TauCeti.adelicSmoothFunctions.classicalEquiv_mul_mul`: replacing the representative `t i` by
  `γ.2 * t i * u` conjugates the arithmetic group by `γ.1`, and translates the component by `γ.1`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3(i)–(ii), p. 195.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), §6.3, equation (6.3.1).
-/

public section

noncomputable section

open scoped ContDiff Manifold Pointwise

namespace TauCeti

/-! ### Representatives and their arithmetic groups -/

section Group

variable {G D ι : Type*} [Group G] [Group D]

/-- The family `t` represents each double coset of `D`, by the projection of `Γ` on the left and by
`J` on the right, exactly once. -/
structure IsComponentSystem (Γ : Subgroup (G × D)) (J : Subgroup D) (t : ι → D) : Prop where
  /-- Every element of `D` lies in one of the double cosets. -/
  exists_mul_mul_eq (d : D) : ∃ i, ∃ γ ∈ Γ, ∃ u ∈ J, γ.2 * t i * u = d
  /-- Distinct indices give distinct double cosets. -/
  eq_of_mul_mul_eq {i j : ι} {γ : G × D} (hγ : γ ∈ Γ) {u : D} (hu : u ∈ J)
    (h : γ.2 * t i * u = t j) : i = j

/-- The arithmetic group of the representative `t`: the archimedean components of the elements of
`Γ` whose finite component lies in `t * J * t⁻¹`. -/
def componentSubgroup (Γ : Subgroup (G × D)) (J : Subgroup D) (t : D) : Subgroup G :=
  (Γ ⊓ (MulAut.conj t • J).comap (MonoidHom.snd G D)).map (MonoidHom.fst G D)

variable {Γ : Subgroup (G × D)} {J : Subgroup D} {t : ι → D}

@[simp]
theorem mem_componentSubgroup_iff {t : D} {x : G} :
    x ∈ componentSubgroup Γ J t ↔ ∃ d, (x, d) ∈ Γ ∧ t⁻¹ * d * t ∈ J := by
  simp [componentSubgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]

/-- A smaller group `Γ` or a smaller level has smaller arithmetic groups. -/
theorem componentSubgroup_mono {Γ' : Subgroup (G × D)} {J' : Subgroup D} (hΓ : Γ' ≤ Γ)
    (hJ : J' ≤ J) (t : D) : componentSubgroup Γ' J' t ≤ componentSubgroup Γ J t := fun x hx ↦ by
  obtain ⟨d, hd, hd'⟩ := mem_componentSubgroup_iff.mp hx
  exact mem_componentSubgroup_iff.mpr ⟨d, hΓ hd, hJ hd'⟩

/-- Another representative of the same double coset has a conjugate arithmetic group. -/
theorem componentSubgroup_mul_mul {γ : G × D} (hγ : γ ∈ Γ) (t : D) {u : D} (hu : u ∈ J) :
    componentSubgroup Γ J (γ.2 * t * u) = MulAut.conj γ.1 • componentSubgroup Γ J t := by
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_componentSubgroup_iff, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨d, hd, hJ⟩
    refine ⟨γ.2⁻¹ * d * γ.2, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) hd) hγ, ?_⟩
    simpa [mul_assoc] using J.mul_mem (J.mul_mem hu hJ) (J.inv_mem hu)
  · rintro ⟨d, hd, hJ⟩
    refine ⟨γ.2 * d * γ.2⁻¹, ?_, ?_⟩
    · have h := Γ.mul_mem (Γ.mul_mem hγ hd) (Γ.inv_mem hγ)
      rwa [show γ * (γ.1⁻¹ * x * γ.1, d) * γ⁻¹ = (x, γ.2 * d * γ.2⁻¹) from
        Prod.ext (by simp [mul_assoc]) rfl] at h
    · simpa [mul_assoc] using J.mul_mem (J.mul_mem (J.inv_mem hu) hJ) hu

/-- A component system is a system of representatives of the double cosets. -/
theorem isComponentSystem_iff_bijective :
    IsComponentSystem Γ J t ↔ Function.Bijective fun i ↦
      DoubleCoset.mk ((MonoidHom.snd G D).comp Γ.subtype).range J (t i) := by
  constructor
  · refine fun h ↦ ⟨fun i j hij ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨_, ⟨γ, rfl⟩, u, hu, he⟩ := DoubleCoset.eq.mp hij
      exact h.eq_of_mul_mul_eq γ.property hu he.symm
    · induction q using Quotient.inductionOn with | _ d
      obtain ⟨i, γ, hγ, u, hu, rfl⟩ := h.exists_mul_mul_eq d
      exact ⟨i, DoubleCoset.eq.mpr ⟨γ.2, ⟨⟨γ, hγ⟩, rfl⟩, u, hu, rfl⟩⟩
  · refine fun h ↦ ⟨fun d ↦ ?_, fun {i j γ} hγ {u} hu he ↦
      h.1 (DoubleCoset.eq.mpr ⟨γ.2, ⟨⟨γ, hγ⟩, rfl⟩, u, hu, he.symm⟩)⟩
    obtain ⟨i, hi⟩ := h.2 (DoubleCoset.mk _ _ d)
    obtain ⟨_, ⟨γ, rfl⟩, u, hu, he⟩ := DoubleCoset.eq.mp hi
    exact ⟨i, γ, γ.property, u, hu, he.symm⟩

variable (Γ J) in
/-- Every group and level have a component system. -/
theorem isComponentSystem_out :
    IsComponentSystem Γ J (Quotient.out : DoubleCoset.Quotient
      (((MonoidHom.snd G D).comp Γ.subtype).range : Set D) J → D) :=
  isComponentSystem_iff_bijective.mpr (DoubleCoset.mk_out_bijective _ J)

namespace IsComponentSystem

/-- Changing each representative within its double coset gives a component system. -/
theorem mul_mul (h : IsComponentSystem Γ J t) {γ : ι → G × D} (hγ : ∀ i, γ i ∈ Γ) {u : ι → D}
    (hu : ∀ i, u i ∈ J) : IsComponentSystem Γ J fun i ↦ (γ i).2 * t i * u i := by
  have he : (fun i ↦ DoubleCoset.mk ((MonoidHom.snd G D).comp Γ.subtype).range J
      ((γ i).2 * t i * u i)) = fun i ↦
        DoubleCoset.mk ((MonoidHom.snd G D).comp Γ.subtype).range J (t i) :=
    funext fun i ↦ (DoubleCoset.eq.mpr
      ⟨(γ i).2, MonoidHom.mem_range.mpr ⟨⟨γ i, hγ i⟩, rfl⟩, u i, hu i, rfl⟩).symm
  rw [isComponentSystem_iff_bijective, he]
  exact isComponentSystem_iff_bijective.mp h

end IsComponentSystem

end Group

/-! ### The equivalence -/

namespace adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D] {ι : Type*}

variable {Γ : Subgroup (G × D)} {J : Subgroup D} {t : ι → D}

/-- Two left invariant functions of level `J` agree if they agree over a family `t` that meets every
double coset. -/
theorem eq_of_forall_slice_eq {f g : adelicSmoothFunctions I G D}
    (ht : ∀ d, ∃ i, ∃ γ ∈ Γ, ∃ u ∈ J, γ.2 * t i * u = d)
    (hf : f ∈ leftInvariantLevel I Γ J) (hg : g ∈ leftInvariantLevel I Γ J)
    (h : ∀ i, slice I G (t i) f = slice I G (t i) g) : f = g := by
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨i, γ, hγ, u, hu, hd⟩ := ht p.2
  have hp : p = γ * (γ.1⁻¹ * p.1, t i * u) :=
    Prod.ext (by simp) (by simpa [mul_assoc] using hd.symm)
  rw [hp, apply_mul_mul_of_mem hf hγ _ _ hu, apply_mul_mul_of_mem hg hγ _ _ hu]
  simpa only [slice_apply] using DFunLike.congr_fun (h i) (γ.1⁻¹ * p.1)

variable [ContMDiffMul I ∞ G]

/-- The component at `t` is invariant under the arithmetic group of `t`. -/
theorem slice_mem_smoothLeftInvariant {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftInvariantLevel I Γ J) (t : D) :
    slice I G t f ∈ smoothLeftInvariant I (componentSubgroup Γ J t) := by
  refine mem_smoothLeftInvariant_iff.mpr fun x hx y ↦ ?_
  obtain ⟨d, hd, hJ⟩ := mem_componentSubgroup_iff.mp hx
  simpa [mul_assoc] using apply_mul_mul_of_mem hf hd y t (J.inv_mem hJ)

variable (I Γ J) in
/-- The restrictions of a function to the slices over the representatives. -/
private def classicalComponents (t : ι → D) : leftInvariantLevel I Γ J →ₗ[ℂ]
    (i : ι) → smoothLeftInvariant I (componentSubgroup Γ J (t i)) where
  toFun f i := ⟨slice I G (t i) f, slice_mem_smoothLeftInvariant f.property (t i)⟩
  map_add' f g := funext fun i ↦ Subtype.ext (map_add (slice I G (t i)) f.val g.val)
  map_smul' c f := funext fun i ↦ Subtype.ext (map_smul (slice I G (t i)) c f.val)

private theorem classicalComponents_injective (ht : IsComponentSystem Γ J t) :
    Function.Injective (classicalComponents I Γ J t) := fun f g h ↦
  Subtype.ext <| eq_of_forall_slice_eq ht.exists_mul_mul_eq f.property g.property fun i ↦
    congrArg Subtype.val (congrFun h i)

private theorem classicalComponents_surjective (hJ : IsOpen (J : Set D))
    (ht : IsComponentSystem Γ J t) : Function.Surjective (classicalComponents I Γ J t) := by
  intro m
  -- A family of components is a function on the representatives with values in `C^∞(G)`. Glue it
  -- to an element of level `J` in the coinduction of the left translation action of `Γ`.
  let φ : Γ →* D := (MonoidHom.snd G D).comp Γ.subtype
  let ρ : Representation ℂ Γ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
    (smoothLeftTranslate I G).comp ((MonoidHom.fst G D).comp Γ.subtype)
  let e := Equiv.ofBijective _ (isComponentSystem_iff_bijective.mp ht)
  have he (q) : DoubleCoset.mk φ.range J (t (e.symm q)) = q := e.apply_symm_apply q
  obtain ⟨F, hF⟩ := (Representation.mem_range_weightSpaceCoindEval_iff ρ φ (1 : J →* ℂ) he
    (m := fun q ↦ (m (e.symm q) : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯))).mpr fun q γ u hu ↦ by
      have hγ : γ.val.1⁻¹ ∈ componentSubgroup Γ J (t (e.symm q)) := by
        refine inv_mem (mem_componentSubgroup_iff.mpr ⟨γ.val.2, γ.property, ?_⟩)
        rw [show (t (e.symm q))⁻¹ * γ.val.2 * t (e.symm q) = (u : D)⁻¹ from
          eq_inv_of_mul_eq_one_left (by
            simpa [φ, mul_assoc, inv_mul_eq_one] using hu.symm)]
        exact inv_mem u.property
      ext x
      simpa [ρ] using mem_smoothLeftInvariant_iff.mp (m (e.symm q)).property _ hγ x
  have hmul (γ : G × D) (hγ : γ ∈ Γ) (d : D) (u : D) (hu : u ∈ J) (x : G) :
      F.val.val (γ.2 * d * u) x = F.val.val d (γ.1⁻¹ * x) := by
    simpa [ρ, φ] using DFunLike.congr_fun
      (Representation.weightSpaceCoind_val_mul_mul F ⟨γ, hγ⟩ d ⟨u, hu⟩) x
  have hlevel : (fun p : G × D ↦ F.val.val p.2 p.1) ∈ level I G J :=
    mem_level_iff.mpr ⟨fun d ↦ (F.val.val d).contMDiff, fun x u hu ↦
      mem_rightTranslationStabilizer.mpr fun d ↦ by simpa using hmul 1 Γ.one_mem d u hu x⟩
  refine ⟨⟨⟨_, level_le ⟨J, hJ⟩ hlevel⟩, mem_leftInvariantLevel_iff.mpr
      ⟨mem_leftInvariant_iff.mpr fun γ hγ p ↦ ?_, hlevel⟩⟩,
    funext fun i ↦ Subtype.ext (ContMDiffMap.ext fun x ↦ ?_)⟩
  · simpa [Prod.mul_def] using hmul γ hγ p.2 1 J.one_mem (γ.1 * p.1)
  · have h := congrFun hF (e i)
    rw [Representation.weightSpaceCoindEval_apply, e.symm_apply_apply] at h
    exact (slice_apply _ _ x).trans (DFunLike.congr_fun h x)

variable (I Γ J t) in
/-- **The classical components of smooth functions on an adelic quotient.** Let `t` represent the
double cosets of `D` by the projection of `Γ` and by the open level `J`. Then
`f ↦ (x ↦ f (x, t i))_i` identifies the left `Γ`-invariant smooth functions of level `J` with the
families of smooth functions on the quotients of `G` by the arithmetic groups of the
representatives. -/
def classicalEquiv (hJ : IsOpen (J : Set D)) (ht : IsComponentSystem Γ J t) :
    leftInvariantLevel I Γ J ≃ₗ[ℂ]
      ((i : ι) → smoothLeftInvariant I (componentSubgroup Γ J (t i))) :=
  .ofBijective (classicalComponents I Γ J t)
    ⟨classicalComponents_injective ht, classicalComponents_surjective hJ ht⟩

variable (hJ : IsOpen (J : Set D)) (ht : IsComponentSystem Γ J t)

@[simp]
theorem coe_classicalEquiv_apply (f : leftInvariantLevel I Γ J) (i : ι) :
    (classicalEquiv I Γ J t hJ ht f i : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) = slice I G (t i) f := by
  rfl

/-- The components of the function glued from `m` are the `m i`. -/
@[simp]
theorem slice_classicalEquiv_symm
    (m : (i : ι) → smoothLeftInvariant I (componentSubgroup Γ J (t i))) (i : ι) :
    slice I G (t i) ((classicalEquiv I Γ J t hJ ht).symm m) = m i := by
  rw [← coe_classicalEquiv_apply hJ ht, LinearEquiv.apply_symm_apply]

/-- **The inverse of `classicalEquiv`**: the function with components `m` has the value `m i x` at
`γ * (x, t i * u)`, for `γ ∈ Γ` and `u ∈ J`. -/
theorem classicalEquiv_symm_apply
    (m : (i : ι) → smoothLeftInvariant I (componentSubgroup Γ J (t i))) (i : ι) {γ : G × D}
    (hγ : γ ∈ Γ) (x : G) {u : D} (hu : u ∈ J) :
    ((classicalEquiv I Γ J t hJ ht).symm m).val.val (γ * (x, t i * u)) = (m i).val x := by
  rw [apply_mul_mul_of_mem (Subtype.property _) hγ x _ hu, ← slice_apply,
    slice_classicalEquiv_symm]

/-- **Change of representatives.** Replacing `t` by `γ.2 * t * u` translates the component by
`γ.1` on the left. -/
theorem slice_mul_mul {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariantLevel I Γ J)
    {γ : G × D} (hγ : γ ∈ Γ) (t : D) {u : D} (hu : u ∈ J) :
    slice I G (γ.2 * t * u) f = smoothLeftTranslate I G γ.1 (slice I G t f) := by
  obtain ⟨hΓ, hJ⟩ := mem_leftInvariantLevel_iff.mp hf
  rw [mul_assoc, mem_leftInvariant_iff_slice.mp hΓ γ hγ, mem_level_iff_slice_mul.mp hJ t u hu]

/-- If the family `s` meets every double coset, the component of a left invariant function of level
`J` at any `d` is a left translate of its component at some `s k`. -/
theorem exists_slice_eq_smoothLeftTranslate {κ : Type*} {s : κ → D}
    (hs : ∀ d, ∃ k, ∃ γ ∈ Γ, ∃ u ∈ J, γ.2 * s k * u = d) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftInvariantLevel I Γ J) (d : D) :
    ∃ k, ∃ γ ∈ Γ, slice I G d f = smoothLeftTranslate I G γ.1 (slice I G (s k) f) := by
  obtain ⟨k, γ, hγ, u, hu, rfl⟩ := hs d
  exact ⟨k, γ, hγ, slice_mul_mul hf hγ (s k) hu⟩

/-- Replacing each representative `t i` by `(γ i).2 * t i * u i` translates the `i`-th classical
component by `(γ i).1` on the left. -/
theorem classicalEquiv_mul_mul (f : leftInvariantLevel I Γ J) {γ : ι → G × D}
    (hγ : ∀ i, γ i ∈ Γ) {u : ι → D} (hu : ∀ i, u i ∈ J) (i : ι) :
    (classicalEquiv I Γ J _ hJ (ht.mul_mul hγ hu) f i : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) =
      smoothLeftTranslate I G (γ i).1 (classicalEquiv I Γ J t hJ ht f i) := by
  simp only [coe_classicalEquiv_apply, slice_mul_mul f.property (hγ i) (t i) (hu i)]

/-! ### Subspaces defined by conditions on the components -/

section Restrict

variable {V : Submodule ℂ (adelicSmoothFunctions I G D)}
  {W : ι → Submodule ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯}
  (hW : ∀ i, W i ≤ smoothLeftInvariant I (componentSubgroup Γ J (t i)))
  (hV : ∀ f ∈ leftInvariantLevel I Γ J, f ∈ V ↔ ∀ i, slice I G (t i) f ∈ W i)

/-- **The restriction of `classicalEquiv` to a subspace defined by conditions on the components.**
Let `J` be open and let `t` represent each double coset exactly once. Let `V` be a space of smooth
functions and let `W i` be spaces of functions on `G` that are left invariant under the arithmetic
group of `t i`, such that a left invariant function of level `J` is in `V` exactly when its
component at each `t i` is in `W i`. Then `f ↦ (x ↦ f (x, t i))_i` identifies the left invariant
functions of level `J` in `V` with the families of elements of the `W i`. -/
def classicalEquivRestrict : ↥(V ⊓ leftInvariantLevel I Γ J) ≃ₗ[ℂ] ((i : ι) → W i) where
  toFun f i := ⟨slice I G (t i) f, (hV f f.property.2).1 f.property.1 i⟩
  map_add' f g := funext fun i ↦ Subtype.ext (map_add (slice I G (t i)) f.val g.val)
  map_smul' c f := funext fun i ↦ Subtype.ext (map_smul (slice I G (t i)) c f.val)
  invFun m :=
    let F := (classicalEquiv I Γ J t hJ ht).symm fun i ↦ ⟨m i, hW i (m i).property⟩
    ⟨F, (hV F F.property).2 fun i ↦ by
      rw [slice_classicalEquiv_symm]
      exact (m i).property, F.property⟩
  left_inv f := Subtype.ext <| eq_of_forall_slice_eq ht.exists_mul_mul_eq
    ((classicalEquiv I Γ J t hJ ht).symm _).property f.property.2
      fun i ↦ slice_classicalEquiv_symm hJ ht _ i
  right_inv m := funext fun i ↦ Subtype.ext (slice_classicalEquiv_symm hJ ht _ i)

@[simp]
theorem coe_classicalEquivRestrict_apply (f : ↥(V ⊓ leftInvariantLevel I Γ J)) (i : ι) :
    (classicalEquivRestrict hJ ht hW hV f i : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) = slice I G (t i) f :=
  (rfl)

/-- The element of `V` with components `m` is the function that `classicalEquiv` glues from `m`. -/
theorem coe_classicalEquivRestrict_symm_apply (m : (i : ι) → W i) :
    ((classicalEquivRestrict hJ ht hW hV).symm m : adelicSmoothFunctions I G D) =
      (classicalEquiv I Γ J t hJ ht).symm fun i ↦ ⟨m i, hW i (m i).property⟩ :=
  (rfl)

/-- The components of the element of `V` glued from `m` are the `m i`. -/
@[simp]
theorem slice_classicalEquivRestrict_symm (m : (i : ι) → W i) (i : ι) :
    slice I G (t i) ((classicalEquivRestrict hJ ht hW hV).symm m) = m i := by
  rw [← coe_classicalEquivRestrict_apply hJ ht hW hV, LinearEquiv.apply_symm_apply]

end Restrict

end adelicSmoothFunctions

end TauCeti
