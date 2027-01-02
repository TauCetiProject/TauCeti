/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Form
public import TauCeti.RepresentationTheory.Automorphic.FixedType

/-!
# Classical components of automorphic forms of a fixed type

Let `G` be a Lie group and `D` a topological group. Passing from an automorphic form `f` on `G × D`
to its classical components `x ↦ f (x, t i)` preserves the ideal of the centre of the enveloping
algebra that kills `f` and the type of `f` under `K`. Conversely `f` has a given ideal and a given
type if all its components do. So the equivalence
`TauCeti.adelicSmoothFunctions.classicalAutomorphicEquiv` restricts to one between the automorphic
forms of level `J`, ideal `𝔞` and type `σ` (`TauCeti.adelicSmoothFunctions.automorphicFormsOfType`)
and the families of classical automorphic forms of ideal `𝔞` and type `σ`
(`TauCeti.classicalAutomorphicFormsOfType`) for the arithmetic groups of the representatives.

In particular the space on `G × D` is finite-dimensional exactly when all the classical spaces are.
For one direction, from the classical spaces to the space on `G × D`, it is enough that `t` is
finite and meets every double coset. This is the step by which Borel and Jacquet deduce the
finiteness theorem for automorphic forms on an adelic group from the one for arithmetic groups.
Neither finiteness theorem is proved here.

## Main definitions

* `TauCeti.adelicSmoothFunctions.classicalAutomorphicFormsOfTypeEquiv`: the equivalence.

## Main results

* `TauCeti.adelicSmoothFunctions.mem_automorphicFormsOfType_iff_forall_slice`: a function of level
  `J` is an automorphic form with ideal `𝔞` and type `σ` exactly when its components are classical
  automorphic forms with ideal `𝔞` and type `σ`.
* `TauCeti.adelicSmoothFunctions.mem_automorphicFormsOfType_iff_forall_slice_of_isCompact`: the same
  for a function of any level, if polynomial reduction holds for one compact level.
* `TauCeti.adelicSmoothFunctions.finiteDimensional_automorphicFormsOfType`: finiteness for the
  arithmetic groups implies finiteness on `G × D`.
* `TauCeti.adelicSmoothFunctions.finiteDimensional_automorphicFormsOfType_iff`: the two are
  equivalent, if polynomial reduction holds.
* `TauCeti.adelicSmoothFunctions.finrank_automorphicFormsOfType`: the dimension is the sum of the
  dimensions of the classical spaces.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3 (i)–(ii), p. 195.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]

local notation "Z" => Subalgebra.center ℂ
  (_root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))

variable {ι : Type*} {Γ : Subgroup (G × D)} {K : Subgroup G} {h : GroupHeight (G × D)}
  {J : Subgroup D} {t : ι → D} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ K W} {f : adelicSmoothFunctions I G D}

/-- **The components of an automorphic form of a fixed type are classical automorphic forms of the
same type**, with the same ideal of the centre of the enveloping algebra. -/
theorem slice_mem_classicalAutomorphicFormsOfType {𝔞 : Ideal Z}
    (hf : f ∈ automorphicFormsOfType I Γ K h.one_le J 𝔞 σ) (d : D) :
    slice I G d f ∈ classicalAutomorphicFormsOfType I (componentSubgroup Γ J d) K
      h.restrictFst.one_le 𝔞 σ := by
  obtain ⟨hf, hJ, h𝔞, hσ⟩ := mem_automorphicFormsOfType.mp hf
  refine mem_classicalAutomorphicFormsOfType.mpr
    ⟨hf.slice hJ d, fun z hz ↦ ?_, slice_mem_isotypicComponent K.subtype hσ d⟩
  rw [centralAction_apply, ← slice_representation, ← centralAction_apply, h𝔞 z hz, map_zero]

/-- **Automorphic forms of a fixed type are the functions with classical automorphic components of
that type.** The hypotheses are those of
`TauCeti.adelicSmoothFunctions.isAutomorphicForm_iff_forall_slice`. The representation `σ` can be
any representation of `K`, and the ideal `𝔞` need not have finite codimension. -/
theorem mem_automorphicFormsOfType_iff_forall_slice [Finite ι] {𝔞 : Ideal Z}
    (hΓ : HasPolynomialReduction h Γ J t) (hJ : ∃ C, ∀ x, ∀ u ∈ J, h (x, 1) ≤ C * h (x, u))
    (hf : f ∈ leftInvariantLevel I Γ J) :
    f ∈ automorphicFormsOfType I Γ K h.one_le J 𝔞 σ ↔ ∀ i,
      slice I G (t i) f ∈ classicalAutomorphicFormsOfType I (componentSubgroup Γ J (t i)) K
        h.restrictFst.one_le 𝔞 σ := by
  refine ⟨fun H i ↦ slice_mem_classicalAutomorphicFormsOfType H (t i), fun H ↦ ?_⟩
  simp only [mem_classicalAutomorphicFormsOfType] at H
  refine mem_automorphicFormsOfType.mpr
    ⟨(isAutomorphicForm_iff_forall_slice hΓ hJ hf).mpr fun i ↦ (H i).1,
      (mem_leftInvariantLevel_iff.mp hf).2, fun z hz ↦ ?_,
      (mem_isotypicComponent_iff_forall_slice K.subtype hΓ.exists_mul_mul_eq hf).mpr
        fun i ↦ (H i).2.2⟩
  rw [centralAction_apply, representation_eq_zero_iff_forall_slice hΓ.exists_mul_mul_eq hf]
  exact fun i ↦ by rw [← centralAction_apply, (H i).2.1 z hz]

/-- **Automorphic forms of a fixed type and any level are the functions with classical automorphic
components of that type.** Assume polynomial reduction for one compact level `J` with a finite
family `t`. Let `U` be any subgroup of `D`, not necessarily open or compact, and let the family `s`,
finite or not, meet every double coset of `U`. A left invariant function of level `U` is an
automorphic form with ideal `𝔞` and type `σ` exactly when each component `x ↦ f (x, s k)` is a
classical automorphic form with ideal `𝔞` and type `σ`. -/
theorem mem_automorphicFormsOfType_iff_forall_slice_of_isCompact [ContinuousConstSMul D D]
    [Finite ι] {𝔞 : Ideal Z} (hΓ : HasPolynomialReduction h Γ J t) (hJ : IsCompact (J : Set D))
    {κ : Type*} {U : Subgroup D} {s : κ → D}
    (hs : ∀ d, ∃ k, ∃ γ ∈ Γ, ∃ u ∈ U, γ.2 * s k * u = d) (hf : f ∈ leftInvariantLevel I Γ U) :
    f ∈ automorphicFormsOfType I Γ K h.one_le U 𝔞 σ ↔ ∀ k,
      slice I G (s k) f ∈ classicalAutomorphicFormsOfType I (componentSubgroup Γ U (s k)) K
        h.restrictFst.one_le 𝔞 σ := by
  refine ⟨fun H k ↦ slice_mem_classicalAutomorphicFormsOfType H (s k), fun H ↦ ?_⟩
  simp only [mem_classicalAutomorphicFormsOfType] at H
  obtain ⟨hf₁, hf₂⟩ := mem_leftInvariantLevel_iff.mp hf
  refine mem_automorphicFormsOfType.mpr
    ⟨(isAutomorphicForm_iff_forall_slice_of_isCompact hΓ hJ hs hf).mpr fun k ↦ (H k).1, hf₂,
      fun z hz ↦ ?_, ?_⟩
  · rw [centralAction_apply, representation_eq_zero_iff_forall_slice hs hf]
    exact fun k ↦ by rw [← centralAction_apply, (H k).2.1 z hz]
  · -- The function also has the level `J ⊓ V` for an open `V`, with finitely many double cosets.
    obtain ⟨V, hV⟩ := mem_iff.mp f.property
    obtain ⟨F, -, hF⟩ := hΓ.exists_finset_inf hJ V.isOpen
    refine (mem_isotypicComponent_iff_forall_slice K.subtype hF.exists_mul_mul_eq
      (mem_leftInvariantLevel_iff.mpr ⟨hf₁, level_antitone inf_le_right hV⟩)).mpr fun q ↦ ?_
    obtain ⟨k, γ, hγ, u, hu, hd⟩ := hs (t q.1 * q.2)
    rw [← hd, slice_mul_mul hf hγ (s k) hu]
    exact smoothLeftTranslate_mem_isotypicComponent γ.1 (H k).2.2

variable [Finite ι] (hJ : IsOpen (J : Set D))
  (hJ' : ∃ C, ∀ x, ∀ u ∈ J, h (x, 1) ≤ C * h (x, u)) (ht : IsComponentSystem Γ J t)
  (hΓ : HasPolynomialReduction h Γ J t)

variable (K σ) in
/-- **Classical and adelic automorphic forms of a fixed type.** Under the hypotheses of
`TauCeti.adelicSmoothFunctions.classicalAutomorphicEquiv`, the map `f ↦ (x ↦ f (x, t i))_i`
identifies the automorphic forms of level `J`, ideal `𝔞` and type `σ` with the families of classical
automorphic forms of ideal `𝔞` and type `σ` for the arithmetic groups of the `t i`. -/
def classicalAutomorphicFormsOfTypeEquiv (𝔞 : Ideal Z) :
    automorphicFormsOfType I Γ K h.one_le J 𝔞 σ ≃ₗ[ℂ]
      ((i : ι) → classicalAutomorphicFormsOfType I (componentSubgroup Γ J (t i)) K
        h.restrictFst.one_le 𝔞 σ) where
  toFun f i := ⟨slice I G (t i) f, slice_mem_classicalAutomorphicFormsOfType f.property (t i)⟩
  map_add' f g := funext fun i ↦ Subtype.ext (map_add (slice I G (t i)) f.val g.val)
  map_smul' c f := funext fun i ↦ Subtype.ext (map_smul (slice I G (t i)) c f.val)
  invFun m :=
    let F := (classicalEquiv I Γ J t hJ ht).symm fun i ↦
      ⟨m i, (mem_classicalAutomorphicFormsOfType.mp (m i).property).1.left⟩
    ⟨F, (mem_automorphicFormsOfType_iff_forall_slice hΓ hJ' F.property).mpr fun i ↦ by
      rw [slice_classicalEquiv_symm]; exact (m i).property⟩
  left_inv f := Subtype.ext <| eq_of_forall_slice_eq ht.exists_mul_mul_eq
    ((classicalEquiv I Γ J t hJ ht).symm _).property
      (automorphicFormsOfType_le_leftInvariantLevel f.property)
      fun i ↦ slice_classicalEquiv_symm hJ ht _ i
  right_inv m := funext fun i ↦ Subtype.ext (slice_classicalEquiv_symm hJ ht _ i)

@[simp]
theorem coe_classicalAutomorphicFormsOfTypeEquiv_apply {𝔞 : Ideal Z}
    (f : automorphicFormsOfType I Γ K h.one_le J 𝔞 σ) (i : ι) :
    (classicalAutomorphicFormsOfTypeEquiv K σ hJ hJ' ht hΓ 𝔞 f i : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) =
      slice I G (t i) f :=
  (rfl)

/-- The form with components `m` is the function that `TauCeti.adelicSmoothFunctions.classicalEquiv`
glues from `m`. Its values are given by
`TauCeti.adelicSmoothFunctions.classicalEquiv_symm_apply`. -/
theorem coe_classicalAutomorphicFormsOfTypeEquiv_symm_apply {𝔞 : Ideal Z}
    (m : (i : ι) → classicalAutomorphicFormsOfType I (componentSubgroup Γ J (t i)) K
      h.restrictFst.one_le 𝔞 σ) :
    ((classicalAutomorphicFormsOfTypeEquiv K σ hJ hJ' ht hΓ 𝔞).symm m :
        adelicSmoothFunctions I G D) =
      (classicalEquiv I Γ J t hJ ht).symm fun i ↦
        ⟨m i, (mem_classicalAutomorphicFormsOfType.mp (m i).property).1.left⟩ :=
  (rfl)

/-- The components of the form glued from `m` are the `m i`. -/
@[simp]
theorem slice_classicalAutomorphicFormsOfTypeEquiv_symm {𝔞 : Ideal Z}
    (m : (i : ι) → classicalAutomorphicFormsOfType I (componentSubgroup Γ J (t i)) K
      h.restrictFst.one_le 𝔞 σ) (i : ι) :
    slice I G (t i) ((classicalAutomorphicFormsOfTypeEquiv K σ hJ hJ' ht hΓ 𝔞).symm m) = m i := by
  rw [← coe_classicalAutomorphicFormsOfTypeEquiv_apply hJ hJ' ht hΓ, LinearEquiv.apply_symm_apply]

omit [Finite ι] in
include hJ hJ' ht hΓ in
/-- The dimension of the space of automorphic forms of level `J`, ideal `𝔞` and type `σ` is the sum
of the dimensions of the classical spaces. -/
theorem finrank_automorphicFormsOfType [Fintype ι] {𝔞 : Ideal Z}
    [∀ i, FiniteDimensional ℂ (classicalAutomorphicFormsOfType I (componentSubgroup Γ J (t i)) K
      h.restrictFst.one_le 𝔞 σ)] :
    Module.finrank ℂ (automorphicFormsOfType I Γ K h.one_le J 𝔞 σ) =
      ∑ i, Module.finrank ℂ (classicalAutomorphicFormsOfType I (componentSubgroup Γ J (t i)) K
        h.restrictFst.one_le 𝔞 σ) :=
  (classicalAutomorphicFormsOfTypeEquiv K σ hJ hJ' ht hΓ 𝔞).finrank_eq.trans
    (Module.finrank_pi_fintype ℂ)

/-! ### Finiteness -/

/-- **Finiteness for arithmetic groups implies finiteness for the adelic group.** If the finite
family `t` meets every double coset and, for each `t i`, the classical automorphic forms of ideal
`𝔞` and type `σ` for its arithmetic group make up a finite-dimensional space, then so do the
automorphic forms of level `J`, ideal `𝔞` and type `σ`. This direction needs neither polynomial
reduction nor an open level. -/
theorem finiteDimensional_automorphicFormsOfType {𝔞 : Ideal Z}
    (ht : ∀ d, ∃ i, ∃ γ ∈ Γ, ∃ u ∈ J, γ.2 * t i * u = d)
    [∀ i, FiniteDimensional ℂ (classicalAutomorphicFormsOfType I (componentSubgroup Γ J (t i)) K
      h.restrictFst.one_le 𝔞 σ)] :
    FiniteDimensional ℂ (automorphicFormsOfType I Γ K h.one_le J 𝔞 σ) := by
  let s (i : ι) : automorphicFormsOfType I Γ K h.one_le J 𝔞 σ →ₗ[ℂ]
      classicalAutomorphicFormsOfType I (componentSubgroup Γ J (t i)) K
        h.restrictFst.one_le 𝔞 σ :=
    (slice I G (t i)).toLinearMap.restrict fun _ hf ↦
      slice_mem_classicalAutomorphicFormsOfType hf (t i)
  refine FiniteDimensional.of_injective (LinearMap.pi s) fun f g hfg ↦ Subtype.ext ?_
  exact eq_of_forall_slice_eq ht (automorphicFormsOfType_le_leftInvariantLevel f.property)
    (automorphicFormsOfType_le_leftInvariantLevel g.property)
    fun i ↦ congrArg Subtype.val (congrFun hfg i)

include hJ hJ' hΓ in
/-- **Finiteness for the adelic group implies finiteness for arithmetic groups**, if polynomial
reduction holds at the open level `J` with finitely many representatives. The element `d` need not
be one of them. -/
theorem finiteDimensional_classicalAutomorphicFormsOfType {𝔞 : Ideal Z}
    [FiniteDimensional ℂ (automorphicFormsOfType I Γ K h.one_le J 𝔞 σ)] (d : D) :
    FiniteDimensional ℂ (classicalAutomorphicFormsOfType I (componentSubgroup Γ J d) K
      h.restrictFst.one_le 𝔞 σ) := by
  -- The family `t` may meet a double coset twice, so pass to a component system.
  have hs := isComponentSystem_out Γ J
  have hfin : Finite (Quotient (DoubleCoset.setoid
      (((MonoidHom.snd G D).comp Γ.subtype).range : Set D) J)) := by
    refine .of_surjective (fun i ↦ DoubleCoset.mk _ _ (t i)) fun q ↦ ?_
    induction q using Quotient.inductionOn with | _ d
    obtain ⟨i, γ, hγ, u, hu, rfl⟩ := hΓ.exists_mul_mul_eq d
    exact ⟨i, DoubleCoset.eq.mpr ⟨γ.2, ⟨⟨γ, hγ⟩, rfl⟩, u, hu, rfl⟩⟩
  have hfd := Module.Finite.pi_iff.mp <| Module.Finite.equiv <|
    classicalAutomorphicFormsOfTypeEquiv K σ hJ hJ' hs
      (hΓ.change_representatives fun i ↦ hs.exists_mul_mul_eq (t i)) 𝔞
  obtain ⟨q, γ, hγ, u, hu, rfl⟩ := hs.exists_mul_mul_eq d
  have := hfd q
  rw [componentSubgroup_mul_mul hγ _ hu, ← map_smoothLeftTranslate_classicalAutomorphicFormsOfType]
  infer_instance

include hJ hJ' hΓ in
/-- **Finiteness for the adelic space is finiteness for all the classical spaces.** Assume
polynomial reduction at the open level `J` with the finite family `t`. The automorphic forms of
level `J`, ideal `𝔞` and type `σ` make up a finite-dimensional space exactly when, for each `t i`,
the classical automorphic forms of ideal `𝔞` and type `σ` for its arithmetic group do. -/
theorem finiteDimensional_automorphicFormsOfType_iff {𝔞 : Ideal Z} :
    FiniteDimensional ℂ (automorphicFormsOfType I Γ K h.one_le J 𝔞 σ) ↔
      ∀ i, FiniteDimensional ℂ (classicalAutomorphicFormsOfType I (componentSubgroup Γ J (t i)) K
        h.restrictFst.one_le 𝔞 σ) :=
  ⟨fun _ i ↦ finiteDimensional_classicalAutomorphicFormsOfType hJ hJ' hΓ (t i),
    fun _ ↦ finiteDimensional_automorphicFormsOfType hΓ.exists_mul_mul_eq⟩

end TauCeti.adelicSmoothFunctions
