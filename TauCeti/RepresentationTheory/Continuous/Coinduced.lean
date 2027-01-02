/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.Topology.Algebra.Group.Quotient.Section
import TauCeti.Topology.ContinuousMap.Precomp

/-!
# Maps into and out of coinduced representations, and invariants of coinduced representations

For a continuous representation `π` of `G` on `V`, Mathlib's coinduced representation
`π.coind₁` acts on `C(G, V)` by `(g • f) x = π g (f (g⁻¹ * x))`, so an invariant `f` satisfies
`π g (f x) = f (g * x)`. Evaluation at a point does not carry invariants of `π.coind₁` to
invariants of `π`, but a sum of evaluations over a transversal of a finite-index subgroup `U` does,
as soon as `f` is invariant under right translation by `U`: left multiplication by `g` permutes the
cosets of `U`, and right translation by `U` absorbs the change of representatives.

When the action map `G × V → V` is jointly continuous, Mathlib's `coindEquivCoind₁` identifies
both `π.coind₁` and the coinduction of the trivial representation on `V` with coinduction from the
trivial group. Composing the two gives the untwisting `F ↦ (x ↦ π x⁻¹ (F x))`, which turns the
action `F ↦ (x ↦ π g (F (g⁻¹ x)))` of `π.coind₁` into left translation.

For a normal subgroup `Z` whose quotient map is proper, for instance when `G` is compact and `Z`
closed, the functions in `C(G, V)` invariant under left translation by `Z` are the continuous
functions on `G ⧸ Z`. Combined with the untwisting, this gives the projection formula
`(π.coind₁)^Z ≅ C(G ⧸ Z, V)`: the untwisting is an equivalence of representations of `G ⧸ Z` from
the `Z`-invariant functions of `π.coind₁`, with their diagonal action, to the functions on `G ⧸ Z`
with left translation.

An intertwining map `f` into `σ.coind₁` is determined by its values at `1`, since equivariance
gives `f v x = σ x (f (π x⁻¹ v) 1)`. Conversely a linear map `φ : V → W`, not assumed equivariant,
spreads to the intertwining map `v ↦ (x ↦ σ x (φ (π x⁻¹ v)))` into `σ.coind₁` whose value at `1`
is `φ`, as soon as this formula is jointly continuous in `v` and `x`. This is Frobenius reciprocity
for `coind₁`, which up to the twist of the action is coinduction from the trivial subgroup; the
continuity hypothesis is why it is stated as a lift rather than as an adjunction on all of `TopRep`.
For locally constant coinduction from a subgroup of a compact group, on smooth discrete
representations, the adjunction itself is `TauCeti.smoothDiscreteResCoindAdjunction`.

For a continuous group homomorphism `φ : J →ₜ* H` and a continuous `J`-representation `π` on
`V`, Mathlib defines the coinduced representation `π.coind φ` on `π.coindV φ ≤ C(H, V)`, the
submodule of continuous functions `f : H → V` satisfying `f (φ j * h) = π j (f h)`, with `H`
acting by right translation `(h • f) x = f (x * h)`. This file also provides the
`ContRepresentation` API for `π.coind φ`: evaluation at `1` (`ContRepresentation.coindEvalOne`),
postcomposition (`ContRepresentation.coindMap`), sections (`ContRepresentation.coindSection`) and
surjectivity of `coindEvalOne` from a continuous equivariant map or quotient section, and the
equivalence `ContRepresentation.coindIdEquiv` when `φ = id`. This `π.coind φ` API is adapted from
the closed Tau Ceti PR #50128 by chrisflav.

## Main definitions

* `ContRepresentation.coind₁EquivTrivial`: if the action map is jointly continuous, the untwisting
  `F ↦ (x ↦ π x⁻¹ (F x))` is an equivalence of `π.coind₁` with the coinduction of the trivial
  representation on `V`.
* `ContRepresentation.continuousMapQuotientEquiv`: the `Z`-invariant functions in `C(G, V)` are
  `C(G ⧸ Z, V)`, as representations of `G ⧸ Z`.
* `ContRepresentation.invariantsCoind₁EquivQuotient`: the projection formula, identifying the
  `Z`-invariant functions of `π.coind₁` with `C(G ⧸ Z, V)` as representations of `G ⧸ Z`.
* `ContRepresentation.coind₁Lift`: the intertwining map into `σ.coind₁` spread from a linear map.
* `ContRepresentation.coindEvalOne`: evaluation at `1 : H` as a continuous `J`-intertwining map
  `(π.coind φ).restrict φ →ⁱL π`.
* `ContRepresentation.coindMap`: postcomposition along a `J`-intertwining map.
* `ContRepresentation.coindSection`: the continuous linear map `v ↦ (h ↦ π (w h) v)` into
  `π.coindV φ` attached to a continuous `J`-equivariant map `w : C(H, J)` when `π` is jointly
  continuous. It is a right inverse to `coindEvalOne` when `w 1 = 1`.
* `ContRepresentation.coindIdEquiv`: equivalence `(π.coind id).Equiv π` when `π` is jointly
  continuous.

## Main results

* `ContRepresentation.mem_coindV_trivial_iff`: the coinduction of the trivial representation along
  `φ : J →ₜ* H` consists of the functions on `H` invariant under left translation by the image of
  `φ`. `ContRepresentation.mem_coindV_trivial_subgroupSubtype_iff` is the case of a subgroup.
* `ContRepresentation.mem_invariants_restrict_coind₁_trivial_iff`: a function on `G` is invariant
  under left translation by `Z` exactly when it factors through `G ⧸ Z`.
* `ContRepresentation.coind₁Lift_apply_one`: the lift of `φ` evaluates at `1` to `φ`.
* `ContIntertwiningMap.coind₁_ext`: intertwining maps into `σ.coind₁` agreeing at `1` are equal.
* `ContRepresentation.sum_apply_out_mem_invariants`: summing an invariant element of the coinduced
  representation `C(G, V)` over a transversal of a finite-index subgroup stabilizing it under right
  translation gives an invariant element of `V`.
* `ContRepresentation.coindEvalOne_surjective_of_equivariant_map` and
  `ContRepresentation.coindEvalOne_surjective_of_quotientSection`: surjectivity of evaluation at
  `1` from an equivariant map or a quotient section.
* `ContRepresentation.coindEvalOne_id_bijective`: along the identity, evaluation at `1` is
  bijective when the action map is jointly continuous.

## References

* G. Dospinescu, V. Paškūnas and B. Schraen, *Infinitesimal characters in arithmetic families*,
  arXiv:2012.01041 (2020), §7, proofs of Corollaries 7.7–7.8, for the projection formula.
-/

public section

namespace ContRepresentation

section Basic

variable {R J H V W U : Type*}
  [Ring R] [TopologicalSpace R]
  [Group J] [TopologicalSpace J]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul R V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul R W]
  [AddCommGroup U] [Module R U] [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul R U]

/-- Evaluation at `1 : H` as a continuous `J`-intertwining map from the restriction along
`φ : J →ₜ* H` of the coinduced representation `π.coind φ` to `π`. -/
def coindEvalOne (φ : J →ₜ* H) (π : ContRepresentation R J V) :
    (π.coind φ).restrict (φ : J →* H) →ⁱL π where
  toContinuousLinearMap :=
    { toFun f := f.val 1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := (continuous_eval_const 1).comp continuous_subtypeVal }
  isIntertwining' j := by
    ext f
    simpa [one_mul, mul_one] using f.property j 1

/-- Evaluation at `1` sends `f ∈ π.coindV φ` to `f.val 1`. -/
@[simp]
theorem coindEvalOne_apply (φ : J →ₜ* H) (π : ContRepresentation R J V) (f : π.coindV φ) :
    coindEvalOne φ π f = f.val 1 :=
  (rfl)

/-- Postcomposition along a continuous `J`-intertwining map `f : π₁ →ⁱL π₂` induces a
continuous `H`-intertwining map `π₁.coind φ →ⁱL π₂.coind φ`. -/
def coindMap (φ : J →ₜ* H)
    {π₁ : ContRepresentation R J V} {π₂ : ContRepresentation R J W}
    (f : π₁ →ⁱL π₂) : π₁.coind φ →ⁱL π₂.coind φ where
  toFun g := ⟨f.toContinuousMap.comp g.val, fun j h ↦ by simp [g.property j h, f.isIntertwining]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  cont := ((ContinuousMap.continuous_postcomp f.toContinuousMap).comp
    continuous_subtypeVal).subtype_mk _
  isIntertwining' _ := by ext; simp

/-- Postcomposition on coinduced modules acts pointwise on the underlying continuous functions. -/
@[simp]
theorem coindMap_apply_val_apply (φ : J →ₜ* H)
    {π₁ : ContRepresentation R J V} {π₂ : ContRepresentation R J W}
    (f : π₁ →ⁱL π₂) (g : π₁.coindV φ) (h : H) :
    (coindMap φ f g).val h = f (g.val h) :=
  (rfl)

/-- Postcomposition along the identity intertwining map is the identity. -/
@[simp]
theorem coindMap_id (φ : J →ₜ* H) (π : ContRepresentation R J V) :
    coindMap φ (ContIntertwiningMap.id (π₁ := π)) = ContIntertwiningMap.id := by
  ext g h
  simp [ContIntertwiningMap.id_apply]

/-- Postcomposition preserves composition of continuous intertwining maps. -/
theorem coindMap_comp (φ : J →ₜ* H) {π₁ : ContRepresentation R J V}
    {π₂ : ContRepresentation R J W} {π₃ : ContRepresentation R J U}
    (f : π₂ →ⁱL π₃) (g : π₁ →ⁱL π₂) :
    coindMap φ (f.comp g) = (coindMap φ f).comp (coindMap φ g) := by
  ext x h
  simp

/-- Naturality of `coindEvalOne` with respect to maps on the coefficient representation. -/
theorem comp_coindEvalOne (φ : J →ₜ* H) {π₁ : ContRepresentation R J V}
    {π₂ : ContRepresentation R J W} (f : π₁ →ⁱL π₂) :
    f.comp (coindEvalOne φ π₁) =
      (coindEvalOne φ π₂).comp ((coindMap φ f).restrict (φ : J →* H)) := by
  ext x
  simp

end Basic

/-- The coinduction of the trivial representation on `V` along `φ : J →ₜ* H` consists of the
continuous functions `f : H → V` that are invariant under left translation by each `φ j`. -/
theorem mem_coindV_trivial_iff {R J H V : Type*} [Ring R] [TopologicalSpace R]
    [Group J] [TopologicalSpace J] [Group H] [TopologicalSpace H] [AddCommGroup V] [Module R V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul R V] (φ : J →ₜ* H)
    (f : C(H, V)) :
    f ∈ (trivial R J V).coindV φ ↔ ∀ (j : J) (h : H), f (φ j * h) = f h := by
  simp only [mem_coindV, trivial_apply]

/-- The coinduction to `H` of the trivial representation on `V` of a subgroup `S` of `H` consists of
the continuous functions `f : H → V` that are invariant under left translation by `S`. -/
theorem mem_coindV_trivial_subgroupSubtype_iff {R H V : Type*} [Ring R] [TopologicalSpace R]
    [Group H] [TopologicalSpace H] [AddCommGroup V] [Module R V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul R V] (S : Subgroup H) (f : C(H, V)) :
    f ∈ (trivial R S V).coindV (TauCeti.ContinuousMonoidHom.subgroupSubtype S) ↔
      ∀ (s : S) (h : H), f ((s : H) * h) = f h := by
  simp only [mem_coindV_trivial_iff, TauCeti.ContinuousMonoidHom.subgroupSubtype_apply]

section SectionAndEquiv

variable {R J H V : Type*}
  [Ring R] [TopologicalSpace R]
  [Group J] [TopologicalSpace J]
  [Group H] [TopologicalSpace H]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul R V]

/-- Given a jointly continuous `J`-action on `V` and a continuous `J`-equivariant map `w : C(H, J)`
with `w (φ j * h) = j * w h`, sending `v : V` to `h ↦ π (w h) v` defines a continuous `R`-linear
map into `π.coindV φ`. When `w 1 = 1`, this is a right inverse to `coindEvalOne`. -/
def coindSection (φ : J →ₜ* H) (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) :
    V →L[R] π.coindV φ where
  toFun v :=
    ⟨⟨fun h ↦ π (w h) v,
        hπ.comp (w.continuous.prodMk continuous_const)⟩,
      fun j h ↦ by simp [hw j h]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  cont := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact hπ.comp ((w.continuous.comp continuous_snd).prodMk continuous_fst)

/-- Pointwise evaluation of `coindSection`. -/
@[simp]
theorem coindSection_apply_val_apply (φ : J →ₜ* H) (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) (v : V) (h : H) :
    (coindSection φ π hπ w hw v).val h = π (w h) v :=
  (rfl)

variable [IsTopologicalGroup H]

/-- If `w 1 = 1`, then `coindSection` is a right inverse to `coindEvalOne`. -/
theorem coindEvalOne_comp_coindSection (φ : J →ₜ* H) (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) (hw1 : w 1 = 1) :
    (coindEvalOne φ π).toContinuousLinearMap.comp (coindSection φ π hπ w hw) =
      ContinuousLinearMap.id R V := by
  ext v
  simp [ContIntertwiningMap.toContinuousLinearMap_apply, hw1]

/-- For a continuous homomorphism `φ : J →ₜ* H` admitting a continuous `J`-equivariant map
`w : C(H, J)` and a jointly continuous `J`-representation `π`, evaluation at `1` is surjective. -/
theorem coindEvalOne_surjective_of_equivariant_map (φ : J →ₜ* H) (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) :
    Function.Surjective (coindEvalOne φ π) := fun v ↦
  ⟨coindSection φ π hπ w hw (π (w 1)⁻¹ v), by simp⟩

/-- For a subgroup `J ≤ H` whose quotient `H → H ⧸ J` admits a continuous section and a
jointly continuous `J`-representation `π`, evaluation at `1` is surjective. -/
theorem coindEvalOne_surjective_of_quotientSection (J : Subgroup H)
    (π : ContRepresentation R J V) (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x) :
    Function.Surjective
      (coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) π) := by
  obtain ⟨w, -, hw, -, -, hwm, -, -⟩ :=
    J.exists_continuous_rightCosetFactorization_of_section s hs hsec
  exact coindEvalOne_surjective_of_equivariant_map
    (TauCeti.ContinuousMonoidHom.subgroupSubtype J) π hπ ⟨w, hw⟩ hwm

variable [IsTopologicalGroup J]

/-- For `φ = id` on `J` and a jointly continuous `J`-action on `V`, evaluation at `1` is an
equivalence `(π.coind (ContinuousMonoidHom.id J)).Equiv π`, with inverse
`v ↦ (j ↦ π j v)`. -/
def coindIdEquiv (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) :
    (π.coind (ContinuousMonoidHom.id J)).Equiv π :=
  let hw : ∀ j h : J,
      ContinuousMap.id J (ContinuousMonoidHom.id J j * h) = j * ContinuousMap.id J h :=
    fun _ _ ↦ rfl
  { toContinuousLinearMap := (coindEvalOne (ContinuousMonoidHom.id J) π).toContinuousLinearMap
    invFun := coindSection (ContinuousMonoidHom.id J) π hπ (ContinuousMap.id J) hw
    left_inv f := Subtype.ext <| ContinuousMap.ext fun j ↦ by
      have h : π j (f.val 1) = f.val j := by simpa [mul_one] using (f.property j 1).symm
      exact (congrArg (π j) (coindEvalOne_apply _ π f)).trans h
    continuous_toFun := (coindEvalOne (ContinuousMonoidHom.id J) π).toContinuousLinearMap.continuous
    right_inv v :=
      DFunLike.congr_fun
        (coindEvalOne_comp_coindSection (ContinuousMonoidHom.id J) π hπ (ContinuousMap.id J)
          hw rfl) v
    continuous_invFun :=
      (coindSection (ContinuousMonoidHom.id J) π hπ (ContinuousMap.id J) hw).continuous
    isIntertwining' := (coindEvalOne (ContinuousMonoidHom.id J) π).isIntertwining' }

/-- The forward map of `coindIdEquiv` is evaluation at `1`. -/
@[simp]
theorem coindIdEquiv_apply (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) (f : π.coindV (ContinuousMonoidHom.id J)) :
    coindIdEquiv π hπ f = f.val 1 :=
  (rfl)

/-- The inverse of `coindIdEquiv` sends `v` to the orbit map `j ↦ π j v`. -/
@[simp]
theorem coindIdEquiv_symm_apply_val_apply (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) (v : V) (j : J) :
    ((coindIdEquiv π hπ).symm v).val j = π j v :=
  (rfl)

/-- The intertwining map underlying `coindIdEquiv` is `coindEvalOne`. -/
@[simp]
theorem coindIdEquiv_toContIntertwiningMap (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) :
    (coindIdEquiv π hπ).toContIntertwiningMap =
      coindEvalOne (ContinuousMonoidHom.id J) π := by
  -- `coindIdEquiv` is built from `(coindEvalOne _ π).toContinuousLinearMap`, so both sides send
  -- `f` to `f.val 1` by definition.
  ext f
  rfl

/-- If the action map of `π` is jointly continuous, evaluation at `1` on the coinduction of `π`
along the identity is bijective. -/
theorem coindEvalOne_id_bijective (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) :
    Function.Bijective (coindEvalOne (ContinuousMonoidHom.id J) π) :=
  (coindIdEquiv π hπ).toContinuousLinearEquiv.bijective

end SectionAndEquiv

variable {R G V : Type*} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul R V]

/-- **Coset sums of coinduced invariants are invariant.** Let `f : C(G, V)` be invariant for the
coinduced representation `π.coind₁` and invariant under right translation by a finite-index
subgroup `U`. Then the sum of `f` over the transversal of `U` given by `Quotient.out` is invariant
for `π`. -/
theorem sum_apply_out_mem_invariants {π : ContRepresentation R G V} {f : C(G, V)}
    (hf : f ∈ π.coind₁.invariants) {U : Subgroup G} [Fintype (G ⧸ U)]
    (hU : U ≤ TauCeti.rightTranslationStabilizer f) :
    ∑ q : G ⧸ U, f q.out ∈ π.invariants := by
  intro g
  rw [map_sum]
  refine Fintype.sum_bijective (g • ·) (MulAction.bijective g) _ _ fun q => ?_
  -- invariance of `f` for `π.coind₁` moves `π g` inside: `π g (f y) = f (g * y)`
  have hπ : π g (f q.out) = f (g * q.out) := by
    simpa only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel_left]
      using DFunLike.congr_fun (hf g) (g * q.out)
  -- `f` is right `U`-invariant, so it takes the same value at `g * q.out` and at `(g • q).out`
  rw [hπ]
  exact (QuotientGroup.apply_out_smul (f := fun y ↦ f y)
    (fun y _ hu ↦ TauCeti.mem_rightTranslationStabilizer.mp (hU hu) y) g q).symm

/-- **Untwisting the coinduction.** If the action map `G × V → V` of `π` is jointly continuous,
twisting by `π` itself, `F ↦ (x ↦ π x⁻¹ (F x))`, is an equivalence of `π.coind₁`, on which `g`
acts by `F ↦ (x ↦ π g (F (g⁻¹ x)))`, with the coinduction of the trivial representation, on which
`g` acts by left translation. -/
def coind₁EquivTrivial (π : ContRepresentation R G V)
    (hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2) :
    π.coind₁.Equiv (trivial R G V).coind₁ :=
  (coindEquivCoind₁ π hπ).symm.trans (coindEquivCoind₁ (trivial R G V) (by simpa using
    continuous_snd))

variable {π : ContRepresentation R G V} {hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2}

/-- The untwisting evaluates to `π x⁻¹ (F x)` at `x`. -/
@[simp]
theorem coind₁EquivTrivial_apply_apply (F : C(G, V)) (x : G) :
    π.coind₁EquivTrivial hπ F x = π x⁻¹ (F x) := by
  rw [coind₁EquivTrivial, Equiv.trans_apply]
  simp [coindLEquivCoind₁, coindEquivCoind₁, ← ContinuousLinearEquiv.coe_symm_toLinearEquiv]

/-- The inverse of the untwisting evaluates to `π x (F x)` at `x`. -/
@[simp]
theorem coind₁EquivTrivial_symm_apply_apply (F : C(G, V)) (x : G) :
    (π.coind₁EquivTrivial hπ).symm F x = π x (F x) := by
  have h := congr($((π.coind₁EquivTrivial hπ).apply_symm_apply F) x)
  rw [coind₁EquivTrivial_apply_apply] at h
  rw [← h, apply_inv_apply]

section Quotient

variable {Z : Subgroup G} [Z.Normal]

/-- A function pulled back from `G ⧸ Z` is invariant under left translation by `Z`. -/
theorem comp_mk_mem_invariants_restrict_coind₁_trivial (f : C(G ⧸ Z, V)) :
    f.comp ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩ ∈
      ((trivial R G V).coind₁.restrict Z.subtype).invariants := by
  refine mem_invariants_restrict.mpr fun z hz ↦ ContinuousMap.ext fun x ↦ ?_
  simp [(QuotientGroup.eq_one_iff z).mpr hz]

/-- A function is invariant under left translation by `Z` exactly when it factors through
`G ⧸ Z`. -/
theorem mem_invariants_restrict_coind₁_trivial_iff {F : C(G, V)} :
    F ∈ ((trivial R G V).coind₁.restrict Z.subtype).invariants ↔
      Function.FactorsThrough F (QuotientGroup.mk : G → G ⧸ Z) := by
  refine ⟨fun hF a b hab ↦ ?_, fun hF ↦ mem_invariants_restrict.mpr fun z hz ↦
    ContinuousMap.ext fun x ↦ ?_⟩
  · -- `Z` is normal, so `a` and `b` in the same coset of `Z` differ on the left by `a * b⁻¹ ∈ Z`,
    -- and translating by it carries `b` to `a`
    have hz : a * b⁻¹ ∈ Z := (QuotientGroup.eq_one_iff _).mp (by simp [hab])
    simpa using congr($(mem_invariants_restrict.mp hF _ hz) a).symm
  · simpa using hF (by simp [(QuotientGroup.eq_one_iff z).mpr hz])

/-- A function invariant under left translation by `Z` factors through `G ⧸ Z`. -/
theorem factorsThrough_mk_of_mem_invariants_restrict_coind₁_trivial {F : C(G, V)}
    (hF : F ∈ ((trivial R G V).coind₁.restrict Z.subtype).invariants) :
    Function.FactorsThrough F (QuotientGroup.mk : G → G ⧸ Z) :=
  mem_invariants_restrict_coind₁_trivial_iff.mp hF

variable (R) in
/-- The functions invariant under left translation by a normal subgroup `Z` are the continuous
functions on `G ⧸ Z`, when the quotient map is proper, for instance when `G` is compact and `Z`
is closed. The equivalence is precomposition with the quotient map; it intertwines left
translation on `G ⧸ Z` with the action of `G ⧸ Z` on the `Z`-invariants of the trivial
coinduction, which is left translation. -/
noncomputable def continuousMapQuotientEquiv (hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)) :
    (trivial R (G ⧸ Z) V).coind₁.Equiv (quotientToInvariants (trivial R G V).coind₁ Z) :=
  let q : C(G, G ⧸ Z) := ⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩
  have hsurj : Function.Surjective q := QuotientGroup.mk_surjective
  .mk
    { toFun f := ⟨f.comp q, comp_mk_mem_invariants_restrict_coind₁_trivial f⟩
      invFun F := (ContinuousMap.homeomorphFactorsThrough q hq hsurj).symm
        ⟨F, factorsThrough_mk_of_mem_invariants_restrict_coind₁_trivial F.property⟩
      map_add' f g := rfl
      map_smul' r f := rfl
      left_inv f := by
        apply ContinuousMap.ext fun y ↦ ?_
        obtain ⟨x, rfl⟩ := hsurj y
        exact ContinuousMap.homeomorphFactorsThrough_symm_apply_comp q hq hsurj _ x
      right_inv F := by
        ext x
        exact ContinuousMap.homeomorphFactorsThrough_symm_apply_comp q hq hsurj _ x
      continuous_toFun := continuous_induced_rng.2 (ContinuousMap.continuous_precomp q)
      continuous_invFun := (ContinuousMap.homeomorphFactorsThrough q hq hsurj).symm.continuous.comp
        (continuous_induced_rng.2 continuous_subtypeVal) }
    fun g ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      ext f x
      simp [q]

variable {hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)}

/-- The function on `G` attached to a function on `G ⧸ Z` is its composite with the quotient
map. -/
@[simp]
theorem coe_continuousMapQuotientEquiv_apply (f : C(G ⧸ Z, V)) (x : G) :
    ((continuousMapQuotientEquiv R hq f : C(G, V)) : G → V) x = f x :=
  (rfl)

/-- The function on `G ⧸ Z` attached to a `Z`-invariant function on `G` takes its values. -/
@[simp]
theorem continuousMapQuotientEquiv_symm_apply_mk
    (F : ((trivial R G V).coind₁.restrict Z.subtype).invariants) (x : G) :
    (continuousMapQuotientEquiv R hq).symm F (x : G ⧸ Z) = (F : C(G, V)) x := by
  have h := congrArg
    (fun F' : ((trivial R G V).coind₁.restrict Z.subtype).invariants ↦ (F' : C(G, V)) x)
    ((continuousMapQuotientEquiv R hq).apply_symm_apply F)
  rwa [coe_continuousMapQuotientEquiv_apply] at h

variable (π) in
/-- **The projection formula.** Let `Z` be a normal subgroup of `G` with proper quotient map,
and let the action map of `π` be jointly continuous. Untwisting by `π` identifies the `Z`-invariant
functions of `π.coind₁`, with the diagonal action of `G ⧸ Z`, with `C(G ⧸ Z, V)` with left
translation: `F` goes to the function `x ↦ π x⁻¹ (F x)` on `G ⧸ Z`. When `Z` acts on `V` by
scalars, these `Z`-invariants are the space `C_δ(G, V)` with the diagonal action of `π.coind₁`
(`ContRepresentation.weightSpaceCoind₁EquivQuotient`). -/
noncomputable def invariantsCoind₁EquivQuotient (hπ : Continuous fun gv : G × V ↦ π gv.1 gv.2)
    (hq : IsProperMap (QuotientGroup.mk : G → G ⧸ Z)) :
    (quotientToInvariants π.coind₁ Z).Equiv (trivial R (G ⧸ Z) V).coind₁ :=
  .mk (((π.coind₁EquivTrivial hπ).toContinuousLinearEquiv.ofSubmodules _ _
      ((π.coind₁EquivTrivial hπ).map_invariants_restrict Z.subtype)).trans
    (continuousMapQuotientEquiv R hq).symm.toContinuousLinearEquiv) fun g ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    ext F y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    simp [Equiv.toContinuousLinearEquiv_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]

/-- The projection formula sends `F` to the function `x ↦ π x⁻¹ (F x)` on `G ⧸ Z`. -/
@[simp]
theorem invariantsCoind₁EquivQuotient_apply_mk (F : (π.coind₁.restrict Z.subtype).invariants)
    (x : G) :
    π.invariantsCoind₁EquivQuotient hπ hq F (x : G ⧸ Z) = π x⁻¹ ((F : C(G, V)) x) := by
  simp [invariantsCoind₁EquivQuotient, ContinuousLinearEquiv.trans_apply,
    Equiv.toContinuousLinearEquiv_apply]

/-- The inverse of the projection formula sends a function `f` on `G ⧸ Z` to the `Z`-invariant
function `x ↦ π x (f x)` of `π.coind₁`. -/
@[simp]
theorem coe_invariantsCoind₁EquivQuotient_symm_apply (f : C(G ⧸ Z, V)) (x : G) :
    ((π.invariantsCoind₁EquivQuotient hπ hq).symm f : C(G, V)) x = π x (f x) := by
  have h := congr($((π.invariantsCoind₁EquivQuotient hπ hq).apply_symm_apply f) (x : G ⧸ Z))
  rw [invariantsCoind₁EquivQuotient_apply_mk] at h
  rw [← h, apply_inv_apply]

end Quotient

end ContRepresentation

section Lift

variable {R G V W : Type*} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [AddCommGroup W] [Module R W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul R W]
  {π : ContRepresentation R G V} {σ : ContRepresentation R G W}

namespace ContRepresentation

/-- **Frobenius reciprocity for `coind₁`, the lift.** A linear map `φ : V → W`, not assumed to be
equivariant, spreads to the intertwining map `v ↦ (x ↦ σ x (φ (π x⁻¹ v)))` from `π` into the
coinduced representation `σ.coind₁`. The hypothesis is that this formula is jointly continuous in
`v` and `x`. The lift evaluates at `1` to `φ` (`ContRepresentation.coind₁Lift_apply_one`), and an
intertwining map into `σ.coind₁` is determined by its values at `1`
(`ContIntertwiningMap.coind₁_ext`). -/
def coind₁Lift (φ : V →ₗ[R] W) (hφ : Continuous fun p : V × G ↦ σ p.2 (φ (π p.2⁻¹ p.1))) :
    π →ⁱL σ.coind₁ where
  toFun := (ContinuousMap.mk _ hφ).curry
  map_add' v w := by ext x; simp
  map_smul' r v := by ext x; simp
  cont := (ContinuousMap.mk _ hφ).curry.continuous
  isIntertwining' g := by
    ext v x
    simp [← mul_apply_eq_comp, ← map_mul]

/-- The lift of `φ` to the coinduced representation, at a point. -/
@[simp]
theorem coind₁Lift_apply_apply (φ : V →ₗ[R] W)
    (hφ : Continuous fun p : V × G ↦ σ p.2 (φ (π p.2⁻¹ p.1))) (v : V) (x : G) :
    coind₁Lift φ hφ v x = σ x (φ (π x⁻¹ v)) :=
  (rfl)

/-- The lift of `φ` to the coinduced representation evaluates at `1` to `φ`. -/
theorem coind₁Lift_apply_one (φ : V →ₗ[R] W)
    (hφ : Continuous fun p : V × G ↦ σ p.2 (φ (π p.2⁻¹ p.1))) (v : V) :
    coind₁Lift φ hφ v 1 = φ v := by
  simp

end ContRepresentation

namespace ContIntertwiningMap

open ContRepresentation

/-- An intertwining map into a coinduced representation is recovered from its values at `1`:
`f v x = σ x (f (π x⁻¹ v) 1)`. -/
theorem coind₁_apply_apply (f : π →ⁱL σ.coind₁) (v : V) (x : G) :
    f v x = σ x (f (π x⁻¹ v) 1) := by
  rw [f.isIntertwining, ContRepresentation.coind₁_apply_apply, inv_inv, mul_one,
    ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- **Frobenius reciprocity for `coind₁`, uniqueness.** Two intertwining maps into a coinduced
representation that agree after evaluation at `1` are equal. -/
theorem coind₁_ext {f g : π →ⁱL σ.coind₁} (h : ∀ v, f v 1 = g v 1) : f = g := by
  ext v x
  rw [toContinuousLinearMap_apply, toContinuousLinearMap_apply, coind₁_apply_apply,
    coind₁_apply_apply g, h]

end ContIntertwiningMap

end Lift
