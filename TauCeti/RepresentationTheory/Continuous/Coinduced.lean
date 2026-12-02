/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.Group.LocallyConstant
public import TauCeti.Topology.Algebra.Group.Quotient.Section

/-!
# Maps into and out of coinduced representations, and coset sums of coinduced invariants

For a continuous representation `π` of `G` on `V`, Mathlib's coinduced representation
`π.coind₁` acts on `C(G, V)` by `(g • f) x = π g (f (g⁻¹ * x))`, so an invariant `f` satisfies
`π g (f x) = f (g * x)`. Evaluation at a point does not carry invariants of `π.coind₁` to
invariants of `π`, but a sum of evaluations over a transversal of a finite-index subgroup `U` does,
as soon as `f` is invariant under right translation by `U`: left multiplication by `g` permutes the
cosets of `U`, and right translation by `U` absorbs the change of representatives.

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
surjectivity of `coindEvalOne` from a continuous equivariant section or quotient section, and the
equivalence `ContRepresentation.coindEvalOneEquiv` when `φ = id`.

## Main definitions

* `ContRepresentation.coind₁Lift`: the intertwining map into `σ.coind₁` spread from a linear map.
* `ContRepresentation.coindEvalOne`: evaluation at `1 : H` as a continuous `J`-intertwining map
  `(π.coind φ).restrict φ →ⁱL π`.
* `ContRepresentation.coindMap`: postcomposition along a `J`-intertwining map.
* `ContRepresentation.coindSection`: the continuous linear right inverse to `coindEvalOne`
  constructed from a continuous `J`-equivariant map `w : C(H, J)` when `π` is jointly continuous.
* `ContRepresentation.coindEvalOneEquiv`: equivalence `(π.coind id).Equiv π` when `π` is jointly
  continuous.

## Main results

* `ContRepresentation.coind₁Lift_apply_one`: the lift of `φ` evaluates at `1` to `φ`.
* `ContIntertwiningMap.coind₁_ext`: intertwining maps into `σ.coind₁` agreeing at `1` are equal.
* `ContRepresentation.sum_apply_out_mem_invariants`: summing an invariant element of the coinduced
  representation `C(G, V)` over a transversal of a finite-index subgroup stabilizing it under right
  translation gives an invariant element of `V`.
* `ContRepresentation.coindEvalOne_surjective_of_section` and
  `ContRepresentation.coindEvalOne_surjective_of_quotientSection`: surjectivity of evaluation at
  `1` from an equivariant section or a quotient section.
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
  toContinuousLinearMap :=
    { toFun g := ⟨(f : ContinuousMap V W).comp g.val, fun j h ↦ by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, g.property j h,
          f.isIntertwining]⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      cont := ((ContinuousMap.continuous_postcomp (f : ContinuousMap V W)).comp
        continuous_subtypeVal).subtype_mk _ }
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
  rfl

/-- Postcomposition preserves composition of continuous intertwining maps. -/
theorem coindMap_comp (φ : J →ₜ* H) {π₁ : ContRepresentation R J V}
    {π₂ : ContRepresentation R J W} {π₃ : ContRepresentation R J U}
    (f : π₂ →ⁱL π₃) (g : π₁ →ⁱL π₂) :
    coindMap φ (f.comp g) = (coindMap φ f).comp (coindMap φ g) := by
  ext x h
  rfl

/-- Naturality of `coindEvalOne` with respect to maps on the coefficient representation. -/
theorem comp_coindEvalOne (φ : J →ₜ* H) {π₁ : ContRepresentation R J V}
    {π₂ : ContRepresentation R J W} (f : π₁ →ⁱL π₂) :
    f.comp (coindEvalOne φ π₁) =
      (coindEvalOne φ π₂).comp ((coindMap φ f).restrict (φ : J →* H)) := by
  ext x
  rfl

end Basic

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
        hπ.comp ((w.continuous.comp continuous_id).prodMk continuous_const)⟩,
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

/-- For a continuous homomorphism `φ : J →ₜ* H` admitting a normalized continuous
`J`-equivariant map `w : C(H, J)` and a jointly continuous `J`-representation `π`, evaluation at
`1` is surjective. -/
theorem coindEvalOne_surjective_of_section (φ : J →ₜ* H) (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (w : C(H, J)) (hw : ∀ (j : J) (h : H), w (φ j * h) = j * w h) (hw1 : w 1 = 1) :
    Function.Surjective (coindEvalOne φ π) := fun v ↦
  ⟨coindSection φ π hπ w hw v, by simp [hw1]⟩

/-- For a subgroup `J ≤ H` whose quotient `H → H ⧸ J` admits a continuous section and a
jointly continuous `J`-representation `π`, evaluation at `1` is surjective. -/
theorem coindEvalOne_surjective_of_quotientSection (J : Subgroup H)
    (π : ContRepresentation R J V) (hπ : Continuous fun p : J × V ↦ π p.1 p.2)
    (s : H ⧸ J → H) (hs : Continuous s)
    (hsec : ∀ x : H ⧸ J, (QuotientGroup.mk (s x) : H ⧸ J) = x) :
    Function.Surjective
      (coindEvalOne (TauCeti.ContinuousMonoidHom.subgroupSubtype J) π) := by
  obtain ⟨w, -, hw, -, -, hwm, -, hw1⟩ :=
    J.exists_continuous_rightCosetFactorization_of_section s hs hsec
  exact coindEvalOne_surjective_of_section (TauCeti.ContinuousMonoidHom.subgroupSubtype J) π hπ
    ⟨w, hw⟩ hwm hw1

variable [IsTopologicalGroup J]

/-- For `φ = id` on `J` and a jointly continuous `J`-action on `V`, evaluation at `1` is an
equivalence `(π.coind (ContinuousMonoidHom.id J)).Equiv π`, with inverse
`v ↦ (j ↦ π j v)`. -/
def coindEvalOneEquiv (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) :
    (π.coind (ContinuousMonoidHom.id J)).Equiv π :=
  let hw : ∀ j h : J,
      ContinuousMap.id J (ContinuousMonoidHom.id J j * h) = j * ContinuousMap.id J h :=
    fun _ _ ↦ rfl
  { toContinuousLinearMap := (coindEvalOne (ContinuousMonoidHom.id J) π).toContinuousLinearMap
    invFun := coindSection (ContinuousMonoidHom.id J) π hπ (ContinuousMap.id J) hw
    left_inv f := Subtype.ext <| ContinuousMap.ext fun j ↦ by
      simpa [ContIntertwiningMap.toContinuousLinearMap_apply, mul_one] using (f.property j 1).symm
    right_inv v :=
      DFunLike.congr_fun
        (coindEvalOne_comp_coindSection (ContinuousMonoidHom.id J) π hπ (ContinuousMap.id J)
          hw rfl) v
    continuous_invFun :=
      (coindSection (ContinuousMonoidHom.id J) π hπ (ContinuousMap.id J) hw).continuous
    isIntertwining' := (coindEvalOne (ContinuousMonoidHom.id J) π).isIntertwining' }

/-- The forward map of `coindEvalOneEquiv` is evaluation at `1`. -/
@[simp]
theorem coindEvalOneEquiv_apply (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) (f : π.coindV (ContinuousMonoidHom.id J)) :
    coindEvalOneEquiv π hπ f = f.val 1 :=
  (rfl)

/-- The inverse of `coindEvalOneEquiv` sends `v` to the orbit map `j ↦ π j v`. -/
@[simp]
theorem coindEvalOneEquiv_symm_apply_val_apply (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) (v : V) (j : J) :
    ((coindEvalOneEquiv π hπ).symm v).val j = π j v :=
  (rfl)

/-- The intertwining map underlying `coindEvalOneEquiv` is `coindEvalOne`. -/
theorem coindEvalOneEquiv_toContIntertwiningMap (π : ContRepresentation R J V)
    (hπ : Continuous fun p : J × V ↦ π p.1 p.2) :
    (coindEvalOneEquiv π hπ).toContIntertwiningMap =
      coindEvalOne (ContinuousMonoidHom.id J) π := by
  ext f
  simp [ContIntertwiningMap.toContinuousLinearMap_apply, Equiv.toContinuousLinearEquiv_apply]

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
  -- `(g • q).out` and `g * q.out` differ by an element of `U` on the right
  obtain ⟨u, hu⟩ : ∃ u : U, g * q.out * u = (g • q).out :=
    ⟨⟨(g * q.out)⁻¹ * (g • q).out, QuotientGroup.eq.mp (QuotientGroup.mk_out_smul g q).symm⟩,
      by simp [mul_assoc]⟩
  rw [hπ, ← hu]
  exact ((TauCeti.mem_rightTranslationStabilizer.mp (hU u.property)) (g * q.out)).symm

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
