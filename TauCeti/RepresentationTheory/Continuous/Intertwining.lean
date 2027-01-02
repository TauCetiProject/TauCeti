/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous and algebraic intertwiners

For finite-dimensional Hausdorff topological vector spaces over a complete nontrivially normed
field, automatic continuity identifies continuous intertwiners and equivalences with their
algebraic counterparts. The object and character side is already supplied by the
universe-polymorphic `FDRep.ofShrink`,
`FDRep.ofShrinkEquiv`, and `FDRep.character_ofShrink`; this file adds the missing intertwiner
side, together with the passage from an algebraic representation on such a space to a continuous
one.

## Main declarations

* `ContIntertwiningMap.toIntertwiningMap_apply`: the algebraic intertwiner underlying a
  continuous one has the same values.
* `ContIntertwiningMap.comp_apply`: a composite of continuous intertwiners is evaluated
  pointwise.
* `ContRepresentation.Equiv.toRepresentationEquiv`: the equivalence of algebraic representations
  underlying a continuous one.
* `ContRepresentation.Equiv.contIntertwiningMapCongr`: equivalences of the source and the target
  induce a linear equivalence of the spaces of continuous intertwiners, which therefore have the
  same dimension (`ContRepresentation.Equiv.finrank_contIntertwiningMap_eq`).
* `ContRepresentation.intertwiningMapEquiv`: continuous intertwiners are linearly equivalent to
  algebraic intertwiners.
* `ContRepresentation.equivOfEquiv`: an equivalence of the underlying algebraic representations of
  finite-dimensional continuous representations is a continuous equivalence.
* `ContRepresentation.nonempty_equiv_iff`: continuous and algebraic representation equivalence
  agree.
* `Representation.toContRepresentation`: a representation on a finite-dimensional space as a
  continuous representation, with `Representation.toContRepresentation_toRepresentation` recovering
  the original representation and `ContRepresentation.toRepresentation_toContRepresentation`
  recovering a continuous one.
* `Representation.toContinuousLinearEquiv`: a group element acts by a continuous linear
  equivalence, with the same underlying linear map as the original representation.

The file also records that continuous intertwiners from a finitely generated representation to a
Noetherian one form a finitely generated module, over any commutative ring and without
completeness; over a field, intertwiners between finite-dimensional representations thus form a
finite-dimensional space. Over a Noetherian ring, finite generation also passes from the
intertwiners into a representation `τ` to those into a representation that embeds in `τ`
(`ContIntertwiningMap.moduleFinite_of_injective`).
-/

public section

namespace ContIntertwiningMap

variable {R G V W : Type*} [Ring R] [Monoid G]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}

/-- Evaluation of the algebraic intertwining map underlying a continuous one: forgetting
continuity does not change the map. -/
@[simp]
theorem toIntertwiningMap_apply (f : ContIntertwiningMap π ρ) (v : V) :
    f.toIntertwiningMap v = f v :=
  (rfl)

/-- Evaluation of a composite of continuous intertwining maps. -/
@[simp]
theorem comp_apply {U : Type*} [AddCommGroup U] [Module R U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] {τ : ContRepresentation R G U} (f : ContIntertwiningMap ρ τ)
    (g : ContIntertwiningMap π ρ) (v : V) :
    f.comp g v = f (g v) :=
  (rfl)

end ContIntertwiningMap

namespace ContIntertwiningMap

variable {R G V W : Type*} [CommRing R] [Monoid G]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul R W] {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}

/-- Continuous intertwiners from a finitely generated representation to a Noetherian one form a
finitely generated module. In particular, over a field, continuous intertwiners between
finite-dimensional representations form a finite-dimensional space.

This is the continuous counterpart of Mathlib's instance
`Representation.IntertwiningMap.instFiniteOfIsNoetherian` for algebraic intertwiners. -/
instance instModuleFinite [Module.Finite R V] [IsNoetherian R W] :
    Module.Finite R (ContIntertwiningMap π ρ) :=
  -- As in Mathlib's algebraic instance: embed into the linear maps `V →ₗ[R] W`, which form a
  -- Noetherian module by `isNoetherian_linearMap`.
  .of_injective (σ := RingHom.id R)
    { toFun f := (f.toContinuousLinearMap : V →ₗ[R] W)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    fun _ _ h ↦ ContIntertwiningMap.ext (ContinuousLinearMap.coe_injective h)

/-- Let `ι : ρ →ⁱL τ` be an injective continuous intertwiner. If the continuous intertwiners from
`π` to `τ` form a Noetherian module, for instance a finitely generated one over a Noetherian ring,
then those from `π` to `ρ` form a finitely generated module. -/
theorem moduleFinite_of_injective {U : Type*} [AddCommGroup U] [Module R U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [ContinuousConstSMul R U] {τ : ContRepresentation R G U}
    [IsNoetherian R (ContIntertwiningMap π τ)] (ι : ContIntertwiningMap ρ τ)
    (hι : Function.Injective ι) : Module.Finite R (ContIntertwiningMap π ρ) :=
  .of_injective (σ := RingHom.id R)
    { toFun f := ι.comp f
      map_add' f g := comp_add ι f g
      map_smul' c f := comp_smul c ι f }
    fun f g h ↦ DFunLike.ext f g fun v ↦ hι <| by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, comp_apply] using DFunLike.congr_fun h v

end ContIntertwiningMap

namespace ContRepresentation

section Forget

variable {R G V W : Type*} [Ring R] [Monoid G]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}

/-- The equivalence of algebraic representations underlying an equivalence of continuous
representations. -/
def Equiv.toRepresentationEquiv (φ : π.Equiv ρ) :
    Representation.Equiv π.toRepresentation ρ.toRepresentation :=
  .mk φ.toContinuousLinearEquiv.toLinearEquiv fun g ↦
    LinearMap.ext (φ.toContIntertwiningMap.isIntertwining g)

/-- Forgetting continuity does not change the values of an equivalence of representations. -/
@[simp]
theorem Equiv.toRepresentationEquiv_apply (φ : π.Equiv ρ) (v : V) :
    φ.toRepresentationEquiv v = φ v :=
  (rfl)

/-- Forgetting continuity commutes with inverting an equivalence of representations. -/
@[simp]
theorem Equiv.toRepresentationEquiv_symm (φ : π.Equiv ρ) :
    φ.toRepresentationEquiv.symm = φ.symm.toRepresentationEquiv :=
  (rfl)

end Forget

section Congr

variable {R G V V' W W' : Type*} [CommRing R] [Monoid G]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup V'] [Module R V'] [TopologicalSpace V'] [IsTopologicalAddGroup V']
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul R W]
  [AddCommGroup W'] [Module R W'] [TopologicalSpace W'] [IsTopologicalAddGroup W']
  [ContinuousConstSMul R W']
  {π : ContRepresentation R G V} {π' : ContRepresentation R G V'}
  {ρ : ContRepresentation R G W} {ρ' : ContRepresentation R G W'}

/-- **Transport of continuous intertwiners along equivalences**: equivalences `e₁ : π ≃ π'` and
`e₂ : ρ ≃ ρ'` identify the continuous intertwiners `π → ρ` with the continuous intertwiners
`π' → ρ'` by `f ↦ e₂ ∘ f ∘ e₁⁻¹`. This is `Representation.Equiv.intertwiningMapCongr` for continuous
maps. -/
def Equiv.contIntertwiningMapCongr (e₁ : π.Equiv π') (e₂ : ρ.Equiv ρ') :
    ContIntertwiningMap π ρ ≃ₗ[R] ContIntertwiningMap π' ρ' where
  toFun f := e₂.toContIntertwiningMap.comp (f.comp e₁.symm.toContIntertwiningMap)
  invFun f := e₂.symm.toContIntertwiningMap.comp (f.comp e₁.toContIntertwiningMap)
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ by simp
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ by simp
  left_inv _ := DFunLike.ext _ _ fun _ ↦ by simp
  right_inv _ := DFunLike.ext _ _ fun _ ↦ by simp

@[simp]
theorem Equiv.contIntertwiningMapCongr_apply (e₁ : π.Equiv π') (e₂ : ρ.Equiv ρ')
    (f : ContIntertwiningMap π ρ) (v : V') :
    e₁.contIntertwiningMapCongr e₂ f v = e₂ (f (e₁.symm v)) :=
  (rfl)

@[simp]
theorem Equiv.contIntertwiningMapCongr_symm_apply (e₁ : π.Equiv π') (e₂ : ρ.Equiv ρ')
    (f : ContIntertwiningMap π' ρ') (v : V) :
    (e₁.contIntertwiningMapCongr e₂).symm f v = e₂.symm (f (e₁ v)) :=
  (rfl)

/-- The dimension of the space of continuous intertwiners depends only on the equivalence classes of
the two representations. -/
theorem Equiv.finrank_contIntertwiningMap_eq (e₁ : π.Equiv π') (e₂ : ρ.Equiv ρ') :
    Module.finrank R (ContIntertwiningMap π ρ) = Module.finrank R (ContIntertwiningMap π' ρ') :=
  (e₁.contIntertwiningMapCongr e₂).finrank_eq

end Congr

section Intertwiners

variable {𝕜 G V W U : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul 𝕜 W]
  [AddCommGroup U] [Module 𝕜 U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousSMul 𝕜 U]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}
  {τ : ContRepresentation 𝕜 G U}

/-- In finite dimensions, forgetting continuity identifies continuous intertwining maps with
algebraic intertwining maps. The inverse equips the underlying linear map with its automatic
continuity. -/
noncomputable def intertwiningMapEquiv :
    ContIntertwiningMap π ρ ≃ₗ[𝕜]
      Representation.IntertwiningMap π.toRepresentation ρ.toRepresentation where
  toFun f := f.toIntertwiningMap
  invFun f :=
    { toContinuousLinearMap := LinearMap.toContinuousLinearMap f.toLinearMap
      isIntertwining' g := ContinuousLinearMap.ext (f.isIntertwining _ _ g) }
  left_inv _ := ContIntertwiningMap.ext rfl
  right_inv _ := Representation.IntertwiningMap.ext rfl
  map_add' _ _ := Representation.IntertwiningMap.ext rfl
  map_smul' _ _ := Representation.IntertwiningMap.ext rfl

/-- The forward intertwiner identification is the existing forgetful map. -/
theorem intertwiningMapEquiv_apply (f : ContIntertwiningMap π ρ) :
    intertwiningMapEquiv f = f.toIntertwiningMap :=
  (rfl)

/-- The forward intertwiner identification preserves pointwise evaluation. -/
@[simp]
theorem intertwiningMapEquiv_apply_apply (f : ContIntertwiningMap π ρ) (v : V) :
    intertwiningMapEquiv f v = f v :=
  (rfl)

/-- The inverse intertwiner identification preserves pointwise evaluation. -/
@[simp]
theorem intertwiningMapEquiv_symm_apply_apply
    (f : Representation.IntertwiningMap π.toRepresentation ρ.toRepresentation) (v : V) :
    intertwiningMapEquiv.symm f v = f v :=
  (rfl)

/-- The intertwiner identification preserves identity maps. -/
@[simp high]
theorem intertwiningMapEquiv_id :
    intertwiningMapEquiv (ContIntertwiningMap.id : ContIntertwiningMap π π) =
      Representation.IntertwiningMap.id π.toRepresentation :=
  (rfl)

/-- The intertwiner identification preserves composition. -/
@[simp high]
theorem intertwiningMapEquiv_comp [T2Space W] [FiniteDimensional 𝕜 W]
    (f : ContIntertwiningMap ρ τ) (g : ContIntertwiningMap π ρ) :
    intertwiningMapEquiv (f.comp g) =
      (intertwiningMapEquiv f).comp (intertwiningMapEquiv g) :=
  (rfl)

/-- The inverse intertwiner identification preserves identity maps. -/
@[simp high]
theorem intertwiningMapEquiv_symm_id :
    intertwiningMapEquiv.symm (Representation.IntertwiningMap.id π.toRepresentation) =
      (ContIntertwiningMap.id : ContIntertwiningMap π π) :=
  ContIntertwiningMap.ext rfl

/-- The inverse intertwiner identification preserves composition. -/
@[simp high]
theorem intertwiningMapEquiv_symm_comp [T2Space W] [FiniteDimensional 𝕜 W]
    (f : Representation.IntertwiningMap ρ.toRepresentation τ.toRepresentation)
    (g : Representation.IntertwiningMap π.toRepresentation ρ.toRepresentation) :
    intertwiningMapEquiv.symm (f.comp g) =
      (intertwiningMapEquiv.symm f).comp (intertwiningMapEquiv.symm g) :=
  ContIntertwiningMap.ext rfl

end Intertwiners

section Equivalence

variable {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul 𝕜 W] [T2Space W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}

/-- An equivalence of the underlying algebraic representations of two continuous representations
is a continuous equivalence: on a finite-dimensional Hausdorff space over a complete field the
linear equivalence is automatically continuous. -/
noncomputable def equivOfEquiv (φ : Representation.Equiv π.toRepresentation ρ.toRepresentation) :
    _root_.ContRepresentation.Equiv π ρ :=
  .mk φ.toLinearEquiv.toContinuousLinearEquiv fun g ↦
    ContinuousLinearMap.ext (φ.toIntertwiningMap.isIntertwining _ _ g)

@[simp]
theorem equivOfEquiv_apply (φ : Representation.Equiv π.toRepresentation ρ.toRepresentation)
    (v : V) : equivOfEquiv φ v = φ v :=
  (rfl)

/-- Two finite-dimensional Hausdorff continuous representations over a complete field are
continuously equivalent exactly when their underlying algebraic representations are equivalent. -/
theorem nonempty_equiv_iff :
    Nonempty (_root_.ContRepresentation.Equiv π ρ) ↔
      Nonempty (Representation.Equiv π.toRepresentation ρ.toRepresentation) :=
  ⟨fun ⟨φ⟩ ↦ ⟨φ.toRepresentationEquiv⟩, fun ⟨φ⟩ ↦ ⟨equivOfEquiv φ⟩⟩

end Equivalence

end ContRepresentation

namespace Representation

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]

/-- A representation on a finite-dimensional Hausdorff topological vector space over a complete
field, as a continuous representation: each operator `ρ g` is equipped with its automatic
continuity. -/
noncomputable def toContRepresentation (ρ : Representation 𝕜 G V) : ContRepresentation 𝕜 G V :=
  .ofMonoidHom
    { toFun g := LinearMap.toContinuousLinearMap (ρ g)
      map_one' := by ext; simp
      map_mul' g h := by ext; simp }

/-- The continuous representation built from `ρ` acts on vectors as `ρ` does. -/
@[simp]
theorem toContRepresentation_apply (ρ : Representation 𝕜 G V) (g : G) (v : V) :
    ρ.toContRepresentation g v = ρ g v :=
  (rfl)

/-- Forgetting continuity of `ρ.toContRepresentation` recovers `ρ`. -/
@[simp]
theorem toContRepresentation_toRepresentation (ρ : Representation 𝕜 G V) :
    ρ.toContRepresentation.toRepresentation = ρ :=
  (rfl)

/-- Equipping the underlying representation of `π` with its automatic continuity recovers `π`. -/
@[simp]
theorem _root_.ContRepresentation.toRepresentation_toContRepresentation
    (π : ContRepresentation 𝕜 G V) : π.toRepresentation.toContRepresentation = π :=
  DFunLike.ext _ _ fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

end Representation

namespace Representation

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Group G]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul 𝕜 V] [T2Space V] [FiniteDimensional 𝕜 V]

/-- A group element in a finite-dimensional Hausdorff representation acts by a continuous linear
equivalence. This equips the linear equivalence from `Representation.asGroupHom` with automatic
continuity. -/
noncomputable def toContinuousLinearEquiv (ρ : Representation 𝕜 G V) (g : G) : V ≃L[𝕜] V :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom g)).toContinuousLinearEquiv

/-- The continuous linear equivalence associated to a group element has its original linear
map. -/
@[simp]
theorem toContinuousLinearEquiv_toLinearMap (ρ : Representation 𝕜 G V) (g : G) :
    (ρ.toContinuousLinearEquiv g : V →ₗ[𝕜] V) = ρ g :=
  (rfl)

/-- The continuous linear equivalence associated to a group element acts as the representation. -/
@[simp]
theorem toContinuousLinearEquiv_apply (ρ : Representation 𝕜 G V) (g : G) (v : V) :
    ρ.toContinuousLinearEquiv g v = ρ g v :=
  (rfl)

/-- The identity element acts by the identity continuous linear equivalence. -/
@[simp]
theorem toContinuousLinearEquiv_one (ρ : Representation 𝕜 G V) :
    ρ.toContinuousLinearEquiv 1 = ContinuousLinearEquiv.refl 𝕜 V := by
  ext v
  simp

/-- The inverse equivalence acts as the inverse group element of the representation. -/
@[simp]
theorem toContinuousLinearEquiv_symm_apply (ρ : Representation 𝕜 G V) (g : G) (v : V) :
    (ρ.toContinuousLinearEquiv g).symm v = ρ g⁻¹ v := by
  apply (ρ.toContinuousLinearEquiv g).injective
  simp

/-- Multiplication acts by composition of the associated continuous linear equivalences. -/
theorem toContinuousLinearEquiv_mul (ρ : Representation 𝕜 G V) (g h : G) :
    ρ.toContinuousLinearEquiv (g * h) =
      (ρ.toContinuousLinearEquiv h).trans (ρ.toContinuousLinearEquiv g) := by
  ext v
  simp

end Representation
