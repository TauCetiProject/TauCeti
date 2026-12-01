/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TransferInstance
public import TauCeti.Geometry.Contact.Jacobi.LieAlgebra
public import TauCeti.Geometry.Contact.VectorField.ContactLine
public import TauCeti.Geometry.Manifold.Distribution.Quotient
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic

/-!
# The Jacobi Lie algebra of a contact structure

Let `ξ` be a smooth contact structure on a nonempty Hausdorff manifold `M`, and let
`L = TM ⧸ ξ` be its contact line, the smooth line bundle
`TauCeti.IsContMDiffDistribution.quotientPrebundle` (`TauCeti.IsContactDistribution.contactLine`).
No contact form or coorientation is chosen, so `L` need not be trivial. This file makes the smooth
sections of `L` a real Lie algebra, the **Jacobi Lie algebra**
`TauCeti.IsContactDistribution.JacobiLieAlgebra` of `ξ`, and identifies it with the Lie algebra of
contact vector fields.

**Contact vector fields are sections of the contact line.** A smooth vector field `X` has a class
`[X] : x ↦ [X x]`, a smooth section of `L` (`TauCeti.IsContactDistribution.mkQ`). Restricted to the
contact vector fields, the smooth vector fields preserving `ξ`
(`TauCeti.preservesDistributionLieSubalgebra`), the map `X ↦ [X]` is injective, because a contact
vector field tangent to `ξ` vanishes (`TauCeti.PreservesDistribution.eq_of_forall_mkQ_eq`), and it
is surjective: every smooth section of `L` is the class of a smooth contact vector field
(`TauCeti.IsContactDistribution.exists_preservesDistribution_mkQ_eq`). Near each point a section is
the class of a smooth vector field; cutting it off by a bump function and taking its contact vector
field (`TauCeti.contactVectorField`) gives a global contact vector field in the right class near
that point, and these glue because two contact vector fields of the same class near a point agree
there. No partition of unity, and so no σ-compactness of `M`, is used.

**The bracket.** Transporting the Lie bracket of contact vector fields through this bijection
makes the sections of `L` a Lie algebra, and `s ↦ X_s` is an isomorphism of Lie algebras
(`TauCeti.IsContactDistribution.contactVectorFieldLieEquiv`) whose inverse is `X ↦ [X]`. For smooth
vector fields `V` and `W` the bracket of the sections `[V]` and `[W]` is the class of the bracket of
their contact vector fields, `⁅[V], [W]⁆ = [[X_V, X_W]]`
(`TauCeti.IsContactDistribution.lie_mkQ_apply`).

**Local formula.** A one-form `α` whose kernel is `ξ` near `x` trivializes `L` near `x` by
`[v] ↦ α(v)`. In this trivialization the bracket is the Jacobi bracket of `α`
(`TauCeti.IsContactDistribution.lie_mkQ_apply_eq_mk_iff`):

`⁅[V], [W]⁆ x = [z] ↔ α_x(z) = {α(V), α(W)}_α (x)`.

The local brackets of two local contact forms differ by their ratio
(`TauCeti.IsContactDistribution.jacobiBracket_eq_apply_reebVectorField_mul_jacobiBracket`), so the
bracket of sections is the gluing of the local Jacobi brackets. Since the Jacobi bracket is a
first-order operator in each argument (`TauCeti.SmoothForm.jacobiBracket_eq_of_jet_eq`), so is the
bracket of sections: its value at `x` only depends on the values and differentials at `x` of the
functions `α(V)` and `α(W)` representing the two sections
(`TauCeti.IsContactDistribution.lie_mkQ_apply_eq_of_jet_eq`).

**Contact forms.** When `ξ` is the kernel of a global contact form `α`, the trivialization of `L` by
`α` identifies the Jacobi Lie algebra of `ξ` with the Jacobi Lie algebra of `α`, the smooth
functions with the bracket `{·, ·}_α`, as Lie algebras
(`TauCeti.IsContactDistribution.jacobiLieAlgebraLieEquiv`): the section `[V]` goes to `α(V)`.

## Main definitions

* `TauCeti.IsContactDistribution.contactLine`: the contact line `TM ⧸ ξ`, as a vector prebundle.
* `TauCeti.IsContactDistribution.JacobiLieAlgebra`: the smooth sections of the contact line, with
  the Jacobi bracket of `ξ`.
* `TauCeti.IsContactDistribution.mkQ`: the section `[X]` of the contact line of a smooth vector
  field `X`.
* `TauCeti.IsContactDistribution.contactVectorFieldLieEquiv`: the isomorphism `s ↦ X_s` of the
  Jacobi Lie algebra of `ξ` with the Lie algebra of contact vector fields.
* `TauCeti.IsContactDistribution.jacobiLieAlgebraLieEquiv`: for a contact form `α` with kernel
  `ξ`, the isomorphism `[V] ↦ α(V)` of the Jacobi Lie algebras of `ξ` and of `α`.

## Main results

* `TauCeti.IsContactDistribution.exists_preservesDistribution_mkQ_eq`: every smooth section of the
  contact line is the class of a smooth contact vector field.
* `TauCeti.IsContactDistribution.lie_mkQ_apply`: `⁅[V], [W]⁆ = [[X_V, X_W]]`.
* `TauCeti.IsContactDistribution.lie_mkQ_apply_eq_mk_iff`: in a local contact form `α`, the bracket
  of sections is the Jacobi bracket of `α`.
* `TauCeti.IsContactDistribution.lie_mkQ_apply_eq_of_jet_eq`: the bracket of sections is a
  first-order operator in each argument.

## References

* P. Libermann, C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, D. Reidel, 1987,
  Chapter V, Sections 13–14 (infinitesimal automorphisms of a contact structure and the Lie
  algebra of sections of the contact line).
* S. Courte and S. Guillermou, *Introduction to symplectic and contact geometry*, course notes,
  Université Grenoble Alpes (2018), Remark 3.8, p. 36 (contact vector fields as sections of the
  contact line).
* A. A. Kirillov, *Local Lie algebras*, Russian Math. Surveys 31 (1976), 55–75 (Lie brackets on
  sections of line bundles given by bidifferential operators of order one).
-/

public section

noncomputable section

open Bundle Filter Set VectorField
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {D : Π x : M, Submodule ℝ (TangentSpace I x)}

namespace IsContactDistribution

variable [Nonempty M] (hD : IsContactDistribution I ∞ D)

/-- The **contact line** `L = TM ⧸ ξ` of a smooth contact structure `ξ` on a nonempty manifold:
the quotient of the tangent bundle by `ξ`, a smooth line bundle with model fibre `Fin 1 → ℝ`
(`TauCeti.IsContMDiffDistribution.quotientPrebundle`). -/
abbrev contactLine : VectorPrebundle ℝ (Fin 1 → ℝ) fun x ↦ TangentSpace I x ⧸ D x :=
  haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  hD.isContMDiffDistribution.quotientPrebundle hD.finrank_sub_one_add_one

/-- The **Jacobi Lie algebra of a contact structure** `ξ`: the smooth sections of its contact line
`TM ⧸ ξ`. Its Lie bracket is transported from the Lie bracket of contact vector fields by
`X ↦ [X]` (`TauCeti.IsContactDistribution.contactVectorFieldLieEquiv`); in a local contact form
`α` it is the Jacobi bracket `{·, ·}_α` (`TauCeti.IsContactDistribution.lie_mkQ_apply_eq_mk_iff`).
It is identified with the smooth sections of the contact line by
`TauCeti.IsContactDistribution.jacobiLieAlgebraEquiv`. -/
def JacobiLieAlgebra : Type _ :=
  letI := hD.contactLine.totalSpaceTopology
  letI := hD.contactLine.toFiberBundle
  Cₛ^∞⟮I; Fin 1 → ℝ, fun x ↦ TangentSpace I x ⧸ D x⟯

namespace JacobiLieAlgebra

variable {hD}

instance instAddCommGroup : AddCommGroup hD.JacobiLieAlgebra :=
  letI := hD.contactLine.totalSpaceTopology
  letI := hD.contactLine.toFiberBundle
  letI := hD.contactLine.toVectorBundle
  inferInstanceAs (AddCommGroup Cₛ^∞⟮I; Fin 1 → ℝ, fun x ↦ TangentSpace I x ⧸ D x⟯)

instance instModule : Module ℝ hD.JacobiLieAlgebra :=
  letI := hD.contactLine.totalSpaceTopology
  letI := hD.contactLine.toFiberBundle
  letI := hD.contactLine.toVectorBundle
  inferInstanceAs (Module ℝ Cₛ^∞⟮I; Fin 1 → ℝ, fun x ↦ TangentSpace I x ⧸ D x⟯)

end JacobiLieAlgebra

/-- The identification of the Jacobi Lie algebra of a contact structure with the smooth sections
of its contact line. -/
def jacobiLieAlgebraEquiv :
    letI := hD.contactLine.totalSpaceTopology
    letI := hD.contactLine.toFiberBundle
    letI := hD.contactLine.toVectorBundle
    hD.JacobiLieAlgebra ≃ₗ[ℝ] Cₛ^∞⟮I; Fin 1 → ℝ, fun x ↦ TangentSpace I x ⧸ D x⟯ :=
  LinearEquiv.refl _ _

/-- An element of the Jacobi Lie algebra of `ξ` is a section of the contact line. -/
instance JacobiLieAlgebra.instDFunLike :
    DFunLike hD.JacobiLieAlgebra M fun x ↦ TangentSpace I x ⧸ D x where
  coe s :=
    letI := hD.contactLine.totalSpaceTopology
    letI := hD.contactLine.toFiberBundle
    letI := hD.contactLine.toVectorBundle
    hD.jacobiLieAlgebraEquiv s
  coe_injective _ _ h :=
    letI := hD.contactLine.totalSpaceTopology
    letI := hD.contactLine.toFiberBundle
    letI := hD.contactLine.toVectorBundle
    hD.jacobiLieAlgebraEquiv.injective (DFunLike.coe_injective h)

/-- The identification with the smooth sections of the contact line preserves values. -/
@[simp]
theorem jacobiLieAlgebraEquiv_apply (s : hD.JacobiLieAlgebra) (x : M) :
    letI := hD.contactLine.totalSpaceTopology
    letI := hD.contactLine.toFiberBundle
    letI := hD.contactLine.toVectorBundle
    hD.jacobiLieAlgebraEquiv s x = s x :=
  (rfl)

/-- The identification with the smooth sections of the contact line preserves values, in the
inverse direction. -/
@[simp]
theorem jacobiLieAlgebraEquiv_symm_apply
    (s : letI := hD.contactLine.totalSpaceTopology
      letI := hD.contactLine.toFiberBundle
      Cₛ^∞⟮I; Fin 1 → ℝ, fun x ↦ TangentSpace I x ⧸ D x⟯) (x : M) :
    letI := hD.contactLine.totalSpaceTopology
    letI := hD.contactLine.toFiberBundle
    letI := hD.contactLine.toVectorBundle
    hD.jacobiLieAlgebraEquiv.symm s x = s x :=
  (rfl)

namespace JacobiLieAlgebra

variable {hD}

/-- Two sections of the contact line are equal when they agree at every point. -/
@[ext]
theorem ext {s t : hD.JacobiLieAlgebra} (h : ∀ x, s x = t x) : s = t :=
  DFunLike.ext s t h

@[simp]
theorem zero_apply (x : M) : (0 : hD.JacobiLieAlgebra) x = 0 :=
  (rfl)

@[simp]
theorem add_apply (s t : hD.JacobiLieAlgebra) (x : M) : (s + t) x = s x + t x :=
  (rfl)

@[simp]
theorem smul_apply (c : ℝ) (s : hD.JacobiLieAlgebra) (x : M) : (c • s) x = c • s x :=
  (rfl)

end JacobiLieAlgebra

/-! ### The class of a vector field -/

/-- The section `[X] : x ↦ [X x]` of the contact line `TM ⧸ ξ` of a smooth vector field `X`, as a
linear map from the smooth vector fields to the Jacobi Lie algebra of `ξ`. -/
def mkQ : (LieAlgebroid.tangent I M).Sections →ₗ[ℝ] hD.JacobiLieAlgebra :=
  haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  letI := hD.contactLine.totalSpaceTopology
  letI := hD.contactLine.toFiberBundle
  letI := hD.contactLine.toVectorBundle
  hD.jacobiLieAlgebraEquiv.symm.toLinearMap ∘ₗ
    ContMDiffSection.mapLinearMap (fun x ↦ (D x).mkQ)
      (hD.isContMDiffDistribution.contMDiff_totalSpace_mkQ hD.finrank_sub_one_add_one) ∘ₗ
    ((LieAlgebroid.tangent I M).sectionsEquiv.restrictScalars ℝ).toLinearMap

/-- The value of the section `[X]` at `x` is the class of `X x` modulo `ξ`. -/
@[simp]
theorem mkQ_apply (X : (LieAlgebroid.tangent I M).Sections) (x : M) :
    hD.mkQ X x = (D x).mkQ ((LieAlgebroid.tangent I M).sectionsEquiv X x) := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  let := hD.contactLine.totalSpaceTopology
  let := hD.contactLine.toFiberBundle
  let := hD.contactLine.toVectorBundle
  exact ContMDiffSection.mapLinearMap_apply (fun x ↦ (D x).mkQ) _
    ((LieAlgebroid.tangent I M).sectionsEquiv X) x

/-- Two smooth vector fields have the same section of the contact line exactly when they are
congruent modulo `ξ` at every point. -/
theorem mkQ_eq_mkQ_iff {X Y : (LieAlgebroid.tangent I M).Sections} :
    hD.mkQ X = hD.mkQ Y ↔ ∀ x, (LieAlgebroid.tangent I M).sectionsEquiv X x -
      (LieAlgebroid.tangent I M).sectionsEquiv Y x ∈ D x := by
  simp only [JacobiLieAlgebra.ext_iff, mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]

/-! ### Every section of the contact line is the class of a contact vector field -/

/-- The section `[X]` of a contact vector field `X` determines `X`. -/
theorem mkQ_injOn :
    InjOn hD.mkQ
      (preservesDistributionLieSubalgebra I D : Set (LieAlgebroid.tangent I M).Sections) :=
  fun X hX Y hY hXY ↦ (LieAlgebroid.tangent I M).sectionsEquiv.injective <|
    ContMDiffSection.ext <| congrFun <|
      ((mem_preservesDistributionLieSubalgebra_iff.1 hX).eq_of_forall_mkQ_eq hD
        (mem_preservesDistributionLieSubalgebra_iff.1 hY)
        ((LieAlgebroid.tangent I M).sectionsEquiv X).mdifferentiable
        ((LieAlgebroid.tangent I M).sectionsEquiv Y).mdifferentiable
        fun x ↦ by rw [← hD.mkQ_apply, ← hD.mkQ_apply, hXY])

section Lift

variable [T2Space M]

/-- **A section of the contact line near a point.** Near every point `x₀`, a smooth section `s` of
the contact line is the class of a global smooth contact vector field: the contact vector field of
a cut-off local lift of `s`. -/
private theorem exists_local (s : hD.JacobiLieAlgebra) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) ∧
      PreservesDistribution I D X ∧ ∀ x ∈ U, (D x).mkQ (X x) = s x := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  let := hD.contactLine.totalSpaceTopology
  let := hD.contactLine.toFiberBundle
  let := hD.contactLine.toVectorBundle
  -- A smooth local lift `σ` of `s` on an open set `U₀` around `x₀`.
  obtain ⟨U₀, hU₀, hx₀, -, σ, hσ, hσs⟩ :=
    hD.isContMDiffDistribution.exists_contMDiffOn_mk_eq hD.finrank_sub_one_add_one isOpen_univ
      (hD.jacobiLieAlgebraEquiv s).contMDiff.contMDiffOn (mem_univ x₀)
  -- Cut `σ` off by a bump function `b` supported in `U₀` and equal to `1` near `x₀`.
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1
    (hU₀.mem_nhds hx₀)
  have hV : CMDiff ∞ (T% (fun y ↦ b y • σ y)) :=
    b.contMDiff.contMDiffOn.smul_section_of_tsupport hU₀ hb hσ
  -- On the open set where `b = 1` near each point, the contact vector field of `b • σ` has class
  -- `[b • σ] = [σ] = s`.
  refine ⟨U₀ ∩ {y | ∀ᶠ z in 𝓝 y, b z = 1}, hU₀.inter isOpen_setOfPred_eventually_nhds,
    ⟨hx₀, b.eventuallyEq_one⟩, contactVectorField I D fun y ↦ b y • σ y,
    contMDiff_contactVectorField hD hV, preservesDistribution_contactVectorField hD hV,
    fun x hx ↦ ?_⟩
  rw [mkQ_contactVectorField hD hV, hx.2.self_of_nhds, one_smul, Submodule.mkQ_apply, hσs x hx.1]
  rfl

/-- **Every smooth section of the contact line is the class of a smooth contact vector field.**
For a smooth contact structure `ξ` on a nonempty Hausdorff manifold and a smooth section `s` of its
contact line, there is a smooth vector field `X` preserving `ξ` with `[X x] = s x` at every point.
It is unique among differentiable vector fields preserving `ξ`
(`TauCeti.PreservesDistribution.eq_of_forall_mkQ_eq`). No contact form, coorientation or
σ-compactness is needed. -/
theorem exists_preservesDistribution_mkQ_eq (s : hD.JacobiLieAlgebra) :
    ∃ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) ∧ PreservesDistribution I D X ∧
      ∀ x, (D x).mkQ (X x) = s x := by
  choose U hU hxU X hX hXD hXs using exists_local hD s
  -- Two of the local solutions agree where the second one has class `s`: their difference
  -- preserves `ξ` and is tangent to `ξ` near that point, so it vanishes there.
  have hagree (x₀ : M) : ∀ y ∈ U x₀, X y y = X x₀ y := fun y hy ↦ by
    have hyd := (hX y).mdifferentiable (n := ∞) (by simp)
    have hx₀d := (hX x₀).mdifferentiable (n := ∞) (by simp)
    rw [← sub_eq_zero, ← Pi.sub_apply (X y)]
    refine ((hXD y).sub (hXD x₀) hyd hx₀d).apply_eq_zero hD
      (mdifferentiable_sub_section hyd hx₀d y) ?_
    filter_upwards [(hU y).mem_nhds (hxU y), (hU x₀).mem_nhds hy] with z hz hz'
    exact (Submodule.Quotient.eq _).1 ((hXs y z hz).trans (hXs x₀ z hz').symm)
  have heq (x₀ : M) : (fun y ↦ X y y) =ᶠ[𝓝 x₀] X x₀ :=
    eventually_of_mem ((hU x₀).mem_nhds (hxU x₀)) (hagree x₀)
  refine ⟨fun y ↦ X y y, fun x₀ ↦ ?_,
    preservesDistribution_iff_forall_preservesDistributionAt.2 fun x₀ ↦
      ((hXD x₀).preservesDistributionAt x₀).congr_of_eventuallyEq (heq x₀).symm,
    fun x ↦ hXs x x (hxU x)⟩
  exact (hX x₀ x₀).congr_of_eventuallyEq ((heq x₀).mono fun y hy ↦ by simp [hy])

/-- Every smooth section of the contact line is the section `[X]` of a contact vector field `X`. -/
theorem exists_mem_preservesDistributionLieSubalgebra_mkQ_eq (s : hD.JacobiLieAlgebra) :
    ∃ X ∈ preservesDistributionLieSubalgebra I D, hD.mkQ X = s := by
  obtain ⟨X, hXs, hXD, hX⟩ := hD.exists_preservesDistribution_mkQ_eq s
  exact ⟨(LieAlgebroid.tangent I M).sectionsEquiv.symm ⟨X, hXs⟩,
    mem_preservesDistributionLieSubalgebra_iff.2 (by simpa using hXD),
    JacobiLieAlgebra.ext fun x ↦ by simpa using hX x⟩

/-- Every smooth section of the contact line is the class of a smooth vector field. -/
theorem mkQ_surjective : Function.Surjective hD.mkQ := fun s ↦
  let ⟨X, _, hXs⟩ := hD.exists_mem_preservesDistributionLieSubalgebra_mkQ_eq s
  ⟨X, hXs⟩

/-! ### The Lie algebra structure -/

/-- The linear isomorphism `X ↦ [X]` from the contact vector fields to the smooth sections of the
contact line, along which the Lie bracket of contact vector fields is transported. As an isomorphism
of Lie algebras, its inverse is `TauCeti.IsContactDistribution.contactVectorFieldLieEquiv`. -/
def mkQLinearEquiv :
    preservesDistributionLieSubalgebra I D ≃ₗ[ℝ] hD.JacobiLieAlgebra :=
  LinearEquiv.ofBijective (hD.mkQ ∘ₗ (preservesDistributionLieSubalgebra I D).incl.toLinearMap)
    ⟨fun X Y hXY ↦ Subtype.ext (hD.mkQ_injOn X.property Y.property hXY), fun s ↦
      let ⟨X, hX, hXs⟩ := hD.exists_mem_preservesDistributionLieSubalgebra_mkQ_eq s
      ⟨⟨X, hX⟩, hXs⟩⟩

/-- The linear isomorphism of contact vector fields with sections of the contact line is
`X ↦ [X]`. -/
@[simp]
theorem mkQLinearEquiv_apply (X : preservesDistributionLieSubalgebra I D) :
    hD.mkQLinearEquiv X = hD.mkQ X :=
  LinearEquiv.ofBijective_apply _ X

namespace JacobiLieAlgebra

/-- The bracket of the Jacobi Lie algebra of a contact structure, transported from the Lie bracket
of contact vector fields: `⁅[X], [Y]⁆ = [⁅X, Y⁆]`. -/
instance instLieRing : LieRing hD.JacobiLieAlgebra :=
  hD.mkQLinearEquiv.symm.toAddEquiv.lieRing

/-- The Jacobi Lie algebra of a contact structure is a real Lie algebra. -/
instance instLieAlgebra : LieAlgebra ℝ hD.JacobiLieAlgebra :=
  hD.mkQLinearEquiv.symm.lieAlgebra

end JacobiLieAlgebra

/-- **The Jacobi Lie algebra of a contact structure is the Lie algebra of contact vector fields.**
The map `s ↦ X_s`, sending a smooth section of the contact line `TM ⧸ ξ` to the unique smooth
contact vector field in its class, is an isomorphism of Lie algebras. Its inverse is `X ↦ [X]`
(`TauCeti.IsContactDistribution.contactVectorFieldLieEquiv_symm_apply`). -/
def contactVectorFieldLieEquiv :
    hD.JacobiLieAlgebra ≃ₗ⁅ℝ⁆ preservesDistributionLieSubalgebra I D :=
  hD.mkQLinearEquiv.symm.lieEquiv ℝ

/-- The inverse of `s ↦ X_s` sends a contact vector field `X` to its section `[X]` of the contact
line. -/
@[simp]
theorem contactVectorFieldLieEquiv_symm_apply (X : preservesDistributionLieSubalgebra I D) :
    hD.contactVectorFieldLieEquiv.symm X = hD.mkQ X :=
  hD.mkQLinearEquiv_apply X

/-- The contact vector field `X_s` of a section `s` of the contact line lies in the class `s`. -/
@[simp]
theorem mkQ_contactVectorFieldLieEquiv (s : hD.JacobiLieAlgebra) :
    hD.mkQ (hD.contactVectorFieldLieEquiv s) = s := by
  rw [← contactVectorFieldLieEquiv_symm_apply, LieEquiv.symm_apply_apply]

/-- **`s ↦ X_s` is the contact vector field of a section.** For a smooth vector field `V`, the
contact vector field of the section `[V]` is the contact vector field `X_V` of `V`
(`TauCeti.contactVectorField`). -/
theorem contactVectorFieldLieEquiv_mkQ (V : (LieAlgebroid.tangent I M).Sections) :
    (LieAlgebroid.tangent I M).sectionsEquiv (hD.contactVectorFieldLieEquiv (hD.mkQ V) :
      (LieAlgebroid.tangent I M).Sections) =
        contactVectorField I D ((LieAlgebroid.tangent I M).sectionsEquiv V) := by
  set X := (LieAlgebroid.tangent I M).sectionsEquiv
    (hD.contactVectorFieldLieEquiv (hD.mkQ V) : (LieAlgebroid.tangent I M).Sections)
  have hXV (x : M) :
      (D x).mkQ (X x) = (D x).mkQ ((LieAlgebroid.tangent I M).sectionsEquiv V x) := by
    rw [← hD.mkQ_apply, mkQ_contactVectorFieldLieEquiv, mkQ_apply]
  refine (eq_contactVectorField_iff hD ((LieAlgebroid.tangent I M).sectionsEquiv V).contMDiff
    X.mdifferentiable).2 ⟨mem_preservesDistributionLieSubalgebra_iff.1
      (hD.contactVectorFieldLieEquiv (hD.mkQ V)).property, fun x ↦ ?_⟩
  exact (Submodule.Quotient.eq _).1 (hXV x)

/-- **The bracket of the sections of two contact vector fields** is the section of their Lie
bracket: `⁅[X], [Y]⁆ = [⁅X, Y⁆]`. -/
theorem lie_mkQ {X Y : (LieAlgebroid.tangent I M).Sections}
    (hX : X ∈ preservesDistributionLieSubalgebra I D)
    (hY : Y ∈ preservesDistributionLieSubalgebra I D) :
    ⁅hD.mkQ X, hD.mkQ Y⁆ = hD.mkQ ⁅X, Y⁆ := by
  have h := hD.contactVectorFieldLieEquiv.symm.map_lie ⟨X, hX⟩ ⟨Y, hY⟩
  rw [contactVectorFieldLieEquiv_symm_apply, contactVectorFieldLieEquiv_symm_apply,
    contactVectorFieldLieEquiv_symm_apply, LieSubalgebra.coe_bracket] at h
  exact h.symm

/-- **The bracket of sections of the contact line.** For smooth vector fields `V` and `W`, the
bracket of the sections `[V]` and `[W]` is the class of the Lie bracket of their contact vector
fields: `⁅[V], [W]⁆ = [[X_V, X_W]]`. -/
theorem lie_mkQ_apply (V W : (LieAlgebroid.tangent I M).Sections) (x : M) :
    ⁅hD.mkQ V, hD.mkQ W⁆ x = (D x).mkQ (mlieBracket I
      (contactVectorField I D ((LieAlgebroid.tangent I M).sectionsEquiv V))
      (contactVectorField I D ((LieAlgebroid.tangent I M).sectionsEquiv W)) x) := by
  rw [← mkQ_contactVectorFieldLieEquiv hD (hD.mkQ V),
    ← mkQ_contactVectorFieldLieEquiv hD (hD.mkQ W),
    lie_mkQ hD (hD.contactVectorFieldLieEquiv (hD.mkQ V)).property
      (hD.contactVectorFieldLieEquiv (hD.mkQ W)).property, mkQ_apply,
    LieAlgebroid.coe_tangent_sectionsEquiv_lie, contactVectorFieldLieEquiv_mkQ,
    contactVectorFieldLieEquiv_mkQ]

/-! ### The bracket in a local contact form -/

open SmoothForm in
/-- **The bracket of sections of the contact line in a local contact form.** Let `α` be a smooth
one-form whose kernel is `ξ` near `x`. Then `α_x` identifies the fibre of the contact line at `x`
with `ℝ`, and the bracket of the sections `[V]` and `[W]` is read in this trivialization as the
Jacobi bracket of their representatives: `⁅[V], [W]⁆ x = [z]` exactly when
`α_x(z) = {α(V), α(W)}_α (x)`. -/
theorem lie_mkQ_apply_eq_mk_iff {α : SmoothForm I M ℝ 1} {x : M}
    (hαD : ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y) (V W : (LieAlgebroid.tangent I M).Sections)
    (z : TangentSpace I x) :
    ⁅hD.mkQ V, hD.mkQ W⁆ x = (D x).mkQ z ↔
      α.val x ![z] = α.jacobiBracket
        (fun y ↦ α.val y ![(LieAlgebroid.tangent I M).sectionsEquiv V y])
        (fun y ↦ α.val y ![(LieAlgebroid.tangent I M).sectionsEquiv W y]) x := by
  rw [lie_mkQ_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    ← hαD.self_of_nhds, mem_kerDistribution, ContinuousAlternatingMap.map_vecCons_sub,
    hD.apply_mlieBracket_contactVectorField ((LieAlgebroid.tangent I M).sectionsEquiv V).contMDiff
      ((LieAlgebroid.tangent I M).sectionsEquiv W).contMDiff hαD, sub_eq_zero, eq_comm]

open SmoothForm in
/-- **The bracket of sections of the contact line is a first-order operator in each argument.**
Let `α` be a smooth one-form whose kernel is `ξ` near `x`, which trivializes the contact line near
`x` by `[v] ↦ α(v)`. If the functions `α(V)` and `α(V')` representing the sections `[V]` and
`[V']` have the same value and differential at `x`, and likewise `α(W)` and `α(W')`, then the
brackets `⁅[V], [W]⁆` and `⁅[V'], [W']⁆` agree at `x`. -/
theorem lie_mkQ_apply_eq_of_jet_eq {α : SmoothForm I M ℝ 1} {x : M}
    (hαD : ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y)
    {V V' W W' : (LieAlgebroid.tangent I M).Sections}
    (hV : α.val x ![(LieAlgebroid.tangent I M).sectionsEquiv V x] =
      α.val x ![(LieAlgebroid.tangent I M).sectionsEquiv V' x])
    (hdV : mvfderiv I (fun y ↦ α.val y ![(LieAlgebroid.tangent I M).sectionsEquiv V y]) x =
      mvfderiv I (fun y ↦ α.val y ![(LieAlgebroid.tangent I M).sectionsEquiv V' y]) x)
    (hW : α.val x ![(LieAlgebroid.tangent I M).sectionsEquiv W x] =
      α.val x ![(LieAlgebroid.tangent I M).sectionsEquiv W' x])
    (hdW : mvfderiv I (fun y ↦ α.val y ![(LieAlgebroid.tangent I M).sectionsEquiv W y]) x =
      mvfderiv I (fun y ↦ α.val y ![(LieAlgebroid.tangent I M).sectionsEquiv W' y]) x) :
    ⁅hD.mkQ V, hD.mkQ W⁆ x = ⁅hD.mkQ V', hD.mkQ W'⁆ x := by
  -- Both brackets are classes of vectors at `x`; compare their `α_x`-components.
  obtain ⟨z, hz⟩ := (D x).mkQ_surjective (⁅hD.mkQ V', hD.mkQ W'⁆ x)
  rw [← hz, hD.lie_mkQ_apply_eq_mk_iff hαD, (hD.lie_mkQ_apply_eq_mk_iff hαD V' W' z).1 hz.symm]
  exact jacobiBracket_eq_of_jet_eq α hV.symm hdV.symm hW.symm hdW.symm

end Lift

end IsContactDistribution

/-! ### The trivialization by a contact form -/

namespace IsContactDistribution

variable [Nonempty M] [T2Space M] (hD : IsContactDistribution I ∞ D) {α : SmoothForm I M ℝ 1}
  (hα : α.IsContactForm) (hαD : α.kerDistribution = D)

/-- **The Jacobi Lie algebras of a contact structure and of a contact form for it.** If the contact
structure `ξ` is the kernel of a contact form `α`, the trivialization `[V] ↦ α(V)` of its contact
line is an isomorphism of Lie algebras from the smooth sections of the contact line, with the Jacobi
bracket of `ξ`, to the smooth functions with the Jacobi bracket `{·, ·}_α`
(`TauCeti.SmoothForm.JacobiLieAlgebra`). -/
def jacobiLieAlgebraLieEquiv : hD.JacobiLieAlgebra ≃ₗ⁅ℝ⁆ α.JacobiLieAlgebra hα :=
  hD.contactVectorFieldLieEquiv.trans <|
    (LieEquiv.ofEq _ _ (by rw [hαD])).trans (α.contactHamiltonianLieEquiv hα).symm

/-- The trivialization of the contact line by a contact form `α` sends the section `[V]` of a
smooth vector field `V` to the function `α(V)`. -/
@[simp]
theorem jacobiLieAlgebraEquiv_jacobiLieAlgebraLieEquiv_mkQ
    (V : (LieAlgebroid.tangent I M).Sections) (x : M) :
    α.jacobiLieAlgebraEquiv hα (hD.jacobiLieAlgebraLieEquiv hα hαD (hD.mkQ V)) x =
      α.val x ![(LieAlgebroid.tangent I M).sectionsEquiv V x] := by
  subst hαD
  rw [jacobiLieAlgebraLieEquiv, LieEquiv.trans_apply, LieEquiv.trans_apply,
    SmoothForm.jacobiLieAlgebraEquiv_contactHamiltonianLieEquiv_symm_apply, LieEquiv.ofEq_apply,
    hD.contactVectorFieldLieEquiv_mkQ]
  -- `X_V - V` lies in `ker α`, so `α(X_V) = α(V)`.
  have h := SmoothForm.mem_kerDistribution.1
    (contactVectorField_sub_mem hD ((LieAlgebroid.tangent I M).sectionsEquiv V).contMDiff x)
  rwa [ContinuousAlternatingMap.map_vecCons_sub, sub_eq_zero] at h

end IsContactDistribution

end TauCeti
