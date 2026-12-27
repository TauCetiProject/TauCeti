/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.OfNormable
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.EndOperation
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra

/-!
# The Banach algebra of Sobolev endomorphism fields

Let `V` be a real vector bundle of finite rank over a compact manifold `M`, and let `s` be a real
order with `dim M < 2 s`. The sections of `End V` of class `H^s` form a unital algebra under
pointwise composition, and composition is continuous. The Hilbert norm of `H^s(End V)` need not be
submultiplicative, but the operator norm of multiplication on the left is an equivalent
submultiplicative norm (`TauCeti.normedRingOfNormable`). So the `H^s` endomorphism fields form a
Banach algebra `TauCeti.SobolevEndomorphismField`, whose underlying topological vector space is the
Sobolev space (`TauCeti.SobolevEndomorphismField.toSobolev`).

By Mathlib's calculus in Banach algebras, inversion is analytic on the open set of invertible
fields, and the group of units `(TauCeti.SobolevEndomorphismField C hs)ˣ` is a Banach Lie group:
the group of `H^s` automorphisms of `V`. This is the carrier for the gauge transformations of class
`H^s` of `V`. It needs no exponential charts, and smooth automorphisms map to it
(`TauCeti.SobolevEndomorphismField.unitOfContMDiffSection`).

A smooth fibrewise bilinear map `End V × W → W` lets the algebra operate on the `H^s` sections of
`W` (`TauCeti.SobolevEndomorphismField.actL`), by a left or a right action if the fibrewise map is
one. Examples are evaluation on `W = V` and composition on either side on `W = End V`, and their
extensions to one-forms with values in `W` (`TauCeti.EndOperation`, `TauCeti.EndOperation.hom`).

## Main definitions

* `TauCeti.SobolevEndomorphismField`: the Banach algebra of `H^s` endomorphism fields.
* `TauCeti.SobolevEndomorphismField.toSobolev`: its identification with the Sobolev space.
* `TauCeti.SobolevEndomorphismField.ofContMDiffSection`: smooth endomorphism fields.
* `TauCeti.SobolevEndomorphismField.inclusion`: lowering the order, a continuous algebra
  homomorphism.
* `TauCeti.SobolevEndomorphismField.unitOfContMDiffSection`: a smooth automorphism as a unit.
* `TauCeti.SobolevEndomorphismField.actL`: the operation on `H^s` sections of another bundle.

## Main results

* `TauCeti.SobolevEndomorphismField.toDistribution_toSobolev_mul`: the product is the pointwise
  composition of locally integrable representatives.
* `TauCeti.SobolevEndomorphismField.actL_mul`, `TauCeti.SobolevEndomorphismField.actL_mul_rev`,
  `TauCeti.SobolevEndomorphismField.actL_comm`: left actions, right actions and commuting actions on
  the fibres induce such actions on `H^s` sections.

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, Proposition 3.7 (the algebra `H^s(ℝⁿ)`,
  `s > n / 2`).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (gauge transformations of Sobolev class).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

open SquareChartPartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {ι : Type*} [Fintype ι]

/-- **The endomorphism fields of class `H^s`** of a vector bundle `V` over a compact manifold `M`
with `dim M < 2 s`: the Sobolev space `H^s(End V)` of a square chart partition `C`, as a Banach
algebra under pointwise composition. The bound on the order is part of the type, since the algebra
structure depends on it. -/
def SobolevEndomorphismField
    (C : SquareChartPartition ι 𝓘(ℝ, E) ((F →L[ℝ] F) →L[ℝ] ℝ)
      fun x : M ↦ (V x →L[ℝ] V x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
    {s : ℝ} (_hs : finrank ℝ E < 2 * s) : Type _ :=
  C.sobolevSpace s

namespace SobolevEndomorphismField

variable {C : SquareChartPartition ι 𝓘(ℝ, E) ((F →L[ℝ] F) →L[ℝ] ℝ)
    fun x : M ↦ (V x →L[ℝ] V x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {r s : ℝ} {hr : finrank ℝ E < 2 * r} {hs : finrank ℝ E < 2 * s}

/-! ### The Banach algebra structure -/

/-- The multiplication of `H^s(End V)`, as a bounded bilinear map on the Sobolev space. -/
private def mulL (C : SquareChartPartition ι 𝓘(ℝ, E) ((F →L[ℝ] F) →L[ℝ] ℝ)
      fun x : M ↦ (V x →L[ℝ] V x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
    (hs : finrank ℝ E < 2 * s) :
    C.sobolevSpace s →L[ℝ] C.sobolevSpace s →L[ℝ] C.sobolevSpace s :=
  C.sobolevBilinOfFinrankLtTwoMulL C C
    (ContMDiffSection.compSection 𝓘(ℝ, E) ∞ F V F V F V) hs

private theorem mulL_assoc (a b c : C.sobolevSpace s) :
    mulL C hs (mulL C hs a b) c = mulL C hs a (mulL C hs b c) :=
  sobolevBilinOfFinrankLtTwoMulL_assoc (fun x φ ψ χ ↦ by
    simp [ContinuousLinearMap.comp_assoc]) hs a b c

private theorem one_mulL (a : C.sobolevSpace s) :
    mulL C hs (C.ofContMDiffSection s (ContMDiffSection.clmId 𝓘(ℝ, E) F ∞ V)) a = a := by
  refine (C.denseRange_ofContMDiffSection s).induction_on
    (p := fun a ↦ mulL C hs (C.ofContMDiffSection s _) a = a) a
    (isClosed_eq (mulL C hs _).continuous continuous_id) fun φ ↦ ?_
  rw [mulL, sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection]
  congr 1
  ext x v
  simp

private theorem mulL_one (a : C.sobolevSpace s) :
    mulL C hs a (C.ofContMDiffSection s (ContMDiffSection.clmId 𝓘(ℝ, E) F ∞ V)) = a := by
  refine (C.denseRange_ofContMDiffSection s).induction_on
    (p := fun a ↦ mulL C hs a (C.ofContMDiffSection s _) = a) a
    (isClosed_eq ((mulL C hs).flip _).continuous continuous_id) fun φ ↦ ?_
  rw [mulL, sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection]
  congr 1
  ext x v
  simp

/-- The Sobolev space as a ring under composition. -/
@[instance_reducible]
private def ringAux : Ring (C.sobolevSpace s) where
  __ : AddCommGroup (C.sobolevSpace s) := inferInstance
  mul a b := mulL C hs a b
  one := C.ofContMDiffSection s (ContMDiffSection.clmId 𝓘(ℝ, E) F ∞ V)
  mul_assoc := mulL_assoc
  one_mul := one_mulL
  mul_one := mulL_one
  left_distrib a := map_add (mulL C hs a)
  right_distrib a b := (mulL C hs).map_add₂ a b
  zero_mul := (mulL C hs).map_zero₂
  mul_zero a := map_zero (mulL C hs a)

/-- The Sobolev space as a real algebra under composition. -/
@[instance_reducible]
private def algebraAux :
    letI := ringAux (C := C) (hs := hs)
    Algebra ℝ (C.sobolevSpace s) :=
  letI := ringAux (C := C) (hs := hs)
  Algebra.ofModule (fun c a b ↦ (mulL C hs).map_smul₂ c a b) fun c a b ↦ map_smul (mulL C hs a) c b

private theorem continuousMulAux :
    letI := ringAux (C := C) (hs := hs)
    ContinuousMul (C.sobolevSpace s) :=
  letI := ringAux (C := C) (hs := hs)
  ⟨(mulL C hs).continuous₂⟩

/-- The `H^s` endomorphism fields form a normed ring under composition. The norm is the operator
norm of multiplication on the left, for the Hilbert norm of the Sobolev space. -/
@[no_expose] instance instNormedRing : NormedRing (SobolevEndomorphismField C hs) :=
  letI := ringAux (C := C) (hs := hs)
  letI := algebraAux (C := C) (hs := hs)
  haveI := continuousMulAux (C := C) (hs := hs)
  normedRingOfNormable ℝ (C.sobolevSpace s)

/-- The `H^s` endomorphism fields form a real normed algebra. -/
@[no_expose] instance instNormedAlgebra : NormedAlgebra ℝ (SobolevEndomorphismField C hs) :=
  letI := ringAux (C := C) (hs := hs)
  letI := algebraAux (C := C) (hs := hs)
  haveI := continuousMulAux (C := C) (hs := hs)
  normedAlgebraOfNormable ℝ (C.sobolevSpace s)

/-- **The algebra of `H^s` endomorphism fields is a Banach algebra.** -/
instance instCompleteSpace : CompleteSpace (SobolevEndomorphismField C hs) :=
  letI := ringAux (C := C) (hs := hs)
  letI := algebraAux (C := C) (hs := hs)
  haveI := continuousMulAux (C := C) (hs := hs)
  completeSpace_normedRingOfNormable ℝ (C.sobolevSpace s) inferInstance rfl

variable (C hs) in
/-- The algebra of `H^s` endomorphism fields is, as a topological vector space, the Sobolev space
`H^s(End V)`. The two norms are equivalent, not equal. -/
def toSobolev : SobolevEndomorphismField C hs ≃L[ℝ] C.sobolevSpace s where
  toFun a := a
  invFun a := a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- The product of `H^s` endomorphism fields is the bilinear map of Sobolev spaces induced by the
composition of endomorphisms. -/
theorem toSobolev_mul (a b : SobolevEndomorphismField C hs) :
    toSobolev C hs (a * b) = C.sobolevBilinOfFinrankLtTwoMulL C C
      (ContMDiffSection.compSection 𝓘(ℝ, E) ∞ F V F V F V) hs
        (toSobolev C hs a) (toSobolev C hs b) :=
  (rfl)

/-- The unit of the algebra is the identity field. -/
theorem toSobolev_one : toSobolev C hs (1 : SobolevEndomorphismField C hs) =
    C.ofContMDiffSection s (ContMDiffSection.clmId 𝓘(ℝ, E) F ∞ V) :=
  (rfl)

/-- **The product is pointwise composition.** If the `H^s` endomorphism fields `a` and `b` are given
by locally integrable sections `φ` and `ψ`, then `a * b` is given by `x ↦ φ x ∘ ψ x`. -/
theorem toDistribution_toSobolev_mul {a b : SobolevEndomorphismField C hs}
    {φ ψ : ∀ x : M, V x →L[ℝ] V x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F →L[ℝ] F) φ)
    (hψ : LocallyIntegrableSection 𝓘(ℝ, E) (F →L[ℝ] F) ψ)
    (ha : C.toDistribution s (toSobolev C hs a) =
      BundleDistribution.ofSection 𝓘(ℝ, E) (F →L[ℝ] F) φ)
    (hb : C.toDistribution s (toSobolev C hs b) =
      BundleDistribution.ofSection 𝓘(ℝ, E) (F →L[ℝ] F) ψ) :
    C.toDistribution s (toSobolev C hs (a * b)) =
      BundleDistribution.ofSection 𝓘(ℝ, E) (F →L[ℝ] F) fun x ↦ φ x ∘L ψ x := by
  rw [toSobolev_mul, toDistribution_sobolevBilinOfFinrankLtTwoMulL C C C _ hs hφ hψ ha hb]
  simp only [ContMDiffSection.compSection_apply]

/-! ### Smooth endomorphism fields -/

variable (C hs) in
/-- A smooth endomorphism field as an `H^s` endomorphism field. -/
def ofContMDiffSection : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F, fun x : M ↦ V x →L[ℝ] V x⟯ →ₗ[ℝ]
    SobolevEndomorphismField C hs :=
  (toSobolev C hs).symm.toLinearMap ∘ₗ C.ofContMDiffSection s

@[simp]
theorem toSobolev_ofContMDiffSection
    (φ : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F, fun x : M ↦ V x →L[ℝ] V x⟯) :
    toSobolev C hs (ofContMDiffSection C hs φ) = C.ofContMDiffSection s φ := by
  simp [ofContMDiffSection]

/-- The smooth identity field is the unit. -/
@[simp]
theorem ofContMDiffSection_clmId :
    ofContMDiffSection C hs (ContMDiffSection.clmId 𝓘(ℝ, E) F ∞ V) = 1 :=
  (toSobolev C hs).injective (by rw [toSobolev_ofContMDiffSection, toSobolev_one])

/-- The product of smooth endomorphism fields is their pointwise composition. -/
@[simp]
theorem ofContMDiffSection_clmComp
    (φ ψ : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F, fun x : M ↦ V x →L[ℝ] V x⟯) :
    ofContMDiffSection C hs (φ.clmComp ψ) =
      ofContMDiffSection C hs φ * ofContMDiffSection C hs ψ := by
  apply (toSobolev C hs).injective
  rw [toSobolev_mul]
  simp only [toSobolev_ofContMDiffSection, sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection]
  congr 1
  ext x v
  simp

variable (C hs) in
/-- Smooth endomorphism fields are dense in those of class `H^s`. -/
theorem denseRange_ofContMDiffSection : DenseRange (ofContMDiffSection (V := V) C hs) := by
  have h := (toSobolev C hs).symm.surjective.denseRange.comp
    (C.denseRange_ofContMDiffSection s) (toSobolev C hs).symm.continuous
  exact h

variable (C hs) in
/-- A smooth automorphism `φ` of `V` with smooth inverse `ψ`, as a unit of the algebra of `H^s`
endomorphism fields. -/
def unitOfContMDiffSection (φ ψ : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F, fun x : M ↦ V x →L[ℝ] V x⟯)
    (h : φ.clmComp ψ = ContMDiffSection.clmId 𝓘(ℝ, E) F ∞ V)
    (h' : ψ.clmComp φ = ContMDiffSection.clmId 𝓘(ℝ, E) F ∞ V) :
    (SobolevEndomorphismField C hs)ˣ where
  val := ofContMDiffSection C hs φ
  inv := ofContMDiffSection C hs ψ
  val_inv := by rw [← ofContMDiffSection_clmComp, h, ofContMDiffSection_clmId]
  inv_val := by rw [← ofContMDiffSection_clmComp, h', ofContMDiffSection_clmId]

section Unit

variable {φ ψ : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F, fun x : M ↦ V x →L[ℝ] V x⟯}
  (h : φ.clmComp ψ = ContMDiffSection.clmId 𝓘(ℝ, E) F ∞ V)
  (h' : ψ.clmComp φ = ContMDiffSection.clmId 𝓘(ℝ, E) F ∞ V)

@[simp]
theorem val_unitOfContMDiffSection :
    (unitOfContMDiffSection C hs φ ψ h h' : SobolevEndomorphismField C hs) =
      ofContMDiffSection C hs φ :=
  (rfl)

@[simp]
theorem val_inv_unitOfContMDiffSection :
    (↑(unitOfContMDiffSection C hs φ ψ h h')⁻¹ : SobolevEndomorphismField C hs) =
      ofContMDiffSection C hs ψ :=
  (rfl)

end Unit

/-! ### Lowering the order -/

variable (C hr hs) in
/-- Lowering the order is a continuous homomorphism of algebras `H^s(End V) → H^r(End V)`. -/
def inclusion (hrs : r ≤ s) :
    SobolevEndomorphismField C hs →A[ℝ] SobolevEndomorphismField C hr where
  __ := AlgHom.ofLinearMap
    ((toSobolev C hr).symm.toLinearMap ∘ₗ (C.inclusion hrs).toLinearMap ∘ₗ
      (toSobolev C hs).toLinearMap)
    ((toSobolev C hr).injective <| by simp [toSobolev_one])
    fun a b ↦ (toSobolev C hr).injective <| by
      simp [toSobolev_mul, C.inclusion_sobolevBilinOfFinrankLtTwoMulL C C _ hr hs hrs]
  cont := (toSobolev C hr).symm.continuous.comp
    ((C.inclusion hrs).continuous.comp (toSobolev C hs).continuous)

@[simp]
theorem toSobolev_inclusion (hrs : r ≤ s) (a : SobolevEndomorphismField C hs) :
    toSobolev C hr (inclusion C hr hs hrs a) = C.inclusion hrs (toSobolev C hs a) :=
  (toSobolev C hr).apply_symm_apply _

@[simp]
theorem inclusion_ofContMDiffSection (hrs : r ≤ s)
    (φ : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F, fun x : M ↦ V x →L[ℝ] V x⟯) :
    inclusion C hr hs hrs (ofContMDiffSection C hs φ) = ofContMDiffSection C hr φ :=
  (toSobolev C hr).injective (by simp)

/-! ### Actions on sections -/

section Action

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ) fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (Q Q' : EndOperation 𝓘(ℝ, E) ∞ F V G W)

variable (C hs) in
/-- **The action of `H^s` endomorphism fields on `H^s` sections.** A smooth fibrewise bilinear map
`Q : End V × W → W` makes the `H^s` endomorphism fields of `V` operate on the `H^s` sections of `W`,
continuously in the operator norm. -/
def actL : SobolevEndomorphismField C hs →L[ℝ] B.sobolevSpace s →L[ℝ] B.sobolevSpace s :=
  C.sobolevBilinOfFinrankLtTwoMulL B B Q hs ∘L
    (toSobolev C hs : SobolevEndomorphismField C hs →L[ℝ] C.sobolevSpace s)

theorem actL_apply (a : SobolevEndomorphismField C hs) (u : B.sobolevSpace s) :
    actL C hs B Q a u = C.sobolevBilinOfFinrankLtTwoMulL B B Q hs (toSobolev C hs a) u :=
  (rfl)

/-- The action, with the arguments in the reverse order. -/
theorem actL_apply_eq_flip (a : SobolevEndomorphismField C hs) (u : B.sobolevSpace s) :
    actL C hs B Q a u =
      B.sobolevBilinOfFinrankLtTwoMulL C B Q.flip hs u (toSobolev C hs a) :=
  B.sobolevBilinOfFinrankLtTwoMulL_swap C B (fun x v φ ↦ by simp) hs u (toSobolev C hs a)

/-- Smooth endomorphism fields act on smooth sections pointwise. -/
@[simp]
theorem actL_ofContMDiffSection (φ : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F, fun x : M ↦ V x →L[ℝ] V x⟯)
    (σ : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯) :
    actL C hs B Q (ofContMDiffSection C hs φ) (B.ofContMDiffSection s σ) =
      B.ofContMDiffSection s ((Q.clmApply φ).clmApply σ) := by
  rw [actL_apply, toSobolev_ofContMDiffSection,
    sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection]

variable {Q Q'}

/-- If `Q` is unital on the fibres, the unit acts as the identity. -/
theorem actL_one (hQ : ∀ x w, Q x (ContinuousLinearMap.id ℝ (V x)) w = w) (u : B.sobolevSpace s) :
    actL C hs B Q (1 : SobolevEndomorphismField C hs) u = u := by
  refine (B.denseRange_ofContMDiffSection s).induction_on
    (p := fun u ↦ actL C hs B Q (1 : SobolevEndomorphismField C hs) u = u) u
    (isClosed_eq (actL C hs B Q _).continuous continuous_id) fun σ ↦ ?_
  rw [← ofContMDiffSection_clmId, actL_ofContMDiffSection]
  congr 1
  ext x
  simp [hQ]

/-- If `Q` is a left action on the fibres, products act by composition. -/
theorem actL_mul (hQ : ∀ x φ ψ w, Q x (φ ∘L ψ) w = Q x φ (Q x ψ w))
    (a b : SobolevEndomorphismField C hs) (u : B.sobolevSpace s) :
    actL C hs B Q (a * b) u = actL C hs B Q a (actL C hs B Q b u) := by
  simp only [actL_apply, toSobolev_mul]
  exact sobolevBilinOfFinrankLtTwoMulL_assoc (fun x φ ψ w ↦ by simp [hQ]) hs _ _ _

/-- If `Q` and `Q'` commute on the fibres, so do the actions on `H^s` sections. -/
theorem actL_comm (hQ : ∀ x φ ψ w, Q x φ (Q' x ψ w) = Q' x ψ (Q x φ w))
    (a b : SobolevEndomorphismField C hs) (u : B.sobolevSpace s) :
    actL C hs B Q a (actL C hs B Q' b u) = actL C hs B Q' b (actL C hs B Q a u) := by
  rw [actL_apply_eq_flip B Q', actL_apply_eq_flip B Q', actL_apply, actL_apply]
  exact (sobolevBilinOfFinrankLtTwoMulL_assoc (fun x φ w ψ ↦ by simp [hQ]) hs _ _ _).symm

/-- If `Q` is a right action on the fibres, products act by composition in the reverse order. -/
theorem actL_mul_rev (hQ : ∀ x φ ψ w, Q x (φ ∘L ψ) w = Q x ψ (Q x φ w))
    (a b : SobolevEndomorphismField C hs) (u : B.sobolevSpace s) :
    actL C hs B Q (a * b) u = actL C hs B Q b (actL C hs B Q a u) := by
  rw [actL_apply_eq_flip, actL_apply_eq_flip, actL_apply_eq_flip, toSobolev_mul]
  exact (sobolevBilinOfFinrankLtTwoMulL_assoc (fun x w φ ψ ↦ by simp [hQ]) hs _ _ _).symm

end Action

end SobolevEndomorphismField

end TauCeti
