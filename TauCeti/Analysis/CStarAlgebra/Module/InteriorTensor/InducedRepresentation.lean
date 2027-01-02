/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Nondegenerate
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Associator
public import TauCeti.Analysis.CStarAlgebra.Representation.HilbertSum
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.TmulLeft
import TauCeti.Topology.Algebra.Module.Span

/-!
# Induced representations of Hilbert C⋆-modules

Let `E` be a right Hilbert `B`-module and `π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)` a representation of `B` on
a Hilbert space, which is a left action `π.toAdjointableAction` of `B` on the Hilbert `ℂ`-module
`H`. The interior tensor product `E ⊗_B H` is the induced Hilbert space, and every action
`ρ : C →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E` of `C` on `E` by adjointable operators gives the induced
representation `c ↦ ρ c ⊗ 1` of `C` on it (Raeburn–Williams, Chapter 2).

The induced representation is nondegenerate when the action on `E` is, it is functorial and
linear in the bounded intertwiners of representations of `B`, inducing in stages agrees with
inducing once by the interior tensor product, and induction commutes with Hilbert direct sums of
representations.

## Main declarations

* `TauCeti.InteriorTensorProduct.instInnerProductSpace`: `E ⊗_B H` is a Hilbert space, with
  inner product `inner_tmul_tmul_complex` on elementary tensors.
* `TauCeti.InteriorTensorProduct.adjoint_toContinuousLinearMap`: the Hilbert-space adjoint of an
  adjointable operator between such Hilbert spaces is its module adjoint.
* `TauCeti.InteriorTensorProduct.hilbertSpaceSMul`: the scalar multiplication of this Hilbert
  space, a local instance for statements about representations on `E ⊗_B H`, since the
  coefficient action of `ℂ` on `E ⊗_B H` is not definitionally equal to it; the two agree by
  `smul_eq_hilbertSpaceSMul`.
* `NonUnitalStarAlgHom.inducedRepresentation π ρ`: the induced representation of `C` on
  `E ⊗_B H`, nondegenerate when `ρ` is (`isNondegenerate_inducedRepresentation`).
* `TauCeti.InteriorTensorProduct.inducedIntertwiner`: the operator `1 ⊗ S` of a bounded
  intertwiner `S`, with its compatibility with adjoints, composition, linear combinations and the
  induced representations.
* `TauCeti.InteriorTensorProduct.inducedAssociator`: induction in stages, the unitary
  `(E ⊗_B F) ⊗_C H ≅ E ⊗_B (F ⊗_C H)` intertwining the representation induced by `E ⊗_B F` with
  the representation induced by `E` from the one induced by `F`
  (`inducedAssociator_inducedRepresentation`), with `inducedAssociator_tmul_tmul` and
  `inducedAssociator_symm_tmul_tmul`.
* `TauCeti.InteriorTensorProduct.inducedHilbertSumEquiv`: `E ⊗_B (⊕ H i) ≅ ⊕ (E ⊗_B H i)`,
  intertwining the induced representations.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapters 2 and 3.
-/

public section

open MulOpposite
open scoped ComplexOrder InnerProductSpace WithCStarModule

namespace TauCeti

namespace InteriorTensorProduct

open InteriorTensor
open NonUnitalStarAlgHom (rTensorAction rTensorAction_apply)

section InnerProductSpace

variable {B E K K' : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap ℂ K K} {ψ : B →⋆ₙₐ[ℂ] AdjointableMap ℂ K' K'}

/-- The interior tensor product of a Hilbert `B`-module with a `B`–`ℂ` correspondence is a
Hilbert space, with the inner product of its structure of Hilbert `ℂ`-module. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (InteriorTensorProduct E φ) where
  toInner := CStarModule.toInner (A := ℂ) (E := InteriorTensorProduct E φ)
  norm_sq_eq_re_inner x := by
    rw [CStarModule.norm_sq_eq ℂ]
    exact (Complex.re_eq_norm.2 CStarModule.inner_self_nonneg).symm
  conj_inner_symm x y := CStarModule.star_inner y x
  add_left _ _ _ := CStarModule.inner_add_left
  smul_left x y r := by
    rw [CStarModule.inner_smul_left_complex, smul_eq_mul, starRingEnd_apply]

/-- The inner product of the Hilbert space `E ⊗_B K` on elementary tensors:
`⟪x ⊗ y, x' ⊗ y'⟫ = ⟪y, φ ⟨x, x'⟩ y'⟫`. -/
theorem inner_tmul_tmul_complex (x x' : E) (y y' : K) :
    ⟪tmul E φ x y, tmul E φ x' y'⟫_ℂ = ⟪y, φ (unop (inner Bᵐᵒᵖ x x')) y'⟫_ℂ :=
  -- The inner product of `instInnerProductSpace` is that of the Hilbert `ℂ`-module by definition.
  inner_tmul_tmul x x' y y'

/-- The Hilbert-space adjoint of an adjointable operator between interior tensor products over
`ℂ` is its module adjoint. -/
@[simp]
theorem adjoint_toContinuousLinearMap
    (T : AdjointableMap ℂ (InteriorTensorProduct E φ) (InteriorTensorProduct E ψ)) :
    ContinuousLinearMap.adjoint T.toContinuousLinearMap = T.adjoint.toContinuousLinearMap :=
  -- The inner products of `instInnerProductSpace` are those of the Hilbert `ℂ`-modules by
  -- definition, so the module adjoint identity is the Hilbert-space one.
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ T.adjoint_inner_left y x).symm

variable (E φ) in
/-- The adjointable operators of the Hilbert `ℂ`-module `E ⊗_B K` as bounded operators of the
Hilbert space `E ⊗_B K`, as a unital `⋆`-homomorphism. -/
private noncomputable def toOperators :
    AdjointableMap ℂ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) →⋆ₐ[ℂ]
      (InteriorTensorProduct E φ →L[ℂ] InteriorTensorProduct E φ) where
  __ := AdjointableMap.toContinuousLinearMapAlgHom
  map_star' T := by
    -- The field is stated with the underlying function of `toContinuousLinearMapAlgHom`; restate
    -- it with the coercion to use `toContinuousLinearMapAlgHom_apply`.
    change AdjointableMap.toContinuousLinearMapAlgHom (star T) =
      star (AdjointableMap.toContinuousLinearMapAlgHom T)
    rw [AdjointableMap.toContinuousLinearMapAlgHom_apply,
      AdjointableMap.toContinuousLinearMapAlgHom_apply, AdjointableMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, adjoint_toContinuousLinearMap]

private theorem toOperators_apply
    (T : AdjointableMap ℂ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) :
    toOperators E φ T = T.toContinuousLinearMap :=
  AdjointableMap.toContinuousLinearMapAlgHom_apply T

/-- The scalar multiplication of the Hilbert space `E ⊗_B K`, to be used as a local instance of
high priority. The coefficient action `instSMul` of `ℂ` is not definitionally equal to it, and type
class resolution prefers `instSMul`. The structure of Hilbert `ℂ`-module of the Hilbert space
`E ⊗_B K`, used by `NonUnitalStarAlgHom.toAdjointableAction` for representations on `E ⊗_B K`, is
built on this scalar multiplication, so statements about such representations need it. -/
noncomputable abbrev hilbertSpaceSMul : SMul ℂ (InteriorTensorProduct E φ) :=
  SMulZeroClass.toSMul

/-- The coefficient action `c • z` of `ℂ` on `E ⊗_B K`, given by the action of `ℂ` on `K`, is the
scalar multiplication `hilbertSpaceSMul` of the Hilbert space `E ⊗_B K`. -/
theorem smul_eq_hilbertSpaceSMul (c : ℂ) (z : InteriorTensorProduct E φ) :
    c • z = @HSMul.hSMul _ _ _ (@instHSMul _ _ hilbertSpaceSMul) c z := by
  -- Both actions are `ℂ`-linear in the second variable of the inner product.
  refine sub_eq_zero.1 <| (CStarModule.inner_self (A := ℂ)).1 ?_
  rw [CStarModule.inner_sub_right, sub_eq_zero]
  exact CStarModule.inner_smul_right.trans CStarModule.inner_smul_right_complex.symm

end InnerProductSpace

section Induced

variable {B E H : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H))

section

variable {C : Type*} [NonUnitalNonAssocSemiring C] [DistribMulAction ℂ C] [Star C]
  (ρ : C →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E)

/-- **The induced representation** `c ↦ ρ c ⊗ 1` of `C` on the Hilbert space `E ⊗_B H`, for a
representation `π` of `B` on `H` and an action `ρ` of `C` on `E` by adjointable operators. -/
noncomputable def _root_.NonUnitalStarAlgHom.inducedRepresentation :
    C →⋆ₙₐ[ℂ] (InteriorTensorProduct E π.toAdjointableAction →L[ℂ]
      InteriorTensorProduct E π.toAdjointableAction) :=
  NonUnitalStarAlgHom.comp
    (NonUnitalStarAlgHom.ofClass
      ((toOperators E π.toAdjointableAction).comp
        (rTensorStarAlgHom E π.toAdjointableAction))) ρ

theorem _root_.NonUnitalStarAlgHom.inducedRepresentation_apply (c : C) :
    π.inducedRepresentation ρ c = (rTensor π.toAdjointableAction (ρ c)).toContinuousLinearMap := by
  rw [NonUnitalStarAlgHom.inducedRepresentation, NonUnitalStarAlgHom.comp_apply,
    NonUnitalStarAlgHom.coe_ofClass, StarAlgHom.comp_apply, toOperators_apply,
    rTensorStarAlgHom_apply]

@[simp] theorem _root_.NonUnitalStarAlgHom.inducedRepresentation_apply_tmul (c : C) (x : E)
    (y : H) :
    π.inducedRepresentation ρ c (tmul E π.toAdjointableAction x y) =
      tmul E π.toAdjointableAction (ρ c x) y := by
  simp [NonUnitalStarAlgHom.inducedRepresentation_apply]

end

variable {π} in
/-- The induced representation of a nondegenerate action is nondegenerate. -/
theorem _root_.NonUnitalStarAlgHom.isNondegenerate_inducedRepresentation {C : Type*}
    [NonUnitalCStarAlgebra C] {ρ : C →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E}
    (hρ : ρ.IsNondegenerateAction) : (π.inducedRepresentation ρ).IsNondegenerate := by
  rw [NonUnitalStarAlgHom.isNondegenerate_iff_dense, Submodule.dense_iff_topologicalClosure_eq_top]
  set S := Submodule.span ℂ (⋃ c, Set.range (π.inducedRepresentation ρ c))
  refine eq_top_of_tmul_mem S.isClosed_topologicalClosure fun x y ↦ ?_
  rw [← tmulRight_apply]
  refine (tmulRight E π.toAdjointableAction y).continuous.apply_mem_of_dense_span
    (NonUnitalStarAlgHom.isNondegenerateAction_iff_dense.1 hρ) S.isClosed_topologicalClosure ?_ x
  rintro _ ⟨⟨c, e⟩, rfl⟩
  exact S.le_topologicalClosure <| Submodule.subset_span <| Set.mem_iUnion.2 ⟨c, tmul E _ e y,
    (NonUnitalStarAlgHom.inducedRepresentation_apply_tmul π ρ c e y).trans
      (tmulRight_apply _ _).symm⟩

end Induced

section Intertwiner

variable {B E H H' H'' : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] [CompleteSpace H'']
  {π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {π' : B →⋆ₙₐ[ℂ] (H' →L[ℂ] H')}
  {π'' : B →⋆ₙₐ[ℂ] (H'' →L[ℂ] H'')}

open NonUnitalStarAlgHom (equivContinuousLinearMapComplex_symm_comp_toAdjointableAction)

variable (E) in
/-- **The operator `1 ⊗ S`** of a bounded intertwiner `S` of representations of `B`, between the
induced Hilbert spaces. -/
noncomputable def inducedIntertwiner (S : H →L[ℂ] H') (hS : ∀ b, S.comp (π b) = (π' b).comp S) :
    InteriorTensorProduct E π.toAdjointableAction →L[ℂ]
      InteriorTensorProduct E π'.toAdjointableAction :=
  (lTensor E
    (equivContinuousLinearMapComplex_symm_comp_toAdjointableAction hS)).toContinuousLinearMap

/-- `1 ⊗ S` is the operator `lTensor` of the intertwiner `S` of the left actions. -/
theorem inducedIntertwiner_eq (S : H →L[ℂ] H') (hS : ∀ b, S.comp (π b) = (π' b).comp S) :
    inducedIntertwiner E S hS = (lTensor E
      (equivContinuousLinearMapComplex_symm_comp_toAdjointableAction hS)).toContinuousLinearMap :=
  (rfl)

@[simp] theorem inducedIntertwiner_tmul (S : H →L[ℂ] H')
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) (x : E) (y : H) :
    inducedIntertwiner E S hS (tmul E _ x y) = tmul E _ x (S y) := by
  simp [inducedIntertwiner]

/-- `‖1 ⊗ S‖ ≤ ‖S‖`. -/
theorem norm_inducedIntertwiner_le (S : H →L[ℂ] H') (hS : ∀ b, S.comp (π b) = (π' b).comp S) :
    ‖inducedIntertwiner E S hS‖ ≤ ‖S‖ :=
  (norm_lTensor_le (equivContinuousLinearMapComplex_symm_comp_toAdjointableAction hS)).trans_eq
    (AdjointableMap.equivContinuousLinearMapComplex.symm.norm_map S)

/-- `(1 ⊗ S)† = 1 ⊗ S†`. -/
@[simp] theorem adjoint_inducedIntertwiner (S : H →L[ℂ] H')
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) :
    ContinuousLinearMap.adjoint (inducedIntertwiner E S hS) =
      inducedIntertwiner E (ContinuousLinearMap.adjoint S)
        (ContinuousLinearMap.adjoint_comp_eq_comp_adjoint hS) := by
  rw [inducedIntertwiner_eq, inducedIntertwiner_eq, adjoint_toContinuousLinearMap]
  simp only [adjoint_lTensor, AdjointableMap.adjoint_equivContinuousLinearMapComplex_symm]

@[simp] theorem inducedIntertwiner_id :
    inducedIntertwiner E (ContinuousLinearMap.id ℂ H) (π := π) (π' := π) (fun _ ↦ by
      rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]) =
      ContinuousLinearMap.id ℂ _ := by
  ext x y
  simp

@[simp] theorem inducedIntertwiner_zero :
    inducedIntertwiner E (0 : H →L[ℂ] H') (π := π) (π' := π') (fun _ ↦ by simp) = 0 := by
  ext x y
  simp

/-- `1 ⊗ (T S) = (1 ⊗ T) (1 ⊗ S)`. -/
theorem inducedIntertwiner_comp {T : H' →L[ℂ] H''} {S : H →L[ℂ] H'}
    (hT : ∀ b, T.comp (π' b) = (π'' b).comp T) (hS : ∀ b, S.comp (π b) = (π' b).comp S)
    (hTS : ∀ b, (T.comp S).comp (π b) = (π'' b).comp (T.comp S)) :
    inducedIntertwiner E (T.comp S) hTS =
      (inducedIntertwiner E T hT).comp (inducedIntertwiner E S hS) := by
  ext x y
  simp

/-- `1 ⊗ (S + S') = 1 ⊗ S + 1 ⊗ S'`. -/
theorem inducedIntertwiner_add {S S' : H →L[ℂ] H'}
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) (hS' : ∀ b, S'.comp (π b) = (π' b).comp S')
    (h : ∀ b, (S + S').comp (π b) = (π' b).comp (S + S')) :
    inducedIntertwiner E (S + S') h = inducedIntertwiner E S hS + inducedIntertwiner E S' hS' := by
  ext x y
  simp [tmul_add]

/-- `1 ⊗ (-S) = -(1 ⊗ S)`. -/
theorem inducedIntertwiner_neg {S : H →L[ℂ] H'} (hS : ∀ b, S.comp (π b) = (π' b).comp S)
    (h : ∀ b, (-S).comp (π b) = (π' b).comp (-S)) :
    inducedIntertwiner E (-S) h = -inducedIntertwiner E S hS := by
  ext x y
  simp [tmul_neg]

/-- `1 ⊗ (S - S') = 1 ⊗ S - 1 ⊗ S'`. -/
theorem inducedIntertwiner_sub {S S' : H →L[ℂ] H'}
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) (hS' : ∀ b, S'.comp (π b) = (π' b).comp S')
    (h : ∀ b, (S - S').comp (π b) = (π' b).comp (S - S')) :
    inducedIntertwiner E (S - S') h = inducedIntertwiner E S hS - inducedIntertwiner E S' hS' := by
  ext x y
  simp [tmul_sub]

attribute [local instance high] hilbertSpaceSMul in
/-- `1 ⊗ (c S) = c (1 ⊗ S)`. -/
theorem inducedIntertwiner_smul (c : ℂ) {S : H →L[ℂ] H'}
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) (h : ∀ b, (c • S).comp (π b) = (π' b).comp (c • S)) :
    inducedIntertwiner E (c • S) h = c • inducedIntertwiner E S hS := by
  ext x y
  simp [tmul_smul]

/-- `1 ⊗ S` intertwines the induced representations. -/
theorem inducedIntertwiner_comp_inducedRepresentation [CompleteSpace E] {C : Type*}
    [NonUnitalNonAssocSemiring C] [DistribMulAction ℂ C] [Star C]
    (ρ : C →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E) {S : H →L[ℂ] H'}
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) (c : C) :
    (inducedIntertwiner E S hS).comp (π.inducedRepresentation ρ c) =
      (π'.inducedRepresentation ρ c).comp (inducedIntertwiner E S hS) := by
  ext x y
  simp

end Intertwiner

section Stages

variable {B C D E F H : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NonUnitalNonAssocSemiring D] [DistribMulAction ℂ D] [Star D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : C →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F)

section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {σ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)} {V : InteriorTensorProduct F π.toAdjointableAction ≃ₗᵢ[ℂ] K}

/-- A unitary `F ⊗_C H ≅ K` of Hilbert spaces, as a unitary of Hilbert `ℂ`-modules. -/
private noncomputable def toCStarModuleUnitary
    (V : InteriorTensorProduct F π.toAdjointableAction ≃ₗᵢ[ℂ] K) :
    CStarModuleUnitary ℂ (InteriorTensorProduct F π.toAdjointableAction) K where
  toLinearIsometryEquiv := V
  -- The inner products of the Hilbert spaces `F ⊗_C H` and `K` are those of their structures of
  -- Hilbert `ℂ`-module by definition.
  inner_map_map' := V.inner_map_map

omit [PartialOrder B] [StarOrderedRing B] in
private theorem comp_rTensorAction_of_apply
    (hV : ∀ b z, V (rTensorAction φ π.toAdjointableAction b z) = σ b (V z)) (b : B) :
    (toCStarModuleUnitary π V).toAdjointableMap.comp (rTensorAction φ π.toAdjointableAction b) =
      (σ.toAdjointableAction b).comp (toCStarModuleUnitary π V).toAdjointableMap :=
  AdjointableMap.ext fun z ↦ by simpa [toCStarModuleUnitary] using hV b z

variable (E) in
/-- The unitary `(E ⊗_B F) ⊗_C H ≅ E ⊗_B K` given by a unitary `V : F ⊗_C H ≅ K` onto a Hilbert
space that carries the action of `B` on `F ⊗_C H` to a representation `σ`. -/
private noncomputable def stagesEquiv
    (hV : ∀ b z, V (rTensorAction φ π.toAdjointableAction b z) = σ b (V z)) :
    InteriorTensorProduct (InteriorTensorProduct E φ) π.toAdjointableAction ≃ₗᵢ[ℂ]
      InteriorTensorProduct E σ.toAdjointableAction :=
  (associator E φ π.toAdjointableAction).toLinearIsometryEquiv.trans
    (lTensorUnitary E (comp_rTensorAction_of_apply π φ hV)).toLinearIsometryEquiv

omit [CompleteSpace E] in
private theorem stagesEquiv_tmul_tmul
    (hV : ∀ b z, V (rTensorAction φ π.toAdjointableAction b z) = σ b (V z)) (x : E) (y : F)
    (z : H) :
    stagesEquiv E π φ hV (tmul _ π.toAdjointableAction (tmul E φ x y) z) =
      tmul E σ.toAdjointableAction x (V (tmul F π.toAdjointableAction y z)) := by
  simp [stagesEquiv, toCStarModuleUnitary]

private theorem stagesEquiv_inducedRepresentation
    (hV : ∀ b z, V (rTensorAction φ π.toAdjointableAction b z) = σ b (V z))
    (ρ : D →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E) (d : D)
    (w : InteriorTensorProduct (InteriorTensorProduct E φ) π.toAdjointableAction) :
    stagesEquiv E π φ hV (π.inducedRepresentation (rTensorAction ρ φ) d w) =
      σ.inducedRepresentation ρ d (stagesEquiv E π φ hV w) := by
  have h : (stagesEquiv E π φ hV : _ →L[ℂ] _).comp
        (π.inducedRepresentation (rTensorAction ρ φ) d) =
      (σ.inducedRepresentation ρ d).comp (stagesEquiv E π φ hV : _ →L[ℂ] _) :=
    ext_tmul_tmul fun x y z ↦ by simp [stagesEquiv_tmul_tmul]
  exact congr($h w)

end

attribute [local instance high] hilbertSpaceSMul in
variable (E) in
/-- **Induction in stages**: the unitary `(E ⊗_B F) ⊗_C H ≅ E ⊗_B (F ⊗_C H)`,
`(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`, from the space of the representation induced from `π` by `E ⊗_B F`
to the space of the representation induced by `E` from `π.inducedRepresentation φ`. -/
noncomputable def inducedAssociator :
    InteriorTensorProduct (InteriorTensorProduct E φ) π.toAdjointableAction ≃ₗᵢ[ℂ]
      InteriorTensorProduct E (π.inducedRepresentation φ).toAdjointableAction :=
  stagesEquiv E π φ (V := .refl ℂ _) fun b z ↦ by
    simp [NonUnitalStarAlgHom.inducedRepresentation_apply, rTensorAction_apply]

attribute [local instance high] hilbertSpaceSMul in
omit [CompleteSpace E] in
@[simp] theorem inducedAssociator_tmul_tmul (x : E) (y : F) (z : H) :
    inducedAssociator E π φ (tmul _ π.toAdjointableAction (tmul E φ x y) z) =
      tmul E (π.inducedRepresentation φ).toAdjointableAction x
        (tmul F π.toAdjointableAction y z) :=
  stagesEquiv_tmul_tmul π φ _ x y z

attribute [local instance high] hilbertSpaceSMul in
omit [CompleteSpace E] in
@[simp] theorem inducedAssociator_symm_tmul_tmul (x : E) (y : F) (z : H) :
    (inducedAssociator E π φ).symm (tmul E (π.inducedRepresentation φ).toAdjointableAction x
        (tmul F π.toAdjointableAction y z)) =
      tmul _ π.toAdjointableAction (tmul E φ x y) z := by
  rw [LinearIsometryEquiv.symm_apply_eq, inducedAssociator_tmul_tmul]

variable {π φ} in
/-- **Induction in stages**: `inducedAssociator` intertwines the representation induced from `π`
by `E ⊗_B F` with the representation induced by `E` from the representation of `B` induced from
`π` by `F`. -/
theorem inducedAssociator_inducedRepresentation (ρ : D →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E) (d : D)
    (w : InteriorTensorProduct (InteriorTensorProduct E φ) π.toAdjointableAction) :
    inducedAssociator E π φ (π.inducedRepresentation (rTensorAction ρ φ) d w) =
      (π.inducedRepresentation φ).inducedRepresentation ρ d (inducedAssociator E π φ w) :=
  stagesEquiv_inducedRepresentation π φ _ ρ d w

end Stages

section HilbertSum

variable {B E ι : Type*} {H : ι → Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  (π : ∀ i, B →⋆ₙₐ[ℂ] (H i →L[ℂ] H i))

open NonUnitalStarAlgHom (evalCLM_comp_hilbertSum_apply
  hilbertSum_apply_comp_singleContinuousLinearMap)

variable (E) in
private noncomputable def inducedSingle [DecidableEq ι] (i : ι) :
    InteriorTensorProduct E (π i).toAdjointableAction →L[ℂ]
      InteriorTensorProduct E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction :=
  inducedIntertwiner E (lp.singleContinuousLinearMap ℂ H 2 i)
    fun b ↦ (hilbertSum_apply_comp_singleContinuousLinearMap π b i).symm

private theorem adjoint_inducedSingle [DecidableEq ι] (i : ι) :
    ContinuousLinearMap.adjoint (inducedSingle E π i) =
      inducedIntertwiner E (lp.evalCLM ℂ H 2 i) (evalCLM_comp_hilbertSum_apply π · i) := by
  rw [inducedSingle, adjoint_inducedIntertwiner]
  congr 1
  exact lp.adjoint_singleContinuousLinearMap i

private theorem inner_inducedSingle [DecidableEq ι] (i j : ι)
    (z : InteriorTensorProduct E (π i).toAdjointableAction)
    (w : InteriorTensorProduct E (π j).toAdjointableAction) :
    inner ℂ (inducedSingle E π i z) (inducedSingle E π j w) =
      inner ℂ z (inducedIntertwiner E (lp.evalCLM ℂ H 2 i)
        (evalCLM_comp_hilbertSum_apply π · i) (inducedSingle E π j w)) := by
  rw [← adjoint_inducedSingle, ContinuousLinearMap.adjoint_inner_right]

private theorem isHilbertSum_inducedSingle [DecidableEq ι] :
    IsHilbertSum ℂ (fun i ↦ InteriorTensorProduct E (π i).toAdjointableAction)
      (fun i ↦ LinearMap.isometryOfInner (inducedSingle E π i).toLinearMap fun z w ↦ by
        have h : (inducedIntertwiner E (lp.evalCLM ℂ H 2 i)
            (evalCLM_comp_hilbertSum_apply π · i)).comp (inducedSingle E π i) =
              ContinuousLinearMap.id ℂ _ := by
          ext x y
          simp [inducedSingle]
        exact (inner_inducedSingle π i i z w).trans (congrArg (inner ℂ z) congr($h w))) := by
  refine IsHilbertSum.mk (fun i j hij z w ↦ ?_) ?_
  · have h : (inducedIntertwiner E (lp.evalCLM ℂ H 2 i)
        (evalCLM_comp_hilbertSum_apply π · i)).comp (inducedSingle E π j) = 0 := by
      ext x y
      simp [inducedSingle, hij]
    exact (inner_inducedSingle π i j z w).trans
      ((congrArg (inner ℂ z) congr($h w)).trans (inner_zero_right _))
  · set V := ⨆ i, LinearMap.range (inducedSingle E π i).toLinearMap
    refine (eq_top_of_tmul_mem V.isClosed_topologicalClosure fun x ξ ↦ ?_).ge
    have h : HasSum (fun i ↦ tmul E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction x
        (lp.single 2 i (ξ i))) (tmul E _ x ξ) := by
      simpa only [AdjointableMap.toContinuousLinearMap_apply, tmulLeft_apply] using
        (lp.hasSum_single ENNReal.ofNat_ne_top ξ).mapL
          (tmulLeft (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction x).toContinuousLinearMap
    refine V.isClosed_topologicalClosure.mem_of_tendsto h (.of_forall fun s ↦ ?_)
    refine sum_mem fun i _ ↦ V.le_topologicalClosure (Submodule.mem_iSup_of_mem i ?_)
    exact ⟨tmul E _ x (ξ i), by simp [inducedSingle]⟩

variable (E) in
/-- **Induction commutes with Hilbert direct sums**: `E ⊗_B (⊕ H i) ≅ ⊕ (E ⊗_B H i)`,
`x ⊗ ξ ↦ (x ⊗ ξ i)ᵢ`. -/
noncomputable def inducedHilbertSumEquiv :
    InteriorTensorProduct E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction ≃ₗᵢ[ℂ]
      lp (fun i ↦ InteriorTensorProduct E (π i).toAdjointableAction) 2 :=
  letI := Classical.decEq ι
  (isHilbertSum_inducedSingle π).linearIsometryEquiv

/-- The inverse of `inducedHilbertSumEquiv` on the `i`-th summand is `1 ⊗ singleᵢ`. -/
theorem inducedHilbertSumEquiv_symm_single [DecidableEq ι] (i : ι)
    (w : InteriorTensorProduct E (π i).toAdjointableAction) :
    (inducedHilbertSumEquiv E π).symm (lp.single 2 i w) =
      inducedIntertwiner E (lp.singleContinuousLinearMap ℂ H 2 i)
        (fun b ↦ (hilbertSum_apply_comp_singleContinuousLinearMap π b i).symm) w := by
  have h := (isHilbertSum_inducedSingle (E := E) π).linearIsometryEquiv_symm_apply_single (i := i) w
  rw [LinearMap.coe_isometryOfInner, ContinuousLinearMap.coe_coe, inducedSingle] at h
  dsimp only [inducedHilbertSumEquiv]
  convert h

@[simp] theorem inducedHilbertSumEquiv_symm_single_tmul [DecidableEq ι] (i : ι) (x : E)
    (y : H i) :
    (inducedHilbertSumEquiv E π).symm (lp.single 2 i (tmul E _ x y)) =
      tmul E _ x (lp.single 2 i y) := by
  rw [inducedHilbertSumEquiv_symm_single, inducedIntertwiner_tmul,
    lp.singleContinuousLinearMap_apply]

/-- The `i`-th coordinate of `inducedHilbertSumEquiv` is `1 ⊗ evalᵢ`. -/
theorem inducedHilbertSumEquiv_apply
    (z : InteriorTensorProduct E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction)
    (i : ι) :
    inducedHilbertSumEquiv E π z i =
      inducedIntertwiner E (lp.evalCLM ℂ H 2 i)
        (evalCLM_comp_hilbertSum_apply π · i) z := by
  classical
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [← lp.inner_single_left (𝕜 := ℂ) i w (inducedHilbertSumEquiv E π z), ← adjoint_inducedSingle,
    ContinuousLinearMap.adjoint_inner_right,
    ← (inducedHilbertSumEquiv E π).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    inducedHilbertSumEquiv_symm_single, inducedSingle]

@[simp] theorem inducedHilbertSumEquiv_tmul (x : E) (ξ : lp H 2) (i : ι) :
    inducedHilbertSumEquiv E π (tmul E _ x ξ) i = tmul E _ x (ξ i) := by
  simp [inducedHilbertSumEquiv_apply]

/-- `inducedHilbertSumEquiv` intertwines the representation induced from the direct sum with the
direct sum of the induced representations. -/
theorem inducedHilbertSumEquiv_inducedRepresentation [CompleteSpace E] {C : Type*}
    [NonUnitalCStarAlgebra C] (ρ : C →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E) (c : C)
    (z : InteriorTensorProduct E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction) :
    inducedHilbertSumEquiv E π
        ((NonUnitalStarAlgHom.hilbertSum π).inducedRepresentation ρ c z) =
      NonUnitalStarAlgHom.hilbertSum
        (fun i ↦ (π i).inducedRepresentation ρ) c
        (inducedHilbertSumEquiv E π z) := by
  ext i
  rw [NonUnitalStarAlgHom.hilbertSum_apply_apply, inducedHilbertSumEquiv_apply,
    inducedHilbertSumEquiv_apply]
  exact congr($(inducedIntertwiner_comp_inducedRepresentation ρ
    (evalCLM_comp_hilbertSum_apply π · i) c) z)

end HilbertSum

end InteriorTensorProduct

end TauCeti
