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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Induced representations of Hilbert C⋆-modules

Let `E` be a right Hilbert `B`-module and `π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)` a representation of `B` on
a Hilbert space, which is a left action `π.toAdjointableAction` of `B` on the Hilbert `ℂ`-module
`H`. The interior tensor product `E ⊗_B H` is the induced Hilbert space, and every action
`ρ : C →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E` of `C` on `E` by adjointable operators gives the induced
representation `c ↦ ρ c ⊗ 1` of `C` on it (Raeburn–Williams, Chapter 2).

The induced representation is nondegenerate when the action on `E` is, it is functorial in the
bounded intertwiners of representations of `B`, induction in stages is given by the associativity
of interior tensor products, and induction commutes with Hilbert direct sums of representations.

## Main declarations

* `TauCeti.InteriorTensorProduct.instInnerProductSpace`: `E ⊗_B H` is a Hilbert space.
* `NonUnitalStarAlgHom.toAdjointableAction`: a representation on a Hilbert space as a left action
  by adjointable operators.
* `TauCeti.InteriorTensorProduct.inducedRepresentation π ρ`: the induced representation of `C` on
  `E ⊗_B H`.
* `TauCeti.InteriorTensorProduct.isNondegenerate_inducedRepresentation`: it is nondegenerate when
  `ρ` is.
* `TauCeti.InteriorTensorProduct.inducedIntertwiner`: the operator `1 ⊗ S` of a bounded
  intertwiner `S`, with its compatibility with adjoints, composition and the induced
  representations.
* `TauCeti.InteriorTensorProduct.associator_inducedRepresentation`: induction in stages, the
  associativity unitary `(E ⊗_B F) ⊗_C H ≅ E ⊗_B (F ⊗_C H)` intertwines the induced
  representations.
* `TauCeti.InteriorTensorProduct.inducedHilbertSumEquiv`: `E ⊗_B (⊕ H i) ≅ ⊕ (E ⊗_B H i)`,
  intertwining the induced representations.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapters 2 and 3.
-/

public section

open MulOpposite
open scoped ComplexOrder WithCStarModule

namespace NonUnitalStarAlgHom

variable {B H : Type*} [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A representation of `B` on a Hilbert space `H`, as a left action of `B` on the Hilbert
`ℂ`-module `H` by adjointable operators. -/
noncomputable def toAdjointableAction (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    B →⋆ₙₐ[ℂ] TauCeti.AdjointableMap ℂ H H :=
  NonUnitalStarAlgHom.comp
    (NonUnitalStarAlgHom.ofClass
      (TauCeti.AdjointableMap.starAlgEquivContinuousLinearMapComplex (H := H)).symm) π

@[simp] theorem toAdjointableAction_apply_apply (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (b : B) (x : H) :
    π.toAdjointableAction b x = π b x :=
  TauCeti.AdjointableMap.starAlgEquivContinuousLinearMapComplex_symm_apply (π b) x

end NonUnitalStarAlgHom

namespace TauCeti

namespace InteriorTensorProduct

open InteriorTensor
open NonUnitalStarAlgHom (rTensorAction rTensorAction_apply)

section InnerProductSpace

variable {B E K : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {φ : B →⋆ₙₐ[ℂ] AdjointableMap ℂ K K}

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

variable (E φ) in
/-- The adjointable operators of the Hilbert `ℂ`-module `E ⊗_B K` as bounded operators of the
Hilbert space `E ⊗_B K`, as a unital `⋆`-homomorphism. -/
private noncomputable def toOperators :
    AdjointableMap ℂ (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) →⋆ₐ[ℂ]
      (InteriorTensorProduct E φ →L[ℂ] InteriorTensorProduct E φ) where
  __ := AdjointableMap.toContinuousLinearMapAlgHom
  map_star' T := by
    change AdjointableMap.toContinuousLinearMapAlgHom (star T) =
      star (AdjointableMap.toContinuousLinearMapAlgHom T)
    rw [AdjointableMap.toContinuousLinearMapAlgHom_apply,
      AdjointableMap.toContinuousLinearMapAlgHom_apply]
    exact (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ T.adjoint_inner_left y x

end InnerProductSpace

section Induced

variable {B C E H : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NonUnitalCStarAlgebra C]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : C →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E)

/-- **The induced representation** `c ↦ ρ c ⊗ 1` of `C` on the Hilbert space `E ⊗_B H`, for a
representation `π` of `B` on `H` and an action `ρ` of `C` on `E` by adjointable operators. -/
noncomputable def inducedRepresentation :
    C →⋆ₙₐ[ℂ] (InteriorTensorProduct E π.toAdjointableAction →L[ℂ]
      InteriorTensorProduct E π.toAdjointableAction) :=
  NonUnitalStarAlgHom.comp
    (NonUnitalStarAlgHom.ofClass
      ((toOperators E π.toAdjointableAction).comp
        (rTensorStarAlgHom E π.toAdjointableAction))) ρ

theorem inducedRepresentation_apply (c : C) :
    inducedRepresentation π ρ c =
      (rTensor π.toAdjointableAction (ρ c)).toContinuousLinearMap := by
  change AdjointableMap.toContinuousLinearMapAlgHom
    (rTensorStarAlgHom E π.toAdjointableAction (ρ c)) = _
  rw [rTensorStarAlgHom_apply, AdjointableMap.toContinuousLinearMapAlgHom_apply]

@[simp] theorem inducedRepresentation_apply_tmul (c : C) (x : E) (y : H) :
    inducedRepresentation π ρ c (tmul E π.toAdjointableAction x y) =
      tmul E π.toAdjointableAction (ρ c x) y := by
  simp [inducedRepresentation_apply]

variable {π ρ}

/-- The induced representation of a nondegenerate action is nondegenerate. -/
theorem isNondegenerate_inducedRepresentation (hρ : ρ.IsNondegenerateAction) :
    (inducedRepresentation π ρ).IsNondegenerate := by
  rw [NonUnitalStarAlgHom.isNondegenerate_iff_dense,
    Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  set S := Submodule.span ℂ (⋃ c, Set.range (inducedRepresentation π ρ c))
  refine (topologicalClosure_span_range_tmul E _).ge.trans
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) S.isClosed_topologicalClosure)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  refine map_mem_closure (f := fun x ↦ tmul E π.toAdjointableAction x y) (by fun_prop)
    (NonUnitalStarAlgHom.isNondegenerateAction_iff_dense.1 hρ x) fun z hz ↦ ?_
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨c, e⟩, rfl⟩ := hz
    exact Submodule.subset_span
      (Set.mem_iUnion.2 ⟨c, tmul E _ e y, inducedRepresentation_apply_tmul π ρ c e y⟩)
  | zero =>
    change tmul E π.toAdjointableAction 0 y ∈ S
    rw [zero_tmul]
    exact S.zero_mem
  | add a b _ _ ha hb =>
    change tmul E π.toAdjointableAction (a + b) y ∈ S
    rw [add_tmul]
    exact S.add_mem ha hb
  | smul r a _ ha =>
    change tmul E π.toAdjointableAction (r • a) y ∈ S
    rw [← smul_tmul']
    exact S.smul_mem r ha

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

omit [PartialOrder B] [StarOrderedRing B] in
/-- The adjoint of an intertwiner of representations intertwines them in the other direction. -/
theorem adjoint_comp_eq_comp_adjoint_of_intertwines {S : H →L[ℂ] H'}
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) (b : B) :
    (ContinuousLinearMap.adjoint S).comp (π' b) =
      (π b).comp (ContinuousLinearMap.adjoint S) := by
  have h := congr(ContinuousLinearMap.adjoint $(hS (star b)))
  simpa only [ContinuousLinearMap.adjoint_comp, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint] using h.symm

omit [PartialOrder B] [StarOrderedRing B] in
private theorem comp_toAdjointableAction {S : H →L[ℂ] H'}
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) (b : B) :
    (AdjointableMap.equivContinuousLinearMapComplex.symm S).comp (π.toAdjointableAction b) =
      (π'.toAdjointableAction b).comp (AdjointableMap.equivContinuousLinearMapComplex.symm S) :=
  AdjointableMap.ext fun x ↦ by simpa using congr($(hS b) x)

variable (E) in
/-- **The operator `1 ⊗ S`** of a bounded intertwiner `S` of representations of `B`, between the
induced Hilbert spaces. -/
noncomputable def inducedIntertwiner (S : H →L[ℂ] H') (hS : ∀ b, S.comp (π b) = (π' b).comp S) :
    InteriorTensorProduct E π.toAdjointableAction →L[ℂ]
      InteriorTensorProduct E π'.toAdjointableAction :=
  (lTensor E (comp_toAdjointableAction hS)).toContinuousLinearMap

@[simp] theorem inducedIntertwiner_tmul (S : H →L[ℂ] H')
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) (x : E) (y : H) :
    inducedIntertwiner E S hS (tmul E _ x y) = tmul E _ x (S y) := by
  simp [inducedIntertwiner]

/-- `‖1 ⊗ S‖ ≤ ‖S‖`. -/
theorem norm_inducedIntertwiner_le (S : H →L[ℂ] H') (hS : ∀ b, S.comp (π b) = (π' b).comp S) :
    ‖inducedIntertwiner E S hS‖ ≤ ‖S‖ :=
  (norm_lTensor_le (comp_toAdjointableAction hS)).trans_eq
    (AdjointableMap.equivContinuousLinearMapComplex.symm.norm_map S)

/-- `(1 ⊗ S)† = 1 ⊗ S†`. -/
@[simp] theorem adjoint_inducedIntertwiner (S : H →L[ℂ] H')
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) :
    ContinuousLinearMap.adjoint (inducedIntertwiner E S hS) =
      inducedIntertwiner E (ContinuousLinearMap.adjoint S)
        (adjoint_comp_eq_comp_adjoint_of_intertwines hS) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun z w ↦ ?_).symm
  have h : (lTensor E (comp_toAdjointableAction hS)).adjoint =
      lTensor E (comp_toAdjointableAction (adjoint_comp_eq_comp_adjoint_of_intertwines hS)) := by
    simp only [adjoint_lTensor, AdjointableMap.adjoint_equivContinuousLinearMapComplex_symm]
  exact (congrArg (fun T ↦ inner ℂ (T z) w) h.symm).trans
    ((lTensor E (comp_toAdjointableAction hS)).adjoint_inner_left w z)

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
theorem inducedIntertwiner_comp (T : H' →L[ℂ] H'') (S : H →L[ℂ] H')
    (hT : ∀ b, T.comp (π' b) = (π'' b).comp T) (hS : ∀ b, S.comp (π b) = (π' b).comp S) :
    (inducedIntertwiner E T hT).comp (inducedIntertwiner E S hS) =
      inducedIntertwiner E (T.comp S) (π := π) (π' := π'') (fun b ↦ by
        rw [ContinuousLinearMap.comp_assoc, hS, ← ContinuousLinearMap.comp_assoc, hT,
          ContinuousLinearMap.comp_assoc]) := by
  ext x y
  simp

/-- `1 ⊗ S` intertwines the induced representations. -/
theorem inducedIntertwiner_comp_inducedRepresentation [CompleteSpace E] {C : Type*}
    [NonUnitalCStarAlgebra C] (ρ : C →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E) {S : H →L[ℂ] H'}
    (hS : ∀ b, S.comp (π b) = (π' b).comp S) (c : C) :
    (inducedIntertwiner E S hS).comp (inducedRepresentation π ρ c) =
      (inducedRepresentation π' ρ c).comp (inducedIntertwiner E S hS) := by
  ext x y
  simp

end Intertwiner

section Stages

variable {B C D E F H : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NonUnitalCStarAlgebra D] [PartialOrder D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Cᵐᵒᵖ F] [CStarModule Cᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : B →⋆ₙₐ[ℂ] AdjointableMap Cᵐᵒᵖ F F) (π : C →⋆ₙₐ[ℂ] (H →L[ℂ] H))

omit [PartialOrder B] [StarOrderedRing B] in
/-- The adjointable action `rTensorAction φ π` of `B` on `F ⊗_C H` consists of the operators of
the representation induced from `π` by `F`. -/
theorem toContinuousLinearMap_rTensorAction (b : B) :
    (rTensorAction φ π.toAdjointableAction b).toContinuousLinearMap =
      inducedRepresentation π φ b := by
  rw [rTensorAction_apply, inducedRepresentation_apply]

omit [PartialOrder D] in
/-- **Induction in stages**: the associativity unitary `(E ⊗_B F) ⊗_C H ≅ E ⊗_B (F ⊗_C H)`
intertwines the representation induced from `π` by `E ⊗_B F` with the representation induced by
`E` from the representation of `B` induced from `π` by `F`. -/
theorem associator_inducedRepresentation [CompleteSpace E]
    (ρ : D →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E) (d : D)
    (w : InteriorTensorProduct (InteriorTensorProduct E φ) π.toAdjointableAction) :
    associator E φ π.toAdjointableAction (inducedRepresentation π (rTensorAction ρ φ) d w) =
      rTensor (rTensorAction φ π.toAdjointableAction) (ρ d)
        (associator E φ π.toAdjointableAction w) := by
  simp only [inducedRepresentation_apply, rTensorAction_apply,
    AdjointableMap.toContinuousLinearMap_apply]
  exact associator_rTensor_rTensor (ρ d) w

end Stages

section HilbertSum

variable {B E ι : Type*} {H : ι → Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  (π : ∀ i, B →⋆ₙₐ[ℂ] (H i →L[ℂ] H i))

omit [PartialOrder B] [StarOrderedRing B] in
private theorem single_intertwines [DecidableEq ι] (i : ι) (b : B) :
    (lp.singleContinuousLinearMap ℂ H 2 i).comp (π i b) =
      (NonUnitalStarAlgHom.hilbertSum π b).comp (lp.singleContinuousLinearMap ℂ H 2 i) := by
  ext1 ξ
  simp

omit [PartialOrder B] [StarOrderedRing B] in
private theorem eval_intertwines (i : ι) (b : B) :
    (lp.evalCLM ℂ H 2 i).comp (NonUnitalStarAlgHom.hilbertSum π b) =
      (π i b).comp (lp.evalCLM ℂ H 2 i) :=
  NonUnitalStarAlgHom.evalCLM_comp_hilbertSum_apply π b i

variable (E) in
private noncomputable def inducedSingle [DecidableEq ι] (i : ι) :
    InteriorTensorProduct E (π i).toAdjointableAction →L[ℂ]
      InteriorTensorProduct E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction :=
  inducedIntertwiner E (lp.singleContinuousLinearMap ℂ H 2 i) (single_intertwines π i)

private theorem adjoint_inducedSingle [DecidableEq ι] (i : ι) :
    ContinuousLinearMap.adjoint (inducedSingle E π i) =
      inducedIntertwiner E (lp.evalCLM ℂ H 2 i) (eval_intertwines π i) := by
  rw [inducedSingle, adjoint_inducedIntertwiner]
  congr 1
  exact lp.adjoint_singleContinuousLinearMap i

private theorem inner_inducedSingle [DecidableEq ι] (i j : ι)
    (z : InteriorTensorProduct E (π i).toAdjointableAction)
    (w : InteriorTensorProduct E (π j).toAdjointableAction) :
    inner ℂ (inducedSingle E π i z) (inducedSingle E π j w) =
      inner ℂ z (inducedIntertwiner E (lp.evalCLM ℂ H 2 i) (eval_intertwines π i)
        (inducedSingle E π j w)) := by
  rw [← adjoint_inducedSingle, ContinuousLinearMap.adjoint_inner_right]

private theorem isHilbertSum_inducedSingle [DecidableEq ι] :
    IsHilbertSum ℂ (fun i ↦ InteriorTensorProduct E (π i).toAdjointableAction)
      (fun i ↦ LinearMap.isometryOfInner (inducedSingle E π i).toLinearMap fun z w ↦ by
        have h : (inducedIntertwiner E (lp.evalCLM ℂ H 2 i) (eval_intertwines π i)).comp
            (inducedSingle E π i) = ContinuousLinearMap.id ℂ _ := by
          ext x y
          simp [inducedSingle]
        exact (inner_inducedSingle π i i z w).trans (congrArg (inner ℂ z) congr($h w))) := by
  refine IsHilbertSum.mk (fun i j hij z w ↦ ?_) ?_
  · have h : (inducedIntertwiner E (lp.evalCLM ℂ H 2 i) (eval_intertwines π i)).comp
        (inducedSingle E π j) = 0 := by
      ext x y
      simp [inducedSingle, hij]
    exact (inner_inducedSingle π i j z w).trans
      ((congrArg (inner ℂ z) congr($h w)).trans (inner_zero_right _))
  · set V := ⨆ i, LinearMap.range (inducedSingle E π i).toLinearMap
    refine (topologicalClosure_span_range_tmul E _).ge.trans
      (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        V.isClosed_topologicalClosure)
    rintro _ ⟨⟨x, ξ⟩, rfl⟩
    have h : HasSum (fun i ↦ tmul E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction x
        (lp.single 2 i (ξ i))) (tmul E _ x ξ) :=
      (lp.hasSum_single ENNReal.ofNat_ne_top ξ).map
        (AddMonoidHom.mk' (tmul E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction x)
          (tmul_add x)) (by
            change Continuous fun y ↦
              tmul E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction x y
            fun_prop)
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

/-- The `i`-th coordinate of `inducedHilbertSumEquiv` is `1 ⊗ evalᵢ`. -/
theorem inducedHilbertSumEquiv_apply
    (z : InteriorTensorProduct E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction)
    (i : ι) :
    inducedHilbertSumEquiv E π z i =
      inducedIntertwiner E (lp.evalCLM ℂ H 2 i)
        (fun b ↦ NonUnitalStarAlgHom.evalCLM_comp_hilbertSum_apply π b i) z := by
  classical
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [← lp.inner_single_left (𝕜 := ℂ) i w (inducedHilbertSumEquiv E π z), ← adjoint_inducedSingle,
    ContinuousLinearMap.adjoint_inner_right,
    ← (inducedHilbertSumEquiv E π).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  congr 1
  unfold inducedHilbertSumEquiv
  convert (isHilbertSum_inducedSingle π).linearIsometryEquiv_symm_apply_single (i := i) w
  rw [LinearMap.coe_isometryOfInner, ContinuousLinearMap.coe_coe]

@[simp] theorem inducedHilbertSumEquiv_tmul (x : E) (ξ : lp H 2) (i : ι) :
    inducedHilbertSumEquiv E π (tmul E _ x ξ) i = tmul E _ x (ξ i) := by
  simp [inducedHilbertSumEquiv_apply]

/-- `inducedHilbertSumEquiv` intertwines the representation induced from the direct sum with the
direct sum of the induced representations. -/
theorem inducedHilbertSumEquiv_inducedRepresentation [CompleteSpace E] {C : Type*}
    [NonUnitalCStarAlgebra C] (ρ : C →⋆ₙₐ[ℂ] AdjointableMap Bᵐᵒᵖ E E) (c : C)
    (z : InteriorTensorProduct E (NonUnitalStarAlgHom.hilbertSum π).toAdjointableAction) :
    inducedHilbertSumEquiv E π
        (inducedRepresentation (NonUnitalStarAlgHom.hilbertSum π) ρ c z) =
      NonUnitalStarAlgHom.hilbertSum
        (fun i ↦ inducedRepresentation (π i) ρ) c
        (inducedHilbertSumEquiv E π z) := by
  ext i
  rw [NonUnitalStarAlgHom.hilbertSum_apply_apply, inducedHilbertSumEquiv_apply,
    inducedHilbertSumEquiv_apply]
  exact congr($(inducedIntertwiner_comp_inducedRepresentation ρ (eval_intertwines π i) c) z)

end HilbertSum

end InteriorTensorProduct

end TauCeti
