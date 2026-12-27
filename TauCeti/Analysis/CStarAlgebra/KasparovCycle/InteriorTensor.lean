/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.KasparovCycle.OperatorHomotopy
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Graded
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Unitary

/-!
# Change of coefficients of Kasparov cycles

Let `(E, φ, T)` be a Kasparov cycle for `(A, α)` and `(B, β)` on a right Hilbert `B`-module `E`, and
let `F` be a countably generated graded Hilbert C⋆-module over `(C, γ)` with a graded left action
`χ` of `B` by module-compact operators. Then `(E ⊗_B F, φ ⊗ 1, T ⊗ 1)` is a Kasparov cycle for
`(A, α)` and `(C, γ)`. The three compactness conditions pass from `E` to `E ⊗_B F` because
`X ↦ X ⊗ 1` is a `⋆`-homomorphism `L_B(E) → L_C(E ⊗_B F)` that carries module-compact operators to
module-compact operators.

For a graded `⋆`-homomorphism `ψ : B → C` into a σ-unital `C`, the right Hilbert module `F = C`
with `B` acting by left multiplication through `ψ` gives the cycle `ψ_* (E, φ, T)`, the change of
coefficients along `ψ`.

## Main declarations

* `TauCeti.KasparovCycle.interiorTensor`: the cycle `(E ⊗_B F, φ ⊗ 1, T ⊗ 1)`, with its
  compatibility with degeneracy, opposites, restriction, unitary equivalence, direct sums and
  operator homotopy.
* `TauCeti.KasparovCycle.changeCoeff`: the change of coefficients along a graded
  `⋆`-homomorphism `ψ : B → C`, with the same compatibilities.
* `TauCeti.KasparovCycle.isUnitarilyEquivalent_changeCoeff_id`,
  `isUnitarilyEquivalent_changeCoeff_comp`: functoriality of the change of coefficients in `ψ`, up
  to unitary equivalence.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Definitions 17.1.1 and
  17.3.1.
-/

public section

open CStarModule MulOpposite
open scoped WithCStarModule

namespace TauCeti

namespace KasparovCycle

open AdjointableMap InteriorTensorProduct

section InteriorTensor

variable {A A' B C : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NonUnitalRing A'] [StarRing A'] [Module ℂ A']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {α : StarGrading A} {α' : StarGrading A'} {β : StarGrading B} {γ : StarGrading C}
  {E E' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [CompleteSpace E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul C F] [CStarModule C F] [CompleteSpace F]

/-- The Kasparov cycle `(E ⊗_B F, φ ⊗ 1, T ⊗ 1)` of a cycle `(E, φ, T)` over `B` and a countably
generated graded Hilbert `C`-module `F` with a graded left action `χ` of `B` by module-compact
operators. -/
noncomputable def interiorTensor (P : KasparovCycle α β.op E) (S : CStarModuleGrading γ F)
    (χ : B →⋆ₙₐ[ℂ] AdjointableMap C F F) (hχ : ∀ b y, S (χ b y) = χ (β b) (S y))
    (hK : ∀ b, χ b ∈ compactOperator C F F) (hF : IsCountablyGenerated C F) :
    KasparovCycle α γ (InteriorTensorProduct E χ) where
  grading := InteriorTensorProduct.grading P.grading S hχ
  rep := (rTensorStarAlgHom E χ).toNonUnitalStarAlgHom.comp P.rep
  op := rTensor χ P.op
  isCountablyGenerated := InteriorTensorProduct.isCountablyGenerated P.isCountablyGenerated hF
  isGradedHom_rep := StarGrading.isGradedHom_iff.2 fun a ↦ by
    simp [P.isGradedHom_rep.map_apply]
  op_mem_odd := by
    rw [StarGrading.mem_odd, operatorGrading_grading_rTensor, StarGrading.mem_odd.1 P.op_mem_odd,
      ← rTensorStarAlgHom_apply, ← rTensorStarAlgHom_apply, map_neg]
  op_mul_rep_sub_mem a := by
    have h := rTensor_mem_compactOperator hK (P.op_mul_rep_sub_mem a)
    rw [← rTensorStarAlgHom_apply, map_sub, map_mul, map_mul] at h
    simpa only [rTensorStarAlgHom_apply, NonUnitalStarAlgHom.comp_apply,
      StarAlgHom.coe_toNonUnitalStarAlgHom] using h
  op_mul_self_sub_one_mul_rep_mem a := by
    have h := rTensor_mem_compactOperator hK (P.op_mul_self_sub_one_mul_rep_mem a)
    rw [← rTensorStarAlgHom_apply, map_mul, map_sub, map_mul, map_one] at h
    simpa only [rTensorStarAlgHom_apply, NonUnitalStarAlgHom.comp_apply,
      StarAlgHom.coe_toNonUnitalStarAlgHom] using h
  op_sub_star_mul_rep_mem a := by
    have h := rTensor_mem_compactOperator hK (P.op_sub_star_mul_rep_mem a)
    rw [← rTensorStarAlgHom_apply, map_mul, map_sub, map_star] at h
    simpa only [rTensorStarAlgHom_apply, NonUnitalStarAlgHom.comp_apply,
      StarAlgHom.coe_toNonUnitalStarAlgHom] using h

/-- A module unitary `U` is a unitary equivalence of cycles as soon as it intertwines the gradings,
the representations and the operators on a set `s` of vectors on which continuous linear maps are
determined. -/
private theorem isUnitarilyEquivalent_of_eqOn {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [SMul C G] [CStarModule C G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [SMul C H] [CStarModule C H] {R : KasparovCycle α γ G} {R' : KasparovCycle α γ H}
    (U : CStarModuleUnitary C G H) {s : Set G} (hs : ∀ f g : G →L[ℂ] H, Set.EqOn f g s → f = g)
    (hS : ∀ z ∈ s, U (R.grading z) = R'.grading (U z))
    (hφ : ∀ a, ∀ z ∈ s, U (R.rep a z) = R'.rep a (U z))
    (hT : ∀ z ∈ s, U (R.op z) = R'.op (U z)) : R.IsUnitarilyEquivalent R' := by
  -- both sides of each relation are continuous linear maps `G → H`
  let V : G →L[ℂ] H := U.toAdjointableMap.toContinuousLinearMap
  let S : G →L[ℂ] G := R.grading.toLinearIsometryEquiv.toContinuousLinearEquiv
  let S' : H →L[ℂ] H := R'.grading.toLinearIsometryEquiv.toContinuousLinearEquiv
  refine isUnitarilyEquivalent_iff_intertwining.2 ⟨U, fun z ↦ ?_, fun a z ↦ ?_, fun z ↦ ?_⟩
  · simpa [V, S, S'] using DFunLike.congr_fun
      (hs (V.comp S) (S'.comp V) fun z hz ↦ by simpa [V, S, S'] using hS z hz) z
  · simpa [V] using DFunLike.congr_fun (hs (V.comp (R.rep a).toContinuousLinearMap)
      ((R'.rep a).toContinuousLinearMap.comp V) fun z hz ↦ by simpa [V] using hφ a z hz) z
  · simpa [V] using DFunLike.congr_fun (hs (V.comp R.op.toContinuousLinearMap)
      (R'.op.toContinuousLinearMap.comp V) fun z hz ↦ by simpa [V] using hT z hz) z

omit [CompleteSpace E] [CompleteSpace F] in
/-- A module unitary `U` out of an interior tensor product is a unitary equivalence of cycles as
soon as it intertwines the gradings, the representations and the operators on elementary tensors. -/
theorem isUnitarilyEquivalent_of_tmul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [SMul C G] [CStarModule C G] {χ : B →⋆ₙₐ[ℂ] AdjointableMap C F F}
    {R : KasparovCycle α γ (InteriorTensorProduct E χ)} {R' : KasparovCycle α γ G}
    (U : CStarModuleUnitary C (InteriorTensorProduct E χ) G)
    (hS : ∀ x y, U (R.grading (tmul E χ x y)) = R'.grading (U (tmul E χ x y)))
    (hφ : ∀ a x y, U (R.rep a (tmul E χ x y)) = R'.rep a (U (tmul E χ x y)))
    (hT : ∀ x y, U (R.op (tmul E χ x y)) = R'.op (U (tmul E χ x y))) :
    R.IsUnitarilyEquivalent R' :=
  isUnitarilyEquivalent_of_eqOn U (s := Set.range fun p : E × F ↦ tmul E χ p.1 p.2)
    (fun _ _ h ↦ ext fun x y ↦ h ⟨(x, y), rfl⟩) (Set.forall_mem_range.2 fun p ↦ hS p.1 p.2)
    (fun a ↦ Set.forall_mem_range.2 fun p ↦ hφ a p.1 p.2)
    (Set.forall_mem_range.2 fun p ↦ hT p.1 p.2)

variable (P Q : KasparovCycle α β.op E) (P' : KasparovCycle α β.op E')
  (S : CStarModuleGrading γ F) (χ : B →⋆ₙₐ[ℂ] AdjointableMap C F F)
  (hχ : ∀ b y, S (χ b y) = χ (β b) (S y)) (hK : ∀ b, χ b ∈ compactOperator C F F)
  (hF : IsCountablyGenerated C F)

@[simp]
theorem grading_interiorTensor : (P.interiorTensor S χ hχ hK hF).grading =
    InteriorTensorProduct.grading P.grading S hχ := (rfl)

@[simp]
theorem rep_interiorTensor_apply (a : A) :
    (P.interiorTensor S χ hχ hK hF).rep a = rTensor χ (P.rep a) := by
  simp [interiorTensor]

@[simp]
theorem op_interiorTensor : (P.interiorTensor S χ hχ hK hF).op = rTensor χ P.op := (rfl)

variable {P} in
/-- The interior tensor product of a degenerate cycle is degenerate. -/
theorem IsDegenerate.interiorTensor (hP : P.IsDegenerate) :
    (P.interiorTensor S χ hχ hK hF).IsDegenerate where
  op_mul_rep a := by
    simp only [op_interiorTensor, rep_interiorTensor_apply, ← rTensorStarAlgHom_apply, ← map_mul,
      hP.op_mul_rep]
  op_mul_self_mul_rep a := by
    simp only [op_interiorTensor, rep_interiorTensor_apply, ← rTensorStarAlgHom_apply, ← map_mul,
      hP.op_mul_self_mul_rep]
  star_op_mul_rep a := by
    simp only [op_interiorTensor, rep_interiorTensor_apply, ← rTensorStarAlgHom_apply, ← map_mul,
      ← map_star, hP.star_op_mul_rep]

theorem opposite_interiorTensor : (P.interiorTensor S χ hχ hK hF).opposite =
    P.opposite.interiorTensor S χ hχ hK hF := by
  refine KasparovCycle.ext ?_ (NonUnitalStarAlgHom.ext fun _ ↦ by simp) ?_
  · exact grading_ext fun x y ↦ by simp [neg_tmul]
  · simp only [op_opposite, op_interiorTensor, ← rTensorStarAlgHom_apply, map_neg]

theorem comap_interiorTensor (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) :
    (P.interiorTensor S χ hχ hK hF).comap f hf = (P.comap f hf).interiorTensor S χ hχ hK hF :=
  KasparovCycle.ext (by simp) (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (by simp)

/-- The interior tensor product of the transport of a cycle along a module unitary `U` is the
transport of its interior tensor product along `U ⊗ 1`. -/
theorem interiorTensor_map (U : CStarModuleUnitary Bᵐᵒᵖ E E') :
    (P.map U).interiorTensor S χ hχ hK hF =
      (P.interiorTensor S χ hχ hK hF).map (rTensorUnitary χ U) := by
  exact KasparovCycle.ext (grading_ext fun x y ↦ by simp)
    (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (by simp)

variable {P P' Q}

/-- Interior tensor products of unitarily equivalent cycles are unitarily equivalent. -/
theorem IsUnitarilyEquivalent.interiorTensor (h : P.IsUnitarilyEquivalent P') :
    (P.interiorTensor S χ hχ hK hF).IsUnitarilyEquivalent
      (P'.interiorTensor S χ hχ hK hF) := by
  obtain ⟨U, rfl⟩ := isUnitarilyEquivalent_iff.1 h
  rw [interiorTensor_map]
  exact isUnitarilyEquivalent_map _ _

/-- The interior tensor product of a direct sum of cycles is unitarily equivalent to the direct sum
of the interior tensor products. -/
theorem isUnitarilyEquivalent_interiorTensor_prod (P : KasparovCycle α β.op E)
    (P' : KasparovCycle α β.op E') :
    ((P.prod P').interiorTensor S χ hχ hK hF).IsUnitarilyEquivalent
      ((P.interiorTensor S χ hχ hK hF).prod (P'.interiorTensor S χ hχ hK hF)) := by
  exact isUnitarilyEquivalent_of_tmul (prodUnitary E E' χ) (fun x y ↦ by simp)
    (fun a x y ↦ by simp) (fun x y ↦ by simp)

/-- Interior tensor products of operator homotopic cycles are operator homotopic. -/
theorem IsOperatorHomotopic.interiorTensor (h : P.IsOperatorHomotopic Q) :
    (P.interiorTensor S χ hχ hK hF).IsOperatorHomotopic (Q.interiorTensor S χ hχ hK hF) := by
  obtain ⟨R, hc, hS, hφ, rfl, rfl⟩ := isOperatorHomotopic_iff.1 h
  refine isOperatorHomotopic_iff.2 ⟨fun t ↦ (R t).interiorTensor S χ hχ hK hF, ?_,
    fun t ↦ by simp [hS t], fun t ↦ NonUnitalStarAlgHom.ext fun a ↦ by simp [hφ t], rfl, rfl⟩
  simp only [op_interiorTensor]
  exact continuous_rTensor.comp hc

/-- Equal left actions `χ = χ'` give unitarily equivalent interior tensor products of a cycle. The
modules `E ⊗_B F` for `χ` and for `χ'` are then equal only propositionally, so the two cycles are
compared by a module unitary. -/
theorem isUnitarilyEquivalent_interiorTensor_of_eq (P : KasparovCycle α β.op E)
    {χ χ' : B →⋆ₙₐ[ℂ] AdjointableMap C F F} (h : χ = χ')
    (hχ : ∀ b y, S (χ b y) = χ (β b) (S y)) (hK : ∀ b, χ b ∈ compactOperator C F F)
    (hχ' : ∀ b y, S (χ' b y) = χ' (β b) (S y)) (hK' : ∀ b, χ' b ∈ compactOperator C F F) :
    (P.interiorTensor S χ hχ hK hF).IsUnitarilyEquivalent
      (P.interiorTensor S χ' hχ' hK' hF) := by
  subst h
  exact .refl _

end InteriorTensor

/-! ### Change of coefficients along a `⋆`-homomorphism -/

section ChangeCoeff

variable {A A' B C D : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NonUnitalRing A'] [StarRing A'] [Module ℂ A']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  {α : StarGrading A} {α' : StarGrading A'} {β : StarGrading B} {γ : StarGrading C}
  {δ : StarGrading D} {E E' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [SMul Bᵐᵒᵖ E'] [CStarModule Bᵐᵒᵖ E']
  [CompleteSpace E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul D F] [CStarModule D F] [CompleteSpace F]

/-- The change of coefficients `ψ_* (E, φ, T) = (E ⊗_B C, φ ⊗ 1, T ⊗ 1)` of a Kasparov cycle along
a graded `⋆`-homomorphism `ψ : B → C`. The right Hilbert module `C` over itself has to be countably
generated, that is, `C` has to be σ-unital (`CStarModule.isCountablyGenerated_self_iff`). -/
noncomputable def changeCoeff (P : KasparovCycle α β.op E) (ψ : B →⋆ₙₐ[ℂ] C)
    (hψ : β.IsGradedHom γ ψ) (hC : IsCountablyGenerated Cᵐᵒᵖ C) :
    KasparovCycle α γ.op (InteriorTensorProduct E ((mulLeftStarHom C).comp ψ)) :=
  P.interiorTensor (.self γ) ((mulLeftStarHom C).comp ψ)
    (fun b c ↦ by simp [hψ.map_apply]) (fun b ↦ by simpa using mulLeft_mem_compactOperator (ψ b)) hC

variable (P Q : KasparovCycle α β.op E) (P' : KasparovCycle α β.op E') (ψ : B →⋆ₙₐ[ℂ] C)
  (hψ : β.IsGradedHom γ ψ) (hC : IsCountablyGenerated Cᵐᵒᵖ C)

theorem changeCoeff_def : P.changeCoeff ψ hψ hC =
    P.interiorTensor (.self γ) ((mulLeftStarHom C).comp ψ)
      (fun b c ↦ by simp [hψ.map_apply])
      (fun b ↦ by simpa using mulLeft_mem_compactOperator (ψ b)) hC := (rfl)

@[simp]
theorem grading_changeCoeff_tmul (x : E) (c : C) :
    (P.changeCoeff ψ hψ hC).grading (tmul E _ x c) = tmul E _ (P.grading x) (γ c) := by
  simp [changeCoeff_def]

@[simp]
theorem rep_changeCoeff_apply (a : A) :
    (P.changeCoeff ψ hψ hC).rep a = rTensor ((mulLeftStarHom C).comp ψ) (P.rep a) := by
  simp [changeCoeff_def]

@[simp]
theorem op_changeCoeff :
    (P.changeCoeff ψ hψ hC).op = rTensor ((mulLeftStarHom C).comp ψ) P.op := by
  simp [changeCoeff_def]

variable {P} in
/-- A change of coefficients of a degenerate cycle is degenerate. -/
theorem IsDegenerate.changeCoeff (hP : P.IsDegenerate) :
    (P.changeCoeff ψ hψ hC).IsDegenerate :=
  hP.interiorTensor ..

theorem opposite_changeCoeff :
    (P.changeCoeff ψ hψ hC).opposite = P.opposite.changeCoeff ψ hψ hC :=
  P.opposite_interiorTensor ..

theorem comap_changeCoeff (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) :
    (P.changeCoeff ψ hψ hC).comap f hf = (P.comap f hf).changeCoeff ψ hψ hC :=
  P.comap_interiorTensor ..

/-- The change of coefficients of a direct sum of cycles is unitarily equivalent to the direct sum
of the changes of coefficients. -/
theorem isUnitarilyEquivalent_changeCoeff_prod :
    ((P.prod P').changeCoeff ψ hψ hC).IsUnitarilyEquivalent
      ((P.changeCoeff ψ hψ hC).prod (P'.changeCoeff ψ hψ hC)) :=
  isUnitarilyEquivalent_interiorTensor_prod ..

variable {P P' Q}

/-- Changes of coefficients of unitarily equivalent cycles are unitarily equivalent. -/
theorem IsUnitarilyEquivalent.changeCoeff (h : P.IsUnitarilyEquivalent P') :
    (P.changeCoeff ψ hψ hC).IsUnitarilyEquivalent (P'.changeCoeff ψ hψ hC) :=
  h.interiorTensor ..

/-- Changes of coefficients of operator homotopic cycles are operator homotopic. -/
theorem IsOperatorHomotopic.changeCoeff (h : P.IsOperatorHomotopic Q) :
    (P.changeCoeff ψ hψ hC).IsOperatorHomotopic (Q.changeCoeff ψ hψ hC) :=
  h.interiorTensor ..

variable (P)

/-- The change of coefficients along the identity of a σ-unital `B` is unitarily equivalent to the
original cycle, through `E ⊗_B B ≅ E`. -/
theorem isUnitarilyEquivalent_changeCoeff_id (hB : IsCountablyGenerated Bᵐᵒᵖ B) :
    (P.changeCoeff (.id ℂ B) (.id β) hB).IsUnitarilyEquivalent P := by
  have hχ (b c : B) : CStarModuleGrading.self β (mulLeftStarHom B b c) =
      mulLeftStarHom B (β b) (CStarModuleGrading.self β c) := by simp
  have hK (b : B) : mulLeftStarHom B b ∈ compactOperator Bᵐᵒᵖ B B := by
    simpa using mulLeft_mem_compactOperator b
  refine (isUnitarilyEquivalent_interiorTensor_of_eq _ hB P (NonUnitalStarAlgHom.comp_id _) _ _ hχ
    hK).trans (isUnitarilyEquivalent_of_tmul (rightUnitor B E) (fun x y ↦ by simp)
      (fun a x y ↦ by simp) (fun x y ↦ by simp))

/-- A change of coefficients along `ψ : B → C` followed by an interior tensor product with a
`C`-correspondence `(F, χ)` is unitarily equivalent to the interior tensor product with
`(F, χ ∘ ψ)`, through `(E ⊗_B C) ⊗_C F ≅ E ⊗_B F`. -/
theorem isUnitarilyEquivalent_interiorTensor_changeCoeff (S : CStarModuleGrading δ F)
    (χ : C →⋆ₙₐ[ℂ] AdjointableMap D F F) (hχ : ∀ c y, S (χ c y) = χ (γ c) (S y))
    (hK : ∀ c, χ c ∈ compactOperator D F F) (hF : IsCountablyGenerated D F) :
    ((P.changeCoeff ψ hψ hC).interiorTensor S χ hχ hK hF).IsUnitarilyEquivalent
      (P.interiorTensor S (χ.comp ψ) (fun b y ↦ by simp [hχ, hψ.map_apply])
        (fun b ↦ by simpa using hK (ψ b)) hF) := by
  exact isUnitarilyEquivalent_of_eqOn (compUnitary E ψ χ)
    (s := Set.range fun p : E × C × F ↦ tmul _ χ (tmul E _ p.1 p.2.1) p.2.2)
    (fun _ _ h ↦ ext_tmul_tmul fun x c y ↦ h ⟨(x, c, y), rfl⟩)
    (Set.forall_mem_range.2 fun p ↦ by simp [hχ])
    (fun a ↦ Set.forall_mem_range.2 fun p ↦ by simp) (Set.forall_mem_range.2 fun p ↦ by simp)

/-- Changes of coefficients compose: `ψ'_* (ψ_* P)` is unitarily equivalent to `(ψ' ∘ ψ)_* P`. -/
theorem isUnitarilyEquivalent_changeCoeff_comp (ψ' : C →⋆ₙₐ[ℂ] D) (hψ' : γ.IsGradedHom δ ψ')
    (hD : IsCountablyGenerated Dᵐᵒᵖ D) :
    ((P.changeCoeff ψ hψ hC).changeCoeff ψ' hψ' hD).IsUnitarilyEquivalent
      (P.changeCoeff (ψ'.comp ψ) (hψ'.comp hψ) hD) :=
  (P.isUnitarilyEquivalent_interiorTensor_changeCoeff ψ hψ hC ..).trans
    (isUnitarilyEquivalent_interiorTensor_of_eq _ hD P (NonUnitalStarAlgHom.comp_assoc ..) _ _ _ _)

end ChangeCoeff

end KasparovCycle

end TauCeti
