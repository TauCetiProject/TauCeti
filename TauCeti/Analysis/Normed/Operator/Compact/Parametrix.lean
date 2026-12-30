/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology
public import TauCeti.Analysis.Normed.Operator.Compact.Composite
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
public import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Shear
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# Rectangular parametrices modulo compact operators

For maps between different spaces the two errors of a parametrix live in different
endomorphism rings. Keeping both errors explicit lets us compose parametrices and
assemble them into block operators without identifying the spaces.

* `ContinuousLinearMap.IsParametrix.isParametrix_iff_isCompactOperator_sub` describes all
  parametrices of a fixed operator as the compact perturbations of any one of them.
* `ContinuousLinearMap.IsParametrix.comp` composes parametrices in reverse order.
  The same calculus applies to finite direct sums and Hilbert adjoints.
* `ContinuousLinearMap.IsParametrix.coprod_prod_zero_coprod` constructs an upper
  triangular parametrix by factoring the operator through a shear.
* `IsCompactOperator.exists_isCompactOperator_norm_sub_le_of_comp_left` and
  `IsCompactOperator.exists_isCompactOperator_norm_sub_le_of_comp_right`: if `S ∘ T - 1` is
  compact, the distance from `A` to the compact operators is at most `‖S‖` times that from `T ∘ A`;
  if `T ∘ S - 1` is compact, the same holds for `B` and `B ∘ T`.
-/

public section

namespace ContinuousLinearMap

section TopologicalModules

variable {R : Type*} [Ring R]
  {E F G H : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Module R E] [IsTopologicalAddGroup E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [IsTopologicalAddGroup F]
  [TopologicalSpace G] [AddCommGroup G] [Module R G] [IsTopologicalAddGroup G]
  [TopologicalSpace H] [AddCommGroup H] [Module R H] [IsTopologicalAddGroup H]

/-- `T.IsParametrix S` means that `S` inverts `T` on both sides modulo compact operators. -/
@[mk_iff isParametrix_def]
structure IsParametrix (T : E →L[R] F) (S : F →L[R] E) : Prop where
  /-- The error on the domain is compact. -/
  left : IsCompactOperator ⇑(S ∘L T - 1)
  /-- The error on the codomain is compact. -/
  right : IsCompactOperator ⇑(T ∘L S - 1)

variable {T U : E →L[R] F} {S V : F →L[R] E}

/-- The inverse of a continuous linear equivalence is a parametrix. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.isParametrix_symm (e : E ≃L[R] F) :
    IsParametrix (e : E →L[R] F) (e.symm : F →L[R] E) := by
  constructor <;> simp [one_def, isCompactOperator_zero]

/-- A parametrix is itself inverted modulo compact operators by the original map. -/
@[symm]
theorem IsParametrix.symm (h : T.IsParametrix S) : S.IsParametrix T :=
  ⟨h.right, h.left⟩

omit [IsTopologicalAddGroup G] in
/-- Left inverses modulo compact operators compose in reverse order. -/
theorem _root_.IsCompactOperator.comp_comp_sub_one {A : F →L[R] G} {B : G →L[R] F}
    (hBA : IsCompactOperator ⇑(B ∘L A - 1)) (hST : IsCompactOperator ⇑(S ∘L T - 1)) :
    IsCompactOperator ⇑((S ∘L B) ∘L (A ∘L T) - 1) := by
  have he : (S ∘L B) ∘L (A ∘L T) - 1 =
      S ∘L (B ∘L A - 1) ∘L T + (S ∘L T - 1) := by
    ext x
    simp
  rw [he]
  exact ((hBA.comp_clm T).clm_comp S).add hST

/-- If `B` inverts `A` and `S` inverts `T` modulo compact operators, then `S B` inverts
`A T` modulo compact operators. -/
theorem IsParametrix.comp {A : F →L[R] G} {B : G →L[R] F}
    (hA : A.IsParametrix B) (hT : T.IsParametrix S) :
    (A ∘L T).IsParametrix (S ∘L B) :=
  ⟨hA.left.comp_comp_sub_one hT.left, hT.right.comp_comp_sub_one hA.right⟩

/-- One may perturb the operator and its parametrix independently by compact maps. -/
theorem IsParametrix.add (h : T.IsParametrix S) (hU : IsCompactOperator U)
    (hV : IsCompactOperator V) : (T + U).IsParametrix (S + V) := by
  constructor
  · rw [← sub_add_sub_cancel ((S + V) ∘L (T + U)) (S ∘L T) 1]
    exact (S.isCompactOperator_comp_sub_comp T hU hV).add h.left
  · rw [← sub_add_sub_cancel ((T + U) ∘L (S + V)) (T ∘L S) 1]
    exact (T.isCompactOperator_comp_sub_comp S hV hU).add h.right

/-- A left and a right inverse of the same map modulo compact operators differ by a
compact operator, even if each is only given on one side. -/
theorem _root_.IsCompactOperator.sub_of_comp_sub_one
    (hST : IsCompactOperator ⇑(S ∘L T - 1)) (hTV : IsCompactOperator ⇑(T ∘L V - 1)) :
    IsCompactOperator ⇑(S - V) := by
  have he : S - V = (S ∘L T - 1) ∘L V - S ∘L (T ∘L V - 1) := by
    ext x
    simp
  rw [he]
  exact (hST.comp_clm V).sub (hTV.clm_comp S)

/-- The parametrices of `T` are exactly the compact perturbations of `S`. -/
theorem IsParametrix.isParametrix_iff_isCompactOperator_sub (h : T.IsParametrix S) :
    T.IsParametrix V ↔ IsCompactOperator ⇑(V - S) := by
  refine ⟨fun hV ↦ hV.left.sub_of_comp_sub_one h.right, fun hV ↦ ?_⟩
  simpa using h.add (U := 0) isCompactOperator_zero hV

/-- Two operators agree modulo compact operators exactly when their parametrices do. -/
theorem IsParametrix.isCompactOperator_sub_iff (hT : T.IsParametrix S) (hU : U.IsParametrix V) :
    IsCompactOperator ⇑(U - T) ↔ IsCompactOperator ⇑(V - S) := by
  rw [← hT.symm.isParametrix_iff_isCompactOperator_sub, isCompactOperator_sub_comm,
    ← hU.isParametrix_iff_isCompactOperator_sub]
  exact ⟨IsParametrix.symm, IsParametrix.symm⟩

/-- A parametrix pair descends along split surjections intertwining both maps.
This extracts an individual block from block-diagonal operators. -/
theorem IsParametrix.of_retract (h : T.IsParametrix S) {A : G →L[R] H} {B : H →L[R] G}
    (p : E →L[R] G) (q : F →L[R] H) (i : G →L[R] E) (j : H →L[R] F)
    (hp : Function.RightInverse i p) (hq : Function.RightInverse j q)
    (hT : ∀ x, q (T x) = A (p x)) (hS : ∀ y, p (S y) = B (q y)) :
    A.IsParametrix B := by
  constructor
  · have he : B ∘L A - 1 = p ∘L (S ∘L T - 1) ∘L i := by
      ext x
      simp [hS, hT, hp x]
    rw [he]
    exact (h.left.comp_clm i).clm_comp p
  · have he : A ∘L B - 1 = q ∘L (T ∘L S - 1) ∘L j := by
      ext x
      simp [hT, hS, hq x]
    rw [he]
    exact (h.right.comp_clm j).clm_comp q

/-- A simultaneous change of domain and codomain coordinates preserves the parametrix
relation when the two maps transform in opposite directions. -/
theorem _root_.ContinuousLinearEquiv.isParametrix_iff_of_comp_eq
    {A : G →L[R] H} {B : H →L[R] G}
    (e : E ≃L[R] G) (f : F ≃L[R] H)
    (hT : (f : F →L[R] H) ∘L T = A ∘L (e : E →L[R] G))
    (hS : (e : E →L[R] G) ∘L S = B ∘L (f : F →L[R] H)) :
    T.IsParametrix S ↔ A.IsParametrix B := by
  constructor
  · intro h
    exact h.of_retract e f e.symm f.symm e.apply_symm_apply f.apply_symm_apply
      (fun x ↦ DFunLike.congr_fun hT x) (fun y ↦ DFunLike.congr_fun hS y)
  · intro h
    exact h.of_retract e.symm f.symm e f e.symm_apply_apply f.symm_apply_apply
      (DFunLike.congr_fun ((e.comp_symm_eq_symm_comp_iff f).mpr hT.symm).symm)
      (DFunLike.congr_fun ((f.comp_symm_eq_symm_comp_iff e).mpr hS.symm).symm)

variable {D : G →L[R] H} {W : H →L[R] G}

/-- Binary block sums of parametrices invert the corresponding block sums modulo compacts. -/
theorem IsParametrix.prodMap (hT : T.IsParametrix S) (hD : D.IsParametrix W) :
    (T.prodMap D).IsParametrix (S.prodMap W) := by
  constructor
  · convert hT.left.prodMap_sub_prodMap hD.left using 1
    ext x <;> simp
  · convert hT.right.prodMap_sub_prodMap hD.right using 1
    ext x <;> simp

/-- Two block-diagonal maps are parametrices of one another exactly when the corresponding
blocks are. -/
@[simp]
theorem isParametrix_prodMap_iff :
    (T.prodMap D).IsParametrix (S.prodMap W) ↔ T.IsParametrix S ∧ D.IsParametrix W := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ h.1.prodMap h.2⟩
  · exact h.of_retract (fst R E G) (fst R F H) (inl R E G) (inl R F H)
      (by intro x; simp) (by intro y; simp) (by simp) (by simp)
  · exact h.of_retract (snd R E G) (snd R F H) (inr R E G) (inr R F H)
      (by intro x; simp) (by intro y; simp) (by simp) (by simp)

/-- For the triangular operator with rows `(T, B)` and `(0, D)`, the diagonal parametrices
`S` and `W` give a triangular parametrix with off-diagonal entry `-S B W`. No compactness
of `B` is required. -/
theorem IsParametrix.coprod_prod_zero_coprod (hT : T.IsParametrix S) (hD : D.IsParametrix W)
    (B : G →L[R] F) :
    ((T.coprod B).prod ((0 : E →L[R] H).coprod D)).IsParametrix
      ((S.coprod (-(S ∘L B ∘L W))).prod ((0 : F →L[R] G).coprod W)) := by
  -- Factor as diag(1,D) after the shear along B after diag(T,1).
  have h₁ := (ContinuousLinearEquiv.refl R F).isParametrix_symm.prodMap hD
  have h₂ := hT.prodMap (ContinuousLinearEquiv.refl R G).isParametrix_symm
  have h := h₁.comp (B.shearEquiv.isParametrix_symm.comp h₂)
  convert h using 1 <;> ext x <;> simp [sub_eq_add_neg]

end TopologicalModules

section Norm

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G]
  {T : E →L[𝕜] F} {S : F →L[𝕜] E} {r : ℝ}

/-- If `S ∘ T - 1` is compact and `T ∘ A` is within `r` of a compact operator, then `A` is within
`‖S‖ r` of a compact operator. -/
theorem _root_.IsCompactOperator.exists_isCompactOperator_norm_sub_le_of_comp_left
    (hST : IsCompactOperator ⇑(S ∘L T - 1)) {A : G →L[𝕜] E} {K : G →L[𝕜] F}
    (hK : IsCompactOperator K) (hA : ‖T ∘L A - K‖ ≤ r) :
    ∃ K' : G →L[𝕜] E, IsCompactOperator K' ∧ ‖A - K'‖ ≤ ‖S‖ * r := by
  refine ⟨S ∘L K - (S ∘L T - 1) ∘L A, (hK.clm_comp S).sub (hST.comp_clm A), ?_⟩
  have h : A - (S ∘L K - (S ∘L T - 1) ∘L A) = S ∘L (T ∘L A - K) := by
    ext v
    simp only [sub_apply, comp_apply, one_apply_eq_self, map_sub]
    abel
  rw [h]
  exact (S.opNorm_comp_le _).trans (by gcongr)

/-- If `T ∘ S - 1` is compact and `B ∘ T` is within `r` of a compact operator, then `B` is within
`‖S‖ r` of a compact operator. -/
theorem _root_.IsCompactOperator.exists_isCompactOperator_norm_sub_le_of_comp_right
    (hTS : IsCompactOperator ⇑(T ∘L S - 1)) {B : F →L[𝕜] G} {K : E →L[𝕜] G}
    (hK : IsCompactOperator K) (hB : ‖B ∘L T - K‖ ≤ r) :
    ∃ K' : F →L[𝕜] G, IsCompactOperator K' ∧ ‖B - K'‖ ≤ ‖S‖ * r := by
  refine ⟨K ∘L S - B ∘L (T ∘L S - 1), (hK.comp_clm S).sub (hTS.clm_comp B), ?_⟩
  have h : B - (K ∘L S - B ∘L (T ∘L S - 1)) = (B ∘L T - K) ∘L S := by
    ext v
    simp only [sub_apply, comp_apply, one_apply_eq_self, map_sub]
    abel
  rw [h]
  exact (opNorm_comp_le _ _).trans ((mul_comm _ _).trans_le (by gcongr))

end Norm

section Pi

open scoped ENNReal

variable {R ι : Type*} [Ring R] {E F : ι → Type*}
  [∀ i, TopologicalSpace (E i)] [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
  [∀ i, IsTopologicalAddGroup (E i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
  [∀ i, IsTopologicalAddGroup (F i)]
  {T : ∀ i, E i →L[R] F i} {S : ∀ i, F i →L[R] E i}

/-- A parametrix on a product that acts coordinatewise in both directions gives
parametrices on all factors, even for an infinite product. -/
theorem IsParametrix.of_piMap (h : (piMap T).IsParametrix (piMap S)) (i : ι) :
    (T i).IsParametrix (S i) := by
  classical
  exact h.of_retract (proj i) (proj i) (single R E i) (single R F i)
    (by intro x; simp) (by intro y; simp) (by simp) (by simp)

/-- On a finite product, coordinatewise maps are parametrices of one another exactly
when they are so on each factor. -/
@[simp]
theorem isParametrix_piMap_iff [Finite ι] :
    (piMap T).IsParametrix (piMap S) ↔ ∀ i, (T i).IsParametrix (S i) := by
  refine ⟨IsParametrix.of_piMap, fun h ↦ ?_⟩
  constructor
  · convert IsCompactOperator.piMap_sub_piMap (fun i ↦ (h i).left) using 1
    ext x i
    simp
  · convert IsCompactOperator.piMap_sub_piMap (fun i ↦ (h i).right) using 1
    ext x i
    simp

/-- The block criterion on finite `Lᵖ` products, in particular on finite Hilbert sums. -/
@[simp]
theorem _root_.PiLp.isParametrix_piMap_iff [Finite ι] (p : ℝ≥0∞) :
    (PiLp.piMap p T).IsParametrix (PiLp.piMap p S) ↔ ∀ i, (T i).IsParametrix (S i) :=
  ((PiLp.continuousLinearEquiv p R E).isParametrix_iff_of_comp_eq _
    (PiLp.continuousLinearEquiv_comp_piMap p T)
    (PiLp.continuousLinearEquiv_comp_piMap p S)).trans
    ContinuousLinearMap.isParametrix_piMap_iff

end Pi

section Adjoint

open scoped InnerProduct

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →L[𝕜] F} {S : F →L[𝕜] E}

/-- Taking Hilbert adjoints exchanges the two compact errors. -/
theorem IsParametrix.adjoint (h : T.IsParametrix S) : T†.IsParametrix (S†) := by
  constructor
  · simpa only [map_sub, adjoint_comp, adjoint_one] using h.right.adjoint
  · simpa only [map_sub, adjoint_comp, adjoint_one] using h.left.adjoint

/-- The adjoint pair is a parametrix pair exactly when the original pair is. -/
@[simp]
theorem isParametrix_adjoint_iff : T†.IsParametrix (S†) ↔ T.IsParametrix S :=
  ⟨fun h ↦ by simpa using h.adjoint, IsParametrix.adjoint⟩

end Adjoint

end ContinuousLinearMap
