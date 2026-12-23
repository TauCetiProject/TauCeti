/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Index
public import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Quotient.Prod
public import TauCeti.NumberTheory.ModularForms.Terry.ExponentShiftSchurObstruction.Coefficients

/-!
# The finite Schur block of a shifted principal part

Given the coefficient dictionary of
`TauCeti.NumberTheory.ModularForms.Terry.ExponentShiftSchurObstruction.Coefficients`, this file
identifies the shifted principal map with an explicit finite Schur block and computes its kernel,
cokernel, index (`LinearMap.index`), range and inverse.

The Schur block `(x, z) ↦ (x, A x + B z)` is the shear `LinearEquiv.skewProd` composed with
`LinearMap.id.prodMap B`, so its kernel, cokernel and bijectivity are read off from the product-map
API (`LinearMap.kerProdMapEquivOfInjective`, `LinearMap.cokerProdMapEquivOfSurjective`,
`Prod.map_injective`, `Prod.map_surjective`); the shifted principal map is the Schur block
composed with linear equivalences on both sides, and its results are transported from the block.

The source follows `TauCetiRoadmap/VectorValuedModularFunctions/README.md`, §2.2.
-/

public section

namespace TauCeti

universe u v w x

namespace ExponentShift

variable {K : Type u} [Field K]
variable {I : Type v} {W : Type w}
variable [AddCommGroup W] [Module K W]

variable {C : Type v} {Eminus : Type w} {Eplus : Type x}
variable [AddCommGroup C] [Module K C]
variable [AddCommGroup Eminus] [Module K Eminus]
variable [AddCommGroup Eplus] [Module K Eplus]

/-- The block map left after splitting old and shifted principal data into common, removed, and
added coordinates.  The common coordinate is unchanged; the new finite coordinates are `A x+B z`.
-/
def schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    C × Eminus →ₗ[K] C × Eplus :=
  (LinearMap.fst K C Eminus).prod (A.coprod B)

@[simp]
theorem schurMap_apply (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) (p : C × Eminus) :
    schurMap A B p = (p.1, A p.1 + B p.2) := by
  simp [schurMap]

/-- The Schur block is the shear `(x, y) ↦ (x, y + A x)` composed with `id × B`. -/
theorem schurMap_eq_skewProd_comp_prodMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    schurMap A B =
      ((LinearEquiv.refl K C).skewProd (LinearEquiv.refl K Eplus) A).toLinearMap ∘ₗ
        LinearMap.id.prodMap B := by
  refine LinearMap.ext fun p => ?_
  simp [add_comm]

/-- The actual shifted principal map, constructed from the native coefficient dictionary. -/
noncomputable def shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    W →ₗ[K] (PrincipalIndex I →₀ K) :=
  (shiftedPrincipalSplit K m).symm.toLinearMap.comp <|
    (schurMap (commonToAdded D m) (removedToAdded D m)).comp
      (oldCoordinateEquiv D m).toLinearMap

/-- In exact old and shifted coordinates, the constructed principal map is the Schur block
`(x,z) ↦ (x, A x + B z)`. -/
theorem shiftedPrincipal_block (D : CoefficientModel K I W) (m : I → ℤ) (f : W) :
    shiftedPrincipalSplit K m (shiftedPrincipal D m f) =
      schurMap (commonToAdded D m) (removedToAdded D m) (oldCoordinateEquiv D m f) := by
  simp [shiftedPrincipal]

private theorem common_removed_reconstruct (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) :
    commonSection D m (oldCoordinateEquiv D m f).1 +
        removedSection D m (oldCoordinateEquiv D m f).2 = f := by
  apply (oldCoordinateEquiv D m).injective
  simp [commonSection, removedSection]

/-- The added window is the sum of the common and removed reconstructions; thus `A` and `B` are
derived from the actual coefficient dictionary rather than independently assumed. -/
theorem added_eq_commonToAdded_add_removedToAdded (D : CoefficientModel K I W)
    (m : I → ℤ) (f : W) :
    D.added m f =
      commonToAdded D m (oldCoordinateEquiv D m f).1 +
        removedToAdded D m (oldCoordinateEquiv D m f).2 := by
  change D.added m f =
    D.added m (commonSection D m (oldCoordinateEquiv D m f).1) +
      D.added m (removedSection D m (oldCoordinateEquiv D m f).2)
  rw [← map_add, common_removed_reconstruct]

/-- Exact common/added description of the constructed shifted principal coefficients. -/
theorem shiftedPrincipal_coordinates (D : CoefficientModel K I W) (m : I → ℤ) (f : W) :
    shiftedPrincipalSplit K m (shiftedPrincipal D m f) =
      ((oldCoordinateEquiv D m f).1, D.added m f) := by
  rw [shiftedPrincipal_block, schurMap_apply]
  apply Prod.ext
  · rfl
  · exact (added_eq_commonToAdded_add_removedToAdded D m f).symm

@[simp]
theorem shiftedPrincipal_added_coefficient (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (a : AddedIndex m) :
    shiftedPrincipal D m f ((shiftedIndexEquiv m).symm (Sum.inr a)) =
      D.coefficient a.val.fst a.val.snd f := by
  rw [← shiftedPrincipalSplit_added_apply]
  rw [shiftedPrincipal_coordinates]
  exact D.added_apply m f a

@[simp]
theorem shiftedPrincipal_common_coefficient (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (c : CommonIndex m) :
    shiftedPrincipal D m f ((shiftedIndexEquiv m).symm (Sum.inl c)) =
      D.coefficient ((oldIndexEquiv m).symm (Sum.inl c)).val.fst
        ((oldIndexEquiv m).symm (Sum.inl c)).val.snd f := by
  rw [← shiftedPrincipalSplit_common_apply]
  rw [shiftedPrincipal_coordinates]
  change (oldPrincipalSplit K m (D.principal f)).1 c = _
  rw [oldPrincipalSplit_common_apply, D.principal_apply]

/-- Exact native coefficient reindexing under the integer exponent lift:
`a′ᵢ(n) = aᵢ(n + mᵢ)`. -/
theorem shiftedPrincipal_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (p : PrincipalIndex I) :
    shiftedPrincipal D m f p =
      D.coefficient p.val.fst (p.val.snd + m p.val.fst) f := by
  generalize hs : shiftedIndexEquiv m p = s
  cases s with
  | inl c =>
      have hp : (shiftedIndexEquiv m).symm (Sum.inl c) = p := by
        rw [← hs, (shiftedIndexEquiv m).symm_apply_apply]
      have hv : c.val = (p.val.fst, p.val.snd + m p.val.fst) := by
        have hc := congrArg shiftedSplitIndexValue hs
        exact (by
          simpa [shiftedSplitIndexValue] using
            hc.symm.trans (shiftedIndexEquiv_value m p))
      calc
        shiftedPrincipal D m f p =
            (shiftedPrincipalSplit K m (shiftedPrincipal D m f)).1 c := by
              rw [shiftedPrincipalSplit_common_apply, hp]
        _ = D.coefficient ((oldIndexEquiv m).symm (Sum.inl c)).val.fst
              ((oldIndexEquiv m).symm (Sum.inl c)).val.snd f :=
            shiftedPrincipal_common_coefficient D m f c
        _ = D.coefficient c.val.fst c.val.snd f := by
            rw [oldIndexEquiv_symm_inl_value]
        _ = D.coefficient p.val.fst (p.val.snd + m p.val.fst) f := by rw [hv]
  | inr a =>
      have hp : (shiftedIndexEquiv m).symm (Sum.inr a) = p := by
        rw [← hs, (shiftedIndexEquiv m).symm_apply_apply]
      have hv : a.val = (p.val.fst, p.val.snd + m p.val.fst) := by
        have ha := congrArg shiftedSplitIndexValue hs
        exact (by
          simpa [shiftedSplitIndexValue] using
            ha.symm.trans (shiftedIndexEquiv_value m p))
      calc
        shiftedPrincipal D m f p =
            (shiftedPrincipalSplit K m (shiftedPrincipal D m f)).2 a := by
              rw [shiftedPrincipalSplit_added_apply, hp]
        _ = D.coefficient a.val.fst a.val.snd f :=
            shiftedPrincipal_added_coefficient D m f a
        _ = D.coefficient p.val.fst (p.val.snd + m p.val.fst) f := by rw [hv]

/-- The shear `(x, y) ↦ (x, A x + y)` conjugates the full block to `id × B`. -/
private theorem schurShear_symm_comp_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    ((LinearEquiv.refl K C).skewProd (LinearEquiv.refl K Eplus) A).symm.toLinearMap ∘ₗ
        schurMap A B = LinearMap.id.prodMap B ∘ₗ (LinearEquiv.refl K (C × Eminus)).toLinearMap := by
  rw [schurMap_eq_skewProd_comp_prodMap, ← LinearMap.comp_assoc, ← LinearEquiv.coe_trans,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
    LinearEquiv.refl_toLinearMap, LinearMap.comp_id]

/-- The kernel of the full block is canonically the kernel of its finite Schur block. -/
noncomputable def kerSchurEquiv (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    LinearMap.ker (schurMap A B) ≃ₗ[K] LinearMap.ker B :=
  (LinearMap.kerEquivOfComp _ _ (schurShear_symm_comp_schurMap A B)).trans
    (LinearMap.kerProdMapEquivOfInjective (f := LinearMap.id) B Function.injective_id)

@[simp]
theorem kerSchurEquiv_apply (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (p : LinearMap.ker (schurMap A B)) : (kerSchurEquiv A B p).val = p.val.snd := by
  rw [kerSchurEquiv, LinearEquiv.trans_apply, LinearMap.coe_kerProdMapEquivOfInjective_apply,
    LinearMap.coe_kerEquivOfComp_apply, LinearEquiv.refl_apply]

theorem schurMap_injective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Injective (schurMap A B) ↔ Function.Injective B := by
  rw [schurMap_eq_skewProd_comp_prodMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_injective, LinearMap.coe_prodMap, LinearMap.id_coe, Prod.map_injective]
  exact and_iff_right Function.injective_id

theorem schurMap_surjective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Surjective (schurMap A B) ↔ Function.Surjective B := by
  rw [schurMap_eq_skewProd_comp_prodMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_surjective, LinearMap.coe_prodMap, LinearMap.id_coe, Prod.map_surjective]
  exact and_iff_right Function.surjective_id

theorem schurMap_bijective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Bijective (schurMap A B) ↔ Function.Bijective B :=
  and_congr (schurMap_injective_iff A B) (schurMap_surjective_iff A B)

/-- The range of the block is the shear image of `C × range B`. -/
theorem range_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    LinearMap.range (schurMap A B) =
      (LinearMap.range (LinearMap.id.prodMap B)).map
        ((LinearEquiv.refl K C).skewProd (LinearEquiv.refl K Eplus) A).toLinearMap := by
  rw [schurMap_eq_skewProd_comp_prodMap, LinearMap.range_comp]

/-- The cokernel of the infinite block is canonically the cokernel of the finite Schur block. -/
noncomputable def cokerSchurEquiv (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    ((C × Eplus) ⧸ LinearMap.range (schurMap A B)) ≃ₗ[K] Eplus ⧸ LinearMap.range B :=
  (LinearMap.cokerEquivOfComp _ _ (schurShear_symm_comp_schurMap A B)).trans
    (LinearMap.cokerProdMapEquivOfSurjective (f := LinearMap.id) B Function.surjective_id)

/-- The shifted principal map is injective exactly when its canonical finite Schur block is
injective. -/
theorem shiftedPrincipal_injective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Injective (shiftedPrincipal D m) ↔ Function.Injective (removedToAdded D m) := by
  rw [← schurMap_injective_iff (commonToAdded D m), shiftedPrincipal, LinearMap.coe_comp,
    LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_injective, EquivLike.injective_comp]

/-- The shifted principal map is surjective exactly when its canonical finite Schur block is
surjective. -/
theorem shiftedPrincipal_surjective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Surjective (shiftedPrincipal D m) ↔ Function.Surjective (removedToAdded D m) := by
  rw [← schurMap_surjective_iff (commonToAdded D m), shiftedPrincipal, LinearMap.coe_comp,
    LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_surjective, EquivLike.surjective_comp]

/-- Bijectivity of the actual shifted principal map is completely controlled by `B`. -/
theorem shiftedPrincipal_bijective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Bijective (shiftedPrincipal D m) ↔ Function.Bijective (removedToAdded D m) :=
  and_congr (shiftedPrincipal_injective_iff D m) (shiftedPrincipal_surjective_iff D m)

/-- Reindex an equal-size Schur block as an endomorphism of the removed-coordinate space. -/
noncomputable def squareSchurMap (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) :
    (RemovedIndex m →₀ K) →ₗ[K] (RemovedIndex m →₀ K) :=
  (Finsupp.domLCongr e.symm).toLinearMap.comp (removedToAdded D m)

/-- The exact finite Schur determinant after the supplied equal-size reindexing. -/
noncomputable def schurDeterminant (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) : K :=
  LinearMap.det (squareSchurMap D m e)

/-- In equal finite dimensions, the actual shifted principal map is bijective exactly when the
finite Schur determinant is nonzero. -/
theorem shiftedPrincipal_bijective_iff_schurDeterminant_ne_zero [Finite I]
    (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) :
    Function.Bijective (shiftedPrincipal D m) ↔ schurDeterminant D m e ≠ 0 := by
  have := Fintype.ofFinite I
  rw [shiftedPrincipal_bijective_iff,
    ← EquivLike.comp_bijective (removedToAdded D m) (Finsupp.domLCongr (R := K) e.symm),
    schurDeterminant, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    Module.End.isUnit_iff]
  rfl

theorem removedIndex_false_of_nonnegative (m : I → ℤ) (hm : ∀ i, 0 ≤ m i)
    (e : RemovedIndex m) : False := by
  exact (not_lt_of_ge (hm e.val.fst)) (lt_of_lt_of_le e.property.1 e.property.2)

theorem addedIndex_false_of_nonpositive (m : I → ℤ) (hm : ∀ i, m i ≤ 0)
    (a : AddedIndex m) : False := by
  exact (not_lt_of_ge (le_trans a.property.2 (hm a.val.fst)))
    (lt_of_lt_of_le Int.zero_lt_one a.property.1)

/-- All-positive shifts create no new kernel. -/
theorem shiftedPrincipal_injective_of_nonnegative (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) : Function.Injective (shiftedPrincipal D m) := by
  apply (shiftedPrincipal_injective_iff D m).2
  intro x y _
  ext e
  exact (removedIndex_false_of_nonnegative m hm e).elim

/-- All-negative shifts create no cokernel. -/
theorem shiftedPrincipal_surjective_of_nonpositive (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) : Function.Surjective (shiftedPrincipal D m) := by
  apply (shiftedPrincipal_surjective_iff D m).2
  intro y
  refine ⟨0, ?_⟩
  ext a
  exact (addedIndex_false_of_nonpositive m hm a).elim

/-- The zero shift recovers a genuine principal equivalence. -/
theorem shiftedPrincipal_bijective_zero (D : CoefficientModel K I W) :
    Function.Bijective (shiftedPrincipal D (fun _ => 0)) :=
  ⟨shiftedPrincipal_injective_of_nonnegative D _ (fun _ => le_rfl),
    shiftedPrincipal_surjective_of_nonpositive D _ (fun _ => le_rfl)⟩

/-- With no cusp carrier every integer-shifted principal map is an equivalence. -/
theorem shiftedPrincipal_bijective_of_isEmpty [IsEmpty I]
    (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Bijective (shiftedPrincipal D m) :=
  ⟨shiftedPrincipal_injective_of_nonnegative D m (fun i => isEmptyElim i),
    shiftedPrincipal_surjective_of_nonpositive D m (fun i => isEmptyElim i)⟩

/-- The kernel equivalence in the original global function space. -/
noncomputable def kerShiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ) :
    LinearMap.ker (shiftedPrincipal D m) ≃ₗ[K] LinearMap.ker (removedToAdded D m) :=
  (LinearMap.kerEquivOfComp (oldCoordinateEquiv D m) (shiftedPrincipalSplit K m)
    (LinearMap.ext (shiftedPrincipal_block D m))).trans (kerSchurEquiv _ _)

/-- The range of the shifted principal map is the range of its Schur block, transported to the
shifted principal coordinates. -/
theorem range_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    LinearMap.range (shiftedPrincipal D m) =
      (LinearMap.range (schurMap (commonToAdded D m) (removedToAdded D m))).map
        (shiftedPrincipalSplit K m).symm.toLinearMap := by
  rw [shiftedPrincipal, LinearMap.range_comp, LinearEquiv.range_comp]

/-- The cokernel equivalence in the original shifted principal coordinates. -/
noncomputable def cokerShiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ) :
    ((PrincipalIndex I →₀ K) ⧸ LinearMap.range (shiftedPrincipal D m)) ≃ₗ[K]
      (AddedIndex m →₀ K) ⧸ LinearMap.range (removedToAdded D m) :=
  (LinearMap.cokerEquivOfComp (oldCoordinateEquiv D m) (shiftedPrincipalSplit K m)
    (LinearMap.ext (shiftedPrincipal_block D m))).trans (cokerSchurEquiv _ _)

private theorem removedToAdded_eq_zero_of_nonnegative (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) : removedToAdded D m = 0 :=
  LinearMap.ext fun x => by
    rw [show x = 0 from Finsupp.ext fun e => (removedIndex_false_of_nonnegative m hm e).elim,
      map_zero, LinearMap.zero_apply]

private theorem removedToAdded_eq_zero_of_nonpositive (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) : removedToAdded D m = 0 :=
  LinearMap.ext fun _ => Finsupp.ext fun a => (addedIndex_false_of_nonpositive m hm a).elim

/-- A nonnegative exponent shift has the explicit finite added-window cokernel. -/
noncomputable def cokerShiftedPrincipalEquivAdded (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) :
    ((PrincipalIndex I →₀ K) ⧸ LinearMap.range (shiftedPrincipal D m)) ≃ₗ[K]
      (AddedIndex m →₀ K) :=
  (cokerShiftedPrincipalEquiv D m).trans <| Submodule.quotEquivOfEqBot _ <|
    LinearMap.range_eq_bot.2 (removedToAdded_eq_zero_of_nonnegative D m hm)

/-- A nonpositive exponent shift has the explicit finite removed-window kernel. -/
noncomputable def kerShiftedPrincipalEquivRemoved (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) :
    LinearMap.ker (shiftedPrincipal D m) ≃ₗ[K] (RemovedIndex m →₀ K) :=
  (kerShiftedPrincipalEquiv D m).trans <| LinearEquiv.ofTop _ <|
    LinearMap.ker_eq_top.2 (removedToAdded_eq_zero_of_nonpositive D m hm)

/-- For one removed and one added coordinate, the actual mixed shift is bijective exactly when
its unique Schur entry is nonzero. -/
theorem shiftedPrincipal_bijective_iff_single_schurEntry_ne_zero
    (D : CoefficientModel K I W) (m : I → ℤ)
    (a : AddedIndex m) (e : RemovedIndex m)
    (ha : ∀ a' : AddedIndex m, a' = a) (he : ∀ e' : RemovedIndex m, e' = e) :
    Function.Bijective (shiftedPrincipal D m) ↔ schurEntry D m a e ≠ 0 := by
  let : Unique (RemovedIndex m) := ⟨⟨e⟩, he⟩
  have hB (x : RemovedIndex m →₀ K) : removedToAdded D m x a = x e * schurEntry D m a e := by
    conv_lhs => rw [Finsupp.unique_single x]
    rw [LinearMap.apply_single_apply_eq_mul, RingHom.id_apply, removedToAdded_single]
    rfl
  rw [shiftedPrincipal_bijective_iff]
  constructor
  · intro h hzero
    have hz : removedToAdded D m (Finsupp.single e 1) = removedToAdded D m 0 := by
      ext a'
      rw [ha a', hB, hzero, map_zero, mul_zero]
      rfl
    simpa using DFunLike.congr_fun (h.1 hz) e
  · intro hentry
    refine ⟨fun x y hxy => Finsupp.ext fun e' => ?_, fun y => ?_⟩
    · have hv := DFunLike.congr_fun hxy a
      rw [hB, hB] at hv
      rw [he e']
      exact mul_right_cancel₀ hentry hv
    · refine ⟨Finsupp.single e (y a / schurEntry D m a e), Finsupp.ext fun a' => ?_⟩
      rw [ha a', hB]
      simp [hentry]

section Finite

/-- The common infinite summand cancels from the index. -/
theorem index_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    (schurMap A B).index = B.index := by
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    (kerSchurEquiv A B).finrank_eq, (cokerSchurEquiv A B).finrank_eq]

/-- The infinite common summand cancels from the actual shifted principal index. -/
theorem index_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    (shiftedPrincipal D m).index = (removedToAdded D m).index := by
  rw [shiftedPrincipal, LinearMap.index_equiv_comp, LinearMap.index_comp_equiv, index_schurMap]

/-- Before evaluating the finite interval cardinalities, the index is exactly
`#Removed - #Added`. -/
theorem index_shiftedPrincipal_eq_card_sub [Fintype I]
    (D : CoefficientModel K I W) (m : I → ℤ) :
    (shiftedPrincipal D m).index =
      (Fintype.card (RemovedIndex m) : ℤ) - Fintype.card (AddedIndex m) := by
  rw [index_shiftedPrincipal, LinearMap.index_eq_of_finiteDimensional]
  simp [Module.finrank_finsupp_self]

/-- Exact exponent-shift index formula. -/
theorem index_shiftedPrincipal_eq_neg_sum [Fintype I]
    (D : CoefficientModel K I W) (m : I → ℤ) :
    (shiftedPrincipal D m).index = -∑ i, m i := by
  rw [index_shiftedPrincipal_eq_card_sub, card_removed_sub_card_added]

end Finite

/-- A target is realized precisely when its sheared added coordinate lies in the range of `B`. -/
theorem mem_range_schurMap_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (y : C × Eplus) :
    y ∈ LinearMap.range (schurMap A B) ↔ y.2 - A y.1 ∈ LinearMap.range B := by
  simp [range_schurMap, LinearMap.range_prodMap, Submodule.mem_map_equiv]

/-- Explicit realization from a solution of the finite Schur equation. -/
theorem schurMap_realizes (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (y : C × Eplus) (z : Eminus) (hz : B z = y.2 - A y.1) :
    schurMap A B (y.1, z) = y := by
  ext
  · rfl
  · simp [schurMap, hz]

/-- The actual global function reconstructed through the original strong principal equivalence. -/
noncomputable def actualRealizer (D : CoefficientModel K I W) (m : I → ℤ)
    (y : (CommonIndex m →₀ K) × (AddedIndex m →₀ K))
    (z : RemovedIndex m →₀ K) : W :=
  (oldCoordinateEquiv D m).symm (y.1, z)

/-- A solution of the finite Schur equation produces an actual global function with precisely the
prescribed shifted principal data. -/
theorem actualRealizer_spec (D : CoefficientModel K I W) (m : I → ℤ)
    (y : (CommonIndex m →₀ K) × (AddedIndex m →₀ K))
    (z : RemovedIndex m →₀ K)
    (hz : removedToAdded D m z = y.2 - commonToAdded D m y.1) :
    shiftedPrincipalSplit K m (shiftedPrincipal D m (actualRealizer D m y z)) = y := by
  rw [shiftedPrincipal_block]
  simpa [actualRealizer] using
    schurMap_realizes (commonToAdded D m) (removedToAdded D m) y z hz

/-- Exact realization criterion for arbitrary finite shifted principal data. -/
theorem mem_range_shiftedPrincipal_iff (D : CoefficientModel K I W) (m : I → ℤ)
    (q : PrincipalIndex I →₀ K) :
    q ∈ LinearMap.range (shiftedPrincipal D m) ↔
      (shiftedPrincipalSplit K m q).2 -
          commonToAdded D m (shiftedPrincipalSplit K m q).1 ∈
        LinearMap.range (removedToAdded D m) := by
  rw [range_shiftedPrincipal, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
    mem_range_schurMap_iff]

/-- The complete actual shifted principal equivalence when the finite Schur block is bijective;
it is the shear `LinearEquiv.skewProd` with diagonal blocks `id` and `B`. -/
noncomputable def shiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) :
    W ≃ₗ[K] (PrincipalIndex I →₀ K) :=
  (oldCoordinateEquiv D m).trans
    ((LinearEquiv.refl K _).skewProd (LinearEquiv.ofBijective (removedToAdded D m) hB)
      (commonToAdded D m)) |>.trans (shiftedPrincipalSplit K m).symm

@[simp]
theorem shiftedPrincipalEquiv_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) (f : W) :
    shiftedPrincipalEquiv D m hB f = shiftedPrincipal D m f := by
  apply (shiftedPrincipalSplit K m).injective
  simp [shiftedPrincipalEquiv, shiftedPrincipal_block, add_comm]

/-- Its inverse is the original global reconstruction with
`z = B⁻¹ (y₊ - A y_C)`. -/
theorem shiftedPrincipalEquiv_symm_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) (q : PrincipalIndex I →₀ K) :
    (shiftedPrincipalEquiv D m hB).symm q =
      actualRealizer D m (shiftedPrincipalSplit K m q)
        ((LinearEquiv.ofBijective (removedToAdded D m) hB).symm
          ((shiftedPrincipalSplit K m q).2 -
            commonToAdded D m (shiftedPrincipalSplit K m q).1)) := by
  simp [shiftedPrincipalEquiv, actualRealizer]

end ExponentShift

end TauCeti
