/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ExponentShiftSchurObstruction.Coefficients

/-!
# The finite Schur block of a shifted principal part

Given the coefficient dictionary of
`TauCeti.NumberTheory.ModularForms.Terry.ExponentShiftSchurObstruction.Coefficients`, this file
identifies the shifted principal map with an explicit finite Schur block and computes its kernel,
cokernel, Fredholm index, range and inverse.

The source follows `TauCetiRoadmap/VectorValuedModularFunctions/README.md`, §2.2.
-/

public section

namespace TauCeti

open LinearMap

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
    C × Eminus →ₗ[K] C × Eplus where
  toFun p := (p.1, A p.1 + B p.2)
  map_add' p q := by
    apply Prod.ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
  map_smul' a p := by ext <;> simp

@[simp]
theorem schurMap_apply (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) (p : C × Eminus) :
    schurMap A B p = (p.1, A p.1 + B p.2) := by simp [schurMap]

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

/-- The explicit target shear removing the common-data contribution `A x`. -/
def targetShear (A : C →ₗ[K] Eplus) : (C × Eplus) ≃ₗ[K] C × Eplus where
  toFun p := (p.1, p.2 - A p.1)
  invFun p := (p.1, p.2 + A p.1)
  map_add' p q := by
    apply Prod.ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
  map_smul' a p := by ext <;> simp [smul_sub]
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp]
theorem targetShear_apply (A : C →ₗ[K] Eplus) (p : C × Eplus) :
    targetShear A p = (p.1, p.2 - A p.1) := by simp [targetShear]

@[simp]
theorem targetShear_symm_apply (A : C →ₗ[K] Eplus) (p : C × Eplus) :
    (targetShear A).symm p = (p.1, p.2 + A p.1) := by simp [targetShear]

/-- After the target shear, the shifted principal map is exactly `id × B`. -/
theorem targetShear_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) (p : C × Eminus) :
    targetShear A (schurMap A B p) = (p.1, B p.2) := by
  ext <;> simp [schurMap, targetShear]

/-- The kernel of the full block is canonically the kernel of its finite Schur block. -/
def kerSchurEquiv (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    LinearMap.ker (schurMap A B) ≃ₗ[K] LinearMap.ker B where
  toFun p := ⟨p.val.snd, by
    have hfst : p.val.fst = 0 := by
      simpa [schurMap] using congrArg Prod.fst p.property
    have hsnd := congrArg Prod.snd p.property
    simpa [schurMap, hfst] using hsnd⟩
  invFun z := ⟨(0, z.val), by ext <;> simp [schurMap]⟩
  map_add' p q := rfl
  map_smul' a p := rfl
  left_inv p := by
    apply Subtype.ext
    have hfst : p.val.fst = 0 := by
      simpa [schurMap] using congrArg Prod.fst p.property
    ext <;> simp [hfst]
  right_inv z := rfl

@[simp]
theorem kerSchurEquiv_apply (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (p : LinearMap.ker (schurMap A B)) : (kerSchurEquiv A B p).val = p.val.snd := by
  simp [kerSchurEquiv]

theorem schurMap_injective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Injective (schurMap A B) ↔ Function.Injective B := by
  constructor
  · intro h z z' hz
    have hp : schurMap A B (0, z) = schurMap A B (0, z') := by
      ext <;> simp [schurMap, hz]
    exact congrArg Prod.snd (h hp)
  · intro h p q hp
    have hfst : p.1 = q.1 := by
      simpa [schurMap] using congrArg Prod.fst hp
    have hsnd := congrArg Prod.snd hp
    have hB : B p.2 = B q.2 := by
      simpa [schurMap, hfst] using hsnd
    exact Prod.ext hfst (h hB)

theorem schurMap_surjective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Surjective (schurMap A B) ↔ Function.Surjective B := by
  constructor
  · intro h y
    obtain ⟨p, hp⟩ := h (0, y)
    refine ⟨p.2, ?_⟩
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    simp only [schurMap_apply] at h₁ h₂
    simpa [h₁] using h₂
  · intro h p
    obtain ⟨z, hz⟩ := h (p.2 - A p.1)
    refine ⟨(p.1, z), ?_⟩
    ext
    · rfl
    · simp [schurMap, hz]

theorem schurMap_bijective_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Function.Bijective (schurMap A B) ↔ Function.Bijective B := by
  constructor
  · rintro ⟨hi, hs⟩
    exact ⟨(schurMap_injective_iff A B).1 hi, (schurMap_surjective_iff A B).1 hs⟩
  · rintro ⟨hi, hs⟩
    exact ⟨(schurMap_injective_iff A B).2 hi, (schurMap_surjective_iff A B).2 hs⟩

/-- The constructed shifted principal map is injective exactly when its canonical finite Schur
block is injective. -/
theorem shiftedPrincipal_injective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Injective (shiftedPrincipal D m) ↔ Function.Injective (removedToAdded D m) := by
  constructor
  · intro h z z' hz
    let f := (oldCoordinateEquiv D m).symm (0, z)
    let g := (oldCoordinateEquiv D m).symm (0, z')
    have hfg : shiftedPrincipal D m f = shiftedPrincipal D m g := by
      apply (shiftedPrincipalSplit K m).injective
      rw [shiftedPrincipal_block, shiftedPrincipal_block]
      ext
      · simp [f, g]
      · simp [schurMap, f, g, hz]
    have := congrArg (oldCoordinateEquiv D m) (h hfg)
    simpa [f, g] using congrArg Prod.snd this
  · intro h f g hfg
    apply (oldCoordinateEquiv D m).injective
    apply (schurMap_injective_iff (commonToAdded D m) (removedToAdded D m)).2 h
    rw [← shiftedPrincipal_block, ← shiftedPrincipal_block, hfg]

/-- The constructed shifted principal map is surjective exactly when its canonical finite Schur
block is surjective. -/
theorem shiftedPrincipal_surjective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Surjective (shiftedPrincipal D m) ↔ Function.Surjective (removedToAdded D m) := by
  constructor
  · intro h y
    obtain ⟨f, hf⟩ := h ((shiftedPrincipalSplit K m).symm (0, y))
    refine ⟨(oldCoordinateEquiv D m f).2, ?_⟩
    have hs := congrArg (shiftedPrincipalSplit K m) hf
    rw [shiftedPrincipal_block] at hs
    have hfst := congrArg Prod.fst hs
    have hsnd := congrArg Prod.snd hs
    simp only [LinearEquiv.apply_symm_apply] at hfst hsnd
    have hx : (oldCoordinateEquiv D m f).1 = 0 := by
      simpa [schurMap] using hfst
    simpa [schurMap, hx] using hsnd
  · intro h q
    let y := shiftedPrincipalSplit K m q
    obtain ⟨z, hz⟩ := h (y.2 - commonToAdded D m y.1)
    refine ⟨(oldCoordinateEquiv D m).symm (y.1, z), ?_⟩
    apply (shiftedPrincipalSplit K m).injective
    rw [shiftedPrincipal_block]
    ext
    · simp [y]
    · simp [schurMap, y, hz]

/-- Bijectivity of the actual shifted principal map is completely controlled by `B`. -/
theorem shiftedPrincipal_bijective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Bijective (shiftedPrincipal D m) ↔ Function.Bijective (removedToAdded D m) := by
  exact and_congr (shiftedPrincipal_injective_iff D m)
    (shiftedPrincipal_surjective_iff D m)

/-- Reindex an equal-size Schur block as an endomorphism of the removed-coordinate space. -/
noncomputable def squareSchurMap (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) :
    (RemovedIndex m →₀ K) →ₗ[K] (RemovedIndex m →₀ K) :=
  (Finsupp.domLCongr e.symm).toLinearMap.comp (removedToAdded D m)

/-- The exact finite Schur determinant after the supplied equal-size reindexing. -/
noncomputable def schurDeterminant (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) : K :=
  LinearMap.det (squareSchurMap D m e)

private theorem removedToAdded_bijective_iff_square (D : CoefficientModel K I W)
    (m : I → ℤ) (e : RemovedIndex m ≃ AddedIndex m) :
    Function.Bijective (removedToAdded D m) ↔ Function.Bijective (squareSchurMap D m e) := by
  let E : (AddedIndex m →₀ K) ≃ₗ[K] (RemovedIndex m →₀ K) :=
    Finsupp.domLCongr e.symm
  constructor
  · rintro ⟨hi, hs⟩
    constructor
    · exact E.injective.comp hi
    · intro y
      obtain ⟨x, hx⟩ := hs (E.symm y)
      refine ⟨x, ?_⟩
      change E (removedToAdded D m x) = y
      rw [hx, E.apply_symm_apply]
  · rintro ⟨hi, hs⟩
    constructor
    · intro x y hxy
      apply hi
      change E (removedToAdded D m x) = E (removedToAdded D m y)
      rw [hxy]
    · intro y
      obtain ⟨x, hx⟩ := hs (E y)
      refine ⟨x, ?_⟩
      apply E.injective
      change E (removedToAdded D m x) = E y at hx
      exact hx

/-- In equal finite dimensions, the actual shifted principal map is bijective exactly when the
finite Schur determinant is nonzero. -/
theorem shiftedPrincipal_bijective_iff_schurDeterminant_ne_zero [Finite I]
    (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) :
    Function.Bijective (shiftedPrincipal D m) ↔ schurDeterminant D m e ≠ 0 := by
  let fintypeI : Fintype I := Fintype.ofFinite I
  rw [shiftedPrincipal_bijective_iff, removedToAdded_bijective_iff_square]
  · let f := squareSchurMap D m e
    constructor
    · intro h hdet
      have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 h.1
      exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet) hker
    · intro hdet
      have hker : LinearMap.ker f = ⊥ := by
        by_contra h
        exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
      have hi : Function.Injective f := LinearMap.ker_eq_bot.1 hker
      exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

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
    LinearMap.ker (shiftedPrincipal D m) ≃ₗ[K] LinearMap.ker (removedToAdded D m) where
  toFun f := ⟨(oldCoordinateEquiv D m f.val).2, by
    have hs := congrArg (shiftedPrincipalSplit K m) f.property
    rw [shiftedPrincipal_block] at hs
    have hx : (oldCoordinateEquiv D m f.val).1 = 0 := by
      simpa [schurMap] using congrArg Prod.fst hs
    simpa [schurMap, hx] using congrArg Prod.snd hs⟩
  invFun z := ⟨(oldCoordinateEquiv D m).symm (0, z.val), by
    apply (shiftedPrincipalSplit K m).injective
    rw [shiftedPrincipal_block]
    simp [schurMap]⟩
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp
  left_inv f := by
    apply Subtype.ext
    apply (oldCoordinateEquiv D m).injective
    have hs := congrArg (shiftedPrincipalSplit K m) f.property
    rw [shiftedPrincipal_block] at hs
    have hx : (oldCoordinateEquiv D m f.val).1 = 0 := by
      simpa [schurMap] using congrArg Prod.fst hs
    apply Prod.ext
    · simpa using hx.symm
    · simp
  right_inv z := by ext; simp

/-- The cokernel of a linear map, presented as the quotient by its range. -/
abbrev Cokernel {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) := N ⧸ LinearMap.range f

private def shearProjection (A : C →ₗ[K] Eplus) : C × Eplus →ₗ[K] Eplus where
  toFun y := y.2 - A y.1
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' a p := by simp [smul_sub]

private def cokerForward (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Cokernel (schurMap A B) →ₗ[K] Cokernel B :=
  (LinearMap.range (schurMap A B)).liftQ
    ((LinearMap.range B).mkQ.comp (shearProjection A)) <| by
      rintro p ⟨z, rfl⟩
      simp [shearProjection, schurMap, Submodule.Quotient.mk_eq_zero]

private def cokerBackward (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Cokernel B →ₗ[K] Cokernel (schurMap A B) :=
  (LinearMap.range B).liftQ
    ((LinearMap.range (schurMap A B)).mkQ.comp (LinearMap.inr K C Eplus)) <| by
      rintro y ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      apply (Submodule.Quotient.mk_eq_zero _).2
      exact ⟨(0, z), by simp [schurMap]⟩

/-- The cokernel of the infinite block is canonically the cokernel of the finite Schur block. -/
noncomputable def cokerSchurEquiv (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Cokernel (schurMap A B) ≃ₗ[K] Cokernel B :=
  LinearEquiv.ofLinearMap (cokerForward A B) (cokerBackward A B)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range B) y
      simp [cokerForward, cokerBackward, shearProjection])
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (schurMap A B)) y
      apply (Submodule.Quotient.eq _).2
      refine ⟨(-y.1, 0), ?_⟩
      rw [schurMap_apply]
      apply Prod.ext
      · simp
      · simp [shearProjection])

private noncomputable def shiftedCokerForward (D : CoefficientModel K I W) (m : I → ℤ) :
    Cokernel (shiftedPrincipal D m) →ₗ[K] Cokernel (removedToAdded D m) :=
  (LinearMap.range (shiftedPrincipal D m)).liftQ
    ((LinearMap.range (removedToAdded D m)).mkQ.comp <|
      (shearProjection (commonToAdded D m)).comp
        (shiftedPrincipalSplit K m).toLinearMap) <| by
      rintro q ⟨f, rfl⟩
      rw [LinearMap.mem_ker]
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨(oldCoordinateEquiv D m f).2, ?_⟩
      change removedToAdded D m (oldCoordinateEquiv D m f).2 =
        shearProjection (commonToAdded D m)
          (shiftedPrincipalSplit K m (shiftedPrincipal D m f))
      rw [shiftedPrincipal_block]
      simp [shearProjection, schurMap]

private noncomputable def shiftedCokerBackward (D : CoefficientModel K I W) (m : I → ℤ) :
    Cokernel (removedToAdded D m) →ₗ[K] Cokernel (shiftedPrincipal D m) :=
  (LinearMap.range (removedToAdded D m)).liftQ
    ((LinearMap.range (shiftedPrincipal D m)).mkQ.comp <|
      (shiftedPrincipalSplit K m).symm.toLinearMap.comp
        (LinearMap.inr K (CommonIndex m →₀ K) (AddedIndex m →₀ K))) <| by
      rintro y ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨(oldCoordinateEquiv D m).symm (0, z), ?_⟩
      apply (shiftedPrincipalSplit K m).injective
      rw [shiftedPrincipal_block]
      simp [schurMap]

/-- The cokernel equivalence in the original shifted principal coordinates. -/
noncomputable def cokerShiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ) :
    Cokernel (shiftedPrincipal D m) ≃ₗ[K] Cokernel (removedToAdded D m) :=
  LinearEquiv.ofLinearMap (shiftedCokerForward D m) (shiftedCokerBackward D m)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (removedToAdded D m)) y
      simp [shiftedCokerForward, shiftedCokerBackward, shearProjection])
    (by
      apply LinearMap.ext
      intro q
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (shiftedPrincipal D m)) q
      apply (Submodule.Quotient.eq _).2
      refine ⟨(oldCoordinateEquiv D m).symm
        (-(shiftedPrincipalSplit K m q).1, 0), ?_⟩
      apply (shiftedPrincipalSplit K m).injective
      rw [shiftedPrincipal_block]
      apply Prod.ext
      · simp [shearProjection, schurMap]
      · simp [shearProjection, schurMap])

/-- If the codomain is zero, the kernel of a map is its whole domain. -/
def kerEquivOfCodomainSubsingleton {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (B : M →ₗ[K] N) (hN : ∀ y : N, y = 0) : LinearMap.ker B ≃ₗ[K] M where
  toFun x := x.val
  invFun x := ⟨x, hN (B x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- If the domain is zero, the cokernel of a map is its whole codomain. -/
noncomputable def cokerEquivOfDomainSubsingleton {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (B : M →ₗ[K] N) (hM : ∀ x : M, x = 0) : Cokernel B ≃ₗ[K] N :=
  LinearEquiv.ofLinearMap
    ((LinearMap.range B).liftQ LinearMap.id <| by
      rintro y ⟨x, rfl⟩
      rw [hM x]
      simp)
    (LinearMap.range B).mkQ
    (by
      apply LinearMap.ext
      intro y
      rfl)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range B) y
      rfl)

/-- A nonnegative exponent shift has the explicit finite added-window cokernel. -/
noncomputable def cokerShiftedPrincipalEquivAdded (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) :
    Cokernel (shiftedPrincipal D m) ≃ₗ[K] (AddedIndex m →₀ K) :=
  (cokerShiftedPrincipalEquiv D m).trans <|
    cokerEquivOfDomainSubsingleton (removedToAdded D m) <| by
      intro x
      ext e
      exact (removedIndex_false_of_nonnegative m hm e).elim

/-- A nonpositive exponent shift has the explicit finite removed-window kernel. -/
noncomputable def kerShiftedPrincipalEquivRemoved (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) :
    LinearMap.ker (shiftedPrincipal D m) ≃ₗ[K] (RemovedIndex m →₀ K) :=
  (kerShiftedPrincipalEquiv D m).trans <|
    kerEquivOfCodomainSubsingleton (removedToAdded D m) <| by
      intro y
      ext a
      exact (addedIndex_false_of_nonpositive m hm a).elim

private theorem finsupp_eq_single_of_unique {J : Type*} (e : J)
    (he : ∀ e' : J, e' = e) (x : J →₀ K) : x = Finsupp.single e (x e) := by
  ext e'
  rw [he e']
  simp

private theorem removedToAdded_apply_of_unique (D : CoefficientModel K I W)
    (m : I → ℤ) (a : AddedIndex m) (e : RemovedIndex m)
    (he : ∀ e' : RemovedIndex m, e' = e)
    (x : RemovedIndex m →₀ K) :
    removedToAdded D m x a = x e * schurEntry D m a e := by
  rw [finsupp_eq_single_of_unique e he x]
  have hs : Finsupp.single e (x e) = (x e) • Finsupp.single e 1 := by
    ext e'
    by_cases h : e = e' <;> simp [h]
  rw [hs, map_smul]
  simp [removedToAdded_single]

/-- For one removed and one added coordinate, the actual mixed shift is bijective exactly when
its unique Schur entry is nonzero. -/
theorem shiftedPrincipal_bijective_iff_single_schurEntry_ne_zero
    (D : CoefficientModel K I W) (m : I → ℤ)
    (a : AddedIndex m) (e : RemovedIndex m)
    (ha : ∀ a' : AddedIndex m, a' = a) (he : ∀ e' : RemovedIndex m, e' = e) :
    Function.Bijective (shiftedPrincipal D m) ↔ schurEntry D m a e ≠ 0 := by
  rw [shiftedPrincipal_bijective_iff]
  constructor
  · intro hB hzero
    have hz : removedToAdded D m (Finsupp.single e 1) = 0 := by
      ext a'
      rw [ha a', removedToAdded_single, hzero]
      simp
    have hsingle := hB.1 (show
      removedToAdded D m (Finsupp.single e 1) = removedToAdded D m 0 by simpa using hz)
    have := DFunLike.congr_fun hsingle e
    simp at this
  · intro hentry
    constructor
    · intro x y hxy
      rw [finsupp_eq_single_of_unique e he x, finsupp_eq_single_of_unique e he y]
      congr 1
      have hv := DFunLike.congr_fun hxy a
      rw [removedToAdded_apply_of_unique D m a e he,
        removedToAdded_apply_of_unique D m a e he] at hv
      exact mul_right_cancel₀ hentry hv
    · intro y
      refine ⟨Finsupp.single e (y a / schurEntry D m a e), ?_⟩
      ext a'
      rw [ha a', removedToAdded_apply_of_unique D m a e he]
      simp [hentry]

section Finite

/-- The Fredholm index, with finite kernel and cokernel dimensions. -/
noncomputable def fredholmIndex {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) : ℤ :=
  (Module.finrank K (LinearMap.ker f) : ℤ) - (Module.finrank K (Cokernel f) : ℤ)

theorem finrank_ker_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Module.finrank K (LinearMap.ker (schurMap A B)) =
      Module.finrank K (LinearMap.ker B) :=
  LinearEquiv.finrank_eq (kerSchurEquiv A B)

theorem finrank_coker_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    Module.finrank K (Cokernel (schurMap A B)) = Module.finrank K (Cokernel B) :=
  LinearEquiv.finrank_eq (cokerSchurEquiv A B)

/-- The common infinite summand cancels from the index. -/
theorem fredholmIndex_schurMap (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus) :
    fredholmIndex (schurMap A B) = fredholmIndex B := by
  simp only [fredholmIndex, finrank_ker_schurMap, finrank_coker_schurMap]

/-- Rank-nullity turns the finite Schur index into `dim E₋ - dim E₊`. -/
theorem fredholmIndex_eq_finrank_sub {M N : Type x}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [Module.Finite K M] [Module.Finite K N] [HasRankNullity.{x} K]
    [StrongRankCondition K] (B : M →ₗ[K] N) :
    fredholmIndex B = (Module.finrank K M : ℤ) - Module.finrank K N := by
  have hdom := (LinearMap.ker B).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq B.quotKerEquivRange] at hdom
  have hcod := (LinearMap.range B).finrank_quotient_add_finrank
  change (Module.finrank K (LinearMap.ker B) : ℤ) -
      Module.finrank K (N ⧸ LinearMap.range B) =
    (Module.finrank K M : ℤ) - Module.finrank K N
  omega

theorem fredholmIndex_schurMap_eq_finrank_sub
    {M N : Type x} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [Module.Finite K M] [Module.Finite K N] [HasRankNullity.{x} K]
    [StrongRankCondition K] (A : C →ₗ[K] N) (B : M →ₗ[K] N) :
    fredholmIndex (schurMap A B) =
      (Module.finrank K M : ℤ) - Module.finrank K N := by
  rw [fredholmIndex_schurMap, fredholmIndex_eq_finrank_sub]

theorem finrank_ker_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    Module.finrank K (LinearMap.ker (shiftedPrincipal D m)) =
      Module.finrank K (LinearMap.ker (removedToAdded D m)) :=
  LinearEquiv.finrank_eq (kerShiftedPrincipalEquiv D m)

theorem finrank_coker_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    Module.finrank K (Cokernel (shiftedPrincipal D m)) =
      Module.finrank K (Cokernel (removedToAdded D m)) :=
  LinearEquiv.finrank_eq (cokerShiftedPrincipalEquiv D m)

/-- The infinite common summand cancels from the actual shifted principal index. -/
theorem fredholmIndex_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    fredholmIndex (shiftedPrincipal D m) = fredholmIndex (removedToAdded D m) := by
  simp only [fredholmIndex, finrank_ker_shiftedPrincipal, finrank_coker_shiftedPrincipal]

/-- Before evaluating the finite interval cardinalities, the index is exactly
`#Removed - #Added`. -/
theorem fredholmIndex_shiftedPrincipal_eq_card_sub [Fintype I]
    [HasRankNullity.{max u v} K] [StrongRankCondition K]
    (D : CoefficientModel K I W) (m : I → ℤ) :
    fredholmIndex (shiftedPrincipal D m) =
      (Fintype.card (RemovedIndex m) : ℤ) - Fintype.card (AddedIndex m) := by
  rw [fredholmIndex_shiftedPrincipal, fredholmIndex_eq_finrank_sub]
  simp [Module.finrank_finsupp_self]

/-- Exact exponent-shift index formula. -/
theorem fredholmIndex_shiftedPrincipal_eq_neg_sum [Fintype I]
    [HasRankNullity.{max u v} K] [StrongRankCondition K]
    (D : CoefficientModel K I W) (m : I → ℤ) :
    fredholmIndex (shiftedPrincipal D m) = -∑ i, m i := by
  rw [fredholmIndex_shiftedPrincipal_eq_card_sub, card_removed_sub_card_added]

end Finite

/-- A target is realized precisely when its sheared added coordinate lies in the range of `B`. -/
theorem mem_range_schurMap_iff (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (y : C × Eplus) :
    y ∈ LinearMap.range (schurMap A B) ↔ y.2 - A y.1 ∈ LinearMap.range B := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.2, by simp [schurMap]⟩
  · rintro ⟨z, hz⟩
    refine ⟨(y.1, z), ?_⟩
    ext
    · rfl
    · rw [schurMap_apply, Prod.snd, hz]
      abel_nf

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
  constructor
  · rintro ⟨f, rfl⟩
    rw [shiftedPrincipal_block]
    exact (mem_range_schurMap_iff (commonToAdded D m) (removedToAdded D m) _).1
      ⟨oldCoordinateEquiv D m f, rfl⟩
  · intro h
    obtain ⟨z, hz⟩ := h
    let y := shiftedPrincipalSplit K m q
    refine ⟨actualRealizer D m y z, ?_⟩
    apply (shiftedPrincipalSplit K m).injective
    apply actualRealizer_spec
    simpa [y] using hz

/-- Two realizers of the same shifted data are equal exactly when their removed components agree;
in particular, injectivity of `B` gives uniqueness. -/
theorem schurMap_eq_of_eq_of_injective (A : C →ₗ[K] Eplus) (B : Eminus →ₗ[K] Eplus)
    (hB : Function.Injective B) {p q : C × Eminus}
    (h : schurMap A B p = schurMap A B q) : p = q :=
  (schurMap_injective_iff A B).2 hB h

/-- The complete inverse of the block map when the finite Schur block is invertible. -/
def schurEquiv (A : C →ₗ[K] Eplus) (B : Eminus ≃ₗ[K] Eplus) :
    (C × Eminus) ≃ₗ[K] C × Eplus where
  toFun := schurMap A B
  invFun y := (y.1, B.symm (y.2 - A y.1))
  map_add' p q := by ext <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' a p := by simp
  left_inv p := by ext <;> simp [schurMap]
  right_inv y := by ext <;> simp [schurMap]

@[simp]
theorem schurEquiv_apply (A : C →ₗ[K] Eplus) (B : Eminus ≃ₗ[K] Eplus)
    (p : C × Eminus) : schurEquiv A B p = (p.1, A p.1 + B p.2) := by
  simp [schurEquiv, schurMap]

@[simp]
theorem schurEquiv_symm_apply (A : C →ₗ[K] Eplus) (B : Eminus ≃ₗ[K] Eplus)
    (y : C × Eplus) : (schurEquiv A B).symm y = (y.1, B.symm (y.2 - A y.1)) := by
  simp [schurEquiv]

/-- The complete actual shifted principal equivalence when the finite Schur block is bijective. -/
noncomputable def shiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) :
    W ≃ₗ[K] (PrincipalIndex I →₀ K) :=
  (oldCoordinateEquiv D m).trans
    (schurEquiv (commonToAdded D m)
      (LinearEquiv.ofBijective (removedToAdded D m) hB)) |>.trans
        (shiftedPrincipalSplit K m).symm

@[simp]
theorem shiftedPrincipalEquiv_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) (f : W) :
    shiftedPrincipalEquiv D m hB f = shiftedPrincipal D m f := by
  apply (shiftedPrincipalSplit K m).injective
  simp [shiftedPrincipalEquiv, shiftedPrincipal_block, schurEquiv_apply]

/-- Its inverse is the original global reconstruction with
`z = B⁻¹ (y₊ - A y_C)`. -/
theorem shiftedPrincipalEquiv_symm_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) (q : PrincipalIndex I →₀ K) :
    (shiftedPrincipalEquiv D m hB).symm q =
      actualRealizer D m (shiftedPrincipalSplit K m q)
        ((LinearEquiv.ofBijective (removedToAdded D m) hB).symm
          ((shiftedPrincipalSplit K m q).2 -
            commonToAdded D m (shiftedPrincipalSplit K m q).1)) := by
  simp [shiftedPrincipalEquiv, actualRealizer, schurEquiv_symm_apply]

end ExponentShift

end TauCeti
