/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Algebra.Module.LinearMap.Index
public import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import TauCeti.LinearAlgebra.Prod.FstProdCoprod
public import TauCeti.NumberTheory.ModularForms.VectorValued.ExponentShiftSchurObstruction.Coefficients

/-!
# The finite Schur block of a shifted principal part

Given the coefficient dictionary of
`TauCeti.NumberTheory.ModularForms.VectorValued.ExponentShiftSchurObstruction.Coefficients`,
this file identifies the shifted principal map with its coefficient block and computes its
kernel, cokernel, index (`LinearMap.index`), range and inverse.

The full coefficient block `(x, z) ↦ (x, A x + B z)` is the shear `LinearEquiv.skewProd`
composed with `LinearMap.id.prodMap B`, so its kernel, cokernel and bijectivity are read off
from the product-map API (`LinearMap.kerProdMapEquivOfInjective`,
`LinearMap.cokerProdMapEquivOfSurjective`, `Prod.map_injective`, `Prod.map_surjective`); the
shifted principal map is the full block composed with linear equivalences on both sides, and
its results are transported from the block.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1 (16 October 2013), §3.2, equation (23) (p. 10), Theorem 3.2
  (p. 11), and Proposition 3.1 (p. 13).

Theorem 3.2(a) gives index = −Tr λ + c for Gannon’s modular-form space. Relative to
an assumed bijective exponent Λ, this becomes −∑ mᵢ for the shift λ = Λ + m.
Proposition 3.1 gives the finite coefficient-matrix criterion and identifies its kernel and
transpose nullspace with the shifted kernel and cokernel. This file generalizes its coefficient
reduction to an abstract supplied dictionary, using native linear-algebra providers. It proves
the cokernel quotient description, but neither instantiates the dictionary on Gannon’s
modular-form space nor constructs the transpose-nullspace duality.

-/

public section

namespace TauCeti

universe u v w x

namespace ExponentShift

open _root_.LinearMap

variable {K : Type u}
variable {I : Type v} {W : Type w}

section Semiring

variable [Semiring K]
variable [AddCommMonoid W] [Module K W]


/-- The shifted principal map constructed from the supplied coefficient dictionary. -/
noncomputable def shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    W →ₗ[K] (PrincipalIndex I →₀ K) :=
  (shiftedPrincipalSplit K m).symm.toLinearMap.comp <|
    (fstProdCoprod (commonToAdded D m) (removedToAdded D m)).comp
      (oldCoordinateEquiv D m).toLinearMap

/-- In split coordinates, the shifted principal map is the full coefficient block
`(x, z) ↦ (x, A x + B z)`. -/
theorem shiftedPrincipalSplit_shiftedPrincipal_eq_fstProdCoprod (D : CoefficientModel K I W) (m :
    I → ℤ) (f : W) :
    shiftedPrincipalSplit K m (shiftedPrincipal D m f) =
      fstProdCoprod (commonToAdded D m) (removedToAdded D m) (oldCoordinateEquiv D m f) := by
  simp [shiftedPrincipal]

private theorem common_removed_reconstruct (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) :
    commonSection D m (oldCoordinateEquiv D m f).1 +
        removedSection D m (oldCoordinateEquiv D m f).2 = f := by
  apply (oldCoordinateEquiv D m).injective
  simp only [map_add, oldCoordinateEquiv_commonSection, oldCoordinateEquiv_removedSection,
    Prod.mk_add_mk, add_zero, zero_add]

/-- The added coefficients are the sum of the contributions from the common and removed data. -/
theorem added_eq_commonToAdded_add_removedToAdded (D : CoefficientModel K I W)
    (m : I → ℤ) (f : W) :
    D.added m f =
      commonToAdded D m (oldCoordinateEquiv D m f).1 +
        removedToAdded D m (oldCoordinateEquiv D m f).2 := by
  rw [commonToAdded_eq, removedToAdded_eq, ← map_add, common_removed_reconstruct]

/-- Exact common/added description of the constructed shifted principal coefficients. -/
theorem shiftedPrincipalSplit_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) (f : W) :
    shiftedPrincipalSplit K m (shiftedPrincipal D m f) =
      ((oldCoordinateEquiv D m f).1, D.added m f) := by
  rw [shiftedPrincipalSplit_shiftedPrincipal_eq_fstProdCoprod, fstProdCoprod_apply]
  apply Prod.ext
  · rfl
  · exact (added_eq_commonToAdded_add_removedToAdded D m f).symm

/-- An added shifted principal coordinate is its supplied old coefficient. -/
@[simp]
theorem shiftedPrincipal_added_coefficient (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (a : AddedIndex m) :
    shiftedPrincipal D m f ((shiftedIndexEquiv m).symm (Sum.inr a)) =
      D.coefficient a.val.fst a.val.snd f := by
  rw [← shiftedPrincipalSplit_added_apply]
  rw [shiftedPrincipalSplit_shiftedPrincipal]
  exact D.added_apply m f a

/-- A common shifted principal coordinate is its supplied old coefficient. -/
@[simp]
theorem shiftedPrincipal_common_coefficient (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (c : CommonIndex m) :
    shiftedPrincipal D m f ((shiftedIndexEquiv m).symm (Sum.inl c)) =
      D.coefficient c.val.fst c.val.snd f := by
  rw [← shiftedPrincipalSplit_common_apply, shiftedPrincipalSplit_shiftedPrincipal]
  exact oldCoordinateEquiv_common_apply D m f c

/-- Exact native coefficient reindexing under the integer exponent lift:
`a′ᵢ(n) = aᵢ(n + mᵢ)`. -/
@[simp] theorem shiftedPrincipal_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (f : W) (p : PrincipalIndex I) :
    shiftedPrincipal D m f p =
      D.coefficient p.val.fst (p.val.snd + m p.val.fst) f := by
  generalize hs : shiftedIndexEquiv m p = q
  have hp : p = (shiftedIndexEquiv m).symm q := by
    rw [← hs, Equiv.symm_apply_apply]
  rw [hp]
  cases q with
  | inl c =>
      rw [shiftedPrincipal_common_coefficient, shiftedIndexEquiv_symm_inl_val]
      simp
  | inr a =>
      rw [shiftedPrincipal_added_coefficient, shiftedIndexEquiv_symm_inr_val]
      simp

/-- Reindex an equal-size Schur block as an endomorphism of the removed-coordinate space. -/
noncomputable def squareSchurMap (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) :
    (RemovedIndex m →₀ K) →ₗ[K] (RemovedIndex m →₀ K) :=
  (Finsupp.domLCongr e.symm).toLinearMap.comp (removedToAdded D m)

/-- The square Schur map evaluates by reindexing the added output coordinate. -/
@[simp] theorem squareSchurMap_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) (z : RemovedIndex m →₀ K) (a : RemovedIndex m) :
    squareSchurMap D m e z a = removedToAdded D m z (e a) := by
  simp [squareSchurMap, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-- The element of `W` with prescribed common and removed old coordinates. -/
noncomputable def ofOldCoordinates (D : CoefficientModel K I W) (m : I → ℤ)
    (x : CommonIndex m →₀ K) (z : RemovedIndex m →₀ K) : W :=
  (oldCoordinateEquiv D m).symm (x, z)

/-- The realizer has the prescribed common and removed old coordinates. -/
@[simp] theorem oldCoordinateEquiv_ofOldCoordinates (D : CoefficientModel K I W) (m : I → ℤ)
    (x : CommonIndex m →₀ K) (z : RemovedIndex m →₀ K) :
    oldCoordinateEquiv D m (ofOldCoordinates D m x z) = (x, z) := by
  rw [ofOldCoordinates, LinearEquiv.apply_symm_apply]

end Semiring

section Ring

variable [Ring K] [AddCommMonoid W] [Module K W]

/-- The shifted principal map is injective exactly when its canonical Schur block is
injective. -/
theorem shiftedPrincipal_injective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Injective (shiftedPrincipal D m) ↔ Function.Injective (removedToAdded D m) := by
  rw [← fstProdCoprod_injective_iff (commonToAdded D m), shiftedPrincipal, LinearMap.coe_comp,
    LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_injective, EquivLike.injective_comp]

/-- The shifted principal map is surjective exactly when its canonical Schur block is
surjective. -/
theorem shiftedPrincipal_surjective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Surjective (shiftedPrincipal D m) ↔ Function.Surjective (removedToAdded D m) := by
  rw [← fstProdCoprod_surjective_iff (commonToAdded D m), shiftedPrincipal, LinearMap.coe_comp,
    LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_surjective, EquivLike.surjective_comp]

/-- The shifted principal map is bijective exactly when its Schur block is bijective. -/
theorem shiftedPrincipal_bijective_iff (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Bijective (shiftedPrincipal D m) ↔ Function.Bijective (removedToAdded D m) :=
  and_congr (shiftedPrincipal_injective_iff D m) (shiftedPrincipal_surjective_iff D m)

/-- If every shift is nonnegative, the shifted principal map is injective. -/
theorem shiftedPrincipal_injective_of_nonneg (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) : Function.Injective (shiftedPrincipal D m) := by
  apply (shiftedPrincipal_injective_iff D m).2
  intro x y _
  ext e
  exact (isEmpty_removedIndex_of_nonneg m hm).false e |>.elim

/-- If every shift is nonpositive, the shifted principal map is surjective. -/
theorem shiftedPrincipal_surjective_of_nonpos (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) : Function.Surjective (shiftedPrincipal D m) := by
  apply (shiftedPrincipal_surjective_iff D m).2
  intro y
  refine ⟨0, ?_⟩
  ext a
  exact (isEmpty_addedIndex_of_nonpos m hm).false a |>.elim

/-- The zero shift recovers a genuine principal equivalence. -/
theorem shiftedPrincipal_zero_bijective (D : CoefficientModel K I W) :
    Function.Bijective (shiftedPrincipal D (fun _ => 0)) :=
  ⟨shiftedPrincipal_injective_of_nonneg D _ (fun _ => le_rfl),
    shiftedPrincipal_surjective_of_nonpos D _ (fun _ => le_rfl)⟩

/-- With no cusp carrier every integer-shifted principal map is an equivalence. -/
theorem shiftedPrincipal_bijective_of_isEmpty [IsEmpty I]
    (D : CoefficientModel K I W) (m : I → ℤ) :
    Function.Bijective (shiftedPrincipal D m) :=
  ⟨shiftedPrincipal_injective_of_nonneg D m (fun i => isEmptyElim i),
    shiftedPrincipal_surjective_of_nonpos D m (fun i => isEmptyElim i)⟩

/-- The kernel of the shifted principal map on `W` is equivalent to the Schur kernel. -/
noncomputable def kerShiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ) :
    LinearMap.ker (shiftedPrincipal D m) ≃ₗ[K] LinearMap.ker (removedToAdded D m) :=
  (LinearMap.kerEquivOfComp (oldCoordinateEquiv D m) (shiftedPrincipalSplit K m)
    (LinearMap.ext (shiftedPrincipalSplit_shiftedPrincipal_eq_fstProdCoprod D m))).trans
      (kerFstProdCoprodEquiv _ _)

/-- The range of the shifted principal map is the range of the full coefficient block
`(x, z) ↦ (x, A x + B z)`, transported to the shifted principal coordinates. -/
theorem range_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    LinearMap.range (shiftedPrincipal D m) =
      (LinearMap.range (fstProdCoprod (commonToAdded D m) (removedToAdded D m))).map
        (shiftedPrincipalSplit K m).symm.toLinearMap := by
  rw [shiftedPrincipal, LinearMap.range_comp, LinearEquiv.range_comp]

/-- The cokernel equivalence in the original shifted principal coordinates. -/
noncomputable def cokerShiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ) :
    ((PrincipalIndex I →₀ K) ⧸ LinearMap.range (shiftedPrincipal D m)) ≃ₗ[K]
      (AddedIndex m →₀ K) ⧸ LinearMap.range (removedToAdded D m) :=
  (LinearMap.cokerEquivOfComp (oldCoordinateEquiv D m) (shiftedPrincipalSplit K m)
    (LinearMap.ext (shiftedPrincipalSplit_shiftedPrincipal_eq_fstProdCoprod D m))).trans
      (cokerFstProdCoprodEquiv _ _)

private theorem removedToAdded_eq_zero_of_nonneg (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) : removedToAdded D m = 0 :=
  LinearMap.ext fun x => by
    rw [show x = 0 from Finsupp.ext fun e => (isEmpty_removedIndex_of_nonneg m hm).false e |>.elim,
      map_zero, LinearMap.zero_apply]

private theorem removedToAdded_eq_zero_of_nonpos (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) : removedToAdded D m = 0 :=
  LinearMap.ext fun _ => Finsupp.ext fun a => (isEmpty_addedIndex_of_nonpos m hm).false a |>.elim

/-- The kernel equivalence extracts the removed old coordinate. -/
@[simp] theorem kerShiftedPrincipalEquiv_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (f : LinearMap.ker (shiftedPrincipal D m)) :
    (kerShiftedPrincipalEquiv D m f).val = (oldCoordinateEquiv D m f.val).2 := by
  simp [kerShiftedPrincipalEquiv]

/-- The inverse kernel equivalence reconstructs the zero-common old coordinates. -/
@[simp] theorem kerShiftedPrincipalEquiv_symm_apply (D : CoefficientModel K I W)
    (m : I → ℤ) (z : LinearMap.ker (removedToAdded D m)) :
    ((kerShiftedPrincipalEquiv D m).symm z).val =
      (oldCoordinateEquiv D m).symm (0, z.val) := by
  simp [kerShiftedPrincipalEquiv]

/-- The obstruction class is the sheared added coordinate of the principal data. -/
@[simp] theorem cokerShiftedPrincipalEquiv_mk (D : CoefficientModel K I W) (m : I → ℤ)
    (q : PrincipalIndex I →₀ K) :
    cokerShiftedPrincipalEquiv D m (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk ((shiftedPrincipalSplit K m q).2 -
        commonToAdded D m (shiftedPrincipalSplit K m q).1) := by
  simp [cokerShiftedPrincipalEquiv]

/-- The inverse cokernel equivalence inserts zero common shifted coordinates. -/
@[simp] theorem cokerShiftedPrincipalEquiv_symm_mk (D : CoefficientModel K I W)
    (m : I → ℤ) (a : AddedIndex m →₀ K) :
    (cokerShiftedPrincipalEquiv D m).symm (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ((shiftedPrincipalSplit K m).symm (0, a)) := by
  simp [cokerShiftedPrincipalEquiv]

/-- A nonneg exponent shift has the explicit added-window cokernel. -/
noncomputable def cokerShiftedPrincipalEquivAdded (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) :
    ((PrincipalIndex I →₀ K) ⧸ LinearMap.range (shiftedPrincipal D m)) ≃ₗ[K]
      (AddedIndex m →₀ K) :=
  (cokerShiftedPrincipalEquiv D m).trans <| Submodule.quotEquivOfEqBot _ <|
    LinearMap.range_eq_bot.2 (removedToAdded_eq_zero_of_nonneg D m hm)

/-- A nonpos exponent shift has the explicit removed-window kernel. -/
noncomputable def kerShiftedPrincipalEquivRemoved (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) :
    LinearMap.ker (shiftedPrincipal D m) ≃ₗ[K] (RemovedIndex m →₀ K) :=
  (kerShiftedPrincipalEquiv D m).trans <| LinearEquiv.ofTop _ <|
    LinearMap.ker_eq_top.2 (removedToAdded_eq_zero_of_nonpos D m hm)

/-- For nonnegative shifts the obstruction is the sheared added coordinate itself. -/
@[simp] theorem cokerShiftedPrincipalEquivAdded_mk (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) (q : PrincipalIndex I →₀ K) :
    cokerShiftedPrincipalEquivAdded D m hm (Submodule.Quotient.mk q) =
      (shiftedPrincipalSplit K m q).2 - commonToAdded D m (shiftedPrincipalSplit K m q).1 := by
  simp [cokerShiftedPrincipalEquivAdded]

/-- The inverse explicit cokernel equivalence inserts zero common shifted coordinates. -/
@[simp] theorem cokerShiftedPrincipalEquivAdded_symm_apply (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, 0 ≤ m i) (a : AddedIndex m →₀ K) :
    (cokerShiftedPrincipalEquivAdded D m hm).symm a =
      Submodule.Quotient.mk ((shiftedPrincipalSplit K m).symm (0, a)) := by
  simp [cokerShiftedPrincipalEquivAdded]

/-- For nonpositive shifts the kernel is computed by its removed old coordinate. -/
@[simp] theorem kerShiftedPrincipalEquivRemoved_apply (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) (f : LinearMap.ker (shiftedPrincipal D m)) :
    kerShiftedPrincipalEquivRemoved D m hm f = (oldCoordinateEquiv D m f.val).2 := by
  simp [kerShiftedPrincipalEquivRemoved]

/-- The inverse explicit kernel equivalence reconstructs zero-common old coordinates. -/
@[simp] theorem kerShiftedPrincipalEquivRemoved_symm_apply (D : CoefficientModel K I W)
    (m : I → ℤ) (hm : ∀ i, m i ≤ 0) (z : RemovedIndex m →₀ K) :
    ((kerShiftedPrincipalEquivRemoved D m hm).symm z).val =
      (oldCoordinateEquiv D m).symm (0, z) := by
  simp [kerShiftedPrincipalEquivRemoved]

end Ring

section Ring

variable [Ring K] [AddCommGroup W] [Module K W]

/-- The shifted principal map and its Schur block have the same index.

Unlike the surrounding kernel, cokernel, bijectivity, realization and determinant API, this
statement needs an additive group on `W` because `LinearMap.index` is defined for maps between
additive groups. -/
theorem index_shiftedPrincipal (D : CoefficientModel K I W) (m : I → ℤ) :
    (shiftedPrincipal D m).index = (removedToAdded D m).index := by
  rw [shiftedPrincipal, LinearMap.index_equiv_comp, LinearMap.index_comp_equiv, index_fstProdCoprod]

end Ring

section Ring

variable [Ring K] [AddCommMonoid W] [Module K W]

/-- A solution of the Schur equation gives an element of `W` with the prescribed shifted principal
data. -/
theorem shiftedPrincipalSplit_shiftedPrincipal_ofOldCoordinates (D : CoefficientModel K I W) (m : I
    → ℤ)
    (y : (CommonIndex m →₀ K) × (AddedIndex m →₀ K))
    (z : RemovedIndex m →₀ K)
    (hz : removedToAdded D m z = y.2 - commonToAdded D m y.1) :
    shiftedPrincipalSplit K m (shiftedPrincipal D m (ofOldCoordinates D m y.1 z)) = y := by
  rw [shiftedPrincipalSplit_shiftedPrincipal_eq_fstProdCoprod]
  simpa only [oldCoordinateEquiv_ofOldCoordinates] using
    fstProdCoprod_mk_eq_of_eq_sub (commonToAdded D m) (removedToAdded D m) y z hz

/-- Exact realization criterion for arbitrary finitely supported shifted principal data. -/
theorem mem_range_shiftedPrincipal_iff (D : CoefficientModel K I W) (m : I → ℤ)
    (q : PrincipalIndex I →₀ K) :
    q ∈ LinearMap.range (shiftedPrincipal D m) ↔
      (shiftedPrincipalSplit K m q).2 -
          commonToAdded D m (shiftedPrincipalSplit K m q).1 ∈
        LinearMap.range (removedToAdded D m) := by
  rw [range_shiftedPrincipal, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
    mem_range_fstProdCoprod_iff]

/-- The shifted principal equivalence when the Schur block is bijective. In split coordinates,
it is the shear `LinearEquiv.skewProd` with diagonal blocks `id` and `B`. -/
noncomputable def shiftedPrincipalEquiv (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) :
    W ≃ₗ[K] (PrincipalIndex I →₀ K) :=
  (oldCoordinateEquiv D m).trans
    ((LinearEquiv.refl K _).skewProd (LinearEquiv.ofBijective (removedToAdded D m) hB)
      (commonToAdded D m)) |>.trans (shiftedPrincipalSplit K m).symm

/-- The shifted principal equivalence has the same forward map as the principal map. -/
@[simp]
theorem shiftedPrincipalEquiv_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) (f : W) :
    shiftedPrincipalEquiv D m hB f = shiftedPrincipal D m f := by
  apply (shiftedPrincipalSplit K m).injective
  simp [shiftedPrincipalEquiv, shiftedPrincipalSplit_shiftedPrincipal_eq_fstProdCoprod, add_comm]

/-- For split shifted data `(y_C, y₊)`, the inverse returns the element of `W` with old
coordinates `(y_C, B⁻¹ (y₊ - A y_C))`. -/
@[simp] theorem shiftedPrincipalEquiv_symm_apply (D : CoefficientModel K I W) (m : I → ℤ)
    (hB : Function.Bijective (removedToAdded D m)) (q : PrincipalIndex I →₀ K) :
    (shiftedPrincipalEquiv D m hB).symm q =
      ofOldCoordinates D m (shiftedPrincipalSplit K m q).1
        ((LinearEquiv.ofBijective (removedToAdded D m) hB).symm
          ((shiftedPrincipalSplit K m q).2 -
            commonToAdded D m (shiftedPrincipalSplit K m q).1)) := by
  simp [shiftedPrincipalEquiv, ofOldCoordinates]

end Ring

section CommRing

variable [CommRing K] [AddCommMonoid W] [Module K W]

/-- The determinant of the square Schur map after the supplied index equivalence. -/
noncomputable def schurDeterminant (D : CoefficientModel K I W) (m : I → ℤ)
    (e : RemovedIndex m ≃ AddedIndex m) : K :=
  LinearMap.det (squareSchurMap D m e)

/-- The Schur determinant is the determinant of its explicit coefficient matrix. -/
theorem schurDeterminant_eq_det (D : CoefficientModel K I W) (m : I → ℤ)
    [Fintype (RemovedIndex m)] [DecidableEq (RemovedIndex m)]
    (e : RemovedIndex m ≃ AddedIndex m) :
    schurDeterminant D m e = Matrix.det (Matrix.of fun r s ↦ schurEntry D m (e r) s) := by
  rw [schurDeterminant, ← LinearMap.det_toMatrix (Finsupp.basisSingleOne)]
  congr 1
  ext r s
  simp [LinearMap.toMatrix_apply, squareSchurMap_apply, removedToAdded_single]

/-- In equal finite dimensions, the shifted principal map is bijective exactly when the
finite Schur determinant is a unit. -/
theorem shiftedPrincipal_bijective_iff_isUnit_schurDeterminant
    (D : CoefficientModel K I W) (m : I → ℤ) [Finite (RemovedIndex m)]
    (e : RemovedIndex m ≃ AddedIndex m) :
    Function.Bijective (shiftedPrincipal D m) ↔ IsUnit (schurDeterminant D m e) := by
  rw [shiftedPrincipal_bijective_iff,
    ← EquivLike.comp_bijective (removedToAdded D m) (Finsupp.domLCongr (R := K) e.symm),
    schurDeterminant, ← LinearMap.isUnit_iff_isUnit_det,
    Module.End.isUnit_iff]
  simp only [squareSchurMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]

/-- For one removed and one added coordinate, the shifted principal map is bijective exactly when
its unique Schur entry is a unit. -/
theorem shiftedPrincipal_bijective_iff_isUnit_single_schurEntry
    (D : CoefficientModel K I W) (m : I → ℤ)
    (a : AddedIndex m) (e : RemovedIndex m)
    (ha : ∀ a' : AddedIndex m, a' = a) (he : ∀ e' : RemovedIndex m, e' = e) :
    Function.Bijective (shiftedPrincipal D m) ↔ IsUnit (schurEntry D m a e) := by
  let : Unique (RemovedIndex m) := ⟨⟨e⟩, he⟩
  let : Unique (AddedIndex m) := ⟨⟨a⟩, ha⟩
  let e' : RemovedIndex m ≃ AddedIndex m := Equiv.ofUnique _ _
  rw [shiftedPrincipal_bijective_iff_isUnit_schurDeterminant D m e']
  rw [schurDeterminant_eq_det]
  simp only [Matrix.det_unique]
  simp only [Matrix.of_apply]
  rw [ha (e' default), he default]

end CommRing

section Field

variable [Field K] [AddCommMonoid W] [Module K W]

/-- Over a field, bijectivity is equivalent to a nonzero finite Schur determinant. -/
theorem shiftedPrincipal_bijective_iff_schurDeterminant_ne_zero
    (D : CoefficientModel K I W) (m : I → ℤ) [Finite (RemovedIndex m)]
    (e : RemovedIndex m ≃ AddedIndex m) :
    Function.Bijective (shiftedPrincipal D m) ↔ schurDeterminant D m e ≠ 0 := by
  rw [shiftedPrincipal_bijective_iff_isUnit_schurDeterminant, isUnit_iff_ne_zero]

/-- Over a field, bijectivity in singleton windows is equivalent to a nonzero Schur entry. -/
theorem shiftedPrincipal_bijective_iff_single_schurEntry_ne_zero
    (D : CoefficientModel K I W) (m : I → ℤ)
    (a : AddedIndex m) (e : RemovedIndex m)
    (ha : ∀ a' : AddedIndex m, a' = a) (he : ∀ e' : RemovedIndex m, e' = e) :
    Function.Bijective (shiftedPrincipal D m) ↔ schurEntry D m a e ≠ 0 := by
  rw [shiftedPrincipal_bijective_iff_isUnit_single_schurEntry D m a e ha he,
    isUnit_iff_ne_zero]

end Field

section DivisionRing

variable [DivisionRing K] [AddCommGroup W] [Module K W]

/-- Before evaluating the finite interval cardinalities, the index is exactly
`#Removed - #Added`. -/
theorem index_shiftedPrincipal_eq_card_sub
    (D : CoefficientModel K I W) (m : I → ℤ) [Fintype (RemovedIndex m)] [Fintype (AddedIndex m)] :
    (shiftedPrincipal D m).index =
      (Fintype.card (RemovedIndex m) : ℤ) - Fintype.card (AddedIndex m) := by
  rw [index_shiftedPrincipal, LinearMap.index_eq_of_finiteDimensional]
  simp [Module.finrank_finsupp_self]

/-- Exact exponent-shift index formula. -/
theorem index_shiftedPrincipal_eq_neg_sum [Fintype I]
    (D : CoefficientModel K I W) (m : I → ℤ) :
    (shiftedPrincipal D m).index = -∑ i, m i := by
  rw [index_shiftedPrincipal_eq_card_sub, card_removed_sub_card_added]

end DivisionRing

end ExponentShift

end TauCeti
