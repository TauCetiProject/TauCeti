/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Equalizer

/-!
# The central and derived parts of a full Chevalley Lie algebra

Scalar extension retains the full cocharacter lattice of the integral Chevalley algebra.
Its derived algebra is spanned by all root vectors and the coroot Cartan vectors when two
is invertible. Over every coefficient ring its center is the common kernel of the roots in the
toral module. Over a `ℚ`-algebra the center and the derived ideal are complementary.
No splitting of the integral cocharacter lattice is required.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§8 and 25.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.

The scalar-extension coordinates and the generator calculation of the derived ideal follow
`Matrix.FullShellLieAlgebra.baseChangeEquiv` and the proofs in
`TauCeti.Algebra.Lie.NormTwoShell.FullCartan.Derived`.
-/

public section

open scoped TensorProduct
open Module Set

namespace RootPairing.ChevalleyLieAlgebra

noncomputable section

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants)

section Coordinates

variable (A : Type*) [Ring A]

open Classical in
/-- Coordinates of the scalar extension, with the full toral module as first factor. -/
def baseChangeEquiv : A ⊗[ℤ] ChevalleyLieAlgebra c ≃ₗ[A]
    (A ⊗[ℤ] Y) × (ι →₀ A) :=
  LinearEquiv.baseChange ℤ A _ _ (equivProd c) ≪≫ₗ
    TensorProduct.prodRight ℤ A A Y (ι →₀ ℤ) ≪≫ₗ
    (LinearEquiv.refl A _).prodCongr (TensorProduct.finsuppScalarRight ℤ A A ι)

@[simp] theorem baseChangeEquiv_tmul_fst (a : A) (x : ChevalleyLieAlgebra c) :
    (baseChangeEquiv c A (a ⊗ₜ[ℤ] x)).1 = a ⊗ₜ[ℤ] (equivProd c x).1 := by
  simp [baseChangeEquiv]

@[simp] theorem baseChangeEquiv_tmul_snd_apply (a : A) (x : ChevalleyLieAlgebra c) (i : ι) :
    (baseChangeEquiv c A (a ⊗ₜ[ℤ] x)).2 i = (equivProd c x).2 i • a := by
  simp [baseChangeEquiv]

@[simp] theorem baseChangeEquiv_cartan (y : A ⊗[ℤ] Y) :
    baseChangeEquiv c A ((cartan c).baseChange A y) = (y, 0) := by
  induction y using TensorProduct.inductionOn with
  | tmul a y => apply Prod.ext <;> simp [Finsupp.ext_iff]
  | add y z hy hz => simp [hy, hz]

@[simp] theorem baseChangeEquiv_tmul_root (a : A) (i : ι) :
    baseChangeEquiv c A (a ⊗ₜ[ℤ] root c i) = (0, Finsupp.single i a) := by
  classical
  apply Prod.ext
  · simp
  · ext j; by_cases h : i = j <;> simp [h]

/-- Reconstruct an element from its toral coordinate and its root coefficients. -/
theorem baseChangeEquiv_symm_apply (y : A ⊗[ℤ] Y) (f : ι →₀ A) :
    (baseChangeEquiv c A).symm (y, f) =
      (cartan c).baseChange A y + f.sum (fun i a ↦ a ⊗ₜ[ℤ] root c i) := by
  apply (baseChangeEquiv c A).injective
  simp only [LinearEquiv.apply_symm_apply, map_add, baseChangeEquiv_cartan, map_finsuppSum,
    baseChangeEquiv_tmul_root]
  apply Prod.ext
  · simp [Finsupp.sum, Prod.fst_sum]
  · simpa only [Finsupp.sum, Prod.snd_add, Prod.snd_sum, Prod.snd_zero, zero_add] using
      (Finsupp.sum_single f).symm

end Coordinates

/-- Every bracket has toral coordinate in the integral span of the coroots. -/
theorem lie_mem_span_cartan_coroot_root (x y : ChevalleyLieAlgebra c) :
    ⁅x, y⁆ ∈ Submodule.span ℤ (range (fun i ↦ cartan c (P.coroot i)) ∪ range (root c)) := by
  classical
  let S := Submodule.span ℤ (range (fun i ↦ cartan c (P.coroot i)) ∪ range (root c))
  have hr (i : ι) : root c i ∈ S := Submodule.subset_span (Or.inr (mem_range_self i))
  have hb (i j : ι) : rootBracket c i j ∈ S := by
    by_cases h : P.root i + P.root j = 0
    · rw [rootBracket_of_add_eq_zero c h]
      exact Submodule.subset_span (Or.inl (mem_range_self i))
    · by_cases hm : P.root i + P.root j ∈ range P.root
      · obtain ⟨k, hk⟩ := hm
        rw [rootBracket_of_root_eq_add c hk]
        exact S.smul_mem _ (hr k)
      · rw [rootBracket_of_notMem_of_add_ne_zero c hm h]
        exact S.zero_mem
  have h : (bracketBilin c).compr₂ S.mkQ = 0 := by
    refine linearMap_ext (fun y ↦ linearMap_ext (fun z ↦ ?_) fun j ↦ ?_)
      fun i ↦ linearMap_ext (fun z ↦ ?_) fun j ↦ ?_ <;>
      simp only [LinearMap.compr₂_apply, bracketBilin_apply_apply, LinearMap.zero_apply]
    · simp
    · exact (Submodule.Quotient.mk_eq_zero S).mpr (by
        simpa only [cartan_lie_root] using S.smul_mem _ (hr j))
    · exact (Submodule.Quotient.mk_eq_zero S).mpr (by
        simpa only [root_lie_cartan] using S.neg_mem (S.smul_mem _ (hr i)))
    · exact (Submodule.Quotient.mk_eq_zero S).mpr (by
        simpa only [root_lie_root] using hb i j)
  exact (Submodule.Quotient.mk_eq_zero S).mp (congr($h x y))

variable (A : Type*) [CommRing A]

/-- Every coroot Cartan vector belongs to the derived algebra after any scalar extension. -/
theorem tmul_cartan_coroot_mem_derivedSeries_one (i : ι) :
    (1 : A) ⊗ₜ[ℤ] cartan c (P.coroot i) ∈
      LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1 := by
  have h := LieSubmodule.lie_mem_lie
    (I := (⊤ : LieIdeal A (A ⊗[ℤ] ChevalleyLieAlgebra c)))
    (N := (⊤ : LieIdeal A (A ⊗[ℤ] ChevalleyLieAlgebra c)))
    (x := (1 : A) ⊗ₜ[ℤ] root c i) (m := (1 : A) ⊗ₜ[ℤ] root c (P.reflectionPerm i i))
    (by trivial) (by trivial)
  simpa using h

/-- With two invertible, every root vector is a commutator with its own coroot. -/
theorem tmul_root_mem_derivedSeries_one [Invertible (2 : A)] (i : ι) :
    (1 : A) ⊗ₜ[ℤ] root c i ∈
      LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1 := by
  have h := LieSubmodule.lie_mem_lie
    (I := (⊤ : LieIdeal A (A ⊗[ℤ] ChevalleyLieAlgebra c)))
    (N := (⊤ : LieIdeal A (A ⊗[ℤ] ChevalleyLieAlgebra c)))
    (x := (⅟ (2 : A)) ⊗ₜ[ℤ] cartan c (P.coroot i)) (m := (1 : A) ⊗ₜ[ℤ] root c i)
    (by trivial) (by trivial)
  have heq : ⁅(⅟ (2 : A)) ⊗ₜ[ℤ] cartan c (P.coroot i), (1 : A) ⊗ₜ[ℤ] root c i⁆ =
      (1 : A) ⊗ₜ[ℤ] root c i := by
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, cartan_lie_root,
      P.root_coroot_eq_pairing, P.pairing_same, two_smul ℤ,
      TensorProduct.tmul_add, ← TensorProduct.add_tmul]
    congr 1
    simpa only [two_mul] using mul_invOf_self (2 : A)
  rwa [heq] at h

/-- Over any ring with two invertible, the derived algebra is spanned by the coroot Cartan
vectors and all root lines. -/
theorem derivedSeries_one_eq_span [Invertible (2 : A)] :
    (LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1).toSubmodule =
      Submodule.span A (range (fun i ↦ (1 : A) ⊗ₜ[ℤ] cartan c (P.coroot i)) ∪
        range (fun i ↦ (1 : A) ⊗ₜ[ℤ] root c i)) := by
  apply le_antisymm
  · have h : (LieAlgebra.derivedSeries ℤ (ChevalleyLieAlgebra c) 1).toSubmodule ≤
        Submodule.span ℤ (range (fun i ↦ cartan c (P.coroot i)) ∪ range (root c)) := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.span_le.mpr fun _ ⟨x, y, hxy⟩ ↦ hxy ▸
        lie_mem_span_cartan_coroot_root c x y
    rw [LieAlgebra.derivedSeries_baseChange, LieSubmodule.coe_baseChange]
    refine (Submodule.baseChange_mono A h).trans ?_
    simp only [Submodule.baseChange_span, image_union, ← range_comp, Function.comp_def]
    exact le_rfl
  · refine Submodule.span_le.mpr ?_
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact tmul_cartan_coroot_mem_derivedSeries_one c A i
    · exact tmul_root_mem_derivedSeries_one c A i

variable {A} in
/-- Linear maps on a scalar-extended Chevalley algebra are determined by the integral Cartan
generators and root vectors. -/
theorem baseChange_linearMap_ext {N : Type*} [AddCommGroup N] [Module A N]
    {f g : A ⊗[ℤ] ChevalleyLieAlgebra c →ₗ[A] N}
    (hc : ∀ y, f (1 ⊗ₜ[ℤ] cartan c y) = g (1 ⊗ₜ[ℤ] cartan c y))
    (hr : ∀ i, f (1 ⊗ₜ[ℤ] root c i) = g (1 ⊗ₜ[ℤ] root c i)) : f = g := by
  have h : (f.restrictScalars ℤ).comp (TensorProduct.mk ℤ A _ 1) =
      (g.restrictScalars ℤ).comp (TensorProduct.mk ℤ A _ 1) := linearMap_ext hc hr
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  have hx : f (1 ⊗ₜ[ℤ] x) = g (1 ⊗ₜ[ℤ] x) := LinearMap.congr_fun h x
  simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    using congrArg (a • ·) hx

/-- In coordinates, the derived ideal has exactly the coroot span as its toral part; all root
coordinates are unrestricted. -/
theorem mem_derivedSeries_one_iff [Invertible (2 : A)]
    (x : A ⊗[ℤ] ChevalleyLieAlgebra c) :
    x ∈ LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1 ↔
      (baseChangeEquiv c A x).1 ∈
        Submodule.span A (range fun i ↦ (1 : A) ⊗ₜ[ℤ] P.coroot i) := by
  let D := (LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1).toSubmodule
  let T := Submodule.span A (range fun i ↦ (1 : A) ⊗ₜ[ℤ] P.coroot i)
  constructor
  · intro hx
    have h : D ≤ T.comap ((LinearMap.fst A _ _).comp (baseChangeEquiv c A).toLinearMap) := by
      dsimp only [D]
      rw [derivedSeries_one_eq_span]
      refine Submodule.span_le.mpr ?_
      rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · simpa [T] using Submodule.subset_span
          (mem_range_self (f := fun i ↦ (1 : A) ⊗ₜ[ℤ] P.coroot i) i)
      · simp
    exact h hx
  · intro hx
    have hcartan (y : A ⊗[ℤ] Y) (hy : y ∈ T) : (cartan c).baseChange A y ∈ D := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        simpa [D] using tmul_cartan_coroot_mem_derivedSeries_one c A i
      | zero => simp
      | add y z _ _ hy hz => simpa using D.add_mem hy hz
      | smul a y _ hy => simpa using D.smul_mem a hy
    rw [← (baseChangeEquiv c A).symm_apply_apply x, baseChangeEquiv_symm_apply]
    apply D.add_mem (hcartan _ hx)
    exact D.sum_mem fun i _ ↦ by
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        D.smul_mem ((baseChangeEquiv c A x).2 i)
        (tmul_root_mem_derivedSeries_one c A i)

@[simp] theorem baseChange_cartan_lie_cartan (y z : A ⊗[ℤ] Y) :
    ⁅(cartan c).baseChange A y, (cartan c).baseChange A z⁆ = 0 := by
  induction y using TensorProduct.inductionOn with
  | tmul a y =>
    induction z using TensorProduct.inductionOn with
    | tmul b z => simp
    | add z w hz hw => rw [map_add, LieRing.lie_add, hz, hw, add_zero]
  | add y w hy hw => rw [map_add, LieRing.add_lie, hy, hw, add_zero]

/-- The scalar-extended Cartan action is evaluation of the scalar-extended root. -/
@[simp] theorem baseChange_cartan_lie_root
    (y : A ⊗[ℤ] Y) (a : A) (i : ι) :
    ⁅(cartan c).baseChange A y, a ⊗ₜ[ℤ] root c i⁆ =
      ((P.root' i).baseChange A y * a) ⊗ₜ[ℤ] root c i := by
  induction y using TensorProduct.inductionOn with
  | tmul b y =>
    simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_assoc, mul_left_comm]
  | add y z hy hz =>
    simp [hy, hz, add_mul, TensorProduct.add_tmul]

/-- A scalar-extended toral vector is central exactly when all roots annihilate it. -/
theorem baseChange_cartan_mem_center_iff (y : A ⊗[ℤ] Y) :
    (cartan c).baseChange A y ∈ LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c) ↔
      ∀ i, (P.root' i).baseChange A y = 0 := by
  constructor
  · intro h i
    have hi := congrArg (fun z ↦ (baseChangeEquiv c A z).2 i) (h (1 ⊗ₜ[ℤ] root c i))
    rw [← lie_skew, baseChange_cartan_lie_root] at hi
    simpa using hi
  · intro h
    have hz : LieAlgebra.ad A (A ⊗[ℤ] ChevalleyLieAlgebra c)
        ((cartan c).baseChange A y) = 0 := by
      apply baseChange_linearMap_ext c
      · intro z
        simpa using baseChange_cartan_lie_cartan c A y ((1 : A) ⊗ₜ[ℤ] z)
      · intro i
        simpa using baseChange_cartan_lie_root c A y 1 i |>.trans (by
          rw [h i]
          simp)
    intro x
    rw [← lie_skew]
    exact neg_eq_zero.mpr (LinearMap.congr_fun hz x)

omit [Finite ι] in
/-- A coefficient is zero if it is annihilated by all values of a root and all values of its
coroot. These values cannot all be even, since the root and its coroot pair to two. -/
private theorem eq_zero_of_forall_root_mul_eq_zero_of_forall_coroot_mul_eq_zero
    (P : RootPairing ι ℤ X Y) {A : Type*} [CommRing A] {a : A} (i : ι)
    (hroot : ∀ y, (P.root' i y : A) * a = 0) (hcoroot : ∀ x, (P.coroot' i x : A) * a = 0) :
    a = 0 := by
  have htwo : (2 : A) * a = 0 := by simpa using hroot (P.coroot i)
  by_cases h : ∀ y, 2 ∣ P.root' i y
  · choose f hf using h
    let g : Dual ℤ Y :=
      { toFun := f
        map_add' := fun y z ↦ by
          have := (P.root' i).map_add y z
          rw [hf, hf y, hf z] at this
          omega
        map_smul' := fun n y ↦ by
          have := (P.root' i).map_smul n y
          rw [hf, hf y, smul_eq_mul, mul_left_comm] at this
          exact mul_left_cancel₀ two_ne_zero this }
    obtain ⟨x, hx⟩ := P.toPerfPair.surjective g
    have hone : P.coroot' i x = 1 := by
      have h₁ : P.coroot' i x = f (P.coroot i) := LinearMap.congr_fun hx (P.coroot i)
      have h₂ := hf (P.coroot i)
      rw [P.root'_coroot_eq_pairing, P.pairing_same] at h₂
      omega
    simpa [hone] using hcoroot x
  · push Not at h
    obtain ⟨y, hy⟩ := h
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hy)
    have := hroot y
    rw [hk] at this
    push_cast at this
    linear_combination this - (k : A) * htwo

/-- Bracketing with the opposite root vector reads off a root coordinate times the coroot. -/
private theorem baseChangeEquiv_lie_root_reflectionPerm_fst
    (x : A ⊗[ℤ] ChevalleyLieAlgebra c) (i : ι) :
    (baseChangeEquiv c A ⁅x, (1 : A) ⊗ₜ[ℤ] root c (P.reflectionPerm i i)⁆).1 =
      (baseChangeEquiv c A x).2 i ⊗ₜ[ℤ] P.coroot i := by
  classical
  let toral := (LinearMap.fst ℤ Y (ι →₀ ℤ)).comp (equivProd c).toLinearMap
  let coord := (Finsupp.lapply i).comp ((LinearMap.snd ℤ Y (ι →₀ ℤ)).comp (equivProd c).toLinearMap)
  have h : toral.comp ((bracketBilin c).flip (root c (P.reflectionPerm i i))) =
      coord.smulRight (P.coroot i) := by
    refine linearMap_ext (by simp [toral, coord]) fun j ↦ ?_
    by_cases hij : j = i
    · subst j; simp [toral, coord]
    · have hne : P.root j + -P.root i ≠ 0 := by
        simpa [← sub_eq_add_neg, sub_eq_zero] using hij
      simp [toral, coord, hij, hne]
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    have hx : (equivProd c ⁅x, root c (P.reflectionPerm i i)⁆).1 =
        (equivProd c x).2 i • P.coroot i := LinearMap.congr_fun h x
    simp [hx, TensorProduct.smul_tmul']
  | add x z hx hz => simp [hx, hz, TensorProduct.add_tmul]

/-- Over every coefficient ring, the center consists of the common root kernel in the toral
coordinate and zero root coordinates. This retains all central directions of the full cocharacter
lattice. -/
theorem mem_center_baseChange_iff (x : A ⊗[ℤ] ChevalleyLieAlgebra c) :
    x ∈ LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c) ↔
      (baseChangeEquiv c A x).2 = 0 ∧
        ∀ i, (P.root' i).baseChange A (baseChangeEquiv c A x).1 = 0 := by
  have hcoord (y : Y) (i : ι) :
      (baseChangeEquiv c A ⁅(1 : A) ⊗ₜ[ℤ] cartan c y, x⁆).2 i =
        (P.root' i y : A) * (baseChangeEquiv c A x).2 i := by
    induction x using TensorProduct.inductionOn with
    | tmul a x => simp [equivProd_cartan_lie_snd, mul_comm, mul_left_comm]
    | add x z hx hz => simp [LieRing.lie_add, hx, hz, mul_add]
  have heq (hr : (baseChangeEquiv c A x).2 = 0) :
      x = (cartan c).baseChange A (baseChangeEquiv c A x).1 :=
    (baseChangeEquiv c A).injective (by rw [baseChangeEquiv_cartan]; exact Prod.ext rfl hr)
  constructor
  · intro hx
    have hr : (baseChangeEquiv c A x).2 = 0 := by
      ext i
      refine eq_zero_of_forall_root_mul_eq_zero_of_forall_coroot_mul_eq_zero P i
        (fun y ↦ ?_) fun z ↦ ?_
      · rw [← hcoord, hx, map_zero, Prod.snd_zero, Finsupp.zero_apply]
      · have h := baseChangeEquiv_lie_root_reflectionPerm_fst c A x i
        rw [← lie_skew, hx, neg_zero, map_zero, Prod.fst_zero] at h
        simpa [RootPairing.coroot'] using
          congrArg (Module.Dual.baseChange A (P.toLinearMap z)) h.symm
    exact ⟨hr, (baseChange_cartan_mem_center_iff c A _).mp (heq hr ▸ hx)⟩
  · rintro ⟨hr, hy⟩
    rw [heq hr]
    exact (baseChange_cartan_mem_center_iff c A _).mpr hy

/-- For flat coefficients, the integral center formula extends to the scalar-extended toral
module. In particular rationalization preserves the entire integral central lattice. -/
theorem center_baseChange_eq_map [Module.Flat ℤ A] :
    (LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c)).toSubmodule =
      (((⨅ i : ι, LinearMap.ker (P.root' i)).baseChange A).map ((cartan c).baseChange A)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hker (y : A ⊗[ℤ] Y) : y ∈ (⨅ i : ι, LinearMap.ker (P.root' i)).baseChange A ↔
      ∀ i, (P.root' i).baseChange A y = 0 := by
    let f : Y →ₗ[ℤ] ι → ℤ := LinearMap.pi P.root'
    have hf (i : ι) : TensorProduct.piScalarRight ℤ A A ι (f.baseChange A y) i =
        (P.root' i).baseChange A y := by
      induction y using TensorProduct.inductionOn with
      | tmul a y => simp [f]
      | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]
    have hy : y ∈ (LinearMap.ker f).baseChange A ↔ f.baseChange A y = 0 := by
      rw [← LinearMap.mem_ker]
      exact (SetLike.ext_iff.mp (Module.Flat.ker_lTensor_eq A A f) y).symm
    rw [← LinearMap.ker_pi, hy, ← (TensorProduct.piScalarRight ℤ A A ι).map_eq_zero_iff,
      funext_iff]
    simp only [hf, Pi.zero_apply]
  ext x
  simp only [LieSubmodule.mem_toSubmodule, Submodule.mem_map, hker]
  constructor
  · intro hx
    obtain ⟨hr, hy⟩ := (mem_center_baseChange_iff c A x).mp hx
    exact ⟨_, hy, (baseChangeEquiv c A).injective (by
      rw [baseChangeEquiv_cartan]; exact Prod.ext rfl hr.symm)⟩
  · rintro ⟨y, hy, rfl⟩
    exact (baseChange_cartan_mem_center_iff c A y).mpr hy

omit [Finite ι] in
/-- If the sum of the coroots weighted by the root values of `y` vanishes, all these root values
vanish. Pairing the sum with `y` under the coroot form gives a positive combination of squares. -/
private theorem root'_eq_zero_of_sum_smul_coroot_eq_zero (P : RootPairing ι ℤ X Y) [Fintype ι]
    {y : Y} (hy : ∑ i, P.root' i y • P.coroot i = 0) (j : ι) : P.root' j y = 0 := by
  have hlen (i : ι) : 0 < P.CorootForm (P.coroot i) (P.coroot i) :=
    P.flip.rootForm_pos_of_ne_zero (Submodule.subset_span (mem_range_self i)) (P.flip.ne_zero i)
  have hi (i : ι) : P.CorootForm (P.coroot i) (P.coroot i) * P.root' i y =
      2 * P.CorootForm (P.coroot i) y := by
    have h := congrArg (fun x ↦ P.toLinearMap x y) (P.corootForm_self_smul_root i)
    simpa [← P.toLinearMap_apply_CoPolarization] using h
  have hsum : ∑ i, P.CorootForm (P.coroot i) (P.coroot i) * (P.root' i y * P.root' i y) = 0 := by
    have h := congrArg (fun z ↦ P.CorootForm z y) hy
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      map_zero, LinearMap.zero_apply] at h
    calc
      _ = ∑ i, 2 * (P.root' i y * P.CorootForm (P.coroot i) y) :=
        Finset.sum_congr rfl fun i _ ↦ by linear_combination P.root' i y * hi i
      _ = 0 := by rw [← Finset.mul_sum, h, mul_zero]
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hlen i).le (mul_self_nonneg _)).mp hsum j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left (hlen j).ne')

omit [Finite ι] in
/-- An integral multiple of the projection onto the coroot span factors through the root values.
The vectors `v i` lie in the coroot lattice, and `N` is the nonzero multiple. -/
private theorem exists_smul_projection_corootSpan (P : RootPairing ι ℤ X Y) [Fintype ι] :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ v : ι → Y, (∀ i, v i ∈ P.corootSpan ℤ) ∧
      (∀ j, ∑ i, P.root' i (P.coroot j) • v i = N • P.coroot j) ∧
      ∀ j y, P.root' j (∑ i, P.root' i y • v i) = N * P.root' j y := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  have : HasUniqueDiv Y := .of_isTorsionFree ℤ Y
  -- `φ` is an integral form of the projection, whose kernel is the common root kernel.
  let φ : Y →ₗ[ℤ] Y := ∑ i, (P.root' i).smulRight (P.coroot i)
  have hφ (y : Y) : φ y = ∑ i, P.root' i y • P.coroot i := by simp [φ]
  have hφL (y : Y) : φ y ∈ P.corootSpan ℤ := by
    rw [hφ]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have hker {y : Y} (hy : φ y = 0) (j : ι) : P.root' j y = 0 :=
    root'_eq_zero_of_sum_smul_coroot_eq_zero P ((hφ y).symm.trans hy) j
  have hzero {y : Y} (hy : y ∈ P.corootSpan ℤ) (h : ∀ i, P.root' i y = 0) : y = 0 :=
    Submodule.disjoint_def.mp P.flip.disjoint_rootSpan_corootKer y hy
      (P.flip.mem_corootKer.mpr h)
  let e : P.corootSpan ℤ →ₗ[ℤ] P.corootSpan ℤ := (φ.codRestrict _ hφL).domRestrict _
  have he : Function.Injective e := (injective_iff_map_eq_zero e).mpr fun y hy ↦
    Subtype.ext (hzero y.property (hker (congrArg Subtype.val hy)))
  have : Module.Finite ℤ (P.corootSpan ℤ) := Module.Finite.span_of_finite ℤ (finite_range _)
  have : Finite (P.corootSpan ℤ ⧸ LinearMap.range e) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj he)
  have hN (i : ι) : ∃ v, e v = Nat.card (P.corootSpan ℤ ⧸ LinearMap.range e) •
      ⟨P.coroot i, Submodule.subset_span (mem_range_self i)⟩ := by
    rw [← LinearMap.mem_range, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact card_nsmul_eq_zero'
  choose v hv using hN
  have hφv (y : Y) : φ (∑ i, P.root' i y • (v i : Y)) =
      φ (Nat.card (P.corootSpan ℤ ⧸ LinearMap.range e) • y) := by
    have h (i : ι) : φ (v i) = Nat.card (P.corootSpan ℤ ⧸ LinearMap.range e) • P.coroot i :=
      congrArg Subtype.val (hv i)
    simp only [map_sum, map_smul, h, map_nsmul, hφ y, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  have hroot (j : ι) (y : Y) : P.root' j (∑ i, P.root' i y • (v i : Y)) =
      Nat.card (P.corootSpan ℤ ⧸ LinearMap.range e) * P.root' j y := by
    have h := hker ((map_sub φ _ _).trans (sub_eq_zero.mpr (hφv y))) j
    rwa [map_sub, sub_eq_zero, map_nsmul, nsmul_eq_mul] at h
  refine ⟨_, Nat.card_pos.ne', fun i ↦ v i, fun i ↦ (v i).property, fun j ↦ ?_, hroot⟩
  refine sub_eq_zero.mp (hzero (Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (v i).property) (Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span (mem_range_self j)))) fun i ↦ ?_)
  rw [map_sub, hroot]
  simp

variable [Algebra ℚ A]

/-- Over a `ℚ`-algebra, the scalar-extended coroot span and the common kernel of the
scalar-extended roots are complementary. -/
private theorem isCompl_span_coroot_iInf_ker (P : RootPairing ι ℤ X Y) :
    IsCompl (Submodule.span A (range fun i ↦ (1 : A) ⊗ₜ[ℤ] P.coroot i))
      (⨅ i, LinearMap.ker ((P.root' i).baseChange A)) := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨N, hN, v, hv, hvcoroot, hvroot⟩ := exists_smul_projection_corootSpan P
  have hunit : IsUnit (N : A) := by
    simpa using (IsUnit.mk0 (N : ℚ) (Nat.cast_ne_zero.mpr hN)).map (algebraMap ℚ A)
  let T := Submodule.span A (range fun i ↦ (1 : A) ⊗ₜ[ℤ] P.coroot i)
  let π : A ⊗[ℤ] Y →ₗ[A] A ⊗[ℤ] Y :=
    ∑ i, ((P.root' i).baseChange A).smulRight ((1 : A) ⊗ₜ[ℤ] v i)
  have hπ (y : A ⊗[ℤ] Y) : π y = ∑ i, (P.root' i).baseChange A y • (1 : A) ⊗ₜ[ℤ] v i := by
    simp [π]
  have hπtmul (a : A) (y : Y) : π (a ⊗ₜ[ℤ] y) = a ⊗ₜ[ℤ] ∑ i, P.root' i y • v i := by
    simp [hπ, TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  have hπT (y : A ⊗[ℤ] Y) : π y ∈ T := by
    have hvT : P.corootSpan ℤ ≤ (T.restrictScalars ℤ).comap (TensorProduct.mk ℤ A Y 1) :=
      Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span (mem_range_self i)
    rw [hπ]
    exact T.sum_mem fun i _ ↦ T.smul_mem _ (hvT (hv i))
  have hπroot (j : ι) (y : A ⊗[ℤ] Y) :
      (P.root' j).baseChange A (π y) = N * (P.root' j).baseChange A y := by
    induction y using TensorProduct.inductionOn with
    | tmul a y =>
      rw [hπtmul, Module.Dual.baseChange_apply_tmul, hvroot]
      simp [mul_assoc]
    | add y z hy hz => simp only [map_add, hy, hz, mul_add]
  have hπfix {y : A ⊗[ℤ] Y} (hy : y ∈ T) : π y = (N : A) • y := by
    refine LinearMap.eqOn_span (f := π) (g := (N : A) • LinearMap.id) ?_ hy
    rintro _ ⟨j, rfl⟩
    simp only [hπtmul, hvcoroot, TensorProduct.tmul_smul, LinearMap.smul_apply, LinearMap.id_apply,
      Nat.cast_smul_eq_nsmul]
  constructor
  · refine Submodule.disjoint_def.mpr fun y hy hker ↦ hunit.smul_eq_zero.mp ?_
    rw [← hπfix hy, hπ]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hker
    simp [hker]
  · rw [codisjoint_iff, eq_top_iff]
    intro y _
    obtain ⟨u, hu⟩ := hunit.exists_left_inv
    refine Submodule.mem_sup.mpr ⟨u • π y, T.smul_mem _ (hπT y), y - u • π y, ?_,
      add_sub_cancel _ _⟩
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, map_sub, map_smul, hπroot, smul_eq_mul]
    intro j
    rw [← mul_assoc, hu, one_mul, sub_self]

/-- Over a `ℚ`-algebra the center and derived ideal of the full Chevalley algebra
are complementary. The complement is obtained only after extending the cocharacter lattice. -/
theorem isCompl_center_derivedSeries_one :
    IsCompl (LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c))
      (LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1) := by
  let : Invertible (2 : A) := IsUnit.invertible (by
    simpa only [map_ofNat] using (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ A))
  have h := isCompl_span_coroot_iInf_ker A P
  apply LieSubmodule.isCompl_toSubmodule.mp
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hz hd
    obtain ⟨hr, hk⟩ := (mem_center_baseChange_iff c A x).mp hz
    have hs := (mem_derivedSeries_one_iff c A x).mp hd
    have ht := Submodule.disjoint_def.mp h.disjoint _ hs (by simpa using hk)
    apply (baseChangeEquiv c A).injective
    rw [map_zero]
    exact Prod.ext ht hr
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp
      (h.sup_eq_top ▸ Submodule.mem_top (x := (baseChangeEquiv c A x).1))
    refine Submodule.mem_sup.mpr ⟨(cartan c).baseChange A q,
      (baseChange_cartan_mem_center_iff c A _).mpr (by simpa using hq),
      x - (cartan c).baseChange A q, ?_, add_sub_cancel _ _⟩
    apply (mem_derivedSeries_one_iff c A _).mpr
    rwa [map_sub, baseChangeEquiv_cartan, Prod.fst_sub, ← hpq, add_sub_cancel_right]

/-- Addition identifies the product of the center and derived ideal with the full scalar-extended
Chevalley Lie algebra, retaining every central toral direction. -/
def centerDerivedEquiv :
    (LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c) ×
      LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1) ≃ₗ⁅A⁆
      A ⊗[ℤ] ChevalleyLieAlgebra c :=
  LieIdeal.prodEquivOfIsCompl _ _ (isCompl_center_derivedSeries_one c A)

@[simp] theorem centerDerivedEquiv_apply
    (p : LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c) ×
      LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1) :
    centerDerivedEquiv c A p = (p.1 : A ⊗[ℤ] ChevalleyLieAlgebra c) + p.2 :=
  LieIdeal.prodEquivOfIsCompl_apply _ _ _ p

@[simp] theorem centerDerivedEquiv_symm_center
    (z : LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c)) :
    (centerDerivedEquiv c A).symm z = (z, 0) :=
  LieIdeal.prodEquivOfIsCompl_symm_apply_left _ _ _ z

@[simp] theorem centerDerivedEquiv_symm_derivedSeries
    (d : LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1) :
    (centerDerivedEquiv c A).symm d = (0, d) :=
  LieIdeal.prodEquivOfIsCompl_symm_apply_right _ _ _ d

/-- Every Lie algebra automorphism acts separately on the two factors of the central/derived
decomposition. No compatibility with the chosen root vectors is required. -/
theorem centerDerivedEquiv_symm_map
    (e : (A ⊗[ℤ] ChevalleyLieAlgebra c) ≃ₗ⁅A⁆ (A ⊗[ℤ] ChevalleyLieAlgebra c))
    (x : A ⊗[ℤ] ChevalleyLieAlgebra c) :
    (centerDerivedEquiv c A).symm (e x) =
      (e.toLieHom.restrictIdeal
        (fun _ hz ↦ LieHom.map_center_le_center _ e.surjective (LieIdeal.mem_map hz))
        ((centerDerivedEquiv c A).symm x).1,
       e.toLieHom.restrictIdeal (fun _ hd ↦ e.toLieHom.map_mem_derivedSeries 1 hd)
        ((centerDerivedEquiv c A).symm x).2) :=
  LieIdeal.prodEquivOfIsCompl_symm_map _ _ _ _ _ _ _ x

end

end RootPairing.ChevalleyLieAlgebra
