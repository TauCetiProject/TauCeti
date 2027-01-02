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
import TauCeti.LinearAlgebra.RootSystem.BaseChange.CorootSpan
import TauCeti.LinearAlgebra.RootSystem.IntegralValues
import Mathlib.RingTheory.Flat.Equalizer

/-!
# The central and derived parts of a full Chevalley Lie algebra

Scalar extension retains the full cocharacter lattice of the integral Chevalley algebra.
Its derived algebra is spanned by all root vectors and the coroot Cartan vectors when two
is invertible; over `ℤ` it is contained in their span. It is a finitely generated module over every
coefficient ring. Over every coefficient ring its center is the common kernel of the roots in the
toral module. Over a `ℚ`-algebra the center and the derived ideal are complementary.
No splitting of the integral cocharacter lattice is required.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§8 and 25.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.

The scalar-extension coordinates `RootPairing.ChevalleyLieAlgebra.baseChangeEquiv` are the
generic full-Cartan coordinates `TauCeti.FullCartan.baseChangeEquiv`, shared with
`Matrix.FullShellLieAlgebra.baseChangeEquiv`. The generator calculation of the derived ideal
follows the proofs in `TauCeti.Algebra.Lie.NormTwoShell.FullCartan.Derived`.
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

/-- Coordinates of the scalar extension, with the full toral module as first factor: the generic
full-Cartan coordinates `TauCeti.FullCartan.baseChangeEquiv` of `equivProd c`, from whose lemmas
the coordinate lemmas below are specialized. -/
def baseChangeEquiv : A ⊗[ℤ] ChevalleyLieAlgebra c ≃ₗ[A] (A ⊗[ℤ] Y) × (ι →₀ A) :=
  TauCeti.FullCartan.baseChangeEquiv (equivProd c) A

@[simp] theorem baseChangeEquiv_tmul_fst (a : A) (x : ChevalleyLieAlgebra c) :
    (baseChangeEquiv c A (a ⊗ₜ[ℤ] x)).1 = a ⊗ₜ[ℤ] (equivProd c x).1 :=
  TauCeti.FullCartan.baseChangeEquiv_tmul_fst _ A a x

@[simp] theorem baseChangeEquiv_tmul_snd_apply (a : A) (x : ChevalleyLieAlgebra c) (i : ι) :
    (baseChangeEquiv c A (a ⊗ₜ[ℤ] x)).2 i = (equivProd c x).2 i • a :=
  TauCeti.FullCartan.baseChangeEquiv_tmul_snd_apply _ A a x i

@[simp] theorem baseChangeEquiv_cartan (y : A ⊗[ℤ] Y) :
    baseChangeEquiv c A ((cartan c).baseChange A y) = (y, 0) :=
  TauCeti.FullCartan.baseChangeEquiv_baseChange_of_apply_eq _ A (equivProd_cartan c) y

/-- An element without root components is the Cartan vector of its toral coordinate. -/
theorem baseChange_cartan_baseChangeEquiv_fst {x : A ⊗[ℤ] ChevalleyLieAlgebra c}
    (hx : (baseChangeEquiv c A x).2 = 0) :
    (cartan c).baseChange A (baseChangeEquiv c A x).1 = x :=
  (baseChangeEquiv c A).injective (by rw [baseChangeEquiv_cartan]; exact Prod.ext rfl hx.symm)

@[simp] theorem baseChangeEquiv_tmul_root (a : A) (i : ι) :
    baseChangeEquiv c A (a ⊗ₜ[ℤ] root c i) = (0, Finsupp.single i a) :=
  TauCeti.FullCartan.baseChangeEquiv_tmul_of_apply_eq _ A (equivProd_root c i) a

/-- Reconstruct an element from its toral coordinate and its root coefficients. -/
theorem baseChangeEquiv_symm_apply (y : A ⊗[ℤ] Y) (f : ι →₀ A) :
    (baseChangeEquiv c A).symm (y, f) =
      (cartan c).baseChange A y + f.sum (fun i a ↦ a ⊗ₜ[ℤ] root c i) :=
  TauCeti.FullCartan.baseChangeEquiv_symm_apply _ A (equivProd_cartan c) (equivProd_root c) y f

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

/-- The derived ideal over `ℤ` is contained in the span of the coroot Cartan vectors and the root
vectors. -/
theorem derivedSeries_one_le_span :
    (LieAlgebra.derivedSeries ℤ (ChevalleyLieAlgebra c) 1).toSubmodule ≤
      Submodule.span ℤ (range (fun i ↦ cartan c (P.coroot i)) ∪ range (root c)) := by
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
  exact Submodule.span_le.mpr fun _ ⟨x, y, hxy⟩ ↦ hxy ▸ lie_mem_span_cartan_coroot_root c x y

variable (A : Type*) [CommRing A]

/-- Over every coefficient ring the derived ideal is a finitely generated module, also when the
cocharacter lattice is not finitely generated. -/
theorem finite_derivedSeries_one :
    Module.Finite A (LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1) := by
  have : IsNoetherian ℤ
      (Submodule.span ℤ (range (fun i ↦ cartan c (P.coroot i)) ∪ range (root c))) :=
    isNoetherian_span_of_finite ℤ ((finite_range _).union (finite_range _))
  have := isNoetherian_of_le (derivedSeries_one_le_span c)
  -- The underlying submodule of an ideal has the same carrier and module structure by definition.
  -- Exposing it allows rewriting with the base change, which is described as a submodule.
  change Module.Finite A (LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1).toSubmodule
  rw [LieAlgebra.derivedSeries_baseChange, LieSubmodule.coe_baseChange]
  exact .of_surjective _ (Submodule.toBaseChange_surjective A _)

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
  · rw [LieAlgebra.derivedSeries_baseChange, LieSubmodule.coe_baseChange]
    refine (Submodule.baseChange_mono A (derivedSeries_one_le_span c)).trans ?_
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

/-- Over any commutative ring in which `2` is invertible, the Chevalley Lie algebra is the sum of
its Cartan part and its derived ideal. -/
theorem range_baseChange_cartan_sup_derivedSeries_one [Invertible (2 : A)] :
    LinearMap.range ((cartan c).baseChange A) ⊔
      (LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1).toSubmodule = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  have hx : x - (cartan c).baseChange A (baseChangeEquiv c A x).1 ∈
      LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1 :=
    (mem_derivedSeries_one_iff c A _).mpr (by simp)
  exact Submodule.mem_sup.mpr ⟨_, ⟨_, rfl⟩, _, hx, add_sub_cancel _ _⟩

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
    have hi := congrArg (fun z ↦ (baseChangeEquiv c A z).2 i)
      ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp h (1 ⊗ₜ[ℤ] root c i))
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
    refine (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun x ↦ ?_
    rw [← lie_skew]
    exact neg_eq_zero.mpr (LinearMap.congr_fun hz x)

/-- Bracketing with the opposite root vector reads off a root coordinate times the coroot. -/
private theorem baseChangeEquiv_lie_root_reflectionPerm_fst
    (x : A ⊗[ℤ] ChevalleyLieAlgebra c) (i : ι) :
    (baseChangeEquiv c A ⁅x, (1 : A) ⊗ₜ[ℤ] root c (P.reflectionPerm i i)⁆).1 =
      (baseChangeEquiv c A x).2 i ⊗ₜ[ℤ] P.coroot i := by
  classical
  let toral := (LinearMap.fst ℤ Y (ι →₀ ℤ)).comp (equivProd c).toLinearMap
  let coord := (FunLike.evalLinearMap ℤ (ι →₀ ℤ) i).comp
    ((LinearMap.snd ℤ Y (ι →₀ ℤ)).comp (equivProd c).toLinearMap)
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

/-- The bracket with a scalar-extended Cartan vector has no toral coordinate. -/
@[simp] theorem baseChangeEquiv_tmul_cartan_lie_fst (y : Y) (x : A ⊗[ℤ] ChevalleyLieAlgebra c) :
    (baseChangeEquiv c A ⁅(1 : A) ⊗ₜ[ℤ] cartan c y, x⁆).1 = 0 := by
  have hfst (z : ChevalleyLieAlgebra c) : (equivProd c ⁅cartan c y, z⁆).1 = 0 := by
    let f : ChevalleyLieAlgebra c →ₗ[ℤ] Y := (LinearMap.fst ℤ Y (ι →₀ ℤ)) ∘ₗ
      (equivProd c).toLinearMap ∘ₗ bracketBilin c (cartan c y)
    exact LinearMap.congr_fun (linearMap_ext (f := f) (g := 0) (by simp [f]) (by simp [f])) z
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [hfst]
  | add x z hx hz => simp [LieRing.lie_add, hx, hz]

/-- The bracket with the scalar-extended Cartan vector of `y` multiplies the coordinate at the root
`αᵢ` by `⟨αᵢ, y⟩`. -/
@[simp] theorem baseChangeEquiv_tmul_cartan_lie_snd_apply (y : Y)
    (x : A ⊗[ℤ] ChevalleyLieAlgebra c) (i : ι) :
    (baseChangeEquiv c A ⁅(1 : A) ⊗ₜ[ℤ] cartan c y, x⁆).2 i =
      (P.root' i y : A) * (baseChangeEquiv c A x).2 i := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp [equivProd_cartan_lie_snd, mul_comm, mul_left_comm]
  | add x z hx hz => simp [LieRing.lie_add, hx, hz, mul_add]

/-- Over every coefficient ring, the center consists of the common root kernel in the toral
coordinate and zero root coordinates. This retains all central directions of the full cocharacter
lattice. -/
theorem mem_center_baseChange_iff (x : A ⊗[ℤ] ChevalleyLieAlgebra c) :
    x ∈ LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c) ↔
      (baseChangeEquiv c A x).2 = 0 ∧
        ∀ i, (P.root' i).baseChange A (baseChangeEquiv c A x).1 = 0 := by
  constructor
  · intro hx
    have hlie := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp hx
    have hr : (baseChangeEquiv c A x).2 = 0 := by
      ext i
      refine P.eq_zero_of_forall_root'_smul_eq_zero_of_forall_coroot'_smul_eq_zero i
        (fun y ↦ ?_) fun z ↦ ?_
      · rw [zsmul_eq_mul, ← baseChangeEquiv_tmul_cartan_lie_snd_apply, hlie, map_zero,
          Prod.snd_zero, zero_apply]
      · have h := baseChangeEquiv_lie_root_reflectionPerm_fst c A x i
        rw [← lie_skew, hlie, neg_zero, map_zero, Prod.fst_zero] at h
        simpa [RootPairing.coroot'] using
          congrArg (Module.Dual.baseChange A (P.toLinearMap z)) h.symm
    exact ⟨hr, (baseChange_cartan_mem_center_iff c A _).mp
      (by rwa [baseChange_cartan_baseChangeEquiv_fst c A hr])⟩
  · rintro ⟨hr, hy⟩
    rw [← baseChange_cartan_baseChangeEquiv_fst c A hr]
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
    exact ⟨_, hy, baseChange_cartan_baseChangeEquiv_fst c A hr⟩
  · rintro ⟨y, hy, rfl⟩
    exact (baseChange_cartan_mem_center_iff c A y).mpr hy

variable [Algebra ℚ A]

/-- Over a `ℚ`-algebra the center and derived ideal of the full Chevalley algebra
are complementary. The complement is obtained only after extending the cocharacter lattice. -/
theorem isCompl_center_derivedSeries_one :
    IsCompl (LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c))
      (LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1) := by
  let : Invertible (2 : A) := IsUnit.invertible (by
    simpa only [map_ofNat] using (IsUnit.mk0 (2 : ℚ) two_ne_zero).map (algebraMap ℚ A))
  have h := P.isCompl_span_coroot_iInf_ker_baseChange A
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

/-- The splitting of the full scalar-extended Chevalley Lie algebra into its center and derived
ideal, retaining every central toral direction. It is the inverse of addition, in the same
direction as `TauCeti.centerDerivedEquiv`. -/
def centerDerivedEquiv :
    A ⊗[ℤ] ChevalleyLieAlgebra c ≃ₗ⁅A⁆
      LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c) ×
        LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1 :=
  (LieIdeal.prodEquivOfIsCompl _ _ (isCompl_center_derivedSeries_one c A)).symm

/-- The inverse of the central/derived splitting is addition. -/
@[simp] theorem centerDerivedEquiv_symm_apply
    (p : LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c) ×
      LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1) :
    (centerDerivedEquiv c A).symm p = (p.1 : A ⊗[ℤ] ChevalleyLieAlgebra c) + p.2 := by
  rw [centerDerivedEquiv, LieEquiv.symm_symm, LieIdeal.prodEquivOfIsCompl_apply]

/-- The central/derived splitting of a central element. -/
@[simp] theorem centerDerivedEquiv_center
    (z : LieAlgebra.center A (A ⊗[ℤ] ChevalleyLieAlgebra c)) :
    centerDerivedEquiv c A z = (z, 0) :=
  LieIdeal.prodEquivOfIsCompl_symm_apply_left _ _ _ z

/-- The central/derived splitting of an element of the derived ideal. -/
@[simp] theorem centerDerivedEquiv_derivedSeries
    (d : LieAlgebra.derivedSeries A (A ⊗[ℤ] ChevalleyLieAlgebra c) 1) :
    centerDerivedEquiv c A d = (0, d) :=
  LieIdeal.prodEquivOfIsCompl_symm_apply_right _ _ _ d

/-- Every Lie algebra automorphism acts separately on the two factors of the central/derived
decomposition. No compatibility with the chosen root vectors is required. -/
theorem centerDerivedEquiv_map
    (e : (A ⊗[ℤ] ChevalleyLieAlgebra c) ≃ₗ⁅A⁆ (A ⊗[ℤ] ChevalleyLieAlgebra c))
    (x : A ⊗[ℤ] ChevalleyLieAlgebra c) :
    centerDerivedEquiv c A (e x) =
      (e.toLieHom.restrictIdeal
        (fun _ hz ↦ LieHom.map_center_le_center _ e.surjective (LieIdeal.mem_map hz))
        (centerDerivedEquiv c A x).1,
       e.toLieHom.restrictIdeal (fun _ hd ↦ e.toLieHom.map_mem_derivedSeries 1 hd)
        (centerDerivedEquiv c A x).2) :=
  LieIdeal.prodEquivOfIsCompl_symm_map _ _ _ _ _ _ _ x

end

end RootPairing.ChevalleyLieAlgebra
