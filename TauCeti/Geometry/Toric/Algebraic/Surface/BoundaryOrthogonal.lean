/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.Torsor
public import TauCeti.Geometry.Toric.Algebraic.Surface.RayCycle
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.LinearAlgebra.IntegralLattice.OrderedForm
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.PrimitiveEmbedding
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.Unit

import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.Finsupp.LinearCombination.Ker
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Toric coordinates on the orthogonal complement of the boundary

Let `u` be a ray cycle in a rank-two lattice `N` with orientation `ω`, modeling the boundary rays
of a smooth complete split toric surface `Y₀`, and let `j : κ → ι` assign to each of a finite family
of interior blow-up centres (infinitely near centres allowed) the index of the boundary component
containing its image in `Y₀`. On the blown-up Picard group `ClassGroup u.ray × (κ → ℤ)`, where the
second factor records coefficients of the total exceptional classes `E_i`, the intersection form is

`(H₁, a₁) · (H₂, a₂) = H₁ · H₂ - ∑ i, a₁ i * a₂ i`,

and the strict transform of the `c`-th boundary component has class
`D_c = (B_c, -∑_{j(i)=c} e_i)`.

This file develops the orthogonal complement `D^⊥` of the strict boundary classes and its toric
coordinate description:

* `blowupIntersectionForm` and `strictBoundaryClass`: the blown-up intersection pairing and the
  strict boundary classes, satisfying `E_i · E_l = -δ_{il}`, `π^*H · E_i = 0`, and
  `∑_c D_c = (-K_Y₀, -1)`.
* `boundaryOrthogonal`: the submodule `D^⊥`, shown to be saturated (with torsion-free quotient).
* `toricCoordEquiv`: the `ℤ`-linear isomorphism `Φ : D^⊥ ≃ₗ[ℤ] ker V`, where
  `V = Fintype.linearCombination ℤ (u ∘ j)`, sending `(H, a)` to `-a = (κ · E_i)_i`.
* `finrank_boundaryOrthogonal_of_span_baseChange` and `boundaryOrthogonal_eq_bot_of_card_le_one`:
  the rank formula `rank D^⊥ = #κ - 2` when the `u (j i)` span `ℚ ⊗[ℤ] N`, and vanishing for
  `#κ ≤ 1`.
* `orderedForm_toricCoordEquiv` and `negBoundaryOrthogonalLatticeIsometry`: when `κ` is linearly
  ordered so that the component labels appear in clockwise order along `u`, the ordered form
  `ω.toMultilinearMap.toBilinMap.orderedForm (u ∘ j)` satisfies `b(Φ κ, Φ λ) = -κ · λ`, giving an
  isometry of integral lattices between `-D^⊥` and `orderedFormLattice`.
* `blowupLattice`, `boundaryOrthogonalLattice`, and
  `isPrimitiveEmbedding_boundaryOrthogonalLattice`: the integral-lattice models and primitivity of
  `D^⊥` inside the blown-up Picard lattice.
* Concrete checks for two centres on the same component, distinguishing pairing with the total
  exceptional class `E₁` from pairing with the strict transform `E₁ - E₂`.

## References

* Y. Mizuno, *q-Painlevé equations on cluster Poisson varieties via toric geometry*, Selecta Math.
  (N.S.) 30 (2024), article 19, Proposition 3.8.
* M. Gross, P. Hacking, and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Compositio Math. 151 (2015), §1–2.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.Toric.RayCycle

section BlowupGroup

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- The intersection form on the blown-up Picard group `ClassGroup u.ray × (κ → ℤ)`, where the
second factor records coefficients of the total exceptional classes `E_i`:
`(H₁, a₁) · (H₂, a₂) = H₁ · H₂ - ∑ i, a₁ i * a₂ i`. -/
def blowupIntersectionForm (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (κ : Type*) [Fintype κ] :
    LinearMap.BilinForm ℤ (ClassGroup u.ray × (κ → ℤ)) :=
  LinearMap.mk₂ ℤ
    (fun p q ↦ u.classIntersectionForm hN p.1 q.1 - ∑ i : κ, p.2 i * q.2 i)
    (fun p₁ p₂ q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, LinearMap.add_apply,
        add_mul, Finset.sum_add_distrib]
      ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring)
    (fun p q₁ q₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add,
        Finset.sum_add_distrib]
      ring)
    (fun c p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_eq_mul,
        mul_left_comm, ← Finset.mul_sum]
      ring)

/-- Evaluation rule for `blowupIntersectionForm`. -/
@[simp]
theorem blowupIntersectionForm_apply (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (κ : Type*) [Fintype κ]
    (p q : ClassGroup u.ray × (κ → ℤ)) :
    u.blowupIntersectionForm hN κ p q =
      u.classIntersectionForm hN p.1 q.1 - ∑ i : κ, p.2 i * q.2 i :=
  (rfl)

/-- The blown-up intersection form is symmetric. -/
theorem isSymm_blowupIntersectionForm (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (κ : Type*) [Fintype κ] :
    (u.blowupIntersectionForm hN κ).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr fun p q ↦ by
    simp only [blowupIntersectionForm_apply, (u.isSymm_classIntersectionForm hN).eq p.1 q.1,
      mul_comm (p.2 _) (q.2 _)]

/-- Pulled-back classes pair as on the base toric surface: `π^*H₁ · π^*H₂ = H₁ · H₂`. -/
theorem blowupIntersectionForm_pullback_pullback (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (κ : Type*) [Fintype κ]
    (H₁ H₂ : ClassGroup u.ray) :
    u.blowupIntersectionForm hN κ (H₁, 0) (H₂, 0) = u.classIntersectionForm hN H₁ H₂ := by
  simp

/-- Pairing any class with the total exceptional class `E_i` reads off minus its `i`-th
exceptional coefficient. -/
theorem blowupIntersectionForm_exceptional_right (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : ClassGroup u.ray × (κ → ℤ)) (i : κ) :
    u.blowupIntersectionForm hN κ p (0, Pi.single i 1) = -p.2 i := by
  simp [Pi.single_apply]

/-- Total exceptional classes are orthogonal to pulled-back classes: `π^*H · E_i = 0`. -/
theorem blowupIntersectionForm_pullback_exceptional (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : ClassGroup u.ray) (i : κ) :
    u.blowupIntersectionForm hN κ (H, 0) (0, Pi.single i 1) = 0 := by
  simp

/-- Every total exceptional class has self-intersection `E_i · E_i = -1`. -/
theorem blowupIntersectionForm_exceptional_self (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (i : κ) :
    u.blowupIntersectionForm hN κ (0, Pi.single i 1) (0, Pi.single i 1) = -1 := by
  rw [blowupIntersectionForm_exceptional_right]
  simp

/-- Distinct total exceptional classes are orthogonal: `E_i · E_l = 0` for `i ≠ l`. -/
theorem blowupIntersectionForm_exceptional_of_ne (u : RayCycle ω n ι) [Fintype ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {i l : κ} (hne : i ≠ l) :
    u.blowupIntersectionForm hN κ (0, Pi.single i 1) (0, Pi.single l 1) = 0 := by
  rw [blowupIntersectionForm_exceptional_right]
  simp [Pi.single_eq_of_ne hne.symm]

/-- The class `D_c = π^*B_c - ∑_{j(i)=c} E_i` of the strict transform of the `c`-th boundary
component. -/
noncomputable def strictBoundaryClass (u : RayCycle ω n ι) {κ : Type*} (j : κ → ι)
    [DecidableEq ι] (c : ι) : ClassGroup u.ray × (κ → ℤ) :=
  (u.rayDivisorClass c, fun i ↦ if j i = c then -1 else 0)

/-- Definitional expansion of `strictBoundaryClass`. -/
theorem strictBoundaryClass_def (u : RayCycle ω n ι) {κ : Type*} (j : κ → ι) [DecidableEq ι]
    (c : ι) :
    u.strictBoundaryClass j c = (u.rayDivisorClass c, fun i ↦ if j i = c then -1 else 0) :=
  (rfl)

@[simp]
theorem strictBoundaryClass_fst (u : RayCycle ω n ι) {κ : Type*} (j : κ → ι) [DecidableEq ι]
    (c : ι) :
    (u.strictBoundaryClass j c).1 = u.rayDivisorClass c :=
  (rfl)

@[simp]
theorem strictBoundaryClass_snd (u : RayCycle ω n ι) {κ : Type*} (j : κ → ι) [DecidableEq ι]
    (c : ι) (i : κ) :
    (u.strictBoundaryClass j c).2 i = if j i = c then -1 else 0 :=
  (rfl)

/-- The strict boundary class expressed as `π^*B_c - ∑_{j(i)=c} E_i`. -/
theorem strictBoundaryClass_eq_sub_sum (u : RayCycle ω n ι) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (j : κ → ι) [DecidableEq ι] (c : ι) :
    u.strictBoundaryClass j c =
      (u.rayDivisorClass c, 0) -
        ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), ((0 : ClassGroup u.ray), Pi.single i 1) := by
  ext
  · simp [strictBoundaryClass_def, Prod.fst_sum]
  · rename_i i
    simp [strictBoundaryClass_def, Prod.snd_sum, Pi.single_apply]
    split_ifs <;> simp

/-- The sum of the strict boundary classes equals the anticanonical class
`-K_Y = π^*(-K_Y₀) - ∑ E_i`. -/
theorem sum_strictBoundaryClass (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι] {κ : Type*}
    (j : κ → ι) :
    ∑ c : ι, u.strictBoundaryClass j c = (u.anticanonicalClass, fun _ ↦ -1) := by
  ext
  · simp [Prod.fst_sum, u.anticanonicalClass_eq_sum_rayDivisorClass]
  · simp [Prod.snd_sum]

/-- Pairing a class `(H, a)` with the strict boundary class `D_c` yields
`H · B_c + ∑_{j(i)=c} a_i`. -/
theorem blowupIntersectionForm_strictBoundaryClass_right (u : RayCycle ω n ι) [Fintype ι]
    [DecidableEq ι] [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ]
    (j : κ → ι) (p : ClassGroup u.ray × (κ → ℤ)) (c : ι) :
    u.blowupIntersectionForm hN κ p (u.strictBoundaryClass j c) =
      u.classDegree hN p.1 c + ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), p.2 i := by
  rw [blowupIntersectionForm_apply, strictBoundaryClass_fst,
    u.classIntersectionForm_rayDivisorClass_right hN]
  have hsum :
      (∑ i : κ, p.2 i * (u.strictBoundaryClass j c).2 i) =
        -∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), p.2 i := by
    simp only [strictBoundaryClass_snd, mul_ite, mul_neg, mul_one, mul_zero,
      ← Finset.sum_filter, Finset.sum_neg_distrib]
  rw [hsum, sub_neg_eq_add]

end BlowupGroup

section BoundaryOrthogonal

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι] {κ : Type*} [Fintype κ]

/-- The orthogonal complement `D^⊥` of the strict boundary classes in the blown-up Picard group. -/
noncomputable def boundaryOrthogonal (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι) :
    Submodule ℤ (ClassGroup u.ray × (κ → ℤ)) :=
  (u.blowupIntersectionForm hN κ).orthogonal
    (Submodule.span ℤ (Set.range (u.strictBoundaryClass j)))

/-- Definitional expansion of `boundaryOrthogonal`. -/
theorem boundaryOrthogonal_def (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι) :
    u.boundaryOrthogonal hN j =
      (u.blowupIntersectionForm hN κ).orthogonal
        (Submodule.span ℤ (Set.range (u.strictBoundaryClass j))) :=
  (rfl)

/-- A class lies in `D^⊥` iff it has zero intersection with every strict boundary component `D_c`.
-/
@[simp]
theorem mem_boundaryOrthogonal_iff (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι)
    (p : ClassGroup u.ray × (κ → ℤ)) :
    p ∈ u.boundaryOrthogonal hN j ↔
      ∀ c : ι, u.blowupIntersectionForm hN κ p (u.strictBoundaryClass j c) = 0 := by
  rw [boundaryOrthogonal_def, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hp c
    rw [(u.isSymm_blowupIntersectionForm hN κ).eq]
    exact hp _ (Submodule.subset_span ⟨c, rfl⟩)
  · intro hp q hq
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) hq
    rintro _ ⟨c, rfl⟩
    rw [(u.isSymm_blowupIntersectionForm hN κ).eq]
    exact hp c

/-- A class `(H, a)` lies in `D^⊥` iff for every component `c`,
`H · B_c = ∑_{j(i)=c} (-a_i)`. -/
theorem mem_boundaryOrthogonal_iff_classDegree (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι)
    (p : ClassGroup u.ray × (κ → ℤ)) :
    p ∈ u.boundaryOrthogonal hN j ↔
      ∀ c : ι, u.classDegree hN p.1 c = ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), (-p.2 i) := by
  rw [mem_boundaryOrthogonal_iff]
  refine forall_congr' fun c ↦ ?_
  rw [blowupIntersectionForm_strictBoundaryClass_right, Finset.sum_neg_distrib,
    add_eq_zero_iff_eq_neg]

/-- `D^⊥` is saturated in the blown-up Picard group. -/
theorem isClosed_saturation_boundaryOrthogonal (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι) :
    (Submodule.saturation (nonZeroDivisors ℤ)).IsClosed (u.boundaryOrthogonal hN j) := by
  rw [Submodule.isClosed_saturation_iff]
  intro k hk p hp
  rw [mem_boundaryOrthogonal_iff] at hp ⊢
  intro c
  have hmul : k * u.blowupIntersectionForm hN κ p (u.strictBoundaryClass j c) = 0 := by
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using hp c
  exact (mul_eq_zero.mp hmul).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hk)

/-- The quotient of the blown-up Picard group by `D^⊥` is torsion-free. -/
theorem isTorsionFree_quotient_boundaryOrthogonal (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι) :
    Module.IsTorsionFree ℤ ((ClassGroup u.ray × (κ → ℤ)) ⧸ u.boundaryOrthogonal hN j) :=
  Submodule.isTorsionFree_quotient_iff.mpr fun k p hk hp ↦
    Submodule.isClosed_saturation_iff.mp
      (u.isClosed_saturation_boundaryOrthogonal hN j) k
      (isRegular_iff_mem_nonZeroDivisors.mp hk) p hp

private theorem fiber_sum_mem_ker (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    (j : κ → ι) {x : κ → ℤ} (hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) :
    (fun c : ι ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), x i) ∈
      LinearMap.ker (Fintype.linearCombination ℤ u.ray) := by
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hx ⊢
  calc
    ∑ c : ι, (∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), x i) • u c
        = ∑ c : ι, ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), x i • u (j i) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i : κ, x i • (u ∘ j) i := Finset.sum_fiberwise Finset.univ j (fun i ↦ x i • u (j i))
    _ = 0 := hx

/-- **Toric coordinates on `D^⊥`.** The map `Φ : D^⊥ ≃ₗ[ℤ] ker V`, where
`V = Fintype.linearCombination ℤ (u ∘ j)`, sends `κ = (H, a)` to `-a = (κ · E_i)_i`. Its inverse
sends `x ∈ ker V` to `(H_x, -x)`, where `H_x` is the unique class in `ClassGroup u.ray` with
`H_x · B_c = ∑_{j(i)=c} x_i`. -/
noncomputable def toricCoordEquiv (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι) :
    u.boundaryOrthogonal hN j ≃ₗ[ℤ] LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j)) where
  toFun p := ⟨-p.val.2, by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    have hdeg := (u.mem_boundaryOrthogonal_iff_classDegree hN j p.val).mp p.property
    calc
      ∑ i : κ, (-p.val.2 i) • (u ∘ j) i
          = ∑ c : ι, ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), (-p.val.2 i) • u (j i) :=
            (Finset.sum_fiberwise Finset.univ j (fun i ↦ (-p.val.2 i) • u (j i))).symm
      _ = ∑ c : ι, u.classDegree hN p.val.1 c • u c := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [hdeg c, Finset.sum_smul]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = 0 := by
            rw [← Fintype.linearCombination_apply]
            exact u.linearCombination_classDegree hN p.val.1⟩
  map_add' p q := by
    apply Subtype.ext
    funext i
    exact neg_add (p.val.2 i) (q.val.2 i)
  map_smul' r p := by
    apply Subtype.ext
    funext i
    exact (mul_neg r (p.val.2 i)).symm
  invFun x :=
    ⟨((u.classDegreeEquivKerLinearCombination hN).symm
        ⟨fun c ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), x.val i,
          u.fiber_sum_mem_ker j x.property⟩, -x.val),
      (u.mem_boundaryOrthogonal_iff_classDegree hN j _).mpr fun c ↦ by
        rw [u.classDegree_classDegreeEquivKerLinearCombination_symm hN]
        simp only [Pi.neg_apply, neg_neg]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply u.classDegree_injective hN
      funext c
      rw [u.classDegree_classDegreeEquivKerLinearCombination_symm hN]
      exact ((u.mem_boundaryOrthogonal_iff_classDegree hN j p.val).mp p.property c).symm
    · exact neg_neg p.val.2
  right_inv x := Subtype.ext (neg_neg x.val)

/-- Forward evaluation of `toricCoordEquiv`: `Φ(H, a) = -a`. -/
@[simp]
theorem coe_toricCoordEquiv_apply (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι)
    (p : u.boundaryOrthogonal hN j) :
    (u.toricCoordEquiv hN j p : κ → ℤ) = -p.val.2 :=
  (rfl)

/-- The `i`-th toric coordinate of `κ ∈ D^⊥` is its intersection number `κ · E_i` with the total
exceptional class `E_i`. -/
theorem toricCoordEquiv_apply_eq_blowupIntersectionForm (u : RayCycle ω n ι) [Fintype ι]
    [DecidableEq ι] [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) [DecidableEq κ]
    (j : κ → ι) (p : u.boundaryOrthogonal hN j) (i : κ) :
    (u.toricCoordEquiv hN j p : κ → ℤ) i =
      u.blowupIntersectionForm hN κ p.val (0, Pi.single i 1) := by
  rw [coe_toricCoordEquiv_apply, blowupIntersectionForm_exceptional_right, Pi.neg_apply]

/-- The exceptional coefficients of `Φ⁻¹(x)` are `-x`. -/
@[simp]
theorem toricCoordEquiv_symm_snd (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι)
    (x : LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) :
    ((u.toricCoordEquiv hN j).symm x).val.2 = -x.val :=
  (rfl)

/-- The pulled-back class `H_x` of `Φ⁻¹(x)` satisfies `H_x · B_c = ∑_{j(i)=c} x_i`. -/
@[simp]
theorem classDegree_toricCoordEquiv_symm_fst (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι)
    (x : LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) (c : ι) :
    u.classDegree hN ((u.toricCoordEquiv hN j).symm x).val.1 c =
      ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), x.val i := by
  have h := u.classDegree_classDegreeEquivKerLinearCombination_symm hN
    ⟨fun c ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ j i = c), x.val i,
      u.fiber_sum_mem_ker j x.property⟩
  exact congrFun h c

/-- The rank of `D^⊥` equals the rank of `ker V`. -/
theorem finrank_boundaryOrthogonal_eq_finrank_ker (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι) :
    Module.finrank ℤ (u.boundaryOrthogonal hN j) =
      Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j))) :=
  (u.toricCoordEquiv hN j).finrank_eq

/-- If the rays `u (j i)` span `ℚ ⊗[ℤ] N`, then `rank D^⊥ = #κ - 2`. -/
theorem finrank_boundaryOrthogonal_of_span_baseChange (u : RayCycle ω n ι) [Fintype ι]
    [DecidableEq ι] [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι)
    (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] u (j i)) = ⊤) :
    Module.finrank ℤ (u.boundaryOrthogonal hN j) = Fintype.card κ - 2 := by
  rw [u.finrank_boundaryOrthogonal_eq_finrank_ker hN j]
  simpa only [Function.comp_def, hN] using
    Fintype.finrank_ker_linearCombination_of_span_baseChange (v := u ∘ j) hspan

/-- For at most one blow-up centre (`#κ ≤ 1`), the boundary orthogonal complement `D^⊥` is trivial.
-/
theorem boundaryOrthogonal_eq_bot_of_card_le_one (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (j : κ → ι) (hκ : Fintype.card κ ≤ 1) :
    u.boundaryOrthogonal hN j = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  have hker := (u.toricCoordEquiv hN j ⟨p, hp⟩).property
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hker
  have ha : -p.2 = 0 := by
    by_cases hne : IsEmpty κ
    · exact funext fun i ↦ (hne.false i).elim
    · have : Nonempty κ := not_isEmpty_iff.mp hne
      have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hκ
      obtain ⟨i₀⟩ := ‹Nonempty κ›
      rw [Fintype.sum_subsingleton _ i₀] at hker
      have h0 : -p.2 i₀ = 0 := (smul_eq_zero.mp hker).resolve_right (u.ray_ne_zero (j i₀))
      exact funext fun i ↦ Subsingleton.elim i i₀ ▸ h0
  have hsub : (⟨p, hp⟩ : u.boundaryOrthogonal hN j) = 0 :=
    (u.toricCoordEquiv hN j).injective (Subtype.ext (by simpa using ha))
  exact congrArg Subtype.val hsub

end BoundaryOrthogonal

section OrderedForm

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- **Diagonal ordered-form identity.** When `κ` is linearly ordered so that the component labels
appear in clockwise order starting at `i₀`, the ordered form on `ker V` satisfies
`b(Φ p, Φ p) = -(p · p)`. -/
theorem orderedForm_toricCoordEquiv_self (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] [LinearOrder κ]
    (j : κ → ι) (i₀ : ι) (hj : Monotone ((TauCeti.zmodTorsorClockwiseEquiv i₀).symm ∘ j))
    (p : u.boundaryOrthogonal hN j) :
    LinearMap.BilinForm.orderedForm ω.toMultilinearMap.toBilinMap (u ∘ j)
        (u.toricCoordEquiv hN j p) (u.toricCoordEquiv hN j p) =
      -u.blowupIntersectionForm hN κ p.val p.val := by
  let e := TauCeti.zmodTorsorClockwiseEquiv i₀
  let j' := e.symm ∘ j
  have huj : u ∘ j = (u ∘ e) ∘ j' := by
    funext i
    exact congrArg u.ray (e.apply_symm_apply (j i)).symm
  have hmono_eq := LinearMap.BilinForm.orderedForm_comp_monotone ω.isAlt_toBilinMap hj (u ∘ e)
    (u.toricCoordEquiv hN j p) (u.toricCoordEquiv hN j p)
  rw [← huj] at hmono_eq
  rw [hmono_eq]
  have hfib (a : Fin n) :
      (∑ i ∈ Finset.univ.filter (fun i ↦ j' i = a), (u.toricCoordEquiv hN j p : κ → ℤ) i) =
        u.classDegree hN p.val.1 (e a) := by
    have hset :
        Finset.univ.filter (fun i ↦ j' i = a) = Finset.univ.filter (fun i ↦ j i = e a) := by
      ext i
      simp [j', Equiv.symm_apply_eq]
    rw [hset, coe_toricCoordEquiv_apply]
    exact ((u.mem_boundaryOrthogonal_iff_classDegree hN j p.val).mp p.property (e a)).symm
  have harea :
      (∑ a : Fin n, ∑ c ∈ Finset.univ.filter (a < ·),
        (∑ i ∈ Finset.univ.filter (fun i ↦ j' i = a), (u.toricCoordEquiv hN j p : κ → ℤ) i) *
          (∑ l ∈ Finset.univ.filter (fun i ↦ j' i = c), (u.toricCoordEquiv hN j p : κ → ℤ) l) *
          ω.toMultilinearMap.toBilinMap ((u ∘ e) a) ((u ∘ e) c)) =
        ω.clockwiseAreaSum i₀ (fun c ↦ u.classDegree hN p.val.1 c • u c) := by
    rw [ω.clockwiseAreaSum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.filter_lt_eq_Ioi]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hfib a, hfib c]
    simp only [e, TauCeti.zmodTorsorClockwiseEquiv_apply, Function.comp_apply, smul_eq_mul,
      MultilinearMap.toBilinMap_apply]
    rfl
  rw [harea, u.clockwiseAreaSum_classDegree hN i₀ p.val.1, coe_toricCoordEquiv_apply,
    blowupIntersectionForm_apply]
  simp only [Pi.neg_apply, neg_mul_neg]
  ring

/-- **Ordered-form identity.** When `κ` is linearly ordered so that the component labels appear in
clockwise order starting at `i₀`, the ordered form on `ker V` satisfies
`b(Φ p, Φ q) = -(p · q)` for all `p, q ∈ D^⊥`. -/
theorem orderedForm_toricCoordEquiv (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] [LinearOrder κ]
    (j : κ → ι) (i₀ : ι) (hj : Monotone ((TauCeti.zmodTorsorClockwiseEquiv i₀).symm ∘ j))
    (p q : u.boundaryOrthogonal hN j) :
    LinearMap.BilinForm.orderedForm ω.toMultilinearMap.toBilinMap (u ∘ j)
        (u.toricCoordEquiv hN j p) (u.toricCoordEquiv hN j q) =
      -u.blowupIntersectionForm hN κ p.val q.val := by
  let B₁ := (LinearMap.BilinForm.orderedForm ω.toMultilinearMap.toBilinMap (u ∘ j)).restrict
    (LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j)))
  let B₂ := -u.blowupIntersectionForm hN κ
  have hsymm₁ : B₁.IsSymm :=
    LinearMap.BilinForm.isSymm_orderedForm_restrict_ker ω.isAlt_toBilinMap (u ∘ j)
  have hsymm₂ : B₂.IsSymm :=
    LinearMap.BilinForm.isSymm_def.mpr fun a b ↦ by
      simp [B₂, (u.isSymm_blowupIntersectionForm hN κ).eq a b]
  have hdiag (r : u.boundaryOrthogonal hN j) :
      B₁ (u.toricCoordEquiv hN j r) (u.toricCoordEquiv hN j r) = B₂ r.val r.val :=
    u.orderedForm_toricCoordEquiv_self hN j i₀ hj r
  have hsum := hdiag (p + q)
  rw [map_add, Submodule.coe_add, hsymm₁.apply_add_self, hsymm₂.apply_add_self,
    hdiag p, hdiag q] at hsum
  have hpol : B₁ (u.toricCoordEquiv hN j p) (u.toricCoordEquiv hN j q) = B₂ p.val q.val := by
    linarith
  simpa [B₁, B₂] using hpol

end OrderedForm

section IntegralLattices

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- The integral lattice on the blown-up Picard group: `classGroupLattice ⊕ -I_κ`. -/
noncomputable def blowupLattice (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (κ : Type*) [Fintype κ] :
    IntegralLattice ((ℚ ⊗[ℤ] ClassGroup u.ray) × (κ → ℚ)) :=
  (u.classGroupLattice hN).orthogonalSum (-IntegralLattice.unitLattice κ)

/-- Definitional expansion of `blowupLattice`. -/
theorem blowupLattice_def (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (κ : Type*) [Fintype κ] :
    u.blowupLattice hN κ =
      (u.classGroupLattice hN).orthogonalSum (-IntegralLattice.unitLattice κ) :=
  (rfl)

/-- Canonical `ℤ`-linear equivalence identifying `ClassGroup u.ray × (κ → ℤ)` with the carrier of
`blowupLattice`. -/
noncomputable def blowupLatticeCarrierEquiv (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (κ : Type*) [Fintype κ] :
    (ClassGroup u.ray × (κ → ℤ)) ≃ₗ[ℤ] u.blowupLattice hN κ :=
  ((u.classGroupLatticeCarrierEquiv hN).prodCongr (IntegralLattice.unitLatticeCarrierEquiv κ)).trans
    (IntegralLattice.orthogonalSumCarrierEquiv
      (u.classGroupLattice hN) (-IntegralLattice.unitLattice κ)).symm

/-- Under `blowupLatticeCarrierEquiv`, the integral form of `blowupLattice` is
`blowupIntersectionForm`. -/
@[simp]
theorem integralForm_blowupLatticeCarrierEquiv (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (κ : Type*) [Fintype κ]
    (p q : ClassGroup u.ray × (κ → ℤ)) :
    (u.blowupLattice hN κ).integralForm
        (u.blowupLatticeCarrierEquiv hN κ p) (u.blowupLatticeCarrierEquiv hN κ q) =
      u.blowupIntersectionForm hN κ p q := by
  exact (IntegralLattice.integralForm_orthogonalSumCarrierEquiv_symm
    (u.classGroupLattice hN) (-IntegralLattice.unitLattice κ)
    (u.classGroupLatticeCarrierEquiv hN p.1, IntegralLattice.unitLatticeCarrierEquiv κ p.2)
    (u.classGroupLatticeCarrierEquiv hN q.1, IntegralLattice.unitLatticeCarrierEquiv κ q.2)).trans
    (by
      rw [u.integralForm_classGroupLatticeCarrierEquiv hN,
        IntegralLattice.integralForm_neg_apply,
        IntegralLattice.integralForm_unitLatticeCarrierEquiv,
        blowupIntersectionForm_apply, sub_eq_add_neg])

/-- The blown-up Picard lattice has rank `n + #κ - 2`. -/
theorem finrank_blowupLattice_add_two (u : RayCycle ω n ι) [Fintype ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) (κ : Type*) [Fintype κ] :
    Module.finrank ℤ (u.blowupLattice hN κ) + 2 = n + Fintype.card κ := by
  have := u.free_classGroup hN
  rw [(u.blowupLatticeCarrierEquiv hN κ).symm.finrank_eq, Module.finrank_prod,
    Module.finrank_pi, add_right_comm, u.finrank_classGroup_add_two hN]

/-- The boundary orthogonal complement `D^⊥` viewed as a submodule of `blowupLattice`. -/
noncomputable def boundaryOrthogonalSubmodule (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] (j : κ → ι) :
    Submodule ℤ (u.blowupLattice hN κ) :=
  (u.boundaryOrthogonal hN j).map (u.blowupLatticeCarrierEquiv hN κ).toLinearMap

/-- `boundaryOrthogonalSubmodule` is the orthogonal complement in `blowupLattice` of the strict
boundary classes. -/
theorem boundaryOrthogonalSubmodule_eq_orthogonal (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] (j : κ → ι) :
    u.boundaryOrthogonalSubmodule hN j =
      (u.blowupLattice hN κ).integralForm.orthogonal
        (Submodule.span ℤ (Set.range fun c ↦
          u.blowupLatticeCarrierEquiv hN κ (u.strictBoundaryClass j c))) := by
  ext x
  obtain ⟨p, rfl⟩ := (u.blowupLatticeCarrierEquiv hN κ).surjective x
  simp only [boundaryOrthogonalSubmodule, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right, mem_boundaryOrthogonal_iff,
    LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hp q hq
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hq
    rintro _ ⟨c, rfl⟩
    rw [(u.blowupLattice hN κ).isSymm_integralForm.eq, integralForm_blowupLatticeCarrierEquiv]
    exact hp c
  · intro hp c
    rw [← u.integralForm_blowupLatticeCarrierEquiv hN κ,
      (u.blowupLattice hN κ).isSymm_integralForm.eq]
    exact hp _ (Submodule.subset_span ⟨c, rfl⟩)

/-- The integral lattice on `D^⊥`, obtained by restricting `blowupLattice`. -/
noncomputable def boundaryOrthogonalLattice (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] (j : κ → ι) :
    IntegralLattice (ℚ ⊗[ℤ] u.boundaryOrthogonalSubmodule hN j) :=
  (u.blowupLattice hN κ).restrict (u.boundaryOrthogonalSubmodule hN j)

/-- Definitional expansion of `boundaryOrthogonalLattice`. -/
theorem boundaryOrthogonalLattice_def (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ] (j : κ → ι) :
    u.boundaryOrthogonalLattice hN j =
      (u.blowupLattice hN κ).restrict (u.boundaryOrthogonalSubmodule hN j) :=
  (rfl)

/-- Canonical `ℤ`-linear equivalence identifying `u.boundaryOrthogonal hN j` with the carrier of
`boundaryOrthogonalLattice`. -/
noncomputable def boundaryOrthogonalLatticeCarrierEquiv (u : RayCycle ω n ι) [Fintype ι]
    [DecidableEq ι] [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ]
    (j : κ → ι) :
    u.boundaryOrthogonal hN j ≃ₗ[ℤ] u.boundaryOrthogonalLattice hN j :=
  ((u.boundaryOrthogonal hN j).equivMapOfInjective
    (u.blowupLatticeCarrierEquiv hN κ).toLinearMap
    (u.blowupLatticeCarrierEquiv hN κ).injective).trans
    ((u.blowupLattice hN κ).restrictCarrierEquiv (u.boundaryOrthogonalSubmodule hN j))

/-- Under `boundaryOrthogonalLatticeCarrierEquiv`, the integral form of `boundaryOrthogonalLattice`
is the restriction of `blowupIntersectionForm`. -/
@[simp]
theorem integralForm_boundaryOrthogonalLatticeCarrierEquiv (u : RayCycle ω n ι) [Fintype ι]
    [DecidableEq ι] [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ]
    (j : κ → ι) (p q : u.boundaryOrthogonal hN j) :
    (u.boundaryOrthogonalLattice hN j).integralForm
        (u.boundaryOrthogonalLatticeCarrierEquiv hN j p)
        (u.boundaryOrthogonalLatticeCarrierEquiv hN j q) =
      u.blowupIntersectionForm hN κ p.val q.val := by
  exact ((u.blowupLattice hN κ).integralForm_restrictCarrierEquiv
    (u.boundaryOrthogonalSubmodule hN j)
    ((u.boundaryOrthogonal hN j).equivMapOfInjective
      (u.blowupLatticeCarrierEquiv hN κ).toLinearMap
      (u.blowupLatticeCarrierEquiv hN κ).injective p)
    ((u.boundaryOrthogonal hN j).equivMapOfInjective
      (u.blowupLatticeCarrierEquiv hN κ).toLinearMap
      (u.blowupLatticeCarrierEquiv hN κ).injective q)).trans
    (u.integralForm_blowupLatticeCarrierEquiv hN κ p.val q.val)

/-- The inclusion of `D^⊥` into the blown-up Picard lattice is a primitive embedding. -/
theorem isPrimitiveEmbedding_boundaryOrthogonalLattice (u : RayCycle ω n ι) [Fintype ι]
    [DecidableEq ι] [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ]
    (j : κ → ι) :
    IntegralLattice.IsPrimitiveEmbedding
      (u.boundaryOrthogonalLattice hN j)
      (u.blowupLattice hN κ)
      ((u.blowupLattice hN κ).restrictMap (u.boundaryOrthogonalSubmodule hN j)) where
  injective := (u.blowupLattice hN κ).restrictMap_injective _
  map_form x y := by
    rw [boundaryOrthogonalLattice_def]
    exact (u.blowupLattice hN κ).form_restrictMap _ x y
  map_carrier := by
    rintro _ ⟨x, hx, rfl⟩
    rw [boundaryOrthogonalLattice_def] at hx
    obtain ⟨s, rfl⟩ := (IntegralLattice.mem_restrict_carrier_iff _ _ _).mp hx
    simp [s.val.property]
  saturated y hy k hk hky := by
    obtain ⟨x, hx, hxy⟩ := hky
    rw [boundaryOrthogonalLattice_def] at hx
    obtain ⟨s, rfl⟩ := (IntegralLattice.mem_restrict_carrier_iff _ _ _).mp hx
    obtain ⟨p, hp⟩ := (u.blowupLatticeCarrierEquiv hN κ).surjective ⟨y, hy⟩
    have hval : (u.blowupLatticeCarrierEquiv hN κ (k • p)).val = s.val.val := by
      rw [map_smul]
      simpa only [Submodule.coe_smul_of_tower, hp, LinearMap.restrictScalars_apply,
        IntegralLattice.restrictMap_tmul, one_smul] using hxy.symm
    have hkp : k • p ∈ u.boundaryOrthogonal hN j := by
      obtain ⟨q, hq, hqs⟩ := s.property
      have heq : k • p = q :=
        (u.blowupLatticeCarrierEquiv hN κ).injective ((Subtype.ext hval).trans hqs.symm)
      exact heq ▸ hq
    have hp_mem : p ∈ u.boundaryOrthogonal hN j :=
      Submodule.isClosed_saturation_iff.mp (u.isClosed_saturation_boundaryOrthogonal hN j)
        k (mem_nonZeroDivisors_iff_ne_zero.mpr hk) p hkp
    refine ⟨1 ⊗ₜ[ℤ] ⟨⟨y, hy⟩, ⟨p, hp_mem, hp⟩⟩, ?_, ?_⟩
    · rw [boundaryOrthogonalLattice_def]
      exact (IntegralLattice.mem_restrict_carrier_iff _ _ _).mpr ⟨_, rfl⟩
    · simp

/-- If the rays `u (j i)` span `ℚ ⊗[ℤ] N`, then `boundaryOrthogonalLattice` has rank `#κ - 2`. -/
theorem finrank_boundaryOrthogonalLattice_of_span_baseChange (u : RayCycle ω n ι) [Fintype ι]
    [DecidableEq ι] [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ]
    (j : κ → ι) (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] u (j i)) = ⊤) :
    Module.finrank ℤ (u.boundaryOrthogonalLattice hN j) = Fintype.card κ - 2 := by
  rw [(u.boundaryOrthogonalLatticeCarrierEquiv hN j).symm.finrank_eq,
    u.finrank_boundaryOrthogonal_of_span_baseChange hN j hspan]

/-- **Toric-coordinates lattice isometry.** When `κ` is linearly ordered so that the component
labels appear in clockwise order starting at `i₀`, `toricCoordEquiv` induces an isometry of
integral lattices from `-D^⊥` to `orderedFormLattice (u ∘ j)`. -/
noncomputable def negBoundaryOrthogonalLatticeIsometry (u : RayCycle ω n ι) [Fintype ι]
    [DecidableEq ι] [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ]
    [LinearOrder κ] (j : κ → ι) (i₀ : ι)
    (hj : Monotone ((TauCeti.zmodTorsorClockwiseEquiv i₀).symm ∘ j)) :
    IntegralLattice.Isometry (-u.boundaryOrthogonalLattice hN j)
      (LinearMap.BilinForm.orderedFormLattice ω.toMultilinearMap.toBilinMap
        (ω.isAlt_toBilinMap : LinearMap.BilinForm.IsAlt _) (u ∘ j)) :=
  let e := ((u.boundaryOrthogonalLatticeCarrierEquiv hN j).symm.trans
    (u.toricCoordEquiv hN j)).trans
    (LinearMap.BilinForm.orderedFormLatticeCarrierEquiv ω.toMultilinearMap.toBilinMap
      (ω.isAlt_toBilinMap : LinearMap.BilinForm.IsAlt _) (u ∘ j))
  IntegralLattice.Isometry.ofCarrierEquiv (L := -u.boundaryOrthogonalLattice hN j) e fun x y ↦ by
    obtain ⟨p, rfl⟩ := (u.boundaryOrthogonalLatticeCarrierEquiv hN j).surjective x
    obtain ⟨q, rfl⟩ := (u.boundaryOrthogonalLatticeCarrierEquiv hN j).surjective y
    dsimp only [e, LinearEquiv.trans_apply]
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (LinearMap.BilinForm.integralForm_orderedFormLatticeCarrierEquiv
      ω.toMultilinearMap.toBilinMap (ω.isAlt_toBilinMap : LinearMap.BilinForm.IsAlt _) (u ∘ j)
      (u.toricCoordEquiv hN j p) (u.toricCoordEquiv hN j q)).trans
      ((u.orderedForm_toricCoordEquiv hN j i₀ hj p q).trans <| by
        rw [← u.integralForm_boundaryOrthogonalLatticeCarrierEquiv hN j p q,
          ← IntegralLattice.integralForm_neg_apply])

/-- Action of `negBoundaryOrthogonalLatticeIsometry` on carrier elements. -/
@[simp]
theorem negBoundaryOrthogonalLatticeIsometry_carrierEquiv_apply (u : RayCycle ω n ι) [Fintype ι]
    [DecidableEq ι] [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) {κ : Type*} [Fintype κ]
    [LinearOrder κ] (j : κ → ι) (i₀ : ι)
    (hj : Monotone ((TauCeti.zmodTorsorClockwiseEquiv i₀).symm ∘ j))
    (p : u.boundaryOrthogonal hN j) :
    (u.negBoundaryOrthogonalLatticeIsometry hN j i₀ hj).carrierEquiv
        (u.boundaryOrthogonalLatticeCarrierEquiv hN j p) =
      LinearMap.BilinForm.orderedFormLatticeCarrierEquiv ω.toMultilinearMap.toBilinMap
        (ω.isAlt_toBilinMap : LinearMap.BilinForm.IsAlt _) (u ∘ j) (u.toricCoordEquiv hN j p) := by
  rw [negBoundaryOrthogonalLatticeIsometry, IntegralLattice.Isometry.carrierEquiv_ofCarrierEquiv]
  exact congrArg (LinearMap.BilinForm.orderedFormLatticeCarrierEquiv
      ω.toMultilinearMap.toBilinMap (ω.isAlt_toBilinMap : LinearMap.BilinForm.IsAlt _) (u ∘ j))
    (congrArg (u.toricCoordEquiv hN j)
      ((u.boundaryOrthogonalLatticeCarrierEquiv hN j).symm_apply_apply p))

end IntegralLattices

section Checks

variable {N : Type*} [AddCommGroup N] {ω : N [⋀^Fin 2]→ₗ[ℤ] ℤ} {n : ℕ} [NeZero n] {ι : Type*}
  [AddTorsor (ZMod n) ι]

/-- Two blow-up centres on the same boundary component `c` produce the `(-2)`-class `E₂ - E₁`
corresponding to `(1, -1) ∈ ker V`, with ordered-form value `2`. In the infinitely near case,
pairing with the total exceptional class `E₁` gives `1` while pairing with the strict transform
`E₁ - E₂` gives `2`. -/
theorem two_centres_same_component_check (u : RayCycle ω n ι) [Fintype ι] [DecidableEq ι]
    [Module.Free ℤ N] (hN : Module.finrank ℤ N = 2) (c : ι) :
    let j : Fin 2 → ι := fun _ ↦ c
    let x : Fin 2 → ℤ := ![1, -1]
    ∃ hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j)),
      ((u.toricCoordEquiv hN j).symm ⟨x, hx⟩).val = (0, ![-1, 1]) ∧
        u.blowupIntersectionForm hN (Fin 2)
          ((u.toricCoordEquiv hN j).symm ⟨x, hx⟩).val
          ((u.toricCoordEquiv hN j).symm ⟨x, hx⟩).val = -2 ∧
        LinearMap.BilinForm.orderedForm ω.toMultilinearMap.toBilinMap (u ∘ j) x x = 2 ∧
        u.blowupIntersectionForm hN (Fin 2)
          ((u.toricCoordEquiv hN j).symm ⟨x, hx⟩).val
          ((0 : ClassGroup u.ray), (Pi.single 0 1 : Fin 2 → ℤ)) = 1 ∧
        u.blowupIntersectionForm hN (Fin 2)
          ((u.toricCoordEquiv hN j).symm ⟨x, hx⟩).val
          ((0 : ClassGroup u.ray),
            ((Pi.single 0 1 : Fin 2 → ℤ) - (Pi.single 1 1 : Fin 2 → ℤ))) = 2 := by
  intro j x
  have hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ (u ∘ j)) := by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two]
    simp [x, j]
  have hinv : ((u.toricCoordEquiv hN j).symm ⟨x, hx⟩).val = (0, ![-1, 1]) := by
    apply Prod.ext
    · apply u.classDegree_injective hN
      ext d
      rw [u.classDegree_toricCoordEquiv_symm_fst hN, map_zero, Pi.zero_apply]
      by_cases hcd : c = d
      · subst hcd; simp [j, x, Fin.sum_univ_two]
      · simp [j, hcd]
    · ext i
      fin_cases i <;> simp [x]
  refine ⟨hx, hinv, ?_, ?_, ?_, ?_⟩
  · rw [hinv]; simp [Fin.sum_univ_two]
  · rw [LinearMap.BilinForm.orderedForm_apply]
    simp [Fin.sum_univ_two, j, x, ω.isAlt_toBilinMap.self_eq_zero]
  · rw [hinv]; simp
  · rw [hinv]; simp [Fin.sum_univ_two, Pi.single_apply]

end Checks

end TauCeti.Toric.RayCycle
