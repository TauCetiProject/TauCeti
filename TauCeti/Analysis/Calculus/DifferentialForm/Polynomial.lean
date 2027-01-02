/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Coefficients
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polynomial differential forms on Euclidean space

`TauCeti.polynomialForms ι k r` consists of the differential `k`-forms whose coefficients
have total degree at most `r`. They are fields on the whole space, determined even by their
almost-everywhere values on a nonempty open set. Taking coordinates gives a tuple of formal
polynomials, one for each increasing `k`-tuple.

The direct sum by homogeneous coefficient degree separates the highest order part of a form
from the lower orders, as needed for Koszul contraction and trimmed polynomial spaces.

`polynomialExtDeriv` lowers the coefficient degree and squares to zero. Its coordinate
formula uses formal partial derivatives and exterior multiplication by coordinate covectors.
The product `polynomialWedge` adds degree bounds and satisfies the graded Leibniz rule.

See Arnold, Falk and Winther, *Finite element exterior calculus: from Hodge theory to
numerical stability* (2010), §5.1.1.
-/

public section

noncomputable section

namespace TauCeti

open Module MvPolynomial Set MeasureTheory

variable (ι : Type*) [Fintype ι] (k r : ℕ)

/-- Full polynomial `k`-forms of coefficient degree at most `r`. -/
def polynomialForms : Submodule ℝ (EuclideanSpace ℝ ι → Covector (EuclideanSpace ℝ ι) k) :=
  formsWithCoeffs _ k (polynomialsDegLE ι r)

theorem polynomialForms_def :
    polynomialForms ι k r = formsWithCoeffs _ k (polynomialsDegLE ι r) := (rfl)

instance : FiniteDimensional ℝ (polynomialForms ι k r) := by
  rw [polynomialForms_def]
  infer_instance

/-- Dimension of the full polynomial space, including degree zero and the empty frame. -/
@[simp]
theorem finrank_polynomialForms :
    finrank ℝ (polynomialForms ι k r) =
      (Fintype.card ι).choose k * (r + Fintype.card ι).choose (Fintype.card ι) := by
  rw [polynomialForms_def, finrank_formsWithCoeffs, finrank_euclideanSpace,
    finrank_polynomialsDegLE]

/-- There are no nonzero polynomial forms above the ambient dimension. -/
theorem polynomialForms_eq_bot_of_lt (h : Fintype.card ι < k) :
    polynomialForms ι k r = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_polynomialForms, Nat.choose_eq_zero_of_lt h, zero_mul]

/-- Forms with homogeneous polynomial coefficients of degree `r`. -/
def homogeneousPolynomialForms :
    Submodule ℝ (EuclideanSpace ℝ ι → Covector (EuclideanSpace ℝ ι) k) :=
  formsWithCoeffs _ k ((homogeneousSubmodule ι ℝ r).map (polynomialEvalₗ ι))

theorem homogeneousPolynomialForms_def :
    homogeneousPolynomialForms ι k r =
      formsWithCoeffs _ k ((homogeneousSubmodule ι ℝ r).map (polynomialEvalₗ ι)) := (rfl)

instance : FiniteDimensional ℝ (homogeneousPolynomialForms ι k r) := by
  rw [homogeneousPolynomialForms_def]
  infer_instance

/-- The dimension of a homogeneous piece counts degree-`r` monomials for every increasing
`k`-tuple. The multichoose formula also covers zero variables. -/
@[simp]
theorem finrank_homogeneousPolynomialForms :
    finrank ℝ (homogeneousPolynomialForms ι k r) =
      (Fintype.card ι).choose k * (Fintype.card ι).multichoose r := by
  rw [homogeneousPolynomialForms_def, finrank_formsWithCoeffs, finrank_euclideanSpace,
    ← (Submodule.equivMapOfInjective _ (polynomialEvalₗ_injective ι) _).finrank_eq,
    finrank_homogeneousSubmodule_eq_multichoose]

/-- Binomial form of the dimension in positive ambient dimension. -/
theorem finrank_homogeneousPolynomialForms_of_nonempty [Nonempty ι] :
    finrank ℝ (homogeneousPolynomialForms ι k r) =
      (Fintype.card ι).choose k * (Fintype.card ι + r - 1).choose (Fintype.card ι - 1) := by
  rw [finrank_homogeneousPolynomialForms, Nat.multichoose_eq]
  congr 1
  have := Fintype.card_pos (α := ι)
  exact Nat.choose_symm_of_eq_add (by omega)

/-- Each homogeneous piece belongs to every full space of at least its order. -/
theorem homogeneousPolynomialForms_le_polynomialForms {s : ℕ} (hs : s ≤ r) :
    homogeneousPolynomialForms ι k s ≤ polynomialForms ι k r := by
  rw [homogeneousPolynomialForms_def, polynomialForms_def, polynomialsDegLE_def]
  exact formsWithCoeffs_mono <|
    Submodule.map_mono (homogeneousSubmodule_le_restrictTotalDegree ι ℝ hs)

/-- Homogeneous polynomial forms of distinct coefficient degrees sum directly. -/
theorem iSupIndep_homogeneousPolynomialForms :
    iSupIndep (homogeneousPolynomialForms ι k) := by
  let : DirectSum.Decomposition (homogeneousSubmodule ι ℝ) := MvPolynomial.decomposition
  unfold homogeneousPolynomialForms
  exact iSupIndep_formsWithCoeffs <| (polynomialEvalₗ ι).iSupIndep_map
    (polynomialEvalₗ_injective ι)
    (DirectSum.Decomposition.isInternal (homogeneousSubmodule ι ℝ)).submodule_iSupIndep

/-- The full space is the sum of the homogeneous pieces up to the degree bound. -/
theorem polynomialForms_eq_iSup_homogeneousPolynomialForms :
    polynomialForms ι k r = ⨆ s ≤ r, homogeneousPolynomialForms ι k s := by
  refine le_antisymm ?_ (iSup₂_le fun _ hs ↦
    homogeneousPolynomialForms_le_polynomialForms ι k r hs)
  simp only [polynomialForms_def, polynomialsDegLE_def, homogeneousPolynomialForms_def,
    ← formsWithCoeffs_iSup, ← Submodule.map_iSup]
  apply formsWithCoeffs_mono
  apply Submodule.map_mono
  intro p hp
  rw [← sum_homogeneousComponent p]
  refine Submodule.sum_mem _ fun s hs ↦ Submodule.mem_iSup_of_mem s
    (Submodule.mem_iSup_of_mem ?_ ((mem_homogeneousSubmodule s _).mpr
      (homogeneousComponent_isHomogeneous s p)))
  exact (Nat.le_of_lt_succ (Finset.mem_range.mp hs)).trans ((mem_restrictTotalDegree ..).mp hp)

variable {ι k r} {u : EuclideanSpace ℝ ι → Covector (EuclideanSpace ℝ ι) k}

/-- Test polynomial degree on every constant tuple of directions. -/
theorem mem_polynomialForms_iff :
    u ∈ polynomialForms ι k r ↔ ∀ v : Fin k → EuclideanSpace ℝ ι,
      (fun x ↦ (u x).ofCovector v) ∈ polynomialsDegLE ι r := by
  rw [polynomialForms_def, mem_formsWithCoeffs_iff]

/-- Each evaluation of a homogeneous form is represented by a homogeneous polynomial. -/
theorem mem_homogeneousPolynomialForms_iff :
    u ∈ homogeneousPolynomialForms ι k r ↔ ∀ v : Fin k → EuclideanSpace ℝ ι,
      ∃ p : MvPolynomial ι ℝ, p.IsHomogeneous r ∧
        polynomialEvalₗ ι p = fun x ↦ (u x).ofCovector v := by
  simp only [homogeneousPolynomialForms_def, mem_formsWithCoeffs_iff, Submodule.mem_map,
    mem_homogeneousSubmodule]

/-- Raising the coefficient degree bound preserves membership. -/
theorem polynomialForms_mono (ι : Type*) [Fintype ι] (k : ℕ) : Monotone (polynomialForms ι k) := by
  intro r s hrs
  rw [polynomialForms_def, polynomialForms_def]
  exact formsWithCoeffs_mono (polynomialsDegLE_mono ι hrs)

/-- The forms of coefficient degree zero are exactly the constant fields. -/
theorem mem_polynomialForms_zero_iff :
    u ∈ polynomialForms ι k 0 ↔ ∃ a, u = fun _ ↦ a := by
  rw [mem_polynomialForms_iff]
  constructor
  · intro h
    refine ⟨u 0, ?_⟩
    funext x
    apply Covector.ext
    ext v
    obtain ⟨c, hc⟩ := (mem_polynomialsDegLE_zero_iff ι).mp (h v)
    exact (congrFun hc x).trans (congrFun hc 0).symm
  · rintro ⟨a, rfl⟩ v
    exact const_mem_polynomialsDegLE ι 0 _

section Coordinates

variable (ι) [LinearOrder ι] (k r)

/-- Formal polynomial coordinates in the standard Euclidean frame. -/
def polynomialFormsEquiv :
    polynomialForms ι k r ≃ₗ[ℝ] (powersetCard ι k → restrictTotalDegree ι ℝ r) :=
  (LinearEquiv.ofEq _ _ (polynomialForms_def ι k r)).trans <|
    ((EuclideanSpace.basisFun ι ℝ).toBasis.formsWithCoeffsEquiv k (polynomialsDegLE ι r)).trans
      (LinearEquiv.piCongrRight fun _ ↦ (restrictTotalDegreeEquivPolynomialsDegLE ι r).symm)

/-- Evaluation of a formal coefficient recovers the corresponding component of the form. -/
@[simp]
theorem polynomialEvalₗ_polynomialFormsEquiv (u : polynomialForms ι k r) (s : powersetCard ι k) :
    polynomialEvalₗ ι (polynomialFormsEquiv ι k r u s) = fun x ↦
      (u.val x).ofCovector (EuclideanSpace.basisFun ι ℝ ∘ powersetCard.ofFinEmbEquiv.symm s) := by
  funext x
  simp [polynomialFormsEquiv, -polynomialEvalₗ_apply, LinearEquiv.coe_ofEq_apply]

@[simp]
theorem polynomialFormsEquiv_symm_apply (p : powersetCard ι k → restrictTotalDegree ι ℝ r)
    (x : EuclideanSpace ℝ ι) (s : powersetCard ι k) :
    (((polynomialFormsEquiv ι k r).symm p).val x).ofCovector
      (EuclideanSpace.basisFun ι ℝ ∘ powersetCard.ofFinEmbEquiv.symm s) =
      polynomialEvalₗ ι (p s) x := by
  have h := polynomialEvalₗ_polynomialFormsEquiv ι k r ((polynomialFormsEquiv ι k r).symm p) s
  rw [LinearEquiv.apply_symm_apply] at h
  exact congrFun h.symm x

end Coordinates

section Restriction

variable {t : ℕ} {w : EuclideanSpace ℝ ι → Covector (EuclideanSpace ℝ ι) k}
  {S : Set (EuclideanSpace ℝ ι)}

/-- Restriction to a nonempty open set determines a polynomial form, even across orders. -/
theorem eq_of_mem_polynomialForms_of_eqOn_isOpen (hu : u ∈ polynomialForms ι k r)
    (hw : w ∈ polynomialForms ι k t) (hS : IsOpen S) (hne : S.Nonempty) (h : EqOn u w S) :
    u = w := by
  funext x
  apply Covector.ext
  ext v
  exact congrFun (eq_of_mem_polynomialsDegLE_of_eqOn_isOpen
    (mem_polynomialForms_iff.mp hu v) (mem_polynomialForms_iff.mp hw v) hS hne
    (fun y hy ↦ by simp [h hy])) x

/-- Almost-everywhere equality on a nonempty open set suffices for any measure positive
on open sets. -/
theorem eq_of_mem_polynomialForms_of_ae_eq_isOpen [MeasurableSpace (EuclideanSpace ℝ ι)]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsOpenPosMeasure] (hu : u ∈ polynomialForms ι k r)
    (hw : w ∈ polynomialForms ι k t) (hS : IsOpen S) (hne : S.Nonempty)
    (h : u =ᵐ[μ.restrict S] w) : u = w := by
  funext x
  apply Covector.ext
  ext v
  exact congrFun (eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen
    (mem_polynomialForms_iff.mp hu v) (mem_polynomialForms_iff.mp hw v) hS hne
    (h.mono fun y hy ↦ by simp [hy])) x

end Restriction

section Calculus

/-- Polynomial forms are smooth in the Gram norm. -/
theorem contDiff_of_mem_polynomialForms {n : WithTop ℕ∞} (hu : u ∈ polynomialForms ι k r) :
    ContDiff ℝ n u := by
  let b := finBasis ℝ (EuclideanSpace ℝ ι)
  rw [← b.sum_covector_eq u, Finset.sum_fn]
  apply ContDiff.sum
  intro s _
  exact (contDiff_of_mem_polynomialsDegLE (mem_polynomialForms_iff.mp hu
    (b ∘ powersetCard.ofFinEmbEquiv.symm s))).smul contDiff_const

/-- Smoothness also holds for the native alternating-map valued field used by `extDeriv`. -/
theorem contDiff_ofCovector_of_mem_polynomialForms {n : WithTop ℕ∞}
    (hu : u ∈ polynomialForms ι k r) : ContDiff ℝ n (fun x ↦ (u x).ofCovector) := by
  simpa [Function.comp_def] using (Covector.ofCovectorL _ k).contDiff.comp
    (contDiff_of_mem_polynomialForms (n := n) hu)

variable (ι k) in
/-- Target of exterior differentiation from order `r` in form degree `k`. The zero
submodule represents order `-1`, so the complex ends after the constant forms. The target
reduces at successor orders so successive differentials compose without a cast. -/
@[expose, implicit_reducible]
def polynomialExtDerivTarget :
    ℕ → Submodule ℝ (EuclideanSpace ℝ ι → Covector (EuclideanSpace ℝ ι) (k + 1))
  | 0 => ⊥
  | r + 1 => polynomialForms ι (k + 1) r

/-- Exterior differentiation lowers the coefficient degree bound by one and kills constants. -/
theorem extDeriv_mem_polynomialExtDerivTarget (hu : u ∈ polynomialForms ι k r) :
    (fun x ↦ Covector.toCovector (extDeriv (fun y ↦ (u y).ofCovector) x)) ∈
      polynomialExtDerivTarget ι k r := by
  cases r with
  | zero =>
    obtain ⟨a, rfl⟩ := mem_polynomialForms_zero_iff.mp hu
    rw [polynomialExtDerivTarget, Submodule.mem_bot]
    funext x
    simp
  | succ r =>
    have hd := (contDiff_ofCovector_of_mem_polynomialForms (n := 1) hu).differentiable (by simp)
    apply mem_polynomialForms_iff.mpr
    intro v
    simp only [extDeriv_apply (hd _), ← Finset.sum_fn, ← Pi.smul_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_of_tower_mem _ _ <|
      fderiv_apply_mem_polynomialsDegLE (mem_polynomialForms_iff.mp hu (i.removeNth v)) (v i)

variable (ι k r) in
/-- Exterior differentiation from order `r + 1` to order `r`, and from order zero to `⊥`. -/
def polynomialExtDeriv : polynomialForms ι k r →ₗ[ℝ] polynomialExtDerivTarget ι k r where
  toFun u := ⟨_, extDeriv_mem_polynomialExtDerivTarget u.property⟩
  map_add' u w := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_add, Pi.add_apply, Covector.ofCovector_add]
    rw [extDeriv_fun_add
      ((contDiff_ofCovector_of_mem_polynomialForms (n := 1) u.property).differentiable (by simp) x)
      ((contDiff_ofCovector_of_mem_polynomialForms (n := 1) w.property).differentiable (by simp) x),
      Covector.toCovector_add]
  map_smul' c u := by
    apply Subtype.ext
    funext x
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Covector.ofCovector_smul]
    rw [← Pi.smul_def, extDeriv_smul, Covector.toCovector_smul]

@[simp]
theorem polynomialExtDeriv_apply (u : polynomialForms ι k r) (x : EuclideanSpace ℝ ι) :
    (polynomialExtDeriv ι k r u).val x =
      Covector.toCovector (extDeriv (fun y ↦ (u.val y).ofCovector) x) := (rfl)

/-- The differential out of the constant coefficient space is zero. -/
@[simp]
theorem polynomialExtDeriv_zero (ι : Type*) [Fintype ι] (k : ℕ) :
    polynomialExtDeriv ι k 0 = 0 :=
  LinearMap.ext fun u ↦ Subtype.ext <|
    (Submodule.mem_bot ℝ).mp (polynomialExtDeriv ι k 0 u).property

/-- Consecutive polynomial differentials compose to zero, including at the constant end. -/
@[simp]
theorem polynomialExtDeriv_polynomialExtDeriv (u : polynomialForms ι k (r + 1)) :
    polynomialExtDeriv ι (k + 1) r (polynomialExtDeriv ι k (r + 1) u) = 0 := by
  apply Subtype.ext
  funext x
  simp [extDeriv_extDeriv
    (contDiff_ofCovector_of_mem_polynomialForms (n := 2) u.property)
    (by simp)]

/-- In the standard frame the differential is the sum of the formal partial derivatives of
each coefficient times the corresponding coordinate wedge, with `dxʲ` on the left. -/
theorem polynomialExtDeriv_eq_sum [LinearOrder ι] (u : polynomialForms ι k r)
    (x : EuclideanSpace ℝ ι) :
    ((polynomialExtDeriv ι k r u).val x).ofCovector =
      ∑ j : ι, ∑ s : powersetCard ι k,
        polynomialEvalₗ ι (pderiv j (polynomialFormsEquiv ι k r u s)) x •
          wedgeCovector (EuclideanSpace.basisFun ι ℝ j) k
            (((EuclideanSpace.basisFun ι ℝ).toBasis.covector k s).ofCovector) := by
  let b := EuclideanSpace.basisFun ι ℝ
  let ω := fun y ↦ (u.val y).ofCovector
  have hd : DifferentiableAt ℝ ω x :=
    (contDiff_ofCovector_of_mem_polynomialForms (n := 1) u.property).differentiable (by simp) x
  rw [polynomialExtDeriv_apply, Covector.ofCovector_toCovector, extDeriv_eq_sum_wedgeCovector b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he := (b.toBasis.covector k).sum_repr (Covector.toCovector (fderiv ℝ ω x (b j)))
  have h := congrArg (Covector.ofCovectorₗ _ k) he
  simp only [map_sum, map_smul, Basis.covector_repr, Covector.ofCovectorₗ_apply] at h
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, ← MvPolynomial.fderiv_polynomialEvalₗ_single,
    polynomialEvalₗ_polynomialFormsEquiv, fderiv_continuousAlternatingMap_apply_const_apply hd]
  simp [b]

end Calculus

section Wedge

open ContinuousAlternatingMap

variable {l t : ℕ} {w : EuclideanSpace ℝ ι → Covector (EuclideanSpace ℝ ι) l}

/-- The coefficient degree of a wedge product is at most the sum of the degree bounds. -/
theorem wedge_mem_polynomialForms (hu : u ∈ polynomialForms ι k r)
    (hw : w ∈ polynomialForms ι l t) :
    (fun x ↦ Covector.toCovector ((u x).ofCovector.wedge (w x).ofCovector)) ∈
      polynomialForms ι (k + l) (r + t) := by
  apply mem_polynomialForms_iff.mpr
  intro v
  simp only [wedge_def, pairedWedge_apply,
    ContinuousLinearMap.mul_apply', Units.smul_def, ← Finset.sum_fn, ← Pi.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦
    Submodule.smul_of_tower_mem _ _ ?_)
  exact mul_mem_polynomialsDegLE
    (mem_polynomialForms_iff.mp hu (fun i ↦ v (σ (Fin.castAdd l i))))
    (mem_polynomialForms_iff.mp hw (fun j ↦ v (σ (Fin.natAdd k j))))

/-- Exterior multiplication of polynomial forms, bilinear with additive degree bounds. -/
def polynomialWedge :
    polynomialForms ι k r →ₗ[ℝ] polynomialForms ι l t →ₗ[ℝ]
      polynomialForms ι (k + l) (r + t) :=
  LinearMap.mk₂ ℝ
    (fun u w ↦ ⟨_, wedge_mem_polynomialForms u.property w.property⟩)
    (by intros; apply Subtype.ext; funext; simp [wedge_add_left])
    (by intros; apply Subtype.ext; funext; simp [wedge_smul_left])
    (by intros; apply Subtype.ext; funext; simp [wedge_add_right])
    (by intros; apply Subtype.ext; funext; simp [wedge_smul_right])

@[simp]
theorem polynomialWedge_apply (u : polynomialForms ι k r) (w : polynomialForms ι l t)
    (x : EuclideanSpace ℝ ι) :
    (polynomialWedge u w).val x =
      Covector.toCovector ((u.val x).ofCovector.wedge (w.val x).ofCovector) := (rfl)

/-- The graded Leibniz rule, with pointwise wedges so that either factor may have order zero. -/
theorem polynomialExtDeriv_wedge_apply (u : polynomialForms ι k r) (w : polynomialForms ι l t)
    (x : EuclideanSpace ℝ ι) (v : Fin (k + l + 1) → EuclideanSpace ℝ ι) :
    ((polynomialExtDeriv ι (k + l) (r + t) (polynomialWedge u w)).val x).ofCovector v =
      (((polynomialExtDeriv ι k r u).val x).ofCovector.wedge (w.val x).ofCovector)
        (v ∘ Fin.cast (by omega)) +
      (-1 : ℝ) ^ k * ((u.val x).ofCovector.wedge ((polynomialExtDeriv ι l t w).val x).ofCovector)
        (v ∘ Fin.cast (by omega)) := by
  simp only [polynomialExtDeriv_apply, polynomialWedge_apply, Covector.ofCovector_toCovector,
    wedge_def, ← smul_eq_mul]
  exact extDeriv_pairedWedge _
    ((contDiff_ofCovector_of_mem_polynomialForms (n := 1) u.property).differentiable (by simp) x)
    ((contDiff_ofCovector_of_mem_polynomialForms (n := 1) w.property).differentiable (by simp) x) v

end Wedge

end TauCeti
