/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BalancedExtension
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# The two-term resolution of a skew Laurent module

For a left module `M` over the skew Laurent operator ring `D = R[Φ, Φ⁻¹; σ]`,
the induced module `D ⊗[R] M` uses right multiplication by coefficients on `D`.
The differential sends `d ⊗ m` to `dΦ ⊗ Φ⁻¹m - d ⊗ m` and the augmentation sends
`d ⊗ m` to `dm`. In Laurent degree `n`, weighting the right coefficient by its
action on `M` turns these maps into the shift minus the identity and the sum of coefficients.
This gives a projective presentation when the restricted module is projective. A finite basis of
the restricted module induces the basis of pure tensors `1 ⊗ b i` in each resolution term.

Under the scalar-extension adjunction, precomposing with the differential is conjugation by
the shift minus the identity. Compare the difference-cohomology calculation in Ramis, Sauloy
and Zhang, *Local analytic classification of q-difference equations*, Appendix A.7.
-/

public noncomputable section

open CategoryTheory Multiplicative SkewMonoidAlgebra TauCeti

namespace ModuleCat

universe u v

variable {R : Type u} [Ring R] [MulSemiringAction (Multiplicative ℤ) R]

local notation "D" => SkewMonoidAlgebra R (Multiplicative ℤ)
local notation "C" => (singleOneRingHom : R →+* D)
local notation "res" => ModuleCat.restrictScalars C
local notation "Φ" => (shiftUnit R : D)
local notation "Φinv" => (Units.val ((shiftUnit R)⁻¹) : D)

variable (M : ModuleCat.{max u v} (SkewMonoidAlgebra R (Multiplicative ℤ)))

local notation "Induced" => BalancedExtension C (ModuleCat.carrier (Functor.obj res M))
local notation "Pcat" => ModuleCat.of D Induced
local notation "adj" => BalancedExtension.adjunction C

/-- The evaluation of the induced skew Laurent module on its original module. -/
def skewLaurentAugmentation : Pcat ⟶ M :=
  (adj).counit.app M

/-- On a pure tensor, the augmentation is the operator action. -/
@[simp]
theorem skewLaurentAugmentation_tmul (d : D) (m : (res).obj M) :
    (skewLaurentAugmentation M).hom (BalancedExtension.tmul C d m) = d • (m : M) :=
  BalancedExtension.adjunction_counit_app_tmul C M d m

private def laurentShiftTensor : (res).obj M →ₛₗ[C] Induced where
  toFun m := BalancedExtension.tmul C Φ (Φinv • m)
  map_add' m n := by simp only [smul_add, BalancedExtension.tmul_add]
  map_smul' r m := by
    have h₁ : Φinv * C r = C (ofAdd (-1 : ℤ) • r) * Φinv := by
      simp [coe_shiftUnit_inv, singleOneRingHom, single_mul_single]
    have h₂ : Φ * C (ofAdd (-1 : ℤ) • r) = C r * Φ := by
      simp [singleOneRingHom, single_mul_single, smul_smul]
    have hr (a : R) (x : (res).obj M) : a • x = C a • x := rfl
    rw [hr, ← mul_smul, h₁, mul_smul]
    -- Balancing uses the restricted coefficient action on the second tensor factor.
    rw [← hr, BalancedExtension.tmul_smul, h₂, BalancedExtension.smul_tmul]

/-- The skew Laurent differential on the induced module. -/
def skewLaurentDifferential : Pcat ⟶ Pcat :=
  ModuleCat.ofHom (BalancedExtension.lift (laurentShiftTensor M) - LinearMap.id)

/-- The differential shifts the operator factor and applies the inverse shift to the vector. -/
@[simp]
theorem skewLaurentDifferential_tmul (d : D) (m : (res).obj M) :
    (skewLaurentDifferential M).hom (BalancedExtension.tmul C d m) =
      BalancedExtension.tmul C (d * Φ) (Φinv • m) -
        BalancedExtension.tmul C d m := by
  simp only [skewLaurentDifferential, ModuleCat.hom_ofHom, LinearMap.sub_apply,
    BalancedExtension.lift_tmul, laurentShiftTensor, LinearMap.coe_mk, AddHom.coe_mk,
    BalancedExtension.smul_tmul, LinearMap.id_apply]

/-- The skew Laurent differential has image in the kernel of evaluation. -/
@[simp]
theorem skewLaurentDifferential_comp_augmentation :
    skewLaurentDifferential M ≫ skewLaurentAugmentation M = 0 := by
  apply ModuleCat.hom_ext
  apply BalancedExtension.hom_ext (f := C) (P := (res).obj M)
  intro m
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, skewLaurentDifferential_tmul M 1 m, one_mul,
    map_sub, skewLaurentAugmentation_tmul M Φ (Φinv • m), skewLaurentAugmentation_tmul M 1 m,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  have h : Φ * Φinv = (1 : D) := Units.mul_inv _
  let m' : M := m
  have hm := congrArg (fun d : D ↦ d • m') h
  exact sub_eq_zero.mpr ((mul_smul Φ Φinv m').symm.trans hm)

/-- The two-term augmented complex of induced modules attached to a skew Laurent module. -/
abbrev skewLaurentShortComplex : ShortComplex (ModuleCat.{max u v} D) :=
  ShortComplex.mk (skewLaurentDifferential M) (skewLaurentAugmentation M)
    (skewLaurentDifferential_comp_augmentation M)

/-- On coefficient-module maps, precomposition by the differential acts by
`f ↦ Φ_N f Φ_M⁻¹ - f`. -/
theorem skewLaurent_homEquiv_differential_apply {N : ModuleCat.{max u v} D}
    (f : (res).obj M ⟶ (res).obj N) (m : (res).obj M) :
    ((adj).homEquiv _ N) (skewLaurentDifferential M ≫ ((adj).homEquiv _ N).symm f) m =
      Φ • f (Φinv • m) - f m := by
  let g : Pcat ⟶ N := ((adj).homEquiv _ N).symm f
  have hg (d : D) (x : (res).obj M) :
      g.hom (BalancedExtension.tmul C d x) = d • (f.hom x : N) :=
    BalancedExtension.adjunction_homEquiv_symm_apply_tmul C f d x
  rw [BalancedExtension.adjunction_homEquiv_apply]
  -- Use the same bundled induced module for both arrows of the composite.
  change ((skewLaurentDifferential M ≫ g).hom) (BalancedExtension.tmul C 1 m) = _
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, skewLaurentDifferential_tmul M 1 m,
    map_sub, one_mul, hg Φ (Φinv • m), hg 1 m, one_smul]
  rfl

-- The coordinate of a monomial tensor is its value under evaluation in its Laurent degree.
private def monomialCoordinate (n : Multiplicative ℤ) :
    R →ₗ[ℤ] (res).obj M →ₗ[ℤ] (ℤ →₀ (res).obj M) :=
  AddMonoidHom.toIntLinearMap
    { toFun a := (Finsupp.lsingle n.toAdd).comp
        (DistribSMul.toLinearMap ℤ ((res).obj M) (single n a))
      map_zero' := by
        ext m
        simp
      map_add' a b := by
        ext m
        simp [add_smul] }

private def tensorCoordinatesBilinear :
    BalancedExtension.Scalars C →ₗ[ℤ] (res).obj M →ₗ[ℤ] (ℤ →₀ (res).obj M) :=
  (Finsupp.lsum ℤ (monomialCoordinate M)).comp
    (((BalancedExtension.Scalars.of C).symm.trans coeffAddEquiv).toIntLinearEquiv.toLinearMap)

private theorem tensorCoordinatesBilinear_single (n : Multiplicative ℤ)
    (a : R) (m : (res).obj M) :
    tensorCoordinatesBilinear M (BalancedExtension.Scalars.of C (single n a)) m =
      Finsupp.single n.toAdd (single n a • m) := by
  have h : coeffAddEquiv (single n a) = Finsupp.single n a := coeff_single n a
  rw [tensorCoordinatesBilinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AddEquiv.coe_toIntLinearEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, h,
    Finsupp.lsum_single]
  rfl

private theorem tensorCoordinates_balanced (r : R) (d : BalancedExtension.Scalars C)
    (m : (res).obj M) :
    tensorCoordinatesBilinear M (MulOpposite.op r • d) m =
      tensorCoordinatesBilinear M d (r • m) := by
  obtain ⟨d, rfl⟩ := (BalancedExtension.Scalars.of C).surjective d
  rw [BalancedExtension.Scalars.op_smul_of]
  induction d using SkewMonoidAlgebra.induction_on' with
  | single n a =>
    have h : single n a * C r = single n (a * n • r) := by
      simp [singleOneRingHom, single_mul_single]
    have hr : r • m = C r • m := rfl
    rw [h, hr, tensorCoordinatesBilinear_single, tensorCoordinatesBilinear_single,
      ← mul_smul, h]
  | add d e hd he =>
    simpa only [add_mul, map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hd he

private def tensorCoordinates : Induced →+ (ℤ →₀ (res).obj M) :=
  (BalancedTensorProduct.lift (tensorCoordinatesBilinear M)
    (tensorCoordinates_balanced M)).toAddMonoidHom

private theorem tensorCoordinates_single (n : Multiplicative ℤ) (a : R) (m : (res).obj M) :
    tensorCoordinates M (BalancedExtension.tmul C (single n a) m) =
      Finsupp.single n.toAdd (single n a • m) := by
  simpa only [tensorCoordinates, LinearMap.toAddMonoidHom_coe, BalancedExtension.tmul_def] using
    (BalancedTensorProduct.lift_tmul (tensorCoordinatesBilinear M)
      (tensorCoordinates_balanced M) (BalancedExtension.Scalars.of C (single n a)) m).trans
      (tensorCoordinatesBilinear_single M n a m)

local notation "mon" => (SkewMonoidAlgebra.of R (Multiplicative ℤ))

private def weightedTensor (n : ℤ) : (res).obj M →ₗ[ℤ] Induced :=
  AddMonoidHom.toIntLinearMap
    { toFun m := BalancedExtension.tmul C (mon (ofAdd n)) (mon (ofAdd (-n)) • m)
      map_zero' := by rw [smul_zero, BalancedExtension.tmul_zero]
      map_add' m m' := by rw [smul_add, BalancedExtension.tmul_add] }

private theorem weightedTensor_apply (n : ℤ) (m : (res).obj M) :
    weightedTensor M n m =
      BalancedExtension.tmul C (mon (ofAdd n)) (mon (ofAdd (-n)) • m) := (rfl)

private theorem weightedTensor_single_smul (n : Multiplicative ℤ) (a : R) (m : (res).obj M) :
    weightedTensor M n.toAdd (single n a • m) = BalancedExtension.tmul C (single n a) m := by
  rw [weightedTensor_apply, ofAdd_toAdd, ← toAdd_inv, ofAdd_toAdd, ← mul_smul]
  have h₁ : mon n⁻¹ * single n a = C (n⁻¹ • a) := by
    simp [singleOneRingHom, single_mul_single]
  have hr : (n⁻¹ • a) • m = C (n⁻¹ • a) • m := rfl
  rw [h₁, ← hr, BalancedExtension.tmul_smul]
  simp [singleOneRingHom, single_mul_single, smul_smul]

private theorem tensorCoordinates_weightedTensor (n : ℤ) (m : (res).obj M) :
    tensorCoordinates M (weightedTensor M n m) = Finsupp.single n m := by
  rw [weightedTensor_apply, of_apply, tensorCoordinates_single, toAdd_ofAdd, ← mul_smul]
  have h : mon (ofAdd n) * mon (ofAdd (-n)) = (1 : D) := by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  simpa only [of_apply, one_smul] using congrArg (Finsupp.single n) (congrArg (· • m) h)

private def ofTensorCoordinates : (ℤ →₀ (res).obj M) →ₗ[ℤ] Induced :=
  Finsupp.lsum ℤ (weightedTensor M)

private theorem ofTensorCoordinates_single (n : ℤ) (m : (res).obj M) :
    ofTensorCoordinates M (Finsupp.single n m) = weightedTensor M n m :=
  Finsupp.lsum_single ℤ _ n m

private theorem ofTensorCoordinates_tensorCoordinates (x : Induced) :
    ofTensorCoordinates M (tensorCoordinates M x) = x := by
  induction x using BalancedExtension.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul d m =>
    induction d using SkewMonoidAlgebra.induction_on' with
    | single n a =>
      rw [tensorCoordinates_single, ofTensorCoordinates_single, weightedTensor_single_smul]
    | add d e hd he => simp only [BalancedExtension.add_tmul, map_add, hd, he]

private theorem skewLaurentAugmentation_weightedTensor (n : ℤ) (m : (res).obj M) :
    (skewLaurentAugmentation M).hom (weightedTensor M n m) = (m : M) := by
  rw [weightedTensor_apply, skewLaurentAugmentation_tmul, ← mul_smul, ← map_mul, ← ofAdd_add,
    add_neg_cancel, ofAdd_zero, map_one, one_smul]

private theorem skewLaurentDifferential_weightedTensor (n : ℤ) (m : (res).obj M) :
    (skewLaurentDifferential M).hom (weightedTensor M n m) =
      weightedTensor M (n + 1) m - weightedTensor M n m := by
  rw [weightedTensor_apply M n m,
    skewLaurentDifferential_tmul M (mon (ofAdd n)) (mon (ofAdd (-n)) • m), ← mul_smul]
  have hp : mon (ofAdd n) * Φ = mon (ofAdd (n + 1)) := by
    simp only [map_mul, ofAdd_add, of_apply, coe_shiftUnit]
  have hm : Φinv * mon (ofAdd (-n)) = mon (ofAdd (-(n + 1))) := by
    simpa only [map_mul, ofAdd_add, of_apply, coe_shiftUnit_inv] using
      congrArg (fun k : ℤ ↦ mon (ofAdd k)) (by omega : -1 + -n = -(n + 1))
  rw [hp, hm, weightedTensor_apply M (n + 1) m]

private theorem tensorCoordinates_differential (x : Induced) (n : ℤ) :
    tensorCoordinates M ((skewLaurentDifferential M).hom x) n =
      tensorCoordinates M x (n - 1) - tensorCoordinates M x n := by
  conv_lhs => rw [← ofTensorCoordinates_tensorCoordinates M x]
  conv_rhs =>
    rw [← ofTensorCoordinates_tensorCoordinates M x]
  generalize tensorCoordinates M x = c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add, Finsupp.add_apply, hc, hd]
    abel
  | single j m =>
    classical
    rw [ofTensorCoordinates_single M j m, skewLaurentDifferential_weightedTensor M j m, map_sub,
      tensorCoordinates_weightedTensor M (j + 1) m, tensorCoordinates_weightedTensor M j m]
    simp only [Finsupp.sub_apply, Finsupp.single_apply]
    have he : j + 1 = n ↔ j = n - 1 := by omega
    simp only [he]

/-- The skew Laurent differential is injective, including for modules of infinite rank. -/
theorem skewLaurentDifferential_injective : Function.Injective (skewLaurentDifferential M) := by
  refine (injective_iff_map_eq_zero (skewLaurentDifferential M).hom).mpr fun x hx ↦ ?_
  by_contra hne
  have hc : tensorCoordinates M x ≠ 0 := by
    intro h
    have h' := (ofTensorCoordinates_tensorCoordinates M x).symm
    rw [h, map_zero] at h'
    exact hne h'
  let s := (tensorCoordinates M x).support
  have hs : s.Nonempty := Finsupp.support_nonempty_iff.mpr hc
  let j := s.max' hs
  have hj : tensorCoordinates M x j ≠ 0 := Finsupp.mem_support_iff.mp (s.max'_mem hs)
  have hj' : tensorCoordinates M x (j + 1) = 0 := by
    refine Finsupp.notMem_support_iff.mp fun h ↦ ?_
    have hle := s.le_max' (j + 1) h
    omega
  have h := tensorCoordinates_differential M x (j + 1)
  exact hj (by simpa [hx, hj'] using h.symm)

private theorem weightedTensor_sub_mem_range (n : ℤ) (m : (res).obj M) :
    weightedTensor M n m - weightedTensor M 0 m ∈
      LinearMap.range (skewLaurentDifferential M).hom := by
  let I := LinearMap.range (skewLaurentDifferential M).hom
  have step (k : ℤ) : weightedTensor M (k + 1) m - weightedTensor M k m ∈ I :=
    ⟨weightedTensor M k m, skewLaurentDifferential_weightedTensor M k m⟩
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    simpa only [sub_add_sub_cancel] using I.add_mem (step k) ih
  | pred k ih =>
    simpa only [Int.sub_add_cancel, neg_sub, sub_add_sub_cancel] using
      I.add_mem (I.neg_mem (step (-(k : ℤ) - 1))) ih

private def skewLaurentAugmentationRestricted : Induced →+ (res).obj M where
  toFun x := (skewLaurentAugmentation M).hom x
  map_zero' := (skewLaurentAugmentation M).hom.map_zero
  map_add' := (skewLaurentAugmentation M).hom.map_add

private theorem skewLaurentAugmentationRestricted_weightedTensor (n : ℤ) (m : (res).obj M) :
    skewLaurentAugmentationRestricted M (weightedTensor M n m) = m :=
  skewLaurentAugmentation_weightedTensor M n m

private theorem sub_weightedTensor_mem_range (x : Induced) :
    x - weightedTensor M 0 (skewLaurentAugmentationRestricted M x) ∈
      LinearMap.range (skewLaurentDifferential M).hom := by
  rw [← ofTensorCoordinates_tensorCoordinates M x]
  generalize tensorCoordinates M x = c
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, map_zero, sub_zero]
    exact Submodule.zero_mem _
  | add c d hc hd =>
    simpa only [map_add, add_sub_add_comm] using Submodule.add_mem _ hc hd
  | single n m =>
    simpa only [ofTensorCoordinates_single, skewLaurentAugmentationRestricted_weightedTensor] using
      weightedTensor_sub_mem_range M n m

/-- The skew Laurent short complex is exact, with injective differential and surjective
augmentation. -/
theorem skewLaurentShortComplex_shortExact : (skewLaurentShortComplex M).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ (fun x ↦ ⟨fun hx ↦ ?_, ?_⟩)
    (skewLaurentDifferential_injective M) (fun m ↦ ⟨weightedTensor M 0 m, ?_⟩)
  · have h : skewLaurentAugmentationRestricted M x = 0 := hx
    obtain ⟨y, hy⟩ := sub_weightedTensor_mem_range M x
    rw [h, map_zero, sub_zero] at hy
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (skewLaurentDifferential_comp_augmentation M) y
  · exact skewLaurentAugmentation_weightedTensor M 0 m

/-- A finite basis of the coefficient module induces a basis of each term of the resolution. -/
def skewLaurentInducedBasis {ι : Type*} [Finite ι] (b : Module.Basis ι R ((res).obj M)) :
    Module.Basis ι D Pcat :=
  letI := Fintype.ofFinite ι
  (Pi.basisFun D ι).map ((BalancedExtension.congr C b.equivFun).trans
    (BalancedExtension.piScalarRight C ι)).symm

/-- The basis of the induced skew Laurent module consists of the pure tensors `1 ⊗ b i`. -/
@[simp]
theorem skewLaurentInducedBasis_apply {ι : Type*} [Finite ι] (b : Module.Basis ι R ((res).obj M))
    (i : ι) :
    skewLaurentInducedBasis M b i = BalancedExtension.tmul C 1 (b i) := by
  classical
  let := Fintype.ofFinite ι
  apply ((BalancedExtension.congr C b.equivFun).trans
    (BalancedExtension.piScalarRight C ι)).injective
  simp only [skewLaurentInducedBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Pi.basisFun_apply, LinearEquiv.trans_apply, BalancedExtension.congr_tmul,
    BalancedExtension.piScalarRight_tmul]
  funext j
  simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

/-- A skew Laurent module which is projective over the coefficient ring has projective
dimension at most one over the operator ring. -/
theorem hasProjectiveDimensionLT_two_of_skewLaurent [Module.Projective R ((res).obj M)] :
    HasProjectiveDimensionLT M 2 :=
  (skewLaurentShortComplex_shortExact M).hasProjectiveDimensionLT_X₃ 1
    (inferInstanceAs (HasProjectiveDimensionLT Pcat 1))
    (inferInstanceAs (HasProjectiveDimensionLT Pcat 2))

end ModuleCat
