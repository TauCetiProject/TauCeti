/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Hom.Complex
public import TauCeti.Algebra.Homology.DG.Twisted.LeftModule
public import TauCeti.Algebra.Homology.DG.Twisted.Transpose

/-!
# Cochains out of `K_m` are the transposed twisted complex

Let `m` be a twisting cocycle on the generators `P`, graded by `ind`, with values in a
differential graded algebra `(A, d)`, and let `K_m` be the semi-free left module `P → A` with
`x` in degree `-ind x` and differential `d x = Σ_y m x y · y`
(`TauCeti.TwistingCocycle.isDGLeftModule_twistedDifferential`). For a differential graded left
module `M` over `A`, the Hom complex `Hom_A(K_m, M)` of left-module maps is the complex of
cochains on `m` with coefficients in `M`: it is isomorphic to the twisted complex of the transpose
`mᵀ` (`TauCeti.TwistingCocycle.transpose`) with coefficients in `M`
(`TauCeti.TwistingCocycle.dgRightModuleHomComplexIso`). In Morse theory, where `m` is the
Barraud–Cornea cocycle, `K_m` with coefficients in a right module `𝓕` is the complex of DG Morse
chains `C_*(X; 𝓕)`, and this identifies the transposed twisted complex with the Hom-dual DG Morse
cochains `Hom_A(K_m, 𝓖)` with coefficients in a left module `𝓖`, the cochain side of Poincaré
duality with DG coefficients.

Left modules over `A` are right modules over the Koszul-signed graded opposite of `A`
(`TauCeti.IsDGLeftModule.gradedOppositeRight`), and the Hom complex is that of these right modules
(`TauCeti.dgRightModuleHomComplex`). A degree-`n` cochain `φ` is determined by its values
`φ(x) ∈ M_{n - ind x}` on the generators, and it acts on an elementary tensor `a ⊗ x`, with `a` of
degree `p`, by `φ(a ⊗ x) = (-1) ^ (p * n) • a • φ(x)`: moving `φ` of degree `n` past `a` costs the
Koszul sign. The isomorphism sends `φ` to the function `x ↦ (-1) ^ (ind x choose 2) • φ(x)`
(`TauCeti.TwistingCocycle.homCochainsEquiv`); its inverse sends `f` to the cochain
`k ↦ Σ_x (-1) ^ (ind x choose 2) • κ_n(k x) • f x`, where `κ_n` multiplies the degree-`p` part
of `A` by `(-1) ^ (n * p)` (`TauCeti.InternalGrading.koszulTwist`). The sign
`(-1) ^ (ind x choose 2)` does not depend on `n`; it matches the Koszul signs of the Hom-complex
differential with the transpose signs `-(-1) ^ (k choose 2)` of `mᵀ`.

## Main definitions

* `TauCeti.TwistingCocycle.homCochainsEquiv`: degree-`n` cochains `K_m → M` are the elements of
  total degree `n` of the transposed twisted complex.
* `TauCeti.TwistingCocycle.dgRightModuleHomComplexIso`: the Hom complex `Hom_A(K_m, M)` is the
  twisted complex of `mᵀ` with coefficients in `M`.

## Main results

* `TauCeti.TwistingCocycle.homCochainsEquiv_apply`,
  `TauCeti.TwistingCocycle.homCochainsEquiv_symm_apply`: the two directions of the equivalence.
* `TauCeti.TwistingCocycle.homCochainsEquiv_differential`: the equivalence carries the Hom-complex
  differential to the twisted differential of `mᵀ`.
* `TauCeti.TwistingCocycle.dgRightModuleHomComplexIso_hom_f_apply`: the isomorphism of complexes
  in each degree.
* `TauCeti.TwistingCocycle.isDGLeftModule_twistedDifferential_ofDecomposition`: `K_m` is a
  differential graded left module for its total grading read as an internal grading.

## Implementation notes

The graded opposite of `A` carries two decompositions of its pieces, the one of its internal
grading and the one of its graded-algebra structure `TauCeti.GradedOpposite.instGradedAlgebra`.
They are equal, but not reducibly, and Hom complexes and twisted complexes over the graded opposite
use the second. `TauCeti.GradedOpposite.leftToRight_gradedSMul_gradedRing` and
`TauCeti.IsDGLeftModule.gradedOppositeRight_gradedRing` state the graded action and the right
module structure of a left module for that decomposition, so that the statements here elaborate
with a single instance throughout.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 9.
* B. Keller, *Deriving DG categories*, Sections 1 and 2.
-/

public section

namespace TauCeti

universe uR uA uP uM

namespace GradedOpposite

open InternalGrading

/-- `TauCeti.GradedOpposite.leftToRight_gradedSMul` for the decomposition of the graded opposite
carried by its graded-algebra structure `TauCeti.GradedOpposite.instGradedAlgebra`, which is the
one used by Hom complexes and twisted complexes over the graded opposite. The two decompositions
agree, but not reducibly, so instance search does not identify them. -/
theorem leftToRight_gradedSMul_gradedRing {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] (G : InternalGrading R A ℤ)
    [GradedAlgebra G.piece] (H : InternalGrading R M ℤ) [SetLike.GradedSMul G.piece H.piece] :
    letI := leftToRightModule G H
    SetLike.GradedSMul (@ofDecomposition R (GradedOpposite G) _ _ _ ℤ _ (grading G).piece
      GradedRing.toDecomposition).opposite.piece H.piece :=
  leftToRight_gradedSMul G H

end GradedOpposite

namespace IsDGLeftModule

open GradedOpposite

/-- `TauCeti.IsDGLeftModule.gradedOppositeRight`, with the graded action of the graded opposite
stated for its graded-algebra decomposition, as in
`TauCeti.GradedOpposite.leftToRight_gradedSMul_gradedRing`. -/
theorem gradedOppositeRight_gradedRing {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {H : InternalGrading R M ℤ}
    [SetLike.GradedSMul G.piece H.piece] {d : A →ₗ[R] A} {hA : IsDGAlgebra G.piece d}
    {dM : M →ₗ[R] M} (hM : IsDGLeftModule hA H.piece dM) :
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G H
    haveI := leftToRight_gradedSMul_gradedRing G H
    IsDGRightModule hA.gradedOpposite H.piece dM :=
  hM.gradedOppositeRight

end IsDGLeftModule

namespace TwistingCocycle

open GradedOpposite InternalGrading

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {G : InternalGrading R A ℤ} [GradedAlgebra G.piece] {d : A →ₗ[R] A} {hA : IsDGAlgebra G.piece d}
  {P : Type uP} [DecidableEq P] {ind : P → ℤ}

-- The characteristic piece equation transports the pointwise action through `ofDecomposition`.
local instance [Finite P] : SetLike.GradedSMul G.piece
    (ofDecomposition (twistedTotalGrading G.piece ind)).piece := by
  rw [ofDecomposition_piece]
  infer_instance

omit [DecidableEq P] in
/-- **`K_m` is a differential graded left module** for the internal grading of `P → A` by total
degree: this is `TauCeti.TwistingCocycle.isDGLeftModule_twistedDifferential`, read through
`TauCeti.InternalGrading.ofDecomposition`, the form in which `K_m` is a right module over the
graded opposite. -/
theorem isDGLeftModule_twistedDifferential_ofDecomposition [Fintype P]
    (m : TwistingCocycle G.piece d P ind) :
    IsDGLeftModule hA (ofDecomposition (twistedTotalGrading G.piece ind)).piece
      (twistedDifferential m.m G.piece d) where
  -- The two decompositions of `G.piece` in scope, from the internal grading and from the graded
  -- algebra, are equal since decompositions are unique.
  isHomogeneous := by
    rw [ofDecomposition_piece]
    convert (m.isDGLeftModule_twistedDifferential (h := hA)).isHomogeneous
    exact Subsingleton.elim _ _
  sq_zero x := by
    convert (m.isDGLeftModule_twistedDifferential (h := hA)).sq_zero x
    all_goals exact Subsingleton.elim _ _
  leibniz ha x := by
    convert (m.isDGLeftModule_twistedDifferential (h := hA)).leibniz ha x
    all_goals exact Subsingleton.elim _ _

section Equiv

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  {H : InternalGrading R M ℤ} [SetLike.GradedSMul G.piece H.piece]

section Finite

variable [Finite P]

/-- The generator `x` lies in degree `-ind x` of the internal grading of `K_m`. -/
private theorem single_one_mem_ofDecomposition (x : P) :
    Pi.single x (1 : A) ∈ (ofDecomposition (twistedTotalGrading G.piece ind)).piece (-ind x) := by
  rw [ofDecomposition_piece]
  exact single_one_mem_twistedTotalGrading x

/-- A degree-`n` cochain out of `K_m` acts on an elementary tensor `a ⊗ x`, with `a` of degree
`p`, by `(-1) ^ (p * n) • a • φ(x)`. -/
private theorem map_single_of_mem (n : ℤ)
    (φ : letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
      letI := leftToRightModule G H
      haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
      haveI := leftToRight_isScalarTower G H
      dgRightModuleCochains (R := R) (A := GradedOpposite G)
        (ℳ := (ofDecomposition (twistedTotalGrading G.piece ind)).piece) (ℳN := H.piece) n)
    (x : P) {p : ℤ} {a : A} (ha : a ∈ G.piece p) :
    φ.val (Pi.single x a) = (p * n).negOnePow • (a • φ.val (Pi.single x 1)) := by
  let _ := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
  have _ := leftToRight_isScalarTower G H
  have he := single_one_mem_ofDecomposition (G := G) (ind := ind) x
  have hφe := dgRightModuleCochains.map_mem φ he
  -- Write `a ⊗ x` as the generator `x` acted on by a signed `op a`, and move the action across `φ`.
  have hsingle : Pi.single x a = MulOpposite.op ((p * -ind x).negOnePow • op G a) •
      (Pi.single x 1 : P → A) := by
    rw [leftToRight_units_smul_smul_of_mem G _ _ ha he, Int.units_mul_self, one_smul,
      ← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hsingle, LinearMap.map_smul, leftToRight_units_smul_smul_of_mem G H _ ha hφe]
  congr 1
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨-(p * ind x), by ring⟩

end Finite

variable [Fintype P]

/-- The `R`-linear map underlying the cochain of a function `f`:
`k ↦ Σ_x (-1) ^ (ind x choose 2) • κ_n(k x) • f x`. -/
private noncomputable def toCochainLinearMap (n : ℤ) (f : P → M) : (P → A) →ₗ[R] M where
  toFun k := ∑ x, (quadraticExponent (ind x)).negOnePow • (G.koszulTwist n (k x) • f x)
  map_add' k k' := by
    simp only [Pi.add_apply, map_add, add_smul, smul_add, Finset.sum_add_distrib]
  map_smul' r k := by
    simp only [Pi.smul_apply, map_smul, smul_assoc, RingHom.id_apply, Finset.smul_sum,
      smul_comm r (quadraticExponent _).negOnePow]

omit [GradedAlgebra G.piece] [DecidableEq P] [SetLike.GradedSMul G.piece H.piece] in
private theorem toCochainLinearMap_apply (n : ℤ) (f : P → M) (k : P → A) :
    toCochainLinearMap (ind := ind) (G := G) n f k =
      ∑ x, (quadraticExponent (ind x)).negOnePow • (G.koszulTwist n (k x) • f x) :=
  (rfl)

omit [GradedAlgebra G.piece] [SetLike.GradedSMul G.piece H.piece] in
private theorem toCochainLinearMap_single (n : ℤ) (f : P → M) (x : P) (a : A) :
    toCochainLinearMap (ind := ind) (G := G) n f (Pi.single x a) =
      (quadraticExponent (ind x)).negOnePow • (G.koszulTwist n a • f x) := by
  rw [toCochainLinearMap_apply, Finset.sum_eq_single x (fun y _ hy ↦ by
    rw [Pi.single_eq_of_ne hy, map_zero, zero_smul, smul_zero]) (by simp), Pi.single_eq_same]

omit [DecidableEq P] in
/-- The cochain of a function `f` of total degree `n` commutes with the right action of the graded
opposite: on homogeneous elements both sides are `a • b • f x` up to the same Koszul sign. -/
private theorem toCochainLinearMap_smul (n : ℤ) {f : P → M}
    (hf : f ∈ twistedTotalGrading H.piece (fun x ↦ -ind x) n)
    (s : (GradedOpposite G)ᵐᵒᵖ) (k : P → A) :
    letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
    letI := leftToRightModule G H
    toCochainLinearMap (ind := ind) (G := G) n f (s • k) =
      s • toCochainLinearMap (ind := ind) (G := G) n f k := by
  classical
  let _ := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
  have _ := leftToRight_isScalarTower G H
  obtain ⟨a, rfl⟩ : ∃ a : A, MulOpposite.op (op G a) = s :=
    ⟨unop G s.unop, by rw [op_unop, MulOpposite.op_unop]⟩
  induction a using DirectSum.Decomposition.inductionOn G.piece generalizing k with
  | zero => simp [op_zero]
  | add a b ha hb => simp only [op_add, MulOpposite.op_add, add_smul, map_add, ha, hb]
  | @homogeneous p a =>
    obtain ⟨a, ha⟩ := a
    -- Both sides are `R`-linear in `k`; compare them on homogeneous elementary tensors.
    have hlin : toCochainLinearMap (ind := ind) (G := G) n f ∘ₗ
        DistribSMul.toLinearMap R (P → A) (MulOpposite.op (op G a)) =
        DistribSMul.toLinearMap R M (MulOpposite.op (op G a)) ∘ₗ
          toCochainLinearMap (ind := ind) (G := G) n f :=
      LinearMap.pi_ext_of_decomposition G.piece fun x q b hb ↦ by
        have hfx : f x ∈ H.piece (n + -ind x) := mem_twistedTotalGrading_iff.1 hf x
        have hbf : b • f x ∈ H.piece (q + (n + -ind x)) := SetLike.GradedSMul.smul_mem hb hfx
        have hu (u : ℤˣ) (c : A) (y : M) : (u • c) • y = u • (c • y) := by
          rw [Units.smul_def, Units.smul_def, smul_assoc]
        simp only [LinearMap.comp_apply, DistribSMul.toLinearMap_apply]
        have hxb : Pi.single x b ∈
            (ofDecomposition (twistedTotalGrading G.piece ind)).piece (q + -ind x) := by
          rw [← mul_one b, ← smul_eq_mul, Pi.single_smul']
          exact SetLike.GradedSMul.smul_mem hb (single_one_mem_ofDecomposition x)
        rw [← one_smul ℤˣ (op G a), leftToRight_units_smul_smul_of_mem G _ _ ha hxb,
          ← Pi.single_smul', smul_eq_mul,
          map_zsmul_unit, toCochainLinearMap_single, toCochainLinearMap_single,
          G.koszulTwist_eq_negOnePow_smul (SetLike.GradedMul.mul_mem ha hb) n,
          G.koszulTwist_eq_negOnePow_smul hb n, hu, hu, smul_comm (MulOpposite.op _)
            (quadraticExponent (ind x)).negOnePow, smul_comm (MulOpposite.op _) (n * q).negOnePow,
          leftToRight_units_smul_smul_of_mem G H _ ha hbf, mul_smul]
        simp only [smul_smul, one_mul, ← Int.negOnePow_add]
        congr 2
        ring
    simpa using LinearMap.congr_fun hlin k

/-- The degree-`n` cochain `K_m → M` of a function `f` of total degree `n`. -/
private noncomputable def toCochain (n : ℤ) (f : twistedTotalGrading H.piece (fun x ↦ -ind x) n) :
    letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
    haveI := leftToRight_isScalarTower G H
    dgRightModuleCochains (R := R) (A := GradedOpposite G)
      (ℳ := (ofDecomposition (twistedTotalGrading G.piece ind)).piece) (ℳN := H.piece) n :=
  letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
  letI := leftToRightModule G H
  haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
  haveI := leftToRight_isScalarTower G H
  ⟨{ toCochainLinearMap n (f : P → M) with
      map_smul' := toCochainLinearMap_smul n f.property },
    dgRightModuleCochains.mem_iff.2 <| LinearMap.isHomogeneous_def.mpr fun q k hk ↦ by
      rw [ofDecomposition_piece, mem_twistedTotalGrading_iff] at hk
      refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_of_tower_mem _ _ ?_
      have hfx : (f : P → M) x ∈ H.piece (n + -ind x) := mem_twistedTotalGrading_iff.1 f.property x
      convert SetLike.GradedSMul.smul_mem (koszulTwist_mem_piece G (hk x) n) hfx using 2
      rw [vadd_eq_add]
      ring⟩

omit [DecidableEq P] in
private theorem toCochain_apply (n : ℤ) (f : twistedTotalGrading H.piece (fun x ↦ -ind x) n)
    (k : P → A) :
    letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
    letI := leftToRightModule G H
    (toCochain (G := G) (ind := ind) n f).val k =
      ∑ x, (quadraticExponent (ind x)).negOnePow • (G.koszulTwist n (k x) • (f : P → M) x) :=
  (rfl)

/-- **Cochains out of `K_m` are the transposed twisted complex, degreewise.** A degree-`n`
cochain `φ : K_m → M` of left modules, read as a map of right modules over the graded opposite,
corresponds to the function `x ↦ (-1) ^ (ind x choose 2) • φ(x)` of total degree `n` for the
grading `-ind` of the transpose `mᵀ`. The inverse sends `f` to the cochain
`k ↦ Σ_x (-1) ^ (ind x choose 2) • κ_n(k x) • f x`
(`TauCeti.TwistingCocycle.homCochainsEquiv_symm_apply`). -/
noncomputable def homCochainsEquiv (n : ℤ) :
    letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
    haveI := leftToRight_isScalarTower G H
    dgRightModuleCochains (R := R) (A := GradedOpposite G)
        (ℳ := (ofDecomposition (twistedTotalGrading G.piece ind)).piece) (ℳN := H.piece) n ≃ₗ[R]
      twistedTotalGrading H.piece (fun x ↦ -ind x) n :=
  letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
  letI := leftToRightModule G H
  haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
  haveI := leftToRight_isScalarTower G H
  { toFun φ := ⟨fun x ↦ (quadraticExponent (ind x)).negOnePow • φ.val (Pi.single x 1),
      mem_twistedTotalGrading_iff.2 fun x ↦ by
        have he := single_one_mem_ofDecomposition (G := G) (ind := ind) x
        rw [Units.smul_def]
        convert zsmul_mem (dgRightModuleCochains.map_mem φ he) _ using 2
        ring⟩
    map_add' φ ψ := Subtype.ext <| funext fun x ↦ by simp [smul_add]
    map_smul' r φ := Subtype.ext <| funext fun x ↦ by simp [smul_comm r]
    invFun f := toCochain n f
    left_inv φ := Subtype.ext <| LinearMap.restrictScalars_injective R <|
      LinearMap.pi_ext_of_decomposition G.piece fun x p a ha ↦ by
        simp only [LinearMap.restrictScalars_apply]
        rw [toCochain_apply, Finset.sum_eq_single x (fun y _ hy ↦ by
            rw [Pi.single_eq_of_ne hy, map_zero, zero_smul, smul_zero]) (by simp),
          Pi.single_eq_same, map_single_of_mem n φ x ha, G.koszulTwist_eq_negOnePow_smul ha n]
        have hu (u : ℤˣ) (c : A) (y : M) : (u • c) • y = u • (c • y) := by
          rw [Units.smul_def, Units.smul_def, smul_assoc]
        have hc (u : ℤˣ) (y : M) : a • (u • y) = u • (a • y) := by
          rw [Units.smul_def, Units.smul_def, smul_comm]
        dsimp only
        rw [hu, hc, smul_smul, smul_smul, mul_comm _ (quadraticExponent (ind x)).negOnePow,
          ← mul_assoc, Int.units_mul_self, one_mul, mul_comm n p]
    right_inv f := Subtype.ext <| funext fun x ↦ by
      simp only [toCochain_apply]
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by
          rw [Pi.single_eq_of_ne hy, map_zero, zero_smul, smul_zero]) (by simp),
        Pi.single_eq_same, koszulTwist_apply_of_mem_zero G SetLike.GradedOne.one_mem, one_smul,
        smul_smul, Int.units_mul_self, one_smul] }

/-- `TauCeti.TwistingCocycle.homCochainsEquiv` evaluates a cochain on the generators, with the
sign `(-1) ^ (ind x choose 2)`. -/
@[simp]
theorem homCochainsEquiv_apply (n : ℤ)
    (φ : letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
      letI := leftToRightModule G H
      haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
      haveI := leftToRight_isScalarTower G H
      dgRightModuleCochains (R := R) (A := GradedOpposite G)
        (ℳ := (ofDecomposition (twistedTotalGrading G.piece ind)).piece) (ℳN := H.piece) n)
    (x : P) :
    (homCochainsEquiv n φ : P → M) x =
      (quadraticExponent (ind x)).negOnePow • φ.val (Pi.single x 1) :=
  (rfl)

/-- The inverse of `TauCeti.TwistingCocycle.homCochainsEquiv` sends a function `f` of total degree
`n` to the cochain `k ↦ Σ_x (-1) ^ (ind x choose 2) • κ_n(k x) • f x`, where the Koszul twist
`κ_n` multiplies the degree-`p` part of `A` by `(-1) ^ (n * p)`. -/
@[simp]
theorem homCochainsEquiv_symm_apply (n : ℤ) (f : twistedTotalGrading H.piece (fun x ↦ -ind x) n)
    (k : P → A) :
    letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
    letI := leftToRightModule G H
    ((homCochainsEquiv (G := G) (ind := ind) n).symm f).val k =
      ∑ x, (quadraticExponent (ind x)).negOnePow • (G.koszulTwist n (k x) • (f : P → M) x) :=
  (rfl)

/-- **`TauCeti.TwistingCocycle.homCochainsEquiv` is a chain map**: it carries the differential of
the Hom complex `Hom_A(K_m, M)`, the graded commutator `δφ = dM ∘ φ - (-1) ^ n φ ∘ d`, to the
twisted differential of the transpose `mᵀ` with coefficients in `M`. -/
theorem homCochainsEquiv_differential (m : TwistingCocycle G.piece d P ind) {dM : M →ₗ[R] M}
    (hM : IsDGLeftModule hA H.piece dM) (n : ℤ)
    (φ : letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
      letI := leftToRightModule G H
      haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
      haveI := leftToRight_isScalarTower G H
      dgRightModuleCochains (R := R) (A := GradedOpposite G)
        (ℳ := (ofDecomposition (twistedTotalGrading G.piece ind)).piece) (ℳN := H.piece) n) :
    letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
    haveI := leftToRight_isScalarTower G H
    haveI := leftToRight_gradedSMul_gradedRing G (ofDecomposition (twistedTotalGrading G.piece ind))
    haveI := leftToRight_gradedSMul_gradedRing G H
    (homCochainsEquiv (n + 1) (dgRightModuleCochains.differential
        (hM := (m.isDGLeftModule_twistedDifferential_ofDecomposition
          (hA := hA)).gradedOppositeRight_gradedRing)
        (hN := hM.gradedOppositeRight_gradedRing) n φ) : P → M) =
      twistedDifferential m.transpose.m H.piece dM (homCochainsEquiv n φ) := by
  let _ := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
  have _ := leftToRight_isScalarTower G H
  have _ := leftToRight_gradedSMul_gradedRing G (ofDecomposition (twistedTotalGrading G.piece ind))
  have _ := leftToRight_gradedSMul_gradedRing G H
  funext y
  have hφ (x : P) : φ.val (Pi.single x 1) ∈ H.piece (-ind x + n) :=
    dgRightModuleCochains.map_mem φ (single_one_mem_ofDecomposition x)
  -- The differential of `K_m` on the generator `y` is `Σ_z m y z · z`.
  have hD : twistedDifferential m.m G.piece d (Pi.single y 1) = ∑ z, Pi.single z (m.m y z) := by
    rw [twistedDifferential_single m.m d y SetLike.GradedOne.one_mem, hA.map_one_eq_zero,
      Pi.single_zero, zero_add]
    simp
  rw [homCochainsEquiv_apply, dgRightModuleCochains.differential_apply, hD, map_sum,
    twistedDifferential_apply]
  simp only [fun z ↦ map_single_of_mem n φ z (m.mem_graded y z), homCochainsEquiv_apply,
    fun x ↦ koszulTwist_one_eq_negOnePow_smul (R := R)
      (Submodule.smul_of_tower_mem _ (quadraticExponent (ind x)).negOnePow (hφ x)), transpose_m]
  rw [map_zsmul_unit, smul_sub, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MulOpposite.op_neg, neg_smul, smul_comm (MulOpposite.op _) (-ind x + n).negOnePow,
    smul_comm (MulOpposite.op _) (quadraticExponent (ind x)).negOnePow,
    leftToRight_units_smul_smul_of_mem G H _ (m.mem_graded y x) (hφ x)]
  simp only [smul_smul]
  congr 2
  -- Compare the signs, writing `(ind y choose 2)` through `(ind y - ind x choose 2)`.
  have hq := quadraticExponent_add (ind y - ind x) (ind x)
  rw [sub_add_cancel] at hq
  simp only [← Int.negOnePow_add, hq, Int.negOnePow_eq_iff]
  exact ⟨ind x, by ring⟩

end Equiv

section Iso

variable [Fintype P] {M : Type (max uA uM)} [AddCommGroup M] [Module R M] [Module A M]
  [IsScalarTower R A M] {H : InternalGrading R M ℤ} [SetLike.GradedSMul G.piece H.piece]

/-- **The Hom complex `Hom_A(K_m, M)` is the transposed twisted complex.** For a twisting cocycle
`m` and a differential graded left module `M` over `A`, the Hom complex from the semi-free left
module `K_m` to `M`, both read as right modules over the graded opposite of `A`, is isomorphic as a
cochain complex to the twisted complex of the transpose `mᵀ` with coefficients in `M`. In degree
`n` a cochain `φ` goes to the function `x ↦ (-1) ^ (ind x choose 2) • φ(x)`
(`TauCeti.TwistingCocycle.homCochainsEquiv`). The universe of `M` is at least that of `A`, so that
the two complexes have their terms in one universe. -/
noncomputable def dgRightModuleHomComplexIso (m : TwistingCocycle G.piece d P ind)
    {dM : M →ₗ[R] M} (hM : IsDGLeftModule hA H.piece dM) :
    letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
    haveI := leftToRight_isScalarTower G H
    haveI := leftToRight_gradedSMul_gradedRing G (ofDecomposition (twistedTotalGrading G.piece ind))
    haveI := leftToRight_gradedSMul_gradedRing G H
    dgRightModuleHomComplex
        (m.isDGLeftModule_twistedDifferential_ofDecomposition
          (hA := hA)).gradedOppositeRight_gradedRing
        hM.gradedOppositeRight_gradedRing ≅
      m.transpose.twistedCochainComplex dM hM.gradedOppositeRight_gradedRing :=
  letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
  letI := leftToRightModule G H
  haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
  haveI := leftToRight_isScalarTower G H
  haveI := leftToRight_gradedSMul_gradedRing G (ofDecomposition (twistedTotalGrading G.piece ind))
  haveI := leftToRight_gradedSMul_gradedRing G H
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ((homCochainsEquiv n).trans (twistedCochainComplexXEquiv m.transpose.mem_graded
      m.transpose.twisting hM.gradedOppositeRight_gradedRing n).symm).toModuleIso) <| by
    rintro n _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
    rw [dgRightModuleHomComplex_d]
    apply (twistedCochainComplexXEquiv m.transpose.mem_graded m.transpose.twisting
      hM.gradedOppositeRight_gradedRing (n + 1)).injective
    apply Subtype.ext
    -- Evaluate both composites at `φ`. The terms of the Hom complex are its cochain modules only up
    -- to unfolding `CochainComplex.of`, which the simp lemmas for composites do not see through.
    change (twistedCochainComplexXEquiv m.transpose.mem_graded m.transpose.twisting
        hM.gradedOppositeRight_gradedRing (n + 1)
        ((m.transpose.twistedCochainComplex dM hM.gradedOppositeRight_gradedRing).d n (n + 1)
          ((twistedCochainComplexXEquiv m.transpose.mem_graded m.transpose.twisting
            hM.gradedOppositeRight_gradedRing n).symm (homCochainsEquiv n φ))) : P → M) =
      (twistedCochainComplexXEquiv m.transpose.mem_graded m.transpose.twisting
        hM.gradedOppositeRight_gradedRing (n + 1)
        ((twistedCochainComplexXEquiv m.transpose.mem_graded m.transpose.twisting
          hM.gradedOppositeRight_gradedRing (n + 1)).symm
          (homCochainsEquiv (n + 1) (dgRightModuleCochains.differential
            (hM := (m.isDGLeftModule_twistedDifferential_ofDecomposition
              (hA := hA)).gradedOppositeRight_gradedRing)
            (hN := hM.gradedOppositeRight_gradedRing) n φ))) : P → M)
    rw [twistedCochainComplexXEquiv_d, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact (homCochainsEquiv_differential m hM n φ).symm

/-- The isomorphism `TauCeti.TwistingCocycle.dgRightModuleHomComplexIso` sends a degree-`n`
cochain `φ` to the function `x ↦ (-1) ^ (ind x choose 2) • φ(x)`. -/
theorem dgRightModuleHomComplexIso_hom_f_apply (m : TwistingCocycle G.piece d P ind)
    {dM : M →ₗ[R] M} (hM : IsDGLeftModule hA H.piece dM) (n : ℤ)
    (φ : letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
      letI := leftToRightModule G H
      haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
      haveI := leftToRight_isScalarTower G H
      dgRightModuleCochains (R := R) (A := GradedOpposite G)
        (ℳ := (ofDecomposition (twistedTotalGrading G.piece ind)).piece) (ℳN := H.piece) n)
    (x : P) :
    letI := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
    letI := leftToRightModule G H
    haveI := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
    haveI := leftToRight_isScalarTower G H
    haveI := leftToRight_gradedSMul_gradedRing G (ofDecomposition (twistedTotalGrading G.piece ind))
    haveI := leftToRight_gradedSMul_gradedRing G H
    (twistedCochainComplexXEquiv m.transpose.mem_graded m.transpose.twisting
        hM.gradedOppositeRight_gradedRing n
        (((dgRightModuleHomComplexIso m hM).hom.f n).hom φ) : P → M) x =
      (quadraticExponent (ind x)).negOnePow • φ.val (Pi.single x 1) := by
  let _ := leftToRightModule G (ofDecomposition (twistedTotalGrading G.piece ind))
  let _ := leftToRightModule G H
  have _ := leftToRight_isScalarTower G (ofDecomposition (twistedTotalGrading G.piece ind))
  have _ := leftToRight_isScalarTower G H
  have _ := leftToRight_gradedSMul_gradedRing G (ofDecomposition (twistedTotalGrading G.piece ind))
  have _ := leftToRight_gradedSMul_gradedRing G H
  -- The component of the isomorphism in degree `n` is, by construction, `homCochainsEquiv n`
  -- followed by the inverse of the identification of the terms of the twisted complex.
  change (twistedCochainComplexXEquiv m.transpose.mem_graded m.transpose.twisting
      hM.gradedOppositeRight_gradedRing n ((twistedCochainComplexXEquiv m.transpose.mem_graded
        m.transpose.twisting hM.gradedOppositeRight_gradedRing n).symm
          (homCochainsEquiv n φ)) : P → M) x = _
  rw [LinearEquiv.apply_symm_apply, homCochainsEquiv_apply]

end Iso

end TwistingCocycle

end TauCeti
