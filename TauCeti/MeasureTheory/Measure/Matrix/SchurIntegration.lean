/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Jacobian
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.Matrix.CharpolyDiscriminant
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Schur integration on complex matrices

Every complex square matrix with simple spectrum is unitarily similar to an upper triangular
matrix whose diagonal lists its eigenvalues in any prescribed order, and the conjugating unitary
is unique up to the diagonal torus. Fixing the order to be increasing for the lexicographic order
of `(Re z, Im z)` makes the triangular form unique up to conjugation by the torus. Integrating a
unitarily conjugation-invariant test against Lebesgue measure on the matrix entries then reduces
to an integral over these triangular forms, weighted by the squared Vandermonde of the diagonal
(`TauCeti.exists_lintegral_eq_lintegral_schurTriangular`). This is the Schur change of variables
behind the complex Ginibre eigenvalue density.

The proof follows the self-adjoint spectral integration of
`TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration`. The Schur parametrization
is a local diffeomorphism near the diagonal matrix with entries `0, 1, …, n - 1` with Jacobian the
squared Vandermonde times an angular factor (`Matrix.UnitaryGroup.det_fderiv_schurCoordinates`).
Over the whole chamber of lexicographically increasing diagonals and a small ball of angles it is
injective, and its image is a patch that every matrix with simple spectrum meets along the same
proportion of its unitary conjugates. Averaging over Haar measure on the unitary group, which
preserves Lebesgue measure (`TauCeti.measurePreserving_conjStarAlgAut_volume`), the patch integral
is a fixed multiple of the full integral.

The file also shows that a symmetric measurable function of the characteristic roots of a
matrix, listed in any order, is measurable in the matrix
(`TauCeti.measurable_comp_of_charpoly_eq_prod`), and that the integral of a symmetric function on
`ℂ ^ n` is `n!` times its integral over the lexicographic chamber
(`TauCeti.lintegral_eq_factorial_mul_setLIntegral_lexChamber`).

## References

* J. Ginibre, *Statistical ensembles of complex, quaternion, and real matrices*, J. Math. Phys. 6
  (1965), 440–449.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág,
  *Zeros of Gaussian Analytic Functions and Determinantal Point Processes*, AMS, 2009, §6.3.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press, 2010, proof of Theorem 2.5.2.
-/

public section

noncomputable section

open MeasureTheory Matrix Set Polynomial Matrix.UnitaryGroup Filter
open scoped ENNReal Topology

namespace TauCeti

variable {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Frames" => unitaryGroup (Fin n) ℂ
local notation "Angles" => FinStrictUpper n → ℂ
local notation "Upper" => {ij : Fin n × Fin n // Prod.fst ij ≤ Prod.snd ij} → ℂ

local instance : (volume : Measure (SchurCoordinates (Fin n) ℂ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-! ### Unitary invariance of Lebesgue measure -/

/-- Conjugation by a unitary matrix preserves product Lebesgue measure on complex square
matrices: as a real-linear map it has determinant one. -/
theorem measurePreserving_conjStarAlgAut_volume (U : Frames) :
    MeasurePreserving (Unitary.conjStarAlgAut ℂ Mat U) volume volume := by
  let e := schurMatrixMeasurableEquiv (ι := Fin n) (R := ℂ)
  have he := measurePreserving_schurMatrixMeasurableEquiv (ι := Fin n) (R := ℂ)
  let s : Mat ≃ₗ[ℝ] SchurCoordinates (Fin n) ℂ := (schurMatrixEquiv.restrictScalars ℝ).symm
  let C : Mat →ₗ[ℝ] Mat := (Unitary.conjStarAlgAut ℂ Mat U).toAlgEquiv.toLinearMap.restrictScalars ℝ
  let L : SchurCoordinates (Fin n) ℂ →ₗ[ℝ] SchurCoordinates (Fin n) ℂ :=
    (s : Mat →ₗ[ℝ] _) ∘ₗ C ∘ₗ (s.symm : _ →ₗ[ℝ] Mat)
  have hL : LinearMap.det L = 1 := by
    rw [LinearMap.det_conj C s]
    exact det_conjStarAlgAut_restrictScalars U
  have hLm : MeasurePreserving L volume volume := by
    refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hL]; exact one_ne_zero), hL]
    simp
  have hfun : (Unitary.conjStarAlgAut ℂ Mat U : Mat → Mat) = e ∘ L ∘ e.symm := by
    funext A
    have h1 : schurMatrixEquiv (e.symm A) = A := by
      rw [← schurMatrixMeasurableEquiv_apply]
      exact e.apply_symm_apply A
    simp only [Function.comp_apply, e, schurMatrixMeasurableEquiv_apply, L, s, C,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm,
      LinearEquiv.restrictScalars_apply, h1, LinearMap.restrictScalars_apply,
      AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv]
    exact (schurMatrixEquiv.apply_symm_apply _).symm
  rw [hfun]
  exact he.comp (hLm.comp (he.symm e))

/-! ### Symmetric functions of the characteristic roots -/

/-- A measurable function of `n` complex numbers that is invariant under permutations, evaluated
at the characteristic roots of a matrix listed with multiplicity in any order, is measurable in
the matrix. -/
theorem measurable_comp_of_charpoly_eq_prod {β : Type*} [MeasurableSpace β]
    {F : (Fin n → ℂ) → β} (hF : Measurable F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), F (z ∘ σ) = F z)
    {Λ : Mat → Fin n → ℂ} (hΛ : ∀ A, A.charpoly = ∏ i, (X - C (Λ A i))) :
    Measurable fun A ↦ F (Λ A) := by
  -- `F` descends along the continuous surjection from roots to the lower coefficients of
  -- the monic polynomial they cut out, and a descended function is measurable by Lusin–Souslin.
  let coef : (Fin n → ℂ) → (Fin n → ℂ) := fun z ↦ Sym.coeffEquiv ℂ n (Sym.ofFn z)
  have hcont : Continuous coef := Sym.continuous_coeffEquiv_comp_ofFn
  have hsurj : Function.Surjective coef :=
    (Sym.coeffEquiv ℂ n).surjective.comp Sym.ofFn_surjective
  let G : (Fin n → ℂ) → β := fun c ↦ F (Function.surjInv hsurj c)
  have hGF : G ∘ coef = F := by
    funext z
    obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.1
      ((Sym.coeffEquiv ℂ n).injective (Function.surjInv_eq hsurj (coef z)))
    calc G (coef z) = F (Function.surjInv hsurj (coef z) ∘ σ) := (hsymm σ _).symm
      _ = F z := by rw [hσ]
  have hG : Measurable G :=
    (hcont.measurable.measurable_comp_iff_of_surjective hsurj).1 (hGF ▸ hF)
  have hcoef (A : Mat) : coef (Λ A) = fun i : Fin n ↦ A.charpoly.coeff (i : ℕ) := by
    funext i
    simp only [coef, Sym.coeffEquiv_ofFn_apply, hΛ A]
  have hcomp : (fun A ↦ F (Λ A)) = G ∘ fun A : Mat ↦ fun i : Fin n ↦ A.charpoly.coeff (i : ℕ) := by
    funext A
    rw [Function.comp_apply, ← hcoef, ← Function.comp_apply (f := G), hGF]
  rw [hcomp]
  exact hG.comp (continuous_pi fun i : Fin n ↦
    continuous_charpoly_coeff (n := Fin n) (R := ℂ) (i : ℕ)).measurable

/-! ### The lexicographic chamber -/

/-- The tuples of complex numbers that are strictly increasing for the lexicographic order of
`(Re z, Im z)`. Every tuple of distinct complex numbers has exactly one reordering in it. -/
def lexChamber (n : ℕ) : Set (Fin n → ℂ) :=
  {z | StrictMono fun i ↦ toLex ((z i).re, (z i).im)}

/-- Membership in the lexicographic chamber. -/
theorem mem_lexChamber_iff {z : Fin n → ℂ} :
    z ∈ lexChamber n ↔ StrictMono fun i ↦ toLex ((z i).re, (z i).im) :=
  Iff.rfl

private theorem toLex_re_im_injective :
    Function.Injective fun z : ℂ ↦ toLex (z.re, z.im) := fun z w h ↦ by
  have h' := congrArg ofLex h
  simp only [ofLex_toLex, Prod.mk.injEq] at h'
  exact Complex.ext h'.1 h'.2

/-- A tuple in the lexicographic chamber has distinct entries. -/
theorem injective_of_mem_lexChamber {z : Fin n → ℂ} (hz : z ∈ lexChamber n) :
    Function.Injective z :=
  fun _ _ h ↦ hz.injective (congrArg (fun w : ℂ ↦ toLex (w.re, w.im)) h)

/-- Two tuples in the lexicographic chamber that are the roots of the same polynomial, with
multiplicity, are equal. -/
theorem eq_of_mem_lexChamber_of_prod_eq {z w : Fin n → ℂ} (hz : z ∈ lexChamber n)
    (hw : w ∈ lexChamber n) (h : ∏ i, (X - C (z i)) = ∏ i, (X - C (w i))) : z = w := by
  have hroots (v : Fin n → ℂ) : (∏ i, (X - C (v i))).roots = Finset.univ.val.map v := by
    simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
      roots_multiset_prod_X_sub_C (Finset.univ.val.map v)
  have hmap : Finset.univ.val.map z = Finset.univ.val.map w := by
    rw [← hroots, ← hroots, h]
  have hrange : Set.range z = Set.range w := by
    ext x
    have hx := congrArg (x ∈ ·) hmap
    simpa [Multiset.mem_map] using hx
  have hkey := (StrictMono.range_inj_of_wellFoundedLT hz hw).1 (by
    rw [Set.range_comp' (fun v : ℂ ↦ toLex (v.re, v.im)) z,
      Set.range_comp' (fun v : ℂ ↦ toLex (v.re, v.im)) w, hrange])
  funext i
  exact toLex_re_im_injective (congrFun hkey i)

/-- Every tuple of distinct complex numbers has a reordering in the lexicographic chamber. -/
theorem exists_comp_perm_mem_lexChamber {z : Fin n → ℂ} (hz : Function.Injective z) :
    ∃ σ : Equiv.Perm (Fin n), z ∘ σ ∈ lexChamber n := by
  let k : Fin n → ℝ ×ₗ ℝ := fun i ↦ toLex ((z i).re, (z i).im)
  refine ⟨Tuple.sort k, (Tuple.monotone_sort k).strictMono_of_injective ?_⟩
  exact (toLex_re_im_injective.comp hz).comp (Tuple.sort k).injective

/-- The lexicographic chamber is measurable. -/
theorem measurableSet_lexChamber : MeasurableSet (lexChamber n) := by
  have h : lexChamber n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
      ({z | (z i).re < (z j).re} ∪ ({z | (z i).re = (z j).re} ∩ {z | (z i).im < (z j).im})) := by
    ext z
    simp only [mem_lexChamber_iff, StrictMono, Prod.Lex.toLex_lt_toLex, mem_iInter, mem_union,
      mem_inter_iff, mem_ofPred_eq]
  rw [h]
  refine .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ ?_
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).union
    ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop)))

/-- Tuples with strictly increasing real parts form an open subset of the lexicographic chamber. -/
private theorem isOpen_strictMono_re :
    IsOpen {z : Fin n → ℂ | StrictMono fun i ↦ (z i).re} := by
  have h : {z : Fin n → ℂ | StrictMono fun i ↦ (z i).re} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {z | (z i).re < (z j).re} := by
    ext z
    simp [StrictMono]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)

private theorem strictMono_re_subset_lexChamber :
    {z : Fin n → ℂ | StrictMono fun i ↦ (z i).re} ⊆ lexChamber n := fun _ hz _ _ hij ↦
  Prod.Lex.toLex_lt_toLex.2 (Or.inl (hz hij))

/-- Almost every tuple of complex numbers has distinct entries. -/
private theorem ae_injective_volume : ∀ᵐ z : Fin n → ℂ, Function.Injective z := by
  let F : (Fin n → ℂ) →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    ((Matrix.diagonalLinearMap (Fin n) ℂ ℂ).restrictScalars ℝ).toAffineMap
  have hF (z : Fin n → ℂ) : F z = diagonal z := rfl
  have h₀ : (F fun i ↦ (i : ℂ)).discr ≠ 0 := by
    rw [hF, Matrix.discr_diagonal_ne_zero_iff]
    intro i j hij
    exact Fin.ext (by simpa using hij)
  filter_upwards [Measure.ae_discr_ne_zero volume Measure.AbsolutelyContinuous.rfl F h₀] with z hz
  rwa [hF, Matrix.discr_diagonal_ne_zero_iff] at hz

/-- **Symmetrization over the lexicographic chamber.** The integral over `ℂ ^ n` of a measurable
function invariant under permutations of the coordinates is `n!` times its integral over the
lexicographic chamber. -/
theorem lintegral_eq_factorial_mul_setLIntegral_lexChamber {φ : (Fin n → ℂ) → ℝ≥0∞}
    (hφ : Measurable φ) (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), φ (z ∘ σ) = φ z) :
    ∫⁻ z, φ z = n.factorial * ∫⁻ z in lexChamber n, φ z := by
  let E (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℂ) := (· ∘ σ) ⁻¹' lexChamber n
  have hperm (σ : Equiv.Perm (Fin n)) :
      MeasurePreserving (fun z : Fin n → ℂ ↦ z ∘ σ) volume volume := by
    simpa only [volume_pi] using MeasurableEquiv.coe_arrowCongr'_symm_refl (β := ℂ) σ ▸
      measurePreserving_arrowCongr' (fun _ ↦ (volume : Measure ℂ)) (fun _ ↦ volume) σ.symm
        (.refl ℂ) fun _ ↦ .id volume
  have hE (σ : Equiv.Perm (Fin n)) : MeasurableSet (E σ) :=
    measurableSet_lexChamber.preimage (hperm σ).measurable
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro σ τ hστ
    refine Set.disjoint_left.2 fun z hzσ hzτ ↦ hστ ?_
    have hzinj : Function.Injective z := by
      have := injective_of_mem_lexChamber hzσ
      exact fun a b h ↦ σ.symm.injective (this (by simpa using h))
    have heq : z ∘ σ = z ∘ τ := eq_of_mem_lexChamber_of_prod_eq hzσ hzτ
      ((Fintype.prod_equiv σ (fun i ↦ X - C (z (σ i))) (fun i ↦ X - C (z i)) fun _ ↦ rfl).trans
        (Fintype.prod_equiv τ (fun i ↦ X - C (z (τ i))) (fun i ↦ X - C (z i)) fun _ ↦ rfl).symm)
    exact Equiv.ext fun i ↦ hzinj (congrFun heq i)
  have hcover : ∀ᵐ z : Fin n → ℂ, z ∈ ⋃ σ, E σ := by
    filter_upwards [ae_injective_volume] with z hz
    exact mem_iUnion.2 (exists_comp_perm_mem_lexChamber hz)
  have hU : (⋃ σ, E σ) =ᵐ[volume] (univ : Set (Fin n → ℂ)) := ae_eq_univ.2 (mem_ae_iff.1 hcover)
  rw [← setLIntegral_univ, ← setLIntegral_congr hU, lintegral_iUnion hE hdisj, tsum_fintype]
  have hσ (σ : Equiv.Perm (Fin n)) : ∫⁻ z in E σ, φ z = ∫⁻ z in lexChamber n, φ z := by
    simpa only [hsymm] using (hperm σ).setLIntegral_comp_preimage measurableSet_lexChamber hφ
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-! ### Schur patches -/

local notation "conj" => Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)

/-- The triangular matrix with upper triangular entries `a`. -/
local notation "tri" a => schurMatrixEquiv (a, (0 : FinStrictUpper n → ℂ))

/-- The diagonal entries of upper triangular coordinates. -/
private def dg (a : Upper) : Fin n → ℂ := fun i ↦ a ⟨(i, i), le_rfl⟩

private theorem dg_apply (a : Upper) (i : Fin n) : dg a i = a ⟨(i, i), le_rfl⟩ := (rfl)

private theorem continuous_dg : Continuous (dg (n := n)) :=
  continuous_pi fun _ ↦ continuous_apply _

private theorem star_mul_conj_mul (V : Frames) (M : Mat) :
    star (V : Mat) * conj V M * V = M := by
  rw [Unitary.conjStarAlgAut_apply, ← mul_assoc, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
    mul_assoc, Unitary.coe_star_mul_self, mul_one]

private theorem isUpperTriangular_tri (a : Upper) : (tri a).IsUpperTriangular :=
  (isUpperTriangular_schurMatrixEquiv_iff (a, 0)).2 rfl

private theorem diag_tri (a : Upper) : (tri a).diag = dg a := by
  funext i
  exact schurMatrixEquiv_apply_of_le _ le_rfl

private theorem tri_symm_fst {B : Mat} (hB : B.IsUpperTriangular) :
    (tri (schurMatrixEquiv.symm B).1) = B := by
  have h2 : (schurMatrixEquiv.symm B).2 = 0 :=
    (isUpperTriangular_schurMatrixEquiv_iff (schurMatrixEquiv.symm B)).1 (by simpa using hB)
  have hx : ((schurMatrixEquiv.symm B).1, (0 : FinStrictUpper n → ℂ)) = schurMatrixEquiv.symm B :=
    Prod.ext rfl h2.symm
  rw [hx, LinearEquiv.apply_symm_apply]

private theorem charpoly_conj_tri (V : Frames) (a : Upper) :
    (conj V (tri a)).charpoly = ∏ i, (X - C (dg a i)) := by
  simpa only [schurMatrix_zero, dg_apply] using charpoly_schurMatrix V (a, 0)

private theorem schurMatrix_one_apply (x : SchurCoordinates (Fin n) ℂ) :
    schurMatrix 1 x = conj (schurFrame x.2) (tri x.1) := by
  rw [schurMatrix_apply, one_mul]

/-- Two unitary conjugates of triangular matrices with the same distinct diagonal coincide only
when the unitaries differ by the diagonal torus. -/
private theorem inv_mul_mem_unitaryTorus_of_conj_tri_eq {V W : Frames} {a a' : Upper}
    (h : conj V (tri a) = conj W (tri a')) (hd : dg a = dg a')
    (hinj : Function.Injective (dg a)) : V⁻¹ * W ∈ unitaryTorus (Fin n) := by
  have hV : star (V : Mat) * conj V (tri a) * V = tri a := star_mul_conj_mul V _
  have hW : star (W : Mat) * conj V (tri a) * W = tri a' := by
    rw [h]
    exact star_mul_conj_mul W _
  refine (conj V (tri a)).inv_mul_mem_unitaryTorus_of_isUpperTriangular
    (by rw [hV]; exact isUpperTriangular_tri a) (by rw [hW]; exact isUpperTriangular_tri a') ?_ ?_
  · rw [hV, hW, diag_tri, diag_tri, hd]
  · rw [hV, diag_tri]
    exact hinj

/-- Conjugating a triangular matrix by the diagonal torus gives a triangular matrix with the same
diagonal. -/
private theorem exists_conj_tri_of_mem_unitaryTorus {D : Frames} (hD : D ∈ unitaryTorus (Fin n))
    (a : Upper) : ∃ a' : Upper, conj D (tri a) = (tri a') ∧ dg a' = dg a := by
  have h := isUpperTriangular_diag_of_inv_mul_mem_unitaryTorus (tri a) (U := 1) (V := D⁻¹)
    (by simp) (by simpa using inv_mem hD)
  have hc : star ((D⁻¹ : Frames) : Mat) * (tri a) * ((D⁻¹ : Frames) : Mat) = conj D (tri a) := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star, star_star, Unitary.conjStarAlgAut_apply]
  rw [hc] at h
  refine ⟨(schurMatrixEquiv.symm (conj D (tri a))).1, (tri_symm_fst h.1).symm, funext fun i ↦ ?_⟩
  have hi := congrFun h.2 i
  simp only [diag_apply, Submonoid.coe_one, star_one, one_mul, mul_one] at hi
  simp only [dg_apply, schurMatrixEquiv_symm_fst, hi]
  exact congrFun (diag_tri a) i

private theorem conj_diagonal_of_mem_unitaryTorus {D : Frames} (hD : D ∈ unitaryTorus (Fin n))
    (d : Fin n → ℂ) : conj D (diagonal d) = diagonal d := by
  have hDdiag : (D : Mat).IsDiag := mem_unitaryTorus_iff.1 hD
  have hcomm : (D : Mat) * diagonal d = diagonal d * D := by
    rw [← hDdiag.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [Unitary.conjStarAlgAut_apply, hcomm, mul_assoc, ← Unitary.coe_star,
    Unitary.coe_mul_star_self, mul_one]

/-- The patch over the lexicographic chamber: the Schur matrices at the identity frame whose
diagonal coordinates lie in the chamber and whose angles lie in `B`. -/
private def schurPatch (B : Set Angles) : Set Mat :=
  schurMatrix 1 '' ({a : Upper | dg a ∈ lexChamber n} ×ˢ B)

/-- A unitary conjugate of a lexicographically ordered triangular matrix lies in the patch exactly
when its frame lies in the torus coset of a frame of the patch. -/
private theorem conj_tri_mem_schurPatch_iff {a : Upper} (ha : dg a ∈ lexChamber n)
    {B : Set Angles} (U : Frames) :
    conj U (tri a) ∈ schurPatch B ↔ ∃ b ∈ B, (schurFrame b)⁻¹ * U ∈ unitaryTorus (Fin n) := by
  constructor
  · rintro ⟨⟨a', b⟩, ⟨ha', hb⟩, h⟩
    rw [schurMatrix_one_apply] at h
    have hd : dg a' = dg a := eq_of_mem_lexChamber_of_prod_eq ha' ha (by
      rw [← charpoly_conj_tri (schurFrame b) a', ← charpoly_conj_tri U a]
      exact congrArg Matrix.charpoly h)
    exact ⟨b, hb, inv_mul_mem_unitaryTorus_of_conj_tri_eq h hd (injective_of_mem_lexChamber ha')⟩
  · rintro ⟨b, hb, hD⟩
    obtain ⟨a', h, hd⟩ := exists_conj_tri_of_mem_unitaryTorus hD a
    refine ⟨(a', b), ⟨by simpa only [mem_ofPred_eq, hd] using ha, hb⟩, ?_⟩
    rw [schurMatrix_one_apply, ← h, ← Unitary.conjStarAlgAut_mul_apply, mul_inv_cancel_left]

/-- The diagonal coordinates of `diag(0, 1, …, n - 1)`. -/
private def baseUpper : Upper := (schurMatrixEquiv.symm (diagonal fun i : Fin n ↦ (i : ℂ))).1

private theorem tri_baseUpper : (tri (baseUpper (n := n))) = diagonal fun i : Fin n ↦ (i : ℂ) :=
  tri_symm_fst fun _ _ hij ↦ diagonal_apply_ne _ hij.ne'


private theorem dg_baseUpper : dg (baseUpper (n := n)) = fun i : Fin n ↦ (i : ℂ) := by
  funext i
  simp [baseUpper, dg_apply]

private theorem strictMono_re_dg_baseUpper :
    StrictMono fun i ↦ (dg (baseUpper (n := n)) i).re := by
  intro i j hij
  simpa [dg_baseUpper] using hij

/-- Around the base diagonal, a small ball of angles gives a patch on which the Schur matrix is
injective, whose image contains a neighbourhood of `diag(0, 1, …, n - 1)`. -/
private theorem exists_schurPatch_ball :
    ∃ r > 0, InjOn (schurMatrix 1) ({a : Upper | dg a ∈ lexChamber n} ×ˢ
        Metric.ball (0 : Angles) r) ∧
      (diagonal fun i : Fin n ↦ (i : ℂ)) ∈ interior (schurPatch (Metric.ball (0 : Angles) r)) := by
  have hinj₀ : Function.Injective (dg (baseUpper (n := n))) :=
    strictMono_re_dg_baseUpper.injective.of_comp
  obtain ⟨e, he, hsource, -⟩ := exists_schurMatrix_openPartialHomeomorph (1 : Frames)
    (baseUpper, 0) hinj₀ (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds hsource)
  rw [← ball_prod_same] at hball
  refine ⟨δ, hδ, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ h
    simp only [schurMatrix_one_apply] at h
    have hd : dg a = dg a' := eq_of_mem_lexChamber_of_prod_eq ha ha' (by
      rw [← charpoly_conj_tri (schurFrame b) a, ← charpoly_conj_tri (schurFrame b') a']
      exact congrArg Matrix.charpoly h)
    have hD := inv_mul_mem_unitaryTorus_of_conj_tri_eq h hd (injective_of_mem_lexChamber ha)
    -- The torus commutes with the base diagonal, so the base Schur matrices agree.
    have hbase : schurMatrix 1 (baseUpper, b) = schurMatrix 1 (baseUpper, b') := by
      have hb' : schurFrame b' = schurFrame b * ((schurFrame b)⁻¹ * schurFrame b') := by
        rw [mul_inv_cancel_left]
      rw [schurMatrix_one_apply, schurMatrix_one_apply, hb', Unitary.conjStarAlgAut_mul_apply,
        tri_baseUpper, conj_diagonal_of_mem_unitaryTorus hD]
    have hbb : b = b' := by
      have hmem (c : Angles) (hc : c ∈ Metric.ball (0 : Angles) δ) :
          ((baseUpper, c) : SchurCoordinates (Fin n) ℂ) ∈ e.source :=
        hball ⟨Metric.mem_ball_self hδ, hc⟩
      have h' := e.injOn (hmem b hb) (hmem b' hb') (by rw [he]; exact hbase)
      exact congrArg Prod.snd h'
    subst hbb
    have htri : (tri a) = tri a' := (conj (schurFrame b)).injective h
    have h2 : a = a' := congrArg Prod.fst (schurMatrixEquiv.injective htri)
    rw [h2]
  · let O : Set (SchurCoordinates (Fin n) ℂ) :=
      (Metric.ball baseUpper δ ∩ {a : Upper | StrictMono fun i ↦ (dg a i).re}) ×ˢ
        Metric.ball (0 : Angles) δ
    have hOopen : IsOpen O := (Metric.isOpen_ball.inter
      (isOpen_strictMono_re.preimage continuous_dg)).prod Metric.isOpen_ball
    have hOsub : O ⊆ e.source := fun x hx ↦ hball ⟨hx.1.1, hx.2⟩
    have hcenter : (baseUpper, 0) ∈ O :=
      ⟨⟨Metric.mem_ball_self hδ, strictMono_re_dg_baseUpper⟩, Metric.mem_ball_self hδ⟩
    have he₀ : e (baseUpper, 0) = diagonal fun i : Fin n ↦ (i : ℂ) := by
      rw [he, schurMatrix_one_apply, schurFrame_zero, map_one, tri_baseUpper]
      rfl
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset
      ((e.isOpen_image_of_subset_source hOopen hOsub).mem_nhds
        (he₀ ▸ mem_image_of_mem e hcenter)) ?_)
    rw [he]
    exact image_mono (prod_mono (fun a ha ↦ strictMono_re_subset_lexChamber ha.2) subset_rfl)

/-! ### Integration over the patch -/

private theorem continuous_conj_apply (A : Mat) : Continuous fun U : Frames ↦ conj U A := by
  simp only [Unitary.conjStarAlgAut_apply]
  fun_prop

private theorem measurable_conj : Measurable fun p : Mat × Frames ↦ conj p.2 p.1 := by
  have h : Continuous fun p : Mat × Frames ↦ (p.2 : Mat) * p.1 * star (p.2 : Mat) := by fun_prop
  simpa only [Unitary.conjStarAlgAut_apply] using h.measurable

/-- Lebesgue-almost every complex matrix has nonzero discriminant. -/
private theorem ae_discr_ne_zero_volume : ∀ᵐ A : Mat, A.discr ≠ 0 := by
  let F : SchurCoordinates (Fin n) ℂ →ᵃ[ℝ] Mat :=
    ((schurMatrixEquiv (ι := Fin n) (R := ℂ)).toLinearMap.restrictScalars ℝ).toAffineMap
  have hF (x : SchurCoordinates (Fin n) ℂ) : F x = schurMatrixEquiv x := rfl
  have h₀ : (F (baseUpper, 0)).discr ≠ 0 := by
    rw [hF, tri_baseUpper, Matrix.discr_diagonal_ne_zero_iff]
    intro i j hij
    exact Fin.ext (by simpa using hij)
  have h := Measure.ae_discr_ne_zero volume Measure.AbsolutelyContinuous.rfl F h₀
  let em := schurMatrixMeasurableEquiv (ι := Fin n) (R := ℂ)
  have hem := measurePreserving_schurMatrixMeasurableEquiv (ι := Fin n) (R := ℂ)
  filter_upwards [(hem.symm em).quasiMeasurePreserving.ae h] with A hA
  rwa [hF, ← schurMatrixMeasurableEquiv_apply, MeasurableEquiv.apply_symm_apply] at hA

/-- A matrix with nonzero discriminant is a unitary conjugate of a triangular matrix whose
diagonal lies in the lexicographic chamber. -/
private theorem exists_conj_tri_of_discr_ne_zero {A : Mat} (hA : A.discr ≠ 0) :
    ∃ (V : Frames) (a : Upper), dg a ∈ lexChamber n ∧ A = conj V (tri a) := by
  obtain ⟨U, hU⟩ := A.exists_unitary_isUpperTriangular
  let t := (star (U : Mat) * A * (U : Mat)).diag
  have hchar : A.charpoly = ∏ i, (X - C (t i)) := by
    rw [← charpoly_unitary_conj A U, charpoly_of_isUpperTriangular _ hU]
    rfl
  have ht : Function.Injective t := by
    have hsep := Matrix.discr_ne_zero_iff.1 hA
    rw [hchar] at hsep
    exact hsep.injective_of_prod_X_sub_C
  obtain ⟨σ, hσ⟩ := exists_comp_perm_mem_lexChamber ht
  obtain ⟨V, hV, hVd⟩ := (A.exists_unitary_isUpperTriangular_diag_iff (t ∘ σ)).2 (by
    rw [hchar]
    exact (Fintype.prod_equiv σ (fun i ↦ X - C (t (σ i))) (fun i ↦ X - C (t i))
      fun _ ↦ rfl).symm)
  refine ⟨V, (schurMatrixEquiv.symm (star (V : Mat) * A * (V : Mat))).1, ?_, ?_⟩
  · have hdg : dg (schurMatrixEquiv.symm (star (V : Mat) * A * (V : Mat))).1 = t ∘ σ := by
      funext i
      simp only [dg_apply, schurMatrixEquiv_symm_fst]
      exact congrFun hVd i
    rw [hdg]
    exact hσ
  · have h1 : (V : Mat) * star (V : Mat) = 1 := Unitary.mul_star_self_of_mem V.property
    rw [tri_symm_fst hV, Unitary.conjStarAlgAut_apply]
    simp only [← mul_assoc, h1, one_mul]
    rw [mul_assoc, h1, mul_one]

/-- **Haar averaging.** If almost every matrix sees a patch along the same proportion `q` of its
unitary conjugates, the integral of an invariant test over the patch is `q` times its full
integral. -/
private theorem setLIntegral_eq_mul_lintegral {P : Set Mat} (hP : MeasurableSet P) {q : ℝ≥0∞}
    (hq : ∀ᵐ A : Mat, haarProb Frames {U | conj U A ∈ P} = q) {g : Mat → ℝ≥0∞}
    (hg : Measurable g) (hinv : ∀ (U : Frames) (A : Mat), g (conj U A) = g A) :
    ∫⁻ A in P, g A = q * ∫⁻ A, g A := by
  rw [← lintegral_indicator hP, lintegral_eq_lintegral_lintegral_of_measurePreserving
    (ν := haarProb Frames) measurable_conj.aemeasurable
    (.of_forall measurePreserving_conjStarAlgAut_volume)
    (hg.indicator hP).aemeasurable, ← lintegral_const_mul _ hg]
  refine lintegral_congr_ae (hq.mono fun A hA ↦ ?_)
  dsimp only
  have hpre : MeasurableSet {U : Frames | conj U A ∈ P} :=
    hP.preimage (continuous_conj_apply A).measurable
  have heq : (fun U : Frames ↦ P.indicator g (conj U A)) =
      {U : Frames | conj U A ∈ P}.indicator fun _ ↦ g A := by
    funext U
    by_cases h : conj U A ∈ P
    · rw [indicator_of_mem h, indicator_of_mem (by exact h : U ∈ {U | conj U A ∈ P}), hinv]
    · rw [indicator_of_notMem h, indicator_of_notMem (by exact h : U ∉ {U | conj U A ∈ P})]
  rw [heq, lintegral_indicator_const hpre, hA, mul_comm]

/-- **Local Schur change of variables.** On an injective patch, Lebesgue measure on the matrices
is the product of the angular Jacobian on the angles and the squared Vandermonde on the
triangular coordinates; an invariant test only sees the triangular coordinates. -/
private theorem setLIntegral_schurPatch {B : Set Angles} (hB : MeasurableSet B)
    (hinj : InjOn (schurMatrix 1) ({a : Upper | dg a ∈ lexChamber n} ×ˢ B)) {g : Mat → ℝ≥0∞}
    (hg : Measurable g) (hinv : ∀ (U : Frames) (A : Mat), g (conj U A) = g A) :
    ∫⁻ A in schurPatch B, g A =
      (∫⁻ b in B, ENNReal.ofReal |(schurAngularFDeriv b).det|) *
        ∫⁻ a in {a : Upper | dg a ∈ lexChamber n},
          ENNReal.ofReal (∏ ij : FinStrictUpper n, ‖a ⟨(ij.val.1, ij.val.1), le_rfl⟩ -
            a ⟨(ij.val.2, ij.val.2), le_rfl⟩‖ ^ 2) * g (tri a) := by
  let S : Set Upper := {a | dg a ∈ lexChamber n}
  have hS : MeasurableSet S := measurableSet_lexChamber.preimage continuous_dg.measurable
  let sc := schurCoordinates (n := n) (1 : Frames)
  let em := schurMatrixMeasurableEquiv (ι := Fin n) (R := ℂ)
  have hem := measurePreserving_schurMatrixMeasurableEquiv (ι := Fin n) (R := ℂ)
  have hsc (x : SchurCoordinates (Fin n) ℂ) : em (sc x) = schurMatrix 1 x := by
    rw [schurMatrixMeasurableEquiv_apply, schurMatrixEquiv_schurCoordinates]
  have hpatch : em ⁻¹' schurPatch B = sc '' (S ×ˢ B) := by
    have : schurPatch B = em '' (sc '' (S ×ˢ B)) := by
      rw [image_image]
      exact image_congr fun x _ ↦ (hsc x).symm
    rw [this, em.injective.preimage_image]
  have hinj' : InjOn sc (S ×ˢ B) := fun x hx y hy h ↦ hinj hx hy (by rw [← hsc, ← hsc, h])
  have hderiv (x : SchurCoordinates (Fin n) ℂ) (_ : x ∈ S ×ˢ B) :
      HasFDerivWithinAt sc (fderiv ℝ sc x) (S ×ˢ B) x :=
    ((contDiff_schurCoordinates (1 : Frames) (k := 1)).differentiable one_ne_zero x).hasFDerivAt
      |>.hasFDerivWithinAt
  let w (a : Upper) : ℝ := ∏ ij : FinStrictUpper n, ‖a ⟨(ij.val.1, ij.val.1), le_rfl⟩ -
    a ⟨(ij.val.2, ij.val.2), le_rfl⟩‖ ^ 2
  have hw (a : Upper) : 0 ≤ w a := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  let F (a : Upper) : ℝ≥0∞ := ENNReal.ofReal (w a) * g (tri a)
  let G (b : Angles) : ℝ≥0∞ := ENNReal.ofReal |(schurAngularFDeriv b).det|
  have htri : Measurable fun a : Upper ↦ tri a := by
    have h := em.measurable.comp (measurable_id.prodMk
      (measurable_const : Measurable fun _ : Upper ↦ (0 : FinStrictUpper n → ℂ)))
    simpa only [Function.comp_def, em, schurMatrixMeasurableEquiv_apply, id_eq] using h
  have hF : Measurable F :=
    ((by fun_prop : Continuous w).measurable.ennreal_ofReal).mul (hg.comp htri)
  have hG : Measurable G :=
    (continuous_det_schurAngularFDeriv (𝕜 := ℂ)).abs.measurable.ennreal_ofReal
  rw [← hem.setLIntegral_comp_preimage_emb em.measurableEmbedding, hpatch,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul₀ volume (hS.prod hB).nullMeasurableSet hderiv
      hinj']
  have hint : ∀ x ∈ S ×ˢ B,
      ENNReal.ofReal |(fderiv ℝ sc x).det| * g (em (sc x)) = F x.1 * G x.2 := by
    rintro ⟨a, b⟩ -
    rw [hsc, schurMatrix_one_apply, hinv, det_fderiv_schurCoordinates, abs_mul,
      abs_of_nonneg (hw a), ENNReal.ofReal_mul (abs_nonneg _)]
    dsimp only [F, G, w]
    ring
  rw [setLIntegral_congr_fun (hS.prod hB) hint, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hF.aemeasurable hG.aemeasurable, mul_comm]

/-- The angular Jacobian has positive finite integral over every ball around zero. -/
private theorem setLIntegral_abs_det_schurAngularFDeriv_mem_Ioo {r : ℝ} (hr : 0 < r) :
    (∫⁻ b in Metric.ball (0 : Angles) r, ENNReal.ofReal |(schurAngularFDeriv b).det|) ∈
      Ioo 0 ⊤ := by
  let j : Angles → ℝ := fun b ↦ |(schurAngularFDeriv b).det|
  have hj : Continuous j := (continuous_det_schurAngularFDeriv (𝕜 := ℂ)).abs
  have hj₀ : 0 < j 0 := by simp [j]
  let s := Metric.ball (0 : Angles) r ∩ {b | 0 < j b}
  have hs : IsOpen s := Metric.isOpen_ball.inter (isOpen_lt continuous_const hj)
  have hspos : 0 < volume s := hs.measure_pos volume ⟨0, Metric.mem_ball_self hr, hj₀⟩
  refine ⟨?_, ?_⟩
  · rw [setLIntegral_pos_iff hj.measurable.ennreal_ofReal]
    exact hspos.trans_le (measure_mono fun b hb ↦ ⟨(ENNReal.ofReal_pos.mpr hb.2).ne', hb.1⟩)
  · have hi : IntegrableOn j (Metric.ball 0 r) volume :=
      (hj.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Angles) r)).mono_set
        Metric.ball_subset_closedBall
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).mp
      hi.hasFiniteIntegral

/-- **Schur integration.** There is a positive finite constant `c` such that for every measurable
test `g` on complex `n × n` matrices that is invariant under unitary conjugation,
`∫ g = c ∫ ∏_{i<j} |aᵢᵢ - aⱼⱼ|² g(T(a)) da`, the integral running over the upper triangular
matrices `T(a)` with entries `a` whose diagonal is strictly increasing for the lexicographic order
of `(Re z, Im z)`, with Lebesgue measure on the upper triangular entries. -/
theorem exists_lintegral_eq_lintegral_schurTriangular :
    ∃ c : ℝ≥0∞, c ∈ Ioo 0 ⊤ ∧ ∀ g : Mat → ℝ≥0∞, Measurable g →
      (∀ (U : Frames) (A : Mat), g (Unitary.conjStarAlgAut ℂ Mat U A) = g A) →
      ∫⁻ A, g A = c * ∫⁻ a in {a : Upper | (fun i ↦ a ⟨(i, i), le_rfl⟩) ∈ lexChamber n},
        ENNReal.ofReal (∏ ij : FinStrictUpper n, ‖a ⟨(ij.val.1, ij.val.1), le_rfl⟩ -
          a ⟨(ij.val.2, ij.val.2), le_rfl⟩‖ ^ 2) *
          g (schurMatrixEquiv (a, (0 : FinStrictUpper n → ℂ))) := by
  obtain ⟨r, hr, hinj, hint⟩ := exists_schurPatch_ball (n := n)
  let B := Metric.ball (0 : Angles) r
  have hS : MeasurableSet {a : Upper | dg a ∈ lexChamber n} :=
    measurableSet_lexChamber.preimage continuous_dg.measurable
  have hcont : Continuous (schurMatrix (1 : Frames)) := by
    have h := (schurMatrixCLE (𝕜 := ℝ) (ι := Fin n) (R := ℂ)).continuous.comp
      (contDiff_schurCoordinates (1 : Frames) (k := 0)).continuous
    simpa only [Function.comp_def, schurMatrixCLE_apply, schurMatrixEquiv_schurCoordinates] using h
  have hP : MeasurableSet (schurPatch B) := (hS.prod Metric.isOpen_ball.measurableSet)
    |>.image_of_continuousOn_injOn hcont.continuousOn hinj
  -- The frames of the patch: those in the torus cosets of the frames over `B`.
  let R : Set Frames := {W | ∃ b ∈ B, (schurFrame b)⁻¹ * W ∈ unitaryTorus (Fin n)}
  have hbase : dg (baseUpper (n := n)) ∈ lexChamber n :=
    strictMono_re_subset_lexChamber strictMono_re_dg_baseUpper
  have hR : {U : Frames | conj U (diagonal fun i : Fin n ↦ (i : ℂ)) ∈ schurPatch B} = R := by
    ext U
    rw [mem_ofPred_eq, ← tri_baseUpper]
    exact conj_tri_mem_schurPatch_iff hbase U
  have hq : 0 < haarProb Frames R := by
    rw [← hR]
    refine Measure.measure_pos_of_nonempty_interior _ ⟨1, mem_interior_iff_mem_nhds.2 ?_⟩
    refine (continuous_conj_apply _).continuousAt.preimage_mem_nhds ?_
    simpa only [map_one, StarAlgEquiv.one_apply] using mem_interior_iff_mem_nhds.1 hint
  have hqfin : haarProb Frames R ≠ ⊤ := measure_ne_top _ _
  have hfrac : ∀ᵐ A : Mat, haarProb Frames {U | conj U A ∈ schurPatch B} = haarProb Frames R := by
    filter_upwards [ae_discr_ne_zero_volume] with A hA
    obtain ⟨V, a, ha, rfl⟩ := exists_conj_tri_of_discr_ne_zero hA
    have hset : {U : Frames | conj U (conj V (tri a)) ∈ schurPatch B} =
        (fun U ↦ U * V) ⁻¹' R := by
      ext U
      rw [mem_ofPred_eq, ← Unitary.conjStarAlgAut_mul_apply, conj_tri_mem_schurPatch_iff ha]
      rfl
    rw [hset, measure_preimage_mul_right]
  obtain ⟨hk₀, hk⟩ := setLIntegral_abs_det_schurAngularFDeriv_mem_Ioo (n := n) hr
  refine ⟨(haarProb Frames R)⁻¹ * ∫⁻ b in B, ENNReal.ofReal |(schurAngularFDeriv b).det|,
    ⟨ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hqfin) hk₀.ne',
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hq) hk⟩, fun g hg hinv ↦ ?_⟩
  have h := (setLIntegral_eq_mul_lintegral hP hfrac hg hinv).symm.trans
    (setLIntegral_schurPatch Metric.isOpen_ball.measurableSet hinj hg hinv)
  apply (ENNReal.mul_right_inj hq.ne' hqfin).mp
  rw [h, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hq.ne' hqfin, one_mul]
  rfl

end TauCeti
