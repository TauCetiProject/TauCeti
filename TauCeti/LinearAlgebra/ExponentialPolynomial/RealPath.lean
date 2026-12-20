/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ExponentialPolynomial.Characters
public import TauCeti.LinearAlgebra.ExponentialPolynomial.MatrixFamily
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates

/-!
# Real paths in algebraic matrix groups

Real character paths give real matrices. A polynomial relation on all
natural powers extends to the entire family, so each such path stays
in every algebraic subgroup containing the matrix.
-/

public section

open TauCeti
open Matrix Set MvPolynomial Multiplicative
open scoped ComplexConjugate

namespace TauCeti.ExponentialPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {g : GeneralLinearGroup ι ℝ} {F : Point →* Matrix ι ι ℂ}
  (hf : IsRegularMatrixFamily F) (hg : F generator = Complex.ofRealHom.mapMatrix g.val)

/-- Two invertible real matrices are equal if their complexifications are equal. -/
theorem eq_of_complexify_eq {x y : GeneralLinearGroup ι ℝ}
    (h : Complex.ofRealHom.mapMatrix x.val = Complex.ofRealHom.mapMatrix y.val) : x = y := by
  have hinj : Function.Injective (Complex.ofRealHom.mapMatrix (m := ι)) :=
    Matrix.map_injective Complex.ofReal_injective
  exact Units.ext (hinj h)

/-- An invertible real matrix maps to the unit from a matrix family precisely when
its complexification is the corresponding value of the family. -/
theorem map_ofReal_eq_toHomUnits_iff {x : GeneralLinearGroup ι ℝ} {z : Point} :
    GeneralLinearGroup.map Complex.ofRealHom x = F.toHomUnits z ↔
      Complex.ofRealHom.mapMatrix x.val = F z := by
  rw [Units.ext_iff, GeneralLinearGroup.val_map_apply, MonoidHom.coe_toHomUnits,
    RingHom.mapMatrix_apply]

include hg in
/-- A matrix family that represents the generator also represents each natural power. -/
theorem map_generator_pow (n : ℕ) :
    F (generator ^ n) = Complex.ofRealHom.mapMatrix (g ^ n).val := by
  rw [map_pow F generator, hg, Units.val_pow_eq_pow_val, map_pow]

include hg in
/-- Each entry on a power of the generator is the corresponding real entry
of the matrix power, viewed as a complex number. -/
theorem map_generator_pow_apply (n : ℕ) (i j : ι) :
    F (generator ^ n) i j = ((g ^ n).val i j : ℂ) := by
  rw [map_generator_pow hg, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]

include hf hg in
/-- A real one-parameter family of characters with continuous regular
coordinates gives a continuous one-parameter family of real units. -/
theorem exists_real_path {p : ℝ → Point} (hp : ∀ t, IsRealPoint (p t))
    (hm : ∀ s t, p (s + t) = p s * p t)
    (hc : ∀ f, Regular f → Continuous fun t ↦ f (p t)) :
    ∃ u : Multiplicative ℝ →ₜ* GeneralLinearGroup ι ℝ,
      ∀ t, Complex.ofRealHom.mapMatrix (u (ofAdd t)).val = F (p t) := by
  have h0 : p 0 = 1 :=
    (mul_eq_left (a := p 0) (b := p 0)).mp ((hm 0 0).symm.trans (congrArg p (add_zero _)))
  let A := fun t ↦ (F (p t)).map Complex.re
  have he (t : ℝ) : Complex.ofRealHom.mapMatrix (A t) = F (p t) := by
    refine Matrix.ext fun i j ↦
      ((isRegularMatrixFamily_iff.mp hf) i j).coe_re_eq_of_isRealPoint ?_ (hp t)
    intro n
    rw [map_generator_pow_apply hg, Complex.conj_ofReal]
  have hinj : Function.Injective (Complex.ofRealHom.mapMatrix (m := ι)) :=
    Matrix.map_injective Complex.ofReal_injective
  have hA0 : A 0 = 1 := by
    apply hinj
    rw [he, h0, map_one, map_one]
  have hAm (s t : ℝ) : A (s + t) = A s * A t := by
    apply hinj
    rw [he, hm, map_mul, map_mul, he, he]
  have hAc : Continuous A := continuous_matrix fun i j ↦
    Complex.continuous_re.comp (hc _ ((isRegularMatrixFamily_iff.mp hf) i j))
  let u : ℝ → GeneralLinearGroup ι ℝ := fun t ↦
    ⟨A t, A (-t), by rw [← hAm, add_neg_cancel, hA0], by rw [← hAm, neg_add_cancel, hA0]⟩
  have hu : Continuous u := Units.continuous_iff.mpr ⟨hAc, hAc.comp continuous_neg⟩
  let φ : Multiplicative ℝ →ₜ* GeneralLinearGroup ι ℝ :=
    { toFun := fun t ↦ u t.toAdd
      map_one' := Units.ext hA0
      map_mul' := fun s t ↦ Units.ext (hAm s.toAdd t.toAdd)
      continuous_toFun := hu.comp continuous_toAdd }
  exact ⟨φ, he⟩

open MvPolynomial

private theorem eval_complexify (A : GeneralLinearGroup ι ℝ) :
    eval₂Hom Complex.ofRealHom (Function.uncurry (Complex.ofRealHom.mapMatrix A.val)) =
      Complex.ofRealHom.comp (eval (matrixCoordinates (MonoidHom.id _) A)) := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · rw [eval₂Hom_C, RingHom.comp_apply, eval_C]
  · simp only [eval₂Hom_X', RingHom.comp_apply, eval_X, matrixCoordinates_def,
      MonoidHom.id_apply, Function.uncurry, RingHom.mapMatrix_apply, Matrix.map_apply]

include hf hg in
/-- Any real member of the family belongs to each algebraic set
containing the natural powers of the original matrix. -/
theorem mem_of_isAlgebraicSet_of_mapMatrix_ofReal_eq {T : Set (GeneralLinearGroup ι ℝ)}
    (ht : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _)) T)
    (hp : ∀ n : ℕ, g ^ n ∈ T) {x : GeneralLinearGroup ι ℝ} {z : Point}
    (hx : Complex.ofRealHom.mapMatrix x.val = F z) : x ∈ T := by
  apply isAlgebraicSet_iff.mp ht
  intro p he
  have hz : eval₂Hom Complex.ofRealHom (Function.uncurry (F z)) p = 0 := by
    refine hf.eval₂Hom_eq_zero_of_forall_generator_pow (p := p) (φ := Complex.ofRealHom) ?_ z
    intro n
    rw [map_generator_pow hg, eval_complexify, RingHom.comp_apply, he _ (hp n), map_zero]
  rw [← hx, eval_complexify, RingHom.comp_apply] at hz
  exact Complex.ofReal_eq_zero.mp hz

end TauCeti.ExponentialPolynomial
