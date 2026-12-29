/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Siegel.Basic
import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.ComplexPoints
import TauCeti.Analysis.Matrix.Polar.Symplectic

/-!
# The points of the Siegel datum

The points of the Siegel datum are the complex structures on `ℝ²ᵐ` which preserve the standard
symplectic form `ψ` and for which the form `ψ(x, A y)` is symmetric and positive or negative
definite. The point `h` corresponds to `A = h(i)`, and `h(a + b i) = (a + b A, a² + b²)`.

The proof has two inputs. A symplectic matrix `A` with `Jₘ A` positive definite is conjugate to
`-Jₘ` under `Sp₂ₘ(ℝ)`, by the square root of the positive definite symplectic matrix `A Jₘ`; the
similitude `diag(1, -1)`, of multiplier `-1`, exchanges the positive and the negative definite
case. A homomorphism from the Deligne torus is determined by its effect on real points.

## Main definitions

* `TauCeti.IsDefiniteComplexStructure`: the real matrices `A` preserving `Jₘ` with `Jₘ A` symmetric
  and positive or negative definite.
* `TauCeti.Shimura.PureDatum.siegel.realPointsMulEquiv`: the real points of the group of the Siegel
  datum are the real symplectic similitudes.
* `TauCeti.Shimura.PureDatum.siegel.similitude`: the effect on real points of a homomorphism
  `S → GSp₂ₘ`.
* `TauCeti.Shimura.PureDatum.siegel.complexStructure`: the matrix `h(i)` of a point `h`.
* `TauCeti.Shimura.PureDatum.siegel.pointEquiv`: the points of the Siegel datum are the definite
  complex structures.

## Main results

* `TauCeti.isDefiniteComplexStructure_iff_exists`: the definite complex structures are the
  conjugates of `-Jₘ` under real symplectic similitudes.
* `TauCeti.Shimura.PureDatum.siegel.mem_orbit_X_iff`: a homomorphism `h : S → GSp₂ₘ` belongs to the
  class of the Siegel datum exactly when `h(a + b i) = (a + b A, a² + b²)` for a definite complex
  structure `A`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §6.
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki 389 (1971), §1.
-/

public section

noncomputable section

open CategoryTheory Matrix WithConv TauCeti.DeligneTorus
open scoped TensorProduct

namespace TauCeti

/-! ### Definite complex structures -/

/-- **Definite complex structures**: the real matrices `A` which preserve the standard symplectic
form `Jₘ` and for which `Jₘ A` is symmetric and positive or negative definite. They satisfy
`A ^ 2 = -1` (`TauCeti.IsDefiniteComplexStructure.mul_self`). For the positive sign this is the
matrix form of `TauCeti.SymplecticForm.Compatible`, for the form `(x, y) ↦ xᵀ Jₘ y`. -/
def IsDefiniteComplexStructure {m : ℕ} (A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) : Prop :=
  A * JFin m ℝ * Aᵀ = JFin m ℝ ∧ ((JFin m ℝ * A).PosDef ∨ (-(JFin m ℝ * A)).PosDef)

variable {m : ℕ} {A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ}

/-- The two conditions on a definite complex structure. -/
theorem isDefiniteComplexStructure_iff :
    IsDefiniteComplexStructure A ↔
      A * JFin m ℝ * Aᵀ = JFin m ℝ ∧ ((JFin m ℝ * A).PosDef ∨ (-(JFin m ℝ * A)).PosDef) :=
  (Iff.rfl)

/-- The matrix `-Jₘ` is a definite complex structure. -/
theorem isDefiniteComplexStructure_neg_JFin : IsDefiniteComplexStructure (-JFin m ℝ) := by
  refine ⟨?_, .inl ?_⟩
  · rw [transpose_neg, JFin_transpose, neg_neg, Matrix.mul_assoc, JFin_mul_self, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_one, neg_neg]
  · rw [Matrix.mul_neg, JFin_mul_self, neg_neg]
    exact .one

namespace IsDefiniteComplexStructure

/-- A definite complex structure has square `-1`. -/
theorem mul_self (hA : IsDefiniteComplexStructure A) : A * A = -1 := by
  have hsymm : (JFin m ℝ * A).IsHermitian :=
    hA.2.elim (·.isHermitian) fun h ↦ by simpa using h.isHermitian.neg
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, JFin_transpose,
    Matrix.mul_neg] at hsymm
  refine (isUnit_JFin m ℝ).mul_left_cancel ?_
  rw [← Matrix.mul_assoc, ← hsymm, Matrix.neg_mul, transpose_mul_JFin_mul_self hA.1,
    Matrix.mul_neg, Matrix.mul_one]

end IsDefiniteComplexStructure

/-- Conjugation by a similitude of multiplier `c` changes `Jₘ A` by a congruence and the
factor `c`. -/
private theorem JFin_mul_conj (g : SymplecticSimilitude.pointsSubgroup ℚ m ℝ) :
    JFin m ℝ * (g.val.1.val * A * g.val.1⁻¹.val) =
      (g.val.2 : ℝ) • (g.val.1⁻¹.valᵀ * (JFin m ℝ * A) * g.val.1⁻¹.val) := by
  have h : JFin m ℝ * g.val.1.val = (g.val.2 : ℝ) • (g.val.1⁻¹.valᵀ * JFin m ℝ) := by
    rw [← Matrix.mul_smul, ← (SymplecticSimilitude.mem_pointsSubgroup_iff' _).1 g.property,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ᵀ, ← transpose_mul, Units.mul_inv, transpose_one,
      Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- A similitude conjugates matrices preserving `Jₘ` to matrices preserving `Jₘ`. -/
private theorem conj_mul_JFin_mul_transpose (hA : A * JFin m ℝ * Aᵀ = JFin m ℝ)
    (g : SymplecticSimilitude.pointsSubgroup ℚ m ℝ) :
    g.val.1.val * A * g.val.1⁻¹.val * JFin m ℝ * (g.val.1.val * A * g.val.1⁻¹.val)ᵀ = JFin m ℝ := by
  have hg := (SymplecticSimilitude.mem_pointsSubgroup_iff _).1 g.property
  have hg' := (SymplecticSimilitude.mem_pointsSubgroup_iff _).1 (g⁻¹).property
  calc _ = g.val.1.val * (A * (g.val.1⁻¹.val * JFin m ℝ * g.val.1⁻¹.valᵀ) * Aᵀ) * g.val.1.valᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = (g.val.2⁻¹.val * g.val.2.val) • JFin m ℝ := by
        -- The components of `g⁻¹` are the inverses of the components of `g`.
        rw [show g.val.1⁻¹.val * JFin m ℝ * g.val.1⁻¹.valᵀ = g.val.2⁻¹.val • JFin m ℝ from hg',
          Matrix.mul_smul, Matrix.smul_mul, hA, Matrix.mul_smul, Matrix.smul_mul, hg, smul_smul]
    _ = _ := by rw [Units.inv_mul, one_smul]

/-- **Similitudes conjugate definite complex structures to definite complex structures.** -/
theorem IsDefiniteComplexStructure.conj (hA : IsDefiniteComplexStructure A)
    (g : SymplecticSimilitude.pointsSubgroup ℚ m ℝ) :
    IsDefiniteComplexStructure (g.val.1.val * A * g.val.1⁻¹.val) := by
  refine ⟨conj_mul_JFin_mul_transpose hA.1 g, ?_⟩
  have hinj : Function.Injective g.val.1⁻¹.val.mulVec :=
    mulVec_injective_of_isUnit g.val.1⁻¹.isUnit
  have key {B : Matrix (Fin (m + m)) (Fin (m + m)) ℝ} (hB : B.PosDef) :
      (g.val.1⁻¹.valᵀ * B * g.val.1⁻¹.val).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same hinj
  rw [JFin_mul_conj]
  rcases lt_or_gt_of_ne g.val.2.ne_zero with hc | hc <;> rcases hA.2 with h | h
  · exact .inr (by simpa using (key h).smul (neg_pos.2 hc))
  · exact .inl (by simpa using (key h).smul (neg_pos.2 hc))
  · exact .inl ((key h).smul hc)
  · exact .inr (by simpa using (key h).smul hc)

/-- A matrix `A` preserving `Jₘ` with `Jₘ A` positive definite is conjugate to `-Jₘ` by a symplectic
matrix. -/
private theorem exists_mul_eq_neg_mul_JFin (hA : A * JFin m ℝ * Aᵀ = JFin m ℝ)
    (hpos : (JFin m ℝ * A).PosDef) :
    ∃ g : SymplecticSimilitude.pointsSubgroup ℚ m ℝ,
      A * g.val.1.val = g.val.1.val * -JFin m ℝ := by
  obtain ⟨g, hg, hgA⟩ := SymplecticGroup.exists_mul_eq_neg_mul_J
    (submatrix_mem_symplecticGroup hA) (by
      rw [← JFin_submatrix, submatrix_mul_equiv]
      exact hpos.posSemidef.submatrix finSumFinEquiv)
  obtain ⟨g, rfl⟩ : ∃ g' : Matrix (Fin (m + m)) (Fin (m + m)) ℝ,
      g'.submatrix finSumFinEquiv finSumFinEquiv = g :=
    ⟨g.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by simp⟩
  obtain ⟨u, rfl⟩ : IsUnit g := by
    rw [← isUnit_submatrix_equiv finSumFinEquiv finSumFinEquiv, isUnit_iff_isUnit_det]
    exact SymplecticGroup.symplectic_det hg
  refine ⟨⟨(u, 1), SymplecticSimilitude.mk_one_mem_pointsSubgroup
    (GLSymplecticFin.mem_iff.2 (mul_JFin_mul_transpose_of_submatrix_mem_symplecticGroup hg))⟩, ?_⟩
  rw [← JFin_submatrix, submatrix_mul_equiv, submatrix_mul_equiv] at hgA
  exact submatrix_injective finSumFinEquiv.surjective finSumFinEquiv.surjective
    (hgA.trans (by ext; simp))

/-- **The definite complex structures form one conjugacy class under real symplectic similitudes**,
that of `-Jₘ`. -/
theorem isDefiniteComplexStructure_iff_exists :
    IsDefiniteComplexStructure A ↔ ∃ g : SymplecticSimilitude.pointsSubgroup ℚ m ℝ,
      A = g.val.1.val * -JFin m ℝ * g.val.1⁻¹.val := by
  refine ⟨fun hA ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ isDefiniteComplexStructure_neg_JFin.conj g⟩
  suffices ∃ g : SymplecticSimilitude.pointsSubgroup ℚ m ℝ,
      A * g.val.1.val = g.val.1.val * -JFin m ℝ by
    obtain ⟨g, hg⟩ := this
    exact ⟨g, (Units.eq_mul_inv_iff_mul_eq _).2 hg⟩
  rcases hA.2 with h | h
  · exact exists_mul_eq_neg_mul_JFin hA.1 h
  -- The similitude `q = diag(1, -1)` exchanges the two signs.
  let q := (SymplecticSimilitude.siegelCocharacterPoints ℚ m ℝ (-1))⁻¹
  have hq : (q.val.2 : ℝ) = -1 := by simp [q]
  obtain ⟨g, hg⟩ := exists_mul_eq_neg_mul_JFin (conj_mul_JFin_mul_transpose hA.1 q) (by
    rw [JFin_mul_conj, hq, neg_one_smul, ← Matrix.neg_mul, ← Matrix.mul_neg]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit q.val.1⁻¹.isUnit))
  refine ⟨q⁻¹ * g, ?_⟩
  -- The matrix of `q⁻¹ * g` is the product of the matrices of `q⁻¹` and `g`.
  change A * (q.val.1⁻¹.val * g.val.1.val) = q.val.1⁻¹.val * g.val.1.val * -JFin m ℝ
  rw [Matrix.mul_assoc _ g.val.1.val, ← hg]
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

namespace Shimura.PureDatum.siegel

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

/-- The conjugation action on homomorphisms into a real scalar extension. This local instance
lets instance search find the existing action when the point type reduces to a tensor product. -/
local instance {A : _root_.CommHopfAlgCat.{0} ℚ} {B : _root_.CommHopfAlgCat ℝ} :
    MulAction (HopfAlgebra.points (R := ℝ) (H := ℝ ⊗[ℚ] A) (CommAlgCat.of ℝ ℝ))
      (CommHopfAlgCat.baseChange (K := ℝ) A ⟶ B) :=
  CommHopfAlgCat.instMulActionHom (H := CommHopfAlgCat.baseChange (K := ℝ) A) (L := B)

/-! ### Real points -/

/-- The real points of the group of the Siegel datum are the real symplectic similitudes. -/
def realPointsMulEquiv :
    HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) (siegel m).G.obj.obj)
      (CommAlgCat.of ℝ ℝ) ≃* SymplecticSimilitude.pointsSubgroup ℚ m ℝ :=
  (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
    (A := SymplecticSimilitude.coordinateHopfAlgebra ℚ m) (R := ℝ)).symm.trans
      (SymplecticSimilitude.pointsMulEquiv ℚ m ℝ)

/-- The effect on real points of a homomorphism from the Deligne torus to the group of the Siegel
datum: a homomorphism from `S(ℝ) = ℂˣ` to the real symplectic similitudes. -/
def similitude (h : (Fℝ).obj (siegel m).G.obj.obj ⟶ S₀) :
    WithConv (S →ₐ[ℝ] ℝ) →* SymplecticSimilitude.pointsSubgroup ℚ m ℝ :=
  realPointsMulEquiv.toMonoidHom.comp (BialgHom.mapDomain h.hom)

variable {h : (Fℝ).obj (siegel m).G.obj.obj ⟶ S₀}

/-- The similitude attached to a real point of the Deligne torus. -/
theorem similitude_apply (s : WithConv (S →ₐ[ℝ] ℝ)) :
    similitude h s = realPointsMulEquiv (BialgHom.mapDomain h.hom s) :=
  (rfl)

/-- A homomorphism from the Deligne torus to `GSp₂ₘ` is determined by its effect on real points. -/
theorem similitude_injective : Function.Injective (similitude (m := m)) :=
  fun _ _ hh ↦ hom_ext_realPoint fun s ↦
    realPointsMulEquiv.injective (DFunLike.congr_fun hh s)

/-- Conjugating a point of the datum conjugates its effect on real points. -/
theorem similitude_coe_smul
    (g : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) (siegel m).G.obj.obj)
      (CommAlgCat.of ℝ ℝ)) (x : (siegel m).Point) (s : WithConv (S →ₐ[ℝ] ℝ)) :
    similitude (g • x).val s =
      realPointsMulEquiv g * similitude x.val s * (realPointsMulEquiv g)⁻¹ := by
  rw [similitude_apply, similitude_apply, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (ShimuraData.ConjugacyClass.mapDomain_coe_smul g x s)

/-- The matrix of `h(a + b i)` is `a - b Jₘ` for the Siegel homomorphism `h`. -/
@[simp]
theorem coe_similitude_siegelHom_fst (s : WithConv (S →ₐ[ℝ] ℝ)) :
    (similitude (siegelHom m) s).val.1.val =
      (DeligneTorus.realPointsMulEquiv s : ℂ).re • 1 -
        (DeligneTorus.realPointsMulEquiv s : ℂ).im • JFin m ℝ :=
  -- `similitude` is by definition the composite in the statement of the lemma.
  coe_pointsMulEquiv_siegelHom_real_fst m s

/-- The multiplier of `h(z)` is `|z|²` for the Siegel homomorphism `h`. -/
@[simp]
theorem coe_similitude_siegelHom_snd (s : WithConv (S →ₐ[ℝ] ℝ)) :
    ((similitude (siegelHom m) s).val.2 : ℝ) =
      Complex.normSq (DeligneTorus.realPointsMulEquiv s) :=
  -- `similitude` is by definition the composite in the statement of the lemma.
  coe_pointsMulEquiv_siegelHom_real_snd m s

/-- The matrix of a conjugate of a value of the Siegel homomorphism. -/
private theorem coe_conj_similitude_siegelHom_fst (g : SymplecticSimilitude.pointsSubgroup ℚ m ℝ)
    (s : WithConv (S →ₐ[ℝ] ℝ)) :
    (g * similitude (siegelHom m) s * g⁻¹).val.1.val =
      (DeligneTorus.realPointsMulEquiv s : ℂ).re • 1 +
        (DeligneTorus.realPointsMulEquiv s : ℂ).im •
          (g.val.1.val * -JFin m ℝ * g.val.1⁻¹.val) := by
  -- The matrix of a product of similitudes is the product of the matrices.
  change g.val.1.val * (similitude (siegelHom m) s).val.1.val * g.val.1⁻¹.val = _
  rw [coe_similitude_siegelHom_fst, sub_eq_add_neg, ← smul_neg, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv, Matrix.mul_smul,
    Matrix.smul_mul]

/-- The multiplier of a conjugate of a value of the Siegel homomorphism. -/
private theorem coe_conj_similitude_siegelHom_snd (g : SymplecticSimilitude.pointsSubgroup ℚ m ℝ)
    (s : WithConv (S →ₐ[ℝ] ℝ)) :
    ((g * similitude (siegelHom m) s * g⁻¹).val.2 : ℝ) =
      Complex.normSq (DeligneTorus.realPointsMulEquiv s) :=
  (congrArg Units.val (mul_inv_cancel_comm g.val.2 _)).trans (coe_similitude_siegelHom_snd s)

/-! ### The points of the datum -/

/-- **The class of the Siegel datum** consists of the homomorphisms `h : S → GSp₂ₘ` with
`h(a + b i) = (a + b A, a² + b²)` for a definite complex structure `A`. -/
theorem mem_orbit_X_iff :
    h ∈ (siegel m).X.orbit ↔
      ∃ A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ, IsDefiniteComplexStructure A ∧
        ∀ s : WithConv (S →ₐ[ℝ] ℝ),
          (similitude h s).val.1.val = (DeligneTorus.realPointsMulEquiv s : ℂ).re • 1 +
            (DeligneTorus.realPointsMulEquiv s : ℂ).im • A ∧
          ((similitude h s).val.2 : ℝ) = Complex.normSq (DeligneTorus.realPointsMulEquiv s) := by
  constructor
  · intro hh
    obtain ⟨g, hg⟩ := (ShimuraData.ConjugacyClass.mem_orbit_iff_mapDomain (point m)).1 hh
    refine ⟨_, isDefiniteComplexStructure_iff_exists.2 ⟨realPointsMulEquiv g, rfl⟩, fun s ↦ ?_⟩
    rw [similitude_apply, hg, map_mul, map_mul, map_inv, ← similitude_apply, coe_point]
    exact ⟨coe_conj_similitude_siegelHom_fst _ s, coe_conj_similitude_siegelHom_snd _ s⟩
  · rintro ⟨A, hA, hs⟩
    obtain ⟨g, rfl⟩ := isDefiniteComplexStructure_iff_exists.1 hA
    refine (ShimuraData.ConjugacyClass.mem_orbit_iff_mapDomain (point m)).2
      ⟨realPointsMulEquiv.symm g, fun s ↦ realPointsMulEquiv.injective ?_⟩
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, ← similitude_apply,
      ← similitude_apply, coe_point]
    exact Subtype.ext (Prod.ext
      (Units.ext ((hs s).1.trans (coe_conj_similitude_siegelHom_fst g s).symm))
      (Units.ext ((hs s).2.trans (coe_conj_similitude_siegelHom_snd g s).symm)))

/-- The complex structure `h(i)` of a point `h` of the Siegel datum. -/
def complexStructure (x : (siegel m).Point) : Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  (similitude x.val imaginaryUnitPoint).val.1.val

/-- The complex structure of `h` is the matrix of `h(i)`. -/
theorem complexStructure_def (x : (siegel m).Point) :
    complexStructure x = (similitude x.val imaginaryUnitPoint).val.1.val :=
  (rfl)

private theorem complexStructure_spec (x : (siegel m).Point) :
    IsDefiniteComplexStructure (complexStructure x) ∧ ∀ s : WithConv (S →ₐ[ℝ] ℝ),
      (similitude x.val s).val.1.val = (DeligneTorus.realPointsMulEquiv s : ℂ).re • 1 +
        (DeligneTorus.realPointsMulEquiv s : ℂ).im • complexStructure x ∧
      ((similitude x.val s).val.2 : ℝ) =
        Complex.normSq (DeligneTorus.realPointsMulEquiv s) := by
  obtain ⟨A, hA, h⟩ := mem_orbit_X_iff.1 x.property
  have hx : complexStructure x = A := by simp [complexStructure_def, (h _).1]
  exact hx ▸ ⟨hA, h⟩

/-- The complex structure of a point is definite. -/
theorem isDefiniteComplexStructure_complexStructure (x : (siegel m).Point) :
    IsDefiniteComplexStructure (complexStructure x) :=
  (complexStructure_spec x).1

/-- **A point of the Siegel datum in terms of its complex structure**: the matrix of `h(a + b i)` is
`a + b h(i)`. -/
theorem coe_similitude_fst (x : (siegel m).Point) (s : WithConv (S →ₐ[ℝ] ℝ)) :
    (similitude x.val s).val.1.val = (DeligneTorus.realPointsMulEquiv s : ℂ).re • 1 +
      (DeligneTorus.realPointsMulEquiv s : ℂ).im • complexStructure x :=
  ((complexStructure_spec x).2 s).1

/-- The multiplier of `h(z)` is `|z|²` for every point `h` of the Siegel datum. -/
theorem coe_similitude_snd (x : (siegel m).Point) (s : WithConv (S →ₐ[ℝ] ℝ)) :
    ((similitude x.val s).val.2 : ℝ) = Complex.normSq (DeligneTorus.realPointsMulEquiv s) :=
  ((complexStructure_spec x).2 s).2

/-- The complex structure of the Siegel homomorphism is `-Jₘ`. -/
@[simp]
theorem complexStructure_point : complexStructure (point m) = -JFin m ℝ := by
  simp [complexStructure_def]

/-- The complex structure of a conjugate is the conjugate complex structure. -/
@[simp]
theorem complexStructure_smul
    (g : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) (siegel m).G.obj.obj)
      (CommAlgCat.of ℝ ℝ)) (x : (siegel m).Point) :
    complexStructure (g • x) = (realPointsMulEquiv g).val.1.val * complexStructure x *
      (realPointsMulEquiv g).val.1⁻¹.val := by
  rw [complexStructure_def, similitude_coe_smul, complexStructure_def]
  -- The matrix of a product of similitudes is the product of the matrices.
  rfl

/-- Points of the Siegel datum with the same complex structure are equal. -/
theorem complexStructure_injective : Function.Injective (complexStructure (m := m)) := by
  refine fun x y hxy ↦ Subtype.ext (similitude_injective (MonoidHom.ext fun s ↦ ?_))
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · rw [coe_similitude_fst, coe_similitude_fst, hxy]
  · rw [coe_similitude_snd, coe_similitude_snd]

/-- **The points of the Siegel datum are the definite complex structures**, through `h ↦ h(i)`. -/
def pointEquiv : (siegel m).Point ≃
    {A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ // IsDefiniteComplexStructure A} :=
  .ofBijective (fun x ↦ ⟨complexStructure x, isDefiniteComplexStructure_complexStructure x⟩) <| by
    refine ⟨fun x y hxy ↦ complexStructure_injective (congrArg Subtype.val hxy), fun ⟨A, hA⟩ ↦ ?_⟩
    obtain ⟨g, hg⟩ := isDefiniteComplexStructure_iff_exists.1 hA
    exact ⟨realPointsMulEquiv.symm g • point m, Subtype.ext <|
      (complexStructure_smul _ _).trans <| by simpa using hg.symm⟩

/-- The identification of the points sends `h` to the matrix of `h(i)`. -/
@[simp]
theorem coe_pointEquiv_apply (x : (siegel m).Point) : (pointEquiv x).val = complexStructure x :=
  (rfl)

/-- The matrix `A` is the complex structure of the point attached to it. -/
@[simp]
theorem complexStructure_pointEquiv_symm
    (A : {A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ // IsDefiniteComplexStructure A}) :
    complexStructure (pointEquiv.symm A) = A.val :=
  congrArg Subtype.val (pointEquiv.apply_symm_apply A)

end Shimura.PureDatum.siegel

end TauCeti

end
