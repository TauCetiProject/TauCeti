/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.ComplexStructure
public import TauCeti.Geometry.Shimura.ShimuraData.Siegel.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Coordinate

/-!
# The points of the Siegel datum

The points of the Siegel datum are the complex structures on `ℝ²ᵐ` which preserve the standard
symplectic form `ψ` and for which the form `ψ(x, A y)` is symmetric and positive or negative
definite (`Matrix.IsDefiniteComplexStructure`). The point `h` corresponds to `A = h(i)`, and
`h(a + b i) = (a + b A, a² + b²)`.

The proof has two inputs. The definite complex structures are the conjugates of `-Jₘ` under real
symplectic similitudes (`Matrix.isDefiniteComplexStructure_iff_exists`), and a homomorphism from the
Deligne torus is determined by its effect on real points.

## Main definitions

* `TauCeti.Shimura.PureDatum.siegel.realPointsMulEquiv`: the real points of the group of the Siegel
  datum are the real symplectic similitudes.
* `TauCeti.Shimura.PureDatum.siegel.similitude`: the effect on real points of a homomorphism
  `S → GSp₂ₘ`.
* `TauCeti.Shimura.PureDatum.siegel.complexStructure`: the matrix `h(i)` of a point `h`.
* `TauCeti.Shimura.PureDatum.siegel.pointEquiv`: the points of the Siegel datum are the definite
  complex structures.

## Main results

* `TauCeti.Shimura.PureDatum.siegel.mem_orbit_X_iff`: a homomorphism `h : S → GSp₂ₘ` belongs to the
  class of the Siegel datum exactly when `h(a + b i) = (a + b A, a² + b²)` for a definite complex
  structure `A`.
* `TauCeti.Shimura.PureDatum.siegel.map_eq_X_iff`: whether a rational homomorphism to `GSp₂ₘ` is a
  morphism to the Siegel datum can be tested on one point.
* `TauCeti.Shimura.PureDatum.siegel.mapDomain_imaginaryUnitPoint_ne_one_of_hom`: for a point `h` of
  a datum with a morphism to a Siegel datum of nonzero rank, `h(i)` is not trivial.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §6.
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki 389 (1971), §1.
-/

public section

noncomputable section

open CategoryTheory Matrix WithConv TauCeti.DeligneTorus
open scoped TensorProduct

namespace TauCeti.Shimura.PureDatum.siegel

variable {m : ℕ}

local notation "S₀" => CommHopfAlgCat.of ℝ DeligneTorus.S
local notation "Fℝ" => CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)

attribute [local instance] mulActionBaseChangeHom

/-! ### Real points -/

/-- The real points of the group of the Siegel datum are the real symplectic similitudes. -/
def realPointsMulEquiv :
    HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) (siegel m).G.obj.obj)
      (CommAlgCat.of ℝ ℝ) ≃* SymplecticSimilitude.pointsSubgroup ℚ m ℝ :=
  (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
    (A := SymplecticSimilitude.coordinateHopfAlgebra ℚ m) (R := ℝ)).symm.trans
      (SymplecticSimilitude.pointsMulEquiv ℚ m ℝ)

/-- The similitude of a real point `g` of the group of the Siegel datum is that of `g`, read as a
real point of the rational group `GSp₂ₘ`. -/
theorem realPointsMulEquiv_apply
    (g : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) (siegel m).G.obj.obj)
      (CommAlgCat.of ℝ ℝ)) :
    realPointsMulEquiv g = SymplecticSimilitude.pointsMulEquiv ℚ m ℝ
      ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
        (A := SymplecticSimilitude.coordinateHopfAlgebra ℚ m) (R := ℝ)).symm g) :=
  (rfl)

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
  fun _ _ hh ↦ CommHopfAlgCat.hom_ext <|
    Algebra.WeilRestriction.bialgHom_ext_of_forall_mapDomain_eq fun s ↦
      realPointsMulEquiv.injective <| by rw [← similitude_apply, ← similitude_apply, hh]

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
  -- `rw` does not apply, since the group of the Siegel datum is `GSp₂ₘ` only by definition.
  (congrArg (fun p : SymplecticSimilitude.pointsSubgroup ℚ m ℝ ↦ p.val.1.val)
    ((similitude_apply (h := siegelHom m) s).trans (realPointsMulEquiv_apply _))).trans
    (coe_pointsMulEquiv_siegelHom_real_fst m s)

/-- The multiplier of `h(z)` is `|z|²` for the Siegel homomorphism `h`. -/
@[simp]
theorem coe_similitude_siegelHom_snd (s : WithConv (S →ₐ[ℝ] ℝ)) :
    ((similitude (siegelHom m) s).val.2 : ℝ) =
      Complex.normSq (DeligneTorus.realPointsMulEquiv s) :=
  -- `rw` does not apply, since the group of the Siegel datum is `GSp₂ₘ` only by definition.
  (congrArg (fun p : SymplecticSimilitude.pointsSubgroup ℚ m ℝ ↦ p.val.2.val)
    ((similitude_apply (h := siegelHom m) s).trans (realPointsMulEquiv_apply _))).trans
    (coe_pointsMulEquiv_siegelHom_real_snd m s)

/-- The matrix of a conjugate of a value of the Siegel homomorphism. -/
private theorem coe_conj_similitude_siegelHom_fst (g : SymplecticSimilitude.pointsSubgroup ℚ m ℝ)
    (s : WithConv (S →ₐ[ℝ] ℝ)) :
    (g * similitude (siegelHom m) s * g⁻¹).val.1.val =
      (DeligneTorus.realPointsMulEquiv s : ℂ).re • 1 +
        (DeligneTorus.realPointsMulEquiv s : ℂ).im •
          (g.val.1.val * -JFin m ℝ * g.val.1⁻¹.val) := by
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv, Units.val_mul,
    coe_similitude_siegelHom_fst, sub_eq_add_neg, ← smul_neg, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv]

/-- The multiplier of a conjugate of a value of the Siegel homomorphism. -/
private theorem coe_conj_similitude_siegelHom_snd (g : SymplecticSimilitude.pointsSubgroup ℚ m ℝ)
    (s : WithConv (S →ₐ[ℝ] ℝ)) :
    ((g * similitude (siegelHom m) s * g⁻¹).val.2 : ℝ) =
      Complex.normSq (DeligneTorus.realPointsMulEquiv s) := by
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, mul_inv_cancel_comm,
    coe_similitude_siegelHom_snd]

/-! ### The points of the datum -/

/-- **The class of the Siegel datum** consists of the homomorphisms `h : S → GSp₂ₘ` with
`h(a + b i) = (a + b A, a² + b²)` for a definite complex structure `A`. -/
theorem mem_orbit_X_iff :
    h ∈ (siegel m).X.orbit ↔
      ∃ A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ, A.IsDefiniteComplexStructure ∧
        ∀ s : WithConv (S →ₐ[ℝ] ℝ),
          (similitude h s).val.1.val = (DeligneTorus.realPointsMulEquiv s : ℂ).re • 1 +
            (DeligneTorus.realPointsMulEquiv s : ℂ).im • A ∧
          ((similitude h s).val.2 : ℝ) = Complex.normSq (DeligneTorus.realPointsMulEquiv s) := by
  constructor
  · intro hh
    obtain ⟨g, hg⟩ := (ShimuraData.ConjugacyClass.mem_orbit_iff_mapDomain (point m)).1 hh
    refine ⟨_, (isDefiniteComplexStructure_iff_exists ℚ).2 ⟨realPointsMulEquiv g, rfl⟩, fun s ↦ ?_⟩
    rw [similitude_apply, hg, map_mul, map_mul, map_inv, ← similitude_apply, coe_point]
    exact ⟨coe_conj_similitude_siegelHom_fst _ s, coe_conj_similitude_siegelHom_snd _ s⟩
  · rintro ⟨A, hA, hs⟩
    obtain ⟨g, rfl⟩ := (isDefiniteComplexStructure_iff_exists ℚ).1 hA
    refine (ShimuraData.ConjugacyClass.mem_orbit_iff_mapDomain (point m)).2
      ⟨realPointsMulEquiv.symm g, fun s ↦ realPointsMulEquiv.injective ?_⟩
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, ← similitude_apply,
      ← similitude_apply, coe_point]
    exact Subtype.ext (Prod.ext
      (Units.ext ((hs s).1.trans (coe_conj_similitude_siegelHom_fst g s).symm))
      (Units.ext ((hs s).2.trans (coe_conj_similitude_siegelHom_snd g s).symm)))

/-- **Morphisms to the Siegel datum can be tested on one point.** For a point `h` of a datum `D`, a
rational homomorphism from the group of `D` to `GSp₂ₘ` carries the class of `D` to that of the
Siegel datum exactly when its composite with `h` is `a + b i ↦ (a + b A, a² + b²)` for a definite
complex structure `A`. -/
theorem map_eq_X_iff {D : PureDatum} (f : (siegel m).G.obj.obj ⟶ D.G.obj.obj) (x : D.Point) :
    D.X.map ((Fℝ).map f) = (siegel m).X ↔
      ∃ A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ, A.IsDefiniteComplexStructure ∧
        ∀ s : WithConv (S →ₐ[ℝ] ℝ),
          (similitude ((Fℝ).map f ≫ x.val) s).val.1.val =
            (DeligneTorus.realPointsMulEquiv s : ℂ).re • 1 +
              (DeligneTorus.realPointsMulEquiv s : ℂ).im • A ∧
          ((similitude ((Fℝ).map f ≫ x.val) s).val.2 : ℝ) =
            Complex.normSq (DeligneTorus.realPointsMulEquiv s) :=
  (ShimuraData.ConjugacyClass.map_eq_iff_mem_orbit _ x).trans mem_orbit_X_iff

/-- The complex structure `h(i)` of a point `h` of the Siegel datum. -/
def complexStructure (x : (siegel m).Point) : Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  (similitude x.val imaginaryUnitPoint).val.1.val

/-- The complex structure of `h` is the matrix of `h(i)`. -/
theorem complexStructure_def (x : (siegel m).Point) :
    complexStructure x = (similitude x.val imaginaryUnitPoint).val.1.val :=
  (rfl)

private theorem complexStructure_spec (x : (siegel m).Point) :
    (complexStructure x).IsDefiniteComplexStructure ∧ ∀ s : WithConv (S →ₐ[ℝ] ℝ),
      (similitude x.val s).val.1.val = (DeligneTorus.realPointsMulEquiv s : ℂ).re • 1 +
        (DeligneTorus.realPointsMulEquiv s : ℂ).im • complexStructure x ∧
      ((similitude x.val s).val.2 : ℝ) =
        Complex.normSq (DeligneTorus.realPointsMulEquiv s) := by
  obtain ⟨A, hA, h⟩ := mem_orbit_X_iff.1 x.property
  have hx : complexStructure x = A := by simp [complexStructure_def, (h _).1]
  exact hx ▸ ⟨hA, h⟩

/-- The complex structure of a point is definite. -/
theorem isDefiniteComplexStructure_complexStructure (x : (siegel m).Point) :
    (complexStructure x).IsDefiniteComplexStructure :=
  (complexStructure_spec x).1

/-- **A point of the Siegel datum in terms of its complex structure**: the matrix of `h(a + b i)` is
`a + b h(i)`. -/
@[simp]
theorem coe_similitude_fst (x : (siegel m).Point) (s : WithConv (S →ₐ[ℝ] ℝ)) :
    (similitude x.val s).val.1.val = (DeligneTorus.realPointsMulEquiv s : ℂ).re • 1 +
      (DeligneTorus.realPointsMulEquiv s : ℂ).im • complexStructure x :=
  ((complexStructure_spec x).2 s).1

/-- The multiplier of `h(z)` is `|z|²` for every point `h` of the Siegel datum. -/
@[simp]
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
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.fst_inv, Units.val_mul]

/-- Points of the Siegel datum with the same complex structure are equal. -/
theorem complexStructure_injective : Function.Injective (complexStructure (m := m)) := by
  refine fun x y hxy ↦ Subtype.ext (similitude_injective (MonoidHom.ext fun s ↦ ?_))
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · rw [coe_similitude_fst, coe_similitude_fst, hxy]
  · rw [coe_similitude_snd, coe_similitude_snd]

/-- **The points of the Siegel datum are the definite complex structures**, through `h ↦ h(i)`. -/
def pointEquiv : (siegel m).Point ≃
    {A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ // A.IsDefiniteComplexStructure} :=
  .ofBijective (fun x ↦ ⟨complexStructure x, isDefiniteComplexStructure_complexStructure x⟩) <| by
    refine ⟨fun x y hxy ↦ complexStructure_injective (congrArg Subtype.val hxy), fun ⟨A, hA⟩ ↦ ?_⟩
    obtain ⟨g, hg⟩ := (isDefiniteComplexStructure_iff_exists ℚ).1 hA
    exact ⟨realPointsMulEquiv.symm g • point m, Subtype.ext <|
      (complexStructure_smul _ _).trans <| by simpa using hg.symm⟩

/-- The identification of the points sends `h` to the matrix of `h(i)`. -/
@[simp]
theorem coe_pointEquiv_apply (x : (siegel m).Point) : (pointEquiv x).val = complexStructure x :=
  (rfl)

/-- The matrix `A` is the complex structure of the point attached to it. -/
@[simp]
theorem complexStructure_pointEquiv_symm
    (A : {A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ // A.IsDefiniteComplexStructure}) :
    complexStructure (pointEquiv.symm A) = A.val := by
  rw [← coe_pointEquiv_apply, Equiv.apply_symm_apply]

/-- For a point `h` of a datum with a morphism to a Siegel datum of nonzero rank, `h(i)` is not
trivial. -/
theorem mapDomain_imaginaryUnitPoint_ne_one_of_hom {D : PureDatum} (hm : m ≠ 0) (f : D ⟶ siegel m)
    (x : D.Point) : BialgHom.mapDomain x.val.hom imaginaryUnitPoint ≠ 1 := by
  intro h
  -- The matrix of the image of `h(i)` would be `1`, but its square is `-1`.
  have h1 : complexStructure (f.mapPoint x) = 1 := by
    simp only [complexStructure_def, similitude_apply, Hom.coe_mapPoint, CommHopfAlgCat.hom_comp,
      BialgHom.mapDomain_comp, MonoidHom.comp_apply, h, map_one, Subgroup.coe_one, Prod.fst_one,
      Units.val_one]
  have h2 := (isDefiniteComplexStructure_complexStructure (f.mapPoint x)).mul_self_eq_neg_one
  have := congrFun (congrFun (h1 ▸ h2) ⟨0, by omega⟩) ⟨0, by omega⟩
  norm_num at this

end TauCeti.Shimura.PureDatum.siegel

end
