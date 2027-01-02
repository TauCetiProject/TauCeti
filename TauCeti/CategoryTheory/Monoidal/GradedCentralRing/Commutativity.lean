/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.GradedCentralRing.Basic
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
public import TauCeti.RingTheory.GradedAlgebra.Supercommutativity.Epsilon
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# The graded central ring is commutative up to a sign

Let `C` be a braided monoidal category, `M` an additive commutative monoid, and
`φ : Discrete M ⥤ C` a monoidal functor with invertible values. The two structure maps
`φ m ⊗ φ n ≅ φ (m + n)` and `φ m ⊗ φ n ≅ φ n ⊗ φ m ≅ φ (n + m) = φ (m + n)` differ by an
automorphism of the invertible object `φ (m + n)`, which is the action of a unique unit of the
central ring `End (𝟙_ C)`. This unit is `TauCeti.GradedCentralRing.braidingSign φ m n`. It is
multiplicative in `m` and in `n`, by the hexagon identities, and homogeneous elements `f` of
degree `m` and `g` of degree `n` of the graded central ring satisfy
`f * g = braidingSign φ m n * (g * f)`.

If `C` is symmetric, then `braidingSign φ m n * braidingSign φ n m = 1`, so `braidingSign φ` is a
sign function and the graded central ring is `ε`-commutative in the sense of
`TauCeti.IsEpsilonCommutative`. For `M = ℤ` the sign function is `u ^ (m * n)`, where `u` is the
scalar by which the self-braiding of `φ 1` acts.

## Direction of the sign

The braiding `β : φ m ⊗ φ n ≅ φ n ⊗ φ m`, read as an automorphism of `φ (m + n)`, is the action of
the inverse of `braidingSign φ m n`. In a symmetric category this inverse is `braidingSign φ n m`.
The two agree when the sign is `1` or `-1`, but not in general:
`TauCeti.Examples.CategoryTheory.Monoidal.GradedCentralRing` has an example over `ℤ × ℤ`.

## Main declarations

* `TauCeti.GradedCentralRing.braidingSign φ m n`: the sign, a unit of `End (𝟙_ C)`;
* `TauCeti.GradedCentralRing.eq_braidingSign_iff`: its characterization;
* `TauCeti.GradedCentralRing.braidingSign_add_left`,
  `TauCeti.GradedCentralRing.braidingSign_add_right`,
  `TauCeti.GradedCentralRing.braidingSign_mul_swap`: it is a sign function;
* `TauCeti.GradedCentralRing.braidingSign_reverseBraiding`: reversing the braiding and exchanging
  the degrees inverts the sign;
* `TauCeti.GradedCentralRing.braidingSign_comp`: additive braided functors preserve the sign;
* `TauCeti.GradedCentralRing.coe_braidingSign_self`: the sign of a degree with itself is the scalar
  of the self-braiding;
* `TauCeti.GradedCentralRing.of_mul_of_eq_sign_mul`: homogeneous elements commute up to the sign;
* `TauCeti.GradedCentralRing.isTwoSided_toIdeal`: homogeneous left ideals are two-sided;
* `TauCeti.GradedCentralRing.isEpsilonCommutative_grading`: the graded central ring is
  `ε`-commutative, and `TauCeti.GradedCentralRing.isEpsilonCommutative_grading_int` for `M = ℤ`.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Proposition 3.3.
* I. Dell'Ambrogio, G. Stevenson, *Even more spectra: tensor triangular comparison maps via graded
  commutative 2-rings*, Appl. Categ. Structures 22 (2014).
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.GradedCentralRing

variable {M C : Type*} [Category* C] [MonoidalCategory C] [AddCommMonoid M]

section Sign

variable [BraidedCategory C] (φ : Discrete M ⥤ C) [φ.Monoidal]
  [∀ m : M, IsInvertible (φ.obj ⟨m⟩)]

/-- The sign of the degrees `m` and `n`: the unit of `End (𝟙_ C)` whose action on `φ (m + n)` is the
automorphism `φ (m + n) ≅ φ n ⊗ φ m ≅ φ m ⊗ φ n ≅ φ (m + n)`. The middle isomorphism is the inverse
of the braiding `β_ (φ m) (φ n)`. -/
noncomputable def braidingSign (m n : M) : (End (𝟙_ C))ˣ :=
  (Units.mapEquiv (endTensorUnitMulEquiv (φ.obj ⟨m + n⟩))).symm <|
    (Aut.unitsEndEquivAut _).symm <| .of <|
      (φ.discreteμIso (add_comm n m)).symm ≪≫ (β_ (φ.obj ⟨m⟩) (φ.obj ⟨n⟩)).symm ≪≫
        φ.discreteμIso rfl

/-- The sign acts on `φ (m + n)` as the automorphism
`φ (m + n) ≅ φ n ⊗ φ m ≅ φ m ⊗ φ n ≅ φ (m + n)` of its definition. -/
private theorem scalarRightHom_braidingSign (m n : M) :
    (scalarRightHom (φ.obj ⟨m + n⟩) (braidingSign φ m n)).asHom =
      inv (φ.discreteμ (add_comm n m)) ≫ (β_ (φ.obj ⟨m⟩) (φ.obj ⟨n⟩)).inv ≫
        φ.discreteμ rfl := by
  simp [braidingSign]

/-- The defining property of the sign: the structure map `φ m ⊗ φ n ⟶ φ k` is the braiding followed
by the structure map `φ n ⊗ φ m ⟶ φ k` and the action of the sign. -/
@[reassoc]
theorem braiding_comp_discreteμ_comp_braidingSign {m n k : M} (h : m + n = k) (h' : n + m = k) :
    (β_ (φ.obj ⟨m⟩) (φ.obj ⟨n⟩)).hom ≫ φ.discreteμ h' ≫
      (scalarRightHom (φ.obj ⟨k⟩) (braidingSign φ m n)).asHom = φ.discreteμ h := by
  subst h
  rw [scalarRightHom_braidingSign, IsIso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

/-- `braidingSign φ m n` is the only scalar that relates the two structure maps. -/
theorem eq_braidingSign_iff {m n k : M} (h : m + n = k) (h' : n + m = k) (r : End (𝟙_ C)) :
    r = braidingSign φ m n ↔
      (β_ (φ.obj ⟨m⟩) (φ.obj ⟨n⟩)).hom ≫ φ.discreteμ h' ≫
        (scalarRightHom (φ.obj ⟨k⟩) r).asHom = φ.discreteμ h := by
  rw [← braiding_comp_discreteμ_comp_braidingSign φ h h', cancel_epi, cancel_epi, ← End.ext_iff,
    (scalarRightHom_injective _).eq_iff]

/-- The sign is multiplicative in the first degree. -/
theorem braidingSign_add_left (m m' n : M) :
    braidingSign φ (m + m') n = braidingSign φ m n * braidingSign φ m' n := by
  symm
  ext1
  have h : m + (m' + n) = m + m' + n := (add_assoc m m' n).symm
  -- Moving `φ m` past `φ n`, with `φ m'` on the right.
  have key : φ.obj ⟨m⟩ ◁ φ.discreteμ (add_comm n m') ≫ φ.discreteμ h =
      (α_ _ _ _).inv ≫ (β_ (φ.obj ⟨m⟩) (φ.obj ⟨n⟩)).hom ▷ φ.obj ⟨m'⟩ ≫ (α_ _ _ _).hom ≫
        φ.obj ⟨n⟩ ◁ φ.discreteμ rfl ≫ φ.discreteμ (add_comm n (m + m')) ≫
          (scalarRightHom (φ.obj ⟨m + m' + n⟩) (braidingSign φ m n)).asHom := by
    have h' : m + n + m' = m + m' + n := add_right_comm m n m'
    rw [Iso.eq_inv_comp, ← φ.discreteμ_associativity rfl (add_comm n m') h',
      ← braiding_comp_discreteμ_comp_braidingSign φ rfl (add_comm n m),
      ← φ.discreteμ_associativity_assoc (add_comm n m) rfl h']
    simp only [comp_whiskerRight, Category.assoc, End.scalarRightHom_whiskerRight,
      End.scalarRightHom_naturality _ (φ.discreteμ _)]
  rw [eq_braidingSign_iff φ rfl (add_comm n (m + m')), ← cancel_epi (φ.discreteμ rfl ▷ φ.obj ⟨n⟩),
    φ.discreteμ_associativity rfl rfl rfl h,
    ← braiding_comp_discreteμ_comp_braidingSign φ (m := m') rfl (add_comm n m')]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    End.whiskerLeft_scalarRightHom, End.scalarRightHom_naturality _ (φ.discreteμ _),
    reassoc_of% key, Units.val_mul, map_mul, End.mul_asHom,
    BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_tensor_left_hom]
  rw [End.scalarRightHom_naturality]

/-- For the reversed braiding, the sign of two degrees is the inverse of the sign of the exchanged
degrees. -/
theorem braidingSign_reverseBraiding (m n : M) :
    (letI := reverseBraiding C; braidingSign φ n m) = (braidingSign φ m n)⁻¹ := by
  symm
  ext1
  refine (letI := reverseBraiding C
    eq_braidingSign_iff φ (m := n) (n := m) rfl (add_comm m n) _).2 ?_
  simp +instances only [reverseBraiding, Iso.symm_hom]
  rw [Iso.inv_comp_eq, ← braiding_comp_discreteμ_comp_braidingSign φ (add_comm m n) rfl]
  simp only [Category.assoc, ← End.mul_asHom, ← map_mul, Units.inv_mul, map_one, End.one_asHom,
    Category.comp_id]

/-- The sign is multiplicative in the second degree. -/
theorem braidingSign_add_right (m n n' : M) :
    braidingSign φ m (n + n') = braidingSign φ m n * braidingSign φ m n' := by
  have h := letI := reverseBraiding C; braidingSign_add_left φ n' n m
  rwa [braidingSign_reverseBraiding, braidingSign_reverseBraiding, braidingSign_reverseBraiding,
    ← mul_inv_rev, inv_inj, add_comm n' n] at h

omit [BraidedCategory C] in
/-- A scalar is trivial if it acts trivially after a structure map of `φ`. -/
private theorem eq_one_of_discreteμ_comp {m n k : M} (h : m + n = k) {r : End (𝟙_ C)}
    (hr : φ.discreteμ h ≫ (scalarRightHom (φ.obj ⟨k⟩) r).asHom = φ.discreteμ h) :
    r = 1 :=
  scalarRightHom_injective (φ.obj ⟨k⟩) <| End.ext <| by
    rw [map_one, ← cancel_epi (φ.discreteμ h), hr, End.one_asHom, Category.comp_id]

/-- The sign of the degree zero with any degree is trivial. -/
@[simp]
theorem braidingSign_zero_left (n : M) : braidingSign φ 0 n = 1 := by
  simpa using braidingSign_add_left φ 0 0 n

/-- The sign of any degree with the degree zero is trivial. -/
@[simp]
theorem braidingSign_zero_right (m : M) : braidingSign φ m 0 = 1 := by
  simpa using braidingSign_add_right φ m 0 0

/-- The sign of a degree with itself is the inverse of the scalar by which the self-braiding
acts. -/
theorem coe_inv_braidingSign_self (m : M) :
    (↑(braidingSign φ m m)⁻¹ : End (𝟙_ C)) = .of (selfBraidingScalar (φ.obj ⟨m⟩)) := by
  refine Units.inv_eq_of_mul_eq_one_right (eq_one_of_discreteμ_comp φ (rfl : m + m = _) ?_)
  conv_rhs => rw [← braiding_comp_discreteμ_comp_braidingSign φ (m := m) rfl rfl,
    braiding_eq_selfBraidingScalar,
    ← scalarRightHom_apply_asHom _ (.of (selfBraidingScalar (φ.obj ⟨m⟩))),
    End.scalarRightHom_naturality_assoc]
  rw [map_mul, End.mul_asHom]

/-- For a braided functor `F`, the sign of the family `φ ⋙ F` is the image of the sign of `φ`, read
through the unit comparisons of `F`. -/
theorem coe_braidingSign_comp {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (m n : M) :
    (braidingSign (φ ⋙ F) m n : End (𝟙_ D)) =
      .of (Functor.LaxMonoidal.ε F ≫ F.map (braidingSign φ m n : End (𝟙_ C)).asHom ≫
        Functor.OplaxMonoidal.η F) := by
  symm
  rw [eq_braidingSign_iff (φ ⋙ F) rfl (add_comm n m), Functor.discreteμ_comp,
    Functor.discreteμ_comp, ← braiding_comp_discreteμ_comp_braidingSign φ rfl (add_comm n m),
    F.map_comp, F.map_comp, F.map_scalarRightHom]
  simp

end Sign

section Symmetric

variable [SymmetricCategory C] (φ : Discrete M ⥤ C) [φ.Monoidal]
  [∀ m : M, IsInvertible (φ.obj ⟨m⟩)]

/-- In a symmetric monoidal category, exchanging the two degrees inverts the sign, as a formula for
the exchanged sign. -/
theorem braidingSign_swap (m n : M) : braidingSign φ n m = (braidingSign φ m n)⁻¹ := by
  rw [← braidingSign_reverseBraiding, SymmetricCategory.reverseBraiding_eq]

/-- In a symmetric monoidal category, the signs of two degrees in the two orders are inverse to each
other. -/
theorem braidingSign_mul_swap (m n : M) : braidingSign φ m n * braidingSign φ n m = 1 := by
  rw [braidingSign_swap φ m n, mul_inv_cancel]

/-- In a symmetric monoidal category, the sign of a degree with itself is the scalar by which the
self-braiding acts. -/
theorem coe_braidingSign_self (m : M) :
    (braidingSign φ m m : End (𝟙_ C)) = .of (selfBraidingScalar (φ.obj ⟨m⟩)) := by
  rw [← coe_inv_braidingSign_self, ← braidingSign_swap]

end Symmetric

section Group

variable {G : Type*} [AddCommGroup G] [BraidedCategory C] (φ : Discrete G ⥤ C) [φ.Monoidal]

/-- The sign takes integer multiples of the first degree to powers. -/
theorem braidingSign_zsmul_left (k : ℤ) (m n : G) :
    braidingSign φ (k • m) n = braidingSign φ m n ^ k := by
  simpa using congrArg Additive.toMul <| map_zsmul (AddMonoidHom.mk'
    (fun x ↦ Additive.ofMul (braidingSign φ x n)) fun x y ↦ by
      rw [braidingSign_add_left, ofMul_mul]) k m

/-- The sign takes integer multiples of the second degree to powers. -/
theorem braidingSign_zsmul_right (k : ℤ) (m n : G) :
    braidingSign φ m (k • n) = braidingSign φ m n ^ k := by
  simpa using congrArg Additive.toMul <| map_zsmul (AddMonoidHom.mk'
    (fun x ↦ Additive.ofMul (braidingSign φ m x)) fun x y ↦ by
      rw [braidingSign_add_right, ofMul_mul]) k n

/-- For a family indexed by the integers, the sign function is determined by the object `φ 1`: it
is `u ^ (m * n)`, where `u⁻¹` is the scalar by which the self-braiding of `φ 1` acts
(`TauCeti.GradedCentralRing.coe_inv_braidingSign_self`). -/
theorem braidingSign_int (φ : Discrete ℤ ⥤ C) [φ.Monoidal] (m n : ℤ) :
    braidingSign φ m n = braidingSign φ 1 1 ^ (m * n) := by
  have hm := braidingSign_zsmul_left φ m 1 n
  have hn := braidingSign_zsmul_right φ n 1 1
  rw [smul_eq_mul, mul_one] at hm hn
  rw [hm, hn, ← zpow_mul, mul_comm]

end Group

section Ring

variable [Preadditive C]

section Braided

variable [BraidedCategory C] (φ : Discrete M ⥤ C) [φ.Monoidal]
  [∀ m : M, IsInvertible (φ.obj ⟨m⟩)]

/-- For an additive braided functor `F`, the sign of the family `φ ⋙ F` is the image of the sign of
`φ` under the ring homomorphism `F.mapEndTensorUnitRingHom` between the central rings. -/
theorem braidingSign_comp {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Additive] (m n : M) :
    braidingSign (φ ⋙ F) m n = Units.map (F.mapEndTensorUnitRingHom : End (𝟙_ C) →* End (𝟙_ D))
      (braidingSign φ m n) := by
  ext
  simp [coe_braidingSign_comp]

omit [Preadditive C] in
/-- For `f` of degree `m` and `g` of degree `n`, the product `f * g` is `braidingSign φ m n` times
`g * f`. -/
theorem homMul_eq_braidingSign_comp {m n k : M} (h : m + n = k) (h' : n + m = k)
    (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    homMul φ h f g = (braidingSign φ m n : End (𝟙_ C)).asHom ≫ homMul φ h' g f := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by simp [← unitors_equal]
  have hr := End.scalarRightHom_naturality (braidingSign φ m n : End (𝟙_ C)) (homMul φ h' g f)
  rw [scalarRightHom_tensorUnit, MonoidHom.id_apply] at hr
  rw [hr, homMul_def, homMul_def, ← braiding_comp_discreteμ_comp_braidingSign φ h h',
    BraidedCategory.braiding_naturality_assoc, hβ]
  simp

/-- Homogeneous elements commute up to the sign function: for `f` of degree `m` and `g` of degree
`n`, the product `f * g` is `braidingSign φ m n` times `g * f`. -/
theorem of_mul_of_eq_sign_mul [DecidableEq M] {m n : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩)
    (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    of φ m f * of φ n g = scalarRingHom φ (braidingSign φ m n) * (of φ n g * of φ m f) := by
  rw [of_mul_of' φ rfl f g, of_mul_of' φ (add_comm n m) g f, scalarRingHom_mul_of,
    homMul_eq_braidingSign_comp φ rfl (add_comm n m)]

/-- For a monoidal family of invertible objects in a braided category, indexed by an additive
commutative monoid, every homogeneous left ideal of the graded central ring is two-sided. The
braiding need not be symmetric. -/
instance isTwoSided_toIdeal [DecidableEq M] (I : HomogeneousIdeal (grading φ)) :
    I.toIdeal.IsTwoSided := by
  refine I.isHomogeneous.isTwoSided_of_forall_homogeneous ?_
  rintro x y ⟨m, hx⟩ ⟨n, hy⟩ hxI
  obtain ⟨f, rfl⟩ := DirectSum.mem_summand.1 hx
  obtain ⟨g, rfl⟩ := DirectSum.mem_summand.1 hy
  rw [of_mul_of_eq_sign_mul φ f g]
  exact I.toIdeal.mul_mem_left _ (I.toIdeal.mul_mem_left _ hxI)

end Braided

variable [SymmetricCategory C]

/-- **The graded central ring is commutative up to a sign.** -/
instance isEpsilonCommutative_grading [DecidableEq M] (φ : Discrete M ⥤ C) [φ.Monoidal]
    [∀ m : M, IsInvertible (φ.obj ⟨m⟩)] :
    IsEpsilonCommutative (grading φ) fun m n ↦
      Units.map (gradeZeroRingEquiv φ : End (𝟙_ C) →* grading φ 0) (braidingSign φ m n) where
  sign_add_left m m' n := by rw [braidingSign_add_left, map_mul]
  sign_add_right m n n' := by rw [braidingSign_add_right, map_mul]
  sign_mul_sign_swap m n := by rw [← map_mul, braidingSign_mul_swap, map_one]
  mul_eq_sign_mul hr hs := by
    obtain ⟨f, rfl⟩ := DirectSum.mem_summand.1 hr
    obtain ⟨g, rfl⟩ := DirectSum.mem_summand.1 hs
    rw [Units.coe_map, MonoidHom.coe_ofClass, coe_gradeZeroRingEquiv]
    exact of_mul_of_eq_sign_mul φ f g

/-- For a family indexed by the integers, the sign function of the graded central ring is
`u ^ (m * n)`, where `u` is the image in degree zero of the scalar by which the self-braiding of
`φ 1` acts (`TauCeti.GradedCentralRing.coe_braidingSign_self`). -/
theorem isEpsilonCommutative_grading_int (φ : Discrete ℤ ⥤ C) [φ.Monoidal] :
    IsEpsilonCommutative (grading φ) fun m n ↦
      Units.map (gradeZeroRingEquiv φ : End (𝟙_ C) →* grading φ 0) (braidingSign φ 1 1) ^
        (m * n) := by
  have h (m n : ℤ) : Units.map (gradeZeroRingEquiv φ : End (𝟙_ C) →* grading φ 0)
      (braidingSign φ m n) = Units.map (gradeZeroRingEquiv φ : End (𝟙_ C) →* grading φ 0)
        (braidingSign φ 1 1) ^ (m * n) := by
    rw [braidingSign_int φ m n, map_zpow]
  exact funext₂ h ▸ isEpsilonCommutative_grading φ

end Ring

end TauCeti.GradedCentralRing
